-- Resident post-preamble LuaLaTeX worker using built-in LuaHBTeX FFI.
-- Checkpoints after \begin{document} and font warm-up, then fork()s per request
-- and redirects the open PDF descriptor via dup2() so each render writes an
-- isolated PDF in ~55-125 ms without cold-starting packages or OpenType fonts.

local ffi = require("ffi")

ffi.cdef[[
  int fork(void);
  int waitpid(int pid, int *status, int options);
  int open(const char *path, int oflag);
  int dup2(int oldfd, int newfd);
  int close(int fd);
  ssize_t readlink(const char *path, char *buf, size_t bufsiz);
  int fcntl(int fd, int cmd, ...);
  int fflush(void *stream);
  void _exit(int status);
]]

local C = ffi.C
local WNOHANG = 1
local O_WRONLY = 1
local F_GETPATH = 50
local is_linux = (ffi.os == "Linux")

local DARK_SETUP = table.concat({
  "\\def\\BookDarkMode{1}",
  "\\definecolor{BookDarkBackground}{HTML}{002B36}",
  "\\definecolor{BookDarkForeground}{HTML}{93A1A1}",
  "\\definecolor{BookDarkLink}{HTML}{268BD2}",
  "\\hypersetup{colorlinks=true,allcolors=BookDarkLink,pdfborder={0 0 0}}",
  "\\pagecolor{BookDarkBackground}\\color{BookDarkForeground}",
}, "")

local function find_open_pdf_fd(target_suffix)
  local buf = ffi.new("char[4096]")
  for fd = 3, 64 do
    local path = nil
    if is_linux then
      local n = C.readlink(string.format("/proc/self/fd/%d", fd), buf, 4095)
      if n > 0 then
        path = ffi.string(buf, n)
      end
    else
      if C.fcntl(fd, F_GETPATH, ffi.cast("void *", buf)) == 0 then
        path = ffi.string(buf)
      end
    end
    if path and path:sub(-#target_suffix) == target_suffix then
      return fd, path
    end
  end
  return nil, nil
end

local function tex_path_escape(p)
  return p:gsub("\\", "/")
end

local M = {}

function M.serve(ready_path, req_fifo_path, resp_fifo_path, job_pdf_name)
  local pdf_fd, pdf_orig_path = find_open_pdf_fd(job_pdf_name or "live_preview.pdf")
  local rf = io.open(ready_path, "w")
  if rf then
    rf:write(string.format("READY\tfd=%s\tpath=%s\n", tostring(pdf_fd), tostring(pdf_orig_path)))
    rf:close()
  end
  if not pdf_fd then
    C._exit(2)
  end

  local req_f = io.open(req_fifo_path, "r")
  local resp_f = io.open(resp_fifo_path, "w")
  if not req_f or not resp_f then
    C._exit(3)
  end

  local status_box = ffi.new("int[1]")
  while true do
    while C.waitpid(-1, status_box, WNOHANG) > 0 do
    end

    -- Blocks until the controller sends a line; returns nil immediately on controller exit/EOF.
    local line = req_f:read("*l")
    if not line or line == "QUIT" then
      break
    end

    local cmd, tex_path, out_pdf_path, dark_flag = line:match("^([^\t]+)\t([^\t]+)\t([^\t]+)\t([^\t]*)$")
    if cmd == "RENDER" and tex_path and out_pdf_path then
      local pid = C.fork()
      if pid == 0 then
        req_f:close()
        resp_f:close()
        local touch = io.open(out_pdf_path, "wb")
        if touch then
          touch:close()
        end
        local new_fd = C.open(out_pdf_path, O_WRONLY)
        if new_fd < 0 then
          C._exit(4)
        end
        C.dup2(new_fd, pdf_fd)
        C.close(new_fd)
        -- Once finish_pdf_file() writes %%EOF and closes the PDF, exit immediately
        -- via _exit(0) inside stop_run instead of spending ~70-140 ms running full
        -- lua_close() GC across CoW font tables in a short-lived forked child.
        -- On fatal TeX errors (-halt-on-error), finish_pdffile never fires, so
        -- normal non-zero exit status propagation is preserved.
        if luatexbase and luatexbase.add_to_callback then
          local pdf_finished = false
          luatexbase.add_to_callback("finish_pdffile", function()
            pdf_finished = true
          end, "warm_daemon_pdf_finished")
          luatexbase.add_to_callback("stop_run", function()
            if pdf_finished then
              C.fflush(nil)
              C._exit(0)
            end
          end, "warm_daemon_fast_exit")
        end
        local prefix = (dark_flag == "1") and DARK_SETUP or ""
        tex.sprint(string.format("%s\\input{%s}\\end{document}", prefix, tex_path_escape(tex_path)))
        return
      elseif pid > 0 then
        C.waitpid(pid, status_box, 0)
        resp_f:write(string.format("OK\t%d\n", tonumber(status_box[0])))
        resp_f:flush()
      else
        resp_f:write("ERR_FORK\t-1\n")
        resp_f:flush()
      end
    else
      resp_f:write("ERR_BAD_REQ\t-1\n")
      resp_f:flush()
    end
  end

  req_f:close()
  resp_f:close()
  C._exit(0)
end

return M
