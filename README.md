# Mathematical Books

A collection of mathematical books written in Markdown and compiled to PDF via Pandoc, a custom Haskell filter, and `LuaLaTeX`, with accompanying Lean 4 formalizations and a browser-based formalization viewer.

- **Live formalization viewer**: <https://sunaemon.dev/math/> ([complete English edition](https://sunaemon.dev/math/polish-space/))

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/sunaemon/math)

> Pick at least an 8-core machine when launching Codespaces; the devcontainer runs `make setup-run` on create, and provisioning TeX Live and GHC on a 2-core instance is slow.

## Setup

`mise` manages all build tools except TeX Live, which is installed into a reproducible, repo-local snapshot under `.texlive/`.

```sh
make setup       # dry-run: preview setup actions
make setup-run   # install pinned toolchains and repo-local TeX Live
make doctor      # verify that all required tools are available
```

`mise` must be on `PATH` for `make` targets to run. In a saved Debian 13 (`amd64`) Codex cloud container, `bash tools/setup_codex.sh && make doctor` configures an offline-friendly core profile that reuses `/usr/bin/pandoc` and `/usr/bin/lualatex` via `build/codex.mk` (`source build/codex/env.sh` for direct tool invocations).

## Formalization Viewer

```sh
make formalization-viewer
```

Starts the local dev server and Lean 4 LSP bridge, printing the bound URL and serving every discovered book at its own mount. Saving a Markdown chapter updates the PDF pane end-to-end in ~135–150 ms for English and ~180–195 ms for Japanese with `luatexja`: ~20 ms file-watch debounce, ~98 ms English or ~146 ms Japanese single-section Pandoc + `book-filter` + `LuaLaTeX` `fork()` build (~32 ms / ~78 ms in `LuaLaTeX`), and ~15–30 ms PDF.js `<canvas>` paint. Meanwhile, canonical sourcemaps and PDFs reconcile asynchronously in the background—taking ~4–12 s in **Chapter preview** (`\includeonly`) mode or ~10–75 s single-pass (up to 1–3 min when pagination and indexes shift across ~230–1,490 pages) in **Full book · Annotated** mode—and swap in seamlessly at the active section once ready. Set `BOOKLINK_FAST_PREVIEW=0` to disable the fast tier.

- Viewer architecture, formula overlays, live-preview internals, and references: [tools/formalization-viewer/README.md](tools/formalization-viewer/README.md)
- Phone / Tailscale deployment guide: [tools/remote-sandbox/tailnet-viewer/README.md](tools/remote-sandbox/tailnet-viewer/README.md)

## Building

Every `<book>/src/<stem>.json` manifest defines a book project. List discovered books with:

```sh
make list-books
```

Common build and validation targets:

```sh
make                                              # build default release PDFs
make <book>/build/<stem>.pdf                      # build one release PDF (no SyncTeX)
make validate-tex BOOKS="<stem>"                  # fast TeX validation (~1.7-4.9 s on chapter edit, ~0.45 s warm)
make validate-debug BOOKS="<stem>"                # build annotated debug PDF and check diagnostics
make <book>/build/<stem>-preview-<chapter>.pdf    # single-chapter \includeonly preview PDF
make preview-warm                                 # pre-warm cross-reference .aux files for previews
make validate-lean LEAN_PROJECTS="<book>"         # incremental Lean build (fails on warnings)
make lean                                         # fetch mathlib cache and build all Lean projects
make translation-ja-sync                          # incremental PO catalog refresh + validated Markdown sync
make clean-tool-caches                            # drop acceleration caches without removing PDFs or .lake/
make clean                                        # remove build outputs (make clean-caches also removes .lake/)
```

Content-addressed acceleration caches (booklink sourcemaps/injections, translation renders, Prettier metadata, definition registries, and Lean/lint stamps) live under `build/tool-cache/`, isolated from Cabal's internal `build/cache/`. Pass `VALIDATE_CACHE=0` to bypass every tool cache in place, or run `make clean-tool-caches` to clear `build/tool-cache/`, `build/pandoc-ast/`, and `build/fast-preview/`.

Git linked worktrees share copy-on-write clones of `.texlive/`, `*/.lake/`, and `build/` via `make worktree DIR=../path [BRANCH=name]` or `make worktree-caches`; when a worktree is on a diverged branch, only content-addressed caches (`.texlive/`, `*/.lake/`, `build/tool-cache/`) are cloned so mtime-governed `build/` outputs cannot mask source differences.

## Pipeline and Correspondence

```text
<book>/src/<stem>.json + <book>/src/<stem>.md + chapter Markdown
  → build/pandoc-ast/<chapter>.md.json  (per-chapter Make DAG targets, built in parallel)
  → tools/merge_pandoc_ast.py → build/book-filter → pandoc --citeproc
  → <book>/build/<stem>.tex
  → <book>/build/<stem>.pdf  (LuaLaTeX + makeindex / upmendex)
```

`tools/book-filter/Main.hs` checks watched semantic macros from `<book>/tex/macros.tex`, emits notation and term index entries with hyperlinks, resolves `§{sec:...}` section references, and parses scoped `mathmeta` declarations:

```tex
\begin{mathmeta}
  \vars{\sigma}{Fun(Seq(Nat),Nat)}
  \vars{s}{Seq(Nat)}
  \vars{U_*}{Set(Name)}
  \vars{A}{Set(Name)}
  \vars{x}{Elem(A)}
\end{mathmeta}
```

These declarations remain source metadata and do not alter printed mathematics; `book-filter lint --sort-audit --macros=polish-space/tex/macros.tex` checks variable sorts across section and `\scopebegin` / `\scopeend` scopes. Expression-level book-to-Lean correspondence validation (`make validate-correspondence CHAPTER=polish-spaces`) is documented in [tools/chapter-correspondence/README.md](tools/chapter-correspondence/README.md) (see `python3 tools/check_sort_pilot.py --self-test` for the standalone sort/adapter trials under `tools/sort-pilot/`).

## Checks and Publishing

Run the test suites and linters:

```sh
make test       # Haskell golden tests, Python unit tests, Node tests, and TeX anchor checks
make lint       # 12-way parallel pre-commit gate (~0.8 s warm)
make lint-fix   # apply automatic formatting and fixable lint rules
make format     # run pure formatters only (~1.5 s warm)
```

Exporting to the public repository and deploying static viewer distributions to GitHub Pages:

```sh
make publish DEST=../math BOOKS="polish-space"
tools/publish_pages_local.sh pages-YYYYMMDD-HHMMSS
```

`publish_pages_local.sh` packages the complete English viewer distribution (keeping `/polish-space-ch1/` as a redirect to `/polish-space/`), uploads `pages.tar.gz` to a GitHub Release, and dispatches the Pages deployment workflow without rebuilding Lean or TeX in CI (pass `--without-hover` to publish before Lean hover-cache generation finishes).

## License

- **Source code** (build tooling, `tools/`, Lean, Haskell, TypeScript, and Python sources) — MIT License, see [LICENSE-MIT](LICENSE-MIT).
- **Written content** (Markdown book sources, TeX prose, figures, and rendered PDFs) — Creative Commons Attribution 4.0 International (CC BY 4.0), see [LICENSE-CC-BY-4.0](LICENSE-CC-BY-4.0).
- **Third-party components** vendored under `tools/formalization-viewer/vendor/` retain their upstream licenses; see [tools/formalization-viewer/vendor/THIRD-PARTY-NOTICES.md](tools/formalization-viewer/vendor/THIRD-PARTY-NOTICES.md).

See [LICENSE](LICENSE) for the overview.
