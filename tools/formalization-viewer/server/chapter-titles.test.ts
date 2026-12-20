import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import { bookTitles } from "./chapter-titles.ts";
import type { Manifest } from "./projects.ts";

const project: Manifest = { mount: "/book", dir: "book", bookManifest: "book.json", pdf: "book.pdf" };

test("book titles distinguish standalone part introductions from chapters and refresh after edits", () => {
  const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "viewer-titles-")));
  try {
    fs.mkdirSync(path.join(root, "book"), { recursive: true });
    fs.writeFileSync(
      path.join(root, "book", "book.json"),
      JSON.stringify({ chapters: ["book/ch1.md", "book/part-two.md", "book/ch2.md"] }),
    );
    fs.writeFileSync(path.join(root, "book", "ch1.md"), "# One\n\nFirst chapter.\n\n\\part{Next part}\n");
    fs.writeFileSync(
      path.join(root, "book", "part-two.md"),
      "<!-- Part introduction -->\n\n\\part{量子論理・連続変数系と文脈依存性}\\label{part-logic}\n\n## 第 II 部導入\n",
    );
    const ch2 = path.join(root, "book", "ch2.md");
    fs.writeFileSync(ch2, "# Two\n\nSecond chapter.\n");

    const first = bookTitles(root, project);
    assert.deepEqual(first, {
      chapterTitles: { ch1: "One", ch2: "Two" },
      partTitles: { "part-two": "量子論理・連続変数系と文脈依存性" },
    });
    assert.equal(bookTitles(root, project), first, "unchanged inputs reuse the titles");

    fs.writeFileSync(ch2, "# Two, Revised\n\nSecond chapter.\n");
    const later = new Date(Date.now() + 5000);
    fs.utimesSync(ch2, later, later);
    const second = bookTitles(root, project);
    assert.notEqual(second, first, "a chapter edit rebuilds");
    assert.equal(second.chapterTitles.ch2, "Two, Revised");
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
