// Pure Markdown section-slicing and TeX fragment assembly helpers for fast
// single-section live preview rendering.

export interface ParsedHeading {
  level: number;
  title: string;
  id: string | null;
  unnumbered: boolean;
}

export interface SectionSpan {
  index: number; // 0 = chapter intro before first ##, 1..N = 1-based ## section index
  numberedOrdinal: number; // 1-based numbered \section counter value (0 for intro/unnumbered)
  sectionId: string | null;
  title: string;
  unnumbered: boolean;
  startLine: number;
  endLine: number;
}

const HEADING_RE = /^(#{1,6})[ \t]+(.+?)\s*$/;
const ATTR_BLOCK_RE = /\{([^{}]*)\}\s*$/;
const HEADER_ID_RE = /#([A-Za-z0-9:_-]+)/;
const UNNUMBERED_RE = /(?:^|\s)\.unnumbered(?:\s|$)/;
const MATHMETA_BLOCK_RE = /\\begin\{mathmeta\}[\s\S]*?\\end\{mathmeta\}/g;
const SECTION_TEX_RE = /^\\section\*?(?=[\s{[])/m;
const CSL_TAIL_RE =
  /(?:\\chapter\*\{[^}]*\}[^\n]*\\label\{bibliography\}[\s\S]*|\\phantomsection\\label\{refs\}\s*\\begin\{CSLReferences\}[\s\S]*)$/;
const MACROS_INPUT_RE = /(\\input\{[^}]*\/tex\/macros\.tex\})/;
const CITE_KEY_RE = /(?<![A-Za-z0-9_])@([A-Za-z0-9_:.#$%&\-+?<>~/]+)/;

export function splitLinesKeepEnds(text: string): string[] {
  return text.match(/[^\n]*\n|[^\n]+/g) ?? [];
}

export function parseHeading(line: string): ParsedHeading | null {
  const trimmedLine = line.replace(/\r?\n$/, "");
  const m = HEADING_RE.exec(trimmedLine);
  if (!m) return null;
  const level = m[1].length;
  let rest = m[2].trim();
  let id: string | null = null;
  let unnumbered = false;
  const attrM = ATTR_BLOCK_RE.exec(rest);
  if (attrM) {
    const attrs = attrM[1];
    const idM = HEADER_ID_RE.exec(attrs);
    if (idM) id = idM[1];
    unnumbered = UNNUMBERED_RE.test(attrs);
    rest = rest.slice(0, attrM.index).trim();
  }
  return { level, title: rest, id, unnumbered };
}

export function parseChapterSections(lines: string[]): { chapterHeading: string; spans: SectionSpan[] } {
  let chapterHeading = "# Chapter";
  const secStarts: Array<{ lineNo: number; title: string; id: string | null; unnumbered: boolean }> = [];
  let inFence = false;

  for (let idx = 0; idx < lines.length; idx += 1) {
    const raw = lines[idx];
    if (raw.trimStart().startsWith("```")) {
      inFence = !inFence;
      continue;
    }
    if (inFence) continue;
    const parsed = parseHeading(raw);
    if (!parsed) continue;
    if (parsed.level === 1 && chapterHeading === "# Chapter") {
      chapterHeading = raw.replace(/\r?\n$/, "");
    } else if (parsed.level === 2) {
      secStarts.push({ lineNo: idx, title: parsed.title, id: parsed.id, unnumbered: parsed.unnumbered });
    }
  }

  if (secStarts.length === 0) {
    const parsedCh = parseHeading(chapterHeading);
    return {
      chapterHeading,
      spans: [
        {
          index: 0,
          numberedOrdinal: 0,
          sectionId: parsedCh ? parsedCh.id : null,
          title: parsedCh ? parsedCh.title : "Chapter",
          unnumbered: true,
          startLine: 0,
          endLine: lines.length,
        },
      ],
    };
  }

  const spans: SectionSpan[] = [];
  const firstSecLine = secStarts[0].lineNo;
  const parsedCh = parseHeading(chapterHeading);
  spans.push({
    index: 0,
    numberedOrdinal: 0,
    sectionId: parsedCh ? parsedCh.id : null,
    title: parsedCh ? parsedCh.title : "Introduction",
    unnumbered: true,
    startLine: 0,
    endLine: firstSecLine,
  });

  let numbered = 0;
  for (let i = 0; i < secStarts.length; i += 1) {
    const sec = secStarts[i];
    if (!sec.unnumbered) numbered += 1;
    const endLine = i + 1 < secStarts.length ? secStarts[i + 1].lineNo : lines.length;
    spans.push({
      index: i + 1,
      numberedOrdinal: sec.unnumbered ? 0 : numbered,
      sectionId: sec.id,
      title: sec.title,
      unnumbered: sec.unnumbered,
      startLine: sec.lineNo,
      endLine,
    });
  }

  return { chapterHeading, spans };
}

function linesEqual(a: string[], b: string[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

export function chooseEditedSection(
  oldLines: string[] | null | undefined,
  newLines: string[],
  spans: SectionSpan[],
  sectionHint: string | null = null,
): SectionSpan {
  const unchanged = !oldLines || linesEqual(oldLines, newLines);
  if (sectionHint && unchanged) {
    const hinted = spans.find((sp) => sp.sectionId === sectionHint);
    if (hinted) return hinted;
  }

  if (oldLines && !unchanged) {
    let k = 0;
    const commonLen = Math.min(oldLines.length, newLines.length);
    while (k < commonLen && oldLines[k] === newLines[k]) {
      k += 1;
    }
    if (k < oldLines.length || k < newLines.length) {
      const changedLine = Math.min(k, Math.max(0, newLines.length - 1));
      const hit = spans.find((sp) => sp.startLine <= changedLine && changedLine < sp.endLine);
      if (hit) return hit;
    }
  }

  if (sectionHint) {
    const hinted = spans.find((sp) => sp.sectionId === sectionHint);
    if (hinted) return hinted;
  }

  return spans.length > 1 ? spans[1] : spans[0];
}

function firstSectionStart(lines: string[], fallback: number): number {
  let inFence = false;
  for (let i = 0; i < lines.length; i += 1) {
    const raw = lines[i];
    if (raw.trimStart().startsWith("```")) {
      inFence = !inFence;
      continue;
    }
    if (!inFence && raw.startsWith("## ")) {
      return i;
    }
  }
  return fallback;
}

export function buildSectionMarkdown(
  masterYaml: string,
  chapterHeading: string,
  lines: string[],
  target: SectionSpan,
): string {
  if (target.index === 0) {
    const body = lines.slice(target.startLine, target.endLine).join("");
    return `${masterYaml.trimEnd()}\n\n${body}\n`;
  }

  // Preserve chapter-level mathmeta blocks (before first ##) and global \type /
  // \notationtype / \infer directives from earlier sections in the same chapter.
  const firstSec = firstSectionStart(lines, target.startLine);
  const introText = lines.slice(0, firstSec).join("");
  const introMathmeta = (introText.match(MATHMETA_BLOCK_RE) ?? []).join("\n\n");

  const earlierSectionsText = lines.slice(firstSec, target.startLine).join("");
  const globalDeclLines: string[] = [];
  for (const block of earlierSectionsText.match(MATHMETA_BLOCK_RE) ?? []) {
    for (const ln of block.split(/\r?\n/)) {
      const s = ln.trim();
      if (s.startsWith("\\type{") || s.startsWith("\\notationtype{") || s.startsWith("\\infer")) {
        globalDeclLines.push(`  ${s}`);
      }
    }
  }
  const inheritedGlobalMeta =
    globalDeclLines.length > 0 ? `\\begin{mathmeta}\n${globalDeclLines.join("\n")}\n\\end{mathmeta}` : "";

  const sectionBody = lines.slice(target.startLine, target.endLine).join("");
  const parts = [masterYaml.trimEnd(), chapterHeading];
  if (introMathmeta) parts.push(introMathmeta);
  if (inheritedGlobalMeta) parts.push(inheritedGlobalMeta);
  parts.push(sectionBody);
  return `${parts.join("\n\n")}\n`;
}

export function hasCitations(sectionText: string): boolean {
  return CITE_KEY_RE.test(sectionText);
}

export function ensureBooklinkHighlightPreamble(preamble: string): string {
  if (preamble.includes("\\booklinkhighlighttrue")) return preamble;
  return preamble.replace(MACROS_INPUT_RE, "$1\n\\booklinkhighlighttrue");
}

export function buildSectionTexFragment(rawBodyTex: string, chapterNumber: number, target: SectionSpan): string {
  let bodyTex = rawBodyTex.replace(CSL_TAIL_RE, "");
  let counterPrefix = "\\mainmatter\n";
  if (target.index > 0) {
    const secM = SECTION_TEX_RE.exec(bodyTex);
    if (secM) {
      bodyTex = bodyTex.slice(secM.index);
    }
    if (chapterNumber > 0) {
      counterPrefix += `\\setcounter{chapter}{${chapterNumber}}\n`;
    }
    if (target.numberedOrdinal > 0) {
      counterPrefix += `\\setcounter{section}{${target.numberedOrdinal - 1}}\n`;
    }
  } else if (chapterNumber > 0) {
    counterPrefix += `\\setcounter{chapter}{${chapterNumber - 1}}\n`;
  }
  return `${counterPrefix}${bodyTex}\n`;
}
