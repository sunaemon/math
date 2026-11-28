"""Noun phrase boundaries, alignment, and glossary lookup."""

import json
import re
import shutil
import sys
import tempfile
import unittest
from collections import defaultdict
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import extract_translation_phrases as extract
from check_translation_terms import parse_glossary
from extract_translation_phrases import Token


def noun(text):
    return Token(text, "名詞", "一般", "")


def particle(text):
    return Token(text, "助詞", "格助詞", "")


def verb(text):
    return Token(text, "動詞", "自立", "基本形")


def names(tokens):
    return {"".join(t.text for t in tokens[i:j]) for i, j, _ in extract.phrases(tokens)}


class PhraseTest(unittest.TestCase):
    def test_nested_clause_is_not_greedy(self):
        tokens = [
            noun("捕獲"),
            particle("を"),
            verb("避ける"),
            noun("代入"),
            particle("の"),
            noun("停止"),
            noun("性"),
            particle("を"),
            verb("示す"),
        ]
        terms = names(tokens)
        self.assertTrue({"捕獲を避ける代入", "代入の停止性", "捕獲を避ける代入の停止性", "停止性"} <= terms)
        self.assertFalse(any(t.endswith("示す") for t in terms))

    def test_novel_clause_and_verbal_noun(self):
        self.assertIn("距離を保つ写像", names([noun("距離"), particle("を"), verb("保つ"), noun("写像")]))
        t = [
            noun("変数名"),
            particle("を"),
            Token("明示", "名詞", "サ変接続", ""),
            Token("し", "動詞", "自立", "連用形"),
            Token("た", "助動詞", "", "基本形"),
            noun("代表元"),
        ]
        self.assertIn("変数名を明示した代表元", names(t))
        self.assertNotIn("明示", names(t))

    def test_alignment_and_ambiguity(self):
        from types import SimpleNamespace

        from project_translation_sourcemap import Segment

        inner = Segment(6, 10, 2, 4)
        whole = Segment(0, 10, 0, 5, (inner,))
        projection = SimpleNamespace(source_text="First\nNext", segments=[whole])
        lookup = extract.Contexts(projection).lookup
        self.assertEqual(lookup(2, 4), (2, "po-sentence", "Next"))
        self.assertEqual(lookup(1, 4), (1, "po-message", "First Next"))
        self.assertIsNone(lookup(5, 6))
        projection.segments.extend([inner, Segment(0, 5, 2, 4)])
        self.assertIsNone(extract.Contexts(projection).lookup(2, 4))

    def test_review_compares_but_does_not_merge_candidates(self):
        entries = {
            word: extract.Evidence(keys=set(keys), hits=[("book", i, word, 0)])
            for i, (word, keys) in enumerate(
                [
                    ("有界な論理式", []),
                    ("有界論理式", []),
                    ("完全", ["perfect space"]),
                    ("完全空間", ["perfect space"]),
                    ("別の句", []),
                ],
                1,
            )
        }
        data = extract.rows(entries, [("bounded formula", "有界論理式")])
        extract.audit(data)
        by_term = {row["term"]: row for row in data}
        self.assertEqual(by_term["有界な論理式"]["similar"], ["有界論理式"])
        self.assertFalse(by_term["有界な論理式"]["glossary"])
        self.assertEqual(by_term["完全空間"]["indexed"], ["完全"])
        self.assertEqual(by_term["別の句"]["group"], "単発の用例")
        self.assertTrue(all(r["aligned"] == 1 for r in data))

    def test_math_token_boundaries(self):
        tokens = [noun("Borel"), noun("可"), verb("測"), noun("写像")]
        self.assertEqual(names(extract.math_tokens(tokens)), {"Borel可測写像"})
        for prefix in ("単", "全"):
            tokens = [noun("Borel"), noun(prefix), verb("射")]
            self.assertEqual(names(extract.math_tokens(tokens)), {"Borel" + prefix + "射"})
        tokens = [noun("全"), noun("単"), verb("射と"), verb("なる")]
        self.assertEqual(names(extract.math_tokens(tokens)), {"全単射"})
        tokens = [Token("互いに", "副詞", "一般", ""), noun("素"), particle("な"), noun("解析集合")]
        terms = names(extract.math_tokens(tokens))
        self.assertIn("互いに素な解析集合", terms)
        self.assertNotIn("素な解析集合", terms)
        tokens = [noun("第"), Token("二", "名詞", "数", ""), noun("可算")]
        self.assertEqual(names(extract.math_tokens(tokens)), {"第二可算"})
        terms = names(extract.math_tokens([verb("開か"), verb("つ"), noun("閉"), noun("集合")]))
        self.assertEqual(terms, {"開かつ閉集合"})
        self.assertIn("閉じたラムダ項", names([verb("閉じ"), verb("た"), noun("ラムダ"), noun("項")]))

    def test_markup_and_line_numbers(self):
        text = r"""<!-- 隠れた日本語 -->
\begin{mathmeta}
\define{無視する名前}
\end{mathmeta}
\termdefineas{hidden index key}{捕獲を避ける代入}．
$\text{数式内の文章}$ `コード例` §{sec:label} \termref{別のキー}
捕獲を
避ける代入．"""

        def tokenize(parts, _):
            self.assertEqual(parts, ["捕獲を避ける代入"] * 2)
            return [[noun("捕獲"), particle("を"), verb("避ける"), noun("代入")]] * 2

        entries = defaultdict(extract.Evidence)
        with patch.object(extract, "tokenize", tokenize):
            extract.collect(text, "logic", entries)
        item = entries["捕獲を避ける代入"]
        self.assertEqual(item.keys, {"hidden index key"})
        self.assertEqual(item.heads, {"代入"})
        self.assertEqual(item.kinds, {"定義", "関係節"})
        self.assertEqual([line for _, line, _ in item.hits], [5, 7])

    def test_no_cross_math_or_clause(self):
        def tokenize(parts, _):
            self.assertEqual(parts, ["距離", "空間", "写像", "集合"])
            return [[noun(s)] for s in parts]

        with patch.object(extract, "tokenize", tokenize):
            extract.collect("距離$x$空間，写像．集合", "chapter", defaultdict(extract.Evidence))

    def test_unchecked_glossary_entry_and_safe_export(self):
        g = parse_glossary(
            {
                "version": 1,
                "language": "ja",
                "terms": [{"id": "map", "english": "map", "japanese": "写像", "status": "draft"}],
            }
        )
        data = extract.rows(
            {"写像": extract.Evidence(hits=[("a", 1, "=写像</script>"), ("b", 1, "写像")])}, g.translations
        )
        self.assertEqual(data[0]["glossary"], ["map"])
        self.assertEqual(data[0]["chapters"], 2)
        with tempfile.TemporaryDirectory() as d:
            extract.write_report(data, Path(d))
            report = (Path(d) / "phrases.html").read_text()
            payload = re.search(r'<script id="data" type="application/json">(.*?)</script>', report, re.DOTALL)[1]
            self.assertEqual(json.loads(payload)[0]["hits"][0][2], "=写像</script>")
            self.assertIn("'=写像", (Path(d) / "phrases.tsv").read_text())

    @unittest.skipUnless(shutil.which("mecab"), "optional MeCab integration")
    def test_book_examples(self):
        entries = defaultdict(extract.Evidence)
        extract.collect(
            "定義による拡大，位相と両立する完備距離，カノニカルな符号化，捕獲を避ける代入の停止性，一階構文．",
            "chapter",
            entries,
        )
        self.assertTrue(
            {
                "定義による拡大",
                "位相と両立する完備距離",
                "カノニカルな符号化",
                "捕獲を避ける代入",
                "捕獲を避ける代入の停止性",
                "一階構文",
            }
            <= entries.keys()
        )
