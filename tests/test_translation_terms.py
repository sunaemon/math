"""Terminology regression checks, including false positives and PO locations."""

from __future__ import annotations

import copy
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, os.fspath(REPO_ROOT / "tools"))

import check_translation_terms as checker
import check_translation_workflow as workflow
from project_translation_sourcemap import PoMessage

DATA = {
    "version": 1,
    "language": "ja",
    "terms": [
        {
            "id": "uniformization",
            "english": "uniformization",
            "japanese": "一意化",
            "status": "approved",
            "avoid": ["一様化"],
            "definition_keys": ["uniformization"],
        },
        {
            "id": "indicator",
            "english": "indicator function",
            "japanese": "指示関数",
            "status": "approved",
            "avoid": ["特性関数"],
            "source_terms": ["indicator", "indicators"],
            "definition_keys": ["indicator function"],
        },
    ],
    "spellings": [{"id": "query", "preferred": "問い合わせ", "avoid": ["問合せ"]}],
}


class TerminologyTest(unittest.TestCase):
    def setUp(self):
        self.glossary = checker.parse_glossary(DATA)

    def check(self, translated, source="A theorem."):
        return checker.check_message(PoMessage(source, translated), self.glossary)

    def test_required_term_in_context(self):
        data = copy.deepcopy(DATA)
        data["terms"][1].update(require_preferred=True, avoid=[])
        glossary = checker.parse_glossary(data)
        self.assertFalse(checker.check_message(PoMessage("a set", "集合"), glossary))
        self.assertFalse(checker.check_message(PoMessage("indicator", "指示関数とその値域"), glossary))
        self.assertTrue(checker.check_message(PoMessage("indicator", "値域 <!-- 指示関数 -->"), glossary))

    def test_detects_multiple_rules_and_wrapped_phrase(self):
        errors = self.check("一様\n化と問合せを用いる．")
        self.assertEqual(len(errors), 2)
        self.assertIn("一意化", errors[0])
        self.assertIn("問い合わせ", errors[1])

    def test_english_spelling_checks_visible_source_only(self):
        data = copy.deepcopy(DATA)
        data["spellings"].append(
            {"id": "en-beta", "language": "en", "preferred": "beta-reduction", "avoid": ["beta reduction"]}
        )
        glossary = checker.parse_glossary(data)
        for text in ("A Beta\nreduction.", r"\termdefine{beta reduction}", r"\termuseas{key}{beta reduction}"):
            with self.subTest(text=text):
                errors = checker.check_message(PoMessage(text, "ベータ簡約"), glossary)
                self.assertEqual(len(errors), 1)
                self.assertIn("beta-reduction", errors[0])
        for text in (
            r"\termdefineas{beta reduction}{beta-reduction}",
            r"\termref{beta reduction}",
            r"\index{beta reduction}",
            "beta reductions, alphabeta reduction",
            "beta `code` reduction",
            "Read `beta reduction`. <!-- beta reduction -->",
        ):
            with self.subTest(text=text):
                self.assertFalse(checker.check_message(PoMessage(text, "beta reduction"), glossary))

    def test_english_spelling_rejects_invalid_language_and_conflicts(self):
        rule = {"id": "en-one", "preferred": "nonempty", "avoid": ["non-empty"], "language": "en"}
        for other in (
            {"language": "invalid"},
            {"preferred": "NON-EMPTY"},
            {"avoid": ["Nonempty"]},
            {"avoid": []},
        ):
            with self.subTest(other=other), self.assertRaises(checker.TerminologyError):
                checker.parse_glossary({**DATA, "spellings": [rule, {**rule, "id": "en-two", **other}]})

    def test_source_scope_preserves_distinct_mathematical_meaning(self):
        self.assertFalse(self.check("分布の特性関数", "The characteristic function of a distribution."))
        self.assertTrue(self.check("集合の特性関数", "An INDICATOR\nfunction."))
        self.assertTrue(self.check("集合の特性関数", "Indicators of sets."))
        self.assertFalse(self.check("特性関数", "A nonindicator."))

    def test_definition_checks_unknown_spelling_not_only_known_variants(self):
        self.assertTrue(self.check(r"\termdefineas{uniformization}{別の訳語}"))
        self.assertTrue(self.check(r"\termdefine{uniformization}"))
        self.assertFalse(self.check(r"\termdefineas{uniformization}{一意化}"))
        self.assertFalse(self.check(r"\termuseas{uniformization}{この構成}"))

    def test_alternate_definition_form_is_explicit(self):
        data = copy.deepcopy(DATA)
        data["terms"][0]["definition_forms"] = ["一意化", "一意化定理"]
        glossary = checker.parse_glossary(data)
        self.assertFalse(checker.check_message(PoMessage("", r"\termdefineas{uniformization}{一意化定理}"), glossary))

    def test_skips_nonrendered_content_and_code_but_checks_display(self):
        text = r"""---
metadata: 一様化
---
<!-- 一様化 -->
`一様化`
```tex
\termdefineas{uniformization}{一様化}
```
\termuseas{一様化}{一意化} \termref{一様化}
§{一様化} {#一様化} \label{一様化} [@一様化] [資料](https://example.invalid/一様化)
\href{https://example.invalid/一様化}{資料} \url{https://example.invalid/一様化}
10\%
\begin{mathmeta}\define{一様化}\end{mathmeta}
"""
        self.assertFalse(self.check(text))
        self.assertTrue(self.check(r"\termuseas{uniformization}{一様化}"))

    def test_percent_in_markdown_does_not_hide_terminology(self):
        self.assertTrue(self.check("50%の一様化を使う。"))
        self.assertTrue(self.check(r"\termuseas{key}{表示} % 一様化"))
        self.assertFalse(self.check("```{=latex}\n% 一様化\n```"))
        self.assertTrue(self.check("```{=latex}\n10\\% 一様化\n```"))
        with (
            patch.object(checker, "_content_text", return_value="short"),
            self.assertRaisesRegex(ValueError, "preserve source offsets"),
        ):
            self.check("longer message")

    def test_raw_tex_and_text_in_mathematics_remain_checked(self):
        self.assertTrue(self.check("```{=latex}\n一様化\n```"))
        self.assertTrue(self.check(r"$\text{問合せ}$"))
        self.assertTrue(self.check(r"10\% 一様化"))

    def test_excluded_spans_do_not_join_into_a_variant(self):
        self.assertFalse(self.check("一様`code`化"))
        self.assertFalse(self.check("一様<!-- comment -->化"))

    def test_distinct_concepts_are_not_globally_required(self):
        self.assertFalse(self.check("始切片，接頭辞，尺度，普遍集合，非痩集合"))

    def test_po_continuations_locations_headers_and_obsolete_messages(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sample.po"
            path.write_text(
                'msgid ""\nmsgstr "一様化"\n\n'
                '#~ msgid "obsolete"\n#~ msgstr "一様化"\n\n'
                'msgid "source"\nmsgstr ""\n"一様"\n"化"\n',
                encoding="utf-8",
            )
            before = path.read_bytes()
            errors = checker.check_catalogs([path], self.glossary)
            self.assertEqual(len(errors), 1)
            self.assertTrue(errors[0].startswith(f"{path}:8:"))
            self.assertEqual(path.read_bytes(), before)

    def test_real_workflow_terminology_gate_rejects_before_generation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            po = root / "chapter.po"
            po.write_text('msgid "source"\nmsgstr "一様化"\n', encoding="utf-8")
            chapter = workflow.Chapter("chapter.md", root / "en.md", root / "ja.md", po, root / "chapter.pot", "")
            with (
                patch.object(checker, "load_glossary", return_value=self.glossary),
                self.assertRaisesRegex(workflow.TranslationCheckError, "uniformization"),
            ):
                workflow._check_terminology([chapter], root / "glossary.yaml")


class ContextualTerminologyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.glossary = checker.parse_glossary(
            json.loads((Path(__file__).parent / "fixtures/contextual-glossary.json").read_text(encoding="utf-8"))
        )

    def check(self, source, translated):
        return checker.check_message(PoMessage(source, translated), self.glossary)

    def test_predecessor_is_distinct_from_ordinary_subtraction(self):
        self.assertTrue(self.check("Compose with predecessor.", "1を引く手続き"))
        self.assertFalse(self.check("Subtract one from an integer.", "1を引く手続き"))
        self.assertFalse(
            self.check("The predecessor returns zero at zero.", "直前の自然数を求める項は0に対して0を返す．")
        )

    def test_prefix_pairs_do_not_ban_order_initial_segments(self):
        self.assertTrue(self.check("Apply the test to prefixes.", "始切片の対を検査する．"))
        self.assertFalse(self.check("Compare initial segments of the orders.", "始切片の対を比較する．"))
        self.assertFalse(self.check("Prefixes and initial segments.", "接頭辞の対と順序の始切片"))

    def test_forcing_rules_keep_procedures_and_model_distinctions(self):
        self.assertTrue(self.check("A dense test set.", "稠密テスト集合"))
        self.assertFalse(self.check("A test and a decision set.", "有限検査の手続きと判定集合"))
        self.assertTrue(self.check("The model is externally countable.", "モデルは外部で可算である．"))
        self.assertFalse(
            self.check("Internal and external countability.", "内部で可算であることと外部から見て可算であること")
        )

    def test_schema_instances_and_bounded_formulas(self):
        self.assertTrue(self.check("A Separation instance.", "分出公理の例"))
        self.assertTrue(self.check("Bounded Separation.", "有界分出"))
        self.assertFalse(self.check("An application of Separation.", "分出公理の適用例"))
        self.assertFalse(self.check("Bounded Separation.", "有界論理式による分出公理図式の当該公理"))

    def test_randomness_tests_keep_statistics_out_of_scope(self):
        self.assertTrue(self.check("Martin-Löf randomness tests.", "ランダム性検定"))
        self.assertFalse(self.check("A statistical test.", "統計学の検定"))
        self.assertFalse(self.check("Randomness Tests and Null-Set Avoidance", "ランダム性テストと零集合の回避"))

    def test_forcing_terms_and_canonical_keys(self):
        self.assertTrue(self.check("A meager Borel set", "痩なBorel集合"))
        self.assertTrue(self.check("Use Separation", "Separationにより"))
        self.assertFalse(
            self.check(
                "Use Separation", r"\termdefineas{Separation in generic extensions}{ジェネリック拡大での分出公理}"
            )
        )
        self.assertFalse(self.check("Lebesgue differentiation and density theorems", "Lebesgueの微分定理と密度定理"))

    def test_sections_distinguish_fibres_from_right_inverses(self):
        self.assertTrue(self.check("For points in the same section of A.", "同じ切断の点"))
        self.assertFalse(self.check("For points in the same section of A.", "同じ切片の点"))
        self.assertFalse(self.check("Use the same section of the map.", "写像の同じ切断を使う．"))

    def test_valid_input_names_are_not_effectiveness(self):
        self.assertTrue(self.check("Determine a valid output prefix.", "有効な出力の先頭部分"))
        self.assertFalse(self.check("An effective output method.", "有効な出力の先頭部分"))
        self.assertTrue(self.check("On all valid input names.", "有効な入力名すべてについて"))
        self.assertFalse(self.check("On all valid input names.", "妥当な入力名すべてについて"))
        self.assertFalse(self.check("The method is effective.", "この方法は有効である．"))

    def test_splitting_keeps_partition_and_basis_concepts_distinct(self):
        self.assertTrue(self.check("The Silver splitting lemma.", "Silverの分割補題"))
        self.assertTrue(self.check("Generic-pair splitting.", "ジェネリックな対の分割"))
        self.assertFalse(self.check("A partition construction.", "分割構成"))
        self.assertTrue(self.check("The splitting argument.", "分割の議論"))
        self.assertFalse(self.check("The partition argument.", "分割の議論"))
        self.assertFalse(self.check("Splitting uses a partition.", "分裂には分割を用いる．"))
        self.assertFalse(self.check("A basic open set and a basis.", "基本開集合と開基"))
        self.assertTrue(self.check("HKL coherent finite refinement", "HKLの整合的な有限精密化"))
        self.assertFalse(self.check("Topology refinement", "位相の精密化"))

    def test_fusion_and_inequality_rules_preserve_other_senses(self):
        self.assertTrue(self.check("A strict inequality", "厳密な不等号"))
        self.assertFalse(self.check("A rigorous proof", "厳密な証明"))
        self.assertTrue(self.check("The common right limit", "共通の右極限"))
        self.assertFalse(self.check("A right-hand limit of a function", "関数の右極限"))
        self.assertTrue(self.check("Fusion witness requirements", "証拠要求"))
        self.assertFalse(self.check("Legal evidence requirements", "証拠要求"))
        self.assertTrue(self.check("Axiom schema instances", "公理図式の例"))
        self.assertFalse(self.check("An example of using an axiom", "公理の適用例"))


class GlossarySchemaTest(unittest.TestCase):
    def test_rejects_duplicate_ids_keys_and_conflicting_variants(self):
        mutations = [
            lambda d: d["terms"].append(copy.deepcopy(d["terms"][0])),
            lambda d: d["terms"][1].update(english="uniformization"),
            lambda d: d["terms"][1].update(definition_keys=["uniformization"]),
            lambda d: d["terms"][0].update(avoid=["一意化"]),
            lambda d: d["terms"][0].update(avoid=["指示関数"]),
            lambda d: d["terms"][0].update(avoids=["一様化"]),
            lambda d: d["terms"][0].update(avoid="一様化"),
            lambda d: d["terms"][0].update(source_terms=["source"], avoid=[]),
            lambda d: d["terms"][0].update(require_preferred=True),
            lambda d: d["terms"][1].update(require_preferred="yes"),
        ]
        for mutate in mutations:
            data = copy.deepcopy(DATA)
            mutate(data)
            with self.subTest(data=data), self.assertRaises(checker.TerminologyError):
                checker.parse_glossary(data)

    @unittest.skipUnless(
        shutil.which("pandoc") and (REPO_ROOT / "polish-space-ja/l10n/glossary-ja.yaml").is_file(),
        "repository glossary and Pandoc are required for this smoke test",
    )
    def test_loads_repository_glossary_with_existing_pandoc(self):
        glossary = checker.load_glossary(REPO_ROOT / "polish-space-ja/l10n/glossary-ja.yaml")
        self.assertTrue(glossary.rules)

    @unittest.skipUnless(
        shutil.which("pandoc") and (REPO_ROOT / "polish-space-ja/l10n/glossary-ja.yaml").is_file(),
        "repository glossary and Pandoc are required",
    )
    def test_book_terms_in_context(self):
        glossary = checker.load_glossary(REPO_ROOT / "polish-space-ja/l10n/glossary-ja.yaml")
        for original, edited in [
            ("ordinary beta\nreduction", "ordinary beta-reduction"),
            ("a recursive well order", "a recursive well-order"),
            ("Church truth value", "Church boolean"),
            ("compatible complete\nmetrics", "complete compatible metrics"),
            ("orbit relations", "orbit equivalence relations"),
            ("Vitali selector", "Vitali set"),
            ("Borel-measurable selector", "Borel selector"),
            ("a strict-extension relation", "a proper-extension relation"),
            ("strict extension", "strict extensional predicate"),
            ("the inverse image", "the preimage"),
            ("inverse\nimages", "preimages"),
            ("inverse-image criterion", "preimage criterion"),
            ("clopen basis", "clopen base"),
            ("topological basis", "topological base"),
            ("a subbasis", "a subbase"),
            ("pointwise-convergence topology", "topology of pointwise convergence"),
            ("formal formula", "formula"),
            ("structural syntax fold", "traversal of the syntax tree"),
            ("binary strings", "binary words"),
            ("classical semantic\ntruth", "truth in a structure under classical semantics"),
            ("a zero-ary symbol", "a nullary symbol"),
            ("equality sign", "equality symbol"),
            ("list encoding", "list coding"),
            ("run-length encoding", "run-length coding"),
            ("numerical codes", "natural-number codes"),
            ("code factory", "code generator"),
            ("recursive term graphs", "term graphs defined by structural recursion"),
            ("inductive standard reduction", "an inductive definition of standard reduction"),
            ("a finite lambda term", "a finite sequence of lambda terms"),
            ("finite lambda terms", "finite lambda trials"),
            ("a finite answer table", "an answer table is a finite list"),
            ("effective open sets", "computable open names"),
            ("computably enumerated open set", "effectively open set"),
            ("open dense set", r"\termdefineas{open dense}{dense open} set"),
            ("complete Borel invariant", "Borel complete invariant"),
            ("a finite initial segment of a word", "an initial segment of an ordinal"),
            ("a Borel measurable map", "the map is Borel measurable"),
            (r"\termuse{Type-Two lambda realizer}", r"\termuseas{Type-Two lambda realizer}{Type-2 lambda realizer}"),
        ]:
            with self.subTest(original=original):
                self.assertTrue(checker.check_message(PoMessage(original, "本文"), glossary))
                self.assertFalse(checker.check_message(PoMessage(edited, "本文"), glossary))
        for source, accepted, rejected in [
            ("canonical encoding", "カノニカルな符号化", "標準的な符号化"),
            ("length of a formula", "論理式の長さ", "論理式の大きさ"),
            ("number of formula constructors", "論理式の長さ", "論理式のサイズ"),
            ("The bodies have unchanged size.", "本体の長さは変わらない．", "本体の大きさは変わらない．"),
            ("replacement map", "名前を置き換える写像", "名前の置換写像"),
            ("Wadge rank", "Wadgeランク", "Wadge階数"),
            ("a finite prefix", "有限接頭辞", "有限始切片"),
            ("closed lambda term", "閉じたラムダ項", "閉ラムダ項"),
            ("closed program", "閉じたプログラム", "閉プログラム"),
            ("closed term", "閉項", "閉じた項"),
            ("numerical projections", "数値射影", "数値的な射影"),
            ("model theory", "モデル論", "モデル理論"),
            ("model-theoretic tools", "モデル論の道具", "モデル理論の道具"),
            ("first-order satisfaction relation", "一階論理の充足関係", "一階充足関係"),
            ("semantic consequence", "意味論的帰結", "意味的帰結"),
            ("semantic forcing relation", "意味論的な強制関係", "意味論的な関係"),
            ("syntactic forcing relation", "構文的な強制関係", "構文的関係"),
            ("denotational semantics", "表示的意味論", "表示意味論"),
            ("realizability semantics", "実現可能性意味論", "実現可能意味論"),
            (
                r"\termdefineas{structure for a language}{structure}",
                r"\termdefineas{structure for a language}{構造}",
                r"\termdefineas{structure for a language}{モデル}",
            ),
            (
                r"\termdefineas{model of a theory}{model}",
                r"\termdefineas{model of a theory}{モデル}",
                r"\termdefineas{model of a theory}{構造}",
            ),
            ("defining formula", "定義式", "定義論理式"),
            ("an existential formula", "存在量化式", "存在量化された式"),
            ("a universal formula", "全称量化式", "全称量化された式"),
            ("traversal of the syntax tree", "構文木の走査", "構文の構造に沿った走査"),
            (r"\termdefineas{sentence}{sentence}", r"\termdefineas{sentence}{文}", r"\termdefineas{sentence}{命題}"),
            (r"\termdefineas{formula}{formulas}", r"\termdefineas{formula}{論理式}", r"\termdefineas{formula}{公式}"),
            (
                r"\termdefine{closed formula}",
                r"\termdefineas{closed formula}{閉論理式}",
                r"\termdefineas{closed formula}{命題}",
            ),
            (
                r"\termdefineas{internal proposition}{proposition}",
                r"\termdefineas{internal proposition}{命題}",
                r"\termdefineas{internal proposition}{文}",
            ),
            (
                r"\termdefineas{Internal Borel truth at every node}{Internal Borel truth at every node}",
                r"\termdefineas{Internal Borel truth at every node}{Borel符号の各節点での所属判定}",
                r"\termdefineas{Internal Borel truth at every node}{全節点における内部のBorel真理補題}",
            ),
            ("an orbit equivalence relation", "軌道同値関係", "軌道関係"),
            ("a Borel payoff", "Borel勝利集合", "Borel利得集合"),
            ("conull covers", "余零被覆", "全測度の被覆"),
            ("null spheres", "測度が零の球面", "零測度の球面"),
            ("a selector", "選択関数", "選択写像"),
            ("a Vitali set", "Vitali集合", "Vitali選択子"),
            ("infinite branches", "無限枝", "無限の枝"),
            ("the children of a node", "節点の子", "節点の直後の後続"),
            ("an initial-segment construction", "始切片の構成", "初期区間の構成"),
            ("a strict linear order", "狭義の全順序", "狭義の線形順序"),
            ("an infinite descending chain", "無限下降列", "無限降下列"),
            (r"\termdefine{ordinal}", r"\termdefineas{ordinal}{順序数}", r"\termdefineas{ordinal}{序数}"),
            ("a countable union", "可算和", "可算合併"),
            ("countable intersections", "可算共通部分", "可算交叉"),
            ("finite unions", "有限和集合", "有限合併"),
            ("a union node", "和集合の節点", "和節点"),
            ("the codomain", "終域", "値域"),
            ("the range and codomain", "値域と終域", "値域と値域"),
            ("a clopen base", "開閉集合からなる開基", "開かつ閉な開基"),
            ("topology of uniform convergence", "一様収束位相", "一様収束の位相"),
            ("pointwise limit", "各点極限", "点ごとの極限"),
            (
                r"\termdefine{neighborhood base}",
                r"\termdefineas{neighborhood base}{近傍基底}",
                r"\termdefineas{neighborhood base}{近傍基}",
            ),
            (
                r"\termdefineas{domain-theoretic basis}{basis}",
                r"\termdefineas{domain-theoretic basis}{基底}",
                r"\termdefineas{domain-theoretic basis}{開基}",
            ),
            ("universal introduction", "全称導入", "全称量化子の導入"),
            ("existential elimination", "存在除去", "存在量化子の除去"),
            ("implication introduction", "含意の導入", "含意導入"),
            ("a proof tree", "証明木", "証明の木"),
            (
                r"\termdefineas{hypothesis}{hypotheses}",
                r"\termdefineas{hypothesis}{仮定}",
                r"\termdefineas{hypothesis}{前提}",
            ),
            (
                r"\termdefine{inference rule}",
                r"\termdefineas{inference rule}{推論規則}",
                r"\termdefineas{inference rule}{導出規則}",
            ),
            ("decidable predicate", "決定可能な述語", "判定可能な述語"),
            ("semidecidable", "半決定可能", "半判定可能"),
            ("computable points", "計算可能点", "計算可能な点"),
            ("noncomputable measure", "計算不可能な測度", "非計算可能な測度"),
            ("effectively open set", "実効的開集合", "計算可能に列挙された開集合"),
            ("effectively closed sets", "実効的閉集合", "計算可能な閉集合"),
            ("computable compactness", "計算可能コンパクト性", "実効的コンパクト性"),
            ("transitive model", "推移的モデル", "推移的なモデル"),
            ("generic filter", "ジェネリックフィルター", "ジェネリックなフィルター"),
            ("reduction certificate", "簡約記録", "有限の簡約記録"),
            ("finite alphabet", "有限アルファベット", "有限字母集合"),
            ("initial letter", "最初の文字", "最初の字母"),
            ("binary word", "有限二進列", "二進の有限列"),
            ("function symbols", "関数記号", "全域関数記号"),
            ("relation symbol", "関係記号", "述語記号"),
            ("alternating quantifiers", "量化子の交代", "量化記号の交代"),
            ("list code", "リストの符号", "リスト符号"),
            ("list coding", "リストの符号化", "リスト符号化"),
            ("rational code", "有理数符号を返す", "有理数の符号を返す"),
            ("natural-number codes", "自然数符号", "数値符号"),
            ("application code", "適用の符号", "適用符号"),
            ("code space", "符号の空間", "コード空間"),
            ("invalid code", "妥当でない符号", "無効な符号"),
            ("canonical code", "カノニカルな符号", "正準な符号"),
            ("recursively enumerable", "再帰的可算", "帰納的可算"),
            ("term graphs", "項のグラフ", "再帰的な項のグラフ"),
            ("standard reduction", "標準簡約", "帰納的な標準簡約"),
            ("lambda term", "ラムダ項", "有限ラムダ項"),
            ("input answer table", "入力応答表", "有限応答表"),
            ("node", "有限列の木の節点", "有限節点"),
            ("atomic formula", "原子論理式", "原子式"),
            ("ill-founded tree", "非整礎木", "非整礎な木"),
            ("bounded-prefix construction", "接頭辞の長さに上界を設ける構成", "有界接頭辞の構成"),
            ("projective determinacy", "射影決定性", "射影的決定性"),
            ("Church boolean", "Church真偽値", "Church真理値"),
            ("named representative", "変数名を明示した代表元", "代表項"),
            ("list of substitutions", "代入列", "置換列"),
            ("input-query reduction", "入力への問い合わせを含む簡約", "入力名を伴う簡約"),
            ("membership induction", "所属関係に沿う帰納法", "所属関係についての帰納法"),
            ("membership recursion", "所属関係に沿う再帰", "所属関係に関する再帰"),
            (
                "compatible metric",
                r"位相と\termdefineas{compatible metric}{両立する}",
                r"\termdefineas{compatible metric}{完備距離}",
            ),
        ]:
            with self.subTest(source=source):
                self.assertEqual(checker.check_message(PoMessage(source, accepted), glossary), [])
                self.assertTrue(checker.check_message(PoMessage(source, rejected), glossary))
        for source, translation in [
            ("permutation of variables and substitution", "変数の置換と代入"),
            ("the size of a certificate", "証明書の大きさ"),
            ("Replacement", "置換公理"),
            ("standard encoding", "標準的な符号化"),
            ("finite initial segment of an order", "順序の有限始切片"),
            ("the formula for the rank", "階数の公式"),
            ("a proposition in context", "文脈における命題"),
            ("the preceding proposition", "直前の命題"),
            ("a countable basis for a domain", "領域の可算基底"),
            ("a base for the Scott topology", "Scott位相の開基"),
            ("orthonormal basis", "正規直交基底"),
            ("a uniformly computable sequence", "一様に計算可能な列"),
            ("quantifier elimination", "量化子消去"),
            ("consistency of an answer table", "応答表の整合性"),
            ("the premises of the rule", "規則の前提"),
            ("decide membership", "所属を判定する"),
            ("uniformly effectively open sequence", "一様に実効的な開集合列"),
            ("the point is computable", "その点は計算可能である"),
            ("a semantic relation", "意味論的な関係"),
            ("truth bits and truth values", "節点の真偽値と論理式の真理値"),
            ("the meaning of the code", "符号の意味"),
            ("valuation of a measure", "測度の付値"),
            ("finite-rank operator", "有限階数の作用素"),
            ("negate a rational code", "有理数の符号反転により有理数符号を得る"),
            ("a tracker transforms realizers", "追跡子は実現子を変換する"),
            ("the relation corresponding to each orbit", "各軌道に対応する関係"),
            ("the two selectors in a PCA", "PCAの2つの選択子"),
            ("a certificate containing a witness", "証拠を含む証明書"),
            ("the successor ordinal", "後続順序数"),
            ("the two branches of the program", "プログラムの二つの分岐"),
            ("semi-linear ordering principle", "半線形順序原理"),
            ("a minimal element need not be least", "極小元が最小元とは限らない"),
            ("a finite string of symbols", "記号の有限列"),
            ("a binary sequence", "無限二進列"),
            ("the interpretation of a constant symbol", "定数記号の解釈は台集合の元である"),
            ("signed digits and Lean code", "符号付き桁とLeanコード"),
            ("standard encoding and canonical code", "標準的な符号化とカノニカルな符号"),
            ("inductive set", "帰納的集合"),
            ("recursive tree", "再帰的な木"),
            ("inductively defined terms", "帰納的に定義される項"),
            ("named term", "変数名付きの項"),
            ("a single query", "入力への問い合わせを1回行う"),
            ("canonical coding and standard Borel space", "カノニカルな符号化と標準Borel空間"),
        ]:
            with self.subTest(source=source):
                self.assertEqual(checker.check_message(PoMessage(source, translation), glossary), [])

    @unittest.skipUnless(shutil.which("pandoc"), "Pandoc is required for YAML integration")
    def test_yaml_reader_preserves_hyphens_and_apostrophes(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "glossary.yaml"
            data = copy.deepcopy(DATA)
            data["terms"][0]["definition_keys"] = ["Someone's--theorem"]
            # JSON is also valid YAML; Pandoc must not apply smart typography.
            path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            glossary = checker.load_glossary(path)
            self.assertEqual(glossary.rules[0].definition_keys, ("Someone's--theorem",))

    @unittest.skipUnless(shutil.which("pandoc"), "Pandoc is required for YAML integration")
    def test_missing_or_invalid_yaml_is_a_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "glossary.yaml"
            with self.assertRaises(OSError):
                checker.load_glossary(path)
            path.write_text("terms: [broken", encoding="utf-8")
            with self.assertRaises(checker.TerminologyError):
                checker.load_glossary(path)


if __name__ == "__main__":
    unittest.main()
