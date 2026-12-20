# Polish Spaces 日本語版　序文・全40章のレビュー

本文の指摘は **174件**。数式・定義・仮定が19件、証明の根拠・主張の範囲・訳の意味が49件、参照・記法・説明が36件ある。初読でつまずきやすい箇所については、70件を次の四つに分けた。[章別の索引](#editorial-index)からも探せる。

[定義や判定条件を補う 15件](#ed-definitions)、[初出と参照の順を直す 12件](#ed-order)、[章・節・段落の組み立てを直す 20件](#ed-structure)、[用語と日本語の表現を直す 23件](#ed-wording)。

用語は、想定読者の前提と本文で実際に使う条件を基準にした。定義を補う項目には、記号や例だけが示される場合や、操作の意味を補いたい場合も含む。後の章に定義がある場合は、初出でどこまで説明するかを示した。構成や言い換えの提案も含めた件数であり、すべてが数学上の誤りという意味ではない。

行番号は `ddbd7722` の日本語版に基づく。上の四分類には英語原文の対応範囲を併記した。PO の番号は、日本語の最初の指摘行に対応する `msgstr` の行で、ファイルは `polish-space-ja/l10n/ja/` にある同じ章名の `.po` を指す。[修正用の TODO](../polish-space/todo.md) では第30章の11件を先頭にまとめた。[本文から Lean への対応](#coverage)が途切れた33箇所は13章に分け、別に扱った。章別の集計と検査の範囲は[照合結果](#evidence)に示す。

## 数式・定義・仮定　19件

<a id="ja-3-366"></a>

### 第3章 `concrete-cantor-baire-models.md:366–369`　英語版 L384–388

連分数の端点極限に整数部分 $a_0$ を加える。あるいは小数部分の極限と明記し、有理係数の逆変換が有理性を保つことを補う。$n=0$、$a_0=2$ のとき本文の両端は 0 と 1 だが、直後の円筒は 2 と 3 の間。

根拠　`ConcreteCantorBaireModels.lean:3234` simpleCFTailImageIntervalFact

<a id="ja-7-10"></a>

### 第7章 `cauchy-names-polish-representations.md:10`　英語版 L14

Stern–Brocot 木の境界路を27行目と同じく「最終的に定数とならない道」に限定する。境界全体はコンパクトな Cantor 空間。Baire 空間との同相には制限が必要。

根拠　`ConcreteCantorBaireModels.lean:10813,10832`

<a id="ja-12-720"></a>

### 第12章 `borel-measures-polish-spaces.md:720`　英語版 L776

Hewitt–Savage の適用対象を「任意の $E_0$ 飽和 Borel 集合」に限定する。有限変更への不変性は可測性を保証しない。第30章の1285行目の非主超フィルターが反例。定理本体の758行目には Borel 仮定がある。

根拠　`HewittSavage.lean:321` / `E0Nonsmooth.lean:125` / `CantorUltrafilter.lean:72`

<a id="ja-15-879"></a>

### 第15章 `polish-groups.md:879`　英語版 L965

Scott 文による一意性を「可算モデルのうちで同型を除いて一意」と限定する。空言語の可算無限集合と非可算集合は有限組の等号パターンで同じ無限論理の文を満たす。846行目の対象範囲を維持する。

根拠　`LogicActions.lean:57` / `LopezEscobarInduction.lean:258`

<a id="ja-16-520"></a>

### 第16章 `borel-reducibility-synthesis.md:520–522`　英語版 L626–628

$E_\infty$ の普遍性の対象を標準 Borel 空間上の可算 Borel 同値関係に限り、470–472行目の階層との比較でも対象を明記する。解析的非 Borel 集合 $A\subseteq X$ を取り、$X\times\{0,1\}$ で同じ $x$ の二点を $x\in A$ のときだけ同一視する。各類は高々2点だが、$E_\infty$ へ Borel 還元できれば二点の像の比較で $A$ が Borel になる。引用した普遍性定理の仮定は404行目にある。

根拠　`BorelReductionProse.lean:110` CountableBorelEquivalenceRelation / `BinaryShiftBenchmark.lean:185` universalCountableER_borel

<a id="ja-17-70"></a>

### 第17章 `forcing-polish-spaces.md:70,80`　英語版 L82・93

第2不完全性の適用を、実効的に公理化され通常の証明述語をもつ十分な算術の無矛盾な拡大に限る。強さの比較でも拡大理論の無矛盾性を仮定する。$T=\mathrm{ZFC}+H$ が基礎理論の無矛盾性を示すとき、基礎理論で相対無矛盾性まで示せると $T$ は自身の無矛盾性を示せてしまう。

<a id="ja-20-216"></a>

### 第20章 `effective-dst-gandy-harrington-dichotomies.md:216–217`　英語版 L233–235

互いに素な解析集合 $A_0$ と $A_1$ を最初に指定し、可算なランク上界から得る結論を通常の Borel 分離とする。可算な上界を得ただけでは、それが再帰的であるとはいえない。Lean も `MeasurableSet` までを結論する。実効版には第19章の334行目で用いる固定パラメータと結合木の構成が要る。

根拠　`LusinRankSeparation.lean:194–196` lusinSeparation_via_ranks

<a id="ja-20-527"></a>

### 第20章 `effective-dst-gandy-harrington-dichotomies.md:527–529,541,550`　英語版 L593–596・608・617–618

HKL の「互いに素な両立する縮小」で $A,B$ と縮小 $A',B'$ を同じ固定パラメータに相対的な細字解析集合に限る。541行目では基本円筒を取り、550行目の縮小にも同じ制限を置く。通常の解析集合を許すと、核 $H$ の任意の点 $x$ に対して $A=B=\{x\}$ は飽和が等しいのに、互いに素な非空部分集合を取れない。英語版153–154行目のパラメータ省略の規約は細字記法に関するもの。証明では514行目の遺伝性と固定パラメータの下での閉性を使う。

根拠　`LambdaHKLRefinement.lean:109–131` disjoint_compatible_refinement / `LambdaKernelComplexity.lean:215–220` hkl_hereditary

<a id="ja-22-601"></a>

### 第22章 `computable-analysis.md:601`　英語版 L637

和集合の名前の $i>0$ の枝を $r(m)$ から $\rho(m)$ に直し、PO 1582 と Lean 側の抜粋を同期する。第2の名前を計算するのは $R$。452行目では $r$ は自然数。

根拠　`LambdaMeasuredOpenOperations.lean:28,46,81`

<a id="ja-25-47"></a>

### 第25章 `domain-theory-quasi-polish-spaces.md:47`　英語版 L63

底つき dcpo での反復列の上限を取る前に $F$ の単調性を入れる。最小不動点まで述べるなら冒頭で Scott 連続と仮定する。平坦領域で $F(\bot)=0$、 $F(0)=1$ とすると反復列に上界がない。

根拠　`DomainCoverage.lean:157`

<a id="ja-30-1136"></a>

### 第30章 `appendix-logic.md:1136–1137`　英語版 L1202

項モデルの非空性の根拠を直す。$(\exists x\,\bot)\to\bot[x:=c]$ に $c$ は現れない。Henkin 条件を $x,\bot$ に適用して定数 $c$ の存在を取り出し、その閉項の同値類を取る。`FirstOrderTermModel.lean` の `HasHenkinWitnesses.nonempty_termModel` の抜粋も直す。Lean の証明は定数を取り出し、公理への所属の証拠を捨てている。

根拠　`FirstOrderTermModel.lean:128` HasHenkinWitnesses.nonempty_termModel

<a id="ja-31-409"></a>

### 第31章 `appendix-set-theory.md:409`　英語版 L429

順序数の冪の定義に、底が 0 で非零極限のとき $0^\lambda=0$ を補う。410行目の上限節は正の底のみ。底 0 では $0^0=1$ のため同じ上限節を使えない。

根拠　`SetTheoryOrdinalArithmetic.lean:134,153` ordinal_power_limit / Mathlib の zero_opow

<a id="ja-31-489"></a>

### 第31章 `appendix-set-theory.md:489–493`　英語版 L516–521

有限反映の右辺を $V_\alpha\models\varphi(\vec a)$ とし、自由変数を $n$ 個指定したときは $\vec a\in V_\alpha^n$ と書く。充足関係の両側では同じ論理式を評価する。量化を $V_\alpha$ に相対化した $\varphi^{V_\alpha}$ は外部で評価する式であり、$V_\alpha$ 自身は $V_\alpha$ の元として内部のパラメータに取れない。

根拠　`SetTheoryFiniteReflection.lean:139–142` finite_reflection

<a id="ja-34-109"></a>

### 第34章 `appendix-borel-absoluteness.md:109,127`　英語版 L111・129

整礎な Borel 式では、補集合節点を子全体の和集合の補として扱う。子の一意性は妥当な符号に限定する。根だけが補集合を示し他がすべて 0 の式は整礎でも子がない。Lean も妥当性を整礎性と区別する。

根拠　`BorelExpressionEvaluation.lean:69,78` / `BorelInternalTruth.lean:48` codedTruth_partial

<a id="ja-35-379"></a>

### 第35章 `appendix-measure-absoluteness.md:379,386,391,401,447,472,602,648`　英語版 L381・389・394・404・452・477・615・662

集合差の右辺の和集合を $X\setminus(F\cup K)$ の形で括弧に入れる。対象は8か所。SetDifference マクロの引数を囲む波括弧だけでは括弧が出ない。$F=\varnothing$、$K=X$ で $X\setminus(F\cup K)$ は空、$(X\setminus F)\cup K$ は全体。

根拠　`CantorInternalMeasureFormula.lean:310,383,446` / macros.tex:443

<a id="ja-35-1595"></a>

### 第35章 `appendix-measure-absoluteness.md:1595,1601,1615`　英語版 L1642・1648・1662–1664

任意集合 $A$ の値には外測度を使い、内外近似によって完備化での値と一致することを述べる。第12章の47行目の測度の定義域は Borel 集合。閉零集合の非 Borel 部分集合も内外近似の仮定を満たす。Lean では任意の集合に対する単調性を使う。補題を Borel 集合に限る場合は後続の適用先も確認する。

根拠　`CantorInternalMeasureBorelValues.lean:115,139` value_eq_of_internal_approximations

<a id="ja-36-657"></a>

### 第36章 `appendix-random-forcing.md:657,661,754,813,839`　英語版 L678–679・683・776・840・870

ランダム強制で使う内部解釈を、$K=M$ と $K=M[G]$ の双方について Baire 空間での解釈と $Y_K$ の共通部分と明記する。第17章493行目も合わせる。第34章297行目の解釈をそのまま使うと、空列の円筒の値は $X_K$ になる。一方、名前は二進列のグラフ全体 $Y_K$ から分出する。第34章357–360行目がこの制限を定義する。第17章488行目の規約とそろえ、839行目の補・和の構成は第4章455・537行目を参照する。

根拠　`ForcingBorelNames.lean:202–205` value_borelInterpretationName / `BorelInternalConstructors.lean:90`

<a id="ja-38-1327"></a>

### 第38章 `appendix-type-two-computation.md:1327,1345`　英語版 L1524・1542

構文生成で $c(u)$ に挿入する生の復号項と $P_u$ を区別し、閉じた入力でのみ両者を同一視する。$u=0$ の復号は変数だが、第37章の1292行目の $P_0$ は閉じた数詞 0。

根拠　`LambdaRecursionTheorem.lean:237,290,303`

<a id="ja-39-3211"></a>

### 第39章 `appendix-effective-computational-constructions.md:3211`　英語版 L3336

Lusin–Suslin の像の肯定側のテストを $C_s$ と、同長で符号順が先の各 $C'_t$ の共通部分で定義する。補集合性を得た後で差集合に書き換える。全空間を枝に持つ入力では正負双方が全空間になり得る。長さ 1 の二番目の有限列で実装は全体、本文の差は空。切片一意性の下での本定理は維持できる。

根拠　`LambdaLusinSuslinImages.lean:157,246,432` / `LambdaEffectiveSeparation.lean:154`

## 証明の根拠・主張の範囲・訳の意味　49件

<a id="ja-0-120"></a>

### 序文 `preface.md:120–125`　英語版 L158–165

二進展開の先頭桁について、境界付近のすべての名前に通用する入力長の上界がないと述べる。$0<x<1/2$ で $r_n=2^{-n}\lfloor 2^n x\rfloor$ とおくと、各 $m\ge n$ で $0\le r_m-r_n<2^{-n}$ となる。この名前では $x$ が $1/2$ にどれほど近くても $r_1=0$ で、同じ接頭辞の任意の延長の値は $1/2$ 以下だから先頭桁 0 を選べる。両側に延長できる例は $1/2$ の定数名の各接頭辞である。

根拠　`CauchyNamesPolishRepresentations.lean:60,150` / `BinaryRepresentations.lean:45,86,231`

<a id="ja-4-511"></a>

### 第4章 `borel-structure.md:511–512`　英語版 L550–553

「異なる証明は異なる符号を与える」を「異なる表示の選び方から異なる符号が得られうる」とする。497–498行目では基と空集合の符号を固定すると、同じ集合の開性を別々に証明しても同じ符号が得られる。Lean の結論は符号の存在である。

根拠　`BorelStructure.lean:793–822` BorelCode.exists_decode_eq

<a id="ja-6-63"></a>

### 第6章 `perfect-sets-standard-borel-coding.md:63,88`　英語版 L69・99

完全核が閉である根拠を73行目の段階ごとの閉性に戻し、$P=P'$ から孤立点がないと結論する。62行目の定義は集合内の集積点だけを残す。開区間でも導集合との等号は成立する。

根拠　`CantorBendixsonStages.lean:51,87,184`

<a id="ja-7-93"></a>

### 第7章 `cauchy-names-polish-representations.md:93`　英語版 L110

木に残る最後の接頭辞の長さを $m$ とし、初めて木を外れる長さを $m+1$ に直す。枝の選択には長さ $m$ の節点が木に属することが必要。

根拠　`CauchyNamesPolishRepresentations.lean:328`

<a id="ja-9-258"></a>

### 第9章 `analytic-sets-suslin-schemes.md:258–260`　英語版 L289–292

Suslin 操作で得る解析集合のクラスが補集合で閉じない例を非可算ポーランド空間で述べ、122行目の閉集合の射影と結び付ける。可算ポーランド空間ではすべての部分集合が Borel である。非可算の場合は第11章173行目の解析的非 Borel 集合を取り、補集合も解析的と仮定すると Suslin の定理に反する。「ここで初めて」は前出の射影の例と合わない。

根拠　`AnalyticNonBorelTransport.lean:140` / `RegularSuslinSchemes.lean:387`

<a id="ja-12-1221"></a>

### 第12章 `borel-measures-polish-spaces.md:1221`　英語版 L1294

測度代数の平滑性を述べるなら、符号空間と不変量を割り当てる Borel 写像を示す。ここでは完全不変量の存在までに絞ることもできる。固定した二測度の比較だけでは第16章の101行目の定義に届かない。正の有理数 $q$ ごとに質量が $q$ を超える原子の個数を取ればよい。単点質量の同時可測性と有限切片の Borel 数え上げを補う。

根拠　`FiniteMeasureAlgebraInvariant.lean:257` isomorphism_iff / `ProbabilityMeasureBorel.lean:59`

<a id="ja-13-305"></a>

### 第13章 `determinacy.md:305`　英語版 L333

Gandy–Harrington 位相で使う基本開集合を、固定パラメータに相対的な空でない細字解析集合に限る。通常の解析集合を全部使うと各 1点集合が開となる。非可算 Baire 空間では第20章の43行目の第二可算性に反する。

根拠　`LambdaGHTopology.lean:22,56`

<a id="ja-13-1202"></a>

### 第13章 `determinacy.md:1202–1204`　英語版 L1281–1283

標準 Borel 空間への移送は直前の三例に限るか、像が $\Gamma$ に入る根拠を補う。1182行目の仮定は連続逆像に関する閉性である。空でない $X$ の Borel 埋め込み $j$ の像は Borel で、逆写像を像の外で定値延長した Borel 写像 $r$ により $j(A)=j(X)\cap r^{-1}(A)$ と書ける。Borel 集合、射影集合、すべての部分集合にはこの議論を使える。空空間は自明。

根拠　`HarringtonCoveringCoding.lean:429–448` pointclass_determinacy_measurable の対象は Cantor 空間

<a id="ja-14-604"></a>

### 第14章 `wadge-hierarchy.md:604–605`　英語版 L643–645

極限で初めて脱落しない理由を「それ以前の全段階に属せば、共通部分である極限段階にも属す」と訳す。現訳の含意は必要な方向と逆。英語の means は同値。PO 1711。

根拠　`HausdorffBoundary.lean:189`

<a id="ja-14-694"></a>

### 第14章 `wadge-hierarchy.md:694–699`　英語版 L733–740

粗い Wadge 次数の証明で、両方とも補集合を取る場合は一方の還元の両辺を補って $A\equiv_W B^c$ を得ると明記し、「還元」に統一する。両方とも補集合を取らなければ $A\equiv_W B$。両方取る場合、$A=\varnothing$、$B$ が全空間なら $A$ と $B$ の間に直接の相互還元はない。偶奇が異なる場合だけ合成で自己双対性を使う。

根拠　`WadgeHierarchy.lean:460` coarseWadge_mutual_iff

<a id="ja-15-937"></a>

### 第15章 `polish-groups.md:937`　英語版 L1032

普遍性の向きを「任意の可算言語の構造の同型をグラフ同型へ Borel 還元できる」と明記する。空言語で台を自然数に固定すると同型類は一つ。各言語との双方向還元は成立しない。

根拠　`PolishGroupProse.lean:184` / `LogicActions.lean:250`

<a id="ja-16-129"></a>

### 第16章 `borel-reducibility-synthesis.md:129`　英語版 L166

PO 528 で階数 1 の作用素の有限和と、項数ごとの像を合わせる可算和集合を区別する。和の「項数」を固定してベクトル対から連続にパラメータ付ける。現在は有限和まで「和集合」と訳されている。

根拠　`CompactOperatorStandardBorel.lean:35,97` rankOneSum

<a id="ja-17-26"></a>

### 第17章 `forcing-polish-spaces.md:26`　英語版 L29

零性には同章の666行目、痩せた集合の上向き保存には936・969・1020行目を参照する。逆方向には非痩性が保存される議論を足す。第4章の685行目の基礎モデルの点での所属一致だけでは新しい点を含む解釈の測度・範疇は決まらない。非痩性には補集合が痩せる非空基本開集合を取り、閉疎被覆を移送する。

<a id="ja-17-37"></a>

### 第17章 `forcing-polish-spaces.md:37–38`　英語版 L42–44

稠密性の原理を述べるとき、固定した式と名前の組について強制する条件の集合が $M$ に属すことを第33章797・882行目から引く。ジェネリック性で交わることが保証されるのは $M$ に属する稠密集合である。外部からの可算性を使って意味論的強制と再帰的強制を同定する段階も示す。

根拠　`ForcingGenericTruth.lean:193,218` modelGeneric_truth_of_dense_forcing / modelGeneric_truth_of_dense_semantic_forcing

<a id="ja-17-75"></a>

### 第17章 `forcing-polish-spaces.md:75`　英語版 L87

目標とする有限個の公理と強制する文を先に固定し、証明で用いる分出・置換の各事例と部分式を集めてから有限反映を使うと明記する。目標断片だけを反映しても強制定理の必要分がそろうとは限らない。第33章の714・859・1164行目はスキーマや理論全体を仮定する。

根拠　`ForcingGenericTruth.lean:70,126` / `ForcingZFCModels.lean:36`

<a id="ja-17-764"></a>

### 第17章 `forcing-polish-spaces.md:764,780,799`　英語版 L826・843・864

Shoenfield の証明で、各 $x$ を固定する前に $a$ から一様な対の木 $T$ を作る。第18章の算術的標準形、有限計算の絶対性と分出により木の符号が $M$ に属すことを補う。各点ごとの木の存在からは、同一の符号を両モデルで用いる手順が抜ける。Lean の橋渡しも所属を別に仮定する。

根拠　`ForcingArithmeticKernels.lean:65` / `ShoenfieldBasisBridge.lean:106` hT

<a id="ja-17-1167"></a>

### 第17章 `forcing-polish-spaces.md:1167,1181`　英語版 L1275・1290

第10章の590行目を参照し、射影集合の正則性を与える ZFC の崩壊拡大と、全実数集合を扱う ZF + DC の内部モデルを分ける。独立性を ZFC に関して述べる際の肯定側には前者が必要。

根拠　外部結果 Solovay 1970, Thm. 1, 2

<a id="ja-18-941"></a>

### 第18章 `effective-dst-lightface-hierarchies.md:941`　英語版 L933

太字と相対化した細字の一致に、可算族を一つの実数で一様に符号化する手順と階層に関する帰納を補う。開集合の次の段階からは、各切片のパラメータと添字をまとめる。補集合・射影での保存と、両側の符号を使う Δ の場合も述べる。

根拠　`LambdaFiniteBorelRelativization.lean:212` / `LambdaProjectiveRelativization.lean:113,161`

<a id="ja-19-1097"></a>

### 第19章 `effective-dst-ranks-effective-refinements.md:1097`　英語版 L1191

条件の定義で台 $X$ とパラメータを固定し、$E$ のグラフ自体を条件とする箇所では、非空かつ同じパラメータで細字解析的と仮定する。すべての解析集合を認めれば条件は可算とは限らない。同値な対を要求するだけなら対角線を使える。

根拠　`LambdaFinitePowerRepresentations.lean:136` representedEquivalencePairCondition

<a id="ja-19-1154"></a>

### 第19章 `effective-dst-ranks-effective-refinements.md:1154,1182`　英語版 L1257・1289

任意の指定族に関するジェネリック性と、全条件を決定する証拠テスト込みのジェネリック性を区別する。フィルターの復元には各条件の内外を決定する稠密族が必要。1137行目で両接頭辞を空にしたテストを明示できる。

根拠　`LambdaGenericTests.lean:58` ParameterDecisionGeneric.avoiding

<a id="ja-20-325"></a>

### 第20章 `effective-dst-gandy-harrington-dichotomies.md:325,333`　英語版 L360・369

Silver 分裂補題で $B'$ を $B$ 以下の固定パラメータで表せる空でない条件に限定する。任意の解析的部分集合では、テスト族の可算性やその下への精密化が保証されない。

根拠　`LambdaSilverSplitting.lean:83` CatalogBelow

<a id="ja-22-20"></a>

### 第22章 `computable-analysis.md:20,525`　英語版 L22・559

有限ネットの被覆と狭義不等式の探索を「半決定」と訳し、各有限段階の判定と区別する。不成立なら探索は結果を返さない。59・107・513・531行目と揃える。

根拠　`LambdaCompactCovers.lean:205` / `LambdaCantorMeasure.lean:515`

<a id="ja-24-62"></a>

### 第24章 `weihrauch-reducibility.md:62`　英語版 L70

Weihrauch 同値は一様な相互還元を表すと書き、非計算可能性は別の主張に分ける。74行目の恒等写像と定数問題は計算可能で同値。逆方向の還元では後処理で常に零列を返せる。

根拠　`LambdaWeihrauchDegrees.lean:22,48`

<a id="ja-24-319"></a>

### 第24章 `weihrauch-reducibility.md:319`　英語版 L350

最大点問題では任意の連続関数名から上限の名前を得る一様な操作を明記するか、306行目の引用結果に含める。第22章の392行目の計算可能な関数に関する主張のみでは、任意の入力名からの還元を説明できない。

根拠　`LambdaComputableSuprema.lean:188`

<a id="ja-25-98"></a>

### 第25章 `domain-theory-quasi-polish-spaces.md:98–101`　英語版 L122–126

基底 $B$ の条件を、各 $x$ に対して $\{b\in B:b\ll x\}$ が有向で上限 $x$ をもつことと定める。可算な基底の存在を $\omega$ 連続性の条件とする。「そのような B」では基底自体に可算性が入る。補間は基底の可算性を使わず、本文で共終列を作る段階で可算性を使う。

根拠　`DomainScottTopology.lean:197` IsDomainBasis / `DomainCoverage.lean:125–126` IsOmegaContinuousDomain / `DomainBasisChains.lean:91,150`

<a id="ja-25-397"></a>

### 第25章 `domain-theory-quasi-polish-spaces.md:397`　英語版 L442

準距離が測る向きを、$x$ から $y$ に移る際に失われる情報に直す。冪集合の例で $d(\varnothing,\{0\})=0$、逆向きは 1。情報を増やした量という説明と逆。

根拠　`PowersetQuasiMetric.lean:19` powersetLoss_eq_zero_iff

<a id="ja-28-43"></a>

### 第28章 `outlook.md:43`　英語版 L50–52

分類不可能性の主張では、指定した種類の完全不変量を割り当てる Borel 写像が存在しないと明記する。選択公理の下で $E_0$ の各類から代表元を選べば、集合論的には Cantor 空間に値を取る完全不変量がある。第16章の非平滑性が排除するのは Borel な割り当てである。

根拠　`E0Nonsmooth.lean:180` e0_not_smooth。展望自体に証明の追加は不要。

<a id="ja-28-82"></a>

### 第28章 `outlook.md:82`　英語版 L104

Sasyk–Törnquist が II₁ 因子の同型へ還元するのは、特定の自由群作用の族における軌道同値だと明記する。乱流的な共役作用の役割とは分けて述べる。論文の補題6は乱流的作用の軌道が関係に含まれることを使い、定理7がその軌道同値を因子同型へ還元する。包含だけでは還元の逆向きは得られない。

根拠　外部結果 [Sasyk–Törnquist, Lemma 6, Theorem 7](https://arxiv.org/pdf/0903.4484#page=6)

<a id="ja-30-539"></a>

### 第30章 `appendix-logic.md:539–541,789,855–868`　英語版 L560

充足関係をまず変数名付きの構文に定義し、代入補題と $\alpha$ 同値による真偽の不変性を示してから同値類上に移すと断る。Formula.Realize、Alpha.realize、AlphaFormula.Realize の順序に合わせる。商の代表元の選択に真偽が依存しないことを先に保証する必要がある。

根拠　`FirstOrderNamedSyntax.lean:395` / `FirstOrderNamedAlpha.lean:309` Alpha.realize

<a id="ja-30-546"></a>

### 第30章 `appendix-logic.md:546,600–609`　英語版 L567

代入記法 $\varphi(x)$ で指定する $x$ は自由に現れなくてもよく、ほかの自由変数も許すと明記する。空虚な量化を扱う L1662–1664 と Derives の量化規則に合わせる。記法の適用範囲と全称・存在規則がずれる。

根拠　`FirstOrderNaturalDeduction.lean:145` Derives

<a id="ja-30-702"></a>

### 第30章 `appendix-logic.md:702–705,2501–2506,2542–2544`　英語版 L733・2649

任意の論理式集合 $S$ からの導出を、ある有限部分集合からの導出として定義する。理論は文の集合に限り、関数消去で開いた仮定を含みうる $T\cup\Delta$ には ProvesFrom と同じ一般の定義を使う。関数消去では文に限らない仮定からの導出を使う。

根拠　`FirstOrderNaturalDeduction.lean:357` ProvesFrom

<a id="ja-30-1044"></a>

### 第30章 `appendix-logic.md:1044,1049–1050`　英語版 L1108–1109・1113–1114

導出で使用した各 Henkin 公理について添字を一つずつ選び、その有限集合を $F$ とする。「自分の定数だけを使う」は「現れうる新しい定数は自分のものに限る」と書く。すべての $a$ で $\psi_a=\bot$ とし、同じ変数を取れば、異なる添字がすべて同じ公理を与える。有限個の公理に対応する添字全体は無限でも、導出に十分な添字の有限集合は選べる。

根拠　`FirstOrderHenkinFamilies.lean:142–160,178` henkinTheory_finite_support / Consistent.adjoin_henkinFamily

<a id="ja-30-1707"></a>

### 第30章 `appendix-logic.md:1707–1715`　英語版 L1835

簡約記録の定義には §{sec:lambda-reduction-certificates}、受理判定の全域性には §{sec:lambda-certificate-programs} を参照する。個々の記録の検査と出力探索を区別し、有限構文に対する検査から数詞ごとの表現可能性を使うまでの根拠を補う。ArithmeticInputs と ProofCodingTheorem は引用による外部入力として区別する。有限の証明書を決定することと証明書を探し続けることでは、停止性の主張が異なる。

根拠　`ArithmeticRosserProofs.lean:80` / `ArithmeticRosserEffective.lean:64,77`

<a id="ja-31-805"></a>

### 第31章 `appendix-set-theory.md:805,885`　英語版 L852・940

ZFC 上の同値で分類する場合の絶対性を、同値の有限証明に必要な公理と非空性の仮定に弱めた Lean 補題でつなぐ。構文上の形の移送は証明済みだが、同値を用いる Lean 補題では両領域に fullZFCTheory を課す。

根拠　`SetTheoryLevyAbsoluteness.lean:65,86` / `SetTheoryAbsoluteness.lean:244,274`

<a id="ja-32-145"></a>

### 第32章 `appendix-internal-models.md:145,837,859`　英語版 L156・865

定義可能なグラフの補題を関数空間の補題から独立させ、推移性・対・該当する置換の事例だけを前提とする。後の引用では和集合・冪集合・分出を仮定していない。166行目の証明は既に弱い前提で通る。

根拠　`SetTheoryFunctionClosure.lean:115` replacement_graph_mem / `SetTheoryInternalOrdinalGluing.lean:64`

<a id="ja-33-36"></a>

### 第33章 `appendix-forcing.md:36–38,714,859,1164`　英語版 L38

有限断片の説明を第17章の75行目とそろえ、各スキーマを仮定する箇所と固定された証明から有限個の事例を得る箇所を分ける。PO の「主主張」を「主要な主張」に直す。現状は各補題で必要な有限部分理論を常に明示すると予告する一方、実際にはスキーマ全体を用いる。

根拠　`ForcingGenericTruth.lean:70,126` / `ForcingZFCModels.lean:36`

<a id="ja-33-212"></a>

### 第33章 `appendix-forcing.md:212`　英語版 L212

Cohen 実数の名前が全域関数を与えるには、$G$ が各長さの稠密集合と交わることを明記する。有向性と稠密性だけでは、空列だけからなるフィルターを排除できない。

根拠　`ForcingCohenValuation.lean:40` cohen_unionName_total

<a id="ja-36-287"></a>

### 第36章 `appendix-random-forcing.md:287`　英語版 L299

すべての妥当な内部符号に関する等式を、内部解釈が $D$ に入る符号に限定するか、逆の包含を示す。277行目は $D$ の各元に符号があることのみを仮定する。双方向は813行目で明記される。

根拠　`InternalMeasureAlgebraComparison.lean:254,300` exists_borelMeasureClassEmbedding

<a id="ja-36-792"></a>

### 第36章 `appendix-random-forcing.md:792`　英語版 L818

PO 2031 の「真理補題により」を「780行目で得た所属の同値式により」と直す。一般の真理補題だけで $t\le q(B)$ は得られない。英語は the truth identity。

根拠　`InternalRandomForcing.lean:218` force_internalRandomBorel_iff

<a id="ja-36-866"></a>

### 第36章 `appendix-random-forcing.md:866`　英語版 L898

任意の代表符号を取り直すときも、そのラベルのグラフが基礎モデル $M$ に属すことを明記する。測度類の等式だけでは $p=1$ の代表から $r$ 一点を除けてしまう。812行目の規約を判定式にも残す。

根拠　`InternalRandomPointFilter.lean:112` mem_internalPointFilter_iff

<a id="ja-37-1222"></a>

### 第37章 `appendix-lambda-calculus-computability.md:1222`　英語版 L1408

部分関数を計算する条件を各出力との同値で書き、「それ以外」を入力で関数が未定義の場合と明記する。別の値が定義されている場合には、その値の数詞を出力する必要がある。

根拠　`LambdaComputability.lean:62`

<a id="ja-37-2237"></a>

### 第37章 `appendix-lambda-calculus-computability.md:2237–2242`　英語版 L2598–2603

パラメータ化で第38章1317–1335行目を参照し、引数を固定した項が部分関数の定義域も保つことを示す。有限個のパラメータを $a$ に符号化し、閉じたプログラムの符号 $u$ に対し $p(u,a)$ を用いる。元の計算に第38章1334行目の簡約を前置すれば一方向が従う。逆向きは合流性と数詞が正規形であることによる。したがって定義域も一致する。添字を生成する写像は元のプログラムの停止にかかわらず全域である。

根拠　`LambdaRecursionTheorem.lean:290,347` uniform_numerical_parameter_indices / uniform_partial_parameter_indices

<a id="ja-37-2251"></a>

### 第37章 `appendix-lambda-calculus-computability.md:2251`　英語版 L2612

不動点コンビネータの共通簡約先を示す前に、$x$ を $f$ と異なり $F$ に自由に現れない変数に取り直す。$F=x$ で表示どおりの抽象を作ると変数捕獲が起きる。

根拠　`LambdaFixedPointCombinator.lean:39,51,69`

<a id="ja-37-2269"></a>

### 第37章 `appendix-lambda-calculus-computability.md:2269–2277`　英語版 L2629–2637

対角関数 $d$ の部分計算可能性を、第39章153–156行目のパラメータ付き数値探索で示してから添字を取る。$K$ 上で 0、外で 1 を返す判定項 $D$ を仮定し、第一射影との合成で $T(\langle e,k\rangle)=D(e)$ を計算する。$e\notin K$ なら $S_T$ は最初の成功段階 0 を返す。$e\in K$ なら全試行に失敗して数詞を出力しない。

根拠　`LambdaHaltingObstruction.lean:95–108` diagonalHalts_not_decidable / `LambdaNumericalSearch.lean:152,196`

<a id="ja-37-2288"></a>

### 第37章 `appendix-lambda-calculus-computability.md:2288`　英語版 L2648

停止言語の対符号を Lean の単進符号に具体化し、符号外の入力の棄却と対角停止問題からの還元を書き足す。$e$ を長さ $\langle e,e\rangle$ の 0 列へ送る。符号化可能性と復号・入力検査を区別する。

根拠　`LambdaHaltingLanguage.lean:34,73,139,242`

<a id="ja-38-147"></a>

### 第38章 `appendix-type-two-computation.md:147`　英語版 L173

入力変数を頭にもつ適用で、まとめた問い合わせには引数が Church 数へ簡約されることを要求する。入力変数が頭にあるだけでは問い合わせ規則を適用できない。

根拠　`LambdaOracleHeadStandardization.lean:136,168`

<a id="ja-39-883"></a>

### 第39章 `appendix-effective-computational-constructions.md:883`　英語版 L897

入力パラメータ除去では、始項と終項の両方に代入した簡約を書く。「同じ出力」という表現は数値などの閉じた終項に限定する。$(\lambda x.x)o$ の終項 $o$ は代入で $E$ に変わる。

根拠　`LambdaPureParameters.lean:57,73`

<a id="ja-39-1713"></a>

### 第39章 `appendix-effective-computational-constructions.md:1713`　英語版 L1763

長さの異なる入力では、切り詰めた各試行が停止し、最後に sameLength が棄却することを先に述べる。片方が空列なら長さ 1 の接頭辞は取れない。両方が長さ $j$ になる説明は同長の場合に限る。

根拠　`LambdaFiniteCheckTrees.lean:45,124`

<a id="ja-40-1210"></a>

### 第40章 `appendix-category-theory-realizability.md:1210–1212`　英語版 L1306–1308

定数対象への写像は恒等コンビネータで追跡し、等号を反映する際には第一射影を二度適用する追跡子を使うと明記する。「同じ追跡子」の直前は恒等コンビネータである。入力 $w=\langle\langle a,b\rangle,c\rangle$ に対して $x=y$ が従うとき、$E(x)$ に属すことが分かるのは $a=\ell(\ell w)$ である。

根拠　`AssemblyDoubleNegation.lean:204–210,243` diagonal_doubleNeg_stable / constant_diagonal_reflects

## 参照・記法・用語・説明の明確化　36件

<a id="ja-0-70"></a>

### 序文 `preface.md:70`　英語版 L95

「任意選択に頼らずに」を「補助的な選び方に左右されずに」などに改め、選択公理の不使用を主張しているように読める表現を避ける。英語は without arbitrary choices。直前の67行目は選択公理について述べ、第20章の307行目では稠密開集合の列を選ぶ。

<a id="ja-2-527"></a>

### 第2章 `cantor-baire-space.md:527–530`　英語版 L549–554

「このような空間」を「どの点もコンパクト近傍をもたない空間」に直す。直前の完備かつ全有界な距離空間を指すと読めば、1点空間が反例になる。孤立点の1点集合がコンパクト近傍になることが、ここで使う仮定を特定している。

根拠　`TopologyScopeFacts.lean:19` NoCompactNeighborhoods.perfectSpace

<a id="ja-4-153"></a>

### 第4章 `borel-structure.md:153–160`　英語版 L160–168

極限段階の例の台を Baire 空間にそろえるか、実数上の例への移送を記す。参照先の300・368行目で構成する集合の台は Baire 空間。実数上で述べるなら無理数への同相と相対 Borel 階層の延長を使う。

根拠　`FiniteBorelNormalForm.lean:393`

<a id="ja-7-179"></a>

### 第7章 `cauchy-names-polish-representations.md:179–180`　英語版 L210–212

$\alpha$ の許容性から $\beta\le_t\alpha$、$\beta$ の許容性から $\alpha\le_t\beta$ と、どの表現の許容性を使うかを明記する。「まず β に」だけでは、β を変換元にするのか、その許容性を使うのかが曖昧である。任意の連続表現から許容表現に向けて変換する。

根拠　`CauchyNamesPolishRepresentations.lean:656–657,675–676,689–692`

<a id="ja-8-234"></a>

### 第8章 `polish-embeddings-borel-refinements.md:234`　英語版 L280

メタデータの $K$ の型を自然数から標本空間の部分集合に直す。247行目でコンパクト集合として測度を評価する。

根拠　`StochasticPathControl.lean:99` exists_large_compact_path_control

<a id="ja-10-267"></a>

### 第10章 `separation-uniformization-lusin-souslin.md:267`　英語版 L310

非可算ポーランド空間一般への移送を「これまで見た」から第11章「解析的非Borel集合の移送」への予告に改める。第9章の122行目は個別の例。一般の場合は第11章の173行目で示す。

根拠　`AnalyticNonBorelTransport.lean:140` exists_analytic_nonBorel

<a id="ja-10-590"></a>

### 第10章 `separation-uniformization-lusin-souslin.md:590,591`　和訳のみ

PO で「到達不可能基数」を「到達不能基数」に統一する。第17章の1169行目と用語規約に合わせる。

根拠　l10n/README.md

<a id="ja-11-198"></a>

### 第11章 `standard-borel-classification-closed-sets.md:198`　英語版 L215

確率測度の台を定義し、閉性を述べるか、台の説明があると読める参照を外す。参照先の第12章の119行目は弱位相の節。427行目の測度の集中とも区別する。

<a id="ja-15-1223"></a>

### 第15章 `polish-groups.md:1223–1224`　英語版 L1352–1354

「開部分群でない近傍がある」と「開部分群が近傍基底をなさない」を区別し、後者の例に非零の可分 Banach 空間の加法群を使う。この群は連結なので真の開部分群をもたない。一方、離散空間 $\mathbb N$ の同相写像群 $S_\infty$ には部分群でない近傍もあるが、有限集合の各点を固定する開部分群が近傍基底をなす。

根拠　`PermutationTopology.lean:85,137`

<a id="ja-17-439"></a>

### 第17章 `forcing-polish-spaces.md:439,440,546`　和訳のみ

第18章の546・548・558・890行目も含め、「一点集合」「一元集合」を「1点集合」に統一する。両章で単点からなる集合を指す。

根拠　l10n/README.md / glossary-ja.yaml

<a id="ja-17-1088"></a>

### 第17章 `forcing-polish-spaces.md:1088`　英語版 L1181

前稠密な「条件の族の列」と訳す。各 $J_i$ が条件の族。PO 2959。

<a id="ja-19-1117"></a>

### 第19章 `effective-dst-ranks-effective-refinements.md:1117`　英語版 L1215

接頭辞制限を第18章の `sec:edst-recursive-trees` に参照し直す。構成は同章の273・301行目。

<a id="ja-20-342"></a>

### 第20章 `effective-dst-gandy-harrington-dichotomies.md:342,592,669`　英語版 L378・668・755

第19章の1097行目の条件・融合に専用の節ラベルを置き、判定テストは1182行目、対の条件のジェネリックな座標は1187行目を参照する。現在の参照先と命題の掲載節が異なる。

<a id="ja-21-336"></a>

### 第21章 `computable-polish-spaces-tte.md:336`　英語版 L409

Cauchy 名の条件は各座標対の閉条件の可算共通部分とし、半決定する基本球は稠密点中心・有理半径と明記する。違反を示すのに有限個の座標で足りる。任意実半径にはその情報が別途必要。

根拠　`LambdaCauchyDomain.lean:351` / `LambdaMetricBalls.lean:433`

<a id="ja-21-702"></a>

### 第21章 `computable-polish-spaces-tte.md:702–703`　英語版 L804–806

PO で、列の各項が $A\setminus U$ に属し、$A$ で $x$ に収束すると書く。$e_\infty$ を定数 0 の列、$e_n$ を第 $n$ 座標だけ 1 で残りは 0 の列とする。$x\in U$ なので、部分空間 $A\setminus U$ 内での収束ではない。$e_\infty$ 自身が Baire 空間の点である。

根拠　`CauchyNamesPolishRepresentations.lean:1016` convergentSequenceName / `RepresentedSubspaceTopology.lean:89`

<a id="ja-21-1261"></a>

### 第21章 `computable-polish-spaces-tte.md:1261`　英語版 L1485

始域側の球抽出プログラムは第39章の `sec:lambda-metric-realizer-programs` を参照し、有限余裕の確認との役割を分ける。現参照は余裕の検査。3347・3395・3511行目に抽出の構成がある。

根拠　`LambdaMetricPreimages.lean:177` / `LambdaEffectiveBallEnumeration.lean:144,207,311`

<a id="ja-23-58"></a>

### 第23章 `algorithmic-randomness.md:58–62,497`　英語版 L67–73・517

すべての Schnorr テスト $(U_n)$ に対し $x\notin\bigcap_n U_n$ となる点を Schnorr ランダムと定める。本文と表で、各行の測度が行番号について一様に計算可能な Martin-Löf テストと書く。テストの定義から直ちに点のランダム性の含意に移っている。共通部分の測度は常に 0 なので、そこに計算可能性を課しても区別できない。

根拠　`LambdaRandomnessTests.lean:153,170,184` SchnorrTest / SchnorrRandom

<a id="ja-25-228"></a>

### 第25章 `domain-theory-quasi-polish-spaces.md:228`　英語版 L261

区間領域の端点 $a,b$ の型を実数にし、有理区間基底の $u,v$ と区別する。233行目では任意の実端点を許す。

根拠　`DomainIntervals.lean:38`

<a id="ja-26-400"></a>

### 第26章 `tripos-topos-forcing-realizability.md:400,408,1135,1138,1151`　英語版 L444・454・1204・1207・1220

数値対の射影を章内で $\pi_1$ と $\pi_2$ にそろえ、切片を作る二式で $\pi_2(\ell_H(b))$ を使う。1135行目からだけ番号を 0 始まりに変えている。局所的な定義での計算は正しい。$\ell_H(b)$ は $E_Z(z)\land E_X(x)$ の実現子で、残すのは右の $X$ 成分である。

根拠　`LambdaRealizabilityCurrying.lean:43,54,97,106` functionSlice_data / functionSlice_transport

<a id="ja-26-628"></a>

### 第26章 `tripos-topos-forcing-realizability.md:628`　英語版 L685

PER の対称性と推移性の添字はそれぞれ代表元によらず一様と明記する。673行目の合成には、すべての元に共通する追跡子が必要。

根拠　`LambdaRealizabilityPER.lean:80`

<a id="ja-27-797"></a>

### 第27章 `inside-effective-topos.md:797`　英語版 L762

零点集合が区間を含むのはパラメータ $a=0$ の場合だと補題名で明示し、booklink の題名も合わせる。区間 $[1/4,3/4]$ 上の値は $a$。$a$ が非零なら零点は区間の左または右の一点。803行目の評価と零点選択の証明はそのまま使える。

根拠　`LambdaZeroSelection.lean:29,54,60,68`

<a id="ja-29-142"></a>

### 第29章 `appendix-metric-spaces.md:142–143,229–230`　英語版 L154–155・249–250

開細分の定義を距離空間のパラコンパクト性定理の前へ移し、各点が細分の有限個の要素としか交わらない近傍をもつことを局所有限性と定める。現在は零次元の節で初めて開細分を定義している。定理の証明が157–168行目で示すのは近傍についての主張であり、被覆次元で使う各点の所属数の評価より強い。

根拠　`AppendixMetricSpaces.lean:306–309` metric_locallyFinite_open_refinement

<a id="ja-29-245"></a>

### 第29章 `appendix-metric-spaces.md:245`　英語版 L269

命題名を「零次元性を表す四つの条件」または「開閉基と三つの次元」に改める。開閉基と三種類の次元条件を合わせて四条件。英文の証明冒頭も four conditions。

根拠　`ClopenPartitionRefinement.lean:137,181,220`

<a id="ja-30-651"></a>

### 第30章 `appendix-logic.md:651`　英語版 L676

$\forall x\,(x=y)$ には $y$ が自由に現れるので、「全称文」を「結論の全称式」に直す。PO L1821。固有変数条件の反例で結論に自由変数が残る。

根拠　`FirstOrderNaturalDeduction.lean:145`

<a id="ja-30-1430"></a>

### 第30章 `appendix-logic.md:1430`　英語版 L1516

「一般の下方評価」を「下方 Löwenheim–Skolem の定理の一般形」に直し、得たのは初等部分構造の濃度の上界だと明示する。PO L3893。小さい初等部分構造を得るので、評価の向きを取り違えないようにする。

根拠　`FirstOrderSkolemCardinality.lean:126` exists_elementarySubstructure_card_le

<a id="ja-30-2276"></a>

### 第30章 `appendix-logic.md:2276,2536`　英語版 L2418・2686

「代入の合成補題」と「条件付き代入補題」の参照先を明確にする。L1952–1960 と L2454–2475 の中間結果を名指しできる形に切り出すか、どの証明中の式を使うか明記する。Lean の simultaneous_subst と proves_eliminate_subst_conditional に対応させる。二つの代入に関する中間結果は別の箇所で証明されている。

根拠　`FirstOrderSimultaneousComposition.lean:34` / `FirstOrderFunctionSubstitution.lean:90`

<a id="ja-31-204"></a>

### 第31章 `appendix-set-theory.md:204`　英語版 L211

パラメータなしで定義できない実数の濃度論証を、解釈を固定した外部のメタ理論での主張と明記する。対象理論内でそのまま全式の真理を列挙していると読める。

根拠　`SetTheoryProperClasses.lean:133`

<a id="ja-31-541"></a>

### 第31章 `appendix-set-theory.md:541`　英語版 L573

有限反映から下方 Löwenheim–Skolem と Mostowski 崩壊への導出に合わせ、コンパクト性の言及を外す。第32章の520・565行目で用いるモデルは既に反映で得ている。

根拠　`SetTheoryCountableCollapse.lean:130`

<a id="ja-31-1050"></a>

### 第31章 `appendix-set-theory.md:1050`　英語版 L1118

独立性と無矛盾性の帰結には第17章の `sec:forcing-independence-regularity` を参照する。現在の参照は絶対性の証明。結果は第17章の1160・1193行目で扱う。

<a id="ja-34-1135"></a>

### 第34章 `appendix-borel-absoluteness.md:1135`　英語版 L1186

「その逆写像」がリストの番号付けの逆を指すと明記する。直前の対符号化の逆と混同しやすい。

根拠　`SetTheoryInternalListCodes.lean:157,174`

<a id="ja-35-1644"></a>

### 第35章 `appendix-measure-absoluteness.md:1644`　英語版 L1692

内部有理切断の系に、直前の定理の内部可算加法性・円筒の値・$X\in D$ の仮定を引き継ぐと書く。$X$ が定義域に属して初めて $\nu(X)$ を使える。

根拠　`CantorInternalMeasureBorelValues.lean:162,242`

<a id="ja-36-173"></a>

### 第36章 `appendix-random-forcing.md:173,195`　英語版 L178・201

任意の集合 $G$ による名前の評価を $G\cap P$ による評価と定めるか、$G\subseteq P$ を仮定する。第33章の146・249行目での定義域に合わせる。

根拠　`ForcingDecisionClosure.lean:111` / `InternalRandomRealNames.lean:362`

<a id="ja-39-411"></a>

### 第39章 `appendix-effective-computational-constructions.md:411,427`　英語版 L464・481

411行目の数詞の非出力には第38章の `sec:tte-name-search` を参照する。427行目では `sec:lambda-input-head-exposure` の証明で示す、任意の抽象への簡約を排除する主張を使い、「頭部簡約」に統一する。第38章1055行目の補題の結論は Church 数に限られる。真偽値 $\mathsf{true}$ を返す探索には、より強い主張が必要である。

根拠　`LambdaRelativeSearch.lean:140,190–209` / `LambdaOracleHeadNormalization.lean:66,98`

<a id="ja-39-1127"></a>

### 第39章 `appendix-effective-computational-constructions.md:1127,1316`　英語版 L1158・1354

再帰的な狭義上界の根拠に第18章の1205行目を加え、五成分の符号の射影を $\chi(z)=p$、$\delta(z)=b$、$\zeta(z)=i$ と明示する。比較プログラムに加えて階数評価を使う。極限段階の入力は第4成分。

根拠　`LambdaCertifiedDescent.lean:259` / `LambdaJumpAccessors.lean:128,235`

<a id="ja-40-142"></a>

### 第40章 `appendix-category-theory-realizability.md:142,146`　英語版 L145・149

大きな台圏で米田の補題を書く場合、自然変換全体を外側の宇宙で扱うことを断るか、局所小性の規約内では台圏を小圏に限定する。大きな離散圏から二点集合への定値関手の自己自然変換は各対象で独立に選べる。関手圏全体の局所小性は一般には従わない。米田の全単射自体は成立する。

根拠　`CategoryVocabulary.lean:307` functor_homs_small,336 covariantYonedaEquiv

<a id="ja-40-351"></a>

### 第40章 `appendix-category-theory-realizability.md:351,1167`　英語版 L379–381・1260–1261

第26章の参照を、命題の PER は `sec:effective-topos-subobjects-truth-values`、分類性は `sec:effective-topos-classifier`、対象と射は `sec:effective-topos-objects-morphisms` に分ける。現在の `sec:effective-topos-construction` は述語を扱う節。第26章の `sec:effective-topos-topos-theorem` は有限極限・分類子・指数対象を構成して直接証明している。一般定理を適用したという説明も改める。

根拠　`LambdaRealizabilityTruthValues.lean:45,103` / 第26章英語版 L79–81・1301–1310

<a id="editorial-index"></a>

## 定義・構成・表現の指摘を章から探す

- **序文**　[「想定する読者」の中の付録案内](#ed-0-235) ／ [「スカラー入力」「条件付き期待値の入力」](#ed-0-253) ／ [第3章を飛ばす読者が戻る箇所](#ed-0-299)
- **第1章**　[数列空間の元](#ed-1-109) ／ [基本構成の四つの証明](#ed-1-508)
- **第2章**　[「開かつ閉スキーム」が何を分割するか](#ed-2-401)
- **第3章**　[両空間を比べる表が Baire 空間だけの節に入る](#ed-3-131)
- **第4章**　[「Borel構造」の索引が定義ではなく比較例を指す](#ed-4-2) ／ [測度論を履修していない読者のための三つの定義](#ed-4-5) ／ [集合、符号、符号木に付く三つの順序数](#ed-4-192) ／ [Cantor 空間が Baire 空間の小節になっている](#ed-4-263)
- **第5章**　[逆像による評価とその逆の間に合成の命題が入る](#ed-5-39)
- **第6章**　[点の全単射と集合族の同型](#ed-6-312)
- **第7章**　[Cauchy 名が指定する点列とその極限](#ed-7-12)
- **第8章**　[「連続還元」の対象の切り替わり](#ed-8-220) ／ [二つの「次の例」の指示先が逆になる](#ed-8-228)
- **第9章**　[射影階層を学ぶ前の「両義クラス」](#ed-9-39)
- **第10章**　[スケールに現れるノルム](#ed-10-460)
- **第11章**　[「Cantor実数」の指すもの](#ed-11-29)
- **第12章**　[章の導入と初読案内が重複する](#ed-12-10)
- **第13章**　[合法手を続ければプレイになる条件](#ed-13-26)
- **第14章**　[自己双対な結合の作り方](#ed-14-46)
- **第15章**　[構文と意味論の参照先](#ed-15-35) ／ [ポーランド群の前提](#ed-15-49)
- **第16章**　[「SilverとHKLの証明」が実際には予告である](#ed-16-11) ／ [平滑性を定義する前の表現論の例](#ed-16-20) ／ [「可算分類」のどこが可算か](#ed-16-48) ／ [「有限」は何を数えるか](#ed-16-404)
- **第17章**　[一般の強制概念上のフィルター](#ed-17-22) ／ [「ランダムフィルターの和」で何の和を取るのか](#ed-17-377) ／ [「ジェネリック性は位相的である」の後半が測度の議論になる](#ed-17-824)
- **第18章**　[実数直線と Baire 空間のパラメータ](#ed-18-7) ／ [実効記述集合論の三章の案内が重複する](#ed-18-23)
- **第19章**　[階数の章が計算可能解析の説明から始まる](#ed-19-5)
- **第20章**　[閉表示と閉表現](#ed-20-123)
- **第21章**　[「自明な連続性の法」が返す値](#ed-21-135) ／ [「有限使用性の性質」](#ed-21-206) ／ [見出しの「直和」と本文の「余積」](#ed-21-616)
- **第22章**　[開集合の測度を「一様に計算する」結果の形式](#ed-22-446)
- **第23章**　[「計算可能ポーランド測度」](#ed-23-5) ／ [章末の比較表に弱2ランダム性がない](#ed-23-7) ／ [一つの節に埋もれた二つの分離証明](#ed-23-12)
- **第24章**　[問題とその Weihrauch 次数](#ed-24-6) ／ [基準問題の予告と実際の例](#ed-24-60)
- **第25章**　[特殊化順序の向き](#ed-25-15) ／ [比較表の列ごとの基準がそろわない](#ed-25-496)
- **第26章**　[Heyting 代数、フレーム、ロケール](#ed-26-95) ／ [完全素フィルターの「完全」](#ed-26-314)
- **第27章**　[大域元と大域要素](#ed-27-602) ／ [零点の選択の節に章の総括と展望が入る](#ed-27-860)
- **第28章**　[展望だけに現れる「解析階層」](#ed-28-18)
- **第29章**　[冒頭から「零次元」の節を探せない](#ed-29-6)
- **第30章**　[超積で使うフィルターの生成](#ed-30-1252) ／ [見出しに重なった修飾語](#ed-30-1996)
- **第31章**　[閉非有界クラスが閉じている操作](#ed-31-495)
- **第32章**　[強制法から独立に読むための仮定](#ed-32-6)
- **第33章**　[ZF の公理を追う途中で強制定理の応用に戻る](#ed-33-899)
- **第34章**　[次章の予告の後に証明の結論が残る](#ed-34-946)
- **第35章**　[「測度公理と外部測度との比較」で比較するもの](#ed-35-6)
- **第36章**　[点とフィルターのどちらを復元するのか](#ed-36-16)
- **第37章**　[ベータ簡約基の形](#ed-37-166) ／ [原始再帰という操作と原始再帰関数の範囲](#ed-37-721)
- **第38章**　[「特殊化」を何に施すのか](#ed-38-11) ／ [既出の領域理論を「後の」とする案内](#ed-38-24) ／ [「先ほどの定義」が指す箇所](#ed-38-85) ／ [応答表と簡約記録が一つの証明書に見える](#ed-38-225) ／ [「逆Curry化」と「非カリー化」が同じ操作を指す](#ed-38-1427)
- **第39章**　[案内と実際の節名のずれ](#ed-39-17) ／ [「有理数検査」は有理性の判定に読める](#ed-39-25)
- **第40章**　[層の定義と、ふるいによる分類子の記述](#ed-40-331)

<a id="ed-definitions"></a>

## 定義や判定条件を補う　15件

<a id="ed-1-109"></a>

### 第1章　数列空間の元

`polish-spaces.md:109,142`　英語版 L108–111・142–143　PO L294

「実数値数列の空間」だけでは両者の違いが分からない。前者を「絶対値の $p$ 乗の和が有限な実数列全体」、後者を「有界実数列全体」とすれば、なぜ上限ノルムを使えるのかも分かる。序文 L239–244 で関数解析は前提にしていない。

**修正案**　例に出る $\ell^p$ と $\ell^\infty$ に、どの数列が属するかを添える。

<a id="ed-4-2"></a>

### 第4章　「Borel構造」の索引が定義ではなく比較例を指す

`borel-structure.md:2,5,192`　英語版 L2・4–7・197–205　PO L29

第4章冒頭は `termref` で、第6章の `termdefineas` は「同じBorel構造をもつ」という説明の中にある。L5 で「位相の開集合が生成する $\sigma$-代数を、その位相の Borel 構造と呼ぶ」と定める。台集合が違う第6章では「両者は可測空間として Borel 同型である」と書く。

**修正案**　第4章で Borel 構造を命名し、第6章 L249–250 の定義マーカーを使用マーカーに変える。

<a id="ed-4-5"></a>

### 第4章　測度論を履修していない読者のための三つの定義

`borel-structure.md:5,194–200`　英語版 L4–7・207–214　PO L39

序文 L241–244 は分類の経路に測度論を要求しない。一方、L5 の「開集合を含む最小の $\sigma$-代数」はその語を既知としている。「$X$ を含み、補集合と可算和について閉じた $X$ の部分集合族を $\sigma$-代数という。集合とその上の $\sigma$-代数の組を可測空間といい、可測集合の逆像がすべて可測である写像を可測写像という」と置く。L194 からの議論は開集合だけ調べればよい理由になる。

**修正案**　第4章の冒頭に $\sigma$-代数、可測空間、可測写像の定義を置き、第6章 L227 から参照する。

<a id="ed-14-46"></a>

### 第14章　自己双対な結合の作り方

`wadge-hierarchy.md:46,826`　英語版 L55–61・867–873　PO L334

「より一般には，集合とその補集合の自己双対な結合である」では何を結合する操作かが見えない。離散二点空間と $X$ の積の中で $J=(\{0\}\times A)\cup(\{1\}\times(X\setminus A))$ とする。第一座標の 0 と 1 を交換する写像は $J$ とその補集合を入れ替える同相写像である。例としてここまで示すと L826 で指す操作が分かる。

**修正案**　自己双対な結合の例に、二つの成分を区別するタグと補集合への還元を書く。

<a id="ed-15-49"></a>

### 第15章　ポーランド群の前提

`polish-groups.md:49,55`　英語版 L64–71　PO L363

「位相空間としてポーランド空間である位相群」として導入し、すぐに左不変距離の話に進む。「群 $G$ が位相をもち、積 $G\times G\to G$ と逆元写像 $G\to G$ がともに連続なとき、$G$ を位相群という」と一文置く。積には積位相を入れる。

**修正案**　ポーランド群の定義の直前で、位相群の二つの連続性条件を述べる。

<a id="ed-16-404"></a>

### 第16章　「有限」は何を数えるか

`borel-reducibility-synthesis.md:404,476`　英語版 L490–491・570–579　PO L1295

L404 は「可算」が各同値類の大きさを指すと明記している。L476 の「有限Borel同値関係」もこれに合わせる。無限集合上の等号なら、同値類は無限個あっても一つずつは有限だという例が使える。

**修正案**　超有限性を定義する前に、有限 Borel 同値関係では各同値類が有限だと明記する。

<a id="ed-24-6"></a>

### 第24章　問題とその Weihrauch 次数

`weihrauch-reducibility.md:6–7,202–204`　英語版 L6–11・224–225　PO L123

同値記号の説明からそのまま狭義の比較に移るので、同じ次数をもつ複数の問題と次数自体の区別が読み取りにくい。章頭の「名前付きの次数」は表現の「名前」とも紛らわしい。「以下では代表的な問題の次数を比較する」で足りる。

**修正案**　双方向の還元を定めた直後に、その同値類を Weihrauch 次数と呼ぶと書く。

<a id="ed-25-15"></a>

### 第25章　特殊化順序の向き

`domain-theory-quasi-polish-spaces.md:15,127–136,156,507`　英語版 L15–24・154–164・184–185・556–560　PO L179

L15 で「自明」、L507 で「比較可能」とするが、向きの規約がない。$x\preceq y$ を「$x$ のどの開近傍も $y$ を含む」とする。この関係が反対称なら $T_0$、等号なら $T_1$ である。L127–136 には Scott 開集合で元の順序を特徴づける証明がある。L156 で「したがって Scott 位相の特殊化順序はもとの順序に一致する」と明記すれば、鎖の例につながる。

**修正案**　特殊化順序を開近傍で定義し、Scott 位相と元の順序の関係を L127–136 の証明に結び付ける。

<a id="ed-26-95"></a>

### 第26章　Heyting 代数、フレーム、ロケール

`tripos-topos-forcing-realizability.md:95,111,1280`　英語版 L112–131・1352–1356　PO L451

第26章は「完備Heyting代数」「真理値のロケール」、章末の表は「開集合のフレーム」と呼ぶ。第40章 L383・1034 でもこの用語を使い、第26章 L441・549 では随伴性を具体例で示す。有界束で含意が $a\wedge b\le c\iff a\le(b\Rightarrow c)$ を満たすこと、完備な場合には有限の交わりが任意の結びに分配することを述べる。これがフレームの構造で、ロケールの射は開集合のフレームの準同型と逆向きになると添える。

**修正案**　第40章 L304 の前に Heyting 代数とフレームを定義し、第26章の真理値の説明から参照する。

<a id="ed-26-314"></a>

### 第26章　完全素フィルターの「完全」

`tripos-topos-forcing-realizability.md:314`　英語版 L348–349　PO L980

「完全素フィルターをもたない」という結論だけが出てくる。最大元を含み、最小元を含まず、上方閉で有限の交わりについて閉じた集合 $F$ について、任意の集合 $S$ に対して $\bigvee S\in F$ ならある $s\in S$ が $F$ に属する、と書く。有限の結びだけを見る素性との違いが明確になる。

**修正案**　ロケールの点を述べる前に、完全素フィルターが任意の結びについて満たす条件を示す。

<a id="ed-30-1252"></a>

### 第30章　超積で使うフィルターの生成

`appendix-logic.md:1252–1254,1279–1281`　英語版 L1329–1331・1360–1363　PO L3426

「大きい」集合の条件は説明済みだが、生成の段階が抜けている。$\{A\subseteq I:\exists s\in I\ (C_s\subseteq A)\}$ は空集合を含まないフィルターである。これを包含関係で極大な真のフィルター $U$ に延ばす。$A\notin U$ なら $A$ を加えられないので、ある $B\in U$ が $A$ と交わらず、$I\setminus A\in U$ となる。第17章の条件の集合との混同も避けられる。

**修正案**　有限部分集合の添字集合 $I$ 上で、$C_s$ が生成するフィルターを集合族として書き、極大性から超フィルター性を導く。

<a id="ed-31-495"></a>

### 第31章　閉非有界クラスが閉じている操作

`appendix-set-theory.md:495,514–525`　英語版 L515–524・544–555　PO L1447

「閉非有界クラスを含む」と述べてから、証明で二条件を個別に確かめている。「どの順序数よりも大きい元をもち、その元からなる空でない集合の上限をすべて含む」と先に述べる。集合である部分族に限定すると、クラス全体の上限を取る読み方を防げる。

**修正案**　有限反映の直前に、順序数のクラスが閉非有界であるための二条件を置く。

<a id="ed-37-166"></a>

### 第37章　ベータ簡約基の形

`appendix-lambda-calculus-computability.md:166,173,281`　英語版 L187–188・192–199・320–338　PO L479

「ベータ簡約基を含む」ことが改名で保たれると述べ、証明では「簡約基」と略す。規則の説明でも「実際の簡約基を縮約し」と既知扱いになる。ここでは形と略称だけを与え、捕獲を避ける代入と縮約結果は現行の規則で説明できる。

**修正案**　改名補題より前に、$(\lambda x.B)A$ の形の部分項をベータ簡約基と呼ぶと定める。

<a id="ed-37-721"></a>

### 第37章　原始再帰という操作と原始再帰関数の範囲

`appendix-lambda-calculus-computability.md:721,735,759`　英語版 L859・875・900–904　PO L1998

閉じたラムダ項で再帰を実行できることは示されるが、何を原始再帰的と呼ぶかの境界がない。「ゼロ関数、後者関数、射影を含み、合成と原始再帰で閉じた最小の関数族」と定める。第38章 L1423 が区別する構文符号上の原始再帰性と、それを計算する具体的なラムダ項の両方を残す。

**修正案**　再帰子の節に原始再帰関数の生成規則を補い、第21章 L765 と第38章 L1075 から参照する。

<a id="ed-40-331"></a>

### 第40章　層の定義と、ふるいによる分類子の記述

`appendix-category-theory-realizability.md:331–332,336,347`　英語版 L353–359・363–368・370–389　PO L931

層の圏を例に挙げただけで、何が層か判定できない。開被覆上の局所切断が重なりで一致すれば、もとの開集合上の切断に一意に貼り合わさると説明する。ふるいは対象への射の族で前合成について閉じたもの。被覆に沿って局所的に属する射もすべて含むとき閉ふるいと呼ぶ。L347 を実効トポスの例より前へ移し、開部分集合による記述は位相空間の場合と明示する。

**修正案**　「層」の定義箇所に貼り合わせ条件を置き、位相空間と一般のサイトでの分類子の説明を隣り合わせる。

<a id="ed-order"></a>

## 初出と参照の順を直す　12件

<a id="ed-0-299"></a>

### 序文　第3章を飛ばす読者が戻る箇所

`preface.md:299–300,307–308`　英語版 L364–367・372–374　PO L945

第3章の具体的モデルを後回しにできるとしたまま、共通の第6章でギャップ写像を使う。第6章には参照があるので、序文でも「第3章のうち、ギャップ写像を使う節だけは Cantor 空間と Baire 空間の Borel 同型を読む前に参照する」と範囲を絞る。該当節は第3章 L709 から。

**修正案**　共通の経路に、第6章 L252 の直前で第3章「$\omega$ の無限部分集合」を読む案内を入れる。

<a id="ed-4-192"></a>

### 第4章　集合、符号、符号木に付く三つの順序数

`borel-structure.md:192,293,583–601`　英語版 L197–205・317・617–654　PO L525

「有限のBorelランクをもたない集合」を読む時点で、集合のランクは序文の説明を頼りに復元することになる。$\min\{\alpha\ge 1:A\in\boldsymbol\Sigma^0_\alpha(X)\cup\boldsymbol\Pi^0_\alpha(X)\}$ と書き、符号木の階数と符号のレベルは選んだ符号に付く量だと L583 で対照させる。

**修正案**　Borel 集合を定義した直後に、序文 L57 で予告した集合の Borel ランクを式で再掲する。

<a id="ed-8-220"></a>

### 第8章　「連続還元」の対象の切り替わり

`polish-embeddings-borel-refinements.md:220`　英語版 L263–266　PO L717

第7章 L121 では名前を変換する。ここでは第14章 L29–34 の連続逆像を言う。例えば Cantor 空間の一点集合を、離散二点空間の $\{1\}$ の連続逆像で表せるかを問う。元の位相では不可能だが、その一点と補集合の位相的直和にすれば、Borel 集合を変えずにその点を開閉にでき、特性関数が使える。Borel 構造を保っても還元関係が変わる例になる。

**修正案**　第7章の表現間の還元から集合の還元へ移ると明示し、第14章「Wadge還元可能性」を参照する。

<a id="ed-9-39"></a>

### 第9章　射影階層を学ぶ前の「両義クラス」

`analytic-sets-suslin-schemes.md:39,52–53`　英語版 L44・57–59　PO L217

「射影階層の最初の両義クラス」が何と何の共通部分かは L52 で分かる。先に定理の内容を述べ、式の後で $\boldsymbol\Delta^1_1$ と呼ぶ。階層全体における位置は第10章 L433 への案内にする。

**修正案**　Suslin の定理の導入を「解析的かつ余解析的な集合はちょうど Borel 集合である」とする。

<a id="ed-10-460"></a>

### 第10章　スケールに現れるノルム

`separation-uniformization-lusin-souslin.md:460–466,474,508`　英語版 L526–535・537–546・585–594　PO L1363

写像の型は L461 にある。さらに「ここでのノルムは点に順序数を割り当てる。余解析的ノルムでは、この値の大小を比較する関係にも条件を課す」と添える。第19章「基底，ノルム，分離」が Baire 空間上で示す条件と、ここで引用する一般のポーランド空間上の結果を区別する。

**修正案**　ノルムを順序数値の写像と紹介し、余解析的ノルムの比較条件には第19章 L208–214 を案内する。

<a id="ed-13-26"></a>

### 第13章　合法手を続ければプレイになる条件

`determinacy.md:26–30,36,43,46–48`　英語版 L30–44・46–53・55–58　PO L263

任意の $L$ について接頭辞だけで合法性を決めると、すべての手が合法でも結果が $L$ に入るとは限らない。例えば $L$ を 1 が無限回現れる二進列全体とすれば、0 だけを選び続けられる。空でなく終端節点のない木 $T$ と $L=[T]$ を先に仮定すればこの疑問が生じない。仮定自体は L46–47 にある。

**修正案**　無限ゲームで使う $L=[T]$ と木の仮定を、合法手から勝敗を説明する前に置く。

<a id="ed-15-35"></a>

### 第15章　構文と意味論の参照先

`polish-groups.md:35`　英語版 L46–53　PO L314

現行の `sec:fol-language` は言語と構文の入口で、読者が必要とするのは `sec:fol-satisfaction` である。構文も必要なら「言語と論理式を確認してから、構造と充足関係を復習する」と順に案内する。

**修正案**　「構造と充足関係を復習する」のリンク先を第30章 L754 の「構造，割り当て，充足」にする。

<a id="ed-17-22"></a>

### 第17章　一般の強制概念上のフィルター

`forcing-polish-spaces.md:22–23,128`　英語版 L24–26・136–138　PO L147

L23 では一般の $P$ を扱い、L128 でようやく Cohen 強制法の場合を説明する。第33章 L68 以下に合わせ「空でなく、元より弱い条件をすべて含み、どの二元にも集合内に共通の強化がある」と述べる。$p\le q$ のとき $p$ が強いと先に書く。

**修正案**　ジェネリック性の定義に先立って、フィルターの三条件と順序の向きを示す。

<a id="ed-18-7"></a>

### 第18章　実数直線と Baire 空間のパラメータ

`effective-dst-lightface-hierarchies.md:7,98–99,851–853`　英語版 L5–11・110–112・837–845　PO L129

序文 L107 には自然数列も実数と呼ぶ規約がある。ところが章頭で $\mathbb R$ と特定した後に $\varepsilon:\mathbb N\to\mathbb N$ を実数として使う。「相対化しない細字クラスでは任意の実数パラメータを許さない。相対化する際には Baire 空間の元を一つ固定する」とすれば表示が明確になる。

**修正案**　相対化の注意を冒頭にも置き、細字の定義から除くパラメータと、相対化で固定する列を区別する。

<a id="ed-21-135"></a>

### 第21章　「自明な連続性の法」が返す値

`computable-polish-spaces-tte.md:135–136,149–151`　英語版 L168–171・187–191　PO L504

直前の補題から「定義域内で $p$ と先頭 $k(p,n)$ 項が一致すれば、出力の第 $n$ 座標が一致する」を取り出す。定数写像では入力を一つも読まなくてよいが、定数の値を計算できるとは限らない。第27章 L801・812 の入力点によらない一様な法とも区別できる。

**修正案**　局所的な連続性の法 $k(p,n)$ が保証する一致を述べ、定数写像では $k=0$ と書く。

<a id="ed-24-60"></a>

### 第24章　基準問題の予告と実際の例

`weihrauch-reducibility.md:60`　英語版 L68–70　PO L280

「コンパクト選択」「一意選択」は全巻でこの列挙にしか現れない。問題の入力をどのような名前で与えるかを扱う章なので、L84・195・252 から追える例を先に示す。二語を残す場合は、入力の表現と許される解を確認できる文献の位置を添える。

**修正案**　例の一覧を、自然数上の閉選択、二点からの選択、極限問題など章内で説明する問題に合わせる。

<a id="ed-38-85"></a>

### 第38章　「先ほどの定義」が指す箇所

`appendix-type-two-computation.md:85,539–544`　英語版 L87–97・636–644　PO L259

両者の間に合流性、有限使用性、応答表、合成の議論が入る。「先ほどの定義」では L538 の計算可能点の定義にも読める。「『入力名とType-2実現子』で定めた計算可能な部分写像を考える」と戻り先を明記し、ここでは定義域外の出力に関する注意と連続性の証明を残す。

**修正案**　名前上の部分写像の計算可能性を L85 で定義し、L540 の再掲を節名による参照にする。

<a id="ed-structure"></a>

## 章・節・段落の組み立てを直す　20件

<a id="ed-0-235"></a>

### 序文　「想定する読者」の中の付録案内

`preface.md:235,257–267,283–288,295`　英語版 L293・320–336・346–353・360　PO L732

12付録の一覧のうち、集合論、実効的な構成、圏論の項で順序数、ジャンプ、アセンブリなどの小講義が始まる。初見の読者は「読み進め方」までに別分野の用語をいくつも読むことになる。一覧には目的と参照先を残し、語の説明は用語案内か最初に必要な節へ移す。「自己完結した実装基盤」は「本文で使う構成とその証明を収めた付録」とする。

**修正案**　前提知識の説明の後に「付録の使い方」を独立させ、各項を何を調べるための付録かでそろえる。

<a id="ed-1-508"></a>

### 第1章　基本構成の四つの証明

`polish-spaces.md:508,521,557,836,1359`　英語版 L510・525・561・840・1363　PO L1214

元の距離を制限できる場合、補集合までの距離を使う場合、成分間の距離を決める場合、座標ごとの距離をまとめる場合が同じ見出しに並ぶ。最初の二つを対にすると、開部分空間で距離を作り直す理由が際立つ。共通の証明方針 L518–519 は三項の前に残す。

**修正案**　「基本構成」の下に「閉部分空間と開部分空間」「可算直和」「可算積」の三つの小見出しを立てる。

<a id="ed-3-131"></a>

### 第3章　両空間を比べる表が Baire 空間だけの節に入る

`concrete-cantor-baire-models.md:131,776,780–797,807`　英語版 L143・813・817–835・845　PO L429

L780 は両空間の全体を振り返るが、目次では「Baire空間のモデル」の一部になっている。L807 の比較も一段上げる。二番目の表に「Stern–Brocot 木の道」「最終的に定数とならない道全体 $S$」「有限の L/R 接頭辞」を足すと、直後の $S$ の説明と表が対応する。

**修正案**　「モデルの比較」を Cantor 空間、Baire 空間の各節と同じ階層に上げ、Stern–Brocot の道を比較表に入れる。

<a id="ed-4-263"></a>

### 第4章　Cantor 空間が Baire 空間の小節になっている

`borel-structure.md:263,386,397–403`　英語版 L283・417・430–436　PO L717

L263 は見出しレベル3、L386 はレベル4なので、別の空間での比較が Baire 空間の例の一部に見える。比較表も $\boldsymbol\Sigma^0_2$ の次で $\alpha\ge3$ に飛ぶ。「開集合の可算共通部分」の行を置けば第2段階の双対が見える。

**修正案**　「Cantor空間」を「Baire空間で見る階層」と同じ深さに上げ、比較表に $\boldsymbol\Pi^0_2$ を補う。

<a id="ed-5-39"></a>

### 第5章　逆像による評価とその逆の間に合成の命題が入る

`baire-class-functions.md:39,86,150,166–176,181–193`　英語版 L46・94–98・164・183–195・200–212　PO L187

合成の証明に使うのは定義に沿った帰納法で、逆像の評価を要しない。章に節見出しがないため「定義と基本性質」「開集合の逆像」「逆方向と終域の条件」を置く。L166 は「連続写像を前後に合成しても Baire 類は上がらない」とすると、最小の類まで保存するとの誤読を避けられる。

**修正案**　連続写像との合成を各点極限の命題の直後へ移し、逆像の評価、Dirichlet 関数、逆定理、終域の反例を続ける。

<a id="ed-8-228"></a>

### 第8章　二つの「次の例」の指示先が逆になる

`polish-embeddings-borel-refinements.md:228–229,238,241,248`　英語版 L272–275・284・287–297　PO L738

最初の「次の例」は時間発展を指し、二度目は先に予告した確率過程に戻る。「第一の例では、標本路写像が連続になるコンパクト集合を、その確率が 1 にいくらでも近くなるように取る。第二の例では時間発展を同相写像にする」と並べる。第一の見出しは「大きな確率をもつコンパクト集合上での標本路写像の連続性」とすれば何が連続になるのかを明示できる。

**修正案**　二例を最初に順番どおり紹介し、標本路の例をもう一度予告する L238 は省く。

<a id="ed-12-10"></a>

### 第12章　章の導入と初読案内が重複する

`borel-measures-polish-spaces.md:10,21,27–29,34–35,448`　英語版 L10–18・29–37・39–45・49–53・493–504　PO L216

L10 で章の範囲を述べ、L21 で動機から再出発し、L27 と L34 で証明範囲を説明し直す。条件付き期待値については同じ結果が「可測な因子分解」「可測な因子化」と続く。証明の L448 と序文に合わせ「可測な因子分解」にそろえ、引用の断りも一度にする。

**修正案**　章頭を「章の目的」「前提と引用する定理」「初読で追う結果」の順に一度ずつ述べる。

<a id="ed-16-11"></a>

### 第16章　「SilverとHKLの証明」が実際には予告である

`borel-reducibility-synthesis.md:11–12,47–48,378–387`　英語版 L14–17・70–73・460–472　PO L194

「これまでの」に第19章の実効的なランクが含まれ、初読の読者にも後続章へ「戻る」と指示している。既出の道具とこの先で学ぶ道具を分ける。「Banach空間の事例は任意に読む応用である」は「Banach 空間の応用例は初読では省いてよい」とする。

**修正案**　見出しを「Silver と HKL の証明の見取り図」にし、第18・19章を経て第20章へ進むと案内する。

<a id="ed-16-20"></a>

### 第16章　平滑性を定義する前の表現論の例

`borel-reducibility-synthesis.md:20,31,58,66,101`　英語版 L27–31・40–42・83–93・95–108・137–141　PO L224

読者は還元の定義前に $C^*$ 代数とスペクトル定理を経由し、L31 で既に「平滑である」と判定する。まず $(x,i)$ の印を忘れて $x$ に送る写像を示す。何が完全不変量なのかをつかんだ後なら、表現論の例でも何を分類しているかに集中できる。

**修正案**　同じ実数に二種類の印を付ける L66 の例を導入し、表現論の例を平滑性の定義後へ移す。

<a id="ed-17-824"></a>

### 第17章　「ジェネリック性は位相的である」の後半が測度の議論になる

`forcing-polish-spaces.md:824,844–846,853,1037`　英語版 L895・915–918・925–928・1118–1119　PO L2261

「ジェネリック性は位相的である」の後半で、零集合を避ける点から測度代数上のフィルターを復元する。L853 と L1037 に「接頭辞からの復元」「測度代数上のフィルターの復元」を置くと、逆向きの二つの証明を比較できる。

**修正案**　節名を「範疇と測度によるジェネリック性の特徴づけ」とし、Cohen とランダムの場合に小見出しを置く。

<a id="ed-18-23"></a>

### 第18章　実効記述集合論の三章の案内が重複する

`effective-dst-lightface-hierarchies.md:23–29,47–50,81–86`　英語版 L28–39・56–60・89–98　PO L172

L23 は章別の予告、L47 は目的別の案内、L81 は直前の項目をもう一度章に対応させる。「分類へ進む場合」と「計算へ進む場合」を最初の案内に並べ、三度目は直前の列挙と本章の最初の定義を結ぶ一文に縮める。

**修正案**　第18〜20章の分担は冒頭に一度示し、読者別の進み方をそこへ統合する。

<a id="ed-19-5"></a>

### 第19章　階数の章が計算可能解析の説明から始まる

`effective-dst-ranks-effective-refinements.md:5–14,26–33,38–52,1312`　英語版 L5–14・27–38・41–61・1422–1431　PO L174

現在は名前の空間の議論を経てから L38 で前章との関係を説明する。冒頭で第20章の二分法へ進む経路と、第21章以降の計算可能解析へ進む経路を示す。L1312 の「次の計算を扱う章」は「第21章以降の計算可能解析」とすれば、直後の第20章と混同しない。

**修正案**　章頭に階数と符号の役割を置き、Cauchy 表現による逆像の説明は L1312 の応用節へ移す。

<a id="ed-23-7"></a>

### 第23章　章末の比較表に弱2ランダム性がない

`algorithmic-randomness.md:7,38,71,491–497`　英語版 L5–12・35–46・81・511–517　PO L125

冒頭で比較を約束した三概念のうち弱2だけがなく、別枠のランダム強制法が入る。強制法の行を残し「実効的に与えられた零 $G_\delta$ 集合」「弱2ランダムな点」の行を加える。列名は「回避条件を満たす点」とし、三概念の含意の順で並べる。Schnorr の行は[テストと点の定義](#ja-23-58)の修正に合わせる。

**修正案**　章末表に弱2ランダム性の行を加え、「3つの形」と「ジェネリックな点」を書き換える。

<a id="ed-23-12"></a>

### 第23章　一つの節に埋もれた二つの分離証明

`algorithmic-randomness.md:12,86,191,318,386`　英語版 L16・96・206・333・403　PO L136

章全体が「ランダム性テストと零集合の回避」の一節に収まる。L86 からの列挙は万能テストの準備、L191 からは弱2ランダム性との違いを示す。L318 で必要になる計算可能点の構成を分け、L386 以降の可算性と絞り込みがもう一方の分離に使われると示す。

**修正案**　テストの定義と含意に続き、万能テスト、弱2との分離、計算可能点の構成、Schnorr との分離に小見出しを置く。

<a id="ed-25-496"></a>

### 第25章　比較表の列ごとの基準がそろわない

`domain-theory-quasi-polish-spaces.md:496–500`　英語版 L546–550　PO L1457

「TTE／Cauchy表現」「Scott領域」「統一的」では何を比較すればよいか分からない。「Scott領域」はこの一セルにしか出ない。特殊化順序は順に「等号」「もとの dcpo の順序」「等号とは限らない」とする。最後の列は外し、表現の比較を後続の基底による近似の説明へつなぐ。

**修正案**　「順序」を「特殊化順序」に変え、表現、空間のクラス、形容詞が混在する「計算可能性」列を整理する。

<a id="ed-27-860"></a>

### 第27章　零点の選択の節に章の総括と展望が入る

`inside-effective-topos.md:860,948–951,955,977–982`　英語版 L827・916–919・923–926・940–948　PO L2197

L951 までで部分アセンブリについての注意が終わる。以後は TTE との対応を振り返り、外部の研究へ移る。「関数添字からの選択」の下に残すと、どこまでが直前の定理の帰結か分かりにくい。L978 で Lawvere–Tierney 位相を局所作用素とも呼ぶと述べ、L982 での呼び替えをつなぐ。

**修正案**　L955 からを「名前と添字の違い」、L977 からを「局所作用素と還元可能性」として独立させる。

<a id="ed-29-6"></a>

### 第29章　冒頭から「零次元」の節を探せない

`appendix-metric-spaces.md:6,171,176,245–247`　英語版 L3–11・184・186–189・269–272　PO L59

案内が Choquet の議論に使う細分で終わる。「最後に、可分距離化可能空間で、開閉集合からなる開基の存在を三つの次元の言葉で特徴づける」と加えると、第1章の列空間から戻る読者が目的の節を選べる。

**修正案**　付録の案内に、開閉基と三つの次元の関係を扱うことを一文加える。

<a id="ed-32-6"></a>

### 第32章　強制法から独立に読むための仮定

`appendix-internal-models.md:6,25–26`　英語版 L3–6・28–32　PO L87

L6 は強制法から独立に進めると宣言するが、L25 ではまだ指定されていない「考えている強制法の構成」で前提を決める。「以下で扱う構成ごとに、そこで使う公理と公理図式の該当する事例をすべて含む有限断片を取る」とし、第33章の強制法は適用例にする。

**修正案**　「十分大きい有限断片」を各構成が必要とする公理と公理図式の事例で規定する。

<a id="ed-33-899"></a>

### 第33章　ZF の公理を追う途中で強制定理の応用に戻る

`appendix-forcing.md:899,1132–1134,1144–1154,1158`　英語版 L917・1153–1157・1163–1182・1184　PO L2324

分出、冪集合とこの先の証明順を予告した直後に、ポーランド空間への応用が割り込む。真理と強制を結んだ直後に応用を置けば、L1132 から L1158 の分出の証明へそのまま進める。移動時には第17章の対応する原理と稠密集合の所属仮定も照合する。

**修正案**　稠密性を使う実用的な原理を、強制定理をまとめる節の末尾、L899 の前へ移す。

<a id="ed-34-946"></a>

### 第34章　次章の予告の後に証明の結論が残る

`appendix-borel-absoluteness.md:946–947,958–966`　英語版 L987–988・991–1008　PO L2406

次章の測度の同定まで先に案内してから「内部の枝が存在しないことから」と直前の証明へ戻っている。対象がモデルに属する空でない部分集合であることを明記してその場で結ぶ。L960–961 の同じ節への二度の参照は一つにまとめる。

**修正案**　内部の枝、極小元、階数を結ぶ L966 を証明直後へ移し、第35章の予告を最後に置く。

<a id="ed-wording"></a>

## 用語と日本語の表現を直す　23件

<a id="ed-0-253"></a>

### 序文　「スカラー入力」「条件付き期待値の入力」

`preface.md:253,310`　英語版 L312–318・376–389　PO L785

「スカラー入力として」「外部から用いる」では、値を与えるのか定理を引用するのか分かりにくい。「測度の分解では、指示関数の条件付き期待値を、基底空間上の実数値関数と射影との合成で表す。ここでは条件付き期待値の存在と可測な因子分解の定理を引用する」とする。L310 も「分解定理で引用する結果」に直す。

**修正案**　条件付き期待値をどの関数に適用し、何が得られるのかを第12章 L447–450 に沿って書く。

<a id="ed-2-401"></a>

### 第2章　「開かつ閉スキーム」が何を分割するか

`cantor-baire-space.md:401,413–423`　英語版 L418・430–440　PO L1208

「開かつ閉スキームの補題」は用語集にある名称なので保つ。「木の各節点に開閉集合を割り当て、子に割り当てた集合で親の集合を分割する」と先に述べれば、どの対象が開かつ閉なのかが読める。直径の条件は補題の中に残す。

**修正案**　節名を「開閉集合による分割と位相的特徴づけ」とし、補題名の直前で分割の仕方を説明する。

<a id="ed-6-312"></a>

### 第6章　点の全単射と集合族の同型

`perfect-sets-standard-borel-coding.md:312–318,328,340`　英語版 L337–346・350–354・363–367　PO L942

$\Phi$ の入力は Cantor 空間の点であり、L314–316 が扱う $B$ は Baire 空間の部分集合である。「したがって $\Phi$ は Borel 同型であり、$B\mapsto\Phi^{-1}(B)$ が両空間の Borel $\sigma$-代数の間の同型を与える」とする。L328 で部分空間の Borel 集合が全体の Borel 集合と部分空間との共通部分であることも補う。

**修正案**　「$\Phi$ は Borel $\sigma$-代数の同型」を、点の写像と逆像写像を区別した文に直す。

<a id="ed-7-12"></a>

### 第7章　Cauchy 名が指定する点列とその極限

`cauchy-names-polish-representations.md:12–19,39–45,117–118`　英語版 L14–29・49–59・136–150　PO L125

「固定した可算稠密集合による速い近似過程を点にもつCauchy名の空間」では、名が点なのか近似点が名なのかつかみにくい。「可算稠密集合の点に番号を付ける。番号の列 $p$ が指定する点列が次の節の Cauchy 条件を満たすとき、$p$ をその極限の Cauchy 名と呼ぶ。$\rho_X$ は各名をその極限に送る」と予告し、正確な不等式は L40–42 に残す。

**修正案**　Cauchy 名、近似点列、極限の三つを、何を何に送るかの順に言い換える。

<a id="ed-11-29"></a>

### 第11章　「Cantor実数」の指すもの

`standard-borel-classification-closed-sets.md:29`　英語版 L35–47　PO L250

「Cantor実数」はこの箇所だけの呼び方で、実数直線内の Cantor 集合を介するかのようにも読める。直後に作るのは各基本開集合への所属を表す二進列なので、「開基への所属を二進列に記録する」でもよい。

**修正案**　符号化の見出しを「$X$ の点を Cantor 空間の点で符号化する」とする。

<a id="ed-16-48"></a>

### 第16章　「可算分類」のどこが可算か

`borel-reducibility-synthesis.md:48,404,538`　英語版 L72–73・490–491・643–648　PO L303

「可算分類」だけでは、同値類の数が可算なのか、各同値類が可算なのか、可算構造を不変量に使うのか決まらない。L404 の可算 Borel 同値関係と L538 の可算構造による分類可能性を言葉でも分ける。

**修正案**　章の目標を「平滑性、可算構造による分類可能性、さらに強い障害を区別する」と書く。

<a id="ed-17-377"></a>

### 第17章　「ランダムフィルターの和」で何の和を取るのか

`forcing-polish-spaces.md:377,380,420,1119`　英語版 L406–411・454–461・1221–1224　PO L1108

$G$ の元は測度代数の条件である。L380 の $r_G=\bigcup_n s_n$ で合わせるのは、各長さで $G$ が選ぶ円筒条件に対応する有限列 $s_n$ である。証明を読み返すときにも、何を復元する補題かが表題から分かる。

**修正案**　補題と二つの再引用を「円筒条件からのランダム実数の復元」にそろえる。

<a id="ed-20-123"></a>

### 第20章　閉表示と閉表現

`effective-dst-gandy-harrington-dichotomies.md:123,231,258,414,797`　英語版 L128–129・251–256・263–277・462–464・898–911　PO L449

特に L414 では同じ段落に「解析的表現」と「閉表現」があり、どの表示で元の空間に戻すかが見えにくい。L797 が参照する「Baire空間における閉表示」の名称を使う。第21章の名前による表現とも区別しやすい。

**修正案**　同じ closed presentation を指す「閉集合による表示」「閉表現」を、第8章 L152 の「閉表示」にそろえる。

<a id="ed-21-206"></a>

### 第21章　「有限使用性の性質」

`computable-polish-spaces-tte.md:206,863,923,965,970`　英語版 L251–254・999–1001・1071–1074・1126–1128・1134–1138　PO L706

用語集の「有限使用性」で性質を表している。切片の証明なら「補助オラクルを固定すると、有限使用性により切片の実現子は連続である」とできる。どのオラクルを固定したかは残す。

**修正案**　重複する「性質」を取り、L206 と同じく「有限使用性により」とする。

<a id="ed-21-616"></a>

### 第21章　見出しの「直和」と本文の「余積」

`computable-polish-spaces-tte.md:616,650,658`　英語版 L694・736–744・746　PO L1790

見出しだけが「直和」で、英語の三箇所はいずれも coproduct である。この節では名前にタグを付ける余積を扱う。第1章で位相的直和と呼ぶ箇所まで一律に変える必要はない。

**修正案**　見出しを「積・余積・部分空間」に直し、本文と判定規準の名称に合わせる。

<a id="ed-22-446"></a>

### 第22章　開集合の測度を「一様に計算する」結果の形式

`computable-analysis.md:446,456–457,509–514,655–657`　英語版 L477・487–489・542–547・691–693　PO L1205

「列挙された開集合の測度を一様に計算する」とだけ書くと、L655 の不可能性と衝突して見える。「有限個の円筒集合の和集合の測度は正確に求められる。これを使い、列挙で与えられた開集合の測度に下から収束する単調な有理数列を一様に計算する」とする。速い Cauchy 名を得るという主張には収束の速さの情報も必要になる。

**修正案**　見出しを「Cantor 空間の開集合の測度」とし、導入で下からの近似を出力すると明示する。

<a id="ed-23-5"></a>

### 第23章　「計算可能ポーランド測度」

`algorithmic-randomness.md:5,47–48`　英語版 L5–12・55–59　PO L125

「ポーランド」が何を修飾するのか曖昧である。L47–48 の一般化の説明に合わせる。第24章 L349 にある「計算可能Polish空間」も、空間の名称を「計算可能ポーランド空間」とする。

**修正案**　「計算可能ポーランド空間上の計算可能な確率測度」に直し、空間と測度の仮定を分ける。

<a id="ed-27-602"></a>

### 第27章　大域元と大域要素

`inside-effective-topos.md:602`　英語版 L568–571　PO L1555

いずれも global element であり、意味は終対象からの射である。例えば「大域要素」にそろえて L602 から第40章の $1\to A$ という説明を案内する。採用する訳を用語集にも記録する。

**修正案**　第27章の「大域元」と第40章 L348・372 の「大域要素」を統一する。

<a id="ed-28-18"></a>

### 第28章　展望だけに現れる「解析階層」

`outlook.md:18,47,113`　英語版 L20–22・56–57・169–174　PO L74

「解析階層」はここだけに現れ、解析集合の階層か、実効的な階層かを判別しにくい。英語の Analytic and Borel hierarchies も意図を確認してそろえる。L18 の「基礎となる圏」も、射を決めずに複数の理論を見渡す文脈では L113 と同じ「共通の舞台」が自然である。

**修正案**　L47 と第10章 L433 に合わせ、古典的な階層を振り返る L113 は「Borel 階層と射影階層」とする。

<a id="ed-30-1996"></a>

### 第30章　見出しに重なった修飾語

`appendix-logic.md:1996,1999,2038`　英語版 L2137・2139–2152・2175　PO L5383

graph witness の説明的な訳をそのまま見出しにすると、「定める」「満たす」が続き、何をする節か読みにくい。どの論理式を満たす値を取るか、なぜ一意性が必要かは L1999 以下に残す。本文で使う説明的な訳の変更までは要しない。

**修正案**　「モデルの拡大と関数のグラフを定める条件を満たす値」を「モデルの拡大と関数値の指定」に縮める。

<a id="ed-35-6"></a>

### 第35章　「測度公理と外部測度との比較」で比較するもの

`appendix-measure-absoluteness.md:6,8,1346,1385–1386,1627–1628`　英語版 L3–6・8–9・1384–1385・1425–1427・1674–1680　PO L53

「外部測度」は外測度とも紛らわしい。L1628 の仮定に合わせ「最後に、測度の公理を値のグラフに対する条件として表す。内部での可算加法性や円筒集合の値などを仮定し、モデルの外での Borel 測度と値が一致することを示す」とする。英語の verify the measure laws も、何が仮定かを確かめてそろえる。

**修正案**　章頭で、内部で課す公理と、モデルの内外で比較する測度の値を分ける。

<a id="ed-36-16"></a>

### 第36章　点とフィルターのどちらを復元するのか

`appendix-random-forcing.md:16,798,882–884,1229–1234`　英語版 L17–18・824・917–919・1258–1263　PO L111

「点の回復」から「フィルターの回復」へ切り替わる。「ジェネリックフィルターから得た点は元のフィルターを定める。逆に、モデル内で符号化された Borel 零集合をすべて避ける点からはジェネリックフィルターが得られ、名前を評価すると元の点に戻る」とすると、二つの結果を見分けられる。

**修正案**　「回復」「復元」を「復元」にそろえ、冒頭で $G_{r_G}=G$ と $\dot r^{G_r}=r$ の二方向を説明する。

<a id="ed-38-11"></a>

### 第38章　「特殊化」を何に施すのか

`appendix-type-two-computation.md:11–12,208,1184,1238`　英語版 L7–14・252・1370・1429　PO L90

「有限使用」「特殊化」「一様な特殊化」と列挙すると、L208 と L1184 のどこを参照すればよいか分かりにくい。「特殊化」を残すなら「与えられた添字を引数として固定したプログラムを一様に作る」と操作を先に述べる。

**修正案**　第38章と第39章 L8 の案内で、節名に合わせ「有限使用性」「プログラムの引数の固定」を使う。

<a id="ed-38-24"></a>

### 第38章　既出の領域理論を「後の」とする案内

`appendix-type-two-computation.md:24–25`　英語版 L25–29　PO L128

領域理論は第25章で、ここは付録である。「オラクルテープ」「機械部品」を介さず「評価中に、固定した入力関数 $a$ の値 $a(n)$ を問い合わせられる」と書けば計算規則が分かる。領域表現との比較を残すなら第25章 L510 へ案内する。

**修正案**　「後の領域理論」を削り、入力関数に問い合わせるという説明で段落を結ぶ。

<a id="ed-38-225"></a>

### 第38章　応答表と簡約記録が一つの証明書に見える

`appendix-type-two-computation.md:225,233–235,264–266`　英語版 L272・280–283・315–321　PO L662

実際の検査は表 $t$ と証明書 $c$ を別々に受け取る。$t$ は問い合わせ先と答えの対、$c$ は簡約の各段階の始点と終点をなす項の対を並べたものである。第37章 L1858 の簡約記録に何を追加して検査するかを明示する。

**修正案**　「入力の答えを記録した証明書」を「入力応答表と簡約記録」に変え、二つのリストの中身を書く。

<a id="ed-38-1427"></a>

### 第38章　「逆Curry化」と「非カリー化」が同じ操作を指す

`appendix-type-two-computation.md:1427–1428,1442`　英語版 L1624–1635・1639–1648　PO L3874

第40章 L245 に転置としての定義がある。ここで必要なのは記号と操作の対応である。L1406–1407 の例のように $E$ を評価器、$L$ と $R$ を名前の射影に取る。すると第3の式は、対の名前から二つの名前 $z$ と $x$ を取り出し、$Q(z)$ と $x$ を各座標で対にして評価器に渡す操作を表す。第39章 L162 も同じ呼称を使う。

**修正案**　第21章 L932・937 の「Curry化／逆Curry化」と第38・39章の「カリー化／非カリー化」をそろえ、第3の変換を名前の操作として説明する。

<a id="ed-39-17"></a>

### 第39章　案内と実際の節名のずれ

`appendix-effective-computational-constructions.md:17–18,23,3082`　英語版 L15–20・25・3200　PO L65

章内を引くための案内で同じ対象に別の訳語を使っている。被覆の細分を扱う第29章との違いも、どの精密化を扱うかを見出しどおり書けば伝わる。

**修正案**　「計量的テスト」「グラフと細分」を、見出しの「計量的検査」「グラフと実効的な精密化」に合わせる。

<a id="ed-39-25"></a>

### 第39章　「有理数検査」は有理性の判定に読める

`appendix-effective-computational-constructions.md:25,38–40,62–64,81–84`　英語版 L27・34–44・67–70・90–94　PO L85

どの入力でも停止するのは、固定した段階での有理数の不等式の判定である。成功する段階の探索は、見つからなければ数値を返さない。この区別を見出しにも出すと、Cauchy 名が表す実数の有理性を判定するという誤読も防げる。

**修正案**　節名を「有理球への所属を調べる段階ごとの検査」、命題名を「各段階の有理不等式の判定」にする。

<a id="coverage"></a>

## 本文から Lean への対応が途切れた箇所

13章にまたがる33箇所のうち、定理1件と散文12件に対応がなく、散文20件では一部だけに対応がある。各項目の数字は英語原文で検出した段落・定理の先頭行。対応が途切れた理由には見出しや注記の境界もある。

<a id="lean-38"></a>

### 第38章 `appendix-type-two-computation.md`　未対応 526

応答表を扱う `inputCertificateTerm_code` と `inputCertificateTerm_accepts_iff` の booklink 題名を `Checking certificates with an answer table by a lambda term` に直す。英語版526行目・日本語版442行目に両宣言を結び、有界検査の `boundedInputTerm_apply` は英語版1046行目・日本語版903行目に残す。

現状では3宣言とも有界検査に結び付く。応答表の2宣言の題名だけを一時データ上で差し替えて再照合し、上記の投影先を確認した。原稿と Lean の現状を集計した表にはこの試行を含めていない。

照合先　`LambdaInputCertificateChecker.lean:295,297,332,334` / `LambdaAnswerAgreement.lean:511`

<a id="lean-4"></a>

### 第4章 `borel-structure.md`　未対応 578, 583, 585, 587, 590, 603, 606, 608, 611, 614　部分対応 570

リストの全単射、外部記録の各ラベル、補集合の例、葉・和・補の評価と根の値を個別に対応させる。数値列と節点ラベルの変換に不足する等式は補う。

照合先　`BorelExpressionEvaluation.lean:34,69,78,93` / `BorelExpressionCodeComparison.lean:172,328`

<a id="lean-18"></a>

### 第18章 `effective-dst-lightface-hierarchies.md`　未対応 259　部分対応 264

木から実効閉集合を得る向きと逆向きの冒頭を分けて結ぶ。逆向きの列挙する族が空の場合と空でない場合の分岐は維持する。

照合先　`EffectiveClosedTreeRepresentation.lean:100` relativelyEffectivelyClosed_iff_recursive_tree

<a id="lean-27"></a>

### 第27章 `inside-effective-topos.md`　未対応 176

名前の全域性と表現の定義域の説明を実現関係に結ぶ。射・恒等・合成の段落にも対応する宣言を個別に付ける。

照合先　`LambdaComputablePointAssemblies.lean:197,263,276,282`

<a id="lean-34"></a>

### 第34章 `appendix-borel-absoluteness.md`　部分対応 1194

数値対のグラフを取り出す証明冒頭を listCodeGraph_mem に結ぶ。

照合先　`SetTheoryInternalListCodes.lean:132,139`

<a id="lean-33"></a>

### 第33章 `appendix-forcing.md`　部分対応 277, 453, 621, 660

和集合の名前に使う関係、名前の対の導入、強制表の前提、最小不動点の論理式をそれぞれ対応させる。

照合先　`ForcingAtomicTables.lean:110,188` / `ForcingAtomicGlobalDefinability.lean:68`

<a id="lean-12"></a>

### 第12章 `borel-measures-polish-spaces.md`　部分対応 144, 303, 1269

弱収束の列による判定、精密化から戻す恒等写像の連続性、反鎖と ccc の定義を分けて結ぶ。

照合先　`BorelMeasureProse.lean:69` / `MeasureAlgebra.lean:387`

<a id="lean-10"></a>

### 第10章 `separation-uniformization-lusin-souslin.md`　部分対応 223

一意化の最後に第一射影を合成する一文を証明の抜粋に含める。

照合先　`JankovVonNeumannUniformization.lean:53`

<a id="lean-19"></a>

### 第19章 `effective-dst-ranks-effective-refinements.md`　部分対応 1907

Cantor 空間の有限分岐とコンパクト性の使用を段階判定の証明に結び、一般の Baire 空間に関する注意と分ける。

照合先　`LambdaCantorStageDecision.lean:269`

<a id="lean-37"></a>

### 第37章 `appendix-lambda-calculus-computability.md`　部分対応 988, 1452, 1527

対の復号における 0、復号後の符号、反復回数の各証明末尾が抜粋に収まるようにする。

照合先　`LambdaNumericalPairing.lean:144,161` / `LambdaSyntaxCoding.lean:77,116–126` / `LambdaSyntaxInspection.lean:97,129`

<a id="lean-40"></a>

### 第40章 `appendix-category-theory-realizability.md`　部分対応 408, 623

文脈の変数への依存を命題の定義へ、K₁ の添字の節参照を適用の定義へ接続し、一般トポスの外部結果と分ける。

照合先　`CategoryVocabulary.lean:749` PropositionInContext / `LambdaIndexPCA.lean:50` App

<a id="lean-1"></a>

### 第1章 `polish-spaces.md`　部分対応 2196, 2773

Alexandrov の順方向の見出しとメタデータを本文と分け、外部の Anderson–Kadec の引用だけを別扱いにする。局所的な帰結との境界を確認する。

照合先　`PolishSpaces.lean:1898,2055`

<a id="lean-2"></a>

### 第2章 `cantor-baire-space.md`　部分対応 48

文字と長さ 1 の列の同一視を有限列の定義に結び、呼称だけの文を区別する。

照合先　`CantorBaireSpace.lean:60,118,129` wordRepeat / prefixOfSeq_singleton

<a id="evidence"></a>

## Lean との照合と検査結果

日本語版の章一覧にある序文、本文28章、付録12章を対象とした。英語原文から PO を介して日本語へ投影した 6,211 件の booklink はすべて対応先が見つかった。この数は宣言から本文へたどれるリンク数である。逆に本文の各段落を起点にすると、定理1件と散文12件に対応がなく、散文20件は部分対応だった。第38章の例のように、別の定理への誤対応も解決済みのリンクとして数えられる。

Lean の集約モジュールから、配下の 1,143 ファイルすべてに import が到達する。章別の照合では集約ファイルのほか、実際に構成や証明のあるファイルを確認した。第28章は全体が展望で、対象外の散文25件を別に数えた。第17章の外部入力や第27章の内部原理の紹介は、ここで独立に証明した結果とは区別した。

### 章ごとの確認内容

「主張」「散文」は全文が対応する単位数。「対象外」は主張と散文を合わせた数。「未・部分」は未対応と部分対応の合計で、数字から各章の該当箇所へ移れる。

| 章                                                  | 確認した構成・証明                                                        | Lean の代表箇所                                                                                                                                                           | リンク | 主張 | 散文 | 対象外 |      未・部分 |
| --------------------------------------------------- | ------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -----: | ---: | ---: | -----: | ------------: |
| 序文                                                | 有理数・無理数の複雑さ、閉集合の指示関数、入力 0 の停止集合               | `PrefaceScopeFacts.lean:32,66,87,128` / `LambdaZeroInputHalting.lean:86,113`                                                                                              |      9 |    0 |    5 |    106 |             0 |
| 1　ポーランド空間                                   | Baire の縮小球、Alexandrov の両方向、有理数が Gδ でないこと               | `PolishSpaces.lean:1507,1898,2055,2279`                                                                                                                                   |     55 |    9 |   56 |     16 |  [2](#lean-1) |
| 2　Cantor空間とBaire空間                            | 可変分岐を二進列で符号化する構成と非全有界な分割                          | `CantorBaireSpace.lean:2372,2442,2978,4199`                                                                                                                               |     51 |    9 |   47 |     16 |  [1](#lean-2) |
| 3　Cantor空間とBaire空間の具体的モデル              | 連分数の円筒と逆写像、Stern–Brocot 符号                                   | `ConcreteCantorBaireModels.lean:2095,2351,3234,10813`                                                                                                                     |     96 |    5 |   69 |     16 |             0 |
| 4　Borel構造                                        | 有限階層の標準形と符号の子の再番号付け                                    | `FiniteBorelNormalForm.lean:271,393` / `BorelExpressionCodeComparison.lean:118,132,172`                                                                                   |     65 |    7 |   54 |     10 | [11](#lean-4) |
| 5　Baire類の関数                                    | 開集合の逆像評価と離散値域の反例。実数値の逆向きは引用                    | `BaireClassFunctions.lean:161,273,517`                                                                                                                                    |     15 |    8 |   11 |      9 |             0 |
| 6　完全集合と標準Borel符号化                        | 導集合の反復と可算部分の貼り替え                                          | `CantorBendixsonStages.lean:87,184` / `CantorBaireBorelIsomorphism.lean:227,321`                                                                                          |     66 |    4 |   26 |     12 |             0 |
| 7　Cauchy名とポーランド空間の表現                   | 閉集合へのレトラクション、許容性、二進・符号付き桁表現                    | `CauchyNamesPolishRepresentations.lean:328,966` / `BinaryRepresentations.lean:231` / `SignedDigitRepresentations.lean:165`                                                |     45 |    3 |   24 |     10 |             0 |
| 8　ポーランド空間の埋め込みとBorel構造を保つ精密化  | 零次元閉表示、位相の再精密化、経路の制御                                  | `ZeroDimensionalClosedPresentation.lean:52` / `PolishRefinementSigmaAlgebra.lean:97` / `StochasticPathControl.lean:99`                                                    |     39 |    8 |   23 |     14 |             0 |
| 9　解析集合とSuslinスキーム                         | 正則 Suslin スキームの縮小と射影表示                                      | `RegularSuslinSchemes.lean:234,333,365`                                                                                                                                   |     38 |    7 |   31 |     10 |             0 |
| 10　分離，一意化，Lusin--Suslin                     | ランク分離、射影による選択、単射像。近藤の尺度の入力は引用                | `LusinRankSeparation.lean:194` / `JankovVonNeumannUniformization.lean:53` / `KondoUniformization.lean:86` / `SeparationUniformizationLusinSuslin.lean:360`                |     69 |    6 |   44 |     26 | [1](#lean-10) |
| 11　標準Borel空間の分類と閉集合の空間               | 非 Borel 集合の移送、Effros 空間とコンパクト集合の符号                    | `AnalyticNonBorelTransport.lean:140` / `EffrosBorel.lean:126,193` / `EffrosBorelCompact.lean:166`                                                                         |     44 |    4 |   26 |      6 |             0 |
| 12　ポーランド空間上のBorel測度                     | 緊密性、末尾事象、0–1 法則、測度代数の比較                                | `ProkhorovHilbert.lean:320` / `KolmogorovTail.lean:141` / `HewittSavage.lean:321` / `FiniteMeasureAlgebraInvariant.lean:257`                                              |    145 |   20 |   90 |     19 | [3](#lean-12) |
| 13　決定性                                          | 被覆ゲームの履歴数と幾何級数、Banach–Mazur ゲーム。決定性の外部入力を区別 | `HarringtonCoveringGame.lean:108,151,233` / `BanachMazurGame.lean:147`                                                                                                    |    170 |   32 |  117 |     48 |             0 |
| 14　Wadge階層                                       | Hausdorff 層の極限段階、Martin–Monk、粗い次数                             | `HausdorffBoundary.lean:189` / `MartinMonkArray.lean:195` / `MartinMonkFlip.lean:85` / `MartinMonk.lean:112` / `WadgeHierarchy.lean:460`                                  |     84 |   13 |   54 |     17 |             0 |
| 15　ポーランド群                                    | 論理作用、可算構造の符号、乱流性からの帰結                                | `LogicActions.lean:250,283` / `LopezEscobarInduction.lean:258` / `PolishGroupScopeFacts.lean:354`                                                                         |    152 |   16 |   87 |     53 |             0 |
| 16　Borel還元可能性：総合                           | 作用素のパラメータ付けと E₀ の非平滑性                                    | `CompactOperatorStandardBorel.lean:35,97` / `E0Nonsmooth.lean:125,180`                                                                                                    |     85 |    5 |   30 |     33 |             0 |
| 17　強制法とポーランド空間                          | Cohen・ランダム実数、外部の基底定理を仮定した Shoenfield、Vitali 選択     | `CohenGenericCharacterization.lean:154` / `RandomGenericReals.lean:279,312` / `ShoenfieldBasisBridge.lean:106` / `VitaliSelectors.lean:239`                               |    190 |   34 |   92 |     34 |             0 |
| 18　実効記述集合論：細字階層                        | 実効閉集合と再帰木、有限検査、パラメータの統合                            | `EffectiveClosedTreeRepresentation.lean:100` / `LambdaRecursiveTrees.lean:227` / `LambdaProjectiveRelativization.lean:161`                                                |    213 |   43 |  119 |     26 | [2](#lean-18) |
| 19　実効記述集合論：階数・Borel符号・実効的な精密化 | 階数、超算術性、Cantor 段階、Lusin–Suslin の像                            | `LambdaDeltaOneHyperarithmetic.lean:122,155` / `LambdaLusinSuslinImages.lean:347,491`                                                                                     |    242 |   54 |  134 |     22 | [1](#lean-19) |
| 20　実効記述集合論：Gandy–Harrington位相と二分法    | 固定パラメータの開基、Silver 分裂、HKL の移送                             | `LambdaGHTopology.lean:56` / `LambdaSilverSplitting.lean:83` / `HKLPolishTransport.lean:81,161`                                                                           |    164 |   19 |   71 |     12 |             0 |
| 21　TTEと計算可能ポーランド空間                     | Cauchy 名の定義域、基本球の抽出と逆像、符号付き桁                         | `LambdaCauchyDomain.lean:351` / `LambdaEffectiveBallEnumeration.lean:144,311` / `LambdaSignedDigitAddition.lean:172`                                                      |    221 |   33 |  148 |     13 |             0 |
| 22　計算可能解析：コンパクト性，測度，積分          | 有限ネット、上限、開集合の和、積分と裾の反例                              | `LambdaCompactCovers.lean:205` / `LambdaComputableSuprema.lean:188` / `LambdaMeasuredOpenOperations.lean:81` / `LambdaHaltingIntegral.lean:528`                           |    147 |   30 |   98 |      7 |             0 |
| 23　アルゴリズム的ランダム性                        | 普遍テスト、弱 2 ランダム性、Schnorr テストからの分離                     | `LambdaRandomnessTests.lean:153,170,333` / `LambdaSchnorrSeparation.lean:258`                                                                                             |     91 |   14 |   34 |      5 |             0 |
| 24　Weihrauch還元                                   | 通常還元と強還元、自然数上の閉選択、極限と並列化                          | `LambdaWeihrauchChoice.lean:273` / `LambdaWeihrauchDegrees.lean:48,609`                                                                                                   |     54 |    5 |   24 |     16 |             0 |
| 25　領域理論と準ポーランド空間                      | 区間領域、Scott 位相、非対称な距離、基底鎖と表現                          | `DomainIntervals.lean:38` / `DomainCoverage.lean:157` / `PowersetQuasiMetric.lean:19` / `DomainRealFunctionSpace.lean:57`                                                 |     99 |   12 |   47 |     20 |             0 |
| 26　トライポスからトポスへ：強制法と実現可能性      | Boole 値の移送、空ファイバーと随伴、等化子、分類子、Curry 化              | `ForcingBooleanValues.lean:268` / `LambdaRealizerAbstraction.lean:129` / `LambdaRealizabilityTripos.lean:244` / `LambdaRealizabilityEqualizers.lean:135`                  |    188 |   18 |   99 |     20 |             0 |
| 27　実効トポスの内部                                | 名前から添字への変換、積、零点選択の有限使用性と自己参照                  | `LambdaComputablePointAssemblies.lean:263` / `LambdaAssemblyProducts.lean:229` / `LambdaZeroSelection.lean:263` / `LambdaIndexedZeroSelection.lean:377`                   |     99 |   22 |   57 |     22 | [1](#lean-27) |
| 28　展望                                            | 展望の引用範囲、作用素環の分類と乱流性。独自の証明を掲げない解説          | 外部文献。独立した Lean 対応なし                                                                                                                                          |      0 |    0 |    0 |     25 |             0 |
| 29　距離と位相                                      | 開閉基と三種類の次元条件、空空間、可算な開閉分割                          | `ClopenPartitionRefinement.lean:57,137,181,220` / `CoveringDimension.lean:52`                                                                                             |     44 |   11 |   19 |     10 |             0 |
| 30　論理                                            | 代入、充足、自然演繹、Henkin モデル、基数評価、関数消去、算術への外部入力 | `FirstOrderNamedAlpha.lean:309` / `FirstOrderTermModel.lean:128` / `FirstOrderSkolemCardinality.lean:126` / `FirstOrderFunctionSubstitution.lean:90`                      |    414 |   69 |  248 |     18 |             0 |
| 31　集合論                                          | 超限再帰、順序数の冪、有限反映、宇宙の高さ                                | `SetTheoryTransfiniteRecursion.lean:160` / `SetTheoryOrdinalArithmetic.lean:153` / `SetTheoryFiniteReflection.lean:139` / `SetTheoryUniverseInaccessible.lean:74`         |    249 |    9 |   89 |     10 |             0 |
| 32　推移的モデルと内部構成                          | 再帰値の比較、可算崩壊、Hartogs 上界と選択による列挙                      | `SetTheoryRecursiveClosure.lean:77` / `SetTheoryCountableCollapse.lean:130` / `SetTheoryInternalHartogs.lean:35` / `SetTheoryChoiceEnumeration.lean:113`                  |    179 |   28 |   80 |      5 |             0 |
| 33　強制法の基礎                                    | 原子式の不動点、真理補題、和集合の名前と拡大の公理                        | `ForcingAtomicTables.lean:188` / `ForcingGenericTruth.lean:126` / `ForcingUnionClosure.lean:105` / `ForcingZFCModels.lean:36`                                             |    291 |   28 |  120 |     11 | [4](#lean-33) |
| 34　Borel符号の絶対性                               | Borel 式の評価、階数と分枝の移送、リスト符号                              | `BorelExpressionEvaluation.lean:69,93` / `SetTheoryTreeRanks.lean:75` / `SetTheoryInternalListCodes.lean:132` / `BorelInternalInclusion.lean:166`                         |    313 |   55 |   95 |     11 | [1](#lean-34) |
| 35　Borel測度の絶対性                               | 内部近似、切断の復号、Borel 測度の同定                                    | `CantorInternalMeasureFormula.lean:310` / `CantorInternalBorelMeasureFormula.lean:179` / `CantorInternalMeasureBorelValues.lean:115,242`                                  |    233 |   54 |  109 |     17 |             0 |
| 36　内部測度代数とランダム強制法                    | 内部可算和、所属と強制、点からのフィルターの復元                          | `InternalRandomUnionTests.lean:299` / `InternalRandomForcing.lean:218` / `InternalRandomPointRecovery.lean:123`                                                           |    188 |   41 |   79 |     16 |             0 |
| 37　ラムダ計算と計算可能性                          | 代入、並行簡約と合流性、固定点、停止言語                                  | `LambdaParallelReduction.lean:424` / `LambdaFixedPointCombinator.lean:69` / `LambdaHaltingLanguage.lean:242`                                                              |    352 |   65 |  193 |     11 | [3](#lean-37) |
| 38　入力名とType-2計算                              | 問い合わせ、証明書、失敗時の非出力、添字再帰と連続写像                    | `LambdaOracleReduction.lean:413` / `LambdaOracleSearchResult.lean:120` / `LambdaRecursionTheorem.lean:237` / `LambdaContinuousCoding.lean:179,208`                        |    248 |   47 |  123 |      6 | [1](#lean-38) |
| 39　実効記述集合論のための計算的構成                | 有限検査と木、ジャンプ、分離と像、計量的実現子                            | `LambdaCantorStageDecision.lean:269` / `LambdaLusinSuslinImages.lean:246` / `LambdaPreimageSearch.lean:349`                                                               |    519 |   64 |  234 |      4 |             0 |
| 40　圏論と実現可能性                                | 関手圏の大きさ、抽象化、有限余極限、分離 PER、像と部分商                  | `CategoryVocabulary.lean:307,336` / `PCAAbstraction.lean:178` / `AssemblyFiniteColimits.lean:89` / `PCASeparatedAssemblies.lean:318` / `PCADiscreteSubquotients.lean:237` |    245 |   21 |  120 |     26 | [2](#lean-40) |
| 合計                                                |                                                                           |                                                                                                                                                                           |   6211 |  932 | 3226 |    788 |            33 |

### 再現に使うコマンド

2026年12月13日に `sunaemon/math-private` のルートからローカルで検査した。`$D` は一時作業ディレクトリ。

```sh
D=$(mktemp -d)
make validate-lean REMOTE_SANDBOX_HOST= LEAN_PROJECTS=polish-space
make lint-translation REMOTE_SANDBOX_HOST=
mise exec -- python3 tools/booklink_coverage.py polish-space/lean/PolishSpaceBook/*.lean
mise exec -- python3 tools/booklink_coverage.py --strict --json --show-exempt polish-space/lean/PolishSpaceBook/*.lean > "$D/coverage.json"
mise exec -- python3 tools/booklink_sourcemap.py --out "$D/en.json" --compact polish-space/lean/PolishSpaceBook/*.lean
mise exec -- python3 tools/project_translation_sourcemap.py --source-map "$D/en.json" --source-manifest polish-space/src/polish-space-book.json --translation-manifest polish-space-ja/src/polish-space-book-ja.json --po-dir polish-space-ja/l10n/ja --out "$D/ja.json" --compact
mise exec -- python3 - <<'PYCODE'
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, "tools")
from booklink_coverage import units_for_source
path = Path("polish-space/src/polish-space-book/outlook.md").resolve()
print(Counter((u.kind, u.status) for u in units_for_source(path, []) if not u.structural))
PYCODE
```

Lean の標準ターゲットと翻訳の同期検査はともに終了値 0。両方ともキャッシュを使用した。翻訳は41ファイルすべてを再利用した。通常の対応検査は終了値 0、厳密検査は上の33件により終了値 1。英語の対応表作成と日本語への投影はそれぞれ終了値 0。リンクを起点とする通常の集計には第28章が入らないため、最後のコマンドで同じ区分処理を適用し、対象外の散文25件だけであることを確認した。

### 確認の限界

各章の主要な証明と、疑義のあった定義・訳・参照先を照合した。外部文献の全件照合、Lean の全補助定理と全抜粋の逐行照合、キャッシュを破棄した再ビルド、PDF の組版確認は行っていない。指摘のない章もこの範囲での判定である。
