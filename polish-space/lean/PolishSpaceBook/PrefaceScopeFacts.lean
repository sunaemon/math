module

public import PolishSpaceBook.BaireClassFunctions
public import PolishSpaceBook.LambdaZeroInputHalting

@[expose] public section

/-! # The exact distance approximants displayed in the preface -/
namespace PolishSpaceBook
open Filter Metric Set Topology

/-- Keep the coefficient `n`, including the initial constant-one approximant. -/
/-@ booklink:
  source: polish-space-book/preface.md
  target: prose
  excerpt: |
    For a subset $A\IncludedIn\R$, consider its \termforward{indicator function} $\IndicatorFunction{A}$:
    $$
    \IndicatorFunction{A}(x)=\begin{cases}
    1 & \CaseIf{x\in A}, \\
    0 & \CaseIf{x\notin A}.
    \end{cases}
    $$
    Can continuous real-valued functions approximate $\IndicatorFunction{A}$ pointwise? For a nonempty
    closed set $F$, the answer is yes:
    $$
    f_{F,n}(x)=\max\{0,1-n d(x,F)\}\longrightarrow \IndicatorFunction{F}(x).
    $$
    The distance to $F$ is continuous. At a point of $F$ each approximant equals $1$; outside $F$, the positive
    distance makes the approximants eventually $0$.
-/
theorem closed_indicator_distance_approximants {X : Type*} [MetricSpace X]
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    (∀ n : ℕ, Continuous (fun x : X => max 0 (1 - (n : ℝ) * infDist x F))) ∧
      ∀ x, Tendsto (fun n : ℕ => max 0 (1 - (n : ℝ) * infDist x F))
        atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) x)) := by
  classical
  refine ⟨fun n => continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_infDist_pt F))), fun x => ?_⟩
  by_cases hx : x ∈ F
  · simp only [Set.indicator_of_mem hx, infDist_zero_of_mem hx, mul_zero, sub_zero,
      max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem hx]
    have hr := (hF.notMem_iff_infDist_pos hne).mp hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x F)
    have hNr : 1 < (N : ℝ) * infDist x F := (div_lt_iff₀ hr).mp hN
    apply tendsto_const_nhds.congr'
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hmul : 1 ≤ (n : ℝ) * infDist x F := by nlinarith
    exact (max_eq_left (by linarith)).symm

/-@ booklink:
  source: polish-space-book/preface.md
  target: prose
  excerpt: |
    When is a condition defining a set simple? On the real line, consider the rationals and the irrationals:
    $$
    \QQ = \bigcup_{q\in\QQ}\{q\}, \qquad
    \SetDifference{\R}{\QQ} = \bigcap_{q\in\QQ}(\SetDifference{\R}{\{q\}}).
    $$
    Each singleton is closed, so the first expression displays the rationals as a countable union of closed sets,
    an $\Fsigma$ set. Its complement is a countable intersection of open sets, a $\Gdelta$ set.
-/
theorem preface_rational_complexity :
    IsFsigma (Set.range ((↑) : ℚ → ℝ)) ∧ IsGδ {x : ℝ | Irrational x} :=
  ⟨rationals_are_fsigma, irrationals_are_gdelta⟩

/-@ booklink:
  source: polish-space-book/preface.md
  target: prose
  excerpt: |
    The indicator of the rationals behaves differently: no sequence of continuous real-valued functions
    converges to it at every point. The obstruction comes from the complexity of preimages. For any
    pointwise limit of continuous functions, the preimage of an open set is $\Fsigma$. But
    $$
    \IndicatorFunction{\QQ}^{-1}\bigl(\OpenInterval{-1/2}{1/2}\bigr)=\SetDifference{\R}{\QQ},
    $$
    and the irrationals are not $\Fsigma$, by the Baire category theorem. In the form needed here, the theorem
    says that a countable intersection of dense open subsets of a complete metric space is dense. If the
    irrationals were a countable union of closed sets, each of those sets would have empty interior. Their
    complements, together with the complements of all rational singletons, would then be dense open sets with
    empty intersection. Thus the complexity of a set can
    rule out a proposed continuous approximation.
-/
theorem preface_irrationals_not_fsigma :
    ¬ IsFsigma {x : ℝ | Irrational x} := by
  rintro ⟨S, hcount, hclosed, heq⟩
  let : Countable S := hcount.to_subtype
  let G : S ⊕ ℚ → Set ℝ := Sum.elim (fun F => F.valᶜ) (fun q => ({(q : ℝ)} : Set ℝ)ᶜ)
  have hopen : ∀ i, IsOpen (G i) := by
    rintro (F | q)
    · exact (hclosed F.val F.property).isOpen_compl
    · exact isClosed_singleton.isOpen_compl
  have hdense : ∀ i, Dense (G i) := by
    rintro (F | q)
    · apply (Rat.denseRange_cast : Dense (Set.range ((↑) : ℚ → ℝ))).mono
      intro x hx hxF
      have hirr : x ∈ {x : ℝ | Irrational x} := by
        rw [heq]
        exact ⟨F.val, F.property, hxF⟩
      exact hirr hx
    · exact dense_compl_singleton (q : ℝ)
  obtain ⟨x, hx⟩ := (baire_category_dense_iInter_countable hopen hdense).nonempty
  have hi : x ∈ {x : ℝ | Irrational x} := by
    change x ∉ Set.range ((↑) : ℚ → ℝ)
    rintro ⟨q, rfl⟩
    exact (Set.mem_iInter.mp hx (.inr q)) rfl
  rw [heq] at hi
  obtain ⟨F, hF, hxF⟩ := Set.mem_sUnion.mp hi
  exact Set.mem_iInter.mp hx (.inl ⟨F, hF⟩) hxF

/-@ booklink:
  source: polish-space-book/preface.md
  target: prose
  excerpt: |
    Two successive stages of pointwise limits do suffice. Enumerate the rationals and let $F_n$ consist of the
    first $n+1$ of them. Each $\IndicatorFunction{F_n}$ is a pointwise limit of continuous functions by the closed-set
    construction, and $\IndicatorFunction{F_n}$ in turn converges pointwise to $\IndicatorFunction{\QQ}$. Call
    continuous functions Baire class zero. A function is of Baire class one if it is a pointwise limit of a
    sequence of continuous functions, and of class two if it is a pointwise limit of a sequence of class-one
    functions. Thus $\IndicatorFunction{\QQ}$ has class $2$ and cannot have class $1$.
    §{sec:baire-class-functions} proves these claims and relates the Baire classes to the number of stages needed
    to construct preimages from open sets. The distinction between one limit and two is a concrete consequence of
    that complexity.
-/
theorem preface_dirichlet_complexity :
    IsBaireClass (2 : Ordinal.{0}) dirichlet ∧ ¬ IsBaireClass (1 : Ordinal.{0}) dirichlet := by
  classical
  refine ⟨isBaireClass_two_countable_indicator (Set.countable_range _), ?_⟩
  intro h
  have hpre := h.one_preimage_isFsigma_and_measurable.1 (Set.Ioo (-1 / 2) (1 / 2)) isOpen_Ioo
  have heq : dirichlet ⁻¹' Set.Ioo (-1 / 2) (1 / 2) = {x : ℝ | Irrational x} := by
    ext x
    by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> norm_num [dirichlet, Irrational, hx, -Set.mem_range]
  exact preface_irrationals_not_fsigma (heq ▸ hpre)

end PolishSpaceBook
