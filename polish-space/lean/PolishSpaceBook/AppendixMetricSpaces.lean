module

/-
The explicit dyadic refinement proof below is adapted from
Mathlib/Topology/EMetricSpace/Paracompact.lean.
Copyright (c) 2021 Yury Kudryashov. Released under Apache 2.0 license.
-/
public import PolishSpaceBook.PolishSpaces
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PolishSpaceBook.CantorBaireSpace
public import PolishSpaceBook.ClopenPartitionRefinement
public import PolishSpaceBook.DimensionExamples

@[expose] public section

/-!
# Appendix: metric spaces

The elementary countability arguments and the dyadic open-ball construction for
metric paracompactness follow the proofs in `appendix-metric-spaces.md`.
-/

namespace PolishSpaceBook

open ENNReal Filter Topology TopologicalSpace Set Metric

/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: statement
  kind: proposition
  title: Separability and second countability
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    \begin{proof}
    Choose a compatible metric. If $D$ is a countable dense subset, the balls $\Ball{a}{q}$ with $a\in D$ and
    $q\in\RestrictedSet{\QQ}{>0}$ form a countable base. Indeed, for $x\in U$ with $U$ open, choose $\varepsilon>0$
    with $\Ball{x}{\varepsilon}\IncludedIn U$, then $a\in D$ with $d(x,a)<\varepsilon/3$ and a rational $q$ with
    $d(x,a)<q<\varepsilon-d(x,a)$. The triangle inequality gives
    $x\in\Ball{a}{q}\IncludedIn\Ball{x}{\varepsilon}\IncludedIn U$.
    Conversely, choose one point from each nonempty member of a countable base. The chosen points form a countable dense
    subset, since every nonempty open set contains a nonempty basic open set.
    \end{proof}
-/
theorem appendix_metrizable_separable_iff_second_countable (Y : Type*) [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] :
    SeparableSpace Y ↔ SecondCountableTopology Y := by
  classical
  constructor
  · intro hsep
    let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
    obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
    let B : Set (Set Y) := ⋃ a ∈ D, ⋃ q : {q : ℚ // 0 < q}, {ball a (q : ℝ)}
    have hB_cnt : B.Countable :=
      hD_cnt.biUnion fun a _ => countable_iUnion fun _ => countable_singleton _
    have hBasis : IsTopologicalBasis B := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro V hV
        rcases mem_iUnion₂.mp hV with ⟨a, _, hV⟩
        rcases mem_iUnion.mp hV with ⟨q, hV⟩
        rcases mem_singleton_iff.mp hV with rfl
        exact isOpen_ball
      · intro x U hxU hU
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
        have hε3 : 0 < ε / 3 := by linarith
        obtain ⟨a, haD, hxa⟩ := Metric.mem_closure_iff.mp (hD_dense x) (ε / 3) hε3
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show dist x a < ε - dist x a by linarith)
        have hq_pos : 0 < q := by exact_mod_cast lt_of_le_of_lt dist_nonneg hq1
        refine ⟨ball a (q : ℝ), ?_, ?_, ?_⟩
        · exact mem_iUnion₂.mpr ⟨a, haD, mem_iUnion.mpr ⟨⟨q, hq_pos⟩, mem_singleton _⟩⟩
        · rw [mem_ball]
          exact hq1
        · intro y hy
          apply hball
          rw [mem_ball] at hy ⊢
          have htri := dist_triangle y a x
          rw [dist_comm x a] at hq2
          linarith
    exact ⟨⟨B, hB_cnt, hBasis.eq_generateFrom⟩⟩
  · intro hsec
    let B := countableBasis Y
    have hB_cnt : B.Countable := countable_countableBasis Y
    have hB : IsTopologicalBasis B := isBasis_countableBasis Y
    let Bne : Set (Set Y) := {V ∈ B | V.Nonempty}
    have hBne_sub : Bne ⊆ B := fun _ h => h.1
    let : Countable Bne := (hB_cnt.mono hBne_sub).to_subtype
    refine ⟨⟨range (fun V : Bne => V.2.2.some), countable_range _, ?_⟩⟩
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨V, hVB, hxV, hVU⟩ := hB.mem_nhds_iff.mp (hU.mem_nhds hx)
    let b : Bne := ⟨V, hVB, ⟨x, hxV⟩⟩
    exact ⟨b.2.2.some, hVU b.2.2.some_mem, mem_range_self b⟩

/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: statement
  kind: corollary
  title: Separability of subspaces
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    \begin{proof}
    A countable base $\mathcal B$ for $X$ restricts to the countable base $\{B\cap A:B\in\mathcal B\}$ for a subspace
    $A\IncludedIn X$. Thus $A$ is second countable, and choosing one point from each nonempty basic open set proves
    that $A$ is separable. This also covers the empty subspace, whose empty subset is dense.
    \end{proof}
-/
theorem appendix_metrizable_subspace_separable (Y : Type*) [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SeparableSpace Y] (A : Set Y) : SeparableSpace A := by
  classical
  have : SecondCountableTopology Y :=
    (appendix_metrizable_separable_iff_second_countable Y).mp inferInstance
  let B := countableBasis Y
  let BA : Set (Set A) := (fun V : Set Y => ((↑) : A → Y) ⁻¹' V) '' B
  have hBA_cnt : BA.Countable := (countable_countableBasis Y).image _
  have hBA : IsTopologicalBasis BA := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨V, hVB, rfl⟩
      exact ((isBasis_countableBasis Y).isOpen hVB).preimage continuous_subtype_val
    · intro x U hxU hU
      rw [isOpen_induced_iff] at hU
      obtain ⟨U', hU'open, rfl⟩ := hU
      obtain ⟨V, hVB, hxV, hVU'⟩ :=
        (isBasis_countableBasis Y).mem_nhds_iff.mp (hU'open.mem_nhds hxU)
      exact ⟨((↑) : A → Y) ⁻¹' V, ⟨V, hVB, rfl⟩, hxV, preimage_mono hVU'⟩
  have : SecondCountableTopology A := ⟨⟨BA, hBA_cnt, hBA.eq_generateFrom⟩⟩
  let BAne : Set (Set A) := {W ∈ BA | W.Nonempty}
  have hBAne_sub : BAne ⊆ BA := fun _ h => h.1
  let : Countable BAne := (hBA_cnt.mono hBAne_sub).to_subtype
  refine ⟨⟨range (fun W : BAne => W.2.2.some), countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨W, hWB, hxW, hWU⟩ := hBA.mem_nhds_iff.mp (hU.mem_nhds hx)
  let w : BAne := ⟨W, hWB, ⟨x, hxW⟩⟩
  exact ⟨w.2.2.some, hWU w.2.2.some_mem, mem_range_self w⟩

/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: statement
  kind: lemma
  title: Closed sets and sequences
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    \begin{proof}
    A closed set contains every limit of a sequence of its points. Conversely, let $A$ contain every such limit and
    let $x\in\Closure{A}$. Choose a countable neighborhood base at $x$ and replace each member by the intersection of
    itself and all its predecessors to obtain a decreasing neighborhood base $\Sequence{U_n}{n\in\omega}$.
    Each $U_n$ meets $A$, so choose
    $x_n\in A\cap U_n$. Then $x_n\to x$, and hence $x\in A$. Thus $\Closure{A}\IncludedIn A$, so $A$ is closed.
    \end{proof}
-/
theorem appendix_first_countable_closed_iff_seq_closed (Y : Type*) [TopologicalSpace Y]
    [FirstCountableTopology Y] (A : Set Y) :
    IsClosed A ↔ IsSeqClosed A := by
  classical
  constructor
  · intro hA u x hu hux
    exact hA.mem_of_tendsto hux (Eventually.of_forall hu)
  · intro hs
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨V, hV_open, hV_basis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    let U : ℕ → Set Y := fun n => Nat.rec (V 0) (fun k W => W ∩ V (k + 1)) n
    have hV_mem : ∀ k, V k ∈ 𝓝 x := fun k => (hV_open k).2.mem_nhds (hV_open k).1
    have hU_mem : ∀ n, U n ∈ 𝓝 x := by
      intro n
      induction n with
      | zero => exact hV_mem 0
      | succ k ih => exact Filter.inter_mem ih (hV_mem (k + 1))
    have hU_sub : ∀ {k n}, k ≤ n → U n ⊆ V k := by
      intro k n hkn
      induction hkn with
      | refl =>
        cases k with
        | zero => exact Subset.rfl
        | succ _ => exact inter_subset_right
      | step _ ih => exact inter_subset_left.trans ih
    have hmeet : ∀ n, (A ∩ U n).Nonempty := fun n => by
      obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.mp hx (U n) (hU_mem n)
      exact ⟨y, hyA, hyU⟩
    choose u huA huU using fun n => hmeet n
    have hutend : Tendsto u atTop (𝓝 x) := by
      rw [hV_basis.toHasBasis.tendsto_right_iff]
      intro k _
      refine eventually_atTop.mpr ⟨k, fun n hkn => ?_⟩
      exact hU_sub hkn (huU n)
    exact hs huA hutend

/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: statement
  kind: proposition
  title: Sequential criterion for continuity
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    \begin{proof}
    Continuity preserves convergence: the preimage of a neighborhood of $f(x)$ is a neighborhood of $x$.
    Conversely, suppose $f$ preserves convergence, and let $C\IncludedIn Y$ be closed. If a sequence in $f^{-1}(C)$
    converges to $x$, its image converges to $f(x)\in C$, since $C$ is closed. Thus $f^{-1}(C)$ contains every limit
    of every sequence of its points. The preceding lemma shows that $f^{-1}(C)$ is closed, so $f$ is continuous.
    Every metrizable space is first countable: for a compatible metric, the balls $\Ball{x}{1/(n+1)}$, $n\in\omega$,
    form a countable neighborhood base at $x$.
    \end{proof}
-/
theorem appendix_first_countable_continuous_iff_seqContinuous {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] (f : X → Y) :
    Continuous f ↔ SeqContinuous f := by
  constructor
  · intro hf u x hux
    exact (hf.tendsto x).comp hux
  · intro hf
    rw [continuous_iff_isClosed]
    intro C hC
    rw [appendix_first_countable_closed_iff_seq_closed X (f ⁻¹' C)]
    intro u x hu hux
    exact hC.mem_of_tendsto (hf hux) (Eventually.of_forall hu)

theorem appendix_metrizable_firstCountable (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : FirstCountableTopology X := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hbasis : ∀ x : X, (𝓝 x).HasBasis (fun _ : ℕ => True)
      (fun n => ball x (1 / ((n : ℝ) + 1))) := by
    intro x
    rw [Filter.hasBasis_iff]
    intro U
    constructor
    · intro hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, trivial, (ball_subset_ball hn.le).trans hball⟩
    · rintro ⟨n, -, hsub⟩
      exact Filter.mem_of_superset (ball_mem_nhds x (by positivity)) hsub
  exact ⟨fun x => (hbasis x).isCountablyGenerated⟩

/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  target: statement
  kind: theorem
  title: Metric paracompactness
-/
/-- The explicit recursive dyadic refinement of an arbitrary open cover. -/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  target: proof
  excerpt: |
    For each $m<N$, at most one $D_{m,j}$ meets $B$.
    Suppose two distinct labels $j<\ell$ occurred, with points $y,z$ in the respective intersections and defining centers
    $y',z'$.
    Then
    $$d(z',y')<2(r_m+r_N)\le 2(r_m+r_{m+1})=3r_m.$$
    Consequently $z'\in U_j$, contradicting the minimality of $i(z')=\ell$.
    The neighborhood $B$ therefore meets at most $N$ members of the refinement. This proves local finiteness.
    \end{proof}
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  target: proof
  excerpt: |
    To prove local finiteness, choose $x\in D_{n,i}$ and then $k$ with $\Ball{x}{r_k}\IncludedIn D_{n,i}$.
    Put $N=n+k+1$ and $B=\Ball{x}{r_N}$. No $D_{m,j}$ with $m\ge N$ meets $B$.
    Indeed, if $y$ belonged to their intersection, its defining center $z$ would satisfy
    $$d(z,x)<r_m+r_N\le 2r_{k+1}=r_k.$$
    This puts $z$ in the earlier set $D_{n,i}$, contrary to its eligibility at level $m$.
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  target: proof
  excerpt: |
    \begin{proof}
    Let $(U_i)_{i\in I}$ be an open cover of $\Pair{X}{d}$, and well-order $I$.
    For each $x$, let $i(x)$ be the least index with $x\in U_{i(x)}$, and put $r_n=2^{-n}$ for $n\in\NN$.
    Recursively define the open sets
    $$D_{n,i}=\bigcup\left\{\Ball{x}{r_n}:i(x)=i,\quad
    \Ball{x}{3r_n}\IncludedIn U_i,\quad
    x\notin\bigcup_{m<n}\bigcup_{j\in I}D_{m,j}\right\}.$$
    Thus centers at a new level must avoid all earlier sets. Every $D_{n,i}$ is contained in $U_i$.
    These sets cover $X$: given $x$, choose $n$ so large that $\Ball{x}{3r_n}\IncludedIn U_{i(x)}$.
    Either an earlier set already contains $x$, or $x$ is an allowed center at level $n$ and belongs to $D_{n,i(x)}$.
-/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    An open cover $\mathcal V$ is an \termdefine{open refinement} of an open cover $\mathcal U$ if each member of
    $\mathcal V$ is contained in some member of $\mathcal U$. Both families must cover the whole space.
    A family is \termdefineas{locally finite family}{locally finite} if each point has a neighborhood meeting
    only finitely many members of the family.
-/
theorem metric_locallyFinite_open_refinement {α : Type u} [PseudoEMetricSpace α]
    (ι : Type u) (s : ι → Set α) (ho : ∀ i, IsOpen (s i))
    (hcov : ⋃ i, s i = univ) :
    ∃ (β : Type u) (t : β → Set α),
      (∀ b, IsOpen (t b)) ∧ (⋃ b, t b = univ) ∧ LocallyFinite t ∧
        ∀ b, ∃ i, t b ⊆ s i := by
  /- We start with trivial observations about `1 / 2 ^ k`. Here and below we use `1 / 2 ^ k` in
    the comments and `2⁻¹ ^ k` in the code. -/
  have pow_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
  have hpow_le : ∀ {m n : ℕ}, m ≤ n → (2⁻¹ : ℝ≥0∞) ^ n ≤ 2⁻¹ ^ m := @fun m n h =>
    pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 ENNReal.one_lt_two.le) h
  have h2pow : ∀ n : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 2⁻¹ ^ n := fun n => by
    simp [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top]
  -- Consider an open covering `S : Set (Set α)`
  simp only [iUnion_eq_univ_iff] at hcov
  -- choose a well-founded order on `S`
  obtain ⟨_, wf⟩ := exists_wellFoundedLT ι
  -- Let `ind x` be the minimal index `s : S` such that `x ∈ s`.
  let ind (x : α) : ι := wellFounded_lt.min { i : ι | x ∈ s i } (hcov x)
  have mem_ind (x) : x ∈ s (ind x) := wellFounded_lt.min_mem _ (hcov x)
  have notMem_of_lt_ind {x i} (hlt : i < ind x) (hxi : x ∈ s i) : False :=
    wellFounded_lt.not_lt_min {i | x ∈ s i} hxi hlt
  /- The refinement `D : ℕ → ι → Set α` is defined recursively. For each `n` and `i`, `D n i`
    is the union of balls `ball x (1 / 2 ^ n)` over all points `x` such that

    * `ind x = i`;
    * `x` does not belong to any `D m j`, `m < n`;
    * `ball x (3 / 2 ^ n) ⊆ s i`;

    We define this sequence using `Nat.strongRec`, then restate it as `Dn` and `memD`.
  -/
  set D : ℕ → ι → Set α :=
    Nat.strongRec fun n D' i ↦
      ⋃ (x : α) (hxs : ind x = i) (hb : eball x (3 * 2⁻¹ ^ n) ⊆ s i) (hlt :
        ∀ (m : ℕ) (H : m < n), ∀ (j : ι), x ∉ D' m H j), eball x (2⁻¹ ^ n) with hD
  have Dn (n i) : D n i = ⋃ (x : α) (hxs : ind x = i) (hb : eball x (3 * 2⁻¹ ^ n) ⊆ s i)
      (hlt : ∀ m < n, ∀ (j : ι), x ∉ D m j), eball x (2⁻¹ ^ n) := by
    simp only [hD]
    rw [Nat.strongRec_eq]
  have memD {n i y} :
      y ∈ D n i ↔ ∃ x : α, ind x = i ∧ eball x (3 * 2⁻¹ ^ n) ⊆ s i ∧
        (∀ m < n, ∀ (j : ι), x ∉ D m j) ∧ edist y x < 2⁻¹ ^ n := by
    rw [Dn n i]
    simp only [mem_iUnion, mem_eball, exists_prop]
  -- The sets `D n i` cover the whole space. Indeed, for each `x` we can choose `n` such that
  -- `ball x (3 / 2 ^ n) ⊆ s (ind x)`, then either `x ∈ D n i`, or `x ∈ D m i` for some `m < n`.
  have Dcov (x) : ∃ n i, x ∈ D n i := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, eball x (3 * 2⁻¹ ^ n) ⊆ s (ind x) := by
      -- This proof takes 5 lines because we can't import `specific_limits` here
      rcases EMetric.isOpen_iff.1 (ho <| ind x) x (mem_ind x) with ⟨ε, ε0, hε⟩
      have : 0 < ε / 3 := ENNReal.div_pos_iff.2 ⟨ε0.lt.ne', ENNReal.coe_ne_top⟩
      rcases ENNReal.exists_inv_two_pow_lt this.ne' with ⟨n, hn⟩
      refine ⟨n, Subset.trans (eball_subset_eball ?_) hε⟩
      simpa only [div_eq_mul_inv, mul_comm] using (ENNReal.mul_lt_of_lt_div hn).le
    by_contra! h
    apply h n (ind x)
    exact memD.2 ⟨x, rfl, hn, fun _ _ _ => h _ _, mem_eball_self (pow_pos _)⟩
  -- Each `D n i` is a union of open balls, hence it is an open set
  have Dopen (n i) : IsOpen (D n i) := by
    rw [Dn]
    iterate 4 refine isOpen_iUnion fun _ => ?_
    exact isOpen_eball
  -- the covering `D n i` is a refinement of the original covering: `D n i ⊆ s i`
  have HDS (n i) : D n i ⊆ s i := fun x => by
    rw [memD]
    rintro ⟨y, rfl, hsub, -, hyx⟩
    refine hsub (hyx.trans_le <| le_mul_of_one_le_left' ?_)
    norm_num1
  -- Let us show the rest of the properties. Since the definition expects a family indexed
  -- by a single parameter, we use `ℕ × ι` as the domain.
  refine ⟨ℕ × ι, fun ni => D ni.1 ni.2, fun _ => Dopen _ _, ?_, ?_, fun ni => ⟨ni.2, HDS _ _⟩⟩
  -- The sets `D n i` cover the whole space as we proved earlier
  · refine iUnion_eq_univ_iff.2 fun x ↦ ?_
    rcases Dcov x with ⟨n, i, h⟩
    exact ⟨⟨n, i⟩, h⟩
  /- Let us prove that the covering `D n i` is locally finite. Take a point `x` and choose
    `n`, `i` so that `x ∈ D n i`. Since `D n i` is an open set, we can choose `k` so that
    `B = ball x (1 / 2 ^ (n + k + 1)) ⊆ D n i`. -/
  · intro x
    rcases Dcov x with ⟨n, i, hn⟩
    have : D n i ∈ 𝓝 x := IsOpen.mem_nhds (Dopen _ _) hn
    rcases (nhds_basis_uniformity uniformity_basis_edist_inv_two_pow).mem_iff.1 this with
      ⟨k, -, hsub : eball x (2⁻¹ ^ k) ⊆ D n i⟩
    set B := eball x (2⁻¹ ^ (n + k + 1))
    refine ⟨B, eball_mem_nhds _ (pow_pos _), ?_⟩
    -- The sets `D m i`, `m > n + k`, are disjoint with `B`
    have Hgt (m) (hm : n + k + 1 ≤ m) (i : ι) : Disjoint (D m i) B := by
      rw [disjoint_iff_inf_le]
      rintro y ⟨hym, hyx⟩
      rcases memD.1 hym with ⟨z, rfl, _hzi, H, hz⟩
      have : z ∉ eball x (2⁻¹ ^ k) := fun hz' => H n (by lia) i (hsub hz')
      apply this
      calc
        edist z x ≤ edist y z + edist y x := edist_triangle_left _ _ _
        _ < 2⁻¹ ^ m + 2⁻¹ ^ (n + k + 1) := ENNReal.add_lt_add hz hyx
        _ ≤ 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) :=
          (add_le_add (hpow_le <| by lia) (hpow_le <| by lia))
        _ = 2⁻¹ ^ k := by rw [← two_mul, h2pow]
    -- For each `m ≤ n + k` there is at most one `j` such that `D m j ∩ B` is nonempty.
    have Hle (m) (hm : m ≤ n + k) : Set.Subsingleton { j | (D m j ∩ B).Nonempty } := by
      rintro j₁ ⟨y, hyD, hyB⟩ j₂ ⟨z, hzD, hzB⟩
      by_contra h' : j₁ ≠ j₂
      wlog h : j₁ < j₂ generalizing j₁ j₂ y z
      · exact this z hzD hzB y hyD hyB h'.symm (h'.lt_or_gt.resolve_left h)
      rcases memD.1 hyD with ⟨y', rfl, hsuby, -, hdisty⟩
      rcases memD.1 hzD with ⟨z', rfl, -, -, hdistz⟩
      suffices edist z' y' < 3 * 2⁻¹ ^ m from notMem_of_lt_ind h (hsuby this)
      calc
        edist z' y' ≤ edist z' x + edist x y' := edist_triangle _ _ _
        _ ≤ edist z z' + edist z x + (edist y x + edist y y') :=
          (add_le_add (edist_triangle_left _ _ _) (edist_triangle_left _ _ _))
        _ < 2⁻¹ ^ m + 2⁻¹ ^ (n + k + 1) + (2⁻¹ ^ (n + k + 1) + 2⁻¹ ^ m) := by
          apply_rules [ENNReal.add_lt_add]
        _ = 2 * (2⁻¹ ^ m + 2⁻¹ ^ (n + k + 1)) := by simp only [two_mul, add_comm]
        _ ≤ 2 * (2⁻¹ ^ m + 2⁻¹ ^ (m + 1)) := by
          gcongr 2 * (_ + ?_); exact hpow_le (add_le_add hm le_rfl)
        _ = 3 * 2⁻¹ ^ m := by
          rw [mul_add, h2pow, ← two_add_one_eq_three, add_mul, one_mul]
    -- Finally, we glue `Hgt` and `Hle`
    have : (⋃ (m ≤ n + k) (i ∈ { i : ι | (D m i ∩ B).Nonempty }), {(m, i)}).Finite :=
      (finite_le_nat _).biUnion' fun i hi =>
        (Hle i hi).finite.biUnion' fun _ _ => finite_singleton _
    refine this.subset fun I hI => ?_
    simp only [mem_iUnion]
    refine ⟨I.1, ?_, I.2, hI, rfl⟩
    exact not_lt.1 fun hlt => (Hgt I.1 hlt I.2).le_bot hI.choose_spec

/-- The boundary formulas and the open-set criterion used in the dimension definitions. -/
/-@ booklink:
  source: polish-space-book/appendix-metric-spaces.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    For $A\IncludedIn X$, its \termdefine{boundary} in $X$ is
    $$\AmbientBoundary{X}{A}:=\AmbientClosure{X}{A}\cap\AmbientClosure{X}{\SetDifference{X}{A}}.$$
    For an open set $V$, this becomes
    $$\AmbientBoundary{X}{V}=\SetDifference{\AmbientClosure{X}{V}}{V}.$$
    Thus an open set has empty boundary exactly when it is also closed.
-/
theorem open_boundary_formulas {X : Type*} [TopologicalSpace X] (V : Set X)
    (hV : IsOpen V) :
    frontier V = closure V ∩ closure Vᶜ ∧
      frontier V = closure V \ V ∧ (frontier V = ∅ ↔ IsClosed V) := by
  refine ⟨frontier_eq_closure_inter_closure, hV.frontier_eq, ?_⟩
  rw [hV.frontier_eq, sdiff_eq_empty, closure_subset_iff_isClosed]

end PolishSpaceBook
