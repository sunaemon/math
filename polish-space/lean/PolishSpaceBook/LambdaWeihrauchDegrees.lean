module

public import PolishSpaceBook.LambdaWeihrauchReductions
public import PolishSpaceBook.LambdaNameRecursion
public import PolishSpaceBook.LambdaInputParameters
public import PolishSpaceBook.LambdaNumericalSearch
public import PolishSpaceBook.LambdaOracleSearch
public import PolishSpaceBook.LambdaRelativeComposition

@[expose] public section

namespace PolishSpaceBook.WeihrauchChoice
open Set NamedLambda NamedLambda.AlphaTerm LambdaFunction LambdaWeihrauch

theorem totalProgram {P : AlphaTerm} {f : baire_space → baire_space}
    (h : UniformNumericalComputes P f) : LambdaComputable (fun p => some (f p)) := by
  refine ⟨P, h.1, ?_⟩
  intro p q hp n m
  cases hp
  exact ⟨fun hm => (h.2 p n).output_unique hm, fun he => he ▸ h.2 p n⟩

theorem idComputable : LambdaComputable (fun p => some p) :=
  totalProgram (P := identityProgram) ⟨identityProgram_closed, identityProgram_runs⟩

theorem leftComputable : LambdaComputable (fun p => some (typeTwoLeftName p)) :=
  totalProgram (P := leftProgram) ⟨(leftProgram_computes univ).1,
    fun p n => (typeTwoComputes_iff_runs.mp (leftProgram_computes univ)).2 ⟨p, trivial⟩ n⟩

def copyInput : NameProblem := fun p => {p}
def fixedOutput : NameProblem := fun _ => {fun _ => 0}

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: example
  title: Why the original input matters
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \begin{proof}[Proof]
    Take $K(p)=p$ and $H(r)=\NameProjection{1}{r}$. The identity and projection programs return $p$ regardless
    of the answer. For a strong reduction, choose the solver that always returns the all-zero name.
    The postprocessor receives the same name on the constant zero and constant one inputs. It cannot copy both.
    \end{proof}
-/
theorem inputMatters : Reduces copyInput fixedOutput ∧ ¬ StrongReduces copyInput fixedOutput := by
  constructor
  · refine ⟨_, _, idComputable, leftComputable, ?_⟩
    intro Γ hΓ p _
    obtain ⟨q, hq, _⟩ := hΓ p ⟨_, rfl⟩
    exact ⟨p, by simp [ordinaryWeihrauchPostprocess, hq], rfl⟩
  · rintro ⟨K, H, _, _, h⟩
    let z : baire_space := fun _ => 0
    have he (p : baire_space) : H z = some p := by
      obtain ⟨q, hq, heq⟩ := h (fun _ => some z) (fun _ _ => ⟨z, rfl, rfl⟩) p ⟨p, rfl⟩
      change q = p at heq
      subst p
      cases hk : K q <;> simp [strongWeihrauchPostprocess, hk] at hq
      exact hq
    exact Nat.zero_ne_one (congrFun (Option.some.inj ((he z).symm.trans (he (fun _ => 1)))) 0)

/-- A solver can be partial off the domain and can give any legal name at one fixed query. -/
private theorem branch {F G : NameProblem} {K H : PartialNameMap}
    (h : ∀ Γ, G.IsRealizer Γ → F.IsRealizer (ordinaryWeihrauchPostprocess typeTwoPairName K H Γ))
    (p : baire_space) (hp : (F p).Nonempty) :
    ∃ k, K p = some k ∧ (G k).Nonempty ∧
      ∀ q ∈ G k, ∃ r, H (typeTwoPairName p q) = some r ∧ r ∈ F p := by
  classical
  let Γ : PartialNameMap := fun x => if hx : (G x).Nonempty then some hx.choose else none
  have hg : G.IsRealizer Γ := fun x hx => ⟨_, dite_eq_left hx, hx.choose_spec⟩
  obtain ⟨r, hr, _⟩ := h Γ hg p hp
  cases hk : K p with
  | none => simp [ordinaryWeihrauchPostprocess, hk] at hr
  | some k =>
    have hd : (G k).Nonempty := by
      by_contra hn
      simp [ordinaryWeihrauchPostprocess, hk, Γ, hn] at hr
    refine ⟨k, rfl, hd, ?_⟩
    intro q hq
    let Δ : PartialNameMap := fun x => if x = k then some q else Γ x
    have hΔ : G.IsRealizer Δ := by
      intro x hx
      by_cases e : x = k
      · subst x
        exact ⟨q, ite_eq_left rfl, hq⟩
      · simpa only [Δ, ite_eq_right e] using hg x hx
    obtain ⟨s, hs, hm⟩ := h Δ hΔ p hp
    exact ⟨s, by simpa [ordinaryWeihrauchPostprocess, hk, Δ] using hs, hm⟩

private theorem stable {K : PartialNameMap} (h : LambdaComputable K)
    {p q : baire_space} (e : K p = some q) (i : ℕ) :
    ∃ N, ∀ x y : baire_space, K x = some y → (∀ j < N, x j = p j) → y i = q i := by
  obtain ⟨P, _, hP⟩ := h
  obtain ⟨N, hN⟩ := ((hP p q e i _).mpr rfl).finite_use
  exact ⟨N, fun x y hy hx => (hP x y hy i _).mp (hN x hx)⟩

private theorem excludeLater (p : baire_space) (hp : (closedChoice p).Nonempty) (N m : ℕ) :
    ∃ x, (closedChoice x).Nonempty ∧ (∀ j < N, x j = p j) ∧ m ∉ allowedNaturals x := by
  obtain ⟨q, hq⟩ := hp
  let x : baire_space := fun i => if i < N then p i else m + 1
  obtain ⟨b, hb⟩ := (Finset.image p (Finset.range N)).exists_nat_subset_range
  refine ⟨x, ⟨fun _ => b + m + 1, ?_⟩, fun j hj => ite_eq_left hj, fun h => h N (ite_eq_right (lt_irrefl _))⟩
  intro i
  change x i ≠ b + m + 1 + 1
  unfold x
  split
  next hi =>
    have ht := Finset.mem_range.mp (hb (Finset.mem_image_of_mem p (Finset.mem_range.mpr hi)))
    omega
  next => omega

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Two-point choice and omniscience
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{Why one decision cannot choose a natural number.} The forward reduction is in
    §{sec:weihrauch-lpo-choice}. Suppose $K,H$ give the reverse reduction. If $K(a)$ ever has a nonzero
    entry on a valid input, that entry fixes the answer $1$ on a prefix neighborhood of $a$.
    With the constant name for $1$, the first output of $H$ is then fixed at some $m$ after a further
    finite prefix. Keep that prefix, append $m+1$ and fill the tail with the same value. Only finitely
    many numbers have been excluded, so the input is valid, yet $m$ is forbidden.
    Thus every valid input must give the answer $0$. Starting with the empty enumeration, repeat the
    same argument with the constant name for $0$ to obtain the final contradiction.
    \end{proof}
-/
theorem choice_not_lpo : ¬ Reduces closedChoice lpo := by
  rintro ⟨K, H, hK, hH, h⟩
  have avoid (p : baire_space) (hp : (closedChoice p).Nonempty) (b : ℕ)
      (hb : ∀ k, K p = some k → (fun _ => b) ∈ lpo k) (N : ℕ) :
      ∃ x k, K x = some k ∧ (closedChoice x).Nonempty ∧ (∀ j < N, x j = p j) ∧
        (fun _ => b) ∉ lpo k := by
    obtain ⟨k, ek, _, hk⟩ := branch h p hp
    obtain ⟨r, er, _⟩ := hk _ (hb k ek)
    obtain ⟨M, hm⟩ := stable hH er 0
    obtain ⟨x, hx, he, hn⟩ := excludeLater p hp (max M N) (r 0)
    obtain ⟨l, el, _, hl⟩ := branch h x hx
    refine ⟨x, l, el, hx, fun j hj => he j (by omega), ?_⟩
    intro hv
    obtain ⟨s, es, hs⟩ := hl _ hv
    have e := hm _ _ es (fun j hj => by simp [typeTwoPairName, he j (by omega)])
    exact hn (e ▸ (show s 0 ∈ allowedNaturals x from hs))
  have zero (p k : baire_space) (hp : (closedChoice p).Nonempty) (ek : K p = some k) (i : ℕ) :
      k i = 0 := by
    by_contra hi
    obtain ⟨N, hs⟩ := stable hK ek i
    obtain ⟨x, l, el, _, he, hn⟩ := avoid p hp 1 (by
      intro l hl
      rw [ek] at hl
      cases hl
      exact Or.inr ⟨rfl, i, hi⟩) N
    exact hn (Or.inr ⟨rfl, i, (hs x l el he).symm ▸ hi⟩)
  let z : baire_space := fun _ => 0
  have hz : (closedChoice z).Nonempty := ⟨z, fun _ => Nat.zero_ne_one⟩
  obtain ⟨x, k, ek, hx, _, hn⟩ := avoid z hz 0 (fun k ek => Or.inl ⟨rfl, zero z k hz ek⟩) 0
  exact hn (Or.inl ⟨rfl, zero x k hx ek⟩)

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: prose
  excerpt: |
    For \termdefine{closed choice on two points} $\TwoPointChoice$, use a pair of rows
    $p=\NamePair{u}{v}$. A nonzero entry in $u$ excludes $0$, and one in $v$ excludes $1$.
    At least one row must be identically zero. Return the index of any such row, named by the first
    output coordinate. The \termdefine{lesser limited principle of omniscience problem}
    $\LesserOmniscienceProblem$ restricts this input to at most one nonzero entry across both rows.
    With no mark, both answers are legal.
-/
def twoChoice : NameProblem := fun p =>
  {q | (q 0 = 0 ∧ ∀ n, typeTwoLeftName p n = 0) ∨
       (q 0 = 1 ∧ ∀ n, typeTwoRightName p n = 0)}

def sparse (p : baire_space) : Prop := ∀ i j, p i ≠ 0 → p j ≠ 0 → i = j

def llpo : NameProblem := fun p => {q | sparse p ∧ q ∈ twoChoice p}

def prefixSum (p : baire_space) := primitiveRec 0 (fun n r => r + p n)

theorem prefixProgram : ∃ P, UniformNumericalComputes P prefixSum := by
  have h := ((projection_computes false).uniform.combine
    (projection_computes true).uniform.query additionTerm_closed Nat.add additionTerm_apply).recursion 0
  exact ⟨_, by simpa only [Nat.unpair_pair, Bool.false_eq_true, ite_false, ite_true, prefixSum] using! h⟩

theorem prefixZero (p : baire_space) (n : ℕ) : prefixSum p n = 0 ↔ ∀ i < n, p i = 0 := by
  induction n with
  | zero => simp [prefixSum, primitiveRec]
  | succ n ih =>
    change prefixSum p n + p n = 0 ↔ _
    rw [Nat.add_eq_zero_iff, ih, Nat.forall_lt_succ_right]

def firstMark (p : baire_space) : baire_space := fun n =>
  (if prefixSum p n = 0 then 1 else 0) * p n

theorem firstMark_computable : LambdaComputable (fun p => some (firstMark p)) := by
  obtain ⟨P, hP⟩ := prefixProgram
  exact totalProgram ((hP.map reverseZero_computes).combine
    numericalIdentity_computes.uniform.query multiplicationTerm_closed Nat.mul multiplicationTerm_apply)

theorem firstMark_sparse (p : baire_space) : sparse (firstMark p) := by
  have aux (i j : ℕ) (h : firstMark p i ≠ 0) (k : firstMark p j ≠ 0) : j ≤ i := by
    by_contra! hij
    have hi : p i ≠ 0 := fun e => h (by simp [firstMark, e])
    have hj : prefixSum p j ≠ 0 := fun e => hi ((prefixZero p j).mp e i hij)
    exact k (by simp [firstMark, hj])
  exact fun i j h k => le_antisymm (aux j i k h) (aux i j h k)

theorem firstMark_correct (p : baire_space) (hp : (twoChoice p).Nonempty) :
    twoChoice (firstMark p) = twoChoice p := by
  classical
  have aux (f : ℕ → ℕ) (h0 : f 0 = 0) (g : ℕ → ℕ)
      (hfg : ∀ x, f x = 0 → g x = 0 → x = 0)
      (hg : (∀ n, f (p n) = 0) ∨ (∀ n, g (p n) = 0)) :
      (∀ n, f (firstMark p n) = 0) ↔ ∀ n, f (p n) = 0 := by
    constructor
    · intro h
      by_contra! hbad
      let j := Nat.find hbad
      have hall : ∀ n, g (p n) = 0 := hg.resolve_left (not_forall.mpr hbad)
      have hz := (prefixZero p j).mpr (fun i hi =>
        hfg _ (by simpa using Nat.find_min hbad hi) (hall i))
      exact Nat.find_spec hbad (by simpa [firstMark, hz, j] using h j)
    · intro h n
      unfold firstMark
      split <;> simp [h0, h]
  have hd : (∀ n, typeTwoLeftName p n = 0) ∨ (∀ n, typeTwoRightName p n = 0) :=
    hp.elim fun _ h => h.imp And.right And.right
  have hl := aux (fun n => n.unpair.1) rfl (fun n => n.unpair.2)
    (fun x a b => by have e := (Nat.pair_unpair x).symm; rw [a, b] at e; exact e) hd
  have hr := aux (fun n => n.unpair.2) rfl (fun n => n.unpair.1)
    (fun x a b => by have e := (Nat.pair_unpair x).symm; rw [a, b] at e; exact e) hd.symm
  simp only [twoChoice, typeTwoLeftName, typeTwoRightName, hl, hr]

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Two-point choice and omniscience
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \begin{proof}[Proof]
    \emph{Removing repetitions.} The restricted problem reduces to two-point choice by the identity.
    Conversely, keep only the first mark. At stage $n$, copy $p(n)$ if $\sum_{i<n}p(i)=0$ and return
    $0$ otherwise. The numerical pairing codes two zeros by zero. All marks occur in the same row,
    so this preserves exactly the legal answers. The recursion of §{sec:lambda-input-recursion}
    starts at zero and adds the next query result at each step. Zero testing and multiplication by the
    resulting bit implement the filter. Both reductions pass the answer through unchanged.
-/
theorem llpo_choice : StrongReduces llpo twoChoice ∧ StrongReduces twoChoice llpo := by
  constructor
  · refine ⟨_, _, idComputable, idComputable, ?_⟩
    intro Γ hΓ p hp
    obtain ⟨r, hs, hr⟩ := hp
    obtain ⟨q, eq, hq⟩ := hΓ p ⟨r, hr⟩
    exact ⟨q, by simp [strongWeihrauchPostprocess, eq], hs, hq⟩
  · refine ⟨_, _, firstMark_computable, idComputable, ?_⟩
    intro Γ hΓ p hp
    have he : llpo (firstMark p) = twoChoice p := by
      ext q
      simp [llpo, firstMark_sparse, firstMark_correct p hp]
    obtain ⟨q, eq, hq⟩ := hΓ (firstMark p) (he.symm ▸ hp)
    exact ⟨q, by simp [strongWeihrauchPostprocess, eq], he ▸ hq⟩

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Two-point choice and omniscience
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{One decision suffices.} Apply $\LimitedOmniscienceProblem$ to the first row using the projection
    program. Its answer $0$ says that row is available. Its answer $1$ guarantees that the second row
    is available. Return the answer unchanged.
-/
theorem llpo_lpo : StrongReduces llpo lpo := by
  refine ⟨_, _, leftComputable, idComputable, ?_⟩
  intro Γ hΓ p hp
  obtain ⟨r, hs, hr⟩ := hp
  obtain ⟨q, e, hq⟩ := hΓ _ (lpo_domain_nonempty (typeTwoLeftName p))
  refine ⟨q, by simp [strongWeihrauchPostprocess, e], hs, ?_⟩
  rcases hq with h | ⟨h, n, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, (hr.resolve_left (fun a => hn (a.2 n))).2⟩

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Two-point choice and omniscience
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{Why the decision cannot be recovered.} Suppose $K,H$ reduce $\LimitedOmniscienceProblem$ to
    $\LesserOmniscienceProblem$. At each valid input the query must be valid, since a solver may be
    undefined elsewhere. Moreover, each legal bit can be returned by a solver using the constant name
    for that bit at this query. Fix the all-zero input $z$. For each bit there are two possibilities.
    If it is forbidden at $K(z)$, a mark witnesses this, and finite use for $K$ preserves that mark on
    a prefix neighborhood of $z$. If it is legal, the first output of $H$ on $z$ paired with its constant
    name is zero. Finite use preserves this computation wherever that bit remains legal near $z$.
    Intersect the two neighborhoods and put a single late mark in $z$. Some bit is legal at the new query,
    yet it still produces zero where the decision must be one.
-/
theorem lpo_not_llpo : ¬ Reduces lpo llpo := by
  rintro ⟨K, H, hK, hH, h⟩
  let z : baire_space := fun _ => 0
  obtain ⟨k, ek, hk, hpost⟩ := branch h z (lpo_domain_nonempty z)
  have bound (b : ℕ) : ∃ N, ∀ p : baire_space, (∀ j < N, p j = z j) →
      ∀ l, K p = some l → (fun _ => b) ∈ llpo l → (∀ i, p i = 0) := by
    by_cases hb : (fun _ => b) ∈ llpo k
    · obtain ⟨r, er, hr⟩ := hpost _ hb
      have hz : r 0 = 0 := by simpa [lpo, z] using hr
      obtain ⟨N, hN⟩ := stable hH er 0
      refine ⟨N, ?_⟩
      intro p he l el hl
      obtain ⟨l', el', _, hh⟩ := branch h p (lpo_domain_nonempty p)
      rw [el] at el'
      cases el'
      obtain ⟨s, es, hs⟩ := hh _ hl
      have e := (hN _ _ es (fun j hj => by simp [typeTwoPairName, he j hj])).trans hz
      exact (hs.resolve_right (fun h1 => by omega)).2
    · obtain ⟨q, hs, _⟩ := hk
      -- An illegal bit is excluded by a single nonzero entry.
      have nh : ¬ ((b = 0 ∧ ∀ n, typeTwoLeftName k n = 0) ∨
          (b = 1 ∧ ∀ n, typeTwoRightName k n = 0)) := fun a => hb ⟨hs, a⟩
      push Not at nh
      obtain ⟨i, hi⟩ : ∃ i, (b = 0 → typeTwoLeftName k i ≠ 0) ∧
          (b = 1 → typeTwoRightName k i ≠ 0) := by
        by_cases h0 : b = 0
        · obtain ⟨i, hi⟩ := nh.1 h0
          exact ⟨i, fun _ => hi, by omega⟩
        by_cases h1 : b = 1
        · obtain ⟨i, hi⟩ := nh.2 h1
          exact ⟨i, by omega, fun _ => hi⟩
        exact ⟨0, by omega, by omega⟩
      obtain ⟨N, hN⟩ := stable hK ek i
      refine ⟨N, ?_⟩
      intro p he l el hl
      have e := hN p l el he
      rcases hl.2 with ⟨h0, h0'⟩ | ⟨h1, h1'⟩
      · exact (hi.1 h0 (by simpa [typeTwoLeftName, e] using h0' i)).elim
      · exact (hi.2 h1 (by simpa [typeTwoRightName, e] using h1' i)).elim
  obtain ⟨N, hN⟩ := bound 0
  obtain ⟨M, hM⟩ := bound 1
  let p : baire_space := fun j => if j = max N M then 1 else 0
  obtain ⟨l, el, ⟨q, hs, hq⟩, _⟩ := branch h p (lpo_domain_nonempty p)
  have hz : ∀ i, p i = 0 := by
    rcases hq with ⟨_, hl⟩ | ⟨_, hr⟩
    · exact hN p (fun j hj => ite_eq_right (by omega)) l el ⟨hs, Or.inl ⟨rfl, hl⟩⟩
    · exact hM p (fun j hj => ite_eq_right (by omega)) l el ⟨hs, Or.inr ⟨rfl, hr⟩⟩
  simpa [p] using hz (max N M)

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Two-point choice and omniscience
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{No computable selector.} On two zero rows a selector must commit to a bit after finitely many
    queries. Put a single mark in the row it selected beyond all those queries. The same computation
    now returns the forbidden bit.
-/
theorem no_llpo_realizer (Φ : PartialNameMap) (hΦ : LambdaComputable Φ) :
    ¬ llpo.IsRealizer Φ := by
  intro h
  let z : baire_space := fun _ => 0
  have hz : (llpo z).Nonempty := ⟨z, fun _ _ hi => (hi rfl).elim, Or.inl ⟨rfl, fun _ => rfl⟩⟩
  obtain ⟨q, eq, _, hq⟩ := h z hz
  obtain ⟨N, hN⟩ := stable hΦ eq 0
  let a : baire_space := fun i => if i = N then 1 else 0
  have ha : a N ≠ 0 := by simp [a]
  have aux (u v : baire_space) (hu : u = a ∨ u = z) (hv : v = a ∨ v = z)
      (hd : z ∈ twoChoice (typeTwoPairName u v) ∨ (fun _ => 1) ∈ twoChoice (typeTwoPairName u v)) :
      q ∈ twoChoice (typeTwoPairName u v) := by
    have eq0 (i : ℕ) (hi : i ≠ N) : typeTwoPairName u v i = 0 := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [typeTwoPairName, a, hi, ite_false, z] <;> rfl
    have hs : sparse (typeTwoPairName u v) := by
      intro i j h1 h2
      exact (not_ne_iff.mp (fun hi => h1 (eq0 i hi))).trans
        (not_ne_iff.mp (fun hj => h2 (eq0 j hj))).symm
    obtain ⟨r, er, _, hr⟩ := h (typeTwoPairName u v)
      (hd.elim (fun h0 => ⟨_, hs, h0⟩) (fun h1 => ⟨_, hs, h1⟩))
    have e := hN _ _ er (fun i hi => eq0 i (ne_of_lt hi))
    simpa only [twoChoice, mem_ofPred_eq, e] using hr
  rcases hq with ⟨e, _⟩ | ⟨e, _⟩
  · have hx := aux a z (.inl rfl) (.inr rfl) (.inr (.inr ⟨rfl, by simp [z]⟩))
    exact ha (by simpa [twoChoice, e] using hx |>.resolve_right (by simp [e]) |>.2 N)
  · have hx := aux z a (.inr rfl) (.inl rfl) (.inl (.inl ⟨rfl, by simp [z]⟩))
    exact ha (by simpa [twoChoice, e] using hx |>.resolve_left (by simp [e]) |>.2 N)

def row (p : baire_space) (k n : ℕ) := p (Nat.pair k n)

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: prose
  excerpt: |
    The \termdefine{countable parallelization} $\ParallelProblem{F}$ takes a sequence of valid instances
    and returns a sequence containing one solution to each. All instances must be supplied before any
    answers are read. Code row $k$ by $p_k(s)=p(\NatPair{k}{s})$. For parallel decisions store the
    answer bits directly as $q(k)$. For the limit problem $\LimitProblem$, interpret the same array as
    $x_s(k)=p_k(s)$. Each row must eventually be constant, and the output at $k$ is its eventual value.
    No stage of stabilization is supplied.
-/
def parallelLpo : NameProblem := fun p =>
  {q | ∀ k, (fun _ => q k) ∈ lpo (row p k)}

def limitProblem : NameProblem := fun p =>
  {q | ∀ k, ∃ N, ∀ s ≥ N, row p k s = q k}

def guesses (p : baire_space) := primitiveRec 0 (fun s r =>
  r + if p s.unpair.2 = r + 1 then 1 else 0)

theorem guessProgram : ∃ P, UniformNumericalComputes P guesses := by
  have hr := (projection_computes false).uniform
  have hq := ((projection_computes false).comp (projection_computes true)).uniform.query
  have he := hq.combine (hr.map successor_computes) equalityTerm_closed
    (fun a b => if a = b then 1 else 0) equalityTerm_apply
  have h := (hr.combine he additionTerm_closed Nat.add additionTerm_apply).recursion 0
  exact ⟨_, by simpa [Nat.unpair_pair, guesses, Nat.succ_eq_add_one] using! h⟩

theorem guesses_settle (p : baire_space) (hp : (closedChoice p).Nonempty) :
    ∃ m ∈ allowedNaturals p, ∃ N, ∀ s ≥ N, guesses p s = m := by
  obtain ⟨q, hq⟩ := hp
  have step (s : ℕ) : guesses p (s+1) = guesses p s +
      if p s.unpair.2 = guesses p s + 1 then 1 else 0 := rfl
  have hmono : Monotone (guesses p) := monotone_nat_of_le_succ (fun s => by rw [step]; omega)
  have hb (s : ℕ) : guesses p s ≤ q 0 := by
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      rw [step]
      split
      next he =>
        have hn := hq s.unpair.2
        omega
      next => omega
  have hfin : (Set.range (guesses p)).Finite :=
    (Set.finite_Iic (q 0)).subset (by rintro _ ⟨s, rfl⟩; exact hb s)
  obtain ⟨m, ⟨N, rfl⟩, hm⟩ := hfin.exists_maximal (Set.range_nonempty _)
  have he (s : ℕ) (hs : N ≤ s) : guesses p s = guesses p N :=
    le_antisymm (hm (Set.mem_range_self s) (hmono hs)) (hmono hs)
  refine ⟨_, ?_, N, he⟩
  intro i hi
  have h := step (Nat.pair N i)
  rw [he _ (Nat.le_succ_of_le (Nat.left_le_pair N i)), he _ (Nat.left_le_pair N i),
    Nat.unpair_pair, hi, ite_eq_left rfl] at h
  omega

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Parallel decisions compute a limit
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \begin{proof}[Proof]
    \emph{Choosing by revising a guess.} Start with $m_0=0$. At stage $s=\NatPair{t}{i}$, increase
    $m_s$ by one if $a(i)=m_s+1$, and otherwise keep it. This revisits each entry arbitrarily late.
    The guesses never exceed any allowed number, since no such number can be excluded.
    They therefore stabilize. If the final guess were excluded, revisiting that exclusion would
    increase it again. Put $x_s(k)=m_s$ for every $k$ and pass the limit name through unchanged.
    The update uses one query, equality testing and addition in the recursion of §{sec:lambda-input-recursion}.
-/
theorem choice_limit : StrongReduces closedChoice limitProblem := by
  obtain ⟨P, hP⟩ := guessProgram
  refine ⟨_, _, totalProgram (hP.reindex (projection_computes false)), idComputable, ?_⟩
  intro Γ hΓ p hp
  obtain ⟨m, hm, N, hN⟩ := guesses_settle p hp
  let a : baire_space := fun z => guesses p z.unpair.2
  have ha (k s : ℕ) (hs : N ≤ s) : row a k s = m := by simp [a, row, Nat.unpair_pair, hN s hs]
  obtain ⟨q, eq, hq⟩ := hΓ a ⟨fun _ => m, fun k => ⟨N, ha k⟩⟩
  obtain ⟨M, hM⟩ := hq 0
  have e := (hM (max N M) (le_max_right _ _)).symm.trans (ha 0 _ (le_max_left _ _))
  refine ⟨q, ?_, show q 0 ∈ allowedNaturals p from e.symm ▸ hm⟩
  change (Γ a).bind (fun x => some x) = some q
  rw [eq]; rfl

def seen (p : baire_space) (z : ℕ) :=
  if prefixSum (row p z.unpair.1) z.unpair.2 = 0 then 0 else 1

theorem seen_computable : LambdaComputable (fun p => some (seen p)) := by
  obtain ⟨P, hP⟩ := prefixProgram
  have h := ((hP.reindex (projection_computes false)).dataInput
    (((projection_computes true).comp (projection_computes true)).pair
      (projection_computes false)).uniform.query).map reverseZero_computes
  apply totalProgram (P := _)
  convert h.map reverseZero_computes using 1
  funext p z
  simp only [seen, Nat.unpair_pair, Bool.false_eq_true, ite_false, ite_true]
  change (if prefixSum (row p z.unpair.1) z.unpair.2 = 0 then 0 else 1) =
    if (if prefixSum (row p z.unpair.1) z.unpair.2 = 0 then 1 else 0) = 0 then 1 else 0
  split <;> simp

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Parallel decisions compute a limit
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{Approximating parallel answers.} Put $x_s(k)=0$ if $\sum_{i<s}p_k(i)=0$ and $x_s(k)=1$
    otherwise. The same prefix sum with queries redirected to row $k$ computes this array.
    Each coordinate changes at most once, and its limit is the required bit. There need be no
    single stage at which all coordinates have settled.
-/
theorem parallel_limit : StrongReduces parallelLpo limitProblem := by
  refine ⟨_, _, seen_computable, idComputable, ?_⟩
  intro Γ hΓ p hp
  obtain ⟨r, hr⟩ := hp
  have he : r ∈ limitProblem (seen p) := by
    intro k
    rcases hr k with ⟨h, hz⟩ | ⟨h, i, hi⟩
    · change r k = 0 at h
      refine ⟨0, fun s _ => ?_⟩
      simp [row, seen, Nat.unpair_pair, prefixZero, h, row] at hz ⊢
      exact fun j _ => hz j
    · change r k = 1 at h
      refine ⟨i+1, fun s hs => ?_⟩
      have hn : prefixSum (row p k) s ≠ 0 := fun e => hi ((prefixZero _ _).mp e i hs)
      unfold row
      simp [seen, Nat.unpair_pair, hn, h]
  obtain ⟨q, eq, hq⟩ := hΓ _ ⟨r, he⟩
  have e : q = r := by
    funext k
    obtain ⟨M, hM⟩ := hq k
    obtain ⟨N, hN⟩ := he k
    exact (hM _ (le_max_left M N)).symm.trans (hN _ (le_max_right M N))
  subst q
  exact ⟨r, by simp [strongWeihrauchPostprocess, eq], hr⟩

def changes (p : baire_space) (z : ℕ) :=
  let k := z.unpair.1.unpair.1
  let s := z.unpair.1.unpair.2
  if row p k s = row p k (s + z.unpair.2) then 0 else 1

theorem changes_computable : LambdaComputable (fun p => some (changes p)) := by
  have hk := (projection_computes true).comp (projection_computes true)
  have hs := (projection_computes false).comp (projection_computes true)
  have ht := hs.add (projection_computes false)
  have h := ((hk.pair hs).uniform.query.combine (hk.pair ht).uniform.query
    equalityTerm_closed (fun a b => if a = b then 1 else 0) equalityTerm_apply).map reverseZero_computes
  apply totalProgram (P := _)
  convert h using 1
  funext p z
  simp only [changes, row, Nat.pair_unpair, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp

private theorem programMap (P : AlphaTerm) (hP : P.Closed) :
    ∃ H, LambdaComputable H ∧ ∀ p q : baire_space, (∀ n, OracleRuns p P n (q n)) → H p = some q := by
  classical
  let D (p : baire_space) := ∃ q : baire_space, ∀ n, OracleRuns p P n (q n)
  let H : PartialNameMap := fun p => if h : D p then some h.choose else none
  refine ⟨H, ⟨P, hP, ?_⟩, ?_⟩
  · intro p q e n m
    unfold H at e
    split at e
    next h =>
      cases e
      exact ⟨fun hr => (h.choose_spec n).output_unique hr, fun he => he ▸ h.choose_spec n⟩
    next => contradiction
  · intro p q h
    have hd : D p := ⟨q, h⟩
    rw [show H p = some hd.choose from dite_eq_left hd]
    exact congrArg some (funext fun n => (hd.choose_spec n).output_unique (h n))

/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: statement
  kind: theorem
  title: Parallel decisions compute a limit
-/
/-@ booklink:
  source: polish-space-book/weihrauch-reducibility.md
  target: proof
  excerpt: |
    \emph{Finding stable coordinates.} For each $\NatPair{k}{s}$ ask $\LimitedOmniscienceProblem$
    whether some $t$ satisfies $x_s(k)\ne x_{s+t}(k)$. Two queries, addition and the numerical
    equality test followed by a zero test produce the input bit at $t$. Once the parallel answer
    arrives, search in increasing order for the first $s$ whose answer is zero. Such an $s$ exists
    for each $k$. The search term of §{sec:lambda-input-search} reads the answer component at
    $\NatPair{k}{s}$, and the projection onto the original input then gives $x_s(k)$ at that address.
    This last query explains why the postprocessor retains the input.
    \end{proof}
-/
theorem limit_parallel : Reduces limitProblem parallelLpo := by
  classical
  let T := nameRecursionStep rightProgram
  have ht : T.Closed := nameRecursionStep_closed (rightProgram_computes univ).1
  have hi := numericalIdentity_computes.uniform
  have hs := searchProgram_closed ht
  have ha := pairOutputProgram_closed hi.1 hs
  have hl := (leftProgram_computes univ).1
  obtain ⟨H, hH, run⟩ := programMap _ (relativeComposeProgram_closed hl ha)
  refine ⟨_, H, changes_computable, hH, ?_⟩
  intro Γ hΓ p hp
  obtain ⟨r, hr⟩ := hp
  have hd : (parallelLpo (changes p)).Nonempty := by
    choose q hq using fun i => lpo_domain_nonempty (row (changes p) i)
    exact ⟨fun i => q i 0, fun i => hq i⟩
  obtain ⟨q, eq, hq⟩ := hΓ _ hd
  refine ⟨r, ?_, hr⟩
  simp [ordinaryWeihrauchPostprocess, eq]
  apply run
  intro k
  have good (s : ℕ) : q (Nat.pair k s) = 0 ↔ ∀ t, row p k s = row p k (s+t) := by
    have he : q (Nat.pair k s) = 0 ↔ ∀ t, row (changes p) (Nat.pair k s) t = 0 := by
      rcases hq (Nat.pair k s) with ⟨e, h⟩ | ⟨e, t, h⟩
      · exact iff_of_true e h
      · exact iff_of_false (by change q _ = 1 at e; omega) (fun hh => h (hh t))
    rw [he]
    simp [row, changes, Nat.unpair_pair]
  obtain ⟨N, hN⟩ := hr k
  have hex : ∃ s, q (Nat.pair k s) = 0 :=
    ⟨N, (good N).mpr fun t => (hN N le_rfl).trans (hN _ (by omega)).symm⟩
  let j := Nat.find hex
  have hj : q (Nat.pair k j) = 0 := Nat.find_spec hex
  have test (i : ℕ) : Relation.ReflTransGen (OracleStep (typeTwoPairName p q))
      (app (app (app T (var 0)) (numeral k)) (numeral i)) (numeral (q (Nat.pair k i))) := by
    apply (beta_steps_oracle (nameRecursionStep_start (rightProgram_computes univ).1 k i)).trans
    simpa [OracleRuns] using (typeTwoComputes_iff_runs.mp (rightProgram_computes univ)).2
      ⟨typeTwoPairName p q, trivial⟩ (Nat.pair k i)
  have hit := searchProgram_hit (p := typeTwoPairName p q) ht k j
    (by simpa only [hj] using test j) (by
      intro i h
      obtain ⟨a, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.find_min hex h)
      exact ⟨a, by simpa only [e] using test i⟩)
  apply relativeComposeProgram_runs hl ha (pairOutputProgram_runs hi.1 hs (hi.2 _ k) hit)
  have e := ((good j).mp hj N).trans (hN _ (by omega))
  rw [← e]
  simpa [row] using (typeTwoComputes_iff_runs.mp (leftProgram_computes univ)).2
    ⟨typeTwoPairName p q, trivial⟩ (Nat.pair k j)

end PolishSpaceBook.WeihrauchChoice
