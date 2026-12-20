module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section
namespace PolishSpaceBook.UltraproductCompactness
open FirstOrder Language Filter
universe u v
variable {L : Language.{u,v}} {I : Type*} (U : Ultrafilter I)
  (M : I → Type*) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]

/-- A counterexample on a large set gives a single counterexample sequence. -/
theorem all_sequences (P : ∀ i, M i → Prop) :
    (∀ a : ∀ i, M i, ∀ᶠ i in U, P i (a i)) ↔ ∀ᶠ i in U, ∀ b, P i b := by
  constructor
  · intro h
    by_contra hn
    have bad := U.eventually_not.mpr hn
    let a := fun i => Classical.epsilon (fun b => ¬ P i b)
    obtain ⟨i,hi,ha⟩ := (bad.and (h a)).exists
    exact Classical.epsilon_spec (not_forall.mp hi) ha
  · exact fun h a => h.mono fun i hi => hi (a i)

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Can we assemble models of the finite fragments directly? Call a subset of an index set $I$ large if it belongs
    to a fixed \termdefine{ultrafilter} $U$ on $I$. Thus $I$ is large, the empty set is not, supersets and finite
    intersections of large sets are large, and exactly one of each set and its complement is large.
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Given nonempty $L$-structures $\mathcal M_i$ for $i\in I$, form the \termdefine{ultraproduct}
    $\prod_U\mathcal M_i$ by identifying two elements of $\prod_{i\in I}M_i$ when they agree on a large set.
    Interpret functions coordinatewise. A relation holds of classes if it holds of representatives on a large set.
    These definitions are independent of representatives because each symbol has finite arity and the finitely
    many agreement sets have large intersection.
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: theorem
  title: Łoś's theorem
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Induct on the formula. Terms evaluate coordinatewise, so the atomic cases follow from the quotient and
    relation definitions. Finite intersections and the complement decision give the Boolean steps.
    If the universal formula holds on a large set, any sequence of arguments satisfies the body there.
    Conversely, if it fails on a large set, use choice to select a counterexample at each such index and any element
    elsewhere. The class of this sequence refutes the universal formula in the product by induction.
    Existential quantification follows by negation.
    \end{proof}
-/
/-- The quotient and its atomic clauses are the standard ultraproduct structure. -/
theorem los {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n)
    (x : β → ∀ i, M i) (s : Fin n → ∀ i, M i) :
    φ.Realize (fun j => (x j : (U : Filter I).Product M))
      (fun j => (s j : (U : Filter I).Product M)) ↔
    ∀ᶠ i in U, φ.Realize (fun j => x j i) (fun j => s j i) := by
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, eventually_const]
  | equal | rel => exact Ultraproduct.boundedFormula_realize_cast _ x s
  | imp _ _ ih ik => rw [BoundedFormula.realize_imp, ih, ik, ← Ultrafilter.eventually_imp]; rfl
  | @all k p ih =>
    rw [BoundedFormula.realize_all, Quotient.forall]
    refine Iff.trans (forall_congr' fun a : ∀ i, M i => ?_) (all_sequences U M
      (fun i b => p.Realize (fun j => x j i) (Fin.snoc (fun j => s j i) b)))
    have hs (i : I) : (fun j => (Fin.snoc s a : Fin (k+1) → ∀ i, M i) j i) =
        Fin.snoc (fun j => s j i) (a i) := by
      ext j
      cases j using Fin.lastCases <;> simp
    have h := ih (Fin.snoc s a)
    simp only [hs] at h
    change p.Realize _ (Fin.snoc (((↑) : (∀ i, M i) → (U : Filter I).Product M) ∘ s)
      (a : (U : Filter I).Product M)) ↔ _
    rw [← Fin.comp_snoc]
    exact h

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: corollary
  title: Compactness by ultraproducts
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Let $I$ consist of the finite subsets $s$ of $T$ and choose $\mathcal M_s\models s$.
    The cones $C_s=\{r\in I:s\IncludedIn r\}$ are nonempty and satisfy $C_s\cap C_t=C_{s\cup t}$.
    Thus $\{A\IncludedIn I:\exists s\in I\; C_s\IncludedIn A\}$ is the proper filter they generate.
    Unions of nonempty chains of proper filters are proper filters, so Zorn's lemma gives a maximal proper
    extension $U$. If $A\notin U$, some $B\in U$ misses $A$, since otherwise adjoining $A$ would still
    generate a proper filter. Thus $\SetDifference{I}{A}\in U$, proving that $U$ is an ultrafilter.
    For each $\sigma\in T$, all indices in $C_{\{\sigma\}}$
    satisfy the axiom in their chosen models. Apply \termuse{Łoś's theorem} separately to each axiom.
    We never intersect the cones for all axioms at once.
    \end{proof}
-/
theorem compactness {T : L.Theory} (hf : T.IsFinitelySatisfiable) : T.IsSatisfiable := by
  let A (s : Finset T) := s.map (Function.Embedding.subtype fun x => x ∈ T)
  let F (s : Finset T) := (hf (A s) s.map_subtype_subset).some
  let D (s : Finset T) := (F s).Carrier
  -- The cone filter is atTop. Filters are ordered by reverse inclusion.
  obtain ⟨G, hG, hcones⟩ := (eq_bot_or_exists_atom_le (atTop : Filter (Finset T))).resolve_left
    (inferInstance : NeBot (atTop : Filter (Finset T))).ne
  have : NeBot G := ⟨hG.1⟩
  have hdecide : ∀ B : Set (Finset T), Bᶜ ∉ G ↔ B ∈ G := by
    intro B
    refine ⟨fun h => ?_, compl_notMem⟩
    -- Adjoining B preserves properness unless a member of G misses B.
    have proper : G ⊓ principal B ≠ ⊥ := mt inf_principal_eq_bot.mp h
    have hmax := (isAtom_iff_le_of_ge.1 hG).2 _ proper inf_le_left
    exact le_principal_iff.mp (hmax.trans inf_le_right)
  let V := Ultrafilter.ofComplNotMemIff G hdecide
  let P := (V : Filter (Finset T)).Product D
  have hp : P ⊨ T := by
    constructor
    intro φ hφ
    let e : Empty → ∀ s, D s := Empty.elim
    let z : Fin 0 → ∀ s, D s := Fin.elim0
    have hl := los V D φ e z
    have he : ∀ᶠ s in atTop, D s ⊨ φ := eventually_atTop.2
      (show ∃ a : Finset T, ∀ s ≥ a, D s ⊨ φ from by
        refine ⟨{⟨φ,hφ⟩}, fun s hs => ?_⟩
        apply Theory.realize_sentence_of_mem (A s : L.Theory)
        exact Finset.mem_map.mpr ⟨⟨φ,hφ⟩, hs (Finset.mem_singleton_self _), rfl⟩)
    have hu : ∀ᶠ s in V, D s ⊨ φ := he.filter_mono hcones
    simp only [Sentence.Realize, Formula.Realize] at hu ⊢
    have hr := hl.mpr (hu.mono fun s h => by convert h using 1)
    rw [Subsingleton.elim (fun j => (e j : P)) (default : Empty → P),
        Subsingleton.elim (fun j => (z j : P)) (default : Fin 0 → P)] at hr
    exact hr
  exact ⟨Theory.ModelType.of T P⟩
end PolishSpaceBook.UltraproductCompactness
