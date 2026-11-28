module

public import Mathlib.ModelTheory.Order
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Range

@[expose] public section
noncomputable section

namespace PolishSpaceBook.OrderElimination
open FirstOrder Language
open scoped Classical

local instance ord (M : Type) [LinearOrder M] : Language.order.Structure M := orderStructure M

local instance ordered (M : Type) [LinearOrder M] : Language.order.OrderedStructure M :=
  ⟨fun _ => Iff.rfl⟩

theorem variableTerm {β : Type} (u : Language.order.Term β) : ∃ i, u = .var i := by
  cases u with
  | var i => exact ⟨i,rfl⟩
  | func f _ => exact isEmptyElim f

variable {M N : Type} [LinearOrder M] [LinearOrder N] {ι : Type} [Finite ι]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    For the general argument we can take either $<$ or $\le$ as primitive. In a linear order each has a
    quantifier-free definition in terms of the other.
    $$x<y\ \longleftrightarrow\ x\le y\land\neg(y\le x),\qquad
    x\le y\ \longleftrightarrow\ x<y\lor x=y.$$
-/
theorem lt_from_le (x y : M) : x < y ↔ x ≤ y ∧ ¬ y ≤ x :=
  lt_iff_le_not_ge

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    For the general argument we can take either $<$ or $\le$ as primitive. In a linear order each has a
    quantifier-free definition in terms of the other.
    $$x<y\ \longleftrightarrow\ x\le y\land\neg(y\le x),\qquad
    x\le y\ \longleftrightarrow\ x<y\lor x=y.$$
-/
theorem le_from_lt (x y : M) : x ≤ y ↔ x < y ∨ x = y :=
  le_iff_lt_or_eq

def Same (x : ι → M) (y : ι → N) : Prop := ∀ i j, x i ≤ x j ↔ y i ≤ y j

theorem extend [DenselyOrdered N] [NoMinOrder N] [NoMaxOrder N] [Nonempty N]
    {x : ι → M} {y : ι → N} (h : Same x y) (a : M) :
    ∃ b : N, ∃ g : (insert a (Set.finite_range x).toFinset : Finset M) ↪o N,
      g ⟨a, Finset.mem_insert_self ..⟩ = b ∧
      ∀ i, g ⟨x i, Finset.mem_insert_of_mem (by simp)⟩ = y i := by
  let S := (Set.finite_range x).toFinset
  have hx (z : S) : ∃ i, x i = z.val := by simpa only [S, Set.Finite.mem_toFinset, Set.mem_range] using z.property
  choose r hr using hx
  let f : S ↪o N := OrderEmbedding.ofStrictMono (fun z => y (r z)) (by
    intro s t hst
    rw [lt_iff_not_ge, ← h, hr, hr]
    exact not_le.mpr hst)
  obtain ⟨g, hg⟩ := Order.exists_orderEmbedding_insert S f a
  refine ⟨_, g, rfl, fun i => ?_⟩
  let z : S := ⟨x i, by simp [S]⟩
  refine (congrFun hg z).trans ?_
  change y (r z) = y i
  exact le_antisymm ((h _ _).mp (hr z).le) ((h _ _).mp (hr z).ge)

variable {α : Type} [Finite α] {n : ℕ}
theorem extendTuple [DenselyOrdered N] [NoMinOrder N] [NoMaxOrder N] [Nonempty N]
    {x : α → M} {y : α → N} {s : Fin n → M} {t : Fin n → N}
    (h : Same (Sum.elim x s) (Sum.elim y t)) (a : M) :
    ∃ b : N, Same (Sum.elim x (Fin.snoc s a)) (Sum.elim y (Fin.snoc t b)) := by
  obtain ⟨b,g,ha,hg⟩ := extend h a
  let S := insert a (Set.finite_range (Sum.elim x s)).toFinset
  have lift (i : α ⊕ Fin (n+1)) :
      ∃ z : S, z.val = Sum.elim x (Fin.snoc s a) i ∧ g z = Sum.elim y (Fin.snoc t b) i := by
    cases i with
    | inl j => exact ⟨_, rfl, hg (.inl j)⟩
    | inr j =>
      cases j using Fin.lastCases with
      | last => simp only [Sum.elim_inr, Fin.snoc_last]; exact ⟨_, rfl, ha⟩
      | cast k => simp only [Sum.elim_inr, Fin.snoc_castSucc]; exact ⟨_, rfl, hg (.inr k)⟩
  refine ⟨b, fun i j => ?_⟩
  obtain ⟨u, hu, hu'⟩ := lift i
  obtain ⟨v, hv, hv'⟩ := lift j
  rw [← hu, ← hv, ← hu', ← hv']
  exact g.le_iff_le.symm

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  [DenselyOrdered N] [NoMinOrder N] [NoMaxOrder N] [Nonempty N]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Record the truth of every comparison $x_i\le x_j$ in a finite table. Two tuples with the same table
    match their distinct entries in increasing order. If we add an entry on either side, we can match it on the
    other. Copy an existing entry, choose a point between consecutive entries by density, or go beyond an extreme
    using the absence of endpoints. For empty tuples choose any point.

    By induction, tuples with the same table satisfy the same formulas, even in different orders.
    The table decides atoms including equality, and the Boolean steps are immediate. For an existential formula
    match a witness by the extension just described and apply induction to the body. The reverse direction uses
    the same argument with the orders exchanged. Negation handles universal quantifiers.

    Every finite table arising this way occurs over $\QQ$, by mapping the distinct entries in order to successive
    integers. Take the disjunction over the tables of rational tuples satisfying the formula. Describe each table by
    the conjunction of its comparisons or their negations according to its entries. There are finitely many tables,
    and the induction proves the required equivalence. Empty conjunctions and disjunctions mean $\top$ and $\bot$.
    \end{proof}
-/
theorem transfer (p : Language.order.BoundedFormula α n) {x : α → M} {y : α → N}
    {s : Fin n → M} {t : Fin n → N} (h : Same (Sum.elim x s) (Sum.elim y t)) :
    p.Realize x s ↔ p.Realize y t := by
  induction p with
  | falsum => rfl
  | equal u v =>
    obtain ⟨i,rfl⟩ := variableTerm u
    obtain ⟨j,rfl⟩ := variableTerm v
    exact (le_antisymm_iff.trans (and_congr (h i j) (h j i))).trans le_antisymm_iff.symm
  | rel R ts =>
    cases R
    obtain ⟨i,hi⟩ := variableTerm (ts 0)
    obtain ⟨j,hj⟩ := variableTerm (ts 1)
    change (ts 0).realize _ ≤ (ts 1).realize _ ↔ (ts 0).realize _ ≤ (ts 1).realize _
    rw [hi,hj]
    exact h i j
  | imp _ _ ih ik => exact imp_congr (ih h) (ik h)
  | all _ ih =>
    constructor
    · intro hp b
      obtain ⟨a,ha⟩ := extendTuple (x := y) (y := x) (s := t) (t := s)
        (fun i j => (h i j).symm) b
      exact (ih (s := Fin.snoc s a) (t := Fin.snoc t b) (fun i j => (ha i j).symm)).mp (hp a)
    · intro hp a
      obtain ⟨b,hb⟩ := extendTuple h a
      exact (ih hb).mpr (hp b)

abbrev Pattern (α : Type) := α × α → Bool
def diagram (x : α → M) : Pattern α := fun ij => decide (x ij.1 ≤ x ij.2)
def describe (d : Pattern α) : Language.order.Formula α :=
  BoundedFormula.iInf fun ij : α × α =>
    let a : Language.order.Formula α := (Term.var (.inl ij.1)).le (.var (.inl ij.2))
    if d ij then a else a.not

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
theorem describe_iff (d : Pattern α) (x : α → M) : (describe d).Realize x ↔ diagram x = d := by
  rw [Formula.Realize, describe, BoundedFormula.realize_iInf, funext_iff]
  apply forall_congr'
  intro ij
  cases d ij <;> simp [diagram, Term.realize, Formula.not, BoundedFormula.realize_not]

theorem describe_qf (d : Pattern α) : (describe d).IsQF := by
  unfold describe BoundedFormula.iInf
  dsimp only
  generalize Finset.toList _ = l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih =>
    apply BoundedFormula.IsQF.inf _ ih
    dsimp only
    split
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

def Good (p : Language.order.Formula α) (d : Pattern α) : Prop :=
  ∃ x : α → ℚ, diagram x = d ∧ p.Realize x

def eliminate (p : Language.order.Formula α) : Language.order.Formula α :=
  BoundedFormula.iSup fun d : {d // Good p d} => describe d.val

theorem eliminate_qf (p : Language.order.Formula α) : (eliminate p).IsQF := by
  unfold eliminate BoundedFormula.iSup
  dsimp only
  generalize Finset.toList _ = l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (describe_qf i.val).sup ih

theorem same_formula (p : Language.order.Formula α) {x : α → M} {y : α → N}
    (h : diagram x = diagram y) : p.Realize x ↔ p.Realize y := by
  apply transfer
  rintro (i|i) (j|j) <;> try exact Fin.elim0 i
  · simpa [diagram] using congrFun h (i,j)
  · exact Fin.elim0 j

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: theorem
  title: Quantifier elimination for dense linear orders
-/
theorem eliminate_iff (p : Language.order.Formula α) (x : α → M) :
    (eliminate p).Realize x ↔ p.Realize x := by
  rw [Formula.Realize, eliminate, BoundedFormula.realize_iSup]
  constructor
  · rintro ⟨⟨d,y,hy,hp⟩,hd⟩
    exact (same_formula p (hy.trans ((describe_iff d x).mp hd).symm)).mp hp
  · intro hp
    let := (Set.finite_range x).countable.to_subtype
    obtain ⟨g⟩ := Order.embedding_from_countable_to_dense (α := Set.range x) (β := ℚ)
    let y : α → ℚ := fun i => g ⟨x i, Set.mem_range_self i⟩
    have he : diagram y = diagram x := by ext i; simp [diagram, y]
    exact ⟨⟨diagram x, y, he, (same_formula p he).mpr hp⟩, (describe_iff _ _).mpr rfl⟩

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: corollary
  title: The rational order inside the real order
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    The inclusion preserves the comparison table of each tuple of rational parameters. Both orders are dense
    without endpoints, so the preceding proof gives agreement on every formula with those parameters.
    \end{proof}
-/
theorem rationals_elementary (p : Language.order.Formula α) (x : α → ℚ) :
    p.Realize x ↔ p.Realize (fun i => (x i : ℝ)) := by
  apply same_formula
  ext i
  simp [diagram]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Which pairs of rationals admit a third rational strictly between them? In the pure order language,
    $$\exists z\,(x<z\land z<y)\quad\Longleftrightarrow\quad x<y.$$
    Projecting away $z$ leaves a single comparison.
-/
theorem rational_interval (x y : ℚ) : (∃ z, x < z ∧ z < y) ↔ x < y :=
  ⟨fun ⟨_,hx,hy⟩ => hx.trans hy, exists_between⟩

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Every order automorphism preserves these tables. Thus the action of $\mathrm{Aut}(\QQ,<)$ in
    §{sec:polish-groups-defn} preserves each parameter-free definable relation.
-/
theorem automorphism (g : ℚ ≃o ℚ) (p : Language.order.Formula α) (x : α → ℚ) :
    p.Realize x ↔ p.Realize (g ∘ x) := by
  apply same_formula
  ext i
  simp [diagram]

end PolishSpaceBook.OrderElimination
