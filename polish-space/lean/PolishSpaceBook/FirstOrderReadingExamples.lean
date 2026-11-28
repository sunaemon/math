module

public import Mathlib.ModelTheory.Order
public import PolishSpaceBook.FirstOrderTheoryConsequence
public import PolishSpaceBook.FirstOrderTarskiVaught

@[expose] public section

/-! # Capture, eigenvariables and parameters in the logic appendix -/

noncomputable section
namespace PolishSpaceBook.NamedFirstOrder.ReadingExamples
open FirstOrder Language
open PolishSpaceBook.NamedFirstOrder
universe u v
variable {L : Language.{u,v}}

def different (i j : ℕ) : NamedFirstOrder.Formula L :=
  .negation (.equal (.var i) (.var j))

/-- The first two names stand for x and y. The new binder avoids both. -/
theorem captureFree :
    ∃ z : ℕ, z ≠ 0 ∧ z ≠ 1 ∧
      ((Formula.quant .ex 1 (different 1 0) : NamedFirstOrder.Formula L).subst 0 (.var 1)) =
        .quant .ex z (different z 1) := by
  let z := NamedLambda.Term.fresh
    ((different (L := L) 1 0).fv ∪ (Term.var 1 : L.Term ℕ).varFinset ∪ {0})
  have hz := NamedLambda.Term.fresh_not_mem
    ((different (L := L) 1 0).fv ∪ (Term.var 1 : L.Term ℕ).varFinset ∪ {0})
  change z ∉ _ at hz
  have h0 : z ≠ 0 := fun h => hz (by simp [h])
  have h1 : z ≠ 1 := fun h => hz (by simp [h])
  refine ⟨z, h0, h1, ?_⟩
  rw [Formula.subst_quant, ite_eq_right (by decide), ite_eq_right (by simp)]
  change Formula.quant .ex z (((different (L := L) 1 0).subst 1 (.var z)).subst 0 (.var 1)) = _
  simp [different, Formula.negation, Formula.subst_binary, Formula.subst_equal,
    Formula.subst_falsum, termSubst, Term.subst, h0]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: example
  title: Variable capture
-/
theorem captureChangesTruth {M : Type*} [L.Structure M] [Nontrivial M] (s : ℕ → M) :
    ((Formula.quant .ex 1 (different 1 0) : NamedFirstOrder.Formula L).subst 0 (.var 1)).Realize s ∧
    ¬ (Formula.quant .ex 1 (different (L := L) 1 1)).Realize s := by
  rw [Formula.realize_subst]
  simp [different, Formula.negation, Formula.Realize, Quantifier.eval, Connective.eval,
    Term.realize, exists_ne]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: example
  title: The side condition on universal introduction
-/
/-- With x and y both assigned a, universal introduction would falsely force b = a. -/
theorem unrestrictedGeneralization {M : Type*} [L.Structure M] {a b : M} (h : b ≠ a) :
    let p : NamedFirstOrder.Formula L := .equal (.var 0) (.var 1)
    p.Realize (fun _ => a) ∧ ¬ (Formula.quant .all 0 p).Realize (fun _ => a) := by
  refine ⟨rfl, fun hall => h ?_⟩
  change ∀ m : M, Function.update (fun _ : ℕ => a) 0 m 0 =
    Function.update (fun _ : ℕ => a) 0 m 1 at hall
  simpa using hall b

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: example
  title: Double-negation elimination
-/
theorem doubleNegationTree (φ : AlphaFormula L) :
    Derives {AlphaFormula.neg (AlphaFormula.neg φ)} φ := by
  apply Derives.orElim (.excludedMiddle _ φ) (.hyp _ _)
  exact .falseElim _ (.impElim (.assumption (by simp [AlphaFormula.neg])) (.hyp _ (AlphaFormula.neg φ)))

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    A maximal consistent theory can contain $\exists x\,(x=x)$ even when the language has no closed terms.
    In $L_\in$, for instance, every term is a variable. To prove the existential clause of the truth lemma in
    §{sec:fol-term-model}, we first add constants and axioms that supply witnesses whenever the corresponding
    existential sentences hold. Only then do we take a maximal consistent extension.
-/
theorem noClosedTerm [L.IsRelational] : IsEmpty (L.Term Empty) := by
  constructor
  intro t
  cases t with
  | var i => exact isEmptyElim i
  | func f _ => exact isEmptyElim f

local instance natOrder : Language.order.Structure ℕ := orderStructure ℕ
local instance natOrdered : Language.order.OrderedStructure ℕ := ⟨fun _ => Iff.rfl⟩

def positive : Language.order.Substructure ℕ where
  carrier := {n | 0 < n}
  fun_mem := fun f => isEmptyElim f

def successor : ℕ ≃[Language.order] positive where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n.val - 1
  left_inv _ := rfl
  right_inv n := Subtype.ext (Nat.sub_add_cancel (show 1 ≤ n.val from n.property))
  map_fun' f := isEmptyElim f
  map_rel' := by
    intro n r x
    cases r
    exact Nat.succ_le_succ_iff

theorem sameSentences : ℕ ≅[Language.order] positive :=
  StrongHomClass.elementarilyEquivalent successor

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: example
  title: An isomorphism and an inclusion
-/
/-- The first coordinate is the parameter, the last the proposed witness. -/
theorem positive_not_elementary : ¬ positive.IsElementary := by
  intro h
  let φ : Language.order.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 1)).lt (.var (Sum.inr 0))
  let s : Fin 1 → positive := fun _ => ⟨1, Nat.zero_lt_one⟩
  have test (a : ℕ) :
      φ.Realize default (Fin.snoc (Subtype.val ∘ s) a) ↔ a < 1 := by
    unfold φ
    rw [Term.realize_lt]
    exact Iff.rfl
  obtain ⟨b, hb⟩ := (isElementary_iff_witnessClosed positive).mp h 1 φ s 0
    ((test 0).mpr Nat.zero_lt_one)
  exact Nat.not_lt_of_ge (show 1 ≤ b.val from b.property) ((test b.val).mp hb)

end PolishSpaceBook.NamedFirstOrder.ReadingExamples
