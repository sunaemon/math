module

public import PolishSpaceBook.FirstOrderNamedSubstitution

@[expose] public section

/-!
# Free variables of capture-free first-order substitution

The replacement contributes free variables exactly when the replaced variable
occurs freely. The proof follows both recursive calls in the fresh-binder case.
-/

namespace PolishSpaceBook.NamedFirstOrder
open FirstOrder Language
universe u v
variable {L : Language.{u,v}}

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Substitution into a term
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    This is immediate from the definition of substitution into a term.
    \end{proof}
-/
theorem termSubst_not_free (t : L.Term ℕ) (x : ℕ) (r : L.Term ℕ)
    (hx : x ∉ t.varFinset) : termSubst t x r = t := by
  induction t with
  | var y =>
    have hy : y ≠ x := by simpa [Term.varFinset, eq_comm] using hx
    simp [termSubst, Term.subst, hy]
  | func f ts ih =>
    simp only [termSubst, Term.subst]
    congr 1
    funext i
    apply ih i
    intro h
    exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Free variables of substitution
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    Fix a variable $x$ and a term $t$. For a set $A$ of variables, put
    $$D(A):=\bigcup_{y\in A}\FreeVars{y\subst{x}{t}}
    =\begin{cases}
    (\SetDifference{A}{\{x\}})\cup\FreeVars{t} & \CaseIf{x\in A},\\
    A & \CaseIf{x\notin A}.
    \end{cases}$$
    In terms of $D$, the lemma asserts that for every term $t_0$ and every formula $\varphi$,
    $$\begin{aligned}
    \FreeVars{t_0\subst{x}{t}}&=D(\FreeVars{t_0}),\\
    \FreeVars{\varphi\subst{x}{t}}&=D(\FreeVars{\varphi}).
    \end{aligned}$$
    By definition, $D$ preserves arbitrary unions, so $D(\bigcup_{i\in I} A_i)=\bigcup_{i\in I}D(A_i)$
    for every family of sets of variables.

    The claim for terms is immediate by structural induction on $t_0$.
-/
theorem mem_varFinset_termSubst (t : L.Term ℕ) (x : ℕ) (r : L.Term ℕ) (v : ℕ) :
    v ∈ (termSubst t x r).varFinset ↔
      (v ∈ t.varFinset ∧ v ≠ x) ∨ (x ∈ t.varFinset ∧ v ∈ r.varFinset) := by
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst y; simp [termSubst, Term.subst, Term.varFinset]
    · have hx : x ∉ (Term.var y : L.Term ℕ).varFinset := by simp [Term.varFinset, Ne.symm hy]
      rw [termSubst_not_free _ x r hx]
      simp [Term.varFinset, Ne.symm hy]
      aesop
  | func f ts ih =>
    simp only [termSubst, Term.subst, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    change (∃ i, v ∈ (termSubst (ts i) x r).varFinset) ↔ _
    simp_rw [ih]
    aesop

namespace Formula

theorem subst_falsum (x : ℕ) (t : L.Term ℕ) : (falsum : Formula L).subst x t = falsum := rfl

theorem subst_equal (a b : L.Term ℕ) (x : ℕ) (t : L.Term ℕ) :
    (equal a b).subst x t = equal (termSubst a x t) (termSubst b x t) := rfl

theorem subst_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term ℕ)
    (x : ℕ) (t : L.Term ℕ) :
    (rel R ts).subst x t = rel R (fun i => termSubst (ts i) x t) := rfl

theorem subst_binary (c : Connective) (φ ψ : Formula L) (x : ℕ) (t : L.Term ℕ) :
    (binary c φ ψ).subst x t = binary c (φ.subst x t) (ψ.subst x t) := by
  simp only [subst, nodes, substFuel]
  congr 1
  · exact substFuel_stable _ φ x t _ (by omega) le_rfl
  · exact substFuel_stable _ ψ x t _ (by omega) le_rfl

theorem nodes_subst (φ : Formula L) (x : ℕ) (t : L.Term ℕ) :
    (φ.subst x t).nodes = φ.nodes := nodes_substFuel _ _ _ _

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    We prove the claim for formulas by induction on formula length.
    Assume the claim holds for every shorter formula and every substitution.
    For $\bot$ we have $D(\emptyset)=\emptyset$. The term case gives
    $$\begin{aligned}
    \FreeVars{R(t_1,\ldots,t_n)\subst{x}{t}}
    &=\bigcup_{i=1}^n D(\FreeVars{t_i})\\
    &=D(\FreeVars{R(t_1,\ldots,t_n)}),\\
    \FreeVars{(t_0=t_1)\subst{x}{t}}
    &=D(\FreeVars{t_0})\cup D(\FreeVars{t_1})\\
    &=D(\FreeVars{t_0=t_1}).
    \end{aligned}$$
    For a binary connective the induction hypotheses give
    $$\begin{aligned}
    \FreeVars{(\varphi\star\psi)\subst{x}{t}}
    &=D(\FreeVars{\varphi})\cup D(\FreeVars{\psi})\\
    &=D(\FreeVars{\varphi\star\psi}).
    \end{aligned}$$

    Consider $\Qbind{y}{\varphi}$. If $y=x$, substitution stops, so
    $$\begin{aligned}
    \FreeVarsFormula{(\Qbind{x}{\varphi})\subst{x}{t}}
    &=\SetDifference{\FreeVars{\varphi}}{\{x\}}\\
    &=D(\SetDifference{\FreeVars{\varphi}}{\{x\}})\\
    &=D(\FreeVars{\Qbind{x}{\varphi}}).
    \end{aligned}$$
    If $y\ne x$ and $y\notin\FreeVars{t}$, only $y$ itself can contribute $y$ to $D(\FreeVars{\varphi})$. Hence
    $$\begin{aligned}
    \FreeVarsFormula{(\Qbind{y}{\varphi})\subst{x}{t}}
    &=\SetDifference{\FreeVars{\varphi\subst{x}{t}}}{\{y\}}\\
    &=\SetDifference{D(\FreeVars{\varphi})}{\{y\}}\\
    &=D(\SetDifference{\FreeVars{\varphi}}{\{y\}})\\
    &=D(\FreeVars{\Qbind{y}{\varphi}}).
    \end{aligned}$$

    Finally, suppose $y\ne x$ and $y\in\FreeVars{t}$. Let $z$ be the prescribed fresh variable.
    Since $z\notin\FreeVars{\varphi}$, the induction hypothesis for the renaming gives
    $$\SetDifference{\FreeVars{\varphi\subst{y}{z}}}{\{z\}}=\SetDifference{\FreeVars{\varphi}}{\{y\}}.$$
    Since $\FormulaLength{\varphi\subst{y}{z}}=\FormulaLength{\varphi}$, we can apply the induction hypothesis again
    to the substitution of $t$ for $x$ in $\varphi\subst{y}{z}$.
    Using $z\ne x$ and $z\notin\FreeVars{t}$ as in the preceding case, we obtain
    $$\begin{aligned}
    \FreeVarsFormula{(\Qbind{y}{\varphi})\subst{x}{t}}
    &=\SetDifference{\FreeVars{\varphi\subst{y}{z}\subst{x}{t}}}{\{z\}}\\
    &=\SetDifference{D(\FreeVars{\varphi\subst{y}{z}})}{\{z\}}\\
    &=D(\SetDifference{\FreeVars{\varphi\subst{y}{z}}}{\{z\}})\\
    &=D(\SetDifference{\FreeVars{\varphi}}{\{y\}})\\
    &=D(\FreeVars{\Qbind{y}{\varphi}}).
    \end{aligned}$$
    \end{proof}
-/
private theorem mem_fv_subst_bounded (k : ℕ) (φ : Formula L) (x : ℕ) (t : L.Term ℕ)
    (v : ℕ) (hk : φ.nodes ≤ k) :
    v ∈ (φ.subst x t).fv ↔ (v ∈ φ.fv ∧ v ≠ x) ∨ (x ∈ φ.fv ∧ v ∈ t.varFinset) := by
  induction k generalizing φ x t v with
  | zero => have := nodes_pos φ; omega
  | succ k ih =>
    cases φ with
    | falsum => simp [subst_falsum, fv]
    | equal a b =>
      simp only [subst_equal, fv, Finset.mem_union, mem_varFinset_termSubst]
      tauto
    | rel R ts =>
      simp only [subst_rel, fv, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_varFinset_termSubst]
      aesop
    | binary c φ ψ =>
      have hφ : φ.nodes ≤ k := by simp only [nodes] at hk; omega
      have hψ : ψ.nodes ≤ k := by simp only [nodes] at hk; omega
      simp only [subst_binary, fv, Finset.mem_union, ih φ x t v hφ, ih ψ x t v hψ]
      tauto
    | quant q y φ =>
      have hφ : φ.nodes ≤ k := by simpa only [nodes, Nat.add_le_add_iff_right] using hk
      rw [subst_quant]
      by_cases hy : y = x
      · simp only [ite_eq_left hy]
        subst y
        simp only [fv, Finset.mem_erase]
        tauto
      · simp only [ite_eq_right hy]
        by_cases hfree : y ∉ t.varFinset
        · simp only [ite_eq_left hfree, fv, Finset.mem_erase, ih φ x t v hφ]
          have hv : v ∈ t.varFinset → v ≠ y := fun hv he => hfree (he ▸ hv)
          have hxy : x ≠ y := Ne.symm hy
          tauto
        · simp only [ite_eq_right hfree]
          let z := NamedLambda.Term.fresh (φ.fv ∪ t.varFinset ∪ {x})
          have hz : z ∉ φ.fv ∧ z ∉ t.varFinset ∧ z ≠ x := by
            simpa only [z, Finset.mem_union, Finset.mem_singleton, not_or, and_assoc]
              using NamedLambda.Term.fresh_not_mem (φ.fv ∪ t.varFinset ∪ {x})
          have hv := ih φ y (.var z) v hφ
          have hx := ih φ y (.var z) x hφ
          simp only [Term.varFinset, Finset.mem_singleton] at hv hx
          have ho := ih (φ.subst y (.var z)) x t v (by simpa only [nodes_subst] using hφ)
          change v ∈ ((φ.subst y (.var z)).subst x t).fv.erase z ↔ _
          simp only [fv, Finset.mem_erase]
          rw [ho, hv, hx]
          have hvφ : v ∈ φ.fv → v ≠ z := fun hv he => hz.1 (he ▸ hv)
          have hvt : v ∈ t.varFinset → v ≠ z := fun hv he => hz.2.1 (he ▸ hv)
          have hxy : x ≠ y := Ne.symm hy
          have hxz : x ≠ z := Ne.symm hz.2.2
          clear ih hv hx ho hk hφ hfree hz
          tauto

/-- Exact free variables, including substitution for a variable that is absent. -/
theorem mem_fv_subst (φ : Formula L) (x : ℕ) (t : L.Term ℕ) (v : ℕ) :
    v ∈ (φ.subst x t).fv ↔ (v ∈ φ.fv ∧ v ≠ x) ∨ (x ∈ φ.fv ∧ v ∈ t.varFinset) :=
  mem_fv_subst_bounded φ.nodes φ x t v le_rfl

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Free variables of substitution
-/
theorem fv_subst (φ : Formula L) (x : ℕ) (t : L.Term ℕ) :
    (φ.subst x t).fv = φ.fv.erase x ∪ if x ∈ φ.fv then t.varFinset else ∅ := by
  ext v
  simp only [mem_fv_subst, Finset.mem_union, Finset.mem_erase]
  split_ifs <;> simp_all <;> tauto

/-- Literal named substitution can rename a binder even when the variable is absent. -/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    The two formulas need not be identical, since substitution may rename a bound variable even when $x$ is absent.
-/
theorem absent_substitution_can_rename (L : Language.{u,v}) :
    ∃ φ : Formula L, 1 ∉ φ.fv ∧ φ.subst 1 (.var 0) ≠ φ := by
  refine ⟨.quant .all 0 .falsum, by simp [fv], ?_⟩
  rw [subst_quant]
  simp only [show (0 : ℕ) ≠ 1 by decide, ite_false, Term.varFinset,
    Finset.mem_singleton, not_true_eq_false, subst_falsum]
  intro h
  have he : NamedLambda.Term.fresh ((falsum : Formula L).fv ∪ ({0} : Finset ℕ) ∪ {1}) = 0 := by
    injection h
  have hn := NamedLambda.Term.fresh_not_mem ((falsum : Formula L).fv ∪ ({0} : Finset ℕ) ∪ {1})
  rw [he] at hn
  exact hn (by simp)

end Formula
end PolishSpaceBook.NamedFirstOrder
