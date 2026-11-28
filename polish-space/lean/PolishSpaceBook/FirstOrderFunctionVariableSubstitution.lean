module

public import PolishSpaceBook.FirstOrderTermGraphUniqueness

@[expose] public section

/-!
# Function elimination commutes with variable substitution

Use the same fresh witness block before and after substitution. Within this
block only the argument graphs and the output of the operation can change.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace PolishSpaceBook.NamedFirstOrder
open FirstOrder Language AlphaFormula
universe u v z
variable {L : Language.{u,v}} {ι : ℕ → Type z}
/-- Bounds on both terms bound every variable after substitution. -/
theorem termSubst_vars_below (t r : L.Term ℕ) (x B : ℕ)
    (ht : ∀ a ∈ t.varFinset, a < B) (hr : ∀ a ∈ r.varFinset, a < B) :
    ∀ a ∈ (termSubst t x r).varFinset, a < B := by
  intro a ha
  rcases (mem_varFinset_termSubst t x r a).mp ha with ha | ha
  · exact ht a ha.1
  · exact hr a ha.2

namespace FunctionDefinitions
variable (D : FunctionDefinitions L ι)

/-- An atomic relation can use any admissible starting index for its witnesses. -/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    For a relation or equality, use the common starting index $B$ for the argument witnesses in both translations.
    This is admissible after either substitution. Pairing the corresponding witness positions, as in the proof of
    bound-name invariance, identifies these formulas up to $\alpha$-equivalence with the translations using their
    originally chosen indices. Translation also commutes with variable substitution by the earlier lemma.
-/
theorem eliminate_rel_at {n : ℕ} (R : L.Relations n)
    (ts : Fin n → (L.sum (functionSymbols ι)).Term ℕ) (B : ℕ)
    (ht : ∀ i a, a ∈ (ts i).varFinset → a < B) :
    D.eliminate (rel (Sum.inl R) ts) = D.withValues ts B (relationValues R B) := by
  change D.withValues ts (valueBound ts) (relationValues R (valueBound ts)) = _
  apply Corresponds.eq
  apply D.withValues_corresponds ts ts Eq _ _ _ _ (fun i => TermRel.refl (ts i)) (valueBound_spec ts) ht
  exact Corresponds.rel R (fun i => .var (bindBlock_position Eq n _ _ i))

/-- An equality can use any admissible starting index for its two witnesses. -/
theorem eliminate_equal_at (t r : (L.sum (functionSymbols ι)).Term ℕ) (B : ℕ)
    (ht : ∀ a ∈ t.varFinset, a < B) (hr : ∀ a ∈ r.varFinset, a < B) :
    D.eliminate (equal t r) = D.withValues ![t,r] B (equalValues B) := by
  change D.withValues ![t,r] (valueBound ![t,r]) (equalValues (valueBound ![t,r])) = _
  apply Corresponds.eq
  refine D.withValues_corresponds ![t,r] ![t,r] Eq _ _ _ _ (fun i => TermRel.refl _) (valueBound_spec _) ?_ ?_
  · intro i; fin_cases i
    · exact ht
    · exact hr
  · exact Corresponds.equal (.var (bindBlock_position Eq 2 _ _ 0)) (.var (bindBlock_position Eq 2 _ _ 1))

private theorem subst_conjoin (n : ℕ) (φ : Fin n → AlphaFormula L) (x y : ℕ) :
    (conjoin n φ).subst x (.var y) = conjoin n (fun i => (φ i).subst x (.var y)) := by
  induction n with
  | zero => simp only [conjoin, subst_binary, subst_falsum]
  | succ n ih => rw [conjoin, subst_binary, ih, conjoin]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    First consider term graphs. By independence of the starting index we can use the same index on both
    sides, above the indices of $x$, $y$, the output and all term variables. Induct on the term. For a variable,
    substitute in the equality, including its output if that is replaced. At a function application the witness
    variables are distinct from $x$ and $y$, so substitution passes through their quantifiers. Apply induction
    to the argument graphs. In the final conjunct the witnesses stay fixed, and the output is replaced as
    prescribed, by literal substitution in the equation or by composition of simultaneous instances.
-/
private theorem graph_subst_at (t : (L.sum (functionSymbols ι)).Term ℕ) (w x y B : ℕ)
    (hx : x < B) (hy : y < B) :
    (D.termGraph t w B).subst x (.var y) =
      D.termGraph (termSubst t x (.var y)) (if w = x then y else w) B := by
  induction t generalizing w B with
  | var a =>
    simp only [termGraph, subst_equal, termSubst, Term.subst]
    split_ifs <;> rfl
  | @func n f ts ih =>
    have hchildren (i : Fin n) :
        (D.termGraph (ts i) (B+i.val) (B+n)).subst x (.var y) =
          D.termGraph (termSubst (ts i) x (.var y)) (B+i.val) (B+n) := by
      simpa only [ite_eq_right (show B+i.val ≠ x by omega)] using
        ih i (B+i.val) (B+n) (by omega) (by omega)
    have hop : (D.operationGraph f (fun i => .var (B+i.val)) w).subst x (.var y) =
        D.operationGraph f (fun i => .var (B+i.val)) (if w = x then y else w) := by
      rw [D.operationGraph_eq_instance, D.operationGraph_eq_instance,
        simultaneous_subst _ _ _ _ (D.fv_operationTemplate f)]
      congr 1
      funext i
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Term.subst]; split <;> rfl
      | cast i => simp only [Fin.snoc_castSucc, Term.subst, ite_eq_right (show B+i.val ≠ x by omega)]
    rw [termGraph, subst_existsBlock_below n B _ x y hx hy, subst_binary, hop, subst_conjoin]
    simp only [hchildren, termSubst, Term.subst, termGraph]

theorem termGraph_subst_var (t : (L.sum (functionSymbols ι)).Term ℕ) (w x y B C : ℕ)
    (hw : w < B) (ht : ∀ a ∈ t.varFinset, a < B)
    (hw' : (if w = x then y else w) < C)
    (ht' : ∀ a ∈ (termSubst t x (.var y)).varFinset, a < C) :
    (D.termGraph t w B).subst x (.var y) =
      D.termGraph (termSubst t x (.var y)) (if w = x then y else w) C := by
  let K := B+C+x+y+1
  rw [D.termGraph_bound_independent t w B K hw (by unfold K; omega) ht
    (by intro a ha; have := ht a ha; unfold K; omega),
    D.graph_subst_at t w x y K (by unfold K; omega) (by unfold K; omega)]
  exact D.termGraph_bound_independent _ _ K C (by unfold K; omega) hw'
    (by intro a ha; have := ht' a ha; unfold K; omega) ht'

private theorem subst_withValues_at {n : ℕ} (ts : Fin n → (L.sum (functionSymbols ι)).Term ℕ)
    (B x y : ℕ) (hx : x < B) (hy : y < B) (ρ : AlphaFormula L)
    (hρ : ρ.fv ⊆ temporaryNames n B) :
    (D.withValues ts B ρ).subst x (.var y) =
      D.withValues (fun i => termSubst (ts i) x (.var y)) B ρ := by
  have h : x ∉ ρ.fv := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hρ hm)
    omega
  rw [withValues, subst_existsBlock_below n B _ x y hx hy, subst_binary, subst_absent _ _ _ h,
    subst_conjoin, withValues]
  have hc (i : Fin n) :
      (D.termGraph (ts i) (B+i.val) (B+n)).subst x (.var y) =
        D.termGraph (termSubst (ts i) x (.var y)) (B+i.val) (B+n) := by
    simpa only [ite_eq_right (show B+i.val ≠ x by omega)] using
      D.graph_subst_at (ts i) (B+i.val) x y (B+n) (by omega) (by omega)
  simp only [hc]

/-- Make the original binders fresh once, then recurse on the original formula. -/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Variable substitution and elimination
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    Choose a representative of $\varphi$ whose bound names avoid $x$ and $y$. Induct on this formula.
    At an atom use common fresh witnesses and the term result. Connectives act componentwise, and substitution
    passes under each quantifier on both sides because its binder is neither $x$ nor $y$. This proves the
    identity even if $y$ already occurs freely.
-/
theorem eliminate_subst_var (φ : AlphaFormula (L.sum (functionSymbols ι))) (x y : ℕ) :
    D.eliminate (φ.subst x (.var y)) = (D.eliminate φ).subst x (.var y) := by
  obtain ⟨ψ,rfl,hb⟩ := φ.exists_fresh_rep {x,y}
  induction ψ with
  | falsum => rfl
  | equal t u =>
    let B := valueBound ![t,u] + x + y + 1
    have hx : x < B := by unfold B; omega
    have hy : y < B := by unfold B; omega
    have ht (a) (ha : a ∈ t.varFinset) : a < B := by
      have := valueBound_spec ![t,u] 0 a ha; unfold B; omega
    have hu (a) (ha : a ∈ u.varFinset) : a < B := by
      have := valueBound_spec ![t,u] 1 a ha; unfold B; omega
    change D.eliminate ((equal t u).subst x (.var y)) = (D.eliminate (equal t u)).subst x (.var y)
    rw [subst_equal, D.eliminate_equal_at _ _ B (termSubst_vars_below t (.var y) x B ht (by simpa using hy))
      (termSubst_vars_below u (.var y) x B hu (by simpa using hy)), D.eliminate_equal_at t u B ht hu,
      D.subst_withValues_at ![t,u] B x y hx hy _ (fv_equalValues_subset _)]
    congr 2
    funext i
    fin_cases i <;> rfl
  | rel R ts =>
    rcases R with R | R
    · let B := valueBound ts + x + y + 1
      have hx : x < B := by unfold B; omega
      have hy : y < B := by unfold B; omega
      have ht (i a) (ha : a ∈ (ts i).varFinset) : a < B := by
        have := valueBound_spec ts i a ha; unfold B; omega
      change D.eliminate ((rel (Sum.inl R) ts).subst x (.var y)) =
        (D.eliminate (rel (Sum.inl R) ts)).subst x (.var y)
      rw [subst_rel, D.eliminate_rel_at R _ B
        (fun i => termSubst_vars_below (ts i) (.var y) x B (ht i) (by simpa using hy)),
        D.eliminate_rel_at R ts B ht, D.subst_withValues_at ts B x y hx hy _ (fv_relationValues_subset R _)]
    · nomatch R
  | binary c φ ψ ihφ ihψ =>
    have hd := Finset.disjoint_union_left.mp hb
    change D.eliminate ((binary c (AlphaFormula.mk φ) (AlphaFormula.mk ψ)).subst x (.var y)) =
      (D.eliminate (binary c (AlphaFormula.mk φ) (AlphaFormula.mk ψ))).subst x (.var y)
    rw [subst_binary, eliminate_binary, eliminate_binary, subst_binary, ihφ hd.1, ihψ hd.2]
  | quant q z φ ih =>
    have hd : z ∉ ({x,y} : Finset ℕ) ∧ Disjoint φ.boundNames {x,y} := Finset.disjoint_insert_left.mp hb
    have hz : z ≠ x ∧ z ≠ y := by simpa using hd.1
    change D.eliminate ((quant q z (AlphaFormula.mk φ)).subst x (.var y)) =
      (D.eliminate (quant q z (AlphaFormula.mk φ))).subst x (.var y)
    rw [subst_quant_fresh _ _ _ _ _ hz.1 (by simpa using hz.2), eliminate_quant, eliminate_quant,
      subst_quant_fresh _ _ _ _ _ hz.1 (by simpa using hz.2), ih hd.2]

private theorem eliminate_pass (φ : AlphaFormula (L.sum (functionSymbols ι))) (ps : List (ℕ × ℕ)) :
    D.eliminate (φ.substSequence (ps.map fun p => (p.1, .var p.2))) =
      (D.eliminate φ).substSequence (ps.map fun p => (p.1, .var p.2)) := by
  induction ps generalizing φ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, substSequence, ih, eliminate_subst_var]

/-- Both passes use the same fresh block, including when different inputs have the same image. -/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    Finally, apply it successively to the two passes defining
    simultaneous substitution, choosing temporary names fresh for both formulas. The translation introduces
    no new free variables, so the same temporary names work on both sides even when inputs have repeated images.
-/
theorem eliminate_simultaneous_vars {n : ℕ} (φ : AlphaFormula (L.sum (functionSymbols ι)))
    (a : Fin n → ℕ) (hf : φ.fv ⊆ Finset.range n) :
    D.eliminate (φ.simultaneous (fun i => .var (a i))) =
      (D.eliminate φ).simultaneous (fun i => .var (a i)) := by
  have he := Finset.Subset.trans (D.fv_eliminate_subset φ) hf
  have hb : φ.substitutionBound (fun i => .var (a i)) =
      (D.eliminate φ).substitutionBound (fun i => .var (a i)) := by
    simp only [substitutionBound, Finset.union_eq_right.mpr hf, Finset.union_eq_right.mpr he,
      argumentVars, Term.varFinset]
  rw [simultaneous, simultaneous, hb, simultaneousAt, simultaneousAt]
  let B := (D.eliminate φ).substitutionBound (fun i => .var (a i))
  have h₁ := D.eliminate_pass φ (List.ofFn fun i : Fin n => (i.val, B+i.val))
  have h₂ := D.eliminate_pass (φ.substSequence (renameInputs n B))
    (List.ofFn fun i : Fin n => (B+i.val, a i))
  simp only [List.map_ofFn, Function.comp_def] at h₁ h₂
  exact h₂.trans (congrArg (fun ψ : AlphaFormula L => ψ.substSequence (fillInputs (fun i => .var (a i)) B)) h₁)

end FunctionDefinitions
end PolishSpaceBook.NamedFirstOrder
