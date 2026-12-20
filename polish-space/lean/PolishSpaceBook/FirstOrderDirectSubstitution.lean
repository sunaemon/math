module

public import PolishSpaceBook.FirstOrderNamedAlpha

@[expose] public section

/-!
# Substitution by induction on alpha-equivalence

Keeping a sequence of pending substitutions lets us apply structural induction
to the original body even when a substitution must rename a binder.
-/

namespace PolishSpaceBook.NamedFirstOrder.Formula
open FirstOrder Language
universe u v
variable {L : Language.{u,v}}

namespace SubstSeq

abbrev Steps (L : Language.{u,v}) := List (ℕ × L.Term ℕ)

def act (t : L.Term ℕ) : Steps L → L.Term ℕ
  | [] => t
  | (x, r) :: σ => act (termSubst t x r) σ

def run (M : Formula L) : Steps L → Formula L
  | [] => M
  | (x, r) :: σ => run (M.subst x r) σ

def image (σ : Steps L) (x : ℕ) := act (.var x) σ

theorem image_cons (x : ℕ) (t : L.Term ℕ) (σ : Steps L) (a : ℕ) :
    image ((x, t) :: σ) a = if a = x then act t σ else image σ a := by
  by_cases h : a = x <;> simp [image, act, termSubst, Term.subst, h]

theorem act_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term ℕ) (σ : Steps L) :
    act (.func f ts) σ = .func f (fun i => act (ts i) σ) := by
  induction σ generalizing ts with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨x, t⟩ := p
    exact ih (fun i => termSubst (ts i) x t)

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    When substituting $t$ for $x$ under a quantifier binding $y$, we may have to rename $y$ to $z$.
    We must then compute $\varphi\subst{y}{z}\subst{x}{t}$, but $\varphi\subst{y}{z}$ need not be a subformula.
    To apply structural induction to the original body, we include the renaming in the sequence of substitutions
    still to be performed. Given a finite sequence $\sigma$ of substitutions and a term or formula $A$,
    write $A\sigma$ for the result of applying them in order. We allow the empty sequence.
    Two sequences $\sigma$ and $\tau$ agree on a variable $a$ if $a\sigma=a\tau$.
    By structural induction on a term, sequences agreeing on its variables give identical terms.
-/
theorem act_eq (t : L.Term ℕ) (σ τ : Steps L)
    (h : ∀ a ∈ t.varFinset, image σ a = image τ a) : act t σ = act t τ := by
  induction t with
  | var a => exact h a (by simp)
  | func f ts ih =>
    rw [act_func, act_func]
    congr 1
    funext i
    exact ih i (fun a ha => h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩))

/-- After opening the final body at w, the old binder goes to w and all
other free names take their images under the outer sequence. -/
def Under (M : Formula L) (y w : ℕ) (σ ρ : Steps L) : Prop :=
  ∀ a ∈ M.fv, image ρ a = if a = y then .var w else image σ a

theorem under_safe {M : Formula L} {y w x : ℕ} {t : L.Term ℕ} {σ ρ : Steps L}
    (hy : y ≠ x) (ht : y ∉ t.varFinset) (h : Under (M.subst x t) y w σ ρ) :
    Under M y w ((x, t) :: σ) ((x, t) :: ρ) := by
  intro a ha
  rw [image_cons, image_cons]
  by_cases ax : a = x
  · subst a
    simp only [ite_eq_right (Ne.symm hy)]
    apply act_eq
    intro b hb
    rw [h b ((mem_fv_subst ..).mpr (.inr ⟨ha, hb⟩)), ite_eq_right (show b ≠ y from fun e => ht (e ▸ hb))]
  · rw [ite_eq_right ax, ite_eq_right ax]
    exact h a ((mem_fv_subst ..).mpr (.inl ⟨ha, ax⟩))

theorem under_rename {M : Formula L} {y z w : ℕ} {σ ρ : Steps L}
    (hz : z ∉ M.fv) (h : Under (M.subst y (.var z)) z w σ ρ) :
    Under M y w σ ((y, .var z) :: ρ) := by
  intro a ha
  rw [image_cons]
  by_cases ay : a = y
  · subst a
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact (h z ((mem_fv_subst ..).mpr (.inr ⟨ha, by simp⟩))).trans (ite_eq_left rfl)
  · rw [ite_eq_right ay, ite_eq_right ay]
    exact (h a ((mem_fv_subst ..).mpr (.inl ⟨ha, ay⟩))).trans (ite_eq_right (fun e : a = z => hz (e ▸ ha)))

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    Write $(\Qbind{x}{\varphi})\sigma=\Qbind{u}{\theta}$.
    If we now rename $u$ to a fresh $w$, the resulting body is obtained from the original body by a sequence $\rho$.
    $$\theta\subst{u}{w}=\varphi\rho,\qquad
    a\rho=\begin{cases}
    w & \CaseIf{a=x},\\
    a\sigma & \CaseIf{a\ne x}
    \end{cases}
    \quad\text{for each }a\in\FreeVars{\varphi}.$$
    Let $\sigma_i$ consist of the first $i$ substitutions of $\sigma$, where $0\le i\le n$ and $n$ is its length.
    Write $u_i$ for the bound variable after these steps and $\rho_i$ for the sequence applied to the body.
    Initially $u_0=x$ and $\rho_0$ is empty. At each step we have
    $$(\Qbind{x}{\varphi})\sigma_i=\Qbind{u_i}{(\varphi\rho_i)},\qquad x\rho_i=u_i.$$
    For each $a\in\SetDifference{\FreeVars{\varphi}}{\{x\}}$ we also have
    $$a\rho_i=a\sigma_i,\qquad u_i\notin\FreeVarsTerm{a\rho_i}.$$
    Indeed, a substitution for $u_i$ is omitted from the sequence on the body, and
    $(a\rho_i)\subst{u_i}{t}=a\rho_i$ for every term $t$.
    In particular, a renaming $\subst{u_i}{z}$ changes $x\rho_i=u_i$ to $z$ and leaves $a\rho_i$ unchanged.
    The new $z$ does not occur in $a\rho_i$, since the free-variable lemma gives
    $\FreeVarsTerm{a\rho_i}\IncludedIn\FreeVarsFormula{\varphi\rho_i}$.
    Every substitution retained after any necessary renaming acts on both $a\rho_i$ and $a\sigma_i$ in the same way.
    It neither replaces the resulting bound variable nor introduces it into the term.
    Thus the identities hold by induction on $i$. Appending $\subst{u}{w}$ to $\rho_n$ gives the required $\rho$, since
    $$x\rho=u\subst{u}{w}=w,\qquad a\rho=(a\rho_n)\subst{u}{w}=a\sigma.$$
-/
theorem lift (q : Quantifier) (y : ℕ) (M : Formula L) (σ : Steps L) :
    ∃ z N, run (.quant q y M) σ = .quant q z N ∧
      ∀ w, ∃ ρ, N.subst z (.var w) = run M ρ ∧ Under M y w σ ρ := by
  induction σ generalizing y M with
  | nil =>
    refine ⟨y, M, rfl, fun w => ⟨[(y, .var w)], rfl, ?_⟩⟩
    intro a _
    exact image_cons _ _ [] _
  | cons p σ ih =>
    obtain ⟨x, t⟩ := p
    rw [run, subst_quant]
    split_ifs with hy ht
    · obtain ⟨z, N, he, h⟩ := ih y M
      refine ⟨z, N, he, fun w => ?_⟩
      obtain ⟨ρ, e, hr⟩ := h w
      refine ⟨ρ, e, fun a ha => ?_⟩
      rw [hr a ha, image_cons, hy]
      by_cases ha : a = x <;> simp [ha]
    · let u := NamedLambda.Term.fresh (M.fv ∪ t.varFinset ∪ {x})
      have hu : u ∉ M.fv ∧ u ∉ t.varFinset ∧ u ≠ x := by
        simpa only [u, Finset.mem_union, Finset.mem_singleton, not_or, and_assoc]
          using NamedLambda.Term.fresh_not_mem (M.fv ∪ t.varFinset ∪ {x})
      obtain ⟨z, N, he, h⟩ := ih u ((M.subst y (.var u)).subst x t)
      refine ⟨z, N, he, fun w => ?_⟩
      obtain ⟨ρ, e, hr⟩ := h w
      exact ⟨(y, .var u) :: (x, t) :: ρ, e, under_rename hu.1 (under_safe hu.2.2 hu.2.1 hr)⟩
    · obtain ⟨z, N, he, h⟩ := ih y (M.subst x t)
      refine ⟨z, N, he, fun w => ?_⟩
      obtain ⟨ρ, e, hr⟩ := h w
      exact ⟨(x, t) :: ρ, e, under_safe hy ht hr⟩
def Compatible (M N : Formula L) : Prop :=
  ∀ σ τ : Steps L, (∀ a ∈ M.fv, image σ a = image τ a) → Alpha (run M σ) (run N τ)

theorem compare_quant (q : Quantifier) (x y : ℕ) (M N : Formula L) (σ τ : Steps L)
    (h : ∀ w ρ υ, Under M x w σ ρ → Under N y w τ υ → Alpha (run M ρ) (run N υ)) :
    Alpha (run (.quant q x M) σ) (run (.quant q y N) τ) := by
  obtain ⟨a, A, hA, ha⟩ := lift q x M σ
  obtain ⟨b, B, hB, hb⟩ := lift q y N τ
  rw [hA, hB]
  let w := NamedLambda.Term.fresh (A.fv ∪ B.fv)
  have hw : w ∉ A.fv ∧ w ∉ B.fv := by
    simpa only [w, Finset.mem_union, not_or] using NamedLambda.Term.fresh_not_mem (A.fv ∪ B.fv)
  obtain ⟨ρ, e, hr⟩ := ha w
  obtain ⟨υ, d, hu⟩ := hb w
  refine (Alpha.rename q A a w hw.1).trans
    ((Alpha.quant q w ?_).trans (Alpha.rename q B b w hw.2).symm)
  rw [e, d]
  exact h w ρ υ hr hu

theorem Compatible.quant {M N : Formula L} (q : Quantifier) (x : ℕ)
    (hf : M.fv = N.fv) (ih : Compatible M N) : Compatible (.quant q x M) (.quant q x N) := by
  intro σ τ h
  apply compare_quant
  intro w ρ υ hr hu
  apply ih
  intro a ha
  rw [hr a ha, hu a (hf ▸ ha)]
  split
  · rfl
  · exact h a (Finset.mem_erase.mpr ⟨by assumption, ha⟩)

theorem run_binary (c : Connective) (M N : Formula L) (σ : Steps L) :
    run (.binary c M N) σ = .binary c (run M σ) (run N σ) := by
  induction σ generalizing M N with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨x, t⟩ := p
    rw [run, subst_binary, ih]
    rfl

theorem Compatible.binary {M N A B : Formula L} (c : Connective)
    (hm : Compatible M A) (hn : Compatible N B) : Compatible (.binary c M N) (.binary c A B) := by
  intro σ τ h
  rw [run_binary, run_binary]
  exact .binary c (hm _ _ (fun a ha => h a (Finset.mem_union_left _ ha)))
    (hn _ _ (fun a ha => h a (Finset.mem_union_right _ ha)))

theorem run_equal (t r : L.Term ℕ) (σ : Steps L) :
    run (.equal t r) σ = .equal (act t σ) (act r σ) := by
  induction σ generalizing t r with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨x, u⟩ := p
    exact ih (termSubst t x u) (termSubst r x u)

theorem run_rel {n : ℕ} (P : L.Relations n) (ts : Fin n → L.Term ℕ) (σ : Steps L) :
    run (.rel P ts) σ = .rel P (fun i => act (ts i) σ) := by
  induction σ generalizing ts with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨x, u⟩ := p
    exact ih (fun i => termSubst (ts i) x u)

theorem run_falsum (σ : Steps L) : run .falsum σ = .falsum := by
  induction σ with
  | nil => rfl
  | cons p σ ih => obtain ⟨x, u⟩ := p; exact ih

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    First take $\psi=\varphi$ and argue by structural induction on $\varphi$.
    The term result handles atoms, and binary connectives follow by congruence.
    For $\Qbind{x}{\theta}$ choose a common $w$ fresh for both resulting bodies.
    Let $\rho$ and $\rho'$ be the sequences on $\theta$ obtained above from $\sigma$ and $\tau$, respectively.
    For each $a\in\FreeVars{\theta}$ the hypothesis on the free variables of $\Qbind{x}{\theta}$ gives
    $$\begin{aligned}
    a\rho&=w=a\rho' && \CaseIf{a=x},\\
    a\rho&=a\sigma=a\tau=a\rho' && \CaseIf{a\ne x}.
    \end{aligned}$$
    Apply the induction hypothesis to $\theta$, restore the common quantifier and undo the two renamings.
-/
theorem compatible_refl (M : Formula L) : Compatible M M := by
  induction M with
  | falsum =>
    intro σ τ _
    rw [run_falsum, run_falsum]
    exact .refl _
  | equal t r =>
    intro σ τ h
    rw [run_equal, run_equal, act_eq t σ τ (fun a ha => h a (Finset.mem_union_left _ ha)),
      act_eq r σ τ (fun a ha => h a (Finset.mem_union_right _ ha))]
    exact .refl _
  | rel P ts =>
    intro σ τ h
    have e (i) := act_eq (ts i) σ τ (fun a ha => h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩))
    rw [run_rel, run_rel, funext e]
    exact .refl _
  | binary c _ _ ih₁ ih₂ => exact .binary c ih₁ ih₂
  | quant q x _ ih => exact .quant q x rfl ih

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    We will prove that if $\varphi\equiv_\alpha\psi$ and the sequences agree on the free variables of $\varphi$, then
    $$\varphi\sigma\equiv_\alpha\psi\tau.$$
    These are also the free variables of $\psi$. The point of allowing two different sequences is that
    substitutions on the two sides may choose different bound names.
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    Now induct on the derivation of $\varphi\equiv_\alpha\psi$.
    The preceding argument gives reflexivity. Symmetry interchanges the sequences.
    For transitivity apply the first induction hypothesis with $\sigma$ and $\tau$ and the second with $\tau$ on both sides.
    Congruence uses the same argument as in the structural induction.
    For a generating renaming from $\Qbind{x}{\theta}$ to $\Qbind{z}{(\theta\subst{x}{z})}$, take the same fresh $w$
    on both sides.
    Prepend $\subst{x}{z}$ to the sequence on the right body.
    Both sequences on $\theta$ send $x$ to $w$ if it occurs freely, and they agree on all other free variables
    since $z\notin\FreeVars{\theta}$. The reflexive case applies to $\theta$.
    Taking the same single substitution on both sides proves the first assertion.
-/
theorem compatible {M N : Formula L} (h : Alpha M N) : Compatible M N := by
  induction h with
  | refl M => exact compatible_refl M
  | symm h ih =>
    intro σ τ e
    exact (ih τ σ fun a ha => (e a (h.fv_eq ▸ ha)).symm).symm
  | trans h _ ih₁ ih₂ =>
    intro σ τ e
    exact (ih₁ σ τ e).trans (ih₂ τ τ fun _ _ => rfl)
  | binary c _ _ ih₁ ih₂ => exact .binary c ih₁ ih₂
  | quant q x h ih => exact .quant q x h.fv_eq ih
  | rename q M x z hz =>
    intro σ τ h
    apply compare_quant
    intro w ρ υ hr hu
    apply compatible_refl M ρ ((x, .var z) :: υ)
    intro a ha
    rw [hr a ha, under_rename hz hu a ha]
    split
    · rfl
    · exact h a (Finset.mem_erase.mpr ⟨by assumption, ha⟩)

end SubstSeq

open SubstSeq

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Substitution and bound-variable names
-/
theorem Alpha.subst {φ ψ : Formula L} (h : Alpha φ ψ) (x : ℕ) (t : L.Term ℕ) :
    Alpha (φ.subst x t) (ψ.subst x t) :=
  compatible h [(x, t)] [(x, t)] fun _ _ => rfl

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    For the second assertion, observe that if $z\notin\FreeVars{\varphi}$, then
    $$\varphi\subst{x}{t}\equiv_\alpha\varphi\subst{x}{z}\subst{z}{t}.$$
    The two sequences agree on every free variable of $\varphi$, so this follows from the reflexive case.
    Induct on the derivation of $\alpha$-equivalence between the quantified formulas.
    The displayed identity handles a generating renaming. For congruence under a common quantifier and bound name,
    apply the first assertion to the bodies. Reflexivity, symmetry and transitivity pass directly to the instances.
    \end{proof}
-/
theorem rename_instantiate (M : Formula L) (x z : ℕ) (t : L.Term ℕ) (hz : z ∉ M.fv) :
    Alpha (M.subst x t) ((M.subst x (.var z)).subst z t) := by
  apply compatible_refl M [(x, t)] [(x, .var z), (z, t)]
  intro a ha
  have haz : a ≠ z := fun e => hz (e ▸ ha)
  by_cases ax : a = x
  · subst a
    simp [image, act, termSubst, Term.subst]
  · simp [image, act, termSubst, Term.subst, ax, haz]

private def openBody (t : L.Term ℕ) : Formula L → Formula L
  | .quant _ x M => M.subst x t
  | _ => .falsum

private theorem openBody_alpha {M N : Formula L} (h : Alpha M N) (t : L.Term ℕ) :
    Alpha (openBody t M) (openBody t N) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | binary => exact .refl _
  | quant _ x h _ => exact h.subst x t
  | rename _ M x z hz => exact rename_instantiate M x z t hz

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Substitution and bound-variable names
-/
theorem Alpha.instantiate {q : Quantifier} {x y : ℕ} {φ ψ : Formula L}
    (h : Alpha (Formula.quant q x φ) (Formula.quant q y ψ)) (t : L.Term ℕ) :
    Alpha (φ.subst x t) (ψ.subst y t) :=
  openBody_alpha h t

end PolishSpaceBook.NamedFirstOrder.Formula
