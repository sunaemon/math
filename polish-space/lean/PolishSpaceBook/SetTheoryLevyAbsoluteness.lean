module

public import PolishSpaceBook.SetTheoryLevyHierarchy
public import PolishSpaceBook.SetTheoryTransitiveModelDefinitions

@[expose] public section

/-! # Low-level absoluteness after allowing ZFC-provably equivalent formulas -/

namespace PolishSpaceBook.SetTheoryModels
open FirstOrder Language ForcingFormulas
universe u

/-- Absoluteness retains all parameters in the smaller domain. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A formula $\varphi$ is \termdefineas{absoluteness}{absolute} between transitive classes $M \IncludedIn N$ if
    $\varphi^M \leftrightarrow
    \varphi^N$ on parameters in $M$.
-/
def IsAbsoluteBetween (M N : ZFClass.{u}) (hMN : M ⊆ N)
    {n : ℕ} (φ : ForcingFormulas.Formula n) : Prop :=
  ∀ xs : Fin n → ClassDomain M,
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (inclusion hMN ∘ xs)

/-- Bounded formulas satisfy the book's parameter-preserving definition. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: statement
  kind: theorem
  title: Lévy absoluteness
-/
theorem delta_zero_isAbsoluteBetween (M N : ZFClass.{u}) (hMN : M ⊆ N)
    (hM : ∀ a, M a → ∀ b ∈ a, M b) {n : ℕ} {φ : ForcingFormulas.Formula n}
    (hφ : IsDeltaZero φ) : IsAbsoluteBetween M N hMN φ :=
  delta_zero_absolute M N hMN hM hφ

/-- Infinity ensures that models of the actual ZFC theory have a nonempty domain. -/
theorem fullZFC_model_nonempty (M : Type*) [membershipLanguage.Structure M]
    (hM : M ⊨ fullZFCTheory) : Nonempty M := by
  have hi : M ⊨ infinitySentence := hM.realize_of_mem _ ZFCAxiom.infinity
  obtain ⟨x, _⟩ := (AbstractMembership.models_infinity_iff M).mp hi
  exact ⟨x⟩

open NamedFirstOrder

/-- Soundness on exactly the finite context used by a derivation, including for empty tuples. -/
theorem finite_equivalence_realize {n : ℕ} {φ ψ : ForcingFormulas.Formula n}
    {Γ : Context membershipLanguage}
    (hd : Derives Γ (AlphaFormula.biimp
      (AlphaFormula.mk (boundedToNamed φ)) (AlphaFormula.mk (boundedToNamed ψ))))
    {D : Type*} [membershipLanguage.Structure D] (hne : Nonempty D)
    (hΓ : ∀ s : ℕ → D, Γ.Realize s) (xs : Fin n → D) :
    φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim xs := by
  obtain ⟨d⟩ := hne
  let s (k : ℕ) : D := if hk : k < n then xs ⟨k, hk⟩ else d
  have he : (fun i : Fin n => s i.val) = xs := by
    funext i
    simp only [s, dite_eq_left i.isLt]
  have ht := hd.sound s (hΓ s)
  simp only [AlphaFormula.biimp, AlphaFormula.realize_binary, Connective.eval,
    AlphaFormula.realize_mk, realize_boundedToNamed, he] at ht
  exact ⟨ht.1, ht.2⟩

/-- Extract the finite support before choosing either domain or the parameter tuple. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: statement
  kind: theorem
  title: Lévy absoluteness
-/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    For a formula provably equivalent over ZFC to one of those forms, fix a proof and collect its finite set of axioms.
    In each nonempty domain satisfying those axioms, extend the parameter tuple to an assignment by using a fixed
    element at the remaining variables. Soundness gives the equivalence in both domains. Apply the syntactic result
    between the two uses of this equivalence.
-/
theorem levySigma_one_upward_finite {n : ℕ} {φ : ForcingFormulas.Formula n}
    (hφ : LevySigma 1 φ) :
    ∃ Γ : Context membershipLanguage, (∀ θ ∈ Γ, θ ∈ namedFullZFCTheory) ∧
      ∀ (M N : ZFClass.{u}) (hMN : M ⊆ N), (∀ a, M a → ∀ b ∈ a, M b) →
      Nonempty (ClassDomain M) → Nonempty (ClassDomain N) →
      (∀ s : ℕ → ClassDomain M, Γ.Realize s) → (∀ s : ℕ → ClassDomain N, Γ.Realize s) →
      ∀ xs : Fin n → ClassDomain M,
        φ.Realize Empty.elim xs → φ.Realize Empty.elim (inclusion hMN ∘ xs) := by
  obtain ⟨ψ, hψ, Γ, hΓ, hd⟩ := (levySigma_one_iff φ).mp hφ
  refine ⟨Γ, hΓ, ?_⟩
  intro M N hMN hM hm hn hmΓ hnΓ xs h
  apply (finite_equivalence_realize hd hn hnΓ (inclusion hMN ∘ xs)).mpr
  exact sigma_one_upward M N hMN hM hψ xs
    ((finite_equivalence_realize hd hm hmΓ xs).mp h)

/-- Extract the finite support before choosing either domain or the parameter tuple. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: statement
  kind: theorem
  title: Lévy absoluteness
-/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    For a formula provably equivalent over ZFC to one of those forms, fix a proof and collect its finite set of axioms.
    In each nonempty domain satisfying those axioms, extend the parameter tuple to an assignment by using a fixed
    element at the remaining variables. Soundness gives the equivalence in both domains. Apply the syntactic result
    between the two uses of this equivalence.
-/
theorem levyPi_one_downward_finite {n : ℕ} {φ : ForcingFormulas.Formula n}
    (hφ : LevyPi 1 φ) :
    ∃ Γ : Context membershipLanguage, (∀ θ ∈ Γ, θ ∈ namedFullZFCTheory) ∧
      ∀ (M N : ZFClass.{u}) (hMN : M ⊆ N), (∀ a, M a → ∀ b ∈ a, M b) →
      Nonempty (ClassDomain M) → Nonempty (ClassDomain N) →
      (∀ s : ℕ → ClassDomain M, Γ.Realize s) → (∀ s : ℕ → ClassDomain N, Γ.Realize s) →
      ∀ xs : Fin n → ClassDomain M,
        φ.Realize Empty.elim (inclusion hMN ∘ xs) → φ.Realize Empty.elim xs := by
  obtain ⟨ψ, hψ, Γ, hΓ, hd⟩ := (levyPi_one_iff φ).mp hφ
  refine ⟨Γ, hΓ, ?_⟩
  intro M N hMN hM hm hn hmΓ hnΓ xs h
  apply (finite_equivalence_realize hd hm hmΓ xs).mpr
  exact pi_one_downward M N hMN hM hψ xs
    ((finite_equivalence_realize hd hn hnΓ (inclusion hMN ∘ xs)).mp h)

/-- ZFC equivalence can be unfolded on both domains before applying raw Sigma-one absoluteness. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: statement
  kind: theorem
  title: Lévy absoluteness
-/
theorem levySigma_one_upward (M N : ZFClass.{u}) (hMN : M ⊆ N)
    (hM : IsTransitiveClassModel M fullZFCTheory) (hN : IsTransitiveClassModel N fullZFCTheory)
    {n : ℕ} {φ : ForcingFormulas.Formula n} (hφ : LevySigma 1 φ)
    (xs : Fin n → ClassDomain M) :
    φ.Realize Empty.elim xs → φ.Realize Empty.elim (inclusion hMN ∘ xs) := by
  classical
  obtain ⟨ψ, hψ, heq⟩ := (levySigma_one_iff φ).mp hφ
  let dM := Classical.choice (fullZFC_model_nonempty (ClassDomain M) hM.2)
  let dN := Classical.choice (fullZFC_model_nonempty (ClassDomain N) hN.2)
  intro h
  apply (heq.sound_fin hN.2 dN (inclusion hMN ∘ xs)).mpr
  exact sigma_one_upward M N hMN hM.1 hψ xs ((heq.sound_fin hM.2 dM xs).mp h)

/-- The Pi-one direction likewise retains the proof-equivalence hypotheses in both domains. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: statement
  kind: theorem
  title: Lévy absoluteness
-/
theorem levyPi_one_downward (M N : ZFClass.{u}) (hMN : M ⊆ N)
    (hM : IsTransitiveClassModel M fullZFCTheory) (hN : IsTransitiveClassModel N fullZFCTheory)
    {n : ℕ} {φ : ForcingFormulas.Formula n} (hφ : LevyPi 1 φ)
    (xs : Fin n → ClassDomain M) :
    φ.Realize Empty.elim (inclusion hMN ∘ xs) → φ.Realize Empty.elim xs := by
  classical
  obtain ⟨ψ, hψ, heq⟩ := (levyPi_one_iff φ).mp hφ
  let dM := Classical.choice (fullZFC_model_nonempty (ClassDomain M) hM.2)
  let dN := Classical.choice (fullZFC_model_nonempty (ClassDomain N) hN.2)
  intro h
  apply (heq.sound_fin hM.2 dM xs).mpr
  exact pi_one_downward M N hMN hM.1 hψ xs ((heq.sound_fin hN.2 dN _).mp h)

end PolishSpaceBook.SetTheoryModels
