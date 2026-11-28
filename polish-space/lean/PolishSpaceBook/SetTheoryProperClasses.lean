module

public import PolishSpaceBook.SetTheoryBasicAbbreviations
public import PolishSpaceBook.SetTheoryOrdinalFormulas

@[expose] public section

/-! # The universe and the ordinals cannot be collected into sets -/

namespace PolishSpaceBook.SetTheoryModels
open FirstOrder Language ForcingFormulas
universe u

namespace AbstractMembership
variable {S : Type u} [membershipLanguage.Structure S]

/-- Class notation denotes the predicate of a formula with set parameters, not an extra object of the model. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    In ZFC, the objects over which variables range are \termdefineas{set in ZFC}{sets}. Given an $L_\in$-formula
    $\varphi(x,\vec y)$ and sets $\vec p$ fixed for the auxiliary free variables $\vec y$, called *set parameters*, the
    collection $\{x : \varphi(x,\vec p)\}$ is a \termdefineas{class in set theory}{class}. Every set $a$ is a class via
    $\{x : x \in a\}$; a class that is not represented by any set is a \termdefine{proper class}. A
    \termdefine{class function} is a definable functional relation: a formula $\Phi(x,y,\vec p)$ with set parameters
    $\vec p$ such that, for each set $x$ in the intended domain class, there is a unique set $y$ satisfying
    $\Phi(x,y,\vec p)$. We write $F(x)=y$ for this unique value, which remains shorthand for the defining formula. Standard
    examples of proper classes:
-/
def DefinableClass {k : ℕ} (φ : ForcingFormulas.Formula (k + 1)) (p : Fin k → S) : Set S :=
  fun x => φ.Realize Empty.elim (Fin.snoc p x)

/-- Parameter-free definable classes form the special case `k = 0`. -/
def ParameterFreeDefinableClass (φ : ForcingFormulas.Formula 1) : Set S :=
  DefinableClass φ Fin.elim0

/-- A class is a set precisely when an internal object has exactly its members. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    In ZFC, the objects over which variables range are \termdefineas{set in ZFC}{sets}. Given an $L_\in$-formula
    $\varphi(x,\vec y)$ and sets $\vec p$ fixed for the auxiliary free variables $\vec y$, called *set parameters*, the
    collection $\{x : \varphi(x,\vec p)\}$ is a \termdefineas{class in set theory}{class}. Every set $a$ is a class via
    $\{x : x \in a\}$; a class that is not represented by any set is a \termdefine{proper class}. A
    \termdefine{class function} is a definable functional relation: a formula $\Phi(x,y,\vec p)$ with set parameters
    $\vec p$ such that, for each set $x$ in the intended domain class, there is a unique set $y$ satisfying
    $\Phi(x,y,\vec p)$. We write $F(x)=y$ for this unique value, which remains shorthand for the defining formula. Standard
    examples of proper classes:
-/
def ClassIsSet (C : Set S) : Prop :=
  ∃ a : S, ∀ x : S, member x a ↔ x ∈ C

/-- Proper classes are predicates not represented by an internal set. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    In ZFC, the objects over which variables range are \termdefineas{set in ZFC}{sets}. Given an $L_\in$-formula
    $\varphi(x,\vec y)$ and sets $\vec p$ fixed for the auxiliary free variables $\vec y$, called *set parameters*, the
    collection $\{x : \varphi(x,\vec p)\}$ is a \termdefineas{class in set theory}{class}. Every set $a$ is a class via
    $\{x : x \in a\}$; a class that is not represented by any set is a \termdefine{proper class}. A
    \termdefine{class function} is a definable functional relation: a formula $\Phi(x,y,\vec p)$ with set parameters
    $\vec p$ such that, for each set $x$ in the intended domain class, there is a unique set $y$ satisfying
    $\Phi(x,y,\vec p)$. We write $F(x)=y$ for this unique value, which remains shorthand for the defining formula. Standard
    examples of proper classes:
-/
def ClassIsProper (C : Set S) : Prop := ¬ClassIsSet C

/-- A class function is a definable relation (allowing parameters) with one value at every intended input. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    In ZFC, the objects over which variables range are \termdefineas{set in ZFC}{sets}. Given an $L_\in$-formula
    $\varphi(x,\vec y)$ and sets $\vec p$ fixed for the auxiliary free variables $\vec y$, called *set parameters*, the
    collection $\{x : \varphi(x,\vec p)\}$ is a \termdefineas{class in set theory}{class}. Every set $a$ is a class via
    $\{x : x \in a\}$; a class that is not represented by any set is a \termdefine{proper class}. A
    \termdefine{class function} is a definable functional relation: a formula $\Phi(x,y,\vec p)$ with set parameters
    $\vec p$ such that, for each set $x$ in the intended domain class, there is a unique set $y$ satisfying
    $\Phi(x,y,\vec p)$. We write $F(x)=y$ for this unique value, which remains shorthand for the defining formula. Standard
    examples of proper classes:
-/
def IsDefinableClassFunction {k : ℕ} (domain : Set S) (φ : ForcingFormulas.Formula (k + 2)) (p : Fin k → S) : Prop :=
  ∀ a : S, a ∈ domain → ∃! b : S, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b)

/-- Every set is a definable class via `{x : x ∈ a}` with parameter `a`. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    In ZFC, the objects over which variables range are \termdefineas{set in ZFC}{sets}. Given an $L_\in$-formula
    $\varphi(x,\vec y)$ and sets $\vec p$ fixed for the auxiliary free variables $\vec y$, called *set parameters*, the
    collection $\{x : \varphi(x,\vec p)\}$ is a \termdefineas{class in set theory}{class}. Every set $a$ is a class via
    $\{x : x \in a\}$; a class that is not represented by any set is a \termdefine{proper class}. A
    \termdefine{class function} is a definable functional relation: a formula $\Phi(x,y,\vec p)$ with set parameters
    $\vec p$ such that, for each set $x$ in the intended domain class, there is a unique set $y$ satisfying
    $\Phi(x,y,\vec p)$. We write $F(x)=y$ for this unique value, which remains shorthand for the defining formula. Standard
    examples of proper classes:
-/
theorem set_eq_definableClass (a : S) :
    ∀ x : S, member x a ↔ x ∈ DefinableClass (memberAt (1 : Fin 2) 0) ![a] := by
  intro x
  exact (AbstractMembership.realize_memberAt S 1 0 Empty.elim (Fin.snoc ![a] x)).symm

end AbstractMembership

local instance : membershipLanguage.Structure ZFSet.{u} where
  RelMap | .mem => fun xs => xs 0 ∈ xs 1

local instance : Countable membershipLanguage.Symbols := by
  unfold Language.Symbols
  infer_instance

local instance (n : ℕ) : Countable (ForcingFormulas.Formula n) :=
  Function.Injective.countable (f := fun φ => (⟨n, φ⟩ : Σ n, ForcingFormulas.Formula n)) sigma_mk_injective

/-- Without parameters, Cantor diagonalization produces a subset of `ω` not defined by any formula. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    Fix the interpretation and count in the external metatheory. Without parameters,
    there are only countably many formulas $\varphi(x)$ while $\PowerSet{\omega}$ is
    uncountable, so there are subsets $A \IncludedIn \omega$ that are not parameter-free classes $\{x : \varphi(x)\}$.
-/
theorem exists_subset_omega_not_parameterFree_definableClass :
    ∃ A : ZFSet.{u}, A ⊆ Ordinal.omega0.toZFSet ∧
      ¬ ∃ φ : ForcingFormulas.Formula 1,
        ∀ x : ZFSet.{u}, x ∈ A ↔ x ∈ AbstractMembership.ParameterFreeDefinableClass φ := by
  have _ : Nonempty (ForcingFormulas.Formula 1) := ⟨⊥⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ForcingFormulas.Formula 1)
  let diag : Set ℕ := {n | (n : Ordinal.{u}).toZFSet ∉ AbstractMembership.ParameterFreeDefinableClass (S := ZFSet.{u}) (e n)}
  refine ⟨Ordinal.omega0.toZFSet.sep (fun x => ∃ n ∈ diag, (n : Ordinal.{u}).toZFSet = x),
    fun x hx => (ZFSet.mem_sep.mp hx).1, ?_⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨k, rfl⟩ := he φ
  have hk_mem : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    (Ordinal.mem_toZFSet_iff (o := Ordinal.omega0) (x := (k : Ordinal.{u}).toZFSet)).mpr
      ⟨k, Ordinal.lt_omega0.mpr ⟨k, rfl⟩, rfl⟩
  have hiff := hφ (k : Ordinal.{u}).toZFSet
  rw [ZFSet.mem_sep] at hiff
  have hk_diag : k ∈ diag ↔ (k : Ordinal.{u}).toZFSet ∈ AbstractMembership.ParameterFreeDefinableClass (e k) := by
    constructor
    · intro hk
      exact hiff.mp ⟨hk_mem, k, hk, rfl⟩
    · intro hk
      obtain ⟨_, n, hn, hnk⟩ := hiff.mpr hk
      have hrank : (n : Ordinal.{u}) = (k : Ordinal.{u}) := by
        have := congrArg ZFSet.rank hnk
        simpa only [Ordinal.rank_toZFSet] using this
      have : n = k := Nat.cast_injective hrank
      exact this ▸ hn
  exact not_iff_self hk_diag

/-- Burali–Forti: a set consisting of exactly all ordinals would itself be an ordinal. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    That $V$ and $\mathrm{Ord}$ are not sets is the \termdefine{Russell paradox} and \termdefine{Burali-Forti paradox}
    respectively.
-/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    *   $V := \{x : x = x\}$, the class of all sets, called the *universe*.
    *   $\mathrm{Ord} := \{x : (\forall y \in x\,\forall z \in y\, z \in x) \land \forall y \in x\,(\forall z \in y\,\forall w \in z\, w \in y)\}$,
        the class of ordinals introduced in §{sec:ordinals-von-neumann}.
-/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    \termdefineas{von Neumann ordinal}{Von Neumann's construction} packages well-order types as canonical sets. An
    \termdefine{ordinal} is a transitive set well-ordered by $\in$, where *transitive* means every element is also a subset.
    The first few:
    $$
    \begin{aligned}
    0 &:= \emptyset, &
    1 &:= \{0\}, &
    2 &:= \{0,1\},\\
    &\ldots, &
    n &:= \{0,1,\ldots,n-1\}, &
    \omega &:= \{0,1,2,\ldots\}.
    \end{aligned}
    $$
    Each ordinal $\alpha$ is the set of strictly smaller ordinals, $\alpha = \{\beta : \beta < \alpha\}$, and the order $<$
    on ordinals coincides with $\in$. The class $\mathrm{Ord}$ of all ordinals is itself well-ordered by $\in$ but is a
    proper class, not a set, by the Burali-Forti paradox. Every well-order is in fact order-isomorphic to a unique ordinal —
    see §{sec:ordinals-representation} after the recursion principle is in place.
-/
theorem no_set_of_all_ordinals :
    ¬ ∃ v : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ v ↔ x.IsOrdinal := by
  rintro ⟨v, hv⟩
  have hvo : v.IsOrdinal := by
    apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
    constructor
    · intro x hx y hy
      exact (hv y).mpr (((hv x).mp hx).mem hy)
    · intro x hx
      exact ((hv x).mp hx).isTransitive
  exact ZFSet.mem_irrefl v ((hv v).mpr hvo)

/-- Even the initial ordinals representing cardinals cannot all belong to one set. -/
/-@ booklink:
  source: polish-space-book/appendix-set-theory.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    *   $V := \{x : x = x\}$, the class of all sets, called the *universe*.
    *   $\mathrm{Ord} := \{x : (\forall y \in x\,\forall z \in y\, z \in x) \land \forall y \in x\,(\forall z \in y\,\forall w \in z\, w \in y)\}$,
        the class of ordinals introduced in §{sec:ordinals-von-neumann}.
-/
theorem no_set_contains_all_cardinalOrdinals :
    ¬ ∃ v : ZFSet.{u}, ∀ c : Cardinal.{u}, c.ord.toZFSet ∈ v := by
  rintro ⟨v, hv⟩
  have hmem := hv (Order.succ v.rank.card)
  have hlt := ZFSet.rank_lt_of_mem hmem
  rw [Ordinal.rank_toZFSet] at hlt
  exact (not_lt_of_ge (Cardinal.lt_ord_succ_card v.rank).le) hlt

end PolishSpaceBook.SetTheoryModels
