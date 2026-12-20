module

public import PolishSpaceBook.LambdaNumericalFunctions
public import PolishSpaceBook.LambdaHeadNormalization
public import Mathlib.Data.Part

@[expose] public section

/-! # Finite-arity partial numerical functions in the book's lambda calculus -/

noncomputable section
namespace PolishSpaceBook.NamedLambda.AlphaTerm

/-- Apply the actual numeral arguments from left to right, retaining every parameter. -/
def applyNumerals : {k : ℕ} → AlphaTerm → (Fin k → ℕ) → AlphaTerm
  | 0, P, _ => P
  | k + 1, P, v => applyNumerals (k := k) (app P (numeral (v 0))) (fun i => v i.succ)

/-- Undefined means that there is no finite reduction to any numeral. -/
/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A computation is a finite or infinite sequence of beta-reductions. A term \termdefine{halts with value} $V$ when it
    reduces in finitely many steps to a numeral or data value $V$ in the chosen encoding.
    For natural-number outputs we use distinct normal-form numerals. By
    \termuseas{Uniqueness of lambda normal forms}{uniqueness of normal forms}, a term cannot reduce to two distinct such
    numerals.
-/
def numericalValue (P : AlphaTerm) : Part ℕ where
  Dom := ∃ m, Relation.ReflTransGen Beta P (numeral m)
  get h := h.choose

theorem mem_numericalValue_iff (P : AlphaTerm) (m : ℕ) :
    m ∈ numericalValue P ↔ Relation.ReflTransGen Beta P (numeral m) := by
  change (∃ h : ∃ m, Relation.ReflTransGen Beta P (numeral m), h.choose = m) ↔ _
  constructor
  · rintro ⟨h, rfl⟩
    exact h.choose_spec
  · intro h
    exact ⟨⟨m, h⟩, numeral_output_unique (Exists.choose_spec
      (⟨m, h⟩ : ∃ m, Relation.ReflTransGen Beta P (numeral m))) h⟩

/-- Exact partial values, including exclusion of numeral outputs off the domain. -/
/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
def ComputesPartial {k : ℕ} (P : AlphaTerm) (f : (Fin k → ℕ) → Part ℕ) : Prop :=
  P.Closed ∧ ∀ v m, Relation.ReflTransGen Beta (applyNumerals P v) (numeral m) ↔ m ∈ f v

/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
def LambdaComputable {k : ℕ} (f : (Fin k → ℕ) → Part ℕ) : Prop :=
  ∃ P, ComputesPartial P f

/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
def LambdaComputableTotal {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  LambdaComputable (fun v => Part.some (f v))

/-- Select two closed answers with the result of a unary term. -/
def pureChoice (P A B : AlphaTerm) :=
  lam 7 (app (app (app P (var 7)) A) B)

theorem pureChoice_closed {P A B : AlphaTerm} (hp : P.Closed) (ha : A.Closed) (hb : B.Closed) :
    (pureChoice P A B).Closed := by
  unfold pureChoice Closed
  rw [fv_lam, fv_app, fv_app, fv_app, hp, fv_var, ha, hb]
  decide

theorem pureChoice_apply {P A B : AlphaTerm} (hp : P.Closed) (ha : A.Closed) (hb : B.Closed) (n : ℕ) :
    Beta (app (pureChoice P A B) (numeral n)) (app (app (app P (numeral n)) A) B) := by
  simpa only [pureChoice, subst_app, subst_var, ite_true, subst_closed _ _ _ hp,
    subst_closed _ _ _ ha, subst_closed _ _ _ hb] using
    Beta.contract 7 (app (app (app P (var 7)) A) B) (numeral n)

/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
def LambdaDecidable (A : Set ℕ) : Prop := by
  classical
  exact ∃ P : AlphaTerm, P.Closed ∧ ∀ n, Relation.ReflTransGen Beta (app P (numeral n))
    (if n ∈ A then trueTerm else falseTerm)

theorem lambdaDecidable_iff_characteristic (A : Set ℕ) [DecidablePred (· ∈ A)] :
    LambdaDecidable A ↔ ∃ P, NumericalComputes P (fun n => if n ∈ A then 1 else 0) := by
  constructor
  · rintro ⟨P, hp, h⟩
    refine ⟨_, pureChoice_closed hp (numeral_closed 1) (numeral_closed 0), fun n => ?_⟩
    apply (Relation.ReflTransGen.single (pureChoice_apply hp (numeral_closed 1) (numeral_closed 0) n)).trans
    apply (beta_steps_app_left (beta_steps_app_left (h n) _) _).trans
    by_cases hn : n ∈ A
    · simpa only [hn, ite_true] using trueTerm_apply (numeral 1) (numeral 0) (by rw [numeral_closed]; simp)
    · simpa only [hn, ite_false] using falseTerm_apply (numeral 1) (numeral 0)
  · rintro ⟨P, hp, h⟩
    let Z := numericalCompose zeroTestTerm P
    have hz : Z.Closed := by
      unfold Z numericalCompose Closed
      rw [fv_lam, fv_app, fv_app, zeroTestTerm_closed, hp, fv_var]
      decide
    refine ⟨_, pureChoice_closed hz falseTerm_closed trueTerm_closed, fun n => ?_⟩
    apply (Relation.ReflTransGen.single (pureChoice_apply hz falseTerm_closed trueTerm_closed n)).trans
    have start : Beta (app Z (numeral n)) (app zeroTestTerm (app P (numeral n))) := by
      simpa only [Z, numericalCompose, subst_app, subst_var, ite_true,
        subst_closed _ _ _ zeroTestTerm_closed, subst_closed _ _ _ hp] using
        Beta.contract 40 (app zeroTestTerm (app P (var 40))) (numeral n)
    apply (beta_steps_app_left (beta_steps_app_left
      ((Relation.ReflTransGen.single start).trans (beta_steps_app_right _ (h n))) _) _).trans
    by_cases hn : n ∈ A
    · simpa only [hn, ite_true] using branch_succ 0 falseTerm trueTerm
    · simpa only [hn, ite_false] using branch_zero falseTerm trueTerm (by rw [falseTerm_closed]; simp)

/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
def LambdaEnumerable (A : Set ℕ) : Prop :=
  ∃ f : (Fin 1 → ℕ) → Part ℕ, LambdaComputable f ∧ ∀ n, (f ![n]).Dom ↔ n ∈ A

theorem computesPartial_numericalValue {k : ℕ} {P : AlphaTerm} (hP : P.Closed) :
    ComputesPartial P (fun v : Fin k → ℕ => numericalValue (applyNumerals P v)) :=
  ⟨hP, fun _v m => (mem_numericalValue_iff _ m).symm⟩

/-- The existing total unary API is the special case of the exact partial API. -/
theorem computesPartial_some_iff (P : AlphaTerm) (f : ℕ → ℕ) :
    ComputesPartial P (fun v : Fin 1 → ℕ => Part.some (f (v 0))) ↔ NumericalComputes P f := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun n => ?_⟩
    exact (h ![n] (f n)).mpr (by simp)
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun v m => ?_⟩
    change Relation.ReflTransGen Beta (app P (numeral (v 0))) (numeral m) ↔ _
    constructor
    · intro hm
      have he := numeral_output_unique hm (h (v 0))
      simpa only [Part.mem_some_iff] using he
    · intro hm
      have he : m = f (v 0) := by simpa only [Part.mem_some_iff] using hm
      exact he.symm ▸ h (v 0)

/-- Halting semidecision and domains of computable partial functions agree. -/
/-@ booklink:
  source: polish-space-book/appendix-lambda-calculus-computability.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    A partial function
    $$
    \PartialFunctionMap{\varphi}{\seqPower{\omega}{k}}{\omega}
    $$
    is \termdefine{lambda-computable} if a closed lambda term $P$ satisfies the following condition for every input
    $\vec n$ and every output $m$. On the corresponding Church numerals, $P\vec n$ reduces to the numeral for $m$
    if and only if $\varphi(\vec n)=m$. In particular, when the function is undefined at the input, the term has
    no numeral output. A total function is computable if it is lambda-computable and defined on every input.
    A set $A\IncludedIn\omega$
    is \termdefine{decidable} if a closed term returns $\LambdaTrue$ on its members and $\LambdaFalse$ elsewhere.
    By the bit conversions above, this is equivalent to computability of its numerical characteristic function.
    It is \termdefine{recursively enumerable} if a partial computable function halts exactly on its members.
-/
theorem lambdaEnumerable_iff (A : Set ℕ) :
    LambdaEnumerable A ↔ ∃ P : AlphaTerm, P.Closed ∧ ∀ n,
      (∃ m, Relation.ReflTransGen Beta (app P (numeral n)) (numeral m)) ↔ n ∈ A := by
  constructor
  · rintro ⟨f, ⟨P, hc, hp⟩, hd⟩
    refine ⟨P, hc, fun n => ?_⟩
    rw [← hd n]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨h, _⟩ := (hp ![n] m).mp hm
      exact h
    · intro h
      exact ⟨(f ![n]).get h, (hp ![n] _).mpr ⟨h, rfl⟩⟩
  · rintro ⟨P, hc, hd⟩
    exact ⟨fun v => numericalValue (applyNumerals P v),
      ⟨P, computesPartial_numericalValue hc⟩, hd⟩

/-- A total numerical input transformation preserves the exact semidecision domain. -/
theorem LambdaEnumerable.preimage {A : Set ℕ} (hA : LambdaEnumerable A)
    {F : AlphaTerm} {f : ℕ → ℕ} (hf : NumericalComputes F f) : LambdaEnumerable (f ⁻¹' A) := by
  obtain ⟨P, hc, hp⟩ := (lambdaEnumerable_iff A).mp hA
  apply (lambdaEnumerable_iff _).mpr
  refine ⟨numericalCompose P F, ?_, fun n => ?_⟩
  · unfold numericalCompose Closed
    simp only [fv_lam, fv_app, fv_var]
    rw [hc, hf.1]
    simp
  · have hb : Beta (app (numericalCompose P F) (numeral n))
        (app P (app F (numeral n))) := by
      simpa only [numericalCompose, subst_app, subst_var, ite_true,
        subst_closed _ _ _ hc, subst_closed _ _ _ hf.1] using
        Beta.contract 40 (app P (app F (var 40))) (numeral n)
    have hs := (Relation.ReflTransGen.single hb).trans (beta_steps_app_right P (hf.2 n))
    change (∃ m, Relation.ReflTransGen Beta (app (numericalCompose P F) (numeral n)) (numeral m)) ↔ f n ∈ A
    rw [← hp (f n)]
    exact exists_congr (fun m => ⟨fun h => numeral_after_reduction hs h, fun h => hs.trans h⟩)

end PolishSpaceBook.NamedLambda.AlphaTerm
