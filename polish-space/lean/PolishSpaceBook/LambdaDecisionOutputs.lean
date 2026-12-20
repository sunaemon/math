module

public import PolishSpaceBook.LambdaNumericalQueries

@[expose] public section

namespace PolishSpaceBook.LambdaRelative
open NamedLambda NamedLambda.AlphaTerm

/-- A predicate result under the same oracle and input convention as numerical computation. -/
def ReturnsBool (ε : ℕ → ℕ) (P : AlphaTerm) (n : ℕ) (b : Bool) : Prop :=
  Relation.ReflTransGen (OracleStep ε) (app (app P (var 0)) (numeral n))
    (if b then trueTerm else falseTerm)

def selectAnswers (A B : AlphaTerm) := lam 7 (app (app (var 7) A) B)

theorem selectAnswers_closed {A B : AlphaTerm} (ha : A.Closed) (hb : B.Closed) :
    (selectAnswers A B).Closed := by
  unfold selectAnswers Closed
  rw [fv_lam, fv_app, fv_app, fv_var, ha, hb]
  decide

theorem selectAnswers_apply {A B : AlphaTerm} (ha : A.Closed) (hb : B.Closed) (X : AlphaTerm) :
    Beta (app (selectAnswers A B) X) (app (app X A) B) := by
  simpa only [selectAnswers, subst_app, subst_var, ite_true,
    subst_closed _ _ _ ha, subst_closed _ _ _ hb] using
    Beta.contract 7 (app (app (var 7) A) B) X

/-- Read a numerical bit as a Church truth value. -/
def decodeDecision (P : AlphaTerm) :=
  mapOutputProgram (selectAnswers falseTerm trueTerm) (mapOutputProgram zeroTestTerm P)

/-- Pass a decision to a numerical characteristic-function computation. -/
def encodeDecision (P : AlphaTerm) :=
  mapOutputProgram (selectAnswers (numeral 1) (numeral 0)) P

theorem decodeDecision_closed {P : AlphaTerm} (hP : P.Closed) : (decodeDecision P).Closed :=
  mapOutputProgram_closed (selectAnswers_closed falseTerm_closed trueTerm_closed)
    (mapOutputProgram_closed zeroTestTerm_closed hP)

theorem encodeDecision_closed {P : AlphaTerm} (hP : P.Closed) : (encodeDecision P).Closed :=
  mapOutputProgram_closed (selectAnswers_closed (numeral_closed 1) (numeral_closed 0)) hP

/-@ booklink:
  source: polish-space-book/appendix-type-two-computation.md
  target: proof
  excerpt: |
    For a Church boolean $b$, the term $b\,\ChurchNumeral{1}\,\ChurchNumeral{0}$ gives its numerical bit.
    For a bit $v$, the term $\LambdaZeroTest\,v\,\LambdaFalse\,\LambdaTrue$ recovers its truth value.
    Encode the outputs of the two deciders this way. Complement reverses the bit and intersection multiplies the bits.
    Decode the resulting bit to obtain the decision. These closed operations preserve termination on every valid input.
    Iterate intersection for a finite family and return $\LambdaTrue$ for the empty family.
-/
theorem decodeDecision_runs {ε P n} (hP : P.Closed) (b : Bool)
    (hr : OracleRuns ε P n (if b then 1 else 0)) : ReturnsBool ε (decodeDecision P) n b := by
  apply (beta_steps_oracle (mapOutputProgram_start
    (selectAnswers_closed falseTerm_closed trueTerm_closed) (mapOutputProgram_closed zeroTestTerm_closed hP) n)).trans
  apply (oracle_steps_app_right _ ((beta_steps_oracle (mapOutputProgram_start zeroTestTerm_closed hP n)).trans
    (oracle_steps_app_right _ hr))).trans
  apply (beta_steps_oracle (.single (selectAnswers_apply falseTerm_closed trueTerm_closed _))).trans
  cases b
  · exact beta_steps_oracle (branch_zero _ _ (by rw [falseTerm_closed]; simp))
  · exact beta_steps_oracle (branch_succ 0 _ _)

/-@ booklink:
  source: polish-space-book/appendix-type-two-computation.md
  target: proof
  excerpt: |
    For a Church boolean $b$, the term $b\,\ChurchNumeral{1}\,\ChurchNumeral{0}$ gives its numerical bit.
    For a bit $v$, the term $\LambdaZeroTest\,v\,\LambdaFalse\,\LambdaTrue$ recovers its truth value.
    Encode the outputs of the two deciders this way. Complement reverses the bit and intersection multiplies the bits.
    Decode the resulting bit to obtain the decision. These closed operations preserve termination on every valid input.
    Iterate intersection for a finite family and return $\LambdaTrue$ for the empty family.
-/
theorem encodeDecision_runs {ε P n} (hP : P.Closed) (b : Bool)
    (hr : ReturnsBool ε P n b) : OracleRuns ε (encodeDecision P) n (if b then 1 else 0) := by
  apply (beta_steps_oracle (mapOutputProgram_start
    (selectAnswers_closed (numeral_closed 1) (numeral_closed 0)) hP n)).trans
  apply (oracle_steps_app_right _ hr).trans
  apply (beta_steps_oracle (.single (selectAnswers_apply (numeral_closed 1) (numeral_closed 0) _))).trans
  cases b
  · exact beta_steps_oracle (falseTerm_apply _ _)
  · exact beta_steps_oracle (trueTerm_apply _ _ (by rw [numeral_closed]; simp))

/-- Decisions on a fixed numerical coding. Only valid inputs have prescribed results. -/
def DecidesOn (c : α → ℕ) (ε : ℕ → ℕ) (P : AlphaTerm) (R : α → Prop) : Prop :=
  P.Closed ∧ ∀ a, (R a → ReturnsBool ε P (c a) true) ∧
    (¬ R a → ReturnsBool ε P (c a) false)

theorem ReturnsBool.incompatible {ε P n} (hp : P.Closed)
    (yes : ReturnsBool ε P n true) (no : ReturnsBool ε P n false) : False := by
  have h := (encodeDecision_runs hp true yes).output_unique (encodeDecision_runs hp false no)
  contradiction

end PolishSpaceBook.LambdaRelative
