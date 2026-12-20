module

public import PolishSpaceBook.LambdaOracleOutputSearch
public import PolishSpaceBook.LambdaDecisionOutputs

@[expose] public section

namespace PolishSpaceBook.NamedLambda.AlphaTerm
open PolishSpaceBook.LambdaRelative
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def trueSyntax : Term := .lam 1 (.lam 2 (.var 1))

/-- The stage input is the pair of a program/input pair and a certificate bound. -/
def truthCertificate (p : ℕ → ℕ) (z : ℕ) : Bool :=
  Term.boundedInputTest p (Term.oracleProgramInput z.unpair.1.unpair.1 z.unpair.1.unpair.2) trueSyntax z.unpair.2

def truthSource := numericalCompose (uncurryNumerical oracleInputCodeTerm) (numericalProjectionTerm true)

theorem truthSource_computes : NumericalComputes truthSource
    (fun z => (Term.oracleProgramInput z.unpair.1.unpair.1 z.unpair.1.unpair.2).code) :=
  (uncurryNumerical_computes oracleInputCodeTerm_closed _ oracleInputCodeTerm_apply).comp (projection_computes true)

def truthCertificateBody (O Z : AlphaTerm) :=
  app (app (app (app boundedInputTerm O) (app truthSource Z)) (numeral trueSyntax.code))
    (app (numericalProjectionTerm false) Z)

def truthCertificateProgram := lam 70 (lam 71 (truthCertificateBody (var 70) (var 71)))

/-@ booklink:
  source: polish-space-book/appendix-effective-computational-constructions.md
  target: prose
  excerpt: |
    Now fix an accepting program index $e$ and a code $a_\ast$ known to be accepted. Write
    $$\begin{aligned}
    a(z)&:=\LambdaNumericProjection{1}z,\qquad r(z):=\LambdaNumericProjection{2}z,\\
    \LambdaAcceptanceTest{e}&:=\lambdaab{o}{\lambdaab{z}{
     \LambdaBoundedInputCheck\,o\,(\LambdaQueryInputCodeProgram\,\ChurchNumeral{e}\,a(z))
     \,\ChurchNumeral{\LambdaSyntaxCode{\LambdaTrue}}\,r(z)}},\\
    \LambdaTotalEnumeration{e}{a_\ast}&:=\lambdaab{o}{\lambdaab{z}{
     \LambdaLeCase{\ChurchNumeral{1}}{\LambdaAcceptanceTest{e}\,o\,z}{a(z)}{\ChurchNumeral{a_\ast}}}}.
    \end{aligned}$$
    Expand the abbreviations inside the displayed abstractions. The acceptance test returns one exactly when the
    finite bound certifies output $\LambdaTrue$, and returns zero otherwise. Thus the comparison selects the candidate code
    on success and the fixed accepted code on failure. Every component computation terminates.
-/
theorem truthCertificate_computes : UniformNumericalComputes truthCertificateProgram
    (fun ε z => if truthCertificate ε z then 1 else 0) := by
  have hf := truthSource_computes.1
  have hp := (projection_computes false).1
  have hc := numeral_closed trueSyntax.code
  constructor
  · unfold truthCertificateProgram truthCertificateBody Closed
    simp only [fv_lam, fv_app, fv_var, show boundedInputTerm.fv = ∅ from boundedInputTerm_closed,
      show truthSource.fv = ∅ from hf, show (numericalProjectionTerm false).fv = ∅ from hp,
      show (numeral trueSyntax.code).fv = ∅ from hc]
    decide
  intro ε z
  have h₁ : Beta (app truthCertificateProgram (var 0)) (lam 71 (truthCertificateBody (var 0) (var 71))) := by
    have he : (lam 71 (truthCertificateBody (var 70) (var 71))).subst 70 (var 0) =
        lam 71 (truthCertificateBody (var 0) (var 71)) := by
      rw [subst_lam_fresh _ _ 71 70 (by decide) (by simp [fv_var])]
      simp [truthCertificateBody, subst_app, subst_var, subst_closed _ _ _ boundedInputTerm_closed,
        subst_closed _ _ _ hc, subst_closed _ _ _ hp, subst_closed _ _ _ hf]
    rw [← he]
    exact Beta.contract 70 _ _
  have h₂ : Beta (app (lam 71 (truthCertificateBody (var 0) (var 71))) (numeral z))
      (truthCertificateBody (var 0) (numeral z)) := by
    convert Beta.contract 71 (truthCertificateBody (var 0) (var 71)) (numeral z) using 1
    simp [truthCertificateBody, subst_app, subst_var, subst_closed _ _ _ boundedInputTerm_closed,
      subst_closed _ _ _ hc, subst_closed _ _ _ hp, subst_closed _ _ _ hf]
  apply (beta_steps_oracle (.tail (.single (.app_left _ h₁)) h₂)).trans
  apply (oracle_steps_app (oracle_steps_app_left (oracle_steps_app_right (app boundedInputTerm (var 0))
    (beta_steps_oracle (truthSource_computes.2 z))) (numeral trueSyntax.code)) (beta_steps_oracle ((projection_computes false).2 z))).trans
  simpa only [Term.decode_code, truthCertificate, Bool.false_eq_true, ite_false] using boundedInputTerm_apply ε
    (Term.oracleProgramInput z.unpair.1.unpair.1 z.unpair.1.unpair.2).code trueSyntax.code z.unpair.2

theorem true_certificate_iff (ε : ℕ → ℕ) (e n : ℕ) :
    (∃ s, Term.boundedInputTest ε (Term.oracleProgramInput e n) trueSyntax s = true) ↔
      ReturnsBool ε (Term.closedProgram e) n true := by
  rw [← Term.oracle_steps_iff_bounded_input_test]
  change Relation.ReflTransGen (OracleStep ε)
    (app (app (mk (Term.programSyntax e)) (var 0)) (mk (Term.churchNumeral n))) trueTerm ↔ _
  rw [Term.mk_programSyntax, Term.mk_churchNumeral]
  rfl

end PolishSpaceBook.NamedLambda.AlphaTerm
