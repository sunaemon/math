module

public import PolishSpaceBook.LambdaRelativeProducts
public import PolishSpaceBook.LambdaOracleSearchResult

@[expose] public section

/-! # Exact semidecision by a relative numerical search

A paired-input test is total at the fixed parameter. The search returns one
on its first successful stage and has no numerical output if all stages fail.
-/
namespace PolishSpaceBook.NamedLambda.AlphaTerm
set_option maxRecDepth 4096

/-@ booklink:
  source: polish-space-book/appendix-effective-computational-constructions.md
  target: prose
  excerpt: |
    First make the acceptance convention precise. For a closed paired-input test $T$, expand
    $$\begin{aligned}
    H_T(o,n)&:=\lambdaab{k}{\LambdaZeroTest\,
     \bigl(To(\LambdaNumericPair\,n\,k)\bigr)\,\ChurchNumeral{1}\,\ChurchNumeral{0}},\\
    \LambdaRelativeSearch{T}&:=\lambdaab{o}{\lambdaab{n}{
     \LambdaResultSearch\,H_T(o,n)\,(\lambdaab{j}{\ChurchNumeral{1}})}}.
    \end{aligned}$$
    The constant-one function is the result branch of the search and is used only after a successful test.
    All binders are chosen fresh as in §{sec:lambda-input-search}.
-/
def relativeSearchBody (T O N K : AlphaTerm) : AlphaTerm :=
  app reverseZeroTerm (app (app T O) (app (app numericalPairTerm N) K))

theorem relativeSearchBody_fv {T : AlphaTerm} (hT : T.Closed) (O N K : AlphaTerm) :
    (relativeSearchBody T O N K).fv = O.fv ∪ N.fv ∪ K.fv := by
  ext x
  simp only [relativeSearchBody,fv_app,(show T.fv = ∅ from hT),
    (show reverseZeroTerm.fv = ∅ from reverseZero_computes.1),
    (show numericalPairTerm.fv = ∅ from numericalPairTerm_closed),Finset.mem_union,Finset.notMem_empty]
  tauto

theorem relativeSearchBody_subst {T : AlphaTerm} (hT : T.Closed) (O N K W : AlphaTerm) (x : ℕ) :
    (relativeSearchBody T O N K).subst x W =
      relativeSearchBody T (O.subst x W) (N.subst x W) (K.subst x W) := by
  simp only [relativeSearchBody,subst_app,subst_closed _ _ _ hT,
    subst_closed _ _ _ reverseZero_computes.1,subst_closed _ _ _ numericalPairTerm_closed]

def relativeSearchTest (T O N : AlphaTerm) : AlphaTerm :=
  lam 72 (relativeSearchBody T O N (var 72))

theorem relativeSearchTest_fv {T : AlphaTerm} (hT : T.Closed) (O N : AlphaTerm) :
    (relativeSearchTest T O N).fv = (O.fv ∪ N.fv).erase 72 := by
  ext x
  simp only [relativeSearchTest,fv_lam,relativeSearchBody_fv hT,fv_var,
    Finset.mem_erase,Finset.mem_union,Finset.mem_singleton]
  tauto

theorem relativeSearchTest_subst {T : AlphaTerm} (hT : T.Closed) (O N W : AlphaTerm)
    (x : ℕ) (hx : 72 ≠ x) (hw : 72 ∉ W.fv) :
    (relativeSearchTest T O N).subst x W = relativeSearchTest T (O.subst x W) (N.subst x W) := by
  unfold relativeSearchTest
  rw [subst_lam_fresh _ _ 72 x hx hw,relativeSearchBody_subst hT]
  simp only [subst_var,ite_eq_right hx]

def relativeSearchWith (T F : AlphaTerm) : AlphaTerm :=
  lam 70 (lam 71 (app (app resultSearchTerm (relativeSearchTest T (var 70) (var 71))) F))

theorem relativeSearchWith_closed {T F : AlphaTerm} (hT : T.Closed) (hF : F.Closed) : (relativeSearchWith T F).Closed := by
  unfold relativeSearchWith Closed
  simp only [fv_lam,fv_app,relativeSearchTest_fv hT,fv_var,
    (show resultSearchTerm.fv = ∅ from resultSearchTerm_closed),
    (show F.fv = ∅ from hF)]
  decide

theorem relativeSearchWith_start {T F : AlphaTerm} (hT : T.Closed) (hF : F.Closed) (n : ℕ) :
    Relation.ReflTransGen Beta (app (app (relativeSearchWith T F) (var 0)) (numeral n))
      (app (app resultSearchTerm (relativeSearchTest T (var 0) (numeral n))) F) := by
  have he : (lam 71 (app (app resultSearchTerm (relativeSearchTest T (var 70) (var 71))) F)).subst 70 (var 0) =
      lam 71 (app (app resultSearchTerm (relativeSearchTest T (var 0) (var 71))) F) := by
    rw [subst_lam_fresh _ _ 71 70 (by decide) (by simp [fv_var])]
    simp only [subst_app,subst_closed _ _ _ resultSearchTerm_closed,
      subst_closed _ _ _ hF,
      relativeSearchTest_subst hT _ _ (var 0) 70 (by decide) (by simp [fv_var]),subst_var]
    simp
  have h₁ : Beta (app (relativeSearchWith T F) (var 0))
      (lam 71 (app (app resultSearchTerm (relativeSearchTest T (var 0) (var 71))) F)) := by
    rw [← he]; exact Beta.contract 70 _ _
  have h₂ : Beta (app (lam 71
      (app (app resultSearchTerm (relativeSearchTest T (var 0) (var 71))) F)) (numeral n))
      (app (app resultSearchTerm (relativeSearchTest T (var 0) (numeral n))) F) := by
    convert Beta.contract 71 (app (app resultSearchTerm (relativeSearchTest T (var 0) (var 71))) F)
      (numeral n) using 1
    simp only [subst_app,subst_closed _ _ _ resultSearchTerm_closed,
      subst_closed _ _ _ hF,
      relativeSearchTest_subst hT _ _ (numeral n) 71 (by decide) (by rw [numeral_closed]; simp),subst_var]
    simp
  exact .tail (.single (.app_left _ h₁)) h₂

abbrev relativeSearchProgram (T : AlphaTerm) := relativeSearchWith T (numericalConstant 1)

theorem relativeSearchProgram_closed {T : AlphaTerm} (hT : T.Closed) : (relativeSearchProgram T).Closed :=
  relativeSearchWith_closed hT (numericalConstant_computes 1).1

theorem relativeSearchProgram_start {T : AlphaTerm} (hT : T.Closed) (n : ℕ) :
    Relation.ReflTransGen Beta (app (app (relativeSearchProgram T) (var 0)) (numeral n))
      (app (app resultSearchTerm (relativeSearchTest T (var 0) (numeral n))) (numericalConstant 1)) :=
  relativeSearchWith_start hT (numericalConstant_computes 1).1 n

theorem relativeSearchTest_apply {ε : ℕ → ℕ} {T : AlphaTerm} (hT : T.Closed) (n k v : ℕ)
    (ht : OracleRuns ε T (Nat.pair n k) v) :
    Relation.ReflTransGen (OracleStep ε) (app (relativeSearchTest T (var 0) (numeral n)) (numeral k))
      (numeral (if v = 0 then 1 else 0)) := by
  have hs : Beta (app (relativeSearchTest T (var 0) (numeral n)) (numeral k))
      (relativeSearchBody T (var 0) (numeral n) (numeral k)) := by
    convert Beta.contract 72 (relativeSearchBody T (var 0) (numeral n) (var 72)) (numeral k) using 1 <;> try rfl
    rw [relativeSearchBody_subst hT]
    simp only [subst_var,show (0 : ℕ) ≠ 72 from by decide,ite_false,ite_true,subst_closed _ _ _ (numeral_closed n)]
  exact (Relation.ReflTransGen.single (.beta hs)).trans
    ((oracle_steps_app_right reverseZeroTerm
      ((oracle_steps_app_right (app T (var 0)) (beta_steps_oracle (numericalPairTerm_apply n k))).trans ht)).trans
        (beta_steps_oracle (reverseZero_computes.2 v)))

/-- Numerical output exists exactly on a successful trial, and is always one. -/
/-@ booklink:
  source: polish-space-book/appendix-effective-computational-constructions.md
  target: statement
  kind: lemma
  title: Exact relative search for acceptance
-/
/-@ booklink:
  source: polish-space-book/appendix-effective-computational-constructions.md
  target: proof
  excerpt: |
    Two outer beta steps expose the result-search term. At stage $k$, beta-reduction, numerical pairing, and the
    assumed computation of $T$ make $H_T$ return zero exactly when $t(\NatPair{n}{k})\ne0$.
    If a successful stage exists, take the least one. Every earlier test returns one, so the search reaches that
    stage and applies its result function, returning one. If every stage fails, the result-search lemma in
    §{sec:tte-name-search} excludes every normal-form numeral. Output uniqueness excludes a second numerical
    answer in the successful case. These are reductions with the same fixed parameter throughout.
-/
theorem relativeSearchProgram_runs_iff {ε : ℕ → ℕ} {T : AlphaTerm} {t : ℕ → ℕ}
    (ht : PolishSpaceBook.LambdaRelative.Computes ε T t) (n m : ℕ) :
    OracleRuns ε (relativeSearchProgram T) n m ↔ m = 1 ∧ ∃ k, t (Nat.pair n k) ≠ 0 := by
  classical
  have hG : (relativeSearchTest T (var 0) (numeral n)).fv ⊆ {0} := by
    rw [relativeSearchTest_fv ht.1,fv_var,numeral_closed]; simp
  have hF : (numericalConstant 1).fv ⊆ {0} := by rw [(numericalConstant_computes 1).1]; simp
  have hs := beta_steps_oracle (p := ε) (relativeSearchProgram_start ht.1 n)
  have htest (k : ℕ) := relativeSearchTest_apply ht.1 n k (t (Nat.pair n k))
    (by simpa only [Encodable.encode_nat] using ht.2 (Nat.pair n k))
  have hhit (h : ∃ k, t (Nat.pair n k) ≠ 0) : OracleRuns ε (relativeSearchProgram T) n 1 := by
    let j := Nat.find h
    have hj : t (Nat.pair n j) ≠ 0 := Nat.find_spec h
    have hb (k : ℕ) (hk : k < j) : t (Nat.pair n k) = 0 := by simpa using Nat.find_min h hk
    exact hs.trans ((resultSearchTerm_oracle_hit hG hF j
      (by simpa only [hj,ite_false] using htest j)
      (fun k hk => ⟨0,by simpa only [hb k hk,ite_true] using htest k⟩)).trans
        (beta_steps_oracle ((numericalConstant_computes 1).2 j)))
  constructor
  · intro hr
    obtain ⟨k,hk⟩ := resultSearchTerm_oracle_output_requires_hit hG hF _ htest
      (oracle_numeral_after_reduction hs hr)
    have hex : ∃ k, t (Nat.pair n k) ≠ 0 := ⟨k,by simpa using hk⟩
    exact ⟨hr.output_unique (hhit hex),hex⟩
  · rintro ⟨rfl,h⟩
    exact hhit h

/-- A successful stage returns Church true. An endless search cannot expose an abstraction. -/
def acceptSearch (T : AlphaTerm) := relativeSearchWith T (lam 40 trueTerm)

private theorem trueResult_closed : (lam 40 trueTerm).Closed := by
  unfold Closed
  rw [fv_lam, trueTerm_closed]
  decide

theorem acceptSearch_closed {T : AlphaTerm} (hT : T.Closed) : (acceptSearch T).Closed :=
  relativeSearchWith_closed hT trueResult_closed

/-@ booklink:
  source: polish-space-book/appendix-effective-computational-constructions.md
  target: proof
  excerpt: |
    Given an accepting program, search bounds for a finite certificate with final term $\LambdaTrue$ using
    §{sec:lambda-input-check-programs}. Return the numeral one at the first successful stage. Conversely, for a
    numerical halting domain, search pairs of a proposed output numeral and a certificate bound using
    §{sec:lambda-input-universal-evaluation}. Use $\lambdaab{j}{\LambdaTrue}$ as the result function in the
    preceding search. Every candidate test terminates. Soundness and completeness give a successful stage exactly
    on the desired inputs. If all tests fail, every search stage starts with a head step and reduces to the next.
    The stronger assertion in the proof of the infinite-stage proposition in §{sec:lambda-input-head-exposure}
    then rules out a reduction to any abstraction, including a numeral or $\LambdaTrue$.
-/
theorem acceptSearch_iff {ε : ℕ → ℕ} {T : AlphaTerm} {t : ℕ → ℕ}
    (ht : PolishSpaceBook.LambdaRelative.Computes ε T t) (n : ℕ) :
    PolishSpaceBook.LambdaRelative.ReturnsBool ε (acceptSearch T) n true ↔ ∃ k, t (Nat.pair n k) ≠ 0 := by
  classical
  let G := relativeSearchTest T (var 0) (numeral n)
  let F := lam 40 trueTerm
  have hG : G.fv ⊆ {0} := by
    dsimp [G]; rw [relativeSearchTest_fv ht.1, fv_var, numeral_closed]; simp
  have hF : F.fv ⊆ {0} := by change (lam 40 trueTerm).fv ⊆ {0}; rw [trueResult_closed]; simp
  have hs := beta_steps_oracle (p := ε) (relativeSearchWith_start ht.1 trueResult_closed n)
  have test (k : ℕ) := relativeSearchTest_apply ht.1 n k (t (Nat.pair n k)) (ht.2 (Nat.pair n k))
  constructor
  · intro hr
    by_contra miss
    obtain ⟨x, A, head⟩ := oracle_head_exposes_abstraction (x := 1) (A := lam 2 (var 1)) hr
    apply no_infinite_oracle_head_stages head (resultSearchFrom G F)
      (hs.trans (beta_steps_oracle (resultSearchTerm_input_start hG hF)))
    intro k
    have hk : t (Nat.pair n k) = 0 := by simpa using not_exists.mp miss k
    exact resultSearchFrom_oracle_next hG hF k 0 (by simpa [hk] using test k)
  · intro hit
    have hj := Nat.find_spec hit
    have before (k : ℕ) (hk : k < Nat.find hit) : t (Nat.pair n k) = 0 := by simpa using Nat.find_min hit hk
    apply hs.trans ((resultSearchTerm_oracle_hit hG hF (Nat.find hit)
      (by simpa [hj] using test (Nat.find hit))
      (fun k hk => ⟨0, by simpa [before k hk] using test k⟩)).trans ?_)
    apply beta_steps_oracle ∘ Relation.ReflTransGen.single
    simpa only [F, ite_true, subst_closed _ _ _ trueTerm_closed] using Beta.contract 40 trueTerm (numeral (Nat.find hit))

end PolishSpaceBook.NamedLambda.AlphaTerm
