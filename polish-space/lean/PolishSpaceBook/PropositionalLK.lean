module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace PolishSpaceBook.PropositionalLK

inductive F
  | lit (p : ℕ) (b : Bool)
  | const (b : Bool)
  | join (a b : F)
  | meet (a b : F)
  deriving DecidableEq

open F

def dual : F → F
  | lit p b => lit p (!b)
  | const b => const (!b)
  | join a b => meet (dual a) (dual b)
  | meet a b => join (dual a) (dual b)

def val (v : ℕ → Bool) : F → Prop
  | lit p b => v p = b
  | const b => b = true
  | join a b => val v a ∨ val v b
  | meet a b => val v a ∧ val v b

def occ (p : ℕ) : F → Prop
  | lit q _ => p = q
  | const _ => False
  | join a b | meet a b => occ p a ∨ occ p b

@[simp] theorem val_dual (v : ℕ → Bool) (a : F) : val v (dual a) ↔ ¬ val v a := by
  induction a <;> simp_all [dual, val]
  case lit p b => cases b <;> simp
  case meet => tauto

@[simp] theorem occ_dual (p : ℕ) (a : F) : occ p (dual a) ↔ occ p a := by
  induction a <;> simp_all [dual, occ]

abbrev Side := Finset F
def hit (v : ℕ → Bool) (A : Side) := ∃ a ∈ A, val v a
def uses (p : ℕ) (A : Side) := ∃ a ∈ A, occ p a
def Valid (A B : Side) := ∀ v, hit v A ∨ hit v B

variable {A B : Side} {a b : F} {p : ℕ} {s c : Bool}

@[simp] theorem hit_insert (v : ℕ → Bool) :
    hit v (insert a A) ↔ val v a ∨ hit v A := by simp [hit]
@[simp] theorem uses_insert : uses p (insert a A) ↔ occ p a ∨ uses p A := by simp [uses]

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Use a one-sided form of Gentzen's classical sequent calculus LK. Formulas in negation normal form are built
    from literals $p,\neg p$ and constants $\top,\bot$ by $\land$ and $\lor$. Write $\bar A$ for the dual obtained
    by complementing literals and constants and interchanging the connectives. It expresses $\neg A$.
    In the one-sided sequent $\turnpose \Gamma\mid\Delta$, both finite sets of formulas stand to the right of
    the turnstile. The vertical bar marks the partition used for interpolation. The sequent is valid if every
    valuation makes at least one formula in either block true.
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    Each block is a set. We may exchange the blocks. A sequent is initial if it contains $\top$ or a complementary
    pair of literals anywhere. The logical rules acting on the first block are
    $$\dfrac{\turnpose \Gamma,A,B\mid\Delta}{\turnpose \Gamma,A\lor B\mid\Delta}
    \qquad
    \dfrac{\turnpose \Gamma,A\mid\Delta\quad\turnpose \Gamma,B\mid\Delta}{\turnpose \Gamma,A\land B\mid\Delta}.$$
    The \termdefineas{cut rule}{cut} allows us to infer $\turnpose \Gamma\mid\Delta$ from
    $\turnpose \Gamma,A\mid\Delta$ and $\turnpose \Gamma,\bar A\mid\Delta$.
    The auxiliary formula $A$ disappears from the conclusion.
-/
/-- Both blocks are on the succedent side. The flag enables cut. -/
inductive LK (cuts : Bool) : Side → Side → Prop
  | truth {A B : Side} : const true ∈ A → LK cuts A B
  | pair {A B : Side} {p : ℕ} {s : Bool} : lit p s ∈ A → lit p (!s) ∈ A → LK cuts A B
  | across {A B : Side} {p : ℕ} {s : Bool} : lit p s ∈ A → lit p (!s) ∈ B → LK cuts A B
  | swap {A B : Side} : LK cuts A B → LK cuts B A
  | disj {A B : Side} {a b : F} : LK cuts (insert a (insert b A)) B → LK cuts (insert (join a b) A) B
  | conj {A B : Side} {a b : F} : LK cuts (insert a A) B → LK cuts (insert b A) B → LK cuts (insert (meet a b) A) B
  | cut {A B : Side} {a : F} : cuts = true → LK cuts (insert a A) B → LK cuts (insert (dual a) A) B → LK cuts A B

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Each rule preserves validity. For cut, a valuation falsifying the conclusion would have to make both $A$
    and $\bar A$ true to satisfy both premises. Conversely, start from any valid sequent. Read either logical rule
    backwards at a compound formula, removing that formula. Every resulting premise is valid, by distributivity
    for the conjunction rule. The number of connectives decreases along each branch. At a leaf only literals
    and constants remain. If the leaf were not initial, assigning true exactly to the letters occurring negatively
    would falsify it. Hence all leaves are initial. Reading the tree upwards from its leaves gives a cut-free proof.
    \end{proof}
-/
theorem sound (h : LK c A B) : Valid A B := by
  intro v
  induction h with
  | truth ht => exact .inl ⟨_,ht,rfl⟩
  | @pair _ _ p s ha hb =>
    by_cases h : v p = s
    · exact .inl ⟨_,ha,h⟩
    · exact .inl ⟨_,hb,by cases s <;> simp_all [val]⟩
  | @across _ _ p s ha hb =>
    by_cases h : v p = s
    · exact .inl ⟨_,ha,h⟩
    · exact .inr ⟨_,hb,by cases s <;> simp_all [val]⟩
  | swap _ ih => exact ih.symm
  | disj _ ih => simp only [hit_insert, val] at *; tauto
  | conj _ _ ih ik => simp only [hit_insert, val] at *; tauto
  | cut _ _ _ ih ik => simp only [hit_insert, val_dual] at *; tauto

/-- Move the antecedent to the first block of the one-sided calculus. -/
abbrev TwoSided (cuts : Bool) (Γ Δ : Side) := LK cuts (Γ.image dual) Δ

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    To read a two-sided sequent $\Gamma\turnpose\Delta$, move each assumption across the turnstile and take
    its dual. This gives $\turnpose \overline{\Gamma}\mid\Delta$, where
    $\overline{\Gamma}=\{\bar A:A\in\Gamma\}$. Thus whenever all formulas in $\Gamma$ are true, at least one
    formula in $\Delta$ must be true for the sequent to be valid. For example, $A\turnpose B$ abbreviates
    $\turnpose \{\bar A\}\mid\{B\}$ and is valid exactly when $A$ implies $B$.
-/
theorem valid_twoSided (Γ Δ : Side) :
    Valid (Γ.image dual) Δ ↔ ∀ v, (∀ a ∈ Γ, val v a) → hit v Δ := by
  classical
  simp only [Valid, hit, Finset.exists_mem_image, val_dual]
  apply forall_congr'
  intro v
  rw [imp_iff_not_or]
  push Not
  rfl

@[simp] theorem twoSided_singleton :
    TwoSided c {a} {b} ↔ LK c {dual a} {b} := by simp [TwoSided]

def weight : F → ℕ
  | join a b | meet a b => weight a + weight b + 1
  | _ => 0
def cost (A : Side) := ∑ a ∈ A, weight a

theorem cost_le (a : F) (A : Side) : cost (insert a A) ≤ weight a + cost A := by
  by_cases ha : a ∈ A
  · rw [Finset.insert_eq_of_mem ha]; omega
  · exact (Finset.sum_insert ha).le

def Simple (A : Side) : Prop :=
  ∀ a ∈ A, (∃ p s, a = lit p s) ∨ (∃ s, a = const s)

/-- Decompose a compound in the first block, or certify that the block is literal. -/
theorem step (h : Valid A B)
    (ih : ∀ X Y, cost X + cost Y < cost A + cost B → Valid X Y → LK false X Y) :
    LK false A B ∨ Simple A := by
  by_cases hs : Simple A
  · exact .inr hs
  left
  unfold Simple at hs
  push Not at hs
  obtain ⟨u,hu,hl,hc⟩ := hs
  let C := A.erase u
  have he : insert u C = A := Finset.insert_erase hu
  have hw : cost A = weight u + cost C := by
    calc
      _ = cost (insert u C) := congrArg cost he.symm
      _ = _ := Finset.sum_insert (Finset.notMem_erase _ _)
  rw [← he] at h ⊢
  cases u with
  | lit p s => exact (hl p s rfl).elim
  | const s => exact (hc s rfl).elim
  | join a b =>
    apply LK.disj
    apply ih
    · have := cost_le a (insert b C)
      have := cost_le b C
      simp only [weight] at hw
      omega
    · intro v
      specialize h v
      simp only [hit_insert, val] at *
      tauto
  | meet a b =>
    apply LK.conj
    · apply ih
      · have := cost_le a C
        simp only [weight] at hw
        omega
      · intro v
        specialize h v
        simp only [hit_insert, val] at *
        tauto
    · apply ih
      · have := cost_le b C
        simp only [weight] at hw
        omega
      · intro v
        specialize h v
        simp only [hit_insert, val] at *
        tauto

theorem complete (A B : Side) (h : Valid A B) : LK false A B := by
  induction k : cost A + cost B using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have rec' (X Y : Side) (lt : cost X + cost Y < n) (hv : Valid X Y) :=
      ih _ lt X Y hv rfl
    rcases step h (by rw [k]; exact rec') with done | ha
    · exact done
    rcases step (A := B) (B := A) (fun v => (h v).symm)
      (by rw [Nat.add_comm (cost B), k]; exact rec') with done | hb
    · exact done.swap
    classical
    let v := fun p => decide (lit p false ∈ A ∨ lit p false ∈ B)
    have leaf (X Y : Side) (hs : Simple X) (hv : hit v X)
        (eq : ∀ p, v p = true ↔ lit p false ∈ X ∨ lit p false ∈ Y) : LK false X Y := by
      obtain ⟨a,hx,ht⟩ := hv
      rcases hs a hx with ⟨p,s,rfl⟩ | ⟨s,rfl⟩
      · change v p = s at ht
        cases s
        · have hh := (eq p).mpr (.inl hx)
          simp [ht] at hh
        · rcases (eq p).mp ht with hl | hr
          · exact .pair hx hl
          · exact .across hx hr
      · change s = true at ht
        exact .truth (ht ▸ hx)
    rcases h v with hl | hr
    · exact leaf A B ha hl (by simp [v])
    · exact (leaf B A hb hr (by simp [v, or_comm])).swap

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: theorem
  title: propositional cut elimination
-/
theorem cutElimination (h : LK true A B) : LK false A B := complete A B (sound h)

def Separates (A B : Side) (i : F) :=
  (∀ p, occ p i → uses p A ∧ uses p B) ∧
  (∀ v, hit v A ∨ val v i) ∧ (∀ v, hit v B ∨ ¬ val v i)

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: lemma
  title: Maehara's lemma
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Induct on the proof. If the first block alone is initial, take $C=\bot$. For the second take $C=\top$.
    If a complementary pair straddles the partition, take its literal in the second block. Exchanging blocks
    dualizes the interpolant. A disjunction step leaves it unchanged. For a conjunction step in the first block,
    take $C=C_1\lor C_2$ from the two premises. If the rest of the first block and $C$ are false, both conjuncts
    must be true. If the second block is false, the induction hypotheses make both interpolants false,
    so $\bar C$ is true. Every letter of a decomposed formula remains on its own side in the conclusion,
    so the vocabulary condition persists.
    \end{proof}
-/
theorem maehara (h : LK false A B) : ∃ i, Separates A B i := by
  induction h with
  | truth ht => exact ⟨const false, by simp [Separates, occ, val]; exact fun _ => ⟨_,ht,rfl⟩⟩
  | @pair A B p s ha hb =>
    refine ⟨const false, ?_⟩
    simp [Separates, occ, val]
    intro v
    by_cases hv : v p = s
    · exact ⟨_,ha,hv⟩
    · exact ⟨_,hb,by cases s <;> simp_all [val]⟩
  | @across A B p s ha hb =>
    refine ⟨lit p (!s), ?_, ?_, ?_⟩
    · rintro q (rfl : q = p)
      exact ⟨⟨_,ha,rfl⟩,⟨_,hb,rfl⟩⟩
    · intro v
      by_cases hv : v p = s
      · exact .inl ⟨_,ha,hv⟩
      · exact .inr (by cases s <;> simp_all [val])
    · intro v
      exact or_iff_not_imp_left.mpr fun hbad hv => hbad ⟨_,hb,hv⟩
  | swap _ ih =>
    obtain ⟨i,hi,hl,hr⟩ := ih
    exact ⟨dual i, fun p hp => (hi p (by simpa using hp)).symm,
      by simpa using hr, by simpa using hl⟩
  | disj _ ih =>
    obtain ⟨i,hi,hl,hr⟩ := ih
    exact ⟨i, by simpa [occ, or_assoc] using hi, by simpa [val, or_assoc] using hl, hr⟩
  | conj _ _ ih ik =>
    obtain ⟨i,hi,hl,hr⟩ := ih
    obtain ⟨j,hj,hk,hm⟩ := ik
    refine ⟨join i j, ?_, ?_, ?_⟩
    · intro p hp
      specialize hi p
      specialize hj p
      simp only [uses_insert, occ] at *
      tauto
    · intro v
      specialize hl v
      specialize hk v
      simp only [hit_insert, val] at *
      tauto
    · intro v
      specialize hr v
      specialize hm v
      simp only [val]
      tauto
  | cut he => contradiction

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: theorem
  title: Craig interpolation
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Build a cut-free proof of $A\turnpose B$ by the validity argument above. Apply
    \termuse{Maehara's lemma} to $\turnpose \{\bar A\}\mid\{B\}$. Its two valid disjunctions express the validity
    of $A\turnpose C$ and $C\turnpose B$. The same construction gives cut-free proofs of both sequents.
    \end{proof}
-/
theorem craig (h : ∀ v, val v a → val v b) :
    ∃ i, (∀ p, occ p i → occ p a ∧ occ p b) ∧ LK false {dual a} {i} ∧ LK false {dual i} {b} := by
  obtain ⟨i,hi,hl,hr⟩ := maehara (complete {dual a} {b} (by
    intro v
    simpa [hit, imp_iff_not_or] using h v))
  refine ⟨i, by simpa [uses] using hi, complete _ _ ?_, complete _ _ ?_⟩
  · simpa [Valid,hit] using hl
  · simpa [Valid,hit,or_comm] using hr

theorem local_val {v w : ℕ → Bool} (u : F) (h : ∀ p, occ p u → v p = w p) :
    val v u ↔ val w u := by
  induction u with
  | lit p s => simp only [val, h p rfl]
  | const => rfl
  | join _ _ ih ik => exact or_congr (ih fun p hp => h p (.inl hp)) (ik fun p hp => h p (.inr hp))
  | meet _ _ ih ik => exact and_congr (ih fun p hp => h p (.inl hp)) (ik fun p hp => h p (.inr hp))

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: prose
  excerpt: |
    In the space of assignments to the common letters, $C$ separates the projections of the assignments satisfying
    $A$ and those falsifying $B$.
-/
theorem projected_separator (h : ∀ v, val v a → val v b) :
    ∃ i, (∀ p, occ p i → occ p a ∧ occ p b) ∧
      ∀ v w, (∀ p, occ p a ∧ occ p b → v p = w p) →
        (val v a → val w i) ∧ (¬ val v b → ¬ val w i) := by
  obtain ⟨i,hi,hl,hr⟩ := craig h
  refine ⟨i,hi,fun v w he => ?_⟩
  rw [← local_val i (fun p hp => he p (hi p hp))]
  have hv := sound hl v
  have hw := sound hr v
  simp only [hit, Finset.mem_singleton, exists_eq_left, val_dual] at hv hw
  tauto

end PolishSpaceBook.PropositionalLK
