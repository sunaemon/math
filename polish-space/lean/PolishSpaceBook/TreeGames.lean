module

public import PolishSpaceBook.Determinacy

@[expose] public section

/-!
# Legal tree games and the play of two strategies

Legal positions form a nonempty prefix tree with no terminal nodes. Successive
legal moves construct an infinite branch, from any initial position. On the root
branch, a pair of strategies determines a unique play, so winning is not vacuous.
-/

noncomputable section
namespace PolishSpaceBook.TreeGames
open Set Function
universe u

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    We require a nonempty tree $T\IncludedIn\finseq{M}$
    without terminal nodes, so every node has a one-step extension. We take $L=\TreeBody{T}$.
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    The next lemma shows that having no terminal nodes agrees with the branch-extension definition of a pruned
    tree in §{sec:cantor-baire-space}.
-/
/-- The book's tree for play, with an explicit legal successor at every node. -/
structure GameTree (M : Type u) where
  nodes : Set (List M)
  subtree : IsSubtree nodes
  root_mem : [] ∈ nodes
  successor : ∀ s ∈ nodes, ∃ a, s ++ [a] ∈ nodes

namespace GameTree
variable {M : Type u} (T : GameTree M)

abbrev Position := {s : List M // s ∈ T.nodes}
abbrev Play := {x : ℕ → M // x ∈ treeBody T.nodes}
abbrev LegalMove (s : T.Position) := {a : M // s.val ++ [a] ∈ T.nodes}
abbrev Policy := (s : T.Position) → T.LegalMove s

def root : T.Position := ⟨[], T.root_mem⟩
def child (s : T.Position) (a : T.LegalMove s) : T.Position := ⟨s.val ++ [a.val], a.property⟩

def defaultPolicy : T.Policy := fun s => ⟨(T.successor s.val s.property).choose,
  (T.successor s.val s.property).choose_spec⟩

/-- Histories obtained by repeatedly applying a legal policy. -/
def history (δ : T.Policy) (s : T.Position) : ℕ → T.Position
  | 0 => s
  | n + 1 => T.child (history δ s n) (δ (history δ s n))

lemma history_length (δ : T.Policy) (s : T.Position) (n : ℕ) :
    (T.history δ s n).val.length = s.val.length + n := by
  induction n with
  | zero => simp [history]
  | succ n ih => simp [history, child, ih, Nat.add_assoc]

lemma history_prefix (δ : T.Policy) (s : T.Position) {n m : ℕ} (h : n ≤ m) :
    (T.history δ s n).val <+: (T.history δ s m).val := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

/-- Read the compatible finite histories coordinate by coordinate. -/
def branch (δ : T.Policy) (s : T.Position) (n : ℕ) : M :=
  (T.history δ s (n + 1)).val[n]'(by rw [history_length]; omega)

lemma branch_get (δ : T.Policy) (s : T.Position) {n i : ℕ} (hi : i < n) :
    T.branch δ s i = (T.history δ s n).val[i]'(by rw [history_length]; omega) := by
  exact (T.history_prefix δ s (show i + 1 ≤ n by omega)).getElem (by rw [history_length]; omega)

lemma branch_prefix (δ : T.Policy) (s : T.Position) (n : ℕ) :
    seqPrefix (T.branch δ s) n = (T.history δ s n).val.take n := by
  apply List.ext_getElem
  · simp [history_length]
  · intro i hi _
    have hin : i < n := by simpa using hi
    simpa [seqPrefix] using T.branch_get δ s hin

lemma branch_legal (δ : T.Policy) (s : T.Position) : T.branch δ s ∈ treeBody T.nodes := by
  intro n
  rw [branch_prefix]
  exact T.subtree (T.history δ s n).property (List.take_prefix _ _)

lemma branch_extends (δ : T.Policy) (s : T.Position) : T.branch δ s ∈ cyl s.val := by
  intro i hi
  have hp := T.history_prefix δ s (Nat.zero_le (i + 1))
  exact (hp.getElem hi).symm

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    \begin{proof}[Proof]
    Suppose every node has a legal one-step extension. Choose a move $\chi(t)$ with
    $t\concat\SingletonSeq{\chi(t)}\in T$ for each $t\in T$. Starting at any $s\in T$, define
    $$
    t_0:=s,\qquad t_{n+1}:=t_n\concat\SingletonSeq{\chi(t_n)}.
    $$
    Then $t_n\in T$, $\Length{t_n}=\Length{s}+n$, and each word extends its predecessor. These compatible words determine
    an infinite sequence $z$ extending $s$. Every prefix of $z$ is a prefix of some $t_n$, hence belongs to
    $T$ because $T$ is a tree. Thus $z\in\TreeBody{T}$. Conversely, the next coordinate of a branch extending a node
    gives a legal one-step extension of that node.
    \end{proof}
-/
/-- No-terminal-node trees are pruned in the earlier branch-extension sense. -/
theorem isPruned : IsPruned T.nodes := by
  intro s hs
  exact ⟨T.branch T.defaultPolicy ⟨s, hs⟩, T.branch_legal _ _, T.branch_extends T.defaultPolicy ⟨s, hs⟩⟩

/-- The converse: branch extension supplies a legal one-step successor. -/
theorem successor_of_isPruned {S : Set (List M)} (hS : IsPruned S) {s : List M} (hs : s ∈ S) :
    ∃ a, s ++ [a] ∈ S := by
  obtain ⟨x, hx, hxs⟩ := hS hs
  refine ⟨x s.length, ?_⟩
  have h := hx (s.length + 1)
  rw [seqPrefix_succ_eq_concat, seqPrefix_eq_of_mem_cyl hxs] at h
  exact h

/-- The two standard formulations of pruning coincide for prefix trees. -/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  kind: lemma
  title: Branch extension
-/
theorem pruned_iff_successor {S : Set (List M)} (hS : IsSubtree S) (hne : S.Nonempty) :
    IsPruned S ↔ ∀ s ∈ S, ∃ a, s ++ [a] ∈ S := by
  constructor
  · intro hp s hs
    exact successor_of_isPruned hp hs
  · intro hs
    let T : GameTree M := ⟨S, hS, hS hne.choose_spec List.nil_prefix, hs⟩
    exact T.isPruned

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    In particular, the nodes of $T$ are exactly the prefixes of allowed plays. The requirement
    $L=\TreeBody{T}$ ensures that an infinite sequence of legal moves is itself allowed.
-/
/-- Legal positions are exactly the finite prefixes of allowed infinite plays. -/
lemma position_iff_prefix_play (s : List M) :
    s ∈ T.nodes ↔ ∃ x : T.Play, x.val ∈ cyl s := by
  constructor
  · intro hs
    obtain ⟨x, hx, hxs⟩ := T.isPruned hs
    exact ⟨⟨x, hx⟩, hxs⟩
  · rintro ⟨x, hx⟩
    simpa only [seqPrefix_eq_of_mem_cyl hx] using x.property s.length

/-- Player I moves at even lengths, Player II at odd lengths. -/
def turn (s : List M) : Bool := s.length % 2 == 0

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    A \termdefineas{game strategy}{strategy} for Player I is a function assigning I's next legal move after partial plays of
    even length. A
    strategy for Player II is a function assigning II's next legal move after partial plays of odd length.
-/
/-- A strategy returns a legal move only on positions where its player moves. -/
abbrev Strategy (p : Bool) := (s : T.Position) → turn s.val = p → T.LegalMove s

def defaultStrategy (p : Bool) : T.Strategy p := fun s _ => T.defaultPolicy s

def prefixPosition (x : T.Play) (n : ℕ) : T.Position := ⟨seqPrefix x.val n, x.property n⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    Player I \termdefineas{follows a strategy}{follows} $\sigma$ in a play if $a_{2n}=\sigma(a_0,\ldots,a_{2n-1})$ for every $n$, and
    Player II follows $\tau$ if $a_{2n+1}=\tau(a_0,\ldots,a_{2n})$ for every $n$. Equivalently, the play itself is said to
    \termuseas{follows a strategy}{follow} the relevant strategy.
-/
def Follows {p : Bool} (σ : T.Strategy p) (x : T.Play) : Prop :=
  ∀ n (h : turn (seqPrefix x.val n) = p), x.val n = (σ (T.prefixPosition x n) h).val

def combine (σ : T.Strategy true) (τ : T.Strategy false) : T.Policy := fun s =>
  if h : turn s.val = true then σ s h else τ s (by cases e : turn s.val <;> simp_all)

/-- The legal play generated by a pair of strategies. -/
def outcome (σ : T.Strategy true) (τ : T.Strategy false) : T.Play :=
  ⟨T.branch (T.combine σ τ) T.root, T.branch_legal _ _⟩

lemma root_branch_prefix (δ : T.Policy) (n : ℕ) :
    seqPrefix (T.branch δ T.root) n = (T.history δ T.root n).val := by
  rw [branch_prefix]
  apply List.take_of_length_le
  simp [history_length, root]

lemma root_branch_move (δ : T.Policy) (n : ℕ) :
    T.branch δ T.root n = (δ (T.history δ T.root n)).val := by
  unfold branch
  simp only [history, child]
  have hlen : (T.history δ T.root n).val.length = n := by simp [history_length, root]
  simp [hlen]

lemma outcome_prefix (σ : T.Strategy true) (τ : T.Strategy false) (n : ℕ) :
    T.prefixPosition (T.outcome σ τ) n = T.history (T.combine σ τ) T.root n := by
  apply Subtype.ext
  exact T.root_branch_prefix _ n

lemma outcome_follows_I (σ : T.Strategy true) (τ : T.Strategy false) :
    T.Follows σ (T.outcome σ τ) := by
  intro n h
  have he := T.outcome_prefix σ τ n
  change T.branch (T.combine σ τ) T.root n = _
  rw [root_branch_move, ← he]
  simp [combine, show turn (T.prefixPosition (T.outcome σ τ) n).val = true from h]

lemma outcome_follows_II (σ : T.Strategy true) (τ : T.Strategy false) :
    T.Follows τ (T.outcome σ τ) := by
  intro n h
  have he := T.outcome_prefix σ τ n
  change T.branch (T.combine σ τ) T.root n = _
  rw [root_branch_move, ← he]
  simp [combine, show turn (T.prefixPosition (T.outcome σ τ) n).val = false from h]

/-- Alternating the two strategies determines every coordinate of any compatible play. -/
lemma follows_combine (σ : T.Strategy true) (τ : T.Strategy false) (x : T.Play)
    (hσ : T.Follows σ x) (hτ : T.Follows τ x) (n : ℕ) :
    x.val n = (T.combine σ τ (T.prefixPosition x n)).val := by
  unfold combine
  split
  · exact hσ n _
  · exact hτ n _

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    \begin{proof}[Proof]
    Given strategies $\sigma$ for I and $\tau$ for II, define positions recursively by
    $$
    s_0:=\emptySeq,\qquad
    s_{n+1}:=
    \begin{cases}
    s_n\concat\SingletonSeq{\sigma(s_n)},&\CaseIf{n\text{ is even}},\\
    s_n\concat\SingletonSeq{\tau(s_n)},&\CaseIf{n\text{ is odd}}.
    \end{cases}
    $$
    Each position is legal and has length $n$. The compatible positions therefore determine a branch through $T$,
    and this play follows both strategies. Conversely, induction on the length shows that any play following
    both has $s_n$ as its prefix of length $n$. This proves uniqueness.
-/
/-- A pair of strategies has exactly one compatible legal play. -/
theorem outcome_unique (σ : T.Strategy true) (τ : T.Strategy false) (x : T.Play)
    (hσ : T.Follows σ x) (hτ : T.Follows τ x) : x = T.outcome σ τ := by
  have hist (n : ℕ) : T.prefixPosition x n = T.history (T.combine σ τ) T.root n := by
    induction n with
    | zero => apply Subtype.ext; simp [prefixPosition, history, root, seqPrefix]
    | succ n ih =>
      apply Subtype.ext
      change seqPrefix x.val (n + 1) = _
      rw [seqPrefix_succ_eq_concat]
      change seqPrefix x.val n ++ [x.val n] = _
      rw [T.follows_combine σ τ x hσ hτ n, ih]
      exact congrArg (fun s : T.Position => s.val ++ [(T.combine σ τ (T.history _ T.root n)).val]) ih
  apply Subtype.ext
  funext n
  change x.val n = T.branch (T.combine σ τ) T.root n
  rw [root_branch_move, ← hist n]
  exact T.follows_combine σ τ x hσ hτ n

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  kind: lemma
  title: The play of two strategies
-/
theorem exists_unique_joint_play (σ : T.Strategy true) (τ : T.Strategy false) :
    ∃! x : T.Play, T.Follows σ x ∧ T.Follows τ x :=
  ⟨T.outcome σ τ, ⟨T.outcome_follows_I σ τ, T.outcome_follows_II σ τ⟩,
    fun x hx => T.outcome_unique σ τ x hx.1 hx.2⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  kind: lemma
  title: The play of two strategies
-/
lemma exists_follows (p : Bool) (σ : T.Strategy p) : ∃ x : T.Play, T.Follows σ x := by
  cases p
  · exact ⟨T.outcome (T.defaultStrategy true) σ, T.outcome_follows_II _ _⟩
  · exact ⟨T.outcome σ (T.defaultStrategy false), T.outcome_follows_I _ _⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    A strategy is \termdefineas{winning strategy}{winning} if
    every allowed play in which that player follows it is a win for that player. The game is
    \termdefineas{determined game}{determined} if one of the two players has a winning strategy.
-/
/-- Player-indexed winning, with Player I's payoff specified as a set of legal branches. -/
def Winning (A : Set T.Play) (p : Bool) (σ : T.Strategy p) : Prop :=
  ∀ x, T.Follows σ x → if p then x ∈ A else x ∉ A

def Determined (A : Set T.Play) : Prop :=
  (∃ σ : T.Strategy true, T.Winning A true σ) ∨ ∃ τ : T.Strategy false, T.Winning A false τ

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    Pairing a fixed strategy with any legal strategy for the other player gives an allowed play following it.
    Such a strategy for the other player exists by choosing a legal move at each of that player's positions.
    If both strategies were winning, their common play would belong both to $A$ and to $\SetDifference{L}{A}$,
    a contradiction.
    \end{proof}
-/
/-- Both players cannot have winning strategies for the same payoff. -/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  kind: lemma
  title: The play of two strategies
-/
theorem not_both_winning (A : Set T.Play) (σ : T.Strategy true) (τ : T.Strategy false) :
    ¬ (T.Winning A true σ ∧ T.Winning A false τ) := by
  rintro ⟨hσ, hτ⟩
  exact hτ (T.outcome σ τ) (T.outcome_follows_II σ τ)
    (hσ (T.outcome σ τ) (T.outcome_follows_I σ τ))

end GameTree
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    The two players are called Player I and Player II. A
    \termdefineas{perfect-information game}{two-player infinite perfect-information game} is a tuple $\Tuple{M,L,A}$, where
    $M$ is a set of moves, $L\IncludedIn\funcspace{\omega}{M}$ is the set of allowed infinite plays, and
    $A\IncludedIn L$ is the payoff set for Player I.
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    A finite sequence $s\in\finseq{M}$ is a \termdefine{partial play} if it is a prefix of some element of $L$.
    A move $a\in M$ is
    \termdefine{legal after} $s$ if $s\concat\SingletonSeq{a}$ is a partial play. Player I chooses a legal move $a_0$
    after $\emptySeq$; Player II then chooses a legal move $a_1$ after seeing $\SingletonSeq{a_0}$; Player I chooses a
    legal move $a_2$ after seeing $\SingletonSeq{a_0}\concat\SingletonSeq{a_1}$; and so on. Thus the players alternate,
    starting with I:
    $$\underbrace{a_0}_{\mathrm{I}},\ \underbrace{a_1}_{\mathrm{II}},\ \underbrace{a_2}_{\mathrm{I}},\quad
    \underbrace{a_3}_{\mathrm{II}},\ \ldots \qquad (a_n \in M).$$
    Every finite prefix is then a node of the tree, so the resulting infinite sequence, called a
    \termdefineas{game play}{play}, lies in $L$. A play is a win for
    Player I if it lies in $A$, and a win for Player II if it lies in $\SetDifference{L}{A}$.
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: prose
  excerpt: |
    A \termdefine{tree for play} is a nonempty tree $T\IncludedIn\finseq{M}$ with no terminal nodes,
    where $M$ is a set of moves with the discrete topology. We allow arbitrary sets of moves in the auxiliary games
    used in Martin's proof, even when the original game has moves in $\omega$. The game
    $G(A,T)$, for $A\IncludedIn\TreeBody{T}$, uses the nodes of $T$ as its legal positions; Player I wins exactly
    when
    the resulting branch lies in $A$. The ordinary game on $\BaireSpace$ is the case $T=\finseq{\omega}$.
-/
/-- A perfect-information game with its legal tree and Player I payoff. -/
structure Game (M : Type u) where
  tree : GameTree M
  payoff : Set tree.Play

/-- The full tree recovers the unrestricted game on Baire space. -/
def fullBaireTree : GameTree ℕ where
  nodes := univ
  subtree := univ_isSubtree
  root_mem := mem_univ _
  successor := fun _ _ => ⟨0, mem_univ _⟩

def fullBairePlay (x : ℕ → ℕ) : fullBaireTree.Play := ⟨x, fun _ => mem_univ _⟩

def toBaireI (σ : fullBaireTree.Strategy true) : BaireIStrategy := fun n s =>
  (σ ⟨List.ofFn s, mem_univ _⟩ (by simp [GameTree.turn])).val

def toBaireII (τ : fullBaireTree.Strategy false) : BaireIIStrategy := fun n s =>
  (τ ⟨List.ofFn s, mem_univ _⟩ (by simp [GameTree.turn])).val

lemma follows_toBaireI (σ : fullBaireTree.Strategy true) (x : ℕ → ℕ) :
    fullBaireTree.Follows σ (fullBairePlay x) ↔ BaireFollowsI (toBaireI σ) x := by
  constructor
  · intro h n
    exact h (2 * n) (by simp [GameTree.turn])
  · intro h n hn
    have heven : n % 2 = 0 := by simpa [GameTree.turn, fullBairePlay] using hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    exact h k

lemma follows_toBaireII (τ : fullBaireTree.Strategy false) (x : ℕ → ℕ) :
    fullBaireTree.Follows τ (fullBairePlay x) ↔ BaireFollowsII (toBaireII τ) x := by
  constructor
  · intro h n
    exact h (2 * n + 1) (by simp [GameTree.turn])
  · intro h n hn
    have hodd : n % 2 ≠ 0 := by simpa [GameTree.turn, fullBairePlay] using hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    exact h k

/-- Extend an ordinary Player I strategy to the full-tree presentation. -/
def ofBaireI (σ : BaireIStrategy) : fullBaireTree.Strategy true := fun s _h =>
  ⟨σ (s.val.length / 2) (fun i => s.val[i.val]'(by omega)), mem_univ _⟩

/-- Extend an ordinary Player II strategy to the full-tree presentation. -/
def ofBaireII (τ : BaireIIStrategy) : fullBaireTree.Strategy false := fun s h =>
  ⟨τ (s.val.length / 2) (fun i => s.val[i.val]'(by
    have : s.val.length % 2 ≠ 0 := by simpa [GameTree.turn] using h
    omega)), mem_univ _⟩

lemma toBaireI_ofBaireI (σ : BaireIStrategy) : toBaireI (ofBaireI σ) = σ := by
  funext n s
  dsimp only [toBaireI, ofBaireI]
  congr 1
  · simp only [List.length_ofFn]
    omega
  · apply (Fin.heq_fun_iff (by simp only [List.length_ofFn]; omega)).mpr
    intro i
    simp only [List.getElem_ofFn]

lemma toBaireII_ofBaireII (τ : BaireIIStrategy) : toBaireII (ofBaireII τ) = τ := by
  funext n s
  dsimp only [toBaireII, ofBaireII]
  congr 1
  · simp only [List.length_ofFn]
    omega
  · apply (Fin.heq_fun_iff (by simp only [List.length_ofFn]; omega)).mpr
    intro i
    simp only [List.getElem_ofFn]

/-- Every ordinary pair of strategies also produces a compatible Baire-space play. -/
theorem baire_exists_joint_play (σ : BaireIStrategy) (τ : BaireIIStrategy) :
    ∃ x, BaireFollowsI σ x ∧ BaireFollowsII τ x := by
  let x := fullBaireTree.outcome (ofBaireI σ) (ofBaireII τ)
  refine ⟨x.val, ?_, ?_⟩
  · have h := (follows_toBaireI (ofBaireI σ) x.val).mp (fullBaireTree.outcome_follows_I _ _)
    simpa only [toBaireI_ofBaireI] using h
  · have h := (follows_toBaireII (ofBaireII τ) x.val).mp (fullBaireTree.outcome_follows_II _ _)
    simpa only [toBaireII_ofBaireII] using h

theorem baire_not_both_winning (A : Set (ℕ → ℕ)) (σ : BaireIStrategy) (τ : BaireIIStrategy) :
    ¬ (BaireIWinning A σ ∧ BaireIIWinning A τ) := by
  rintro ⟨hσ, hτ⟩
  obtain ⟨x, hxσ, hxτ⟩ := baire_exists_joint_play σ τ
  exact hτ x hxτ (hσ x hxσ)

/-- The payoff and winning predicates agree in the two presentations. -/
lemma winning_toBaireI (A : Set (ℕ → ℕ)) (σ : fullBaireTree.Strategy true) :
    fullBaireTree.Winning {x | x.val ∈ A} true σ ↔ BaireIWinning A (toBaireI σ) := by
  constructor
  · intro h x hx
    exact h (fullBairePlay x) ((follows_toBaireI σ x).mpr hx)
  · intro h x hx
    exact h x.val ((follows_toBaireI σ x.val).mp hx)

lemma winning_toBaireII (A : Set (ℕ → ℕ)) (τ : fullBaireTree.Strategy false) :
    fullBaireTree.Winning {x | x.val ∈ A} false τ ↔ BaireIIWinning A (toBaireII τ) := by
  constructor
  · intro h x hx
    exact h (fullBairePlay x) ((follows_toBaireII τ x).mpr hx)
  · intro h x hx
    exact h x.val ((follows_toBaireII τ x.val).mp hx)

/-- General tree determinacy specializes to the chapter's original Baire definition. -/
theorem determined_full_iff (A : Set (ℕ → ℕ)) :
    fullBaireTree.Determined {x | x.val ∈ A} ↔ BaireDetermined A := by
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · exact Or.inl ⟨toBaireI σ, (winning_toBaireI A σ).mp hσ⟩
    · exact Or.inr ⟨toBaireII τ, (winning_toBaireII A τ).mp hτ⟩
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · apply Or.inl
      refine ⟨ofBaireI σ, (winning_toBaireI A _).mpr ?_⟩
      simpa only [toBaireI_ofBaireI] using hσ
    · apply Or.inr
      refine ⟨ofBaireII τ, (winning_toBaireII A _).mpr ?_⟩
      simpa only [toBaireII_ofBaireII] using hτ

section IntegerTreeReduction
open Classical

namespace GameTree

private lemma strategy_val_congr {M : Type u} {U : GameTree M} {p : Bool}
    (σ : U.Strategy p) {s₁ s₂ : U.Position} (hs : s₁ = s₂)
    (h₁ : turn s₁.val = p) (h₂ : turn s₂.val = p) :
    (σ s₁ h₁).val = (σ s₂ h₂).val := by
  subst hs
  rfl

private lemma seqPrefix_succ_append {M : Type u} (x : ℕ → M) (n : ℕ) :
    seqPrefix x (n + 1) = seqPrefix x n ++ [x n] :=
  seqPrefix_succ_eq_concat x n

variable (T : GameTree ℕ)

/-- The least legal move at a position of an integer game tree. -/
def minMove (s : T.Position) : T.LegalMove s :=
  ⟨Nat.find (T.successor s.val s.property), Nat.find_spec (T.successor s.val s.property)⟩

/-- Follow `x` while it stays inside `T`, falling back to `minMove` afterwards. -/
def stepMove (x : ℕ → ℕ) (s : T.Position) : T.LegalMove s :=
  if h : s.val ++ [x s.val.length] ∈ T.nodes then ⟨x s.val.length, h⟩ else T.minMove s

/-- Continuous leftmost-branch retraction from Baire space onto `T.Play`. -/
def retract (x : ℕ → ℕ) : T.Play :=
  ⟨T.branch (T.stepMove x) T.root, T.branch_legal _ _⟩

lemma history_stepMove_congr {x y : ℕ → ℕ} {m : ℕ}
    (hxy : ∀ i < m, x i = y i) :
    ∀ k ≤ m, T.history (T.stepMove x) T.root k = T.history (T.stepMove y) T.root k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    change T.child (T.history (T.stepMove x) T.root k)
        (T.stepMove x (T.history (T.stepMove x) T.root k)) =
      T.child (T.history (T.stepMove y) T.root k)
        (T.stepMove y (T.history (T.stepMove y) T.root k))
    rw [ihk]
    congr 1
    apply Subtype.ext
    have hlen : (T.history (T.stepMove y) T.root k).val.length = k := by
      simp [history_length, root]
    have hcoord : x (T.history (T.stepMove y) T.root k).val.length =
        y (T.history (T.stepMove y) T.root k).val.length := by
      rw [hlen]
      exact hxy k (Nat.lt_of_succ_le hk)
    dsimp only [stepMove]
    rw [hcoord]

lemma retract_coordinate_congr {x y : ℕ → ℕ} {n : ℕ}
    (hxy : ∀ i < n + 1, x i = y i) :
    (T.retract x).val n = (T.retract y).val n := by
  have hh := T.history_stepMove_congr hxy (n + 1) le_rfl
  simp only [retract, branch, hh]

theorem continuous_retract : Continuous T.retract := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  rw [continuous_iff_continuousAt]
  intro x
  apply Filter.EventuallyEq.continuousAt (y := (T.retract x).val n)
  filter_upwards [(isOpen_cyl (seqPrefix x (n + 1))).mem_nhds (mem_cyl_seqPrefix x (n + 1))]
    with y hy
  apply T.retract_coordinate_congr
  intro i hi
  have hlen : i < (seqPrefix x (n + 1)).length := by simpa [seqPrefix] using hi
  exact (hy i hlen).trans (seqPrefix_get x hlen)

lemma history_stepMove_of_play (x : T.Play) :
    ∀ k, (T.history (T.stepMove x.val) T.root k).val = seqPrefix x.val k := by
  intro k
  induction k with
  | zero => simp [history, root, seqPrefix]
  | succ k ih =>
    let s := T.history (T.stepMove x.val) T.root k
    have hlen : s.val.length = k := by simp [s, history_length, root]
    have hmem : s.val ++ [x.val s.val.length] ∈ T.nodes := by
      have hcat : s.val ++ [x.val s.val.length] = seqPrefix x.val (k + 1) := by
        rw [hlen, ih, seqPrefix_succ_append]
      rw [hcat]
      exact x.property (k + 1)
    have hval : (T.stepMove x.val s).val = x.val k := by
      dsimp only [stepMove]
      split_ifs
      exact congrArg x.val hlen
    change s.val ++ [(T.stepMove x.val s).val] = seqPrefix x.val (k + 1)
    rw [hval, ih, seqPrefix_succ_append]

theorem retract_play (x : T.Play) : T.retract x.val = x := by
  apply Subtype.ext
  funext n
  have hh := T.history_stepMove_of_play x (n + 1)
  have hget : ((T.history (T.stepMove x.val) T.root (n + 1)).val)[n]'(by
      rw [history_length]; simp [root]) = (seqPrefix x.val (n + 1))[n]'(by simp [seqPrefix]) := by
    simp only [hh]
  simpa only [retract, branch, seqPrefix, List.getElem_ofFn] using hget

/-- Unrestricted sequences whose first illegal step exits `T` at an even length. -/
def IllegalEven : Set (ℕ → ℕ) :=
  {x | ∃ s ∈ T.nodes, s.length % 2 = 0 ∧ ∃ a, s ++ [a] ∉ T.nodes ∧ x ∈ cyl (s ++ [a])}

/-- Unrestricted sequences whose first illegal step exits `T` at an odd length. -/
def IllegalOdd : Set (ℕ → ℕ) :=
  {x | ∃ s ∈ T.nodes, s.length % 2 = 1 ∧ ∃ a, s ++ [a] ∉ T.nodes ∧ x ∈ cyl (s ++ [a])}

theorem isOpen_illegalOdd : IsOpen T.IllegalOdd := by
  have heq : T.IllegalOdd =
      ⋃ s, ⋃ (_ : s ∈ T.nodes), ⋃ (_ : s.length % 2 = 1),
        ⋃ a, ⋃ (_ : s ++ [a] ∉ T.nodes), cyl (s ++ [a]) := by
    ext x
    simp only [IllegalOdd, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_cyl (s ++ [a])

lemma disjoint_illegalOdd_treeBody : Disjoint T.IllegalOdd (treeBody T.nodes) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, _, _, a, hnot, hx⟩ hbody
  have hpre := seqPrefix_eq_of_mem_cyl hx
  have hmem := hbody (s ++ [a]).length
  rw [hpre] at hmem
  exact hnot hmem

lemma exit_length_eq {x : ℕ → ℕ} {s₁ s₂ : List ℕ} {a₁ a₂ : ℕ}
    (hs₁ : s₁ ∈ T.nodes) (hna₁ : s₁ ++ [a₁] ∉ T.nodes) (hx₁ : x ∈ cyl (s₁ ++ [a₁]))
    (hs₂ : s₂ ∈ T.nodes) (hna₂ : s₂ ++ [a₂] ∉ T.nodes) (hx₂ : x ∈ cyl (s₂ ++ [a₂])) :
    s₁.length = s₂.length := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (s₁ ++ [a₁]).length ≤ s₂.length := by simp; omega
    have hp₁ : seqPrefix x (s₁ ++ [a₁]).length = s₁ ++ [a₁] := seqPrefix_eq_of_mem_cyl hx₁
    have hp₂ : seqPrefix x s₂.length = s₂ :=
      seqPrefix_eq_of_mem_cyl (cyl_subset_of_prefix (List.prefix_append s₂ [a₂]) hx₂)
    have hpref : s₁ ++ [a₁] <+: s₂ := by
      rw [← hp₁, ← hp₂]
      exact seqPrefix_prefixOf_of_le x hle
    exact hna₁ (T.subtree hs₂ hpref)
  · have hle : (s₂ ++ [a₂]).length ≤ s₁.length := by simp; omega
    have hp₂ : seqPrefix x (s₂ ++ [a₂]).length = s₂ ++ [a₂] := seqPrefix_eq_of_mem_cyl hx₂
    have hp₁ : seqPrefix x s₁.length = s₁ :=
      seqPrefix_eq_of_mem_cyl (cyl_subset_of_prefix (List.prefix_append s₁ [a₁]) hx₁)
    have hpref : s₂ ++ [a₂] <+: s₁ := by
      rw [← hp₂, ← hp₁]
      exact seqPrefix_prefixOf_of_le x hle
    exact hna₂ (T.subtree hs₁ hpref)

/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    Let $E_{\mathrm{I}}$ consist of the words $s\concat\SingletonSeq{a}$ with $s\in T$ of even length
    and $s\concat\SingletonSeq{a}\notin T$, and define $E_{\mathrm{II}}$ in the same way for odd length. Set
    $$
    U_{\mathrm{I}}:=\bigcup_{t\in E_{\mathrm{I}}}\cyl{t},
    \qquad
    U_{\mathrm{II}}:=\bigcup_{t\in E_{\mathrm{II}}}\cyl{t}.
    $$
    Both sets are open in $\BaireSpace$ and disjoint from $\TreeBody{T}$. Every
    $y\in\SetDifference{\BaireSpace}{\TreeBody{T}}$ has a unique index $k$ with $\restrict{y}{k}\in T$ and
    $\restrict{y}{k+1}\notin T$, because $T$ contains $\emptySeq$ and is closed under prefixes; thus $U_{\mathrm{I}}$ and
    $U_{\mathrm{II}}$ partition $\SetDifference{\BaireSpace}{\TreeBody{T}}$ according to the parity of $k$.
-/
lemma disjoint_illegalEven_illegalOdd : Disjoint T.IllegalEven T.IllegalOdd := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, hs₁, heven, a₁, hna₁, hx₁⟩ ⟨s₂, hs₂, hodd, a₂, hna₂, hx₂⟩
  have hlen := T.exit_length_eq hs₁ hna₁ hx₁ hs₂ hna₂ hx₂
  omega

lemma exists_first_exit {x : ℕ → ℕ} (hx : x ∉ treeBody T.nodes) :
    ∃ k, seqPrefix x k ∈ T.nodes ∧ seqPrefix x k ++ [x k] ∉ T.nodes := by
  have hex : ∃ m, seqPrefix x m ∉ T.nodes := by
    by_contra hall
    exact hx fun m => by_contra fun hm => hall ⟨m, hm⟩
  let m := Nat.find hex
  have hm_not : seqPrefix x m ∉ T.nodes := Nat.find_spec hex
  have hm_pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    have hnil : seqPrefix x m = [] := by rw [hm0]; simp [seqPrefix]
    exact hm_not (hnil ▸ T.root_mem)
  refine ⟨m - 1, by_contra (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)), ?_⟩
  have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  rwa [← seqPrefix_succ_append, hsucc]

/-- Unrestricted Baire-space payoff assigning an immediate loss to the first illegal move. -/
def extendedPayoff (A : Set T.Play) : Set (ℕ → ℕ) :=
  T.IllegalOdd ∪ (T.retract ⁻¹' A ∩ treeBody T.nodes)

lemma mem_extendedPayoff_of_play {A : Set T.Play} (x : T.Play) :
    x.val ∈ T.extendedPayoff A ↔ x ∈ A := by
  have hno : x.val ∉ T.IllegalOdd :=
    Set.disjoint_right.mp T.disjoint_illegalOdd_treeBody x.property
  simp only [extendedPayoff, Set.mem_union, hno, false_or, Set.mem_inter_iff,
    Set.mem_preimage, T.retract_play x, x.property, and_true]

lemma not_mem_extendedPayoff_of_illegalEven {A : Set T.Play} {x : ℕ → ℕ}
    (hx : x ∈ T.IllegalEven) : x ∉ T.extendedPayoff A := by
  rintro (hodd | ⟨_, hbody⟩)
  · exact Set.disjoint_left.mp T.disjoint_illegalEven_illegalOdd hx hodd
  · rcases hx with ⟨s, _, _, a, hnot, hcyl⟩
    have hmem := hbody (s ++ [a]).length
    rw [seqPrefix_eq_of_mem_cyl hcyl] at hmem
    exact hnot hmem

/-- Extend a legal strategy to `fullBaireTree` by playing `0` outside `T`. -/
def extendStrategy {p : Bool} (σ : T.Strategy p) : fullBaireTree.Strategy p := fun s ht =>
  if hs : s.val ∈ T.nodes then ⟨(σ ⟨s.val, hs⟩ ht).val, mem_univ _⟩ else ⟨0, mem_univ _⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    A winning strategy $\sigma$ for I in $G(A,T)$ extends to $\widehat{\sigma}$ on $\finseq{\omega}$ by playing
    $\sigma(s)$ for $s\in T$ of even length and $0$ outside $T$. Along any $y\in\BaireSpace$ following $\widehat{\sigma}$,
    no first exit from $T$ can occur at an even length, so either $y\in U_{\mathrm{II}}\IncludedIn B$ or
    $y\in\TreeBody{T}$ follows $\sigma$ and hence lies in $A\IncludedIn B$. Symmetrically, a winning strategy $\tau$ for
    II in $G(A,T)$ extends by $0$ outside $T$ and avoids both $U_{\mathrm{II}}$ and $A$, hence wins $G_B$.
-/
lemma winning_extendStrategy_I {A : Set T.Play} {σ : T.Strategy true}
    (hσ : T.Winning A true σ) :
    fullBaireTree.Winning {x | x.val ∈ T.extendedPayoff A} true (T.extendStrategy σ) := by
  intro x hx
  change x.val ∈ T.extendedPayoff A
  by_cases hbody : x.val ∈ treeBody T.nodes
  · rw [T.mem_extendedPayoff_of_play ⟨x.val, hbody⟩]
    apply hσ ⟨x.val, hbody⟩
    intro n ht
    have hfull := hx n ht
    simpa [extendStrategy, prefixPosition, hbody n] using hfull
  · obtain ⟨k, hk_in, hk_out⟩ := T.exists_first_exit hbody
    apply Or.inl
    refine ⟨seqPrefix x.val k, hk_in, ?_, x.val k, hk_out, ?_⟩
    · by_contra heven
      have h0 : (seqPrefix x.val k).length % 2 = 0 := by omega
      have ht : turn (seqPrefix x.val k) = true := by simp only [turn, beq_iff_eq, h0]
      have hmove := hx k ht
      dsimp only [extendStrategy, prefixPosition] at hmove
      simp only [hk_in, ↓reduceDIte] at hmove
      rw [hmove] at hk_out
      exact hk_out (σ ⟨seqPrefix x.val k, hk_in⟩ ht).property
    · rw [← seqPrefix_succ_append]
      exact mem_cyl_seqPrefix x.val (k + 1)

lemma winning_extendStrategy_II {A : Set T.Play} {τ : T.Strategy false}
    (hτ : T.Winning A false τ) :
    fullBaireTree.Winning {x | x.val ∈ T.extendedPayoff A} false (T.extendStrategy τ) := by
  intro x hx
  change x.val ∉ T.extendedPayoff A
  by_cases hbody : x.val ∈ treeBody T.nodes
  · rw [T.mem_extendedPayoff_of_play ⟨x.val, hbody⟩]
    apply hτ ⟨x.val, hbody⟩
    intro n ht
    have hfull := hx n ht
    simpa [extendStrategy, prefixPosition, hbody n] using hfull
  · obtain ⟨k, hk_in, hk_out⟩ := T.exists_first_exit hbody
    apply T.not_mem_extendedPayoff_of_illegalEven
    refine ⟨seqPrefix x.val k, hk_in, ?_, x.val k, hk_out, ?_⟩
    · by_contra hodd
      have ht : turn (seqPrefix x.val k) = false := by
        simp only [turn, beq_eq_false_iff_ne, ne_eq]
        exact hodd
      have hmove := hx k ht
      dsimp only [extendStrategy, prefixPosition] at hmove
      simp only [hk_in, ↓reduceDIte] at hmove
      rw [hmove] at hk_out
      exact hk_out (τ ⟨seqPrefix x.val k, hk_in⟩ ht).property
    · rw [← seqPrefix_succ_append]
      exact mem_cyl_seqPrefix x.val (k + 1)

/-- Restrict a full-tree strategy to `T`, falling back to `minMove` if an illegal move appears. -/
def restrictStrategy {p : Bool} (σ : fullBaireTree.Strategy p) : T.Strategy p := fun s ht =>
  let a := (σ ⟨s.val, mem_univ _⟩ ht).val
  if ha : s.val ++ [a] ∈ T.nodes then ⟨a, ha⟩ else T.minMove s

/-- Strategy for the opponent that replays the moves of `s` up to `s.length`. -/
private def replayStrategy (p : Bool) (s : List ℕ) : fullBaireTree.Strategy p := fun q _ =>
  if h : q.val.length < s.length then ⟨s[q.val.length], mem_univ _⟩ else ⟨0, mem_univ _⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    Conversely, let $\widehat{\sigma}$ be a winning strategy for I in $G_B$. For $s\in T$ of even length, set
    $\sigma(s):=\widehat{\sigma}(s)$ if $s\concat\SingletonSeq{\widehat{\sigma}(s)}\in T$ and $\sigma(s):=\chi(s)$
    otherwise. Let $x\in\TreeBody{T}$ follow $\sigma$. By induction on $n$, at each even $n$ the position
    $s:=\restrict{x}{n}$ lies in $T$ and every earlier even coordinate of $x$ agrees with $\widehat{\sigma}$. If
    $s\concat\SingletonSeq{\widehat{\sigma}(s)}\notin T$, then pairing $\widehat{\sigma}$ with a strategy for II that plays
    the odd coordinates of $s$ below $n$ and $0$ thereafter produces a play $y$ following $\widehat{\sigma}$ with
    $\restrict{y}{n}=s$ and $y(n)=\widehat{\sigma}(s)$; then $y\in U_{\mathrm{I}}$, contradicting $y\in B$. Hence
    $s\concat\SingletonSeq{\widehat{\sigma}(s)}\in T$, so $x(n)=\widehat{\sigma}(s)$. Thus $x$ follows $\widehat{\sigma}$
    everywhere, giving $x\in B\cap\TreeBody{T}=A$. The symmetric argument with $U_{\mathrm{II}}$ converts a winning
    strategy $\widehat{\tau}$ for II in $G_B$ into a winning strategy for II in $G(A,T)$.
-/
lemma winning_restrictStrategy_I {A : Set T.Play} {σ : fullBaireTree.Strategy true}
    (hσ : fullBaireTree.Winning {x | x.val ∈ T.extendedPayoff A} true σ) :
    T.Winning A true (T.restrictStrategy σ) := by
  intro x hx
  change x ∈ A
  have hagree : ∀ n (ht : turn (seqPrefix x.val n) = true),
      x.val n = (σ ⟨seqPrefix x.val n, mem_univ _⟩ ht).val := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ht
      let s : T.Position := T.prefixPosition x n
      let a := (σ ⟨s.val, mem_univ _⟩ ht).val
      suffices ha : s.val ++ [a] ∈ T.nodes by
        have hstep := hx n ht
        dsimp only [restrictStrategy] at hstep
        split_ifs at hstep with hmem
        · exact hstep
        · exact False.elim (hmem ha)
      by_contra ha_not
      let τs := replayStrategy false s.val
      let y := fullBaireTree.outcome σ τs
      have hpref : ∀ m ≤ n, seqPrefix y.val m = seqPrefix x.val m := by
        intro m hm
        induction m with
        | zero => simp [seqPrefix]
        | succ k ihk =>
          have hk_lt : k < n := Nat.lt_of_succ_le hm
          have hk_eq := ihk (Nat.le_of_lt hk_lt)
          rw [seqPrefix_succ_append, seqPrefix_succ_append, hk_eq]
          congr 1
          have hy_step := fullBaireTree.follows_combine σ τs y
            (fullBaireTree.outcome_follows_I σ τs) (fullBaireTree.outcome_follows_II σ τs) k
          rw [hy_step]
          unfold combine
          split_ifs with htk
          · have htk' : turn (seqPrefix x.val k) = true := by
              have hval : (fullBaireTree.prefixPosition y k).val = seqPrefix x.val k := hk_eq
              rwa [← hval]
            have hxk := ih k hk_lt htk'
            have hp : fullBaireTree.prefixPosition y k = ⟨seqPrefix x.val k, mem_univ _⟩ :=
              Subtype.ext hk_eq
            rw [strategy_val_congr σ hp htk htk', ← hxk]
          · have hlen_s : s.val.length = n := by simp [s, prefixPosition, seqPrefix]
            have hlen_y : (fullBaireTree.prefixPosition y k).val.length < s.val.length := by
              simp [prefixPosition, seqPrefix, hlen_s, hk_lt]
            dsimp only [τs, replayStrategy]
            split_ifs
            simp only [s, prefixPosition, seqPrefix, List.getElem_ofFn, List.length_ofFn]
      have hy_n : seqPrefix y.val n = s.val := hpref n le_rfl
      have hy_move : y.val n = a := by
        have hty : turn (seqPrefix y.val n) = true := by rwa [hy_n]
        have hf : y.val n = (σ (fullBaireTree.prefixPosition y n) hty).val :=
          fullBaireTree.outcome_follows_I σ τs n hty
        have hp : fullBaireTree.prefixPosition y n = ⟨s.val, mem_univ _⟩ := Subtype.ext hy_n
        exact hf.trans (strategy_val_congr σ hp hty ht)
      have hy_even : y.val ∈ T.IllegalEven := by
        refine ⟨s.val, s.property, ?_, a, ha_not, ?_⟩
        · simpa [s, prefixPosition, turn] using ht
        · rw [← hy_n, ← hy_move, ← seqPrefix_succ_append]
          exact mem_cyl_seqPrefix y.val (n + 1)
      exact T.not_mem_extendedPayoff_of_illegalEven hy_even
        (hσ y (fullBaireTree.outcome_follows_I σ τs))
  have hfollows : fullBaireTree.Follows σ (fullBairePlay x.val) := by
    intro n ht
    exact hagree n ht
  exact (T.mem_extendedPayoff_of_play x).mp (hσ (fullBairePlay x.val) hfollows)

lemma winning_restrictStrategy_II {A : Set T.Play} {τ : fullBaireTree.Strategy false}
    (hτ : fullBaireTree.Winning {x | x.val ∈ T.extendedPayoff A} false τ) :
    T.Winning A false (T.restrictStrategy τ) := by
  intro x hx
  change x ∉ A
  have hagree : ∀ n (ht : turn (seqPrefix x.val n) = false),
      x.val n = (τ ⟨seqPrefix x.val n, mem_univ _⟩ ht).val := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ht
      let s : T.Position := T.prefixPosition x n
      let a := (τ ⟨s.val, mem_univ _⟩ ht).val
      suffices ha : s.val ++ [a] ∈ T.nodes by
        have hstep := hx n ht
        dsimp only [restrictStrategy] at hstep
        split_ifs at hstep with hmem
        · exact hstep
        · exact False.elim (hmem ha)
      by_contra ha_not
      let σs := replayStrategy true s.val
      let y := fullBaireTree.outcome σs τ
      have hpref : ∀ m ≤ n, seqPrefix y.val m = seqPrefix x.val m := by
        intro m hm
        induction m with
        | zero => simp [seqPrefix]
        | succ k ihk =>
          have hk_lt : k < n := Nat.lt_of_succ_le hm
          have hk_eq := ihk (Nat.le_of_lt hk_lt)
          rw [seqPrefix_succ_append, seqPrefix_succ_append, hk_eq]
          congr 1
          have hy_step := fullBaireTree.follows_combine σs τ y
            (fullBaireTree.outcome_follows_I σs τ) (fullBaireTree.outcome_follows_II σs τ) k
          rw [hy_step]
          unfold combine
          split_ifs with htk
          · have hlen_s : s.val.length = n := by simp [s, prefixPosition, seqPrefix]
            have hlen_y : (fullBaireTree.prefixPosition y k).val.length < s.val.length := by
              simp [prefixPosition, seqPrefix, hlen_s, hk_lt]
            dsimp only [σs, replayStrategy]
            split_ifs
            simp only [s, prefixPosition, seqPrefix, List.getElem_ofFn, List.length_ofFn]
          · have htk_y : turn (fullBaireTree.prefixPosition y k).val = false :=
              Bool.eq_false_iff.mpr htk
            have htk' : turn (seqPrefix x.val k) = false := by
              have hval : (fullBaireTree.prefixPosition y k).val = seqPrefix x.val k := hk_eq
              rwa [← hval]
            have hxk := ih k hk_lt htk'
            have hp : fullBaireTree.prefixPosition y k = ⟨seqPrefix x.val k, mem_univ _⟩ :=
              Subtype.ext hk_eq
            rw [strategy_val_congr τ hp htk_y htk', ← hxk]
      have hy_n : seqPrefix y.val n = s.val := hpref n le_rfl
      have hy_move : y.val n = a := by
        have hty : turn (seqPrefix y.val n) = false := by rwa [hy_n]
        have hf : y.val n = (τ (fullBaireTree.prefixPosition y n) hty).val :=
          fullBaireTree.outcome_follows_II σs τ n hty
        have hp : fullBaireTree.prefixPosition y n = ⟨s.val, mem_univ _⟩ := Subtype.ext hy_n
        exact hf.trans (strategy_val_congr τ hp hty ht)
      have hy_odd : y.val ∈ T.IllegalOdd := by
        refine ⟨s.val, s.property, ?_, a, ha_not, ?_⟩
        · have hodd : s.val.length % 2 ≠ 0 := by
            simpa only [s, prefixPosition, turn, beq_eq_false_iff_ne, ne_eq] using ht
          omega
        · rw [← hy_n, ← hy_move, ← seqPrefix_succ_append]
          exact mem_cyl_seqPrefix y.val (n + 1)
      exact hτ y (fullBaireTree.outcome_follows_II σs τ) (Or.inl hy_odd)
  have hfollows : fullBaireTree.Follows τ (fullBairePlay x.val) := by
    intro n ht
    exact hagree n ht
  exact mt (T.mem_extendedPayoff_of_play x).mpr (hτ (fullBairePlay x.val) hfollows)

/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: prose
  excerpt: |
    Each auxiliary game below is coded on a \termuse{tree for play} $T\IncludedIn\finseq{\omega}$. For Borel payoffs,
    \termuse{Borel determinacy} in §{sec:martin-borel-det} applies directly to $G(A,T)$. Because projective determinacy
    and the Axiom of Determinacy are formulated on $\BaireSpace$, we record how games on integer trees reduce to
    unrestricted games on $\BaireSpace$ without using Choice.
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: statement
  kind: lemma
  title: Reducing games on integer trees to Baire space
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    For each $s\in T$, let $\chi(s):=\min\{a\in\omega:s\concat\SingletonSeq{a}\in T\}$ be the least legal move at $s$. For
    $x\in\BaireSpace$, define legal prefixes $s_0:=\emptySeq$ and
    $$
    s_{n+1}:=
    \begin{cases}
    s_n\concat\SingletonSeq{x(n)}, & \CaseIf{s_n\concat\SingletonSeq{x(n)}\in T},\\
    s_n\concat\SingletonSeq{\chi(s_n)}, & \CaseIf{s_n\concat\SingletonSeq{x(n)}\notin T}.
    \end{cases}
    $$
    The compatible prefixes $s_n\in T$ determine a branch $\rho(x)\in\TreeBody{T}$. Since $s_n$ depends only on
    $\restrict{x}{n}$, the map $\rho:\BaireSpace\to\TreeBody{T}$ is continuous, and $\rho(x)=x$ for every
    $x\in\TreeBody{T}$.
-/
theorem determined_iff_baireDetermined (A : Set T.Play) :
    T.Determined A ↔ BaireDetermined (T.extendedPayoff A) := by
  rw [← determined_full_iff]
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · exact Or.inl ⟨T.extendStrategy σ, T.winning_extendStrategy_I hσ⟩
    · exact Or.inr ⟨T.extendStrategy τ, T.winning_extendStrategy_II hτ⟩
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · exact Or.inl ⟨T.restrictStrategy σ, T.winning_restrictStrategy_I hσ⟩
    · exact Or.inr ⟨T.restrictStrategy τ, T.winning_restrictStrategy_II hτ⟩

/-@ booklink:
  source: polish-space-book/determinacy.md
  exclude-books: polish-space-ch1
  target: proof
  excerpt: |
    For the pointclass statement, $\TreeBody{T}$ is closed in $\BaireSpace$, $\rho^{-1}(A)\in\Gamma$ on $\BaireSpace$ by
    continuous-preimage closure, and $B\in\Gamma$ by intersection with $\TreeBody{T}$ and union with $U_{\mathrm{II}}$.
    Determinacy of $G_B$ then gives determinacy of $G(A,T)$.
-/
theorem pointclass_determined_of_baireDetermined
    (Γ : (Y : Type) → TopologicalSpace Y → Set Y → Prop)
    (hpull : ∀ {Y Z : Type} [tY : TopologicalSpace Y] [tZ : TopologicalSpace Z]
      [PolishSpace Y] [PolishSpace Z] {f : Y → Z} {C : Set Z},
      Continuous f → Γ Z tZ C → Γ Y tY (f ⁻¹' C))
    (hclosed : ∀ {Y : Type} [tY : TopologicalSpace Y] [PolishSpace Y] {C F : Set Y},
      Γ Y tY C → IsClosed F → Γ Y tY (C ∩ F))
    (hopen : ∀ {Y : Type} [tY : TopologicalSpace Y] [PolishSpace Y] {U C : Set Y},
      IsOpen U → Γ Y tY C → Γ Y tY (U ∪ C))
    (hbaire : ∀ B : Set (ℕ → ℕ), Γ (ℕ → ℕ) inferInstance B → BaireDetermined B)
    (T : GameTree ℕ) [PolishSpace T.Play] {A : Set T.Play}
    (hA : Γ T.Play inferInstance A) : T.Determined A := by
  rw [T.determined_iff_baireDetermined A]
  apply hbaire
  exact hopen T.isOpen_illegalOdd
    (hclosed (hpull T.continuous_retract hA) (isClosed_treeBody T.nodes))

end GameTree
end IntegerTreeReduction

end PolishSpaceBook.TreeGames
