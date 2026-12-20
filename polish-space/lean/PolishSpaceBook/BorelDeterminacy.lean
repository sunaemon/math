module

public import PolishSpaceBook.Determinacy
public import PolishSpaceBook.TreeGames
public import BorelDet.Proof.borel_determinacy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Transport from Manthe's checked Borel-determinacy theorem

The imported development uses lists and legal extensions. For general trees for
play this matches `TreeGames.GameTree` directly; on the full integer tree it
specializes to the book's coordinate-function presentation. The conversions
below preserve the chosen move and every compatible infinite play, including
the distinction between the two players.
-/

namespace PolishSpaceBook
open scoped MeasureTheory
namespace MantheBridge
open GaleStewartGame Descriptive Tree
open scoped Stream'.Discrete

universe u

def toTree {M : Type u} (T : TreeGames.GameTree M) : Descriptive.tree M where
  val := T.nodes
  property := fun s a hs => T.subtree hs (List.prefix_append s [a])

lemma toTree_isPruned {M : Type u} (T : TreeGames.GameTree M) :
    Descriptive.Tree.IsPruned (toTree T) := by
  intro ⟨s, hs⟩
  obtain ⟨a, ha⟩ := T.successor s hs
  exact ⟨⟨a, ha⟩⟩

private theorem seqPrefix_eq_take {M : Type u} (x : ℕ → M) (n : ℕ) :
    seqPrefix x n = Stream'.take n x := by
  apply List.ext_getElem
  · simp only [seqPrefix, List.length_ofFn, Stream'.length_take]
  · intro i hi hj
    simp only [seqPrefix, List.getElem_ofFn, Stream'.take_get, Stream'.get]

lemma mem_body_toTree_iff {M : Type u} (T : TreeGames.GameTree M) (x : ℕ → M) :
    x ∈ body (toTree T) ↔ x ∈ treeBody T.nodes := by
  constructor
  · intro hx n
    rw [seqPrefix_eq_take]
    exact take_mem_body hx n
  · intro hx s hs
    rw [Stream'.Discrete.principalOpen_iff_restrict] at hs
    rw [hs, ← seqPrefix_eq_take]
    exact hx s.length

def toPlay {M : Type u} (T : TreeGames.GameTree M) (x : body (toTree T)) : T.Play :=
  ⟨x.val, (mem_body_toTree_iff T x.val).mp x.property⟩

theorem continuous_toPlay {M : Type u} [tM : TopologicalSpace M] [hM : DiscreteTopology M]
    (T : TreeGames.GameTree M) : Continuous (toPlay T) := by
  obtain rfl : tM = ⊥ := hM.eq_bot
  exact Continuous.subtype_mk continuous_subtype_val _

def treeGame {M : Type u} (T : TreeGames.GameTree M) (A : Set T.Play) : Game M :=
  ⟨toTree T, toPlay T ⁻¹' A⟩

/-- Pull back a Borel payoff on the book's branch space to the imported branch subtype. -/
theorem treeGame_payoff_measurable {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    (T : TreeGames.GameTree M) {A : Set T.Play} (hA : MeasurableSet[borel T.Play] A) :
    MeasurableSet[borel _] (treeGame T A).payoff :=
  hA.preimage (continuous_toPlay T).borel_measurable

def toStrategyI {M : Type u} (T : TreeGames.GameTree M)
    (S : Strategy (toTree T) .zero) : T.Strategy true := fun s hs =>
  S s (by simpa only [IsPosition, Player.zero_toNat, TreeGames.GameTree.turn, beq_iff_eq] using hs)

def toStrategyII {M : Type u} (T : TreeGames.GameTree M)
    (S : Strategy (toTree T) .one) : T.Strategy false := fun s hs =>
  S s (by
    have hodd : s.val.length % 2 ≠ 0 := by
      simpa only [TreeGames.GameTree.turn, beq_eq_false_iff_ne, ne_eq] using hs
    simp only [IsPosition, Player.one_toNat]
    omega)

/-- Membership in a strategy tree is exactly agreement with its prescribed moves. -/
theorem mem_body_tree_iff {M : Type u} {T : TreeGames.GameTree M} {p : Player}
    (S : Strategy (toTree T) p) (x : T.Play) :
    x.val ∈ body S.pre.subtree ↔
      ∀ n (hp : IsPosition (Stream'.take n x.val) p),
        x.val n = (S ⟨Stream'.take n x.val,
          take_mem_body ((mem_body_toTree_iff T x.val).mpr x.property) n⟩ hp).val := by
  have hxT : x.val ∈ body (toTree T) := (mem_body_toTree_iff T x.val).mpr x.property
  constructor
  · intro h n hp
    have hn := take_mem_body h (n + 1)
    have hs := hn.2 (y := Stream'.take n x.val) (a := x.val n)
      (by simpa only [← Stream'.concat_take_get, Stream'.get] using
        (List.prefix_rfl (l := Stream'.take (n + 1) x.val))) hp
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hs)
  · intro h y hy
    refine ⟨hxT y hy, ?_⟩
    intro z a hprefix hp
    have hz := Stream'.Discrete.principalOpen_mono hprefix hy
    obtain ⟨hz, ha⟩ := Stream'.Discrete.principalOpen_concat.mp hz
    have he := (Stream'.Discrete.principalOpen_iff_restrict x.val z).mp hz
    have hs := h z.length (by simpa only [← he] using hp)
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    apply ha.symm.trans
    exact hs.trans (Strategy.eval_val_congr S S rfl
      ⟨Stream'.take z.length x.val, take_mem_body hxT z.length⟩ ⟨z, hxT z hz⟩
      (Subtype.ext he.symm) _)

theorem follows_toStrategyI_iff {M : Type u} (T : TreeGames.GameTree M)
    (S : Strategy (toTree T) .zero) (x : T.Play) :
    T.Follows (toStrategyI T S) x ↔ x.val ∈ body S.pre.subtree := by
  rw [mem_body_tree_iff]
  constructor
  · intro h n hp
    have ht : TreeGames.GameTree.turn (seqPrefix x.val n) = true := by
      simpa only [IsPosition, Player.zero_toNat, TreeGames.GameTree.turn, beq_iff_eq,
        seqPrefix_eq_take, Stream'.length_take] using hp
    exact (h n ht).trans (Strategy.eval_val_congr S S rfl
      (T.prefixPosition x n) ⟨Stream'.take n x.val, _⟩
      (Subtype.ext (seqPrefix_eq_take x.val n)) _)
  · intro h n ht
    have hp : IsPosition (Stream'.take n x.val) .zero := by
      simpa only [IsPosition, Player.zero_toNat, TreeGames.GameTree.turn, beq_iff_eq,
        seqPrefix_eq_take] using ht
    exact (h n hp).trans (Strategy.eval_val_congr S S rfl
      ⟨Stream'.take n x.val, _⟩ (T.prefixPosition x n)
      (Subtype.ext (seqPrefix_eq_take x.val n).symm) _)

theorem follows_toStrategyII_iff {M : Type u} (T : TreeGames.GameTree M)
    (S : Strategy (toTree T) .one) (x : T.Play) :
    T.Follows (toStrategyII T S) x ↔ x.val ∈ body S.pre.subtree := by
  rw [mem_body_tree_iff]
  constructor
  · intro h n hp
    have ht : TreeGames.GameTree.turn (seqPrefix x.val n) = false := by
      have h1 : (Stream'.take n x.val).length % 2 = 1 := by
        simpa only [IsPosition, Player.one_toNat] using hp
      rw [seqPrefix_eq_take]
      simp only [TreeGames.GameTree.turn, beq_eq_false_iff_ne, ne_eq]
      omega
    exact (h n ht).trans (Strategy.eval_val_congr S S rfl
      (T.prefixPosition x n) ⟨Stream'.take n x.val, _⟩
      (Subtype.ext (seqPrefix_eq_take x.val n)) _)
  · intro h n ht
    have hp : IsPosition (Stream'.take n x.val) .one := by
      have hodd : (seqPrefix x.val n).length % 2 ≠ 0 := by
        simpa only [TreeGames.GameTree.turn, beq_eq_false_iff_ne, ne_eq] using ht
      rw [← seqPrefix_eq_take]
      simp only [IsPosition, Player.one_toNat]
      omega
    exact (h n hp).trans (Strategy.eval_val_congr S S rfl
      ⟨Stream'.take n x.val, _⟩ (T.prefixPosition x n)
      (Subtype.ext (seqPrefix_eq_take x.val n).symm) _)

/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  kind: lemma
  title: Strategy transport from the external game
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: proof
  excerpt: |
    The legal positions and legal one-step extensions of $T$ are the same in both presentations: Player I moves at
    histories of even length $2n$ and Player II moves at histories of odd length $2n+1$. Apply the imported strategy at
    each legal position of the player's parity and take its selected legal move. For an infinite legal play
    $x\in\TreeBody{T}$, its length-$m$ prefix is the same history in both developments, so the equations saying
    that $x$ follows the transported strategy are the equations defining membership in the imported strategy tree.
-/
theorem tree_determined {M : Type u} {T : TreeGames.GameTree M} {A : Set T.Play}
    (h : (treeGame T A).IsDetermined) : T.Determined A := by
  obtain ⟨p, S, hS⟩ := h
  cases p with
  | zero =>
    refine Or.inl ⟨toStrategyI T S, ?_⟩
    intro x hx
    change x ∈ A
    obtain ⟨y, hy, hyx⟩ := hS ((follows_toStrategyI_iff T S x).mp hx)
    have hplay : toPlay T y = x := Subtype.ext hyx
    simpa only [Player.payoff_zero, treeGame, Set.mem_preimage, hplay] using hy
  | one =>
    refine Or.inr ⟨toStrategyII T S, ?_⟩
    intro x hx
    change x ∉ A
    obtain ⟨y, hy, hyx⟩ := hS ((follows_toStrategyII_iff T S x).mp hx)
    have hplay : toPlay T y = x := Subtype.ext hyx
    simpa only [Player.payoff_one, Set.mem_compl_iff, treeGame, Set.mem_preimage, hplay] using hy

end MantheBridge

/-- Martin's theorem for arbitrary trees for play, imported with its proof and
transported to `TreeGames.GameTree`. -/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: statement
  excerpt: |
    \begin{theorem*}[\termdefineas{Borel determinacy}{Martin}] \emph{Let $T$ be a \termuse{tree for play}.
    Every Borel subset $A\IncludedIn\TreeBody{T}$ is determined in $G(A,T)$. In particular, every Borel subset
    of $\BaireSpace$ is determined.}
    \end{theorem*}
-/
/-@ booklink:
  source: polish-space-book/determinacy.md
  target: proof
  excerpt: |
    The
    payoff upstairs is the preimage of $A$ under the continuous map identifying the two branch subtypes, so a Borel
    $A$ gives a Borel payoff. The imported theorem supplies a winning strategy, and the agreement of compatible plays
    transfers its winning property to $G(A,T)$; on the full tree $\finseq{\omega}$, finite coordinate histories convert
    to lists of values and give $G_A$.
-/
theorem tree_borel_determined {M : Type*} [TopologicalSpace M] [DiscreteTopology M]
    (T : TreeGames.GameTree M) {A : Set T.Play} (hA : MeasurableSet[borel T.Play] A) :
    T.Determined A := by
  apply MantheBridge.tree_determined
  exact GaleStewartGame.borel_determinacy
    (MantheBridge.treeGame_payoff_measurable T hA)
    (MantheBridge.toTree_isPruned T)

theorem baire_borel_determined {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) :
    BaireDetermined A := by
  apply (TreeGames.determined_full_iff A).mp
  apply tree_borel_determined TreeGames.fullBaireTree
  have hB : MeasurableSet[borel (ℕ → ℕ)] A := by
    rwa [← BorelSpace.measurable_eq]
  exact hB.preimage continuous_subtype_val.borel_measurable

end PolishSpaceBook
