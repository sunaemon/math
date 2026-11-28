module

public import PolishSpaceBook.E0Nonsmooth
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
namespace PolishSpaceBook.CantorUltrafilter
open MeasureTheory Filter Set
noncomputable section

def event (U : Ultrafilter ℕ) : Set (ℕ → Bool) := {x | ∀ᶠ n in U, x n = true}

theorem flip : MeasurePreserving (fun x : ℕ → Bool => fun i => !(x i)) fairCoinProduct fairCoinProduct := by
  have hm : Measurable Bool.not := measurable_of_countable _
  have h : fairCoin.map Bool.not = fairCoin := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have he : Bool.not ⁻¹' {b} = {(!b)} := by ext a; cases a <;> cases b <;> simp
    rw [he, fairCoin_singleton, fairCoin_singleton]
  refine ⟨Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i)), ?_⟩
  unfold fairCoinProduct
  rw [Measure.infinitePi_map_pi _ (f := fun _ => Bool.not) (fun _ => hm)]
  simp_rw [h]

def sat (B : Set (ℕ → Bool)) := {x | ∃ y ∈ B, E0 x y}

theorem measurable_sat {B : Set (ℕ → Bool)} (hB : MeasurableSet B) : MeasurableSet (sat B) := by
  let f := fun (n : ℕ) (w : Fin n → Bool) (x : ℕ → Bool) (i : ℕ) => if h : i < n then w ⟨i,h⟩ else x i
  have he : sat B = ⋃ n, ⋃ w, f n w ⁻¹' B := by
    ext x
    simp only [sat, mem_ofPred, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨y,hy,n,hn⟩
      refine ⟨n, fun i => y i, ?_⟩
      have heq : f n (fun i => y i) x = y := by
        ext i
        by_cases hi : i < n
        · simp [f,hi]
        · simp [f,hi,hn i (le_of_not_gt hi)]
      rwa [heq]
    · rintro ⟨n,w,hw⟩
      exact ⟨_,hw,n,fun i hi => by simp [f,not_lt.mpr hi]⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun w => hB.preimage ?_
  apply Measurable.of_eval
  intro i
  by_cases hi : i < n
  · simpa only [f, dite_eq_left hi] using (measurable_const (a := w ⟨i,hi⟩) : Measurable (fun _ : ℕ → Bool => w ⟨i,hi⟩))
  · simpa only [f, dite_eq_right hi] using (measurable_pi_apply (X := fun _ : ℕ => Bool) i)

/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: statement
  kind: proposition
  title: A nonmeasurable ultrafilter
-/
/-@ booklink:
  source: polish-space-book/appendix-logic.md
  target: proof
  excerpt: |
    \begin{proof}
    Flipping every bit preserves $\mu$ and exchanges $H$ with its complement. If $H$ were measurable in the
    completion, it would have measure $1/2$. Choose a Borel subset of $H$ of the same measure and close it under
    finite changes. This saturation is Borel. It is the countable union of preimages of the subset under the
    continuous maps that overwrite a finite initial segment with a fixed binary word. Removing finitely many
    indices preserves largeness, so the saturation lies inside $H$. It contains the original Borel subset,
    so its measure is still $1/2$. Yet invariance under finite changes implies invariance under finite
    permutations, so the Hewitt–Savage law of §{sec:zero-one-laws} gives measure $0$ or $1$.
    \end{proof}
-/
theorem nonmeasurable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ¬ NullMeasurableSet (event U) fairCoinProduct := by
  intro h
  have he : (fun x : ℕ → Bool => fun i => !(x i)) ⁻¹' event U = (event U)ᶜ := by
    ext x
    simp only [event, mem_preimage, mem_ofPred, mem_compl_iff, ← Ultrafilter.eventually_not]
    simp
  have hm := flip.measure_preimage h
  rw [he, measure_compl₀ h (measure_ne_top _ _), measure_univ] at hm
  obtain ⟨B,hsub,hB,hbe⟩ := h.exists_measurable_subset_ae_eq
  have low : B ⊆ sat B := fun x hx => ⟨x,hx,e0_equivalence.refl _⟩
  have high : sat B ⊆ event U := by
    rintro x ⟨y,hy,n,hn⟩
    have hy' : ∀ᶠ i in U, y i = true := hsub hy
    exact ((eventually_ge_atTop n).filter_mono hU |>.and hy').mono fun i hi => (hn i hi.1).trans hi.2
  have eq := le_antisymm (measure_mono high)
    ((measure_congr hbe).symm.le.trans (measure_mono low))
  have hz := e0_saturated_zero_one (measurable_sat hB) (by
    intro x y hxy
    exact ⟨fun ⟨z,hz,hxz⟩ => ⟨z,hz,e0_equivalence.trans (e0_equivalence.symm hxy) hxz⟩,
           fun ⟨z,hz,hyz⟩ => ⟨z,hz,e0_equivalence.trans hxy hyz⟩⟩)
  rw [eq] at hz
  rcases hz with h0 | h0 <;> simp [h0] at hm

end
end PolishSpaceBook.CantorUltrafilter
