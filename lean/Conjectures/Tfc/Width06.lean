import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.NNReal.Defs

open Filter

theorem Conjectures.Tfc.Width06 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), IsCompact K → ContinuousOn A K → ContinuousOn h K → (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ (C : NNReal), (∀ x ∈ K, |h x| ≤ C) → ∀ (t : ℕ → ℝ) (x : ℕ → X) (z : X), Filter.Tendsto t Filter.atTop (nhds 0) → Filter.Tendsto x Filter.atTop (nhds z) → (∀ n, x n ∈ K ∧ A (x n) + t n * h (x n) = f (t n)) → z ∈ K ∧ A z = f 0) := by
  intro X _ _ K A h f hK hA hh hmin C hC t x z ht hx hseq
  have hxin : ∀ᶠ n in atTop, x n ∈ K := Eventually.of_forall fun n => (hseq n).1
  have hz : z ∈ K := hK.isClosed.mem_of_tendsto hx hxin
  have hwithin : Tendsto x atTop (nhdsWithin z K) := tendsto_nhdsWithin_iff.mpr ⟨hx, hxin⟩
  have hAx : Tendsto (fun n => A (x n)) atTop (nhds (A z)) := (hA z hz).tendsto.comp hwithin
  have hhx : Tendsto (fun n => h (x n)) atTop (nhds (h z)) := (hh z hz).tendsto.comp hwithin
  obtain ⟨w, hw, hwmin⟩ := (hmin 0).1
  simp only [zero_mul, add_zero] at hwmin
  have hl : Tendsto (fun n => A (x n) + t n * h (x n)) atTop (nhds (A z)) := by
    simpa only [zero_mul, add_zero] using hAx.add (ht.mul hhx)
  have hr : Tendsto (fun n => A w + t n * h w) atTop (nhds (A w)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (ht.mul_const (h w))
  have huz : A z ≤ A w := le_of_tendsto_of_tendsto' hl hr fun n => by
    rw [(hseq n).2]
    exact (hmin (t n)).2 ⟨w, hw, rfl⟩
  refine ⟨hz, le_antisymm (hwmin ▸ huz) ?_⟩
  have hleast : f 0 ≤ A z + 0 * h z := (hmin 0).2 ⟨z, hz, rfl⟩
  simpa only [zero_mul, add_zero] using hleast
