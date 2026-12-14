import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomThin

/-!
Average the centered indicator of [-s/M,s/M] modulo one over 3 ≤ s ≤ 5.
We transfer a uniform linear estimate twice, so the two radii in the
inverse-pair estimate are independent.
-/

noncomputable section
open Finset MeasureTheory

namespace Dwork.Tau.Mean.Geom.Trapezoid

variable {q : ℕ}

def layer (M s : ℝ) (u : ZMod q) : ℝ :=
  (if M * |(u.val:ℝ)/q - round ((u.val:ℝ)/q)| ≤ s then 1 else 0) - (2/M)*s

private lemma band_eq (z : ℝ) :
    (fun s : ℝ => if z ≤ s then (1:ℝ) else 0) = (Set.Ici z).indicator (fun _ => (1:ℝ)) := by
  ext s
  simp [Set.indicator]

private lemma band_int (z : ℝ) : IntervalIntegrable
    (fun s : ℝ => if z ≤ s then (1:ℝ) else 0) volume 3 5 := by
  rw [band_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (3:ℝ) ≤ 5)]
  apply IntegrableOn.indicator _ measurableSet_Ici
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (3:ℝ) ≤ 5)).mp
    intervalIntegrable_const

private lemma band_integral (z : ℝ) :
    (∫ s in (3:ℝ)..5, if z ≤ s then (1:ℝ) else 0) = max (5-z) 0 - max (3-z) 0 := by
  rw [band_eq, intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 5),
    ← integral_Ico_eq_integral_Ioc, setIntegral_indicator measurableSet_Ici,
    Set.Ico_inter_Ici, setIntegral_const, Real.volume_real_Ico, smul_eq_mul, mul_one]
  grind

private lemma layer_int (M : ℝ) (u : ZMod q) :
    IntervalIntegrable (fun s => layer M s u) volume 3 5 :=
  (band_int _).sub ((continuous_id.intervalIntegrable _ _).const_mul _)

private lemma layer_integral (M : ℝ) (u : ZMod q) :
    (∫ s in (3:ℝ)..5, layer M s u) = 2 * samp M u := by
  have hi : IntervalIntegrable (fun x : ℝ => 2 / M * x) volume 3 5 :=
    (continuous_id.intervalIntegrable _ _).const_mul _
  unfold layer
  rw [intervalIntegral.integral_sub (band_int _) hi, band_integral, intervalIntegral.integral_const_mul,
    integral_id, samp, f]
  ring

private lemma transfer {ι : Type} [Fintype ι] {C : ℝ} (M : ℝ) (U : ι → ZMod q)
    (F : ι → ℝ) (h : ∀ s ∈ Set.Icc (3:ℝ) 5, |∑ i : ι, F i * layer M s (U i)| ≤ C) :
    |∑ i : ι, F i * samp M (U i)| ≤ C := by
  have he : (∫ s in (3:ℝ)..5, ∑ i : ι, F i * layer M s (U i)) =
      2 * ∑ i : ι, F i * samp M (U i) := by
    rw [intervalIntegral.integral_finsetSum (f := fun i s => F i * layer M s (U i))
      (fun i _ => (layer_int _ _).const_mul _), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, layer_integral]
    ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 3) (b := 5) (C := C)
    (f := fun s => ∑ i : ι, F i * layer M s (U i)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (3:ℝ) ≤ 5)] at hx
      exact (Real.norm_eq_abs _).trans_le (h x ⟨hx.1.le, hx.2⟩))
  rw [he, Real.norm_eq_abs, abs_mul] at hh
  norm_num at hh
  linarith

theorem transfer_pair [NeZero q] {M C : ℝ}
    (h : ∀ s ∈ Set.Icc (3:ℝ) 5, ∀ t ∈ Set.Icc (3:ℝ) 5,
      |∑ u : (ZMod q)ˣ, layer M s (u:ZMod q) * layer M t (↑u⁻¹:ZMod q)| ≤ C) :
    |∑ u : (ZMod q)ˣ, samp M (u:ZMod q) * samp M (↑u⁻¹:ZMod q)| ≤ C := by
  refine transfer M (fun u : (ZMod q)ˣ => (↑u⁻¹:ZMod q)) (fun u => samp M (u:ZMod q)) ?_
  intro t ht
  simp_rw [mul_comm (samp M _)]
  refine transfer M (fun u : (ZMod q)ˣ => (u:ZMod q)) (fun u => layer M t (↑u⁻¹:ZMod q)) ?_
  intro s hs
  simpa only [mul_comm (layer M s _)] using h s hs t ht

end Dwork.Tau.Mean.Geom.Trapezoid
