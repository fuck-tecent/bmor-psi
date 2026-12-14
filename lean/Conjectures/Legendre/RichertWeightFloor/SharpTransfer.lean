import Conjectures.Legendre.RichertWeightFloor.Weight
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RealBoxDecomposition

section SharpCorePart

open Finset Filter IwaniecLaborde Dyadic2k.RI

namespace LegendreFloor

noncomputable section

def sharpRem (n d : ℕ) : ℝ :=
  (((window n).filter (fun m => d ∣ m)).card : ℝ) - (2 * n : ℝ) / d

def SharpLevel (a b : ℝ) (J : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (A B : ℕ) (c : ℕ → ℝ) (cost : ℝ),
      1 ≤ A → 1 ≤ B → (A : ℝ) ≤ X n ^ a → (B : ℝ) ≤ X n ^ b →
      0 ≤ cost → RealBilinearExpansion (Finset.Ioc 0 (A * B)) c A B J cost →
      |∑ d ∈ Finset.Ioc 0 (A * B), c d * sharpRem n d| ≤ cost * n * X n ^ (-δ)

def edge (n : ℕ) := n ^ 2 + 2 * n

def box (n : ℕ) (t : ℝ) : ℝ :=
  if X n < t ∧ t ≤ (edge n : ℝ) then 1 else 0

theorem box_nat (n m : ℕ) :
    box n m = if m ∈ window n then 1 else 0 := by
  simp only [box, X, window, edge, Finset.mem_Ioc, ← Nat.cast_pow,
    Nat.cast_lt, Nat.cast_le]

theorem sharpRem_eq_remA (n d : ℕ) :
    sharpRem n d = remA (box n) (edge n) d (2 * n) := by
  have hset : (((Finset.Icc 1 (edge n)).filter (fun m => d ∣ m)).filter
      (fun m => m ∈ window n)) = (window n).filter (fun m => d ∣ m) := by
    ext m
    simp only [window, edge, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold sharpRem remA multSum
  simp_rw [box_nat]
  rw [← Finset.sum_filter, hset]
  simp

end

end LegendreFloor

end SharpCorePart

section SharpMassPart

open Finset Filter IwaniecLaborde

namespace LegendreFloor

noncomputable section

def rowMass (N : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Ioc 0 N).filter (fun d => d ∣ m), c d

end

end LegendreFloor

end SharpMassPart

section SharpKernelPart

open Finset Filter IwaniecLaborde MeasureTheory

namespace LegendreFloor
noncomputable section

theorem edge_length (n : ℕ) : (edge n : ℝ) - X n = 2 * (n : ℝ) := by
  simp [edge, X]

theorem X_le_edge (n : ℕ) : X n ≤ (edge n : ℝ) :=
  sub_nonneg.mp ((edge_length n).symm ▸ (by positivity : (0 : ℝ) ≤ 2 * n))

def avgWeight (n r : ℕ) (y : ℝ) (m : ℕ) : ℝ :=
  ∫ x in X n..(edge n : ℝ), fWeight r x y m

private theorem reverse_weight (r : ℕ) (y : ℝ) (m : ℕ) :
    (fun x => fWeight r x y m) =
      fun x => fWeight r y y ((m : ℝ) + y - x) := by
  ext x
  simp only [fWeight]
  congr 2
  ring

theorem continuous_weight {r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y) (m : ℕ) :
    Continuous (fun x => fWeight r x y m) := by
  rw [reverse_weight]
  exact (fWeight_props (x := y) hr hy).2.2.2.1.comp (continuous_const.sub continuous_id)

private theorem avgWeight_eq (n r : ℕ) (y : ℝ) (m : ℕ) :
    avgWeight n r y m = ∫ x in (m : ℝ) + y - edge n..(m : ℝ) + y - X n,
      fWeight r y y x := by
  unfold avgWeight
  rw [reverse_weight, intervalIntegral.integral_comp_sub_left]

private theorem avgWeight_bounds {n r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y) (m : ℕ) :
    0 ≤ avgWeight n r y m ∧ avgWeight n r y m ≤ y / 2 := by
  obtain ⟨hpos, _, _, _, hi, hmass⟩ := fWeight_props (x := y) hr hy
  have hab := sub_le_sub_left (X_le_edge n) ((m : ℝ) + y)
  rw [avgWeight_eq]
  refine ⟨intervalIntegral.integral_nonneg_of_forall hab hpos, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← hmass]
  exact setIntegral_le_integral hi (Eventually.of_forall hpos)

private theorem avgWeight_full {n r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    {m : ℕ} (hl : X n ≤ (m : ℝ)) (hu : (m : ℝ) + y ≤ edge n) :
    avgWeight n r y m = y / 2 := by
  obtain ⟨_, _, hout, _, _, hmass⟩ := fWeight_props (x := y) hr hy
  rw [avgWeight_eq, ← hmass]
  refine intervalIntegral.integral_eq_integral_of_support_subset ?_
  intro t ht
  have h : ¬(t ≤ y - y ∨ y ≤ t) := fun h => ht (hout t h)
  push Not at h
  exact ⟨by linarith, by linarith⟩

private theorem avgWeight_empty {n r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    {m : ℕ} (hu : (m : ℝ) + y ≤ X n) : avgWeight n r y m = 0 := by
  have h : avgWeight n r y m = ∫ _ in X n..(edge n : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [Set.uIcc_of_le (X_le_edge n)] at hx
    exact (fWeight_props (x := x) hr hy).2.2.1 _ (Or.inl (by linarith [hx.1]))
  rw [h, intervalIntegral.integral_zero]

private def strip (a : ℕ) (y : ℝ) := Ioc (a - ⌈y⌉₊) a

private theorem card_strip (a : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ((strip a y).card : ℝ) ≤ 2 * y := by
  have h : (strip a y).card ≤ ⌈y⌉₊ := by
    rw [strip, Nat.card_Ioc]
    omega
  exact le_trans (by exact_mod_cast h : ((strip a y).card : ℝ) ≤ ⌈y⌉₊)
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ y by linarith)])

private theorem away_strip {a m : ℕ} {y : ℝ} (hm : 1 ≤ m) (ha : m ≤ a)
    (hout : m ∉ strip a y) : (m : ℝ) + y ≤ a := by
  simp only [strip, mem_Ioc, not_and] at hout
  have h : m + ⌈y⌉₊ ≤ a := by omega
  exact (add_le_add_right (Nat.le_ceil y) (m : ℝ)).trans (by exact_mod_cast h)

private def boundary (n : ℕ) (y : ℝ) := strip (n ^ 2) y ∪ strip (edge n) y

private theorem card_boundary (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ((boundary n y).card : ℝ) ≤ 4 * y := by
  have h := Finset.card_union_le (strip (n ^ 2) y) (strip (edge n) y)
  have hc : ((boundary n y).card : ℝ) ≤
      ((strip (n ^ 2) y).card : ℝ) + ((strip (edge n) y).card : ℝ) := by exact_mod_cast h
  linarith [card_strip (n ^ 2) hy, card_strip (edge n) hy]

private theorem away_boundary {n r m : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    (hm : m ∈ Icc 1 (edge n)) (hout : m ∉ boundary n y) :
    avgWeight n r y m = box n m * (y / 2) := by
  obtain ⟨hm0, hm1⟩ := mem_Icc.mp hm
  simp only [boundary, mem_union, not_or] at hout
  rw [box_nat]
  by_cases h : m ≤ n ^ 2
  · have h1 : m ∉ window n := fun hin => h.not_gt (mem_Ioc.mp hin).1
    have h2 : (m : ℝ) + y ≤ X n := by
      simpa only [X, Nat.cast_pow] using away_strip hm0 h hout.1
    rw [avgWeight_empty hr hy h2, ite_eq_right h1, zero_mul]
  · have h1 : m ∈ window n := mem_Ioc.mpr ⟨lt_of_not_ge h, hm1⟩
    have h2 : X n ≤ (m : ℝ) := by
      unfold X
      exact_mod_cast (lt_of_not_ge h).le
    rw [avgWeight_full hr hy h2 (away_strip hm0 hm1 hout.2), ite_eq_left h1, one_mul]

theorem boundary_error {n r : ℕ} {y K : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y)
    (hK : 0 ≤ K) (w : ℕ → ℝ) (hw : ∀ m ∈ Icc 1 (edge n), |w m| ≤ K) :
    |∑ m ∈ Icc 1 (edge n), w m * (avgWeight n r y m - box n m * (y / 2))| ≤
      4 * y * K * y := by
  have hy0 : 0 < y := by linarith
  let S := (Icc 1 (edge n)).filter (fun m => m ∈ boundary n y)
  have hS : S ⊆ Icc 1 (edge n) := filter_subset _ _
  have hc : (S.card : ℝ) ≤ 4 * y := by
    refine le_trans ?_ (card_boundary n hy)
    exact_mod_cast card_le_card (show S ⊆ boundary n y from fun _ hm => (mem_filter.mp hm).2)
  rw [← Finset.sum_subset hS (fun m hm h => by
    have ho : m ∉ boundary n y := fun hb => h (mem_filter.mpr ⟨hm,hb⟩)
    rw [away_boundary hr hy0 hm ho, sub_self, mul_zero])]
  refine le_trans (Finset.abs_sum_le_sum_abs _ S) ?_
  calc
    _ ≤ ∑ _m ∈ S, K * y := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [abs_mul]
      refine mul_le_mul (hw m (hS hm)) ?_ (abs_nonneg _) hK
      have hh := avgWeight_bounds (n := n) hr hy0 m
      rw [box_nat]
      split <;> apply abs_le.mpr <;> constructor <;> linarith
    _ = (S.card : ℝ) * (K * y) := by simp
    _ ≤ 4 * y * (K * y) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end
end LegendreFloor

end SharpKernelPart

section SharpIntegralPart

open Finset Filter IwaniecLaborde MeasureTheory

namespace LegendreFloor
noncomputable section

private theorem multSum_fixed {n r : ℕ} {x y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    (hx : x ≤ (edge n : ℝ)) (d : ℕ) :
    multSum (fWeight r x y) ⌊x⌋₊ d = multSum (fWeight r x y) (edge n) d := by
  unfold multSum
  refine Finset.sum_subset (fun m hm => ?_) ?_
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1,
      (mem_Icc.mp h1).2.trans (Nat.floor_le_of_le hx)⟩,h2⟩
  · intro m hm ho
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
    have hx' : x ≤ (m : ℝ) := by
      by_contra! h
      exact ho (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1, Nat.le_floor h.le⟩, h2⟩)
    exact (fWeight_props hr hy).2.2.1 _ (Or.inr hx')

private theorem remA_rows (n N : ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    (∑ d ∈ Ioc 0 N, c d * remA f (edge n) d M) =
      (∑ m ∈ Icc 1 (edge n), rowMass N c m * f m) -
      M * ∑ d ∈ Ioc 0 N, c d / d := by
  simp only [remA, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [multSum, rowMass, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul,
      mul_ite, ite_mul, mul_zero, zero_mul]
    rw [Finset.sum_comm]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)

private def rowIntegral (n N r : ℕ) (c : ℕ → ℝ) (y x : ℝ) : ℝ :=
  (∑ m ∈ Icc 1 (edge n), rowMass N c m * fWeight r x y m) -
    (y / 2) * ∑ d ∈ Ioc 0 N, c d / d

private theorem rowIntegral_point {n N r : ℕ} {x y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    (hx : x ≤ (edge n : ℝ)) (c : ℕ → ℝ) :
    rowIntegral n N r c y x =
      ∑ d ∈ Ioc 0 N, c d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2) := by
  rw [rowIntegral, ← remA_rows]
  simp only [remA, multSum_fixed hr hy hx]

private theorem cont_weighted {n N r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    (c : ℕ → ℝ) :
    Continuous (fun x => ∑ m ∈ Icc 1 (edge n), rowMass N c m * fWeight r x y m) :=
  continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_weight hr hy m)

private theorem integrate_rows (n N : ℕ) {r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hy : 0 < y)
    (c : ℕ → ℝ) :
    (∫ x in X n..(edge n : ℝ), rowIntegral n N r c y x) -
      (y/2) * (∑ d ∈ Ioc 0 N, c d * sharpRem n d) =
    ∑ m ∈ Icc 1 (edge n), rowMass N c m * (avgWeight n r y m - box n m * (y / 2)) := by
  have hint (m : ℕ) :
      IntervalIntegrable (fun x => rowMass N c m * fWeight r x y m) volume (X n) (edge n) :=
    (continuous_const.mul (continuous_weight hr hy m)).intervalIntegrable _ _
  unfold rowIntegral
  rw [intervalIntegral.integral_sub ((cont_weighted hr hy c).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, edge_length,
    intervalIntegral.integral_finsetSum (fun m _ => hint m)]
  simp_rw [sharpRem_eq_remA, intervalIntegral.integral_const_mul]
  rw [remA_rows]
  have hrow :
      (∑ m ∈ Icc 1 (edge n), rowMass N c m * (avgWeight n r y m - box n m * (y / 2))) =
        (∑ m ∈ Icc 1 (edge n), rowMass N c m * avgWeight n r y m) -
          y / 2 * ∑ m ∈ Icc 1 (edge n), rowMass N c m * box n m := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hrow]
  unfold avgWeight
  ring

theorem integrated_sharp {n N r : ℕ} {y K B : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y)
    (hK : 0 ≤ K) (c : ℕ → ℝ)
    (hrow : ∀ m ∈ Icc 1 (edge n), |rowMass N c m| ≤ K)
    (hsmooth : ∀ x : ℝ, X n ≤ x → x ≤ edge n →
      |∑ d ∈ Ioc 0 N, c d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤ B) :
    (y / 2) * |∑ d ∈ Ioc 0 N, c d * sharpRem n d| ≤
      (2 * n : ℝ) * B + 4 * y * K * y := by
  have hy0 : 0 < y := by linarith
  have hc : Continuous (rowIntegral n N r c y) :=
    (cont_weighted hr hy0 c).sub continuous_const
  have hbound :
      |∫ x in X n..(edge n : ℝ), rowIntegral n N r c y x| ≤ (2 * n : ℝ) * B := by
    calc
      _ ≤ ∫ x in X n..(edge n : ℝ), |rowIntegral n N r c y x| :=
        intervalIntegral.abs_integral_le_integral_abs (X_le_edge n)
      _ ≤ ∫ _ in X n..(edge n : ℝ), B := by
        refine intervalIntegral.integral_mono_on (X_le_edge n)
          (hc.abs.intervalIntegrable _ _) intervalIntegrable_const ?_
        intro x hx
        rw [rowIntegral_point hr hy0 hx.2]
        exact hsmooth x hx.1 hx.2
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, edge_length]
  have hboundary := boundary_error hr hy hK _ hrow
  rw [← integrate_rows n N hr hy0 c] at hboundary
  rw [← abs_of_pos (half_pos hy0), ← abs_mul]
  simpa only [sub_sub_cancel] using
    (abs_sub _ _).trans (add_le_add hbound hboundary)

end
end LegendreFloor

end SharpIntegralPart

section SharpPowersPart

open Filter

namespace LegendreFloor

noncomputable section

theorem X_tendsto : Tendsto X atTop atTop :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem sharp_lengths {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 1/100) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ X n ∧ (edge n : ℝ) ≤ 2 * X n ∧
      ∀ x : ℝ, X n ≤ x → x ≤ edge n →
        x ^ ((1:ℝ)/2 - 2*σ) ≤ X n ^ ((1:ℝ)/2 - σ) ∧
        X n ^ ((1:ℝ)/2 - σ) ≤ x ^ ((1:ℝ)/2) ∧
        X n ^ ((1:ℝ)/2 - 4*σ) ≤ X n ^ ((1:ℝ)/2 - σ) * x ^ (-2*σ) ∧
        X n ^ ((1:ℝ)/7 - 4*σ) ≤ X n ^ ((1:ℝ)/2 - σ) * x ^ (-5/14-2*σ) := by
  have ht := ((tendsto_rpow_atTop hσ0).comp X_tendsto).eventually_ge_atTop (2 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht] with n hn htwo
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ X n := by unfold X; nlinarith
  have hne : (edge n : ℝ) ≤ 2 * X n := by
    unfold edge X
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ)-2 by linarith)]
  have hX0 : 0 < X n := by linarith
  have hshift (a : ℝ) : 2 * X n^a ≤ X n^(a+σ) := by
    rw [Real.rpow_add hX0, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hX0.le _)
  refine ⟨hn1, hne, fun x hxl hxu => ?_⟩
  have hx2 := hxu.trans hne
  have hx0 := hX0.trans_le hxl
  have hlower (a b : ℝ) (hb : -1 ≤ b) (hb0 : b ≤ 0) :
      X n ^ (a + b - σ) ≤ X n^a * x^b := by
    have htw : (1 : ℝ) / 2 ≤ (2 : ℝ)^b := by
      simpa only [Real.rpow_neg_one, one_div] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb
    have hh : X n^b / 2 ≤ x^b := by
      calc
        _ = (1/2 : ℝ) * X n^b := by ring
        _ ≤ (2 : ℝ)^b * X n^b := mul_le_mul_of_nonneg_right htw (Real.rpow_nonneg hX0.le _)
        _ = (2 * X n)^b := (Real.mul_rpow (by norm_num) hX0.le).symm
        _ ≤ x^b := Real.rpow_le_rpow_of_nonpos hx0 hx2 hb0
    calc
      _ ≤ X n ^ (a+b) / 2 := by
        have hh' := hshift (a+b-σ)
        rw [sub_add_cancel] at hh'
        linarith
      _ = X n^a * (X n^b / 2) := by rw [Real.rpow_add hX0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hX0.le _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let a : ℝ := 1/2 - 2*σ
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have htw : (2 : ℝ)^a ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
    calc
      x^a ≤ (2 * X n)^a := Real.rpow_le_rpow hx0.le hx2 ha0
      _ = (2 : ℝ)^a * X n^a := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 2 * X n^a := mul_le_mul_of_nonneg_right htw (Real.rpow_nonneg hX0.le _)
      _ ≤ X n^(a+σ) := hshift a
      _ = _ := by congr 1; dsimp [a]; ring
  · exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans
      (Real.rpow_le_rpow hX0.le hxl (by norm_num))
  · convert hlower (1/2-σ) (-2*σ) (by linarith) (by linarith) using 2; ring
  · convert hlower (1/2-σ) (-5/14-2*σ) (by linarith) (by linarith) using 2; ring

theorem sharp_savings {δ σ C : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      4 * C * n * X n ^ (-δ) + 8 * X n ^ ((1:ℝ)/2 - σ) * X n ^ (σ/2) ≤
        (n : ℝ) * X n ^ (-γ) := by
  let γ := min (δ/2) (σ/4)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγδ : γ ≤ δ/2 := min_le_left _ _
  have hγσ : γ ≤ σ/4 := min_le_right _ _
  have hleft : ∀ᶠ n : ℕ in atTop, 8*C ≤ X n ^ (δ-γ) := by
    have ht := (tendsto_rpow_atTop (by linarith : 0 < δ-γ)).comp X_tendsto
    simpa only [Function.comp_apply, abs_of_pos hC] using ht.eventually_ge_atTop (8 * |C|)
  have hright : ∀ᶠ n : ℕ in atTop, 16 ≤ X n ^ (σ/2-γ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < σ/2-γ)).comp X_tendsto).eventually_ge_atTop _
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hleft, hright, eventually_ge_atTop (1 : ℕ)] with n hL hR hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hX0 : 0 < X n := by unfold X; positivity
  have hpow : X n ^ ((1:ℝ)/2) = (n : ℝ) := by
    rw [← Real.sqrt_eq_rpow, X, Real.sqrt_sq_eq_abs, abs_of_nonneg hn0.le]
  have hfirst : 4 * C * n * X n ^ (-δ) ≤ ((n : ℝ) * X n ^ (-γ)) / 2 := by
    have hh := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hX0.le (-δ))
    rw [← Real.rpow_add hX0, show δ-γ + -δ = -γ by ring] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh hn0.le]
  have hsecond : 8 * X n ^ ((1:ℝ)/2 - σ) * X n ^ (σ/2) ≤
      ((n : ℝ) * X n ^ (-γ)) / 2 := by
    have hh := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hX0.le (-σ/2))
    rw [← Real.rpow_add hX0, show σ/2-γ + -σ/2 = -γ by ring] at hh
    have he : X n ^ ((1:ℝ)/2 - σ) * X n ^ (σ/2) = (n : ℝ)*X n^(-σ/2) := by
      rw [← hpow, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      congr 1
      ring
    rw [mul_assoc, he]
    nlinarith [mul_le_mul_of_nonneg_right hh hn0.le]
  linarith

end

end LegendreFloor

end SharpPowersPart

section PowerUniformPart

open Dyadic2k.RI IwaniecLaborde Finset Filter

namespace LegendreFloor

noncomputable section

private theorem divisor_power_uniform (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.Icc 1 (edge n),
      (m.divisors.card : ℝ)^k ≤ X n ^ ε := by
  let η : ℝ := ε / (4 * (k : ℝ))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, hτ⟩ := IwaniecLaborde.tau_le_rpow η hη
  have hX : Tendsto X atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsmall := ((tendsto_rpow_atTop (half_pos hε)).comp hX).eventually_ge_atTop (C ^ k)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall] with n hn hCpow m hm
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX0 : 0 ≤ X n := by unfold X; positivity
  obtain ⟨hm1, hme⟩ := Finset.mem_Icc.mp hm
  have hmR : (m : ℝ) ≤ (X n)^2 := by
    refine (show (m : ℝ) ≤ (edge n : ℝ) by exact_mod_cast hme).trans ?_
    unfold edge X
    push_cast
    have hs : 0 ≤ (n : ℝ)^2 - 3 := by nlinarith
    nlinarith [mul_nonneg hs (sq_nonneg (n : ℝ))]
  have hpow : (X n ^ (2 * η)) ^ k = X n ^ (ε/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
    congr 1
    dsimp [η]
    field_simp; ring
  calc
    (m.divisors.card : ℝ)^k ≤ (C * (m : ℝ)^η)^k :=
      pow_le_pow_left₀ (by positivity) (hτ m hm1) _
    _ ≤ (C * ((X n)^2)^η)^k := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmR hη.le) hC.le
    _ = C^k * X n ^ (ε/2) := by
      rw [← show X n ^ ((2 : ℕ) * η) = ((X n)^2)^η from Real.rpow_natCast_mul hX0 2 η]
      push_cast
      rw [mul_pow, hpow]
    _ ≤ X n ^ (ε/2) * X n ^ (ε/2) :=
      mul_le_mul_of_nonneg_right hCpow (Real.rpow_nonneg hX0 _)
    _ = X n ^ ε := by rw [← Real.rpow_add' hX0 (by linarith : ε/2 + ε/2 ≠ 0)]; congr 1; ring

private theorem tau_mono {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    (d.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
  exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hm hd)

private theorem convolution_abs_le {d J : ℕ} (hd : d ≠ 0) {α β : ℕ → ℝ}
    (hα : ∀ a, |α a| ≤ (a.divisors.card : ℝ)^J)
    (hβ : ∀ b, |β b| ≤ (b.divisors.card : ℝ)^J) :
    |∑ a ∈ d.divisors, α a * β (d / a)| ≤ (d.divisors.card : ℝ)^(2*J+1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ d.divisors, (d.divisors.card : ℝ)^(2*J) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hda := Nat.dvd_of_mem_divisors ha
      have hdb := Nat.div_dvd_of_dvd hda
      rw [abs_mul, two_mul, pow_add]
      exact mul_le_mul ((hα a).trans (pow_le_pow_left₀ (by positivity) (tau_mono hd hda) _))
        ((hβ (d/a)).trans (pow_le_pow_left₀ (by positivity) (tau_mono hd hdb) _))
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_succ']

private theorem row_abs_le {N m k : ℕ} (hm : m ≠ 0) {c : ℕ → ℝ} {cost : ℝ}
    (hcost : 0 ≤ cost)
    (h : ∀ d ∈ Finset.Ioc 0 N, |c d| ≤ cost * (d.divisors.card : ℝ)^k) :
    |rowMass N c m| ≤ cost * (m.divisors.card : ℝ)^(k+1) := by
  unfold rowMass
  let s := (Finset.Ioc 0 N).filter (fun d => d ∣ m)
  have hsub : s ⊆ m.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Finset.mem_filter.mp hd).2, hm⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ d ∈ s, |c d|) ≤ ∑ d ∈ s, cost * (m.divisors.card : ℝ)^k := by
      refine Finset.sum_le_sum fun d hd => (h d (Finset.mem_filter.mp hd).1).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (tau_mono hm (Finset.mem_filter.mp hd).2) _) hcost
    _ ≤ ∑ d ∈ m.divisors, cost * (m.divisors.card : ℝ)^k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, pow_succ']

theorem mass_expansion (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : ℕ) (c : ℕ → ℝ) (cost : ℝ),
      0 ≤ cost → RealBilinearExpansion (Finset.Ioc 0 (A*B)) c A B J cost →
      ∀ m ∈ Finset.Icc 1 (edge n), |rowMass (A*B) c m| ≤ cost * X n ^ ε := by
  filter_upwards [divisor_power_uniform (2*J+1+1) (by omega) ε hε] with n hτ
  intro A B c cost hcost hbox m hm
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  refine (row_abs_le hm0 hcost ?_).trans (mul_le_mul_of_nonneg_left (hτ m hm) hcost)
  obtain ⟨N, w, α, β, hw, hab, _, hc⟩ := hbox
  intro d hd
  have hd0 := (Finset.mem_Ioc.mp hd).1.ne'
  rw [hc d hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |w i| * (d.divisors.card : ℝ)^(2*J+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (convolution_abs_le hd0 (fun a => (hab i a).1) (fun b => (hab i b).2)) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw (by positivity)

theorem mass_product (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : ArithmeticFunction ℝ,
      (∀ m, |f m| ≤ (m.divisors.card : ℝ)^J) →
      (∀ m, |g m| ≤ (m.divisors.card : ℝ)^J) →
      ∀ m ∈ Finset.Icc 1 (edge n), |rowMass (edge n) (⇑(f*g)) m| ≤ 1 * X n ^ ε := by
  filter_upwards [divisor_power_uniform (2*J+1+1) (by omega) ε hε] with n hτ
  intro f g hf hg m hm
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  refine (row_abs_le hm0 zero_le_one ?_).trans (mul_le_mul_of_nonneg_left (hτ m hm) zero_le_one)
  intro d hd
  have hd0 := (Finset.mem_Ioc.mp hd).1.ne'
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), one_mul]
  exact convolution_abs_le hd0 hf hg

end

end LegendreFloor

end PowerUniformPart

section SharpTransferPart

open Finset Filter IwaniecLaborde

namespace LegendreFloor

theorem sharp_transfer {δ σ C : ℝ} (hδ : 0 < δ) (hσ0 : 0 < σ) (hσ : σ < 1/100)
    (hC : 0 < C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (c : ℕ → ℝ) (cost : ℝ),
      0 ≤ cost →
      (∀ m ∈ Icc 1 (edge n), |rowMass N c m| ≤ cost * X n ^ (σ / 2)) →
      (∀ x : ℝ, X n ≤ x → x ≤ edge n →
        let y := X n ^ ((1:ℝ)/2 - σ)
        |∑ d ∈ Ioc 0 N, c d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
          C * cost * y * x ^ (-δ)) →
      |∑ d ∈ Ioc 0 N, c d * sharpRem n d| ≤ cost * n * X n ^ (-γ) := by
  obtain ⟨γ,hγ,hsave⟩ := sharp_savings hδ hσ0 hC
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hsave, X_tendsto.eventually_ge_atTop 1] with n hsave' hX
  intro N c cost hcost hrow hsmooth
  let y := X n ^ ((1:ℝ)/2 - σ)
  have hX0 : 0 < X n := by linarith
  have hy : 1 ≤ y := Real.one_le_rpow hX (by linarith)
  have hy0 : 0 < y := by linarith
  have h := integrated_sharp hr hy (by positivity) c hrow
    (B := C * cost * y * X n ^ (-δ))
    (fun x hxl hxu => (hsmooth x hxl hxu).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX0 hxl (by linarith))
        (by positivity)))
  apply le_of_mul_le_mul_left _ (half_pos hy0)
  refine h.trans ?_
  calc
    _ = (y / 2 * cost) *
        (4 * C * n * X n ^ (-δ) + 8 * y * X n ^ (σ/2)) := by ring
    _ ≤ (y / 2 * cost) * ((n : ℝ) * X n ^ (-γ)) :=
      mul_le_mul_of_nonneg_left hsave' (by positivity)
    _ = _ := by ring

end LegendreFloor

end SharpTransferPart
