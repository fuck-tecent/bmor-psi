import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MeanWindow
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SignedWing

open Finset Filter

namespace BilateralAnchor
noncomputable section

private def meanConv {L : ℕ} [NeZero L] (a b : ZMod L → ℂ) (z : ZMod L) : ℂ :=
  ∑ y, a y * b (z-y)

private theorem meanConv_dft {L : ℕ} [NeZero L] (a b : ZMod L → ℂ) (r : ZMod L) :
    ZMod.dft (meanConv a b) r = ZMod.dft a r * ZMod.dft b r := by
  rw [ZMod.dft_apply, ZMod.dft_apply, ZMod.dft_apply, Fintype.sum_mul_sum]
  simp only [meanConv, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro z
  change ZMod.stdAddChar (-(z*r)) * (a y * b (z-y)) =
    (ZMod.stdAddChar (-(y*r)) * a y) * (ZMod.stdAddChar (-((z-y)*r)) * b (z-y))
  rw [show -(z * r) = -(y * r) + -((z-y) * r) by ring,
    AddChar.map_add_eq_mul]
  ring

private theorem meanConv_energy {L : ℕ} [NeZero L] (a b : ZMod L → ℂ) (M : ℝ)
    (ha : ∀ r, ‖ZMod.dft a r‖ ≤ M) :
    ∑ z, ‖meanConv a b z‖^2 ≤ M^2 * ∑ z, ‖b z‖^2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)
  rw [mul_left_comm (L : ℝ) (M^2), ← step_dft_energy, ← step_dft_energy, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [meanConv_dft, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha r) 2)
    (sq_nonneg _)

def meanVec (U L : ℕ) [NeZero L] (z : ZMod L) : ℂ :=
  if z.val ∈ meanBand U then ((w z.val - roughWeight (expCut (U^10)) z.val : ℝ) : ℂ)
  else 0

def meanPair (v L : ℕ) [NeZero L] (z : ZMod L) : ℂ :=
  (w (z.val-6*v) : ℂ) * (w (z.val+6*v) : ℂ)

private theorem meanConv_at {U L N : ℕ} [NeZero L] (hl : 10*U < L)
    (hn : N ∈ Icc (3*U) (4*U)) (v : ℕ) :
    meanConv (meanVec U L) (meanPair v L) (N : ZMod L) = (meanError U v N : ℂ) := by
  let V := (meanBand U).image (fun u : ℕ => (u : ZMod L))
  have hval (u : ℕ) (hu : u ∈ meanBand U) : (u : ZMod L).val = u :=
    ZMod.val_natCast_of_lt (by have := (mem_Ioc.mp hu).2; omega)
  have hi : Set.InjOn (fun u : ℕ => (u : ZMod L)) (meanBand U) := by
    intro u hu t ht he
    exact (hval _ hu).symm.trans ((congrArg ZMod.val he).trans (hval _ ht))
  unfold meanConv
  rw [← sum_subset (subset_univ V) (by
    intro z _ hz
    have he : z.val ∉ meanBand U :=
      fun h => hz (mem_image.mpr ⟨z.val, h, ZMod.natCast_zmod_val z⟩)
    rw [meanVec, ite_eq_right he, zero_mul])]
  unfold V meanError
  rw [sum_image hi, Complex.ofReal_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hnl, hnu⟩ := mem_Icc.mp hn
  have hu' := (mem_Ioc.mp hu).2
  have hsub : ((N : ZMod L) - u).val = N-u := by
    rw [← Nat.cast_sub (by omega)]
    exact ZMod.val_natCast_of_lt (by omega)
  simp only [meanVec, meanPair, hval u hu, ite_eq_left hu, hsub,
    Complex.ofReal_mul, mul_assoc]

theorem meanError_energy {U L : ℕ} [NeZero L] (hl : 10*U < L) (v : ℕ)
    (M : ℝ) (ha : ∀ r, ‖ZMod.dft (meanVec U L) r‖ ≤ M) :
    ∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2 ≤ M^2 * ∑ z, ‖meanPair v L z‖^2 := by
  let V := (Icc (3*U) (4*U)).image (fun N : ℕ => (N : ZMod L))
  have hval (N : ℕ) (hn : N ∈ Icc (3*U) (4*U)) : (N : ZMod L).val = N :=
    ZMod.val_natCast_of_lt (by have := (mem_Icc.mp hn).2; omega)
  have hi : Set.InjOn (fun N : ℕ => (N : ZMod L)) ↑(Icc (3*U) (4*U)) := by
    intro N hn t ht he
    exact (hval _ hn).symm.trans ((congrArg ZMod.val he).trans (hval _ ht))
  refine le_trans ?_ (meanConv_energy _ _ M ha)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ => sq_nonneg _))
  unfold V
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl fun N hn => ?_
  rw [meanConv_at hl hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem meanPair_bound {U L : ℕ} [NeZero L] (hu : 26 ≤ U)
    (hl : L ≤ 20*U) {v : ℕ} (hv : v ≤ U) :
    ∑ z, ‖meanPair v L z‖^2 ≤ 320 * (U : ℝ) * (Real.log U)^4 := by
  have hx := Real.log_natCast_nonneg U
  have hw (n : ℕ) (hn : n ≤ 26*U) : ‖(w n : ℂ)‖ ≤ 2 * Real.log U := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg n)]
    unfold w
    split
    next hp =>
      have h : (n : ℝ) ≤ (U : ℝ)^2 := by
        exact_mod_cast (show n ≤ U^2 from hn.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hu))
      exact (Real.log_le_log (Nat.cast_pos.mpr hp.pos) h).trans_eq (by rw [Real.log_pow]; norm_num)
    next => positivity
  calc
    _ ≤ ∑ _z : ZMod L, ((2*Real.log U)*(2*Real.log U))^2 := by
      refine sum_le_sum fun z _ => ?_
      have hz := ZMod.val_lt z
      rw [meanPair, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hw _ (by omega)) (hw _ (by omega))
        (norm_nonneg _) (by positivity)) 2
    _ = (L : ℝ) * ((2*Real.log U)*(2*Real.log U))^2 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ (20 * (U : ℝ)) * ((2*Real.log U)*(2*Real.log U))^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (sq_nonneg _)
    _ = _ := by ring

/-- Parseval for the cyclic convolution, restricted to the required integer
outputs. The height depends only on the scale, so the second moment is
uniform in the shift. -/
theorem mean_second : ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
    Real.log U * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤
      10^20 * (U : ℝ)^12 := by
  filter_upwards [mean_spectrum_cut, eventually_ge_atTop 26] with U hs hu
  intro v hv
  obtain ⟨L,hp,hl,hl'⟩ := Nat.exists_prime_lt_and_le_two_mul (10*U) (by omega)
  let : Fact L.Prime := ⟨hp⟩
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset (ZMod L))
    (fun r => ‖ZMod.dft (meanVec U L) r‖) univ_nonempty
  let M := ‖ZMod.dft (meanVec U L) r‖
  have hM : (Real.log U)^17 * M^8 ≤ (U : ℝ)^8 := hs L hl (by omega) r (U/3) 0
  have h₁ := meanError_energy hl v M (fun s => hr s (mem_univ _))
  have h₂ := meanPair_bound hu (by omega : L ≤ 20*U) hv
  have hx := Real.log_natCast_nonneg U
  calc
    _ ≤ Real.log U * (M^2 * (320 * (U : ℝ) * (Real.log U)^4))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
        (h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) 4) hx
    _ = 320^4 * (U : ℝ)^4 * ((Real.log U)^17 * M^8) := by ring
    _ ≤ 320^4 * (U : ℝ)^4 * (U : ℝ)^8 :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 320^4 * (U : ℝ)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

theorem mean_change (U N : ℕ) (hN : 3*U ≤ N) (hu : N ≤ 4*U) :
    boxSum N w (fun u => if u ∈ meanBand U then roughWeight (expCut (U^10)) u else 0) w w ≤
      total N + ∑ v ∈ Ioc 0 (2*H N), w v * |meanError U v N| := by
  have hsub : meanBand U ⊆ rows N := by
    intro u hu'
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hu'
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  let a := fun u => if u ∈ meanBand U then roughWeight (expCut (U^10)) u else 0
  let V := Ioc (H N) (2*H N)
  have hbound : boxSum N w a w w + (∑ v ∈ V, w v * meanError U v N) ≤ total N := by
    calc
      _ = ∑ u ∈ meanBand U, ∑ v ∈ V, w u * w v * w (N-u-6*v) * w (N-u+6*v) := by
        unfold boxSum meanError
        rw [← sum_subset hsub (fun u _ h => by simp [a, h])]
        simp_rw [mul_sum]
        rw [sum_comm (s := V), ← sum_add_distrib]
        refine sum_congr rfl fun u hu' => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [show a u = roughWeight (expCut (U^10)) u from ite_eq_left hu']
        ring
      _ ≤ total N := by
        rw [total_eq]
        exact sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
          sum_nonneg fun v _ => mul_nonneg (mul_nonneg
            (mul_nonneg (w_nonneg u) (w_nonneg v)) (w_nonneg _)) (w_nonneg _)
  have herr : -(∑ v ∈ V, w v * meanError U v N) ≤
      ∑ v ∈ Ioc 0 (2*H N), w v * |meanError U v N| := by
    rw [← sum_neg_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show V ⊆ Ioc 0 (2*H N) from Ioc_subset_Ioc_left (Nat.zero_le _))
      (fun v _ _ => mul_nonneg (w_nonneg _) (abs_nonneg _)))
    refine sum_le_sum fun v _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (w_nonneg v)
  exact (le_sub_iff_add_le.mpr hbound).trans (by
    rw [sub_eq_add_neg]
    exact add_le_add_right herr _)

private theorem mean_H_mono : Monotone H := by
  intro x y h
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)

theorem mean_heights :
    ∀ᶠ U : ℕ in atTop, 1 ≤ H (3*U) ∧ 2 * H (4*U) ≤ U ∧ H (4*U) ≤ 4 * H (3*U) ∧
      ∀ N : ℕ, 3*U ≤ N → N ≤ 4*U → H (3*U) ≤ H N ∧ H N ≤ H (4*U) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp eventually_height
  filter_upwards [eventually_ge_atTop M] with U hu
  have h3 := (hM (3*U) (by omega)).2.2
  have h4 := (hM (4*U) (by omega)).1
  refine ⟨h3, by omega, ?_, fun N hlo hhi => ⟨mean_H_mono hlo, mean_H_mono hhi⟩⟩
  have h3' : (1 : ℝ) ≤ H (3*U) := by exact_mod_cast h3
  have hr : (H (4*U) : ℝ) ≤ 4 * H (3*U) := by
    calc
      _ ≤ ((4*U : ℕ) : ℝ) ^ (1/10 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (2 * ((3*U : ℕ) : ℝ)) ^ (1/10 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 4*U ≤ 2*(3*U))) (by norm_num)
      _ ≤ 2 * ((3*U : ℕ) : ℝ) ^ (1/10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (by positivity)
      _ ≤ _ := by
        have hf : ((3*U : ℕ) : ℝ) ^ (1/10 : ℝ) < (H (3*U) : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith only [h3', hf]
  exact_mod_cast hr

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

private lemma mean_average_step {U v : ℕ} (hU : 1 ≤ U)
    (hs : Real.log U * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤
      10^20 * (U : ℝ)^12) :
    (Real.log U)^(1/8 : ℝ) * (∑ N ∈ Icc (3*U) (4*U), |meanError U v N|) ≤
      250000 * (U : ℝ)^2 := by
  let S := Icc (3*U) (4*U)
  let A := ∑ N ∈ S, |meanError U v N|
  let B := ∑ N ∈ S, (meanError U v N)^2
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (S.card : ℝ) ≤ 2 * (U : ℝ) := by
    exact_mod_cast (show S.card ≤ 2*U by unfold S; rw [Nat.card_Icc]; omega)
  have hcs : A^2 ≤ (2 * (U : ℝ)) * B := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun N => |meanError U v N|)
    simp only [sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc hb)
  have hx := Real.log_natCast_nonneg U
  have hp : ((Real.log U)^(1/8 : ℝ))^8 = Real.log U := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  rw [mul_pow, hp]
  calc
    _ = Real.log U * (A^2)^4 := by rw [← pow_mul]
    _ ≤ Real.log U * (2 * (U : ℝ) * B)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg A) hcs 4) hx
    _ = (2 * (U : ℝ))^4 * (Real.log U * B^4) := by ring
    _ ≤ (2 * (U : ℝ))^4 * (10^20 * (U : ℝ)^12) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

theorem mean_average_pow (hsecond : ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
    Real.log U * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤ 10^20 * (U : ℝ)^12) :
    ∀ᶠ U : ℕ in atTop, ∀ V : ℕ, V ≤ U →
      (Real.log U)^(1/8 : ℝ) *
        (∑ N ∈ Icc (3*U) (4*U), ∑ v ∈ Ioc 0 V, w v * |meanError U v N|) ≤
      10^6 * (U : ℝ)^2 * V := by
  filter_upwards [hsecond, eventually_ge_atTop 1] with U hs hU
  intro V hV
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ v ∈ Ioc 0 V, w v * (250000 * (U : ℝ)^2) := by
      refine sum_le_sum fun v hv => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mean_average_step hU (hs v ((mem_Ioc.mp hv).2.trans hV))) (w_nonneg _)
    _ ≤ (4 * (V : ℝ)) * (250000 * (U : ℝ)^2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_w_upper V) (by positivity)
    _ = _ := by ring

theorem mean_average (hsecond : ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
    Real.log U * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤ 10^20 * (U : ℝ)^12)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℕ in atTop, ∀ V : ℕ, V ≤ U →
      (∑ N ∈ Icc (3*U) (4*U), ∑ v ∈ Ioc 0 V, w v * |meanError U v N|) ≤
      ε * (U : ℝ)^2 * V := by
  have ht : Tendsto (fun U : ℕ => (Real.log U)^(1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [mean_average_pow hsecond, ht.eventually_ge_atTop (10^6 / ε)] with U hs hU
  intro V hV
  have hx : 0 < (Real.log U)^(1/8 : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 10^6 / ε) hU
  apply le_of_mul_le_mul_left _ hx
  refine (hs V hV).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hU) (sq_nonneg _)) (Nat.cast_nonneg _)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def meanExceptions (U : ℕ) :=
  (Icc (3*U) (4*U)).filter fun N =>
    Even N ∧ total N < meanDelta / 2 * (N:ℝ) * H N

/-- Count all even integers violating the target on the full block,
using a common height envelope for the convolution errors. -/
theorem mean_rare {C : ℝ} (hc : 0 < C) (hms : WindowMS C) :
    ∀ᶠ U : ℕ in atTop,
      (Real.log U)^(1/8:ℝ) * (meanExceptions U).card ≤
        (10^7 / meanDelta) * (U:ℝ) := by
  filter_upwards [mean_main hc hms, mean_heights, mean_average_pow mean_second,
    eventually_ge_atTop 1] with U hm hh hv hu
  obtain ⟨hh,hsize,hfour,hmono⟩ := hh
  let V := 2 * H (4*U)
  let E := fun N => ∑ v ∈ Ioc 0 V, w v * |meanError U v N|
  let A := (Real.log U)^(1/8:ℝ)
  have ha : 0 ≤ A := Real.rpow_nonneg (Real.log_natCast_nonneg U) _
  have hd := meanDelta_pos
  have h0 : 0 < (U:ℝ) * H (3*U) := by positivity
  have he (N : ℕ) : 0 ≤ E N :=
    sum_nonneg fun v _ => mul_nonneg (w_nonneg v) (abs_nonneg _)
  have hb (N : ℕ) (hbad : N ∈ meanExceptions U) :
      meanDelta * ((U:ℝ) * H (3*U)) ≤ E N := by
    obtain ⟨hN, hEven, hsmall⟩ := mem_filter.mp hbad
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hN
    obtain ⟨hlh,huh⟩ := hmono N hl hu'
    have hl' : 3 * (U:ℝ) ≤ N := by exact_mod_cast hl
    have hscale := mul_le_mul_of_nonneg_left (mul_le_mul hl'
      (Nat.cast_le.mpr hlh) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd.le
    have hcompare := (hm N hl hu' hEven).trans (mean_change U N hl hu')
    have hm' : (∑ v ∈ Ioc 0 (2*H N), w v * |meanError U v N|) ≤ E N :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.mul_le_mul_left 2 huh))
        (fun v _ _ => mul_nonneg (w_nonneg v) (abs_nonneg _))
    linarith only [hsmall,hscale,hcompare,hm',mul_pos hd h0]
  have hsum : (meanExceptions U).card * (meanDelta * ((U:ℝ)*H (3*U))) ≤
      ∑ N ∈ Icc (3*U) (4*U), E N := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hb).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun N _ _ => he N))
  have hV : (V:ℝ) ≤ 8 * (H (3*U):ℝ) := by
    exact_mod_cast (show V ≤ 8 * H (3*U) by unfold V; omega)
  apply le_of_mul_le_mul_right _ (mul_pos hd h0)
  change A * (meanExceptions U).card * _ ≤ _
  calc
    _ = A * ((meanExceptions U).card * (meanDelta * ((U:ℝ)*H (3*U)))) := by ring
    _ ≤ 10^6 * (U:ℝ)^2 * V := (mul_le_mul_of_nonneg_left hsum ha).trans (hv V hsize)
    _ ≤ 10^6 * (U:ℝ)^2 * (8 * (H (3*U):ℝ)) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ (10^7 / meanDelta) * (U:ℝ) * (meanDelta * ((U:ℝ)*H (3*U))) := by
      field_simp
      norm_num

theorem mean_few {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ U : ℕ in atTop, ((meanExceptions U).card : ℝ) ≤ ε * U := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hd := meanDelta_pos
  filter_upwards [mean_rare hc hms, ht.eventually_ge_atTop (10^7 / meanDelta / ε)]
    with U h hu
  change 10^7 / meanDelta / ε ≤ (Real.log U)^(1/8:ℝ) at hu
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) hu)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hu) (Nat.cast_nonneg _))

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

/-- Cover each initial segment by a shorter initial segment and one block
of the form [3U, 4U]. Rounding the block size up is harmless for X ≥ 21. -/
theorem mean_density {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (((Icc 0 X).filter (fun N =>
      Even N ∧ total N < meanDelta / 2 * (N : ℝ) * H N)).card : ℝ) ≤ ε * X := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (mean_few hc hms (ε / 4) (by positivity))
  let M := 4*K + 21
  let E := fun X : ℕ => (Icc 0 X).filter fun N =>
    Even N ∧ total N < meanDelta / 2 * (N : ℝ) * H N
  have hbound (X : ℕ) : ((E X).card : ℝ) ≤ M + ε / 2 * X := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hx : X < M
      · have hcard : (E X).card ≤ M := (card_filter_le _ _).trans (by
          rw [Nat.card_Icc]
          omega)
        exact (Nat.cast_le.mpr hcard).trans (le_add_of_nonneg_right (by positivity))
      let U := (X+3)/4
      have hU : K ≤ U := by unfold U; unfold M at hx; omega
      have hlt : 3*U < X := by unfold U; unfold M at hx; omega
      have hsize : 7 * (U : ℝ) ≤ 2 * X := by
        exact_mod_cast (show 7*U ≤ 2*X by unfold U; unfold M at hx; omega)
      have hsub : E X ⊆ E (3*U) ∪ meanExceptions U := by
        intro N hN
        obtain ⟨hNX, hexc⟩ := mem_filter.mp hN
        have hn := (mem_Icc.mp hNX).2
        by_cases hlow : N ≤ 3*U
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hlow⟩, hexc⟩)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by unfold U; omega⟩, hexc⟩)
      have hcard : (E X).card ≤ (E (3*U)).card + (meanExceptions U).card :=
        (card_le_card hsub).trans (card_union_le _ _)
      have hi := ih (3*U) hlt
      push_cast at hi
      calc
        _ ≤ ((E (3*U)).card : ℝ) + (meanExceptions U).card := by exact_mod_cast hcard
        _ ≤ _ := by linarith only [hi, hK U hU, mul_le_mul_of_nonneg_left hsize he.le]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((M : ℝ) / (ε / 2))] with X hX
  exact (hbound X).trans (by
    linarith only [(div_le_iff₀' (by positivity : 0 < ε / 2)).mp hX])

end BilateralAnchor
