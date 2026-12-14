import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MeanWindow
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MeanBound

open Filter Finset
namespace BilateralAnchor

theorem strong_corr_growth (k : ℕ) :
    ∀ᶠ U : ℕ in atTop, (Real.log U)^k ≤ Real.exp (corrCost (U^10)) ∧
      100 ≤ corrCost (U^10) := by
  have ht : Tendsto (fun U : ℕ => Real.log U) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop
    ((k:ℝ)+100)] with U hU hk
  let X := Real.log (Real.log U)
  let Y := 1 + 6 * Real.log (Real.log (U^10:ℕ))
  change (k:ℝ)+100 ≤ X at hk
  have hx : 100 ≤ X := by linarith
  have hxy : X ≤ Y := by
    have hp : Real.log U ≤ Real.log (U^10:ℕ) := by
      rw [Nat.cast_pow,Real.log_pow]
      push_cast
      linarith
    have h := Real.log_le_log (by linarith : 0 < Real.log U) hp
    unfold Y
    change X ≤ _ at h
    linarith
  have hc : X^2 ≤ corrCost (U^10) := by
    have hy : 1 ≤ Y := by linarith
    have hs : 1 ≤ (10:ℝ)^60 * Y^5 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ hy)
    have he : corrCost (U^10) = 10^110 * ((10:ℝ)^60 * Y^5)^10 := by
      simp only [corrCost, inverseCost, linearCost, one_div, inv_inv, Real.log_pow, Nat.cast_ofNat, Y]
    rw [he]
    calc
      _ ≤ Y^2 := pow_le_pow_left₀ (by linarith) hxy _
      _ ≤ Y^5 := pow_le_pow_right₀ hy (by decide)
      _ ≤ (10:ℝ)^60 * Y^5 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ ((10:ℝ)^60 * Y^5)^10 := le_self_pow₀ hs (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨?_, (by nlinarith only [hx] : 100 ≤ X^2).trans hc⟩
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow,Real.log_exp]
  change (k:ℝ) * X ≤ _
  exact (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ X)
    (by linarith : 0 ≤ X)).trans ((sq X).symm.le.trans hc)

end BilateralAnchor

open Filter Finset MrtTt2018

namespace BilateralAnchor

private theorem character_sum_band {U L : ℕ} [NeZero L]
    (hL : 2*U < L) (g : ℕ → ℝ) (r : ZMod L) :
    ZMod.dft (fun z => (onBand U L g z : ℂ)) r =
      ∑ n ∈ Ioc U (2*U), (g n : ℂ) * eR (((-r * (n : ZMod L)).val : ℝ) / L) := by
  let V := (Ioc U (2*U)).image (fun n : ℕ => (n : ZMod L))
  have hval (n : ℕ) (hn : n ∈ Ioc U (2*U)) : (n : ZMod L).val = n :=
    ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hL)
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod L)) ↑(Ioc U (2*U)) := by
    intro u hu t ht he
    exact (hval _ hu).symm.trans ((congrArg ZMod.val he).trans (hval _ ht))
  rw [ZMod.dft_apply, ← sum_subset (subset_univ V) (by
    intro z _ hz
    have he : ¬ (U < z.val ∧ z.val ≤ 2*U) :=
      fun h => hz (mem_image.mpr ⟨z.val, mem_Ioc.mpr h, ZMod.natCast_zmod_val z⟩)
    rw [onBand, ite_eq_right he, Complex.ofReal_zero, smul_zero])]
  unfold V
  rw [sum_image hi]
  refine sum_congr rfl fun n hn => ?_
  rw [onBand, hval n hn, ite_eq_left (mem_Ioc.mp hn), smul_eq_mul, mul_comm,
    show -((n : ZMod L)*r) = -r*n by ring,
    ZMod.stdAddChar_apply, ZMod.toCircle_apply, eR]
  push_cast
  ring_nf

/-- Specialize the phase test to a character of its chosen cyclic group.
The empty frequency set has identically one Bohr cutoff. -/
theorem strong_spectrum (k : ℕ)
    (hc : ∀ᶠ U : ℕ in atTop, (Real.log U)^k ≤ Real.exp (corrCost (U^10)))
    (hbig : ∀ᶠ U : ℕ in atTop, 100 ≤ corrCost (U^10)) :
    ∀ᶠ U : ℕ in atTop, ∃ (L : ℕ) (_ : Fact L.Prime),
      10*U < L ∧ L ≤ 20*U ∧ ∀ r : ZMod L,
        let g := fun n => w n - roughWeight (expCut (U^10)) n
        (Real.log U)^k * ‖ZMod.dft (fun z => (onBand U L g z : ℂ)) r‖ ≤ (U : ℝ) := by
  have ht : Tendsto (fun U : ℕ => U^10) atTop atTop :=
    tendsto_atTop_mono (fun U => Nat.le_self_pow (by decide : 10 ≠ 0) U) tendsto_id
  filter_upwards [ht.eventually phase_test, hc, hbig] with U hp hcost hb
  obtain ⟨L, hL, hlo, hhi, htest⟩ := hp
  rw [height_pow_ten] at hlo hhi htest
  refine ⟨L, hL, hlo, hhi, fun r => ?_⟩
  let φ := fun z : ZMod L => ((-r*z).val : ℝ) / L
  have hq : IsLocQuad ∅ (1/128) φ := by
    have hz : IsLocQuad (∅ : Finset (ZMod L)) (1/128) (fun _ => 0) := by
      intro x i j l _
      simp [cubeDiff3, eR_zero]
    simpa only [zero_add, add_zero] using locQuad_add_eP hz (-r) 0
  have hρ : Real.exp (-corrCost (U^10)) ≤ 1 / 128 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (128:ℝ) = 2^7 := by norm_num
      _ ≤ (Real.exp 1)^7 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
      _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num; linarith)
  have ht' := htest ∅ (1/128) φ 0 (by simp; linarith) hρ le_rfl hq
  have hbohr (z : ZMod L) :
      bohrCutoff ∅ (1/128) (1 / (200 * (((∅ : Finset (ZMod L)).card : ℝ) + 1))) z = 1 :=
    bohrCutoff_eq_one_of_mem ∅ (by positivity) (by simp [mem_bohrSet])
  simp only [sub_zero, hbohr, Complex.ofReal_one, mul_one] at ht'
  dsimp only
  rw [character_sum_band (by omega)]
  calc
    _ ≤ Real.exp (corrCost (U^10)) * ((U : ℝ) * Real.exp (-corrCost (U^10))) :=
      mul_le_mul hcost ht'.le (norm_nonneg _) (Real.exp_pos _).le
    _ = (U : ℝ) := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

private theorem strong_band (k : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∃ (L : ℕ) (_ : Fact L.Prime),
      10*U < L ∧ L ≤ 20*U ∧ ∀ r : ZMod L,
        (Real.log U)^(k+2) * ‖ZMod.dft (meanVec U L) r‖ ≤ (U : ℝ) := by
  have hg := strong_corr_growth (k+4)
  have ht : Tendsto (fun U : ℕ => Real.log U) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [strong_spectrum (k+4) (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2),
    ht.eventually_ge_atTop 8, eventually_ge_atTop 100] with U h hx hu
  obtain ⟨L, hprime, hl, hl',hs⟩ := h
  refine ⟨L,hprime,hl,hl',fun r => ?_⟩
  let g := fun n => w n - roughWeight (expCut (U^10)) n
  let f := fun z => (onBand U L g z : ℂ)
  obtain ⟨s, _, hs'⟩ := exists_max_image (univ : Finset (ZMod L))
    (fun s => ‖ZMod.dft f s‖) univ_nonempty
  have hI : meanVec U L =
      (fun z => f z * MrtTt2018.intervalInd L (U+U/3+1) (2*U) z) := by
    funext z
    simp only [meanVec, meanBand, f, onBand, MrtTt2018.intervalInd, mem_Ioc]
    split_ifs <;> first | omega | simp [g]
  have hlog : Real.log L ≤ 2 * Real.log U := by
    have hlt : (L : ℝ) ≤ (U : ℝ)^2 := by
      exact_mod_cast (show L ≤ U^2 from hl'.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)))
    exact (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos L)) hlt).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hx' := Real.log_natCast_nonneg U
  have hcost : 4 * Real.log L ≤ (Real.log U)^2 := by nlinarith
  rw [hI]
  calc
    _ ≤ (Real.log U)^(k+2) * (4 * Real.log L * ‖ZMod.dft f s‖) :=
      mul_le_mul_of_nonneg_left
        (mean_interval (by omega) f r _ _ _ (norm_nonneg _) (fun t => hs' t (mem_univ _))) (by positivity)
    _ ≤ (Real.log U)^(k+2) * ((Real.log U)^2 * ‖ZMod.dft f s‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)) (by positivity)
    _ = (Real.log U)^(k+4) * ‖ZMod.dft f s‖ := by rw [← mul_assoc, ← pow_add]
    _ ≤ _ := hs s

theorem strong_second (k : ℕ) : ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
    (Real.log U)^k * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤
      10^20 * (U : ℝ)^12 := by
  have ht : Tendsto (fun U : ℕ => Real.log U) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [strong_band k, eventually_ge_atTop 26, ht.eventually_ge_atTop 1] with U hs hu hx
  intro v hv
  obtain ⟨L,hp,hl,hl',hs⟩ := hs
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset (ZMod L))
    (fun r => ‖ZMod.dft (meanVec U L) r‖) univ_nonempty
  let M := ‖ZMod.dft (meanVec U L) r‖
  have hM : (Real.log U)^(k+16) * M^8 ≤ (U : ℝ)^8 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hs r) 8)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by omega)) (by positivity)
  have h₁ := meanError_energy hl v M (fun s => hr s (mem_univ _))
  have h₂ := meanPair_bound hu hl' hv
  calc
    _ ≤ (Real.log U)^k * (M^2 * (320 * (U : ℝ) * (Real.log U)^4))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
        (h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) 4) (by positivity)
    _ = 320^4 * (U : ℝ)^4 * ((Real.log U)^(k+16) * M^8) := by rw [pow_add]; ring
    _ ≤ 320^4 * (U : ℝ)^4 * (U : ℝ)^8 :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 320^4 * (U : ℝ)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

private lemma strong_average_step {U v k : ℕ} (hU : 1 ≤ U)
    (hs : (Real.log U)^(8*k) * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤
      10^20 * (U : ℝ)^12) :
    (Real.log U)^k * (∑ N ∈ Icc (3*U) (4*U), |meanError U v N|) ≤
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
  have hx := pow_nonneg (Real.log_natCast_nonneg U) (8*k)
  have hp : ((Real.log U)^k)^8 = (Real.log U)^(8*k) := by
    rw [← pow_mul, Nat.mul_comm k 8]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  rw [mul_pow, hp]
  calc
    _ = (Real.log U)^(8*k) * (A^2)^4 := by rw [← pow_mul]
    _ ≤ (Real.log U)^(8*k) * (2 * (U : ℝ) * B)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg A) hcs 4) hx
    _ = (2 * (U : ℝ))^4 * ((Real.log U)^(8*k) * B^4) := by ring
    _ ≤ (2 * (U : ℝ))^4 * (10^20 * (U : ℝ)^12) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

theorem strong_average (hsecond : ∀ k : ℕ, ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
      (Real.log U)^k * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤ 10^20 * (U : ℝ)^12)
    (k : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ V : ℕ, V ≤ U →
      (Real.log U)^k *
        (∑ N ∈ Icc (3*U) (4*U), ∑ v ∈ Ioc 0 V, w v * |meanError U v N|) ≤
      10^6 * (U : ℝ)^2 * V := by
  filter_upwards [hsecond (8*k), eventually_ge_atTop 1] with U hs hU
  intro V hV
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ v ∈ Ioc 0 V, w v * (250000 * (U : ℝ)^2) := by
      refine sum_le_sum fun v hv => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (strong_average_step hU (hs v ((mem_Ioc.mp hv).2.trans hV))) (w_nonneg _)
    _ ≤ (4 * (V : ℝ)) * (250000 * (U : ℝ)^2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_w_upper V) (by positivity)
    _ = _ := by ring

/-- Count all even integers violating the target on the full block,
using a common height envelope for the convolution errors. -/
theorem strong_rare {C : ℝ} (hc : 0 < C) (hms : WindowMS C)
    (hsecond : ∀ k : ℕ, ∀ᶠ U : ℕ in atTop, ∀ v : ℕ, v ≤ U →
      (Real.log U)^k * (∑ N ∈ Icc (3*U) (4*U), (meanError U v N)^2)^4 ≤ 10^20 * (U : ℝ)^12)
    (k : ℕ) :
    ∀ᶠ U : ℕ in atTop,
      (Real.log U)^k * (meanExceptions U).card ≤
        (10^7 / meanDelta) * (U:ℝ) := by
  filter_upwards [mean_main hc hms, mean_heights, strong_average hsecond k,
    eventually_ge_atTop 1] with U hm hh hv hu
  obtain ⟨hh,hsize,hfour,hmono⟩ := hh
  let V := 2 * H (4*U)
  let E := fun N => ∑ v ∈ Ioc 0 V, w v * |meanError U v N|
  let A := (Real.log U)^k
  have ha : 0 ≤ A := pow_nonneg (Real.log_natCast_nonneg U) _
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

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

/-- Sum the block estimates down to the square-root scale. Above that
scale one extra logarithm pays for the change of logarithmic weights. -/
theorem strong_density (hb : ∀ k : ℕ, ∀ᶠ U : ℕ in atTop,
    (Real.log U)^k * (meanExceptions U).card ≤ (10^7 / meanDelta) * (U : ℝ))
    (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (Real.log X)^k * (((Icc 0 X).filter (fun N =>
      Even N ∧ total N < meanDelta / 2 * (N : ℝ) * H N)).card : ℝ) ≤ (X : ℝ) := by
  let B : ℝ := 10^7 / meanDelta
  have htlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hb (k+1)).and
    (htlog.eventually_ge_atTop (4 * (2 : ℝ)^k * B)))
  have htsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop k
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 52 by norm_num)
  filter_upwards [htsq.eventually_ge_atTop ((K : ℝ)+2),
    tendsto_natCast_atTop_atTop.eventually hsmall] with X hx hlog
  have hs : 1 ≤ Real.sqrt (X : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hpow : (Real.log X)^k ≤ (1 : ℝ) / 52 * Real.sqrt X := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) k),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ))] using hlog
  have hpanel (U : ℕ) (hu : Real.sqrt (X : ℝ) ≤ U) :
      (Real.log X)^k * (meanExceptions U).card ≤ (U : ℝ)/4 := by
    have hku : (K : ℝ) ≤ U := by linarith only [hx, hu]
    obtain ⟨hbound, hbig⟩ := hK U (by exact_mod_cast hku)
    have hpos : 0 < Real.log U := Real.log_pos (by
      linarith only [hx, hu, Nat.cast_nonneg (α := ℝ) K])
    have hcomp := Real.log_le_log (by linarith only [hs] : 0 < Real.sqrt (X : ℝ)) hu
    rw [Real.log_sqrt (Nat.cast_nonneg _)] at hcomp
    have hp := pow_le_pow_left₀ (Real.log_natCast_nonneg X)
      (show Real.log X ≤ 2 * Real.log U by linarith only [hcomp]) k
    rw [mul_pow] at hp
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ ((2 : ℝ)^k * Real.log U ^ k) * (meanExceptions U).card * Real.log U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hpos.le
      _ = 2^k * ((Real.log U)^(k+1) * (meanExceptions U).card) := by ring
      _ ≤ 2^k * (B * U) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) U)]
  let E := fun Y : ℕ => (Icc 0 Y).filter fun N =>
    Even N ∧ total N < meanDelta / 2 * (N : ℝ) * H N
  have hbound (Y : ℕ) :
      (Real.log X)^k * (E Y).card ≤ (X : ℝ)/2 + (Y : ℝ)/2 := by
    induction Y using Nat.strong_induction_on with
    | ind Y ih =>
      by_cases hy : (Y : ℝ) ≤ 4 * Real.sqrt X + 21
      · have hcard : (E Y).card ≤ Y+1 := (card_filter_le _ _).trans (by
          rw [Nat.card_Icc]
          omega)
        have hcard' : ((E Y).card : ℝ) ≤ 26 * Real.sqrt X := by
          have h' : ((E Y).card : ℝ) ≤ (Y : ℝ)+1 := by exact_mod_cast hcard
          linarith only [h', hy, hs]
        calc
          _ ≤ (1 / 52 * Real.sqrt X) * (26 * Real.sqrt X) :=
            mul_le_mul hpow hcard' (by positivity) (by positivity)
          _ = (Real.sqrt X)^2 / 2 := by ring
          _ ≤ _ := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            exact le_add_of_nonneg_right (by positivity)
      let U := (Y+3)/4
      have h4 : (Y : ℝ) ≤ 4 * U := by
        exact_mod_cast (show Y ≤ 4*U by unfold U; omega)
      have hu : Real.sqrt (X : ℝ) ≤ U := by linarith only [hy, h4]
      have h21 : 21 ≤ Y := by
        exact_mod_cast (show (21 : ℝ) ≤ Y by linarith only [hy, hs])
      have hlt : 3*U < Y := by unfold U; omega
      have hsize : 7 * (U : ℝ) ≤ 2 * Y := by
        exact_mod_cast (show 7*U ≤ 2*Y by unfold U; omega)
      have hsub : E Y ⊆ E (3*U) ∪ meanExceptions U := by
        intro N hN
        obtain ⟨hNY, hexc⟩ := mem_filter.mp hN
        have hn := (mem_Icc.mp hNY).2
        by_cases hlow : N ≤ 3*U
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hlow⟩, hexc⟩)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by unfold U; omega⟩, hexc⟩)
      have hcard : (E Y).card ≤ (E (3*U)).card + (meanExceptions U).card :=
        (card_le_card hsub).trans (card_union_le _ _)
      have hc : ((E Y).card : ℝ) ≤ ((E (3*U)).card : ℝ) + (meanExceptions U).card :=
        by exact_mod_cast hcard
      have hi := ih (3*U) hlt
      push_cast at hi
      linarith only [hi, hpanel U hu, hsize,
        mul_le_mul_of_nonneg_left hc (pow_nonneg (Real.log_natCast_nonneg X) k)]
  exact (hbound X).trans_eq (by ring)

end BilateralAnchor
