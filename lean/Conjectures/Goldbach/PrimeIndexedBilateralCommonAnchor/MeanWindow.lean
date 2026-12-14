import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SignedWing
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.AtomCubes
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MixedSieve

open Finset

namespace BilateralAnchor

def meanBand (U : ℕ) := Ioc (U + U/3) (2*U)

noncomputable def meanError (U v N : ℕ) : ℝ :=
  ∑ u ∈ meanBand U, (w u - roughWeight (expCut (U^10)) u) *
    w (N-u-6*v) * w (N-u+6*v)

end BilateralAnchor

open Finset
namespace BilateralAnchor

theorem sum_w_upper (M : ℕ) : ∑ n ∈ Ioc 0 M, w n ≤ 4 * (M:ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
  rw [Chebyshev.theta, Nat.floor_natCast, sum_filter] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

private theorem mean_abel (M : ℕ) :
    ∑ p ∈ Ioc 0 M, w p / (p:ℝ) ≤
      (∑ p ∈ Ioc 0 M, w p) / ((M:ℝ)+1) + 4 * ∑ i ∈ Icc 1 M, (i:ℝ)⁻¹ := by
  induction M with
  | zero => rw [Ioc_self, Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1)]; simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _),
      sum_Icc_succ_top (show 1 ≤ M+1 by omega)]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    have h := sum_w_upper (M+1)
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_add,Nat.cast_one] at h
    field_simp
    nlinarith

theorem mean_log_sum {M : ℕ} (hM : 1 ≤ Real.log M) :
    ∑ p ∈ primesTo M, Real.log p / (p:ℝ) ≤ 12 * Real.log M := by
  have h₀ : (∑ p ∈ primesTo M, Real.log p / (p:ℝ)) =
      ∑ p ∈ Ioc 0 M, w p / (p:ℝ) := by
    have eq : primesTo M = (Ioc 0 M).filter Nat.Prime := by
      ext p; simp only [primesTo, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h,l⟩,q⟩; exact ⟨⟨by omega,l⟩,q⟩
      · rintro ⟨⟨_,l⟩,q⟩; exact ⟨⟨q.two_le,l⟩,q⟩
    rw [eq, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.Prime <;> simp [w,h]
  have hh : (∑ i ∈ Icc 1 M, (i:ℝ)⁻¹) ≤ 1 + Real.log M := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log M
  have h : (∑ p ∈ Ioc 0 M, w p) / ((M:ℝ)+1) ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr ((sum_w_upper M).trans (by linarith))
  exact h₀.le.trans ((mean_abel M).trans (by linarith))

theorem weight_ratio {R M : ℕ} (hR : 3 ≤ R) (h : R ≤ M)
    (hL : 1 ≤ Real.log M) (hs : Real.log M ≤ 10 * Real.log R) :
    scaleM M ≤ Real.exp 240 * scaleM R := by
  let P := primesTo M \ primesTo R
  have hsub : primesTo R ⊆ primesTo M := filter_subset_filter _ (Icc_subset_Icc_right h)
  have hr : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  let f := fun p : ℕ => (p:ℝ)/(p-1:ℝ)
  have hlog : Real.log R * (∑ p ∈ P, Real.log (f p)) ≤
      2 * ∑ p ∈ primesTo M, Real.log p / (p:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (show P ⊆ primesTo M from sdiff_subset)
        (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp h₁
    have hpR : R ≤ p := by
      by_contra! hc
      exact h₂ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hc.le⟩,hp'⟩)
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hp0 : 0 < (p:ℝ) := by linarith
    have hb : Real.log (f p) ≤ 2/(p:ℝ) := by
      refine (Real.log_le_sub_one_of_pos (by unfold f; positivity)).trans ?_
      unfold f
      field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left hb hr.le).trans ?_
    exact (mul_le_mul_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (show 0 < R by omega)) (Nat.cast_le.mpr hpR))
      (show 0 ≤ 2/(p:ℝ) by positivity)).trans_eq (by ring)
  have hcost : ∑ p ∈ P, Real.log (f p) ≤ 240 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hlog, mean_log_sum hL, hs]
  have hprod : ∏ p ∈ P, f p ≤ Real.exp 240 := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hcost)
    rw [Real.exp_sum]
    refine le_of_eq (prod_congr rfl fun p hp => Eq.symm (Real.exp_log ?_))
    have hp' := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hpos : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
    unfold f
    exact div_pos (by linarith) (by linarith)
  rw [show scaleM M = (∏ p ∈ P, f p) * scaleM R from (prod_sdiff hsub).symm]
  exact mul_le_mul_of_nonneg_right hprod (zero_le_one.trans (scaleM_bound R hR).1)

end BilateralAnchor

open Finset Filter
open scoped ComplexConjugate

namespace BilateralAnchor

private theorem mean_corr {L : ℕ} [NeZero L] (f : ZMod L → ℝ) (r : ZMod L) :
    (↑(‖ZMod.dft (fun z => (f z : ℂ)) r‖^2) : ℂ) =
      ZMod.dft (fun h => ((∑ x, derivStep f h x : ℝ) : ℂ)) r := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
    ZMod.dft_apply, ZMod.dft_apply, map_sum, sum_mul]
  simp only [smul_eq_mul, Complex.ofReal_sum, mul_sum]
  rw [sum_comm (f := fun h x => ZMod.stdAddChar (-(h * r)) * (derivStep f h x : ℂ))]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)
    (fun y => conj (ZMod.stdAddChar (-(x * r)) * (f x : ℂ)) *
      (ZMod.stdAddChar (-(y * r)) * (f y : ℂ)))]
  refine sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    derivStep, Complex.ofReal_mul]
  have hchar : ZMod.stdAddChar (- -(x*r)) * ZMod.stdAddChar (-((x+h)*r)) =
      ZMod.stdAddChar (-(h*r)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← hchar]
  ring

private theorem mean_fourth {L : ℕ} [NeZero L] (f : ZMod L → ℝ) (r : ZMod L) :
    ‖ZMod.dft (fun z => (f z : ℂ)) r‖^4 ≤
      (L : ℝ) * ∑ h, (∑ x, derivStep f h x)^2 := by
  let R := fun h => ∑ x, derivStep f h x
  have ht : (∑ s, ‖ZMod.dft (fun z => (R z : ℂ)) s‖^2) =
      (L : ℝ) * ∑ z, (R z)^2 := by
    rw [step_dft_energy]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine le_trans ?_ ((single_le_sum (s := univ) (f := fun s =>
    ‖ZMod.dft (fun z => (R z : ℂ)) s‖^2) (fun _ _ => sq_nonneg _) (mem_univ r)).trans_eq ht)
  unfold R
  rw [← mean_corr, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]

/-- Two applications of the autocorrelation identity dominate a Fourier
coefficient by the unnormalized eighth power of the Gowers norm. -/
theorem mean_dft_cube {L : ℕ} [NeZero L] (f : ZMod L → ℝ) (r : ZMod L) :
    ‖ZMod.dft (fun z => (f z : ℂ)) r‖^8 ≤ (L : ℝ)^4 * cube8 f := by
  let R := fun h => ∑ x, derivStep f h x
  have hcs : (∑ h, R h ^ 2)^2 ≤ (L : ℝ) * ∑ h, (R h ^ 2)^2 := by
    simpa [ZMod.card] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod L => (1 : ℝ)) (fun h => R h^2)
  have h4 (h : ZMod L) : (R h ^ 2)^2 ≤
      (L : ℝ) * ∑ k, (∑ x, derivStep (derivStep f h) k x)^2 := by
    have hh := mean_fourth (derivStep f h) 0
    simp only [ZMod.dft_apply, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hh
    rw [← pow_mul, ← Even.pow_abs (by decide : Even (2 * 2))]
    exact hh
  calc
    _ = (‖ZMod.dft (fun z => (f z : ℂ)) r‖^4)^2 := by ring
    _ ≤ ((L : ℝ) * ∑ h, R h^2)^2 :=
      pow_le_pow_left₀ (by positivity) (mean_fourth f r) 2
    _ ≤ (L : ℝ)^2 * ((L : ℝ) * ∑ h, (R h^2)^2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (L : ℝ)^2 * ((L : ℝ) * ∑ h, (L : ℝ) *
        ∑ k, (∑ x, derivStep (derivStep f h) k x)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun h _ => h4 h) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, cube8]; ring

theorem height_pow_ten (U : ℕ) : H (U^10) = U := by
  change ⌊((U^10 : ℕ) : ℝ) ^ (1 / 10 : ℝ)⌋₊ = U
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg U)]
  norm_num

private theorem mean_spectrum_raw :
    ∀ᶠ U : ℕ in atTop, ∀ L : ℕ, 10*U < L → L ≤ 100*U →
      ∀ [NeZero L] (r : ZMod L),
        let g := fun n => w n - roughWeight (expCut (U^10)) n
        8^8 * (Real.log U)^25 * ‖ZMod.dft (fun z => (onBand U L g z : ℂ)) r‖^8 ≤
          (U : ℝ)^8 := by
  have ht : Tendsto (fun U : ℕ => U^10) atTop atTop :=
    tendsto_atTop_mono (fun U => Nat.le_self_pow (by decide : 10 ≠ 0) U) tendsto_id
  filter_upwards [ht.eventually quadratic_estimate, ht.eventually eventually_height]
    with U hq hh
  intro L hl hu _ r
  let g := fun n => w n - roughWeight (expCut (U^10)) n
  let f := onBand U L g
  rw [height_pow_ten] at hh hq
  have hL : (L : ℝ) ≤ 100 * (U : ℝ) := by exact_mod_cast hu
  have hq' : (10 * Real.log U)^25 * cube8 f ≤ (U : ℝ)^4 := by
    unfold f
    rw [← cube8_change_modulus U (U^10+1) L (by have := hh.1; omega) hl]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hq
    exact hq
  have hg : 0 ≤ cube8 f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hx := Real.log_natCast_nonneg U
  calc
    _ ≤ 8^8 * (Real.log U)^25 * ((L : ℝ)^4 * cube8 f) :=
      mul_le_mul_of_nonneg_left (mean_dft_cube f r) (by positivity)
    _ ≤ 8^8 * (Real.log U)^25 * ((100 * (U : ℝ))^4 * cube8 f) := by gcongr
    _ = (8^8 * 100^4 : ℝ) * ((Real.log U)^25 * cube8 f * (U : ℝ)^4) := by ring
    _ ≤ (10:ℝ)^25 * ((Real.log U)^25 * cube8 f * (U : ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((10 * Real.log U)^25 * cube8 f) * (U : ℝ)^4 := by ring
    _ ≤ (U : ℝ)^4 * (U : ℝ)^4 := mul_le_mul_of_nonneg_right hq' (by positivity)
    _ = _ := by ring

theorem mean_spectrum : ∀ᶠ U : ℕ in atTop, ∀ L : ℕ, 10*U < L → L ≤ 100*U →
    ∀ [Fact L.Prime] (r : ZMod L),
      let g := fun n => w n - roughWeight (expCut (U^10)) n
      (Real.log U)^25 * ‖ZMod.dft (fun z => (onBand U L g z : ℂ)) r‖^8 ≤ (U : ℝ)^8 := by
  filter_upwards [mean_spectrum_raw] with U h
  intro L hl hu _ r
  have := Real.log_natCast_nonneg U
  refine le_trans ?_ (h L hl hu r)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (by norm_num)) (by positivity)

open MrtTt2018 in
theorem mean_interval {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (g : ZMod L → ℂ) (r : ZMod L) (a b : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ s, ‖ZMod.dft g s‖ ≤ B) :
    ‖ZMod.dft (fun z => g z * intervalInd L a b z) r‖ ≤ 4 * Real.log L * B := by
  let I := intervalInd L a b
  have he (x : ZMod L) : eP L x = ZMod.stdAddChar x := by
    rw [eP, eR, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast
    ring_nf
  have hm : ZMod.dft (fun z => g z * I z) r =
      ∑ s, dft L I s * ZMod.dft g (r - s) := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
    rw [sum_comm (s := univ) (f := fun s z =>
      dft L I s * (ZMod.stdAddChar (-(z * (r-s))) * g z))]
    refine sum_congr rfl fun z _ => ?_
    rw [fourier_inversion L I z, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [he, show -(z * (r-s)) = -(z*r) + s*z by ring, AddChar.map_add_eq_mul]
    ring
  rw [hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s, ‖dft L I s‖ * B := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ = fourierL1 L I * B := by rw [← sum_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (fourierL1_interval_le hL a b) hB

/-- Restriction to a subinterval costs at most eight powers of the logarithm. -/
theorem mean_spectrum_cut :
    ∀ᶠ U : ℕ in atTop, ∀ L : ℕ, 10*U < L → L ≤ 100*U →
      ∀ [Fact L.Prime] (r : ZMod L) (a b : ℕ),
        let g := fun n => w n - roughWeight (expCut (U^10)) n
        (Real.log U)^17 * ‖ZMod.dft (fun z =>
          if z.val ∈ Ioc (U+a) (2*U-b) then (g z.val : ℂ) else 0) r‖^8 ≤ (U : ℝ)^8 := by
  filter_upwards [mean_spectrum_raw, eventually_ge_atTop 100] with U h hu
  intro L hl hu' _ r a b
  let g := fun n => w n - roughWeight (expCut (U^10)) n
  let f := fun z => (onBand U L g z : ℂ)
  obtain ⟨s, _, hs⟩ := exists_max_image (univ : Finset (ZMod L))
    (fun s => ‖ZMod.dft f s‖) univ_nonempty
  have hI : (fun z : ZMod L =>
      if z.val ∈ Ioc (U+a) (2*U-b) then (g z.val : ℂ) else 0) =
      (fun z => f z * MrtTt2018.intervalInd L (U+a+1) (2*U-b) z) := by
    funext z
    simp only [f, onBand, MrtTt2018.intervalInd, mem_Ioc]
    split_ifs <;> first | omega | simp
  have hlog : Real.log L ≤ 2 * Real.log U := by
    have ht : (L : ℝ) ≤ (U : ℝ)^2 := by
      exact_mod_cast (show L ≤ U^2 from hu'.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hu))
    exact (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos L)) ht).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hx := Real.log_natCast_nonneg U
  have hl' := Real.log_natCast_nonneg L
  dsimp only
  rw [hI]
  calc
    _ ≤ (Real.log U)^17 * (4 * Real.log L * ‖ZMod.dft f s‖)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mean_interval (by omega) f r _ _ _ (norm_nonneg _) (fun t => hs t (mem_univ _))) 8)
        (by positivity)
    _ ≤ (Real.log U)^17 * (4 * (2 * Real.log U) * ‖ZMod.dft f s‖)^8 := by gcongr
    _ = 8^8 * (Real.log U)^25 * ‖ZMod.dft f s‖^8 := by ring
    _ ≤ _ := h L hl hu' s

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

theorem mean_top {p : ℕ → Prop} (h : ∀ᶠ N in atTop, p N) :
    ∀ᶠ U : ℕ in atTop, ∀ N : ℕ, 3*U ≤ N → p N := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop n] with U hU
  exact fun N hN => hn N (by omega)

private theorem mean_rpow_near {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ 10*y) :
    x^(1/4:ℝ) ≤ 2 * y^(1/4:ℝ) := by
  have h' : x ≤ 2^4 * y := by linarith
  refine (Real.rpow_le_rpow hx.le h' (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hy, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem mean_rpow_tenth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 100*y) :
    x^(1/10:ℝ) ≤ 2 * y^(1/10:ℝ) := by
  have h' : x ≤ 2^10 * y := by linarith
  refine (Real.rpow_le_rpow hx h' (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hy, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem mean_height_large :
    ∀ᶠ U : ℕ in atTop, ∀ N : ℕ, 3*U ≤ N → N ≤ 4*U → 100*H N ≤ U := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [mean_top (ht.eventually_ge_atTop 400)] with U h
  intro N hn hu
  have hN : 400 ≤ (N:ℝ)^(9/10:ℝ) := h N hn
  have hx : (400:ℝ)*H N ≤ N := by
    refine (mul_le_mul hN (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10:ℝ)))
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have : 400*H N ≤ N := by exact_mod_cast hx
  omega

theorem mean_cut_ratio {U N : ℕ} (hU : 100 ≤ U) (hNU : 3*U ≤ N) (hn : N ≤ 4*U)
    (hr : 3 ≤ expCut N) (hh : 100*H N ≤ U) (hm : 1 ≤ Real.log (expCut (U^10))) :
    expCut N ≤ expCut (U^10) ∧
      scaleM (expCut (U^10)) ≤ Real.exp 240 * scaleM (expCut N) := by
  let x := Real.log (2 * U + 1 : ℕ)
  let y := Real.log (2 * H N + 1 : ℕ)
  have hy : 0 ≤ y := Real.log_natCast_nonneg _
  have hx : 0 ≤ x := Real.log_natCast_nonneg _
  have hyx : y ≤ x := Real.log_le_log (by positivity)
    (by exact_mod_cast (show 2*H N+1 ≤ 2*U+1 by omega))
  have hrm : expCut N ≤ expCut (U^10) := by
    unfold expCut
    rw [height_pow_ten]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow hy hyx (by norm_num)))
  refine ⟨hrm, weight_ratio hr hrm hm ?_⟩
  have hpow : (N:ℝ) ≤ ((2 * H N + 1 : ℕ):ℝ)^10 := by
    have hl : (N:ℝ)^(1/10:ℝ) ≤ ((2 * H N + 1 : ℕ):ℝ) := by
      refine (Nat.lt_floor_add_one _).le.trans ?_
      change (H N:ℝ)+1 ≤ _
      push_cast
      linarith
    have hk := pow_le_pow_left₀ (by positivity) hl 10
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hk
    norm_num at hk
    push_cast
    exact hk
  have hx' : x ≤ 10 * y := by
    refine (Real.log_le_log (by positivity : 0 < ((2 * U + 1:ℕ):ℝ))
      ((show ((2 * U + 1:ℕ):ℝ) ≤ N by exact_mod_cast (show 2*U+1 ≤ N by omega)).trans hpow)).trans_eq ?_
    unfold y
    rw [Real.log_pow]; norm_num
  have hu : Real.log (expCut (U^10)) ≤ x^(1/10:ℝ) := by
    have hp := hr.trans hrm
    have hp' : 0 < (expCut (U^10):ℝ) := Nat.cast_pos.mpr (by omega)
    refine (Real.log_le_log hp' ?_).trans_eq (Real.log_exp _)
    unfold expCut
    rw [height_pow_ten]
    exact Nat.floor_le (Real.exp_pos _).le
  have hv : y^(1/10:ℝ) ≤ 2 * Real.log (expCut N) := by
    have hf : Real.exp (y^(1/10:ℝ)) < (expCut N:ℝ)+1 := Nat.lt_floor_add_one _
    have hp : (3:ℝ) ≤ expCut N := by exact_mod_cast hr
    have hh' := Real.log_le_log (Real.exp_pos (y^(1/10:ℝ)))
      (by nlinarith : Real.exp (y^(1/10:ℝ)) ≤ (expCut N:ℝ)^2)
    rw [Real.log_exp,Real.log_pow] at hh'
    norm_num at hh'
    exact hh'
  linarith only [hu, hv, mean_rpow_tenth hx hy (by linarith), Real.log_natCast_nonneg (expCut N)]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem mean_sizes :
    ∀ᶠ U : ℕ in atTop, ∀ N : ℕ, 3*U ≤ N → N ≤ 4*U →
    let R := expCut (U^10)
    let k := mixDepth (U^10)
    3 ≤ R ∧ 128 * (R : ℝ)^8 ≤ 2^k ∧ 12 * (R : ℝ)^k ≤ arcScale N ∧
    R ≤ 6 * H N ∧ scaleM R ≤ Real.log N ∧ expCut N ≤ R ∧
    scaleM R ≤ Real.exp 240 * scaleM (expCut N) := by
  have ht : Tendsto (fun U : ℕ => U^10) atTop atTop :=
    tendsto_atTop_mono (fun U => Nat.le_self_pow (by decide : 10 ≠ 0) U) tendsto_id
  have hl : Tendsto (fun U : ℕ => Real.log U) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl' : Tendsto (fun U : ℕ => Real.log (expCut U)) atTop atTop := by
    have h1 := tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)
    have h2 : Tendsto H atTop atTop :=
      tendsto_nat_floor_atTop.comp (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h3 : Tendsto (fun U => 2*H U+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => by omega) h2
    exact hl.comp (tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (h1.comp (hl.comp h3))))
  filter_upwards [ht.eventually expCut_bounds_strong, ht.eventually mix_sizes,
    (hl.comp ht).eventually_ge_atTop 1, (hl'.comp ht).eventually_ge_atTop 1,
    mean_top scale_bounds, mean_top expCut_three, mean_height_large, eventually_ge_atTop 100,
    mean_top (hl.eventually_ge_atTop 4096)] with U he hm hx hr hscale hcut hh hu hn
  intro N hN hu'
  let R := expCut (U^10)
  let k := 8 * ⌊(Real.log (U^10:ℕ))^(1/10:ℝ)⌋₊
  let X := Real.log (U^10 : ℕ)
  let Z := Real.log N
  let Y := Z^(1/4:ℝ)
  obtain ⟨hR, hsize, _⟩ := hm
  have hR0 : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by unfold R; omega)
  have hR1 : 0 < (R:ℝ) := zero_lt_one.trans_le hR0
  have hz : 4096 ≤ Z := hn N hN
  have hz' : 1 ≤ Z := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hz' (by norm_num)
  change 1 ≤ X at hx
  have hXZ : X ≤ 10*Z := by
    unfold X Z
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast (show U ≤ N by omega))) (by norm_num)
  have hcfg := mean_cut_ratio hu hN hu' (hcut N hN) (hh N hN hu') hr
  obtain ⟨_,_,_,_,hzt,_,hb,_,_,_,htH,_⟩ := hscale N hN
  have hsmall : 12 * ((R:ℝ)^k * R) ≤ Real.exp (X^(1/4:ℝ)/10) := by
    refine le_trans ?_ he.2.2
    exact (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 100000)
      (by positivity : 0 ≤ (R : ℝ)^k * R)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  have hband : 12 * (R:ℝ)^mixDepth (U^10) ≤ arcScale N := by
    refine le_trans ?_ hb
    calc
      _ = 12 * ((R : ℝ)^k)^3 * R := by
        change 12 * (R : ℝ)^(3*k+1) = _
        rw [pow_succ, mul_comm 3 k, pow_mul]; ring
      _ ≤ 12^3 * ((R : ℝ)^k)^3 * (R : ℝ)^3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (le_self_pow₀ hR0 (by decide)) (by positivity) (by positivity)
      _ = (12 * ((R : ℝ)^k * R))^3 := by ring
      _ ≤ (Real.exp (X^(1/4:ℝ)/10))^3 := pow_le_pow_left₀ (by positivity) hsmall 3
      _ ≤ Real.exp Y := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        have h := mean_rpow_near (by linarith : 0 < X) (by linarith : 0 ≤ Z) hXZ
        change X^(1/4:ℝ) ≤ 2*Y at h
        linarith
  have hlog : Real.log R ≤ Y := by
    have hb' : (R:ℝ) ≤ 12 * ((R:ℝ)^k * R) := by
      have ht' := one_le_pow₀ (n := k) hR0
      linarith [mul_le_mul_of_nonneg_right ht' hR1.le]
    have hp := Real.log_le_log hR1 (hb'.trans hsmall)
    rw [Real.log_exp] at hp
    have h := mean_rpow_near (by linarith : 0 < X) (by linarith : 0 ≤ Z) hXZ
    change X^(1/4:ℝ) ≤ 2*Y at h
    linarith
  have hlim : scaleM R ≤ Z := by
    have hy2 : Y^2 = Real.sqrt Z := by
      unfold Y
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Z), Real.sqrt_eq_rpow]
      norm_num
    have hs : 64 ≤ Real.sqrt Z := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; exact hz)
    have h0 := Real.log_natCast_nonneg R
    calc
      _ ≤ 16 * (1 + Real.log R)^2 := scaleM_log R hR
      _ ≤ 16 * (2*Y)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (by linarith only [hY,hlog]) _) (by norm_num)
      _ = 64 * Y^2 := by ring
      _ = 64 * Real.sqrt Z := by rw [hy2]
      _ ≤ Real.sqrt Z * Real.sqrt Z := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = Z := Real.mul_self_sqrt (by linarith)
  have hH : R ≤ H N := by
    have hT : 1 ≤ arcScale N := hz'.trans hzt
    have h₁ : (R:ℝ) ≤ (R:ℝ)^mixDepth (U^10) := le_self_pow₀ hR0 (by unfold mixDepth; omega)
    have h₂ : (R:ℝ) ≤ arcScale N := by linarith only [hband,h₁,hR0]
    exact_mod_cast h₂.trans ((le_self_pow₀ hT (by decide : 99 ≠ 0)).trans htH)
  exact ⟨hR,hsize,hband,hH.trans (by omega),hlim,hcfg⟩

end BilateralAnchor

open Finset

namespace BilateralAnchor

/- We choose a nonnegative representative of X - 12z for every z modulo m.
The modulus m need not be small compared with X. -/
private theorem mean_class_progression (X v m : ℕ) [NeZero m] (z : ZMod m) (hv : 12*v ≤ X) :
    (v : ZMod m) = z ↔ (X - 12*v) % (12*m) = (X + 12*(m-z.val)) % (12*m) := by
  have hz : (v : ZMod m) = z ↔ v ≡ z.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have h : X - 12*v + 12*v ≡ X + 12*(m-z.val) + 12*z.val [MOD 12*m] := by
    rw [Nat.sub_add_cancel hv, show X + 12*(m-z.val) + 12*z.val = X + 12*m by
      have := ZMod.val_lt z
      omega]
    simp [Nat.ModEq]
  rw [hz]
  exact ⟨fun h' => (h'.mul_left' 12).add_right_cancel h, fun h' =>
    Nat.ModEq.mul_left_cancel' (by decide : 12 ≠ 0) (Nat.ModEq.add_left_cancel h' h)⟩

private theorem mean_reindex (X h m : ℕ) [NeZero m] (hx : 24*h ≤ X) (hh : 1 ≤ h) (z : ZMod m) :
    (∑ v ∈ Ioc h (2*h) with ((v : ℕ) : ZMod m) = z, w (X - 12*v)) =
      ∑ n ∈ Icc (X - 24*h) (X - 12*h - 1) with n % (12*m) = (X + 12*(m-z.val)) % (12*m), w n := by
  refine sum_bij (fun v _ => X - 12*v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨hv, hz⟩ := mem_filter.mp hv
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mean_class_progression X v m z (by omega)).mp hz⟩
  · intro v hv v' hv' he
    have h1 := (mem_Ioc.mp (mem_filter.mp hv).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hv').1).2
    omega
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have h12 : n ≡ X + 12*(m-z.val) [MOD 12] :=
      Nat.ModEq.of_dvd (dvd_mul_right 12 m) he
    unfold Nat.ModEq at h12
    have hv : X - 12*((X-n)/12) = n := by omega
    refine ⟨(X-n)/12, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, hv⟩
    exact (mean_class_progression X ((X-n)/12) m z (by omega)).mpr (by rw [hv]; exact he)

theorem mean_ap (N L j D t X m : ℕ) [NeZero m] (hn : 2 ≤ N) (hj : 0 < j)
    (hd : 12*m ≤ D) (hwin : Icc (X - 24*H N) (X - 12*H N - 1) ⊆ windows N L t)
    (hx : 24*H N ≤ X) (hh : 1 ≤ H N)
    (A : Finset (ZMod m)) (ha : ∀ z ∈ A, (X + 12*(m-z.val)).Coprime (12*m)) :
    |(∑ v ∈ Ioc (H N) (2*H N) with ((v : ℕ) : ZMod m) ∈ A, w (X - 12*v)) -
        A.card * ((12 * (H N : ℝ)) / ((12*m).totient : ℝ))| ≤
      (m : ℝ) * apCost N L D j t := by
  have hm : 0 < 12*m := Nat.mul_pos (by decide) (NeZero.pos m)
  have hcard : (Icc (X - 24*H N) (X - 12*H N - 1)).card = 12 * H N := by
    rw [Nat.card_Icc]
    omega
  have herr (z : ZMod m) (hz : z ∈ A) :
      |(∑ v ∈ Ioc (H N) (2*H N) with ((v : ℕ) : ZMod m) = z, w (X - 12*v)) -
        12 * (H N : ℝ) / ((12*m).totient : ℝ)| ≤ apCost N L D j t := by
    have hcop := ha z hz
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hcop
    have h := apCost_spec N L D j t (12*m) ((X + 12*(m-z.val)) % (12*m)) _ _ hn hj
      (mem_Icc.mpr ⟨hm, hd⟩) (Nat.mod_lt _ hm) hcop hwin
    rw [mean_reindex _ _ _ hx hh]
    simpa only [hcard, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [← sum_fiberwise_eq_sum_filter (Ioc (H N) (2*H N)) A (fun v : ℕ => (v : ZMod m))
    (fun v => w (X - 12*v)), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum herr).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ A).trans_eq (ZMod.card m)) (apCost_nonneg _ _ _ _ _)

/- CRT induction from WingSieve.wing_crt, itself adapted from bans_crt. -/
private theorem mean_crt (bad : ∀ p : ℕ, Finset (ZMod p)) (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p)
    (m : ℕ) [NeZero m] (hm : m = ∏ p ∈ T, p) :
    ∃ R : Finset (ZMod m), R.card = ∏ p ∈ T, (bad p).card ∧
      ∀ x : ℕ, (x : ZMod m) ∈ R ↔ ∀ p ∈ T, (x : ZMod p) ∈ bad p := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty] at hm
    subst m
    exact ⟨univ, by simp, by simp only [mem_univ, notMem_empty, false_implies, implies_true]⟩
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    let d := ∏ q ∈ T, q
    have hc : Nat.Coprime p d := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨(prod_pos fun q hq => (ht' q hq).pos).ne'⟩
    rw [prod_insert hn] at hm
    subst m
    obtain ⟨R,hr,hr'⟩ := ih ht' d rfl
    let e := ZMod.chineseRemainder hc
    refine ⟨univ.filter (fun x => e x ∈ bad p ×ˢ R), ?_, ?_⟩
    · rw [prod_insert hn, ← hr, ← card_product]
      apply card_equiv e.toEquiv
      intro z
      simp only [mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe]
      rfl
    · intro x
      simp only [mem_filter, mem_univ, true_and, map_natCast, mem_product,
        Prod.fst_natCast, Prod.snd_natCast, hr', forall_mem_insert]

private theorem mean_totient_six (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    (6 * ∏ p ∈ T, p).totient = 2 * ∏ p ∈ T, mixDen p := by
  induction T using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; decide
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    rw [prod_insert hn, prod_insert hn, mul_left_comm 6 p, mul_left_comm 2 (mixDen p)]
    by_cases hs : p ≤ 3
    · have hd : p ∣ 6 := by
        have := hp.two_le
        interval_cases p <;> decide
      rw [Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hd _), ih ht', mixDen, ite_eq_left hs]
    · have hd : ¬p ∣ 6 := by
        intro he
        rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from he) with h | h
        · exact hs ((Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide))
        · exact hs (Nat.le_of_dvd (by decide : 0 < 3) h)
      have hnd := hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hd).mul_right hcop)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hnd, ih ht', mixDen, ite_eq_right hs]

private theorem mean_totient (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    (12 * ∏ p ∈ T, p).totient = 4 * ∏ p ∈ T, mixDen p := by
  rw [show 12 = 2 * 6 by decide, mul_assoc,
    Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _), mean_totient_six T ht]
  ring

private theorem mean_coprime (X v : ℕ) (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) (m : ℕ) (hm : m = ∏ p ∈ T, p) (hv : v ≤ m)
    (hu : ∀ p ∈ T, (X : ZMod p) - 12*v ≠ 0) :
    (X + 12*(m-v)).Coprime (12*m) := by
  apply Nat.Coprime.mul_right
  · have h₂ : ¬2 ∣ X := fun hd => h2 ((ZMod.natCast_eq_zero_iff X 2).mpr hd)
    have h₃ : ¬3 ∣ X := fun hd => h3 ((ZMod.natCast_eq_zero_iff X 3).mpr hd)
    have hc₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ X + 12*(m-v))).symm
    have hc₃ := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ X + 12*(m-v))).symm
    exact hc₂.mul_right (hc₂.mul_right hc₃)
  · rw [hm]
    refine Nat.coprime_prod_right_iff.mpr fun p hp => Nat.Coprime.symm ?_
    apply (ht p hp).coprime_iff_not_dvd.mpr
    have hz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr
      (by rw [hm]; exact dvd_prod_of_mem (fun x => x) hp)
    intro hd
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [← hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hv, hz, zero_sub,
      mul_neg, ← sub_eq_add_neg] at he
    exact hu p hp he

theorem mean_residues (N L j D t X R k : ℕ) (hn : 2 ≤ N) (hj : 0 < j) (hd : 12*R^k ≤ D)
    (hwin : Icc (X - 24*H N) (X - 12*H N - 1) ⊆ windows N L t)
    (hx : 24*H N ≤ X) (hh : 1 ≤ H N)
    (hR : 3 ≤ R) (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (bans : ∀ p : ℕ, Finset (ZMod p))
    (hunit : ∀ p ∈ primesTo R, ∀ z ∈ bans p, (X : ZMod p) - 12*z ≠ 0)
    (T : Finset ℕ) (ht : T ∈ (primesTo R).powerset) (htk : T.card ≤ k) :
    |(∑ v ∈ Ioc (H N) (2*H N) with ∀ p ∈ T, ((v : ℕ) : ZMod p) ∈ bans p,
        w (X - 12*v)) - 3 * (H N : ℝ) * ∏ p ∈ T, (((bans p).card : ℝ) / (mixDen p : ℝ))| ≤
      (R : ℝ)^k * apCost N L D j t := by
  have hsub := mem_powerset.mp ht
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := (mem_filter.mp (hsub h)).2
  let m := ∏ p ∈ T, p
  have hm : m ≤ R ^ k := by
    calc
      _ ≤ ∏ _p ∈ T, R := prod_le_prod (fun p h => (mem_Icc.mp (mem_filter.mp (hsub h)).1).2)
      _ = R ^ T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) htk
  let _ : NeZero m := ⟨(prod_pos fun p h => (hp p h).pos).ne'⟩
  obtain ⟨A, hA, he⟩ := mean_crt bans T hp m rfl
  have ha (z : ZMod m) (hz : z ∈ A) : (X + 12*(m-z.val)).Coprime (12*m) :=
    mean_coprime X z.val h2 h3 T hp m rfl (ZMod.val_lt z).le
      (fun p hp => hunit p (hsub hp) _ ((he z.val).mp (by rwa [ZMod.natCast_zmod_val]) p hp))
  have h := mean_ap N L j D t X m hn hj ((Nat.mul_le_mul_left 12 hm).trans hd) hwin hx hh A ha
  have hφ : (12*m).totient = 4 * ∏ p ∈ T, mixDen p := mean_totient T hp
  have heq : (A.card : ℝ) * (12 * (H N : ℝ) / ((12*m).totient : ℝ)) =
      3 * (H N : ℝ) * ∏ p ∈ T, (((bans p).card : ℝ) / (mixDen p : ℝ)) := by
    rw [hA, hφ, Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
    simp only [prod_div_distrib, div_mul_eq_div_div]
    ring
  rw [heq] at h
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (apCost_nonneg _ _ _ _ _))

end BilateralAnchor

open Finset

namespace BilateralAnchor

def meanBans (N X p : ℕ) : Finset (ZMod p) :=
  if p ≤ 3 then {0}
  else ({0, ((X : ZMod p) - N) * 6⁻¹} : Finset (ZMod p)).filter
    fun z => (X : ZMod p) - 12*z ≠ 0

theorem mean_unit (N X p : ℕ) (hp : p.Prime) (h2 : (X : ZMod 2) ≠ 0)
    (h3 : (X : ZMod 3) ≠ 0) (z : ZMod p) (hz : z ∈ meanBans N X p) :
    (X : ZMod p) - 12*z ≠ 0 := by
  by_cases h : p ≤ 3
  · rw [meanBans, ite_eq_left h, mem_singleton] at hz
    rw [hz, mul_zero, sub_zero]
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact h2
    · exact h3
  rw [meanBans, ite_eq_right h] at hz
  exact (mem_filter.mp hz).2

private lemma mean_six {p : ℕ} (hp : p.Prime) (h : ¬ p ≤ 3) : (6 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat (R := ZMod p) (n := 6), Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by exact hd) with h' | h'
  · exact h ((Nat.le_of_dvd (by decide : 0 < 2) h').trans (by decide))
  · exact h (Nat.le_of_dvd (by decide : 0 < 3) h')

private lemma mean_rate_le (N X p : ℕ) (hp : p.Prime) :
    ((meanBans N X p).card : ℝ) / (mixDen p : ℝ) ≤ mixRate 1 p := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  by_cases h : p ≤ 3
  · simp [meanBans, mixBans, h]
  let _ : Fact p.Prime := ⟨hp⟩
  have h6 := mean_six hp h
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h ((Nat.le_of_dvd (by decide : 0 < 2) hd).trans (by decide))
  have hs : ({0, (6 : ZMod p)⁻¹} : Finset (ZMod p)) ⊆ mixBans 1 p := by
    rw [mixBans, ite_eq_right h, Nat.cast_one, one_mul]
    intro z hz
    refine mem_filter.mpr ⟨hz, ?_⟩
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp
    · rw [mul_inv_cancel₀ h6, one_add_one_eq_two]
      exact h2
  have hc : (meanBans N X p).card ≤ 2 := by
    rw [meanBans, ite_eq_right h]
    exact (card_filter_le _ _).trans ((card_insert_le _ _).trans (by simp))
  refine hc.trans (le_trans ?_ (card_le_card hs))
  rw [card_insert_of_notMem (by simpa [eq_comm] using inv_ne_zero h6), card_singleton]

private lemma mean_factor (N X R : ℕ) (hR : 3 ≤ R) :
    1/16 ≤ (scaleM R)^2 * ∏ p ∈ primesTo R,
      (1 - ((meanBans N X p).card : ℝ) / (mixDen p : ℝ)) := by
  refine (mix_factor 1 R hR).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply prod_le_prod₀
  · intro p hp
    have h := (mem_filter.mp hp).2
    refine sub_nonneg.mpr ?_
    by_cases hs : p ≤ 3
    · rw [mixRate, mixBans, ite_eq_left hs, card_singleton, mixDen, ite_eq_left hs,
        Nat.cast_one, div_le_one (Nat.cast_pos.mpr h.pos)]
      exact_mod_cast h.one_le
    · refine (mix_rate 1 p h).2.trans ((div_le_one (Nat.cast_pos.mpr h.pos)).mpr ?_)
      exact_mod_cast (le_of_not_ge hs)
  · exact fun p hp => sub_le_sub le_rfl (mean_rate_le N X p (mem_filter.mp hp).2)

private lemma mean_avoids (N X v p : ℕ) (hp : p.Prime)
    (ha2 : ((N-X : ℕ) : ZMod 2) ≠ 0) (ha3 : ((N-X : ℕ) : ZMod 3) ≠ 0)
    (hx : 12*v ≤ X) (hXN : X ≤ N) (hn : (v : ZMod p) ∉ meanBans N X p)
    (hu : ((X-12*v : ℕ) : ZMod p) ≠ 0) :
    (v : ZMod p) ≠ 0 ∧ ((N-X+6*v : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h : p ≤ 3
  · rw [meanBans, ite_eq_left h, mem_singleton] at hn
    refine ⟨hn, ?_⟩
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · simpa only [show (6 : ZMod 2) = 0 by decide, zero_mul, add_zero] using ha2
    · simpa only [show (6 : ZMod 3) = 0 by decide, zero_mul, add_zero] using ha3
  rw [Nat.cast_sub hx, Nat.cast_mul, Nat.cast_ofNat] at hu
  rw [meanBans, ite_eq_right h, mem_filter, and_iff_left hu, mem_insert, mem_singleton,
    not_or] at hn
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.cast_sub hXN]
  refine ⟨hn.1, fun he => hn.2 ?_⟩
  have he' : (X : ZMod p) - N = 6 * (v : ZMod p) := by linear_combination -he
  rw [he', mul_comm (6 : ZMod p), mul_inv_cancel_right₀ (mean_six hp h)]

private theorem mean_compatible {N X R v : ℕ}
    (ha2 : ((N-X : ℕ) : ZMod 2) ≠ 0) (ha3 : ((N-X : ℕ) : ZMod 3) ≠ 0)
    (hx : 12*v ≤ X) (hXN : X ≤ N) (hv : R < X-12*v)
    (h : ∀ p ∈ primesTo R, (v : ZMod p) ∉ meanBans N X p) :
    (scaleM R)^2 * w (X-12*v) =
      roughWeight R v * roughWeight R (N-X+6*v) * w (X-12*v) := by
  by_cases hp : (X-12*v).Prime
  · have hs (p : ℕ) (hpr : p ∈ primesTo R) :
        (v : ZMod p) ≠ 0 ∧ ((N-X+6*v : ℕ) : ZMod p) ≠ 0 := by
      obtain ⟨hm, hpp⟩ := mem_filter.mp hpr
      have he : p < X-12*v := (mem_Icc.mp hm).2.trans_lt hv
      refine mean_avoids N X v p hpp ha2 ha3 hx hXN (h p hpr) ?_
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with heq | heq
      · exact hpp.ne_one heq
      · exact he.ne heq
    rw [roughWeight, roughWeight, ite_eq_left (fun p hpr => (hs p hpr).1),
      ite_eq_left (fun p hpr => (hs p hpr).2), sq]
  · simp [w, hp]

theorem mean_count (N X H R k : ℕ) (hR : 3 ≤ R) (hRH : R ≤ 6*H)
    (ho : Odd k) (hsize : 128 * (R : ℝ)^8 ≤ 2^k)
    (hx : 30*H ≤ X) (hXN : X ≤ N) (_h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (ha2 : ((N-X : ℕ) : ZMod 2) ≠ 0) (ha3 : ((N-X : ℕ) : ZMod 3) ≠ 0)
    (E : ℝ) (he : 0 ≤ E)
    (hres : ∀ T ∈ (primesTo R).powerset, T.card ≤ k →
      |(∑ v ∈ Ioc H (2*H) with ∀ p ∈ T, ((v:ℕ) : ZMod p) ∈ meanBans N X p,
        w (X-12*v)) - 3 * (H : ℝ) * ∏ p ∈ T, (((meanBans N X p).card : ℝ) / (mixDen p:ℝ))| ≤
          (R:ℝ)^k * E) :
    (H : ℝ)/8 - (scaleM R)^2 * ((R:ℝ)^k)^2 * E ≤
      ∑ v ∈ Ioc H (2*H), roughWeight R v * roughWeight R (N-X+6*v) * w (X-12*v) := by
  have hx' : 30 * H < X := by
    refine lt_of_le_of_ne hx (fun h => h3 ?_)
    rw [← h, Nat.cast_mul, Nat.cast_ofNat, show (30 : ZMod 3) = 0 by decide, zero_mul]
  let r := fun p : ℕ => ((meanBans N X p).card : ℝ) / (mixDen p:ℝ)
  have hr (p : ℕ) (hp : p ∈ primesTo R) : 0 ≤ r p ∧ r p ≤ 3 / p :=
    ⟨by unfold r; positivity,
      (mean_rate_le N X p (mem_filter.mp hp).2).trans (mix_rate 1 p (mem_filter.mp hp).2).2⟩
  let A := scaleM R ^ 2
  let P := primesTo R
  let T := (P.powerset.filter fun s => s.card ≤ k)
  let Y := (R : ℝ)^k
  let B := (∏ p ∈ P, (1 - r p))
  let D := (∏ p ∈ P, (1 + 2 * r p)) / 2^k
  have hs := weighted_sieve P (Ioc H (2*H)) (fun p v => (v : ZMod p) ∈ meanBans N X p)
    r k ho (fun p hp => (hr p hp).1) (Y*E) (by positivity)
    (fun v => w (X-12*v)) (fun _ => w_nonneg _) (3*H) (by positivity) hres
  have ha : A ≤ (R:ℝ)^2 := pow_le_pow_left₀
    (zero_le_one.trans (scaleM_bound R hR).1) (scaleM_bound R hR).2 _
  have ht : A * D ≤ 1/128 := by
    unfold D
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have ht' : 0 ≤ ∏ p ∈ P, (1 + 2 * r p) := prod_nonneg fun p hp =>
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (hr p hp).1))
    have h := mul_le_mul ha (tail_bound R hR _ hr) ht' (by positivity)
    exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 128)).trans
      (by ring_nf at hsize ⊢; exact hsize)
  have hm : 1/16 ≤ A * B := mean_factor N X R hR
  have hl : 1/8 ≤ 3 * (A * (B-D)) := by rw [mul_sub]; linarith only [ht,hm]
  have hcard : (T.card : ℝ) ≤ Y := by unfold Y; exact_mod_cast subset_bound R k hR
  have hA : 0 ≤ A := sq_nonneg _
  calc
    _ ≤ A * (3 * H * (B-D) - T.card * (Y*E)) := by
      rw [mul_sub]
      refine sub_le_sub ?_ ?_
      · exact (show (H : ℝ)/8 = (H:ℝ)*(1/8) by ring).le.trans
          ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq (by ring))
      · refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Y*E)) hA).trans_eq ?_
        unfold A Y
        ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hs hA).trans ?_
      rw [mul_sum]
      refine (sum_le_sum (fun v hv => (mean_compatible ha2 ha3
        (show 12*v ≤ X by have := (mem_Ioc.mp (mem_filter.mp hv).1).2; omega) hXN
        (show R < X-12*v by have := (mem_Ioc.mp (mem_filter.mp hv).1).2; omega)
        (mem_filter.mp hv).2).le)).trans ?_
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => ?_)
      exact mul_nonneg (mul_nonneg (roughWeight_nonneg hR _) (roughWeight_nonneg hR _))
        (w_nonneg _)

end BilateralAnchor

open Filter Finset
open scoped Topology

namespace BilateralAnchor

def meanRange (N U : ℕ) := Ioc (N - 7*U/4) (N - 3*U/2)

def meanClass (N U : ℕ) :=
  (meanRange N U).filter fun X => X % 6 = if N % 3 = 1 then 5 else 1

private noncomputable def meanTheta (a x : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 x with p % 6 = a, w p

private theorem meanTheta_bounds {a : ℕ} (ha : a.Coprime 6) (ha' : a < 6) :
    ∀ᶠ x : ℕ in atTop, (99 : ℝ) / 200 * x ≤ meanTheta a x ∧
      meanTheta a x ≤ (101 : ℝ) / 200 * x := by
  have hsum (x : ℕ) : meanTheta a x =
      ∑ p ∈ Ioc 0 x with p.Prime ∧ p ≡ a [MOD 6], Real.log (p : ℝ) := by
    simp only [meanTheta, sum_filter, w, Nat.ModEq, Nat.mod_eq_of_lt ha']
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> by_cases he : p % 6 = a <;> simp [hp, he]
  have hlim : Tendsto (fun x : ℕ => meanTheta a x / (x : ℝ)) atTop (𝓝 (2 : ℝ)⁻¹) := by
    have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.floor_natCast, hsum, show Nat.totient 6 = 2 by decide,
      Nat.cast_ofNat] using h
  filter_upwards [hlim.eventually_const_lt (show (99 : ℝ) / 200 < 2⁻¹ by norm_num),
    hlim.eventually_lt_const (show (2 : ℝ)⁻¹ < 101 / 200 by norm_num),
    eventually_gt_atTop 0] with x hlo hhi hx
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  exact ⟨((lt_div_iff₀ hx').mp hlo).le, ((div_lt_iff₀ hx').mp hhi).le⟩

theorem mean_mass : ∀ᶠ U : ℕ in atTop, ∀ N : ℕ, 3*U ≤ N → N ≤ 4*U →
    (U : ℝ) / 16 ≤ ∑ X ∈ meanClass N U, w X := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((meanTheta_bounds (by decide : Nat.Coprime 1 6) (by decide)).and
      (meanTheta_bounds (by decide : Nat.Coprime 5 6) (by decide)))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 20] with U hU hu
  intro N hn hN
  let a := if N % 3 = 1 then 5 else 1
  let x := N - 7*U/4
  let y := N - 3*U/2
  have hxy : x ≤ y := by unfold x y; omega
  have hgap : 5 * (x : ℝ) + U ≤ 5 * y := by
    exact_mod_cast (show 5*x + U ≤ 5*y by unfold x y; omega)
  have hupper : (x : ℝ) + y ≤ 6 * U := by
    exact_mod_cast (show x + y ≤ 6*U by unfold x y; omega)
  have hx := hM x (by unfold x; omega)
  have hy := hM y (by unfold y; omega)
  have hlo : (99 : ℝ) / 200 * y ≤ meanTheta a y := by
    unfold a; split
    · exact hy.2.1
    · exact hy.1.1
  have hhi : meanTheta a x ≤ (101 : ℝ) / 200 * x := by
    unfold a; split
    · exact hx.2.2
    · exact hx.1.2
  have he : meanTheta a x + (∑ X ∈ meanClass N U, w X) = meanTheta a y := by
    simp only [meanTheta, meanClass, meanRange, sum_filter]
    exact sum_Ioc_consecutive _ (Nat.zero_le x) hxy
  linarith only [hlo, hhi, he, hgap, hupper, Nat.cast_nonneg (α := ℝ) U]

theorem mean_class {N U X : ℕ} (he : Even N) (hX : X ∈ meanClass N U) :
    (X : ZMod 2) ≠ 0 ∧ (X : ZMod 3) ≠ 0 ∧
      ((N-X : ℕ) : ZMod 2) ≠ 0 ∧ ((N-X : ℕ) : ZMod 3) ≠ 0 := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨hr, ha⟩ := mem_filter.mp hX
  have hx := (mem_Ioc.mp hr).2
  simp only [Ne, ZMod.natCast_eq_zero_iff]
  split at ha <;> omega

end BilateralAnchor

open Finset

namespace BilateralAnchor

private lemma mean_link_window {N L X : ℕ} (hL : 25*H N < L) (hh : 1 ≤ H N)
    (hXN : X ≤ N) :
    Icc (X - 24*H N) (X - 12*H N - 1) ⊆ windows N L ((X-12*H N)/H N) := by
  intro n hn
  obtain ⟨ha, hb⟩ := mem_Icc.mp hn
  have hmod := Nat.mod_lt (X-12*H N) hh
  have hd := Nat.div_add_mod (X-12*H N) (H N)
  rw [Nat.mul_comm (H N)] at hd
  exact mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma mean_link_rows (N U R : ℕ) (hN : 3*U ≤ N) (hN' : N ≤ 4*U)
    (hH : 100*H N ≤ U) (hR : 3 ≤ R) :
    (∑ X ∈ meanClass N U, w X *
      ∑ v ∈ Ioc (H N) (2*H N), roughWeight R v * roughWeight R (N-X+6*v) * w (X-12*v)) ≤
      boxSum N (roughWeight R) (fun u => if u ∈ meanBand U then roughWeight R u else 0) w w := by
  simp only [mul_sum, boxSum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hv₁, hv₂⟩ := mem_Ioc.mp hv
  let code (X : ℕ) := N-X+6*v
  let f (u : ℕ) := roughWeight R v * (if u ∈ meanBand U then roughWeight R u else 0) *
    w (N-u-6*v) * w (N-u+6*v)
  have hb (X : ℕ) (hX : X ∈ meanClass N U) :
      code X ∈ rows N ∧ code X ∈ meanBand U ∧ N - code X - 6*v = X-12*v ∧
      N - code X + 6*v = X := by
    obtain ⟨ha, hb⟩ := mem_Ioc.mp (mem_filter.mp hX).1
    simp only [rows, meanBand, mem_Icc, mem_Ioc, code]
    omega
  have hinj : Set.InjOn code (meanClass N U : Set ℕ) := by
    intro X hX Y hY h
    rw [← (hb X hX).2.2.2, h, (hb Y hY).2.2.2]
  have him : (meanClass N U).image code ⊆ rows N := by
    intro u hu
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hu
    exact (hb X hX).1
  calc
    _ = ∑ u ∈ (meanClass N U).image code, f u := by
      rw [sum_image hinj]
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨_, h₁, h₂, h₃⟩ := hb X hX
      unfold f
      rw [ite_eq_left h₁, h₂, h₃, mul_comm (w X)]
    _ ≤ ∑ u ∈ rows N, f u := by
      refine sum_le_sum_of_subset_of_nonneg him fun u _ _ => ?_
      refine mul_nonneg (mul_nonneg (mul_nonneg (roughWeight_nonneg hR _) ?_)
        (w_nonneg _)) (w_nonneg _)
      split
      · exact roughWeight_nonneg hR _
      · exact le_rfl

theorem mean_link (N U L R k : ℕ) (hU : 100 ≤ U) (hN : 3*U ≤ N) (hN' : N ≤ 4*U)
    (hH : 100*H N ≤ U) (he : Even N) (hL : 25*H N < L) (hh : 1 ≤ H N)
    (hj : 1 ≤ arcWidth N) (hR : 3 ≤ R) (hRH : R ≤ 6*H N) (ho : Odd k)
    (hsize : 128*(R:ℝ)^8 ≤ 2^k) :
    (∑ X ∈ meanClass N U, w X) * ((H N:ℝ)/8) -
      ∑ X ∈ meanClass N U, w X * ((scaleM R)^2 * ((R:ℝ)^k)^2 *
        apCost N L (12*R^k) (arcWidth N) ((X-12*H N)/H N)) ≤
    boxSum N (roughWeight R) (fun u => if u ∈ meanBand U then roughWeight R u else 0) w w := by
  have hn₂ : 2 ≤ N := (by decide : 2 ≤ 100).trans (hU.trans (by omega))
  refine le_trans ?_ (mean_link_rows N U R hN hN' hH hR)
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨h2, h3, ha2, ha3⟩ := mean_class he hX
  obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp (mem_filter.mp hX).1
  have hx : 30*H N ≤ X := by omega
  have hXN : X ≤ N := by omega
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left (mean_count N X (H N) R k hR hRH ho hsize hx hXN
    h2 h3 ha2 ha3 _ (apCost_nonneg _ _ _ _ _) ?_) (w_nonneg _)
  exact mean_residues N L (arcWidth N) (12*R^k) ((X-12*H N)/H N) X R k hn₂ hj
    le_rfl (mean_link_window hL hh hXN) (by omega) hh hR h2 h3 (meanBans N X)
    (fun p hp z hz => mean_unit N X p (mem_filter.mp hp).2 h2 h3 z hz)

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

/- Adapted from mix_packet for the larger modulus and independent sieve depth. -/
private theorem mean_packet_base {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L R k : ℕ, L ≤ 50 * H N → 12 * (R : ℝ)^k ≤ arcScale N →
      (Real.log N)^3 * ((R : ℝ)^k)^2 *
        (∑ t ∈ range (N / H N + 1), apCost N L (12*R^k) (arcWidth N) t) ≤ ε * N := by
  let V := max 1 (1 / ε)
  filter_upwards [eventually_height, scale_bounds, scale_tendsto.eventually_ge_atTop 1000,
    scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C), scale_tendsto.eventually_ge_atTop V]
    with N hn hb ht hC hv
  intro L R k hL hm_p
  let T := arcScale N
  let D := 12 * R^k
  let P := (R : ℝ)^k
  obtain ⟨hn, hn2, hh⟩ := hn
  obtain ⟨_, hj, hj', hx, hx', _, _, _, _, _, hh', hs, hjt, hq⟩ := hb
  have hV : 1 ≤ V := le_max_left _ _
  have ht' : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 1000).trans ht
  have hhn : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by omega)
  have hD : (D : ℝ) ≤ T := by unfold D; push_cast; exact hm_p
  have hd : D ≤ N := by
    have hTN : T ≤ (N : ℝ) := Real.rpow_le_self_of_one_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    exact_mod_cast hD.trans hTN
  have hP : P ≤ T := by
    change 12 * P ≤ T at hm_p
    linarith only [hm_p, show 0 ≤ P by unfold P; positivity]
  have hD4 := hD.trans (le_self_pow₀ ht' (by decide : 4 ≠ 0))
  have hcost := sum_apCost N L D (arcWidth N) hL hh hn2 hd hj hj' C hc hms
  have hpay := pay_packet ht hhn hh' (Nat.cast_nonneg D) hD4 (by positivity) hq
    hx hx' (Nat.cast_pos.mpr hj) hjt hs hC hV hv
  have hfactor : V * ((Real.log N)^3 * P^2) ≤ V * ((D : ℝ) + 65 * (H N : ℝ) * (T^8 / H N)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hV])
    calc
      _ ≤ T^3 * T^2 := mul_le_mul (pow_le_pow_left₀ (by linarith) hx' _)
        (pow_le_pow_left₀ (by unfold P; positivity) hP _) (sq_nonneg _) (by positivity)
      _ ≤ T^8 := by rw [← pow_add]; exact pow_le_pow_right₀ ht' (by decide)
      _ ≤ _ := by
        have hpos : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh
        rw [mul_assoc, mul_div_cancel₀ _ hpos.ne']
        linarith only [Nat.cast_nonneg (α := ℝ) D, show 0 ≤ T^8 by positivity]
  have htotal := (mul_le_mul hfactor hcost
    (sum_nonneg fun t _ => apCost_nonneg _ _ _ _ _) ((by unfold P; positivity :
      0 ≤ V * ((Real.log N)^3 * P^2)).trans hfactor)).trans hpay
  have hv' : 1 ≤ ε * V := (div_le_iff₀' he).mp (le_max_right _ _)
  let U := (Real.log N)^3 * P^2 * (∑ t ∈ range (N / H N + 1), apCost N L D (arcWidth N) t)
  have hu : 0 ≤ U := mul_nonneg (by positivity) (sum_nonneg fun t _ => apCost_nonneg _ _ _ _ _)
  refine (le_mul_of_one_le_left hu hv').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    unfold U
    rw [← mul_assoc]
    exact htotal.trans (div_le_self (Nat.cast_nonneg _) (by norm_num))) he.le

private theorem mean_row_sum (N U : ℕ) (h₁ : 3*U ≤ N) (h₂ : N ≤ 4*U)
    (hH : 100*H N ≤ U) (hh : 1 ≤ H N) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ X ∈ meanClass N U, f ((X - 12*H N) / H N)) ≤
      (∑ t ∈ range (N / H N + 1), f t) * (H N : ℝ) := by
  let u := fun X : ℕ => N + 12*H N - X
  have hu (X : ℕ) (hX : X ∈ meanClass N U) :
      N - 7*U/4 < X ∧ X ≤ N - 3*U/2 := mem_Ioc.mp (mem_filter.mp hX).1
  have hi : Set.InjOn u (meanClass N U : Set ℕ) := by
    intro X hX Y hY he
    unfold u at he
    have := hu X hX
    have := hu Y hY
    omega
  have hsub : (meanClass N U).image u ⊆ rows N := by
    intro v hv
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hv
    have := hu X hX
    unfold u
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine le_trans ?_ (mix_row_sum N hh f hf)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun X hX => by
    have := hu X hX
    rw [show N - u X = X - 12*H N by unfold u; omega])

theorem mean_packet {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (U L R k : ℕ), 3*U ≤ N → N ≤ 4*U → 100*H N ≤ U →
      L ≤ 50*H N → 12 * (R : ℝ)^k ≤ arcScale N → scaleM R ≤ Real.log N → 3 ≤ R →
      (∑ X ∈ meanClass N U, w X * ((scaleM R)^2 * ((R : ℝ)^k)^2 *
        apCost N L (12*R^k) (arcWidth N) ((X - 12*H N) / H N))) ≤ ε * N * (H N : ℝ) := by
  filter_upwards [mean_packet_base hc hms he, eventually_height] with N hpacket hn
  intro U L R k h₁ h₂ hH hL hT hscale hR
  let F := apCost N L (12*R^k) (arcWidth N)
  have hF (t : ℕ) : 0 ≤ F t := apCost_nonneg _ _ _ _ _
  have hX := Real.log_natCast_nonneg N
  have hs : 0 ≤ scaleM R := zero_le_one.trans (scaleM_bound R hR).1
  calc
    _ ≤ ∑ X ∈ meanClass N U, (Real.log N)^3 * ((R : ℝ)^k)^2 * F ((X - 12*H N) / H N) := by
      refine sum_le_sum fun X hx => ?_
      have hlog : w X ≤ Real.log N := by
        unfold w
        split
        next hp =>
          exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
            (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hx).1).2.trans (Nat.sub_le _ _))
        next => exact hX
      have h₃ := hF ((X - 12*H N) / H N)
      calc
        _ ≤ Real.log N * ((Real.log N)^2 * ((R : ℝ)^k)^2 * F ((X - 12*H N) / H N)) := by
          exact mul_le_mul hlog (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hscale 2) (sq_nonneg _)) h₃)
            (mul_nonneg (by positivity) h₃) hX
        _ = _ := by ring
    _ ≤ (Real.log N)^3 * ((R : ℝ)^k)^2 *
        ((∑ t ∈ range (N / H N + 1), F t) * (H N : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mean_row_sum N U h₁ h₂ hH hn.2.2 F hF) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpacket L R k hL hT) (Nat.cast_nonneg _)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def meanDelta : ℝ := 1/(2048 * Real.exp 240)

theorem meanDelta_pos : 0 < meanDelta := by unfold meanDelta; positivity

private theorem compare_rough_cut {R M : ℕ} (hR : 3 ≤ R)
    (hsub : R ≤ M) (hc : scaleM M ≤ Real.exp 240 * scaleM R) (v : ℕ) :
    roughWeight M v ≤ Real.exp 240 * roughWeight R v := by
  by_cases h : ∀ p ∈ primesTo M, (v:ZMod p) ≠ 0
  · have ht : primesTo R ⊆ primesTo M := filter_subset_filter _ (Icc_subset_Icc_right hsub)
    rwa [roughWeight, roughWeight, ite_eq_left h, ite_eq_left (fun p hp => h p (ht hp))]
  · rw [show roughWeight M v = 0 from ite_eq_right h]
    exact mul_nonneg (Real.exp_pos _).le (roughWeight_nonneg hR _)

set_option maxHeartbeats 1000000 in
theorem mean_main {C : ℝ} (hc : 0 < C) (hms : WindowMS C) :
    ∀ᶠ U : ℕ in atTop, ∀ N : ℕ, 3*U ≤ N → N ≤ 4*U → Even N →
      meanDelta * N * H N ≤ boxSum N w
        (fun u => if u ∈ meanBand U then roughWeight (expCut (U^10)) u else 0) w w := by
  filter_upwards [mean_sizes, mean_height_large, eventually_ge_atTop 100,
    mean_top (mean_packet hc hms (show (0:ℝ) < 1/1024 by norm_num)),
    mean_top scale_bounds, mean_top eventually_height, mean_top expCut_three,
    mean_top (mixed_pass meanDelta meanDelta_pos), mean_mass]
    with U hsize hheight hu hp hs hh hr hpass hm
  intro N hn hn' he
  let R := expCut (U^10)
  let k := mixDepth (U^10)
  let A := fun u => if u ∈ meanBand U then roughWeight R u else 0
  let g := roughWeight (expCut N)
  obtain ⟨hR, htail, hscale, hRH, hcap, hsub, hratio⟩ := hsize N hn hn'
  have hH := hheight N hn hn'
  have hH' := (hh N hn).2.2
  have hR' := hr N hn
  have hA (u : ℕ) : 0 ≤ A u := by
    unfold A
    split
    · exact roughWeight_nonneg hR _
    · exact le_rfl
  have hA' : ∀ u ≤ N, |A u| ≤ Real.log N := by
    intro u _
    rw [abs_of_nonneg (hA u)]
    unfold A
    split
    · unfold roughWeight
      split
      · exact hcap
      · exact Real.log_natCast_nonneg N
    · exact Real.log_natCast_nonneg N
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have hm' : (1/1024 : ℝ) * N * H N ≤ boxSum N (roughWeight R) A w w := by
    obtain ⟨L,hL,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (25 * H N) (by omega)
    have hL' : L ≤ 50 * H N := by omega
    have hlink := mean_link N U L R k hu hn hn' hH he h₁ hH' (hs N hn).2.1 hR hRH (mix_odd _) htail
    have herr := hp N hn U L R k hn hn' hH hL' hscale hcap hR
    have hmass := mul_le_mul_of_nonneg_right (hm N hn hn') (by positivity : 0 ≤ (H N:ℝ)/8)
    have hnu : (N:ℝ) ≤ 4 * U := by exact_mod_cast hn'
    refine le_trans ?_ hlink
    linarith only [hmass,herr,mul_le_mul_of_nonneg_right hnu (Nat.cast_nonneg (α := ℝ) (H N))]
  have hle : boxSum N (roughWeight R) A w w ≤ Real.exp 240 * boxSum N g A w w := by
    unfold boxSum
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (compare_rough_cut hR' hsub hratio v) (hA u))
      (w_nonneg _)) (w_nonneg _)
  have hbase : 2 * (meanDelta * N * H N) ≤ boxSum N g A w w := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos 240)
    refine le_trans ?_ (hm'.trans hle)
    unfold meanDelta
    field_simp
    linarith
  have ht := (abs_le.mp (hpass N hn A w w hA' hw hw).1).1
  change meanDelta * N * H N ≤ boxSum N w A w w
  unfold g at hbase
  linarith only [hbase, ht]

end BilateralAnchor
