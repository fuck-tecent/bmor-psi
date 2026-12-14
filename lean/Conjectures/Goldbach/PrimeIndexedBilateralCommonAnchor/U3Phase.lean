import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelPrimes
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseEnergy
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Inverse

open Filter

namespace BilateralAnchor

noncomputable def expCut (N : ℕ) := MrtTt2018.roughQ (2 * H N + 1)

theorem expCut_three : ∀ᶠ N : ℕ in atTop, 3 ≤ expCut N := by
  have hp := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have ht : Tendsto H atTop atTop :=
    tendsto_nat_floor_atTop.comp (hp.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hu : Tendsto (fun N => 2 * H N + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by omega) ht
  have hc : Tendsto expCut atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (hp.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hu))))
  exact hc.eventually_ge_atTop 3

private theorem expCut_parameters : ∀ᶠ N : ℕ in atTop,
    let X := Real.log N
    let Y := X ^ (1 / 10 : ℝ)
    3 ≤ expCut N ∧ 1 ≤ X ∧ 1000 ≤ Y ∧ Real.log (expCut N) ≤ Y ∧
      Real.log X ≤ 1 / 2000 * Y ∧ 100 * Y^2 ≤ X ^ (1 / 4 : ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hq := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2000 by norm_num)
  filter_upwards [expCut_three, eventually_height, ht.eventually_ge_atTop 1,
    (hp.comp ht).eventually_ge_atTop 1000, (hq.comp ht).eventually_ge_atTop 100,
    ht.eventually hsmall] with N hR hN hx hy hz hsm
  let X := Real.log N
  let Y := X ^ (1 / 10 : ℝ)
  change 1 ≤ X at hx
  change 1000 ≤ Y at hy
  change 100 ≤ X ^ (1 / 20 : ℝ) at hz
  refine ⟨hR, hx, hy, ?_, ?_, ?_⟩
  · have hR' : (0 : ℝ) < expCut N := by exact_mod_cast (show 0 < expCut N by omega)
    have hn : 2 * H N + 1 ≤ N := by have := hN.1; omega
    calc
      _ ≤ Real.log (Real.exp ((Real.log (2 * H N + 1 : ℕ)) ^ (1 / 10 : ℝ))) :=
        Real.log_le_log hR' (Nat.floor_le (Real.exp_pos _).le)
      _ = _ := Real.log_exp _
      _ ≤ Y := Real.rpow_le_rpow (Real.log_natCast_nonneg _)
        (Real.log_le_log (by positivity) (by exact_mod_cast hn)) (by norm_num)
  · change ‖Real.log X‖ ≤ 1 / 2000 * ‖Y‖ at hsm
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg (by linarith : 0 ≤ Y)] using hsm
  · have hx' : 0 < X := by linarith
    refine (mul_le_mul_of_nonneg_right hz (sq_nonneg Y)).trans_eq ?_
    change X ^ (1 / 20 : ℝ) * Y^2 = X ^ (1 / 4 : ℝ)
    unfold Y
    rw [sq, ← Real.rpow_add hx', ← Real.rpow_add hx']
    norm_num

theorem cap_expCut : ∀ᶠ N : ℕ in atTop, cap N (expCut N) = Real.log N := by
  filter_upwards [expCut_parameters] with N h
  obtain ⟨hR, hx, hy, hr, _, hz⟩ := h
  have hr' := Real.log_natCast_nonneg (expCut N)
  apply max_eq_left
  calc
    scaleM (expCut N) ≤ 16 * (1 + Real.log (expCut N)) ^ 2 := scaleM_log _ hR
    _ ≤ 16 * (1 + (Real.log N) ^ (1 / 10 : ℝ)) ^ 2 := by gcongr
    _ ≤ 100 * ((Real.log N) ^ (1 / 10 : ℝ)) ^ 2 := by nlinarith
    _ ≤ (Real.log N) ^ (1 / 4 : ℝ) := hz
    _ ≤ Real.log N := Real.rpow_le_self_of_one_le hx (by norm_num)

/-- Adapted from `cutoff_bounds` in the bilateral anchor sieve. The factor
eight in the truncation order absorbs the cube of the larger sieve level. -/
theorem expCut_bounds_strong : ∀ᶠ N : ℕ in atTop,
    let R := expCut N
    let k := 8 * ⌊(Real.log N) ^ (1 / 10 : ℝ)⌋₊
    3 ≤ R ∧ 128 * (R : ℝ)^3 * (Real.log N)^3 ≤ (2 : ℝ)^k ∧
      100000 * ((R : ℝ)^k * R) * (Real.log N)^3 ≤
        Real.exp ((Real.log N)^(1 / 4 : ℝ) / 10) := by
  filter_upwards [expCut_parameters] with N hp
  obtain ⟨hR, hx, hy, hrlog, hlog, hsq⟩ := hp
  let X := Real.log N
  let Y := X ^ (1 / 10 : ℝ)
  let k := 8 * ⌊Y⌋₊
  let R := expCut N
  change 1000 ≤ Y at hy
  change Real.log R ≤ Y at hrlog
  change Real.log X ≤ 1 / 2000 * Y at hlog
  change 100 * Y ^ 2 ≤ X ^ (1 / 4 : ℝ) at hsq
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < expCut N by omega)
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one hx
  have hY : 0 ≤ Y := by linarith
  have hkhi : (k : ℝ) ≤ 8 * Y := by
    unfold k
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hY) (by norm_num)
  have hklo : 8 * Y < (k : ℝ) + 8 := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one Y]
  change 3 ≤ R ∧ 128 * (R : ℝ)^3 * X^3 ≤ (2 : ℝ)^k ∧
    100000 * ((R : ℝ)^k * R) * X^3 ≤ Real.exp (X ^ (1 / 4 : ℝ) / 10)
  refine ⟨hR, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      linarith
    have h128 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128)
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
  · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    have hprod : (k : ℝ) * Real.log R ≤ (8 * Y) * Y :=
      (mul_le_mul_of_nonneg_left hrlog (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hkhi hY)
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)
    nlinarith [mul_le_mul_of_nonneg_left hy hY]

theorem expCut_bounds : ∀ᶠ N : ℕ in atTop,
    let R := expCut N
    let k := 8 * ⌊(Real.log N) ^ (1 / 10 : ℝ)⌋₊
    3 ≤ R ∧ 128 * (R : ℝ)^3 * (Real.log N)^3 ≤ (2 : ℝ)^k ∧
      100000 * ((R : ℝ)^k * R) * (Real.log N)^3 ≤ Real.exp ((Real.log N)^(1 / 4 : ℝ)) := by
  filter_upwards [expCut_bounds_strong] with N h
  exact ⟨h.1, h.2.1, h.2.2.trans (Real.exp_le_exp.mpr
    (div_le_self (by positivity) (by norm_num)))⟩

end BilateralAnchor

open Finset

namespace BilateralAnchor

open MrtTt2018

private lemma cup_u2 {P : ℕ} [NeZero P] (g : ZMod P → ℝ) :
    u2NormPow4 (fun x => (g x : ℂ)) =
      (P : ℝ)⁻¹ ^ 3 * ∑ k : ZMod P, (∑ x : ZMod P, derivStep g k x)^2 := by
  unfold u2NormPow4
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => derivStep g k x * derivStep g k y)]
  refine sum_congr rfl fun z _ => ?_
  change g x * g (x + k) * g (x + z) * g (x + k + z) =
    g x * g (x + k) * (g (x + z) * g (x + z + k))
  rw [add_right_comm x k z, mul_assoc (g x * g (x + k))]

/-- The two conventions differ by the fourth power of the group order. -/
theorem cube8_u3 {P : ℕ} [NeZero P] (g : ZMod P → ℝ) :
    cube8 g = u3NormPow8 (fun x => (g x : ℂ)) * (P : ℝ)^4 := by
  have he (h : ZMod P) : diffOp h (fun x => (g x : ℂ)) =
      fun x => (derivStep g h x : ℂ) := by
    funext x
    simp [diffOp, derivStep]
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [u3NormPow8_eq_avg_u2]
  simp only [he, cup_u2, ← mul_sum]
  unfold cube8
  field_simp

private lemma cup_reindex {H L : ℕ} [NeZero L] (hL : 10 * H < L)
    (s : ℕ) (f : ZMod L → ℝ) (hf : ∀ z, f z ≠ 0 → (z + s).val ≤ 2 * H) :
    (∑ z, f z) = ∑ i ∈ Icc 0 (2 * H), f ((i : ZMod L) - s) := by
  let F := fun i : ℕ => (i : ZMod L) - s
  let A := Icc 0 (2 * H)
  have hinj : Set.InjOn F A := by
    intro x hx y hy hxy
    have hx' : x < L := (mem_Icc.mp hx).2.trans_lt (by omega)
    have hy' : y < L := (mem_Icc.mp hy).2.trans_lt (by omega)
    have he := congrArg ZMod.val (sub_left_inj.mp (show (x : ZMod L) - s = y - s from hxy))
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at he
  calc
    _ = ∑ z ∈ A.image F, f z := by
      symm
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      by_contra hn
      apply hz
      refine mem_image.mpr ⟨(z + s).val, mem_Icc.mpr ⟨Nat.zero_le _, hf z hn⟩, ?_⟩
      rw [show F (z + s).val = ((z + s).val : ZMod L) - s by rfl,
        ZMod.natCast_zmod_val, add_sub_cancel_right]
    _ = _ := sum_image hinj

private lemma cup_val {H L : ℕ} [NeZero L] (g : ℕ → ℝ) (z : ZMod L)
    (hz : onBand H L g z ≠ 0) : H < z.val ∧ z.val ≤ 2 * H := by
  by_contra h
  exact hz (ite_eq_right h)

private lemma cup_shift {H L : ℕ} [NeZero L] (hL : 10 * H < L)
    (g : ℕ → ℝ) (x t : ZMod L)
    (hx : onBand H L g x ≠ 0) (hxt : onBand H L g (x + t) ≠ 0) :
    (t + H).val ≤ 2 * H := by
  obtain ⟨hx₁,hx₂⟩ := cup_val g x hx
  obtain ⟨ht₁,ht₂⟩ := cup_val g (x + t) hxt
  have he : t + H = (((x + t).val + H - x.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega : x.val ≤ (x + t).val + H), Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  rw [he, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma cup_value {H L : ℕ} [NeZero L] (hL : 10 * H < L)
    (g : ℕ → ℝ) (x d : ℕ) (hx : x ≤ 6 * H) (hd : d ≤ 2 * H) :
    onBand H L g ((x : ZMod L) - d) =
      if H + d < x ∧ x ≤ 2 * H + d then g (x - d) else 0 := by
  by_cases h : H + d < x ∧ x ≤ 2 * H + d
  · rw [ite_eq_left h, ← Nat.cast_sub (by omega : d ≤ x), onBand,
      ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right h]
    by_contra hz
    obtain ⟨hz₁,hz₂⟩ := cup_val g _ hz
    have he : (((x : ZMod L) - d).val + d : ℕ) = x := by
      have hcast : ((((x : ZMod L) - d).val + d : ℕ) : ZMod L) = (x : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

private def cupEntry (H : ℕ) (g : ℕ → ℝ) (x d : ℕ) : ℝ :=
  if H + d < x ∧ x ≤ 2 * H + d then g (x - d) else 0

private lemma cup_quad {H L : ℕ} [NeZero L] (hL : 10 * H < L)
    (g : ℕ → ℝ) (i j x : ℕ) (hi : i ≤ 2 * H) (hj : j ≤ 2 * H) (hx : x ≤ 2 * H) :
    derivStep (derivStep (onBand H L g) ((i : ZMod L) - H)) ((j : ZMod L) - H) x =
      cupEntry H g x 0 * cupEntry H g (x + i) H *
        (cupEntry H g (x + j) H * cupEntry H g (x + j + i) (2 * H)) := by
  have hz : onBand H L g x = cupEntry H g x 0 := by
    simpa only [Nat.cast_zero, sub_zero, cupEntry] using cup_value hL g x 0 (by omega) (by omega)
  have h₁ : (x : ZMod L) + (i - (H : ZMod L)) = ((x + i : ℕ) : ZMod L) - H := by
    push_cast
    abel
  have h₂ : (x : ZMod L) + (j - (H : ZMod L)) = ((x + j : ℕ) : ZMod L) - H := by
    push_cast
    abel
  have h₃ : (x : ZMod L) + (j - (H : ZMod L)) + (i - (H : ZMod L)) =
      ((x + j + i : ℕ) : ZMod L) - ((2 * H : ℕ) : ZMod L) := by
    push_cast
    ring
  simp only [derivStep]
  rw [h₃, h₁, h₂, hz, cup_value hL g (x + i) H (by omega) (by omega),
    cup_value hL g (x + j) H (by omega) (by omega),
    cup_value hL g (x + j + i) (2 * H) (by omega) (by omega)]
  rfl

private lemma cup_shifts {H L : ℕ} [NeZero L] (hL : 10 * H < L)
    (g : ℕ → ℝ) (h k : ZMod L)
    (hs : (∑ x : ZMod L, derivStep (derivStep (onBand H L g) h) k x)^2 ≠ 0) :
    (h + H).val ≤ 2 * H ∧ (k + H).val ≤ 2 * H := by
  rw [sq] at hs
  have hs' := left_ne_zero_of_mul hs
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hs'
  simp only [derivStep] at hx
  have hx₀ := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  exact ⟨cup_shift hL g x h hx₀ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)),
    cup_shift hL g x k hx₀ (left_ne_zero_of_mul (right_ne_zero_of_mul hx))⟩

private lemma cup_unwrap {H L : ℕ} [NeZero L] (hL : 10 * H < L) (g : ℕ → ℝ) :
    cube8 (onBand H L g) =
      ∑ i ∈ Icc 0 (2 * H), ∑ j ∈ Icc 0 (2 * H),
        (∑ x ∈ Icc 0 (2 * H), cupEntry H g x 0 * cupEntry H g (x + i) H *
          (cupEntry H g (x + j) H * cupEntry H g (x + j + i) (2 * H)))^2 := by
  let f := onBand H L g
  let F := fun h k : ZMod L => (∑ x : ZMod L, derivStep (derivStep f h) k x)^2
  have hh (h : ZMod L) (h' : (∑ k : ZMod L, F h k) ≠ 0) : (h + H).val ≤ 2 * H := by
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h'
    exact (cup_shifts hL g h k hk).1
  change (∑ h : ZMod L, ∑ k : ZMod L, F h k) = _
  rw [cup_reindex hL H _ hh]
  refine sum_congr rfl fun i hi => ?_
  let h := (i : ZMod L) - H
  rw [cup_reindex hL H (F h) (fun k hk => (cup_shifts hL g h k hk).2)]
  refine sum_congr rfl fun j hj => ?_
  let k := (j : ZMod L) - H
  have hx (x : ZMod L) (hx' : derivStep (derivStep f h) k x ≠ 0) :
      (x + ((0 : ℕ) : ZMod L)).val ≤ 2 * H := by
    rw [Nat.cast_zero, add_zero]
    exact (cup_val g x (left_ne_zero_of_mul (left_ne_zero_of_mul hx'))).2
  unfold F
  rw [cup_reindex hL 0 _ hx]
  refine congrArg (fun r : ℝ => r ^ 2) (sum_congr rfl fun x hx' => ?_)
  rw [Nat.cast_zero, sub_zero]
  exact cup_quad hL g i j x (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 (mem_Icc.mp hx').2

/-- A band of height H has the same unnormalized cube sum on all sufficiently
large cyclic groups. No primality hypothesis is needed. -/
theorem cube8_change_modulus (H L P : ℕ) [NeZero L] [NeZero P]
    (hL : 10 * H < L) (hP : 10 * H < P) (g : ℕ → ℝ) :
    cube8 (onBand H L g) = cube8 (onBand H P g) := by
  rw [cup_unwrap hL, cup_unwrap hP]

theorem cube_transfer (H N P : ℕ) [NeZero P] (hN : 10 * H < N) (hP : 10 * H < P)
    (g : ℕ → ℝ) :
    cube8 (onBand H (N + 1) g) =
      u3NormPow8 (fun x => (onBand H P g x : ℂ)) * (P : ℝ)^4 := by
  rw [cube8_change_modulus H (N + 1) P (by omega) hP, cube8_u3]

end BilateralAnchor

namespace BilateralAnchor

open Finset MrtTt2018

theorem cube8_div {P : ℕ} [NeZero P] (g : ZMod P → ℝ) (X : ℝ) :
    cube8 (fun z => g z / X) = cube8 g / X^8 := by
  have he (h k x : ZMod P) :
      derivStep (derivStep (fun z => g z / X) h) k x =
      derivStep (derivStep g h) k x / X^4 := by
    simp only [derivStep, div_mul_div_comm]
    ring
  unfold cube8
  simp only [he, ← sum_div, div_pow, ← pow_mul]

private theorem phase_large {P : ℕ} [NeZero P] (g : ZMod P → ℝ)
    (H X : ℝ) (hX : 10^4 ≤ X) (hp : (P : ℝ) ≤ 20 * H)
    (hbig : H^4 < X^25 * cube8 g) :
    ((X^6)⁻¹)^8 ≤ u3NormPow8 (fun z => ((g z / X : ℝ) : ℂ)) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hx : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hpow : (P : ℝ)^4 ≤ H^4 * X^15 := by
    calc
      _ ≤ (20 * H)^4 := pow_le_pow_left₀ hP.le hp 4
      _ = H^4 * 20^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by norm_num) (by linarith : 20 ≤ X) 4).trans
          (pow_le_pow_right₀ hx (by norm_num : 4 ≤ 15))) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hP 4)
  rw [← cube8_u3 (fun z => g z / X), cube8_div]
  calc
    _ = (P : ℝ)^4 / X^48 := by rw [inv_pow, ← pow_mul, mul_comm]; rfl
    _ ≤ H^4 * X^15 / X^48 := div_le_div_of_nonneg_right hpow (by positivity)
    _ = H^4 / X^25 / X^8 := by field_simp
    _ ≤ cube8 g / X^8 := div_le_div_of_nonneg_right
      ((div_le_iff₀' (by positivity : 0 < X^25)).mpr hbig.le) (by positivity)

private theorem phase_uniform {P : ℕ} [NeZero P] (N R : ℕ) (hX : 10^4 ≤ Real.log N)
    (hN : 10 * H N < N) (hR : 3 ≤ R) (hcap : cap N R = Real.log N)
    (z : ZMod P) :
    ‖((onBand (H N) P (fun n => w n - roughWeight R n) z / Real.log N : ℝ) : ℂ)‖ ≤ 1 := by
  have hx : 0 < Real.log N := by linarith
  have hs : scaleM R ≤ Real.log N := (le_max_right _ _).trans hcap.le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx, div_le_one hx]
  unfold onBand
  split
  next h =>
    have hw : w z.val ≤ Real.log N := by
      unfold w
      split
      next hp =>
        exact Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast (show z.val ≤ N by omega))
      next => exact hx.le
    have hr : roughWeight R z.val ≤ Real.log N := by
      unfold roughWeight
      split
      · exact hs
      · exact hx.le
    rw [abs_le]
    constructor <;> linarith [w_nonneg z.val, roughWeight_nonneg hR z.val]
  next => simpa using hx.le

private theorem phase_sum {P : ℕ} [NeZero P] (h : ℕ) (hp : 2*h < P) (g : ℕ → ℝ)
    (X : ℝ) (a b : ZMod P → ℂ) :
    (∑ x : ZMod P, ((onBand h P g x / X : ℝ) : ℂ) * a x * b x) =
      (X : ℂ)⁻¹ * ∑ n ∈ Ioc h (2*h), (g n : ℂ) * a n * b n := by
  let S := (univ : Finset (ZMod P)).filter (fun x => h < x.val ∧ x.val ≤ 2*h)
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (by
    intro x hx hx'
    have hbad : ¬ (h < x.val ∧ x.val ≤ 2*h) := fun ht => hx' (mem_filter.mpr ⟨hx,ht⟩)
    simp [onBand, hbad]), mul_sum]
  apply sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod P))
  · exact fun x hx => mem_Ioc.mpr (mem_filter.mp hx).2
  · intro n hn
    apply mem_filter.mpr
    rw [ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hp)]
    exact ⟨mem_univ _, mem_Ioc.mp hn⟩
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun n hn => ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hp)
  · intro x hx
    rw [onBand, ite_eq_left (mem_filter.mp hx).2, ZMod.natCast_zmod_val, Complex.ofReal_div]
    ring

/-- A large cube sum forces a locally quadratic correlation on the original
step interval, before normalizing its weights. -/
theorem u3_phase (N R P : ℕ) [NeZero P] (hX : 10^4 ≤ Real.log N)
    (hN : 10 * H N < N) (hR : 3 ≤ R) (hcap : cap N R = Real.log N)
    (hp : P.Prime) (hlo : 10 * H N < P) (hhi : P ≤ 20 * H N)
    (hbig : (H N : ℝ)^4 < (Real.log N)^25 *
      cube8 (onBand (H N) (N+1) (fun n => w n - roughWeight R n))) :
    let δ := ((Real.log N)^6)⁻¹
    ∃ (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
      (S.card : ℝ) ≤ inverseCost δ ∧ Real.exp (-inverseCost δ) ≤ ρ ∧ ρ ≤ 1 / 128 ∧
      IsRegularBohr S ρ ∧ IsLocQuad S ρ φ ∧
      (H N : ℝ) * Real.exp (-inverseCost δ) ≤
        ‖∑ n ∈ Ioc (H N) (2 * H N), ((w n - roughWeight R n : ℝ) : ℂ) *
          (bohrCutoff S ρ (1 / (200 * ((S.card : ℝ) + 1))) ((n : ZMod P) - t) : ℂ) *
          eR (φ ((n : ZMod P) - t))‖ := by
  let X := Real.log N
  let δ := (X^6)⁻¹
  let g := fun n => w n - roughWeight R n
  let f := fun z : ZMod P => ((onBand (H N) P g z / X : ℝ) : ℂ)
  have hx : 1 ≤ X := by unfold X; linarith
  have hx' : 0 < X := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  have hp' : (0 : ℝ) < P := Nat.cast_pos.mpr hp.pos
  have hp3 : 3 ≤ P := by omega
  have hf : ∀ z, ‖f z‖ ≤ 1 := phase_uniform N R hX hN hR hcap
  have hu : δ^8 ≤ u3NormPow8 f := by
    apply phase_large (onBand (H N) P g) (H N) X hX
      (by exact_mod_cast hhi)
    rwa [← cube8_change_modulus (H N) (N+1) P (by omega) hlo]
  obtain ⟨S, ρ, φ, t, hs, hr, hr', hreg, hq, hc⟩ :=
    quantitative_u3_inverse hδ hδ' hp hp3 f hf hu
  refine ⟨S, ρ, φ, t, hs, hr, hr', hreg, hq, ?_⟩
  let A := fun z : ZMod P => (bohrCutoff S ρ (1 / (200 * ((S.card : ℝ) + 1))) (z - t) : ℂ)
  let B := fun z : ZMod P => eR (φ (z - t))
  have he : (∑ x : ZMod P, f x * A x * B x) =
      (X : ℂ)⁻¹ * ∑ n ∈ Ioc (H N) (2 * H N), (g n : ℂ) * A n * B n :=
    phase_sum (H N) (by omega) g X A B
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx'] at hc
  have hl := (le_inv_mul_iff₀ hx').mp ((le_inv_mul_iff₀ hp').mp hc)
  have hh : (H N : ℝ) ≤ P := by exact_mod_cast (by omega : H N ≤ P)
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans
    ((le_mul_of_one_le_left (by positivity) hx).trans hl)

end BilateralAnchor

namespace BilateralAnchor
open Filter Finset MrtTt2018

noncomputable def corrCost (N : ℕ) := inverseCost (((Real.log N)^6)⁻¹)

def PhaseTest : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ (P : ℕ) (_ : Fact P.Prime),
    10 * H N < P ∧ P ≤ 20 * H N ∧
    ∀ (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
      (S.card : ℝ) ≤ corrCost N → Real.exp (-corrCost N) ≤ ρ → ρ ≤ 1 / 128 →
      IsLocQuad S ρ φ →
      ‖∑ n ∈ Ioc (H N) (2 * H N), ((w n - roughWeight (expCut N) n : ℝ) : ℂ) *
        (bohrCutoff S ρ (1 / (200 * ((S.card : ℝ) + 1))) ((n : ZMod P) - t) : ℂ) *
        eR (φ ((n : ZMod P) - t))‖ < (H N : ℝ) * Real.exp (-corrCost N)

theorem phase_to_cube (hp : PhaseTest) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^25 *
      cube8 (onBand (H N) (N+1) (fun n => w n - roughWeight (expCut N) n)) ≤ (H N : ℝ)^4 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp, expCut_three, cap_expCut, eventually_height, ht.eventually_ge_atTop (10^4)]
    with N h hR hcap hn hX
  obtain ⟨P, hprime, hlo, hhi, hphase⟩ := h
  by_contra! hbig
  obtain ⟨S, ρ, φ, t, hs, hr, hr', -, hq, hc⟩ :=
    u3_phase N (expCut N) P hX (by omega) hR hcap hprime.out hlo hhi hbig
  exact (hphase S ρ φ t hs hr hr' hq).not_ge hc

end BilateralAnchor
