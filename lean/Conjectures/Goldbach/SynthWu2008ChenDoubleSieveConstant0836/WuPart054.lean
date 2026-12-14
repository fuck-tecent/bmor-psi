import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart052

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayMainEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def directPayMainLoss (κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x : ℝ)
    (a : ℤ) (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) : ℝ :=
  ((Ccoeff*x^ρ)*(Ccoeff*x^ρ))^2 * (Cnonzero * (Ca * (a.natAbs : ℝ)^δ)) *
    (16*(2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2)^κ *
    Real.sqrt (Cτ*Cjoint) *
    (mainRestrictedMax a K.1.2.1 (2^(j 2+1)) (F/K.1.1)
      (2^(j 0+1)) (2^(j 4+1)) : ℝ)^δ *
    Real.sqrt (1+Real.log ((2 : ℝ)^(j 4+1)))

theorem directPayMainLoss_nonneg (κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x : ℝ)
    (a : ℤ) (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ)
    (hC : 0 ≤ Cnonzero) (hCa : 0 ≤ Ca) :
    0 ≤ directPayMainLoss κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a K F j := by
  unfold directPayMainLoss
  positivity

theorem directPayMain_mean_le (δ Cτ Cjoint : ℝ) (a : ℤ) (K : WExtractedKey)
    (F : ℕ) (j : Fin 5 → ℕ) {T : ℝ}
    (hCτ : 0 ≤ Cτ) (hCjoint : 0 ≤ Cjoint) (_hT : 0 ≤ T) (hF : (F : ℝ) ≤ 2*T) :
    wGramMainJointMean δ Cτ Cjoint a K F j ≤
      64 * (2 : ℝ)^j 3 * (2 : ℝ)^j 2 * T^2 * ((2 : ℝ)^j 4)^2 *
        ((2 : ℝ)^j 0)^2 * Real.sqrt (Cτ*Cjoint) *
        (mainRestrictedMax a K.1.2.1 (2^(j 2+1)) (F/K.1.1)
          (2^(j 0+1)) (2^(j 4+1)) : ℝ)^δ *
        Real.sqrt (1+Real.log ((2 : ℝ)^(j 4+1))) := by
  rw [directPayMain_mean_eq δ Cτ Cjoint a K F j hCτ hCjoint]
  have hm : (F/K.1.1 : ℕ) ≤ F := Nat.div_le_self _ _
  have hm' : ((F/K.1.1 : ℕ) : ℝ) ≤ 2*T := (Nat.cast_le.mpr hm).trans hF
  have hr : ((2^(j 3+1)-1 : ℕ) : ℝ) ≤ 2*(2 : ℝ)^j 3 := by
    have hh := Nat.cast_le (α := ℝ).mpr (Nat.sub_le (2^(j 3+1)) 1)
    push_cast at hh
    simpa only [pow_succ, mul_comm] using hh
  calc
    _ ≤ (2*(2 : ℝ)^j 3) *
      ((2 : ℝ)^(j 2+1) * (2*T)^2 * ((2 : ℝ)^(j 4+1))^2 *
        ((2 : ℝ)^j 0)^2 * Real.sqrt (Cτ*Cjoint) *
        (mainRestrictedMax a K.1.2.1 (2^(j 2+1)) (F/K.1.1)
          (2^(j 0+1)) (2^(j 4+1)) : ℝ)^δ *
        Real.sqrt (1+Real.log ((2 : ℝ)^(j 4+1)))) := by gcongr
    _ = _ := by simp only [pow_succ]; ring

theorem directPayMain_qpow (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 5 → ℕ) :
    ((2^(j 2+1)*(2^(j 3+1)-1)*2^(j 4+1)*2^(j 4+1) : ℕ) : ℝ)^(1/2+κ : ℝ) ≤
    4 * ((2 : ℝ)^j 2)^(1/2 : ℝ) * ((2 : ℝ)^j 3)^(1/2 : ℝ) * (2 : ℝ)^j 4 *
      (16*(2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2)^κ := by
  calc
    _ ≤ (16*(2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2)^(1/2+κ : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (directPayMain_modulus j) (by linarith)
    _ = _ := by
      rw [Real.rpow_add (by positivity)]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)]
      norm_num
      simp [Real.sqrt_eq_rpow]

theorem directPayMain_energy_le (κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x : ℝ)
    (a : ℤ) (R S : ℝ) (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ)
    {T : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ Cnonzero) (hCa : 0 ≤ Ca)
    (hCτ : 0 ≤ Cτ) (hCjoint : 0 ≤ Cjoint) (hT : 0 ≤ T) (hF : (F : ℝ) ≤ 2*T) :
    directJoinedMain κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a R S K F j cap ≤
      256 * directPayMainLoss κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a K F j *
      ((2 : ℝ)^j 0)^2 * ((2 : ℝ)^j 2)^(3/2 : ℝ) * T^2 *
      ((2 : ℝ)^j 3)^(3/2 : ℝ) * ((2 : ℝ)^j 4)^3 *
      ((K.D' : ℝ) + 2*(2 : ℝ)^j 1 /
        ((2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2)) := by
  have hlen : ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap+1 : ℕ) : ℝ) /
      ((2^j 2*2^j 3*2^j 4*2^j 4 : ℕ) : ℝ)) ≤
      (K.D' : ℝ) + 2*(2 : ℝ)^j 1 /
        ((2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2) := by
    have hh := div_le_div_of_nonneg_right (directPayMain_span R S K j cap)
      (show 0 ≤ ((2^j 2*2^j 3*2^j 4*2^j 4 : ℕ) : ℝ) by positivity)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_two, mul_assoc, add_comm] using add_le_add_right hh (K.D' : ℝ)
  have hh := mul_le_mul
    (mul_le_mul_of_nonneg_left
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hlen (show 0 ≤ Cnonzero * (Ca * (a.natAbs : ℝ)^δ) by positivity))
        (directPayMain_qpow κ hκ j) (by positivity) (by positivity))
      (sq_nonneg ((Ccoeff*x^ρ)*(Ccoeff*x^ρ))))
    (directPayMain_mean_le δ Cτ Cjoint a K F j hCτ hCjoint hT hF)
    (wGramMainJointMean_nonneg δ Cτ Cjoint a K F j) (by positivity)
  unfold directJoinedMain wGramDirectMainSubpowerFactor
  apply hh.trans_eq
  unfold directPayMainLoss
  rw [show (3/2 : ℝ) = (1/2 : ℝ)+1 by norm_num,
    Real.rpow_add (by positivity : 0 < (2 : ℝ)^j 2),
    Real.rpow_add (by positivity : 0 < (2 : ℝ)^j 3), Real.rpow_one, Real.rpow_one]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayMainGrowth

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayMain_n_le
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ T : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock (wExtractedKeyFiber H N Q a P R S ξ b K) j positive)
    (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2*T) : (2 : ℝ)^j 2 ≤ 2*T := by
  exact (wAnalyticDyadicBlock_bounds hN hQ ht 2).1.trans
    (direct_outer_n_le hN hQ (mem_filter.mp ht).1 hNT).2

theorem directPayMain_geometry
    {x η M T R S : ℝ} (hx : 4 ≤ x) (_hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hxMT : x = 4*M*T)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hRS : R*S ≤ x)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2*T)
    {a : ℤ} {b : ℕ} {K : WExtractedKey} (hK : K ∈ wExtractedKeyBox (x^η))
    {j : Fin 5 → ℕ} {positive : Bool} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊R*S⌋₊)
        a (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) :
    T ≤ x ∧ (2 : ℝ)^j 2 ≤ 2*x ∧ (2 : ℝ)^j 3 ≤ x ∧
      (2 : ℝ)^j 4 ≤ x ∧ (K.1.2.1 : ℝ) ≤ x ∧ (2 : ℝ)^j 0 ≤ 32*x^7 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hM0 : 0 < M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hZ0 : 0 ≤ x^η := Real.rpow_nonneg hx0 η
  have hZ : x^η ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hη1
  have hQ : ∀ q ∈ Ioc 0 ⌊R*S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hTx : T ≤ x := by nlinarith
  obtain ⟨hk, hr, hs⟩ := directLocalScale_fullLevel_coordinates hN
    (by positivity : 0 ≤ R*S) (by linarith) (by linarith) ht
  have hRx : R ≤ x := (le_mul_of_one_le_right (by linarith) hS).trans hRS
  have hSx : S ≤ x := (le_mul_of_one_le_left (by linarith) hR).trans hRS
  have hnx := (directPayMain_n_le hN hQ ht hNT).trans (by gcongr : 2*T ≤ 2*x)
  have hd := (directLocalScale_key_bounds hZ0 hK).1
  have hd' : (K.D : ℝ) ≤ x^3 := hd.trans (by gcongr)
  have hkey : (K.1.2.1 : ℝ) ≤ x :=
    ((Nat.cast_le.mpr (mem_wExtractedKeyBox_iff.mp hK).2.1).trans (Nat.floor_le hZ0)).trans hZ
  refine ⟨hTx, hnx, hr.trans hRx, hs.trans hSx, hkey, ?_⟩
  have hf := directLocalScale_floor_frequency_le hM0 hZ0 hN hQ ht
  calc
    _ ≤ 8*((K.D : ℝ)*2^j 1*2^j 3*2^j 4)/M*(x^η) := hf
    _ ≤ 8*(x^3*x*x*x)/1*x := by
      gcongr
      · exact hk.trans hRS
      · exact hr.trans hRx
      · exact hs.trans hSx
    _ ≤ 32*x^7 := by nlinarith [show 0 ≤ x^7 by positivity]

theorem directPayMain_log_le {x s δ : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hsx : s ≤ x) (hδ : 0 < δ) :
    Real.sqrt (1+Real.log (2*s)) ≤ (1+2^δ/δ)*x^δ := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 < s := by linarith
  have hlog : 0 ≤ Real.log (2*s) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (2*s) ≤ (2*x)^δ/δ :=
    (Real.log_le_rpow_div (by positivity) hδ).trans (by gcongr)
  have hpow : 1 ≤ x^δ := Real.one_le_rpow hx hδ.le
  calc
    _ ≤ 1+Real.log (2*s) := by
      apply (Real.sqrt_le_left (by linarith)).2
      nlinarith [sq_nonneg (Real.log (2*s))]
    _ ≤ x^δ+(2*x)^δ/δ := add_le_add hpow hlog'
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0]; ring

def directPayMainLossConstant (κ δ Cnonzero Cτ Cjoint Ca Ccoeff : ℝ) : ℝ :=
  Ccoeff^4 * Cnonzero * Ca * 32^κ * Real.sqrt (Cτ*Cjoint) * 3072^δ * (1+2^δ/δ)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKMainGrowth

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKMain_max_le {Cscale x : ℝ} (hscale : 1 ≤ Cscale) (hx : 1 ≤ x)
    (a : ℤ) (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ)
    (ha : (a.natAbs : ℝ) ≤ Cscale*x)
    (hd : (K.1.2.1 : ℝ) ≤ x) (hF : (F : ℝ) ≤ 2*x)
    (hn : (2 : ℝ)^j 2 ≤ 2*x) (hs : (2 : ℝ)^j 4 ≤ x)
    (hH : (2 : ℝ)^j 0 ≤ 32*x^7) :
    (mainRestrictedMax a K.1.2.1 (2^(j 2+1)) (F/K.1.1)
      (2^(j 0+1)) (2^(j 4+1)) : ℝ) ≤ 3072*Cscale*x^12 := by
  have hx0 : 0 ≤ x := by linarith
  have hc0 : 0 ≤ Cscale := by linarith
  have hm : ((F/K.1.1 : ℕ) : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hF
  have hsum : (K.1.2.1 : ℝ) * ((2 : ℝ)^j 2*2) + ((F/K.1.1 : ℕ) : ℝ) ≤ 6*x^2 := by
    calc
      _ ≤ x*(2*x*2)+2*x := by gcongr
      _ ≤ _ := by nlinarith
  unfold mainRestrictedMax
  push_cast
  simp only [pow_succ]
  calc
    _ ≤ 2*(Cscale*x)*(32*x^7*2)*(2*x)*(6*x^2)*(x*2) := by gcongr
    _ = _ := by ring

theorem directPayKMain_abs_rpow_le {Cscale x δ : ℝ} (hscale : 1 ≤ Cscale)
    (hx : 0 ≤ x) (hδ : 0 ≤ δ) (a : ℤ) (ha : (a.natAbs : ℝ) ≤ Cscale*x) :
    (a.natAbs : ℝ)^δ ≤ Cscale^δ*x^δ := by
  calc
    _ ≤ (Cscale*x)^δ := Real.rpow_le_rpow (Nat.cast_nonneg _) ha hδ
    _ = _ := Real.mul_rpow (by linarith) hx

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKMainLoss

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKMain_loss_le (Cscale κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff : ℝ)
    (hscale : 1 ≤ Cscale) {x : ℝ} (hx : 1 ≤ x) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hC : 0 ≤ Cnonzero) (hCa : 0 ≤ Ca)
    (a : ℤ) (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ)
    (ha : (a.natAbs : ℝ) ≤ Cscale*x) (hd : (K.1.2.1 : ℝ) ≤ x)
    (hF : (F : ℝ) ≤ 2*x) (hn : (2 : ℝ)^j 2 ≤ 2*x)
    (hr : (2 : ℝ)^j 3 ≤ x) (hs : (2 : ℝ)^j 4 ≤ x)
    (hH : (2 : ℝ)^j 0 ≤ 32*x^7) :
    directPayMainLoss κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a K F j ≤
      (directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ)) *
        x^(4*ρ+14*δ+4*κ) := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hc0 : 0 ≤ Cscale := by linarith
  have hcpos : 0 < Cscale := by linarith
  have hq : 16*(2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2 ≤ 32*x^4 := by
    calc
      _ ≤ 16*(2*x)*x*x^2 := by gcongr
      _ = _ := by ring
  have hqpow := Real.rpow_le_rpow (by positivity) hq hκ
  have hmax := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (directPayKMain_max_le hscale hx a K F j ha hd hF hn hs hH) hδ.le
  have hal := directPayKMain_abs_rpow_le hscale hx0 hδ.le a ha
  have hlog := directPayMain_log_le hx (one_le_pow₀ (by norm_num)) hs hδ
  rw [show 2*(2 : ℝ)^j 4 = (2 : ℝ)^(j 4+1) by rw [pow_succ]; ring] at hlog
  unfold directPayMainLoss
  calc
    _ ≤ ((Ccoeff*x^ρ)*(Ccoeff*x^ρ))^2 * (Cnonzero*(Ca*(Cscale^δ*x^δ))) *
      (32*x^4)^κ * Real.sqrt (Cτ*Cjoint) * (3072*Cscale*x^12)^δ *
      ((1+2^δ/δ)*x^δ) := by gcongr
    _ = _ := by
      unfold directPayMainLossConstant
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 3072*Cscale) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3072) hc0,
        ← Real.rpow_natCast_mul hx0 4 κ, ← Real.rpow_natCast_mul hx0 12 δ,
        show 2*δ = δ+δ by ring, Real.rpow_add hcpos]
      have he : 4*ρ+14*δ+4*κ = ρ*4+δ+4*κ+12*δ+δ := by ring
      rw [he, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_add hxpos,
        Real.rpow_add hxpos, Real.rpow_mul hx0 ρ 4]
      norm_num only [Nat.cast_ofNat, Real.rpow_ofNat]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayMainNormalize

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayMain_root_identity {A m E T : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hE : 0 ≤ E) :
    A * Real.sqrt m * Real.sqrt E / T^2 = Real.sqrt (A^2*m*E/T^4) := by
  rw [Real.sqrt_div (by positivity : 0 ≤ A^2*m*E)]
  rw [Real.sqrt_mul (by positivity : 0 ≤ A^2*m), Real.sqrt_mul (sq_nonneg A),
    Real.sqrt_sq hA, show T^4 = (T^2)^2 by ring, Real.sqrt_sq (sq_nonneg T)]

theorem directPayMain_npow {n T p : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T)
    (hnT : n ≤ 2*T) (hp : 0 ≤ p) (hp2 : p ≤ 2) : n^p ≤ 4*T^p := by
  calc
    _ ≤ (2*T)^p := Real.rpow_le_rpow hn hnT hp
    _ = (2 : ℝ)^p*T^p := Real.mul_rpow (by norm_num) hT
    _ ≤ 4*T^p := by
      have hh : (2 : ℝ)^p ≤ 4 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp2
        norm_num at h ⊢
        exact h
      gcongr

theorem directPayMain_two_monomials {k n r s Dp Z T R S : ℝ}
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s) (hDp : 0 ≤ Dp)
    (hZ : 1 ≤ Z) (hT : 1 ≤ T) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hkRS : k ≤ R*S) (hnT : n ≤ 2*T) (hrR : r ≤ R) (hsS : s ≤ S)
    (hDpZ : Dp ≤ Z^5) :
    k*n^(3/2 : ℝ)*r^(5/2 : ℝ)*s^3*Dp +
      2*k^2*n^(1/2 : ℝ)*r^(3/2 : ℝ)*s ≤
      12*Z^5*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^4 := by
  have hT0 : 0 ≤ T := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hRpos : 0 < R := by linarith
  have hnp := directPayMain_npow hn hT0 hnT (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num)
  have hnq := directPayMain_npow hn hT0 hnT (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hTp : T^(1/2 : ℝ) ≤ T^(3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hZ5 : 1 ≤ Z^5 := one_le_pow₀ hZ
  have hs34 : S^3 ≤ S^4 := pow_le_pow_right₀ hS (by omega)
  have hm : k*n^(3/2 : ℝ)*r^(5/2 : ℝ)*s^3*Dp ≤
      4*Z^5*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^4 := by
    calc
      _ ≤ (R*S)*(4*T^(3/2 : ℝ))*R^(5/2 : ℝ)*S^3*Z^5 := by gcongr
      _ = _ := by
        rw [show (7/2 : ℝ) = (5/2 : ℝ)+1 by norm_num, Real.rpow_add hRpos, Real.rpow_one]
        ring
  have hl : 2*k^2*n^(1/2 : ℝ)*r^(3/2 : ℝ)*s ≤
      8*Z^5*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^4 := by
    calc
      _ ≤ 2*(R*S)^2*(4*T^(3/2 : ℝ))*R^(3/2 : ℝ)*S := by
        gcongr
        exact hnq.trans (by gcongr)
      _ = 8*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^3 := by
        rw [show (7/2 : ℝ) = (3/2 : ℝ)+2 by norm_num, Real.rpow_add hRpos]
        norm_num only [Real.rpow_ofNat]
        ring
      _ ≤ 8*Z^5*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^4 := by
        calc
          _ = 8*1*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^3 := by ring
          _ ≤ _ := by gcongr
  linarith

theorem directPayMain_square_expand {A C L H k n r s Dp T : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hT : 0 < T) :
    A^2*(8*C*k*r*T)*
      (256*L*H^2*n^(3/2 : ℝ)*T^2*r^(3/2 : ℝ)*s^3*(Dp+2*k/(n*r*s^2)))/T^4 =
      2048*C*L*(A*H)^2/T *
        (k*n^(3/2 : ℝ)*r^(5/2 : ℝ)*s^3*Dp + 2*k^2*n^(1/2 : ℝ)*r^(3/2 : ℝ)*s) := by
  rw [show (3/2 : ℝ) = (1/2 : ℝ)+1 by norm_num,
    show (5/2 : ℝ) = ((1/2 : ℝ)+1)+1 by norm_num]
  simp only [Real.rpow_add hn, Real.rpow_add hr, Real.rpow_one]
  field_simp
  ring

theorem directPayMain_square_paid {A C L H k n r s Dp Z T R S x : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hk : 0 < k) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hDp : 0 ≤ Dp)
    (hZ : 1 ≤ Z) (hT : 1 ≤ T) (hR : 1 ≤ R) (hS : 1 ≤ S) (hx : 0 < x)
    (hAH : A*H ≤ 32*Z*T/x) (hkRS : k ≤ R*S) (hnT : n ≤ 2*T)
    (hrR : r ≤ R) (hsS : s ≤ S) (hDpZ : Dp ≤ Z^5) :
    A^2*(8*C*k*r*T)*
      (256*L*H^2*n^(3/2 : ℝ)*T^2*r^(3/2 : ℝ)*s^3*(Dp+2*k/(n*r*s^2)))/T^4 ≤
      25165824*C*L*Z^7*T^(5/2 : ℝ)*R^(7/2 : ℝ)*S^4/x^2 := by
  have hTpos : 0 < T := by linarith
  rw [directPayMain_square_expand hn hr hs hTpos]
  calc
    _ ≤ 2048*C*L*(32*Z*T/x)^2/T *
      (12*Z^5*T^(3/2 : ℝ)*R^(7/2 : ℝ)*S^4) := by
      apply mul_le_mul
      · gcongr
      · exact directPayMain_two_monomials hk.le hn.le hr.le hs.le hDp hZ hT hR hS
          hkRS hnT hrR hsS hDpZ
      · positivity
      · positivity
    _ = _ := by
      rw [show (5/2 : ℝ) = (3/2 : ℝ)+1 by norm_num, Real.rpow_add hTpos, Real.rpow_one]
      field_simp
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayMainUniform

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayMain_global_square {C L x T R S ρ p η : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hx : 0 < x) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    25165824*(C*x^ρ)*(L*x^p)*(x^η)^7*T^(5/2 : ℝ)*R^(7/2 : ℝ)*S^4/x^2 =
      (Real.sqrt (25165824*C*L)*x^((ρ+p+7*η)/2)*
        (T^(5/4 : ℝ)*R^(7/4 : ℝ)*S^2/x))^2 := by
  have hxpow : (x^((ρ+p+7*η)/2))^2 = x^ρ*x^p*(x^η)^7 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le]
    norm_num only [Nat.cast_ofNat]
    rw [show ((ρ+p+7*η)/2)*2 = ρ+p+η*7 by ring,
      Real.rpow_add hx, Real.rpow_add hx]
  have hTpow : (T^(5/4 : ℝ))^2 = T^(5/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hT]; norm_num
  have hRpow : (R^(7/4 : ℝ))^2 = R^(7/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hR]; norm_num
  simp only [mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ 25165824*C*L by positivity),
    hxpow, hTpow, hRpow]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKMainUniform

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKMain_bound
    (Cscale κ δ ρ η Cnonzero Cτ Cjoint Ca Ccoeff Couter : ℝ)
    (hscale : 1 ≤ Cscale)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hC : 0 ≤ Cnonzero) (hCτ : 0 ≤ Cτ) (hCjoint : 0 ≤ Cjoint)
    (hCa : 0 ≤ Ca) (hCo : 0 ≤ Couter)
    {x M T R S : ℝ} (hx : 4 ≤ x) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hxMT : x = 4*M*T) (hR : 1 ≤ R) (hS : 1 ≤ S) (hRS : R*S ≤ x)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2*T)
    (a : ℤ) (ha : |(a : ℝ)| ≤ Cscale*x) (F : ℕ) (hF : (F : ℝ) ≤ 2*T)
    {b : ℕ} {K : WExtractedKey} (hK : K ∈ wExtractedKeyBox (x^η))
    (j cap : Fin 5 → ℕ) {positive : Bool} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊R*S⌋₊)
        a (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) :
    wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
      Real.sqrt (directJoinedMain κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a R S K F j cap) / T^2 ≤
    Real.sqrt (25165824*Couter*(directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ))) *
      x^(100*(κ+δ+ρ+η)) * (T^(5/4 : ℝ)*R^(7/4 : ℝ)*S^2/x) := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hMpos : 0 < M := by linarith
  have hTpos : 0 < T := by linarith
  have hZ : 1 ≤ x^η := Real.one_le_rpow hx1 hη
  have hQ : ∀ q ∈ Ioc 0 ⌊R*S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hA : 0 ≤ wBlockAmplitude K j := by unfold wBlockAmplitude; positivity
  have hLC : 0 ≤ (directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ)) := by
    unfold directPayMainLossConstant
    positivity
  let L := directPayMainLoss κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a K F j
  have hL : 0 ≤ L := directPayMainLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCa
  have henergy := directPayMain_energy_le κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x
    a R S K F j cap hκ hC hCa hCτ hCjoint hTpos.le hF
  have hAH : wBlockAmplitude K j * (2 : ℝ)^j 0 ≤ 32*x^η*T/x := by
    calc
      _ ≤ 8*(x^η)/M := directNormalization_floor_frequency_paid hMpos (by positivity) hN hQ ht
      _ = _ := by rw [hxMT]; field_simp; ring
  obtain ⟨hk, hr, hs⟩ := directLocalScale_fullLevel_coordinates hN
    (by positivity : 0 ≤ R*S) (by linarith) (by linarith) ht
  have hn := directPayMain_n_le hN hQ ht hNT
  have hDp := (directLocalScale_key_bounds (by positivity : 0 ≤ x^η) hK).2
  have hpaid := directPayMain_square_paid hA
    (show 0 ≤ Couter*x^ρ by positivity) hL (by positivity)
    (by positivity : 0 < (2 : ℝ)^j 1) (by positivity : 0 < (2 : ℝ)^j 2)
    (by positivity : 0 < (2 : ℝ)^j 3) (by positivity : 0 < (2 : ℝ)^j 4)
    (Nat.cast_nonneg K.D') hZ hT hR hS hxpos hAH hk hn hr hs hDp
  obtain ⟨hTx, hnx, hrx, hsx, hdx, hHx⟩ :=
    directPayMain_geometry hx hη hη1 hM hT hxMT hR hS hRS hN hNT hK ht
  have hal : (a.natAbs : ℝ) ≤ Cscale*x := by simpa only [Nat.cast_natAbs, Int.cast_abs] using ha
  have hLoss := directPayKMain_loss_le Cscale κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff hscale hx1 hκ hδ
    hC hCa a K F j hal hdx (hF.trans (by gcongr)) hnx hrx hsx hHx
  have hMass : directJoinedMass ρ Couter x T j =
      8*(Couter*x^ρ)*(2 : ℝ)^j 1*(2 : ℝ)^j 3*T := by unfold directJoinedMass; ring
  calc
    _ ≤ wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
        Real.sqrt (256*L*((2 : ℝ)^j 0)^2*((2 : ℝ)^j 2)^(3/2 : ℝ)*T^2*
          ((2 : ℝ)^j 3)^(3/2 : ℝ)*((2 : ℝ)^j 4)^3*
          ((K.D' : ℝ)+2*(2 : ℝ)^j 1/((2 : ℝ)^j 2*(2 : ℝ)^j 3*((2 : ℝ)^j 4)^2))) / T^2 := by
      gcongr
    _ = _ := directPayMain_root_identity hA (by rw [hMass]; positivity) (by positivity)
    _ ≤ Real.sqrt (25165824*(Couter*x^ρ)*L*(x^η)^7*T^(5/2 : ℝ)*R^(7/2 : ℝ)*S^4/x^2) := by
      apply Real.sqrt_le_sqrt
      simpa only [hMass] using hpaid
    _ ≤ Real.sqrt (25165824*(Couter*x^ρ)*
        ((directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ))*x^(4*ρ+14*δ+4*κ))*
        (x^η)^7*T^(5/2 : ℝ)*R^(7/2 : ℝ)*S^4/x^2) := by gcongr
    _ = Real.sqrt (25165824*Couter*(directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ)))*
        x^((ρ+(4*ρ+14*δ+4*κ)+7*η)/2)*(T^(5/4 : ℝ)*R^(7/4 : ℝ)*S^2/x) := by
      rw [directPayMain_global_square hCo hLC hxpos (by linarith) (by linarith),
        Real.sqrt_sq (by positivity)]
    _ ≤ _ := by
      gcongr
      linarith

theorem directPayKMain_uniform
    (Cscale κ δ ρ η Cnonzero Cτ Cjoint Ca Ccoeff Couter : ℝ)
    (hscale : 1 ≤ Cscale)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hC : 0 ≤ Cnonzero) (hCτ : 0 ≤ Cτ) (hCjoint : 0 ≤ Cjoint)
    (hCa : 0 ≤ Ca) (hCo : 0 ≤ Couter) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x M T R S : ℝ), 4 ≤ x → 1 ≤ M → 1 ≤ T → x = 4*M*T →
      1 ≤ R → 1 ≤ S → R*S ≤ x →
      ∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → (∀ n ∈ N, (n : ℝ) ≤ 2*T) →
      ∀ (a : ℤ), |(a : ℝ)| ≤ Cscale*x →
      ∀ (F : ℕ), (F : ℝ) ≤ 2*T →
      ∀ (b : ℕ) (K : WExtractedKey), K ∈ wExtractedKeyBox (x^η) →
      ∀ (j cap : Fin 5 → ℕ) (positive : Bool) (t : WExtractedTuple × ℤ),
      t ∈ wAnalyticDyadicBlock
        (wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊R*S⌋₊)
          a (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive →
      wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
        Real.sqrt (directJoinedMain κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x a R S K F j cap) / T^2 ≤
        C*x^(100*(κ+δ+ρ+η))*(T^(5/4 : ℝ)*R^(7/4 : ℝ)*S^2/x) := by
  let C₀ := Real.sqrt (25165824*Couter*
    (directPayMainLossConstant κ δ Cnonzero Cτ Cjoint Ca Ccoeff*Cscale^(2*δ)))
  refine ⟨C₀+1, by dsimp [C₀]; positivity, ?_⟩
  intro x M T R S hx hM hT hxMT hR hS hRS N hN hNT a ha F hF b K hK j cap positive t ht
  have hh := directPayKMain_bound Cscale κ δ ρ η Cnonzero Cτ Cjoint Ca Ccoeff Couter
    hscale hκ hδ hρ hη hη1 hC hCτ hCjoint hCa hCo hx hM hT hxMT hR hS hRS
    hN hNT a ha F hF hK j cap ht
  apply hh.trans
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  have hRpos : 0 < R := by linarith
  change C₀ * _ * _ ≤ (C₀+1) * _ * _
  gcongr
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPaySecondaryLocal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPaySecondary_grid (R S : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) :
    ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j 1 := by
  have hu : wKSectionGridUpper R S K j cap ≤ 2 ^ (j 1 + 1) - 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp : 0 < (2 : ℕ) ^ (j 1 + 1) := by positivity
  have hh : wKSectionGridUpper R S K j cap + 1 ≤ 2 ^ (j 1 + 1) := by omega
  have hr : ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (j 1 + 1) := by exact_mod_cast hh
  simpa only [pow_succ, mul_comm] using hr

theorem directPaySecondary_count (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) :
    wGramSecondaryBaseCountBound K F j =
      8 * (2 : ℝ) ^ j 0 * (2 : ℝ) ^ j 2 * ((F / K.1.1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ j 4 * (1 + Real.log (2 * (2 : ℝ) ^ j 0)) := by
  unfold wGramSecondaryBaseCountBound
  push_cast
  rw [pow_succ (2 : ℝ) (j 0), mul_comm ((2 : ℝ) ^ j 0) 2]
  ring

theorem directPaySecondary_envelope
    {κ δ C Cτ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (a : ℤ) (R S : ℝ) (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) :
    wGramSecondaryScaleEnvelope κ δ C Cτ a R S K F j cap ≤
      (C * (a.natAbs.divisors.card : ℝ) *
        ((K.D' : ℝ) + 2 * (2 : ℝ) ^ j 1 /
          ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4)) *
        (16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 *
          (2 : ℝ) ^ j 4) ^ (1 / 2 + κ : ℝ)) *
        (2 * (2 : ℝ) ^ j 3 * Real.sqrt
          (8 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4 *
            (Cτ * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ))) := by
  have hr : ((2 ^ (j 3 + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j 3 := by
    have hh : ((2 ^ (j 3 + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j 3 + 1) := by
      exact_mod_cast Nat.sub_le (2 ^ (j 3 + 1)) 1
    simpa only [pow_succ, mul_comm] using hh
  have hq : ((2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) : ℝ) ≤
      16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4 := by
    push_cast
    calc
      _ ≤ (2 : ℝ) ^ (j 2 + 1) * (2 * (2 : ℝ) ^ j 3) *
          (2 : ℝ) ^ (j 4 + 1) * (2 : ℝ) ^ (j 4 + 1) := by gcongr
      _ = _ := by simp only [pow_succ]; ring
  have hs : ((2 ^ (j 2 + 1) * 2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) : ℝ) =
      8 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4 := by
    push_cast; simp only [pow_succ]; ring
  unfold wGramSecondaryScaleEnvelope
  rw [hs]
  apply mul_le_mul
  · apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one] using directPaySecondary_grid R S K j cap
    · exact Real.rpow_le_rpow (by positivity) hq (by linarith)
    · positivity
    · positivity
  · exact mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
  · positivity
  · positivity

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPaySecondaryGrowth

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPaySecondary_log {δ x H : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x)
    (hH : 0 < H) (hHx : H ≤ 8 * x ^ (6 : ℕ)) :
    1 + Real.log (2 * H) ≤ (1 + Real.log 16 + 6 / δ) * x ^ δ := by
  have hx0 : 0 < x := by linarith
  have he := Real.one_le_rpow hx hδ.le
  have hl := Real.log_le_log (by positivity : 0 < 2 * H)
    (show 2 * H ≤ 16 * x ^ (6 : ℕ) by linarith)
  rw [Real.log_mul (x := 16) (by norm_num) (by positivity), Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have ht := Real.log_le_rpow_div hx0.le hδ
  have hc : 0 ≤ 1 + Real.log 16 := by positivity
  have hh := mul_le_mul_of_nonneg_left he hc
  calc
    _ ≤ 1 + Real.log 16 + 6 * Real.log x := by linarith
    _ ≤ 1 + Real.log 16 + 6 * (x ^ δ / δ) := by linarith
    _ ≤ (1 + Real.log 16 + 6 / δ) * x ^ δ := by
      calc
        _ ≤ (1 + Real.log 16) * x ^ δ + 6 * (x ^ δ / δ) := by linarith
        _ = _ := by ring

theorem directPaySecondary_tau {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (x : ℝ), 1 ≤ x → ∀ a : ℤ, |(a : ℝ)| ≤ x →
      (a.natAbs.divisors.card : ℝ) ≤ Ca * x ^ δ := by
  obtain ⟨Ca, hCa, ht⟩ := direct_tau_subpower 2 hδ
  refine ⟨Ca, hCa, ?_⟩
  intro x hx a ha
  have habs : (a.natAbs : ℝ) ≤ x := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact ha
  simpa only [fouvryTau_two] using ht x hx a.natAbs habs

theorem directPaySecondary_root_algebra {n r s V : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (_hV : 0 ≤ V) (κ : ℝ) :
    (16 * n * r * s * s) ^ (1 / 2 + κ : ℝ) *
      (2 * r * Real.sqrt (8 * n * s * s * V)) =
    (8 * Real.sqrt 8) * (16 * n * r * s * s) ^ κ * Real.sqrt V *
      n * r * Real.sqrt r * s ^ 2 := by
  rw [Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (16 * n * r * s * s) =
      4 * Real.sqrt n * Real.sqrt r * s := by
    rw [show 16 * n * r * s * s = 16 * n * r * s ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * n * r), Real.sqrt_sq hs.le,
      Real.sqrt_mul (by positivity : 0 ≤ 16 * n),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  have h2 : Real.sqrt (8 * n * s * s * V) =
      Real.sqrt 8 * Real.sqrt n * s * Real.sqrt V := by
    rw [show 8 * n * s * s * V = 8 * n * s ^ 2 * V by ring]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 8 * n * s ^ 2),
      Real.sqrt_mul (by positivity : 0 ≤ 8 * n), Real.sqrt_sq hs.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  rw [h1, h2]
  calc
    _ = (8 * Real.sqrt 8) * (16 * n * r * s * s) ^ κ * Real.sqrt V *
        (Real.sqrt n) ^ 2 * r * Real.sqrt r * s ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hn.le]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPaySecondaryEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def directPaySecondaryWeight (κ δ ρ C Csec Ccoeff x : ℝ) (a : ℤ)
    (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) : ℝ :=
  C * (Ccoeff * x ^ ρ) ^ 4 *
    (1 + Real.log (2 * (2 : ℝ) ^ j 0)) * (a.natAbs.divisors.card : ℝ) *
    (16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4) ^ κ *
    Real.sqrt (Csec * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ)

theorem directPaySecondary_weight_nonneg {κ δ ρ C Csec Ccoeff x : ℝ}
    (hC : 0 ≤ C) (a : ℤ) (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) :
    0 ≤ directPaySecondaryWeight κ δ ρ C Csec Ccoeff x a K F j := by
  have hlog : 0 ≤ Real.log (2 * (2 : ℝ) ^ j 0) := by
    apply Real.log_nonneg
    have hp : (1 : ℝ) ≤ 2 ^ j 0 := one_le_pow₀ (by norm_num)
    linarith
  unfold directPaySecondaryWeight
  positivity

theorem directPaySecondary_energy_local
    {κ δ ρ C Csec Ccoeff x T : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hCsec : 0 ≤ Csec) (_hT : 0 ≤ T) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) (hF : (F : ℝ) ≤ 2 * T) :
    directJoinedSecondary κ δ ρ C Csec Ccoeff x a R S K F j cap ≤
      (256 * Real.sqrt 8) * directPaySecondaryWeight κ δ ρ C Csec Ccoeff x a K F j *
        (2 : ℝ) ^ j 0 * ((2 : ℝ) ^ j 2) ^ 2 * T ^ 2 *
        (2 : ℝ) ^ j 3 * Real.sqrt ((2 : ℝ) ^ j 3) * ((2 : ℝ) ^ j 4) ^ 3 *
        ((K.D' : ℝ) + 2 * (2 : ℝ) ^ j 1 /
          ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4)) := by
  have hbase : 0 ≤ wGramSecondaryBaseCountBound K F j := by
    rw [directPaySecondary_count]
    have hl : 0 ≤ Real.log (2 * (2 : ℝ) ^ j 0) := by
      apply Real.log_nonneg
      have hp : (1 : ℝ) ≤ 2 ^ j 0 := one_le_pow₀ (by norm_num)
      linarith
    positivity
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (directPaySecondary_envelope (δ := δ) (Cτ := Csec) hκ hC a R S K F j cap)
      (sq_nonneg ((Ccoeff * x ^ ρ) * (Ccoeff * x ^ ρ)))) hbase
  change directJoinedSecondary κ δ ρ C Csec Ccoeff x a R S K F j cap ≤ _ at hh
  rw [directPaySecondary_count] at hh
  have halg := directPaySecondary_root_algebra
    (show 0 < (2 : ℝ) ^ j 2 by positivity)
    (show 0 < (2 : ℝ) ^ j 3 by positivity)
    (show 0 < (2 : ℝ) ^ j 4 by positivity)
    (show 0 ≤ Csec * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ by positivity) κ
  have hfrac : ((F / K.1.1 : ℕ) : ℝ) ≤ 2 * T :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hF
  have hsq : (((F / K.1.1 : ℕ) : ℝ)) ^ 2 ≤ 4 * T ^ 2 := by
    nlinarith [sq_nonneg (2 * T - ((F / K.1.1 : ℕ) : ℝ))]
  calc
    _ ≤ _ := hh
    _ = (64 * Real.sqrt 8) * directPaySecondaryWeight κ δ ρ C Csec Ccoeff x a K F j *
        (2 : ℝ) ^ j 0 * ((2 : ℝ) ^ j 2) ^ 2 * (((F / K.1.1 : ℕ) : ℝ)) ^ 2 *
        (2 : ℝ) ^ j 3 * Real.sqrt ((2 : ℝ) ^ j 3) * ((2 : ℝ) ^ j 4) ^ 3 *
        ((K.D' : ℝ) + 2 * (2 : ℝ) ^ j 1 /
          ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4)) := by
      unfold directPaySecondaryWeight
      linear_combination
        8 * (2 : ℝ) ^ j 0 * (2 : ℝ) ^ j 2 * (((F / K.1.1 : ℕ) : ℝ)) ^ 2 *
          (2 : ℝ) ^ j 4 * (1 + Real.log (2 * (2 : ℝ) ^ j 0)) *
          (Ccoeff * x ^ ρ) ^ 4 * C * (a.natAbs.divisors.card : ℝ) *
          ((K.D' : ℝ) + 2 * (2 : ℝ) ^ j 1 /
            ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4)) * halg
    _ ≤ _ := by
      have hw := directPaySecondary_weight_nonneg (κ := κ) (δ := δ) (ρ := ρ)
        (Csec := Csec) (Ccoeff := Ccoeff) (x := x) hC a K F j
      calc
        _ ≤ (64 * Real.sqrt 8) * directPaySecondaryWeight κ δ ρ C Csec Ccoeff x a K F j *
          (2 : ℝ) ^ j 0 * ((2 : ℝ) ^ j 2) ^ 2 * (4 * T ^ 2) *
          (2 : ℝ) ^ j 3 * Real.sqrt ((2 : ℝ) ^ j 3) * ((2 : ℝ) ^ j 4) ^ 3 *
          ((K.D' : ℝ) + 2 * (2 : ℝ) ^ j 1 /
            ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4)) := by
            gcongr
        _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPaySecondaryGeometry

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPaySecondary_n_bound
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    (hQ : ∀ q ∈ Q, 0 < q) {T : ℝ} (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2 * T)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock (wExtractedKeyFiber H N Q a P R S ξ b K) j positive) :
    (2 : ℝ) ^ j 2 ≤ 2 * T := by
  have hf := (mem_filter.mp ht).1
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp hf).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hm := mem_wFactorExtractionTuples_iff.mp hz
  have hnmem : (wExtractedOriginal t.1).2.1 ∈ N := hm.2.2.2.2.2.2.2.1
  have hd : (wGCDTuple (wExtractedOriginal t.1)).n₁ ∣ (wExtractedOriginal t.1).2.1 := by
    rw [hv.N₁_eq]
    exact dvd_mul_left _ _
  exact (wAnalyticDyadicBlock_bounds hN hQ ht 2).1.trans
    ((Nat.cast_le.mpr (Nat.le_of_dvd (hN _ hnmem) hd)).trans (hNT _ hnmem))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPaySecondaryScalar

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPaySecondary_scalar
    {D d k n r s H Z x T R S m E : ℝ}
    (hD : 1 ≤ D) (hd : 0 ≤ d) (hdZ : d ≤ Z ^ 5)
    (hk : 0 < k) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hZ : 1 ≤ Z) (hx : 0 < x) (hT : 1 ≤ T) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hkRS : k ≤ R * S) (hnT : n ≤ 2 * T) (hrR : r ≤ R) (hsS : s ≤ S)
    (hH : H ≤ 32 * D * k * r * s * Z * T / x) :
    ((D * k * r * s)⁻¹) ^ 2 * (m * (8 * k * r * T)) *
      (E * H * n ^ 2 * T ^ 2 * r * Real.sqrt r * s ^ 3 *
        (d + 2 * k / (n * r * s * s))) / T ^ 4 ≤
      2048 * E * m * Z ^ 6 * T ^ 2 * R * Real.sqrt R * S ^ 3 / x := by
  have hD0 : 0 < D := by linarith
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hZ5 : 1 ≤ Z ^ 5 := one_le_pow₀ hZ
  have hn2 : n ^ 2 ≤ 4 * T ^ 2 := by nlinarith [sq_nonneg (2 * T - n)]
  have hs2 : s ^ 2 ≤ S ^ 3 := by
    calc
      _ ≤ S ^ 2 := by gcongr
      _ ≤ S ^ 2 * S := le_mul_of_one_le_right (sq_nonneg S) hS
      _ = _ := by ring
  have hSS : S ≤ S ^ 3 := by nlinarith [sq_nonneg (S - 1)]
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hb1 : n ^ 2 * r * Real.sqrt r * s ^ 2 * d ≤
      4 * T ^ 2 * R * Real.sqrt R * S ^ 3 * Z ^ 5 := by gcongr
  have hb2 : 2 * k * n * Real.sqrt r ≤
      4 * T ^ 2 * R * Real.sqrt R * S ^ 3 * Z ^ 5 := by
    calc
      _ ≤ 2 * (R * S) * (2 * T) * Real.sqrt R := by gcongr
      _ = 4 * T * R * Real.sqrt R * S := by ring
      _ ≤ 4 * T ^ 2 * R * Real.sqrt R * S ^ 3 := by gcongr
      _ ≤ (4 * T ^ 2 * R * Real.sqrt R * S ^ 3) * Z ^ 5 :=
        le_mul_of_one_le_right (by positivity) hZ5
  have hb : n ^ 2 * r * Real.sqrt r * s ^ 2 * d + 2 * k * n * Real.sqrt r ≤
      8 * T ^ 2 * R * Real.sqrt R * S ^ 3 * Z ^ 5 := by linarith
  calc
    _ ≤ ((D * k * r * s)⁻¹) ^ 2 * (m * (8 * k * r * T)) *
      (E * (32 * D * k * r * s * Z * T / x) * n ^ 2 * T ^ 2 * r *
        Real.sqrt r * s ^ 3 * (d + 2 * k / (n * r * s * s))) / T ^ 4 := by gcongr
    _ = (256 * E * m * Z / (x * D)) *
        (n ^ 2 * r * Real.sqrt r * s ^ 2 * d + 2 * k * n * Real.sqrt r) := by
      field_simp
      ring
    _ ≤ (256 * E * m * Z / x) *
        (8 * T ^ 2 * R * Real.sqrt R * S ^ 3 * Z ^ 5) := by
      apply mul_le_mul _ hb (by positivity) (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) hx
      exact le_mul_of_one_le_right hx.le hD
    _ = _ := by ring

theorem directPaySecondary_root_of_sq {A mass energy U T B : ℝ}
    (hA : 0 ≤ A) (hm : 0 ≤ mass) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (he : energy ≤ U) (hb : A ^ 2 * mass * U / T ^ 4 ≤ B ^ 2) :
    A * Real.sqrt mass * Real.sqrt energy / T ^ 2 ≤ B := by
  have he' : A * Real.sqrt mass * Real.sqrt energy / T ^ 2 ≤
      A * Real.sqrt mass * Real.sqrt U / T ^ 2 := by gcongr
  apply he'.trans
  apply (sq_le_sq₀ (by positivity) hB).mp
  calc
    _ = A ^ 2 * mass * U / T ^ 4 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hU]
      ring
    _ ≤ _ := hb

theorem directPaySecondary_body_sq {x R S T : ℝ}
    (hx : 0 ≤ x) (hR : 0 < R) (hS : 0 ≤ S) :
    (T * R ^ (3 / 4 : ℝ) * S ^ (3 / 2 : ℝ) / Real.sqrt x) ^ 2 =
      T ^ 2 * R * Real.sqrt R * S ^ 3 / x := by
  have hr : (R ^ (3 / 4 : ℝ)) ^ 2 = R * Real.sqrt R := by
    rw [← Real.rpow_natCast (R ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hR.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : (S ^ (3 / 2 : ℝ)) ^ 2 = S ^ 3 := by
    rw [← Real.rpow_natCast (S ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hS]
    norm_num
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hx, hr, hs]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSecondaryGrowth

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKSecondary_tau {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (Cscale : ℝ), 1 ≤ Cscale →
      ∀ (x : ℝ), 1 ≤ x → ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x →
        (a.natAbs.divisors.card : ℝ) ≤ Ca * Cscale ^ δ * x ^ δ := by
  obtain ⟨Ca, hCa, ht⟩ := directPaySecondary_tau hδ
  refine ⟨Ca, hCa, ?_⟩
  intro Cscale hscale x hx a ha
  have hs0 : 0 ≤ Cscale := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hsx : 1 ≤ Cscale * x := hx.trans (le_mul_of_one_le_left hx0 hscale)
  have hh := ht (Cscale * x) hsx a ha
  rw [Real.mul_rpow hs0 hx0] at hh
  simpa only [mul_assoc] using hh

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSecondaryGeometry

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKSecondary_growth_data
    {Cscale x η M T R S : ℝ} (hscale : 1 ≤ Cscale)
    (hx : 4 ≤ x) (_hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hxMT : x = 4 * M * T)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hRS : R * S ≤ x)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2 * T)
    {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale * x) {F : ℕ} (hF : (F : ℝ) ≤ 2 * T)
    {K : WExtractedKey} (hK : K ∈ wExtractedKeyBox (x ^ η))
    {j : Fin 5 → ℕ} {positive : Bool} {b : ℕ} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M (x ^ η)) N (Ioc 0 ⌊R * S⌋₊)
        a (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) :
    (2 : ℝ) ^ j 0 ≤ 8 * x ^ (6 : ℕ) ∧
    (wGramSecondaryNumeratorMax a K F j : ℝ) ≤ 16 * Cscale * x ^ (9 : ℕ) ∧
    16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4 ≤
      16 * x ^ (4 : ℕ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hscale0 : 0 ≤ Cscale := by linarith
  have hZ : 0 ≤ x ^ η := Real.rpow_nonneg hx0.le _
  have hZx : x ^ η ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hη1
  have hTx : 2 * T ≤ x := by nlinarith
  have hRx : R ≤ x := (le_mul_of_one_le_right hR0 hS).trans hRS
  have hSx : S ≤ x := (le_mul_of_one_le_left hS0 hR).trans hRS
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  obtain ⟨hk, hr, hs⟩ := directLocalScale_fullLevel_coordinates hN (by positivity) hR0 hS0 ht
  have hn := (directPaySecondary_n_bound hN hQ hNT ht).trans hTx
  have hD := (directLocalScale_key_bounds hZ hK).1
  have hDx : (K.D : ℝ) ≤ x ^ (3 : ℕ) := hD.trans (by gcongr)
  have hrs : (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 ≤ x :=
    (mul_le_mul hr hs (by positivity) hR0).trans hRS
  have hH := directLocalScale_floor_frequency_le hM0 hZ hN hQ ht
  have hHbound : (2 : ℝ) ^ j 0 ≤ 8 * x ^ (6 : ℕ) := by
    calc
      _ ≤ 8 * ((K.D : ℝ) * (2 : ℝ) ^ j 1 *
          ((2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4)) / M * x ^ η := by convert hH using 1; ring
      _ ≤ 8 * (x ^ (3 : ℕ) * x * x) / 1 * x := by gcongr; exact hk.trans hRS
      _ = _ := by ring
  have hb : (K.1.2.1 : ℝ) ≤ x := by
    have hh := (mem_wExtractedKeyBox_iff.mp hK).2.1
    exact ((Nat.cast_le.mpr hh).trans (Nat.floor_le hZ)).trans hZx
  have ha' : (a.natAbs : ℝ) ≤ Cscale * x := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact ha
  refine ⟨hHbound, ?_, ?_⟩
  · unfold wGramSecondaryNumeratorMax
    push_cast
    rw [pow_succ (2 : ℝ) (j 0)]
    calc
      _ ≤ (Cscale * x) * x * (8 * x ^ (6 : ℕ) * 2) * x := by
        gcongr
        exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hF.trans hTx)
      _ = _ := by ring
  · calc
      _ ≤ 16 * x * x * x * x := by gcongr <;> first | exact hr.trans hRx | exact hs.trans hSx
      _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSecondaryWeight

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayKSecondary_weight_paid
    {Cscale κ δ ρ C Csec Ccoeff : ℝ} (hscale : 1 ≤ Cscale)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hC : 0 ≤ C) (hCsec : 0 ≤ Csec) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (a : ℤ)
      (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ),
      |(a : ℝ)| ≤ Cscale * x → (2 : ℝ) ^ j 0 ≤ 8 * x ^ (6 : ℕ) →
      (wGramSecondaryNumeratorMax a K F j : ℝ) ≤ 16 * Cscale * x ^ (9 : ℕ) →
      16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4 ≤
        16 * x ^ (4 : ℕ) →
      directPaySecondaryWeight κ δ ρ C Csec Ccoeff x a K F j ≤
        Cw * x ^ (4 * ρ + 4 * κ + 11 * δ) := by
  obtain ⟨Ca, hCa, htau⟩ := directPayKSecondary_tau hδ
  have hs0 : 0 < Cscale := by linarith
  let B := C * Ccoeff ^ 4 * (1 + Real.log 16 + 6 / δ) * (Ca * Cscale ^ δ) *
    (16 : ℝ) ^ κ * (Csec + 1) * (16 * Cscale) ^ δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro x hx a K F j ha hH hA hq
  have hx0 : 0 < x := by linarith
  have hlog := directPaySecondary_log hδ hx (by positivity) hH
  have ht := htau Cscale hscale x hx a ha
  have hqpow : (16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 *
      (2 : ℝ) ^ j 4 * (2 : ℝ) ^ j 4) ^ κ ≤ (16 : ℝ) ^ κ * x ^ (4 * κ) := by
    calc
      _ ≤ (16 * x ^ (4 : ℕ)) ^ κ := Real.rpow_le_rpow (by positivity) hq hκ
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hx0.le]
        norm_num
  have hApow : (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ ≤
      (16 * Cscale) ^ δ * x ^ (9 * δ) := by
    calc
      _ ≤ (16 * Cscale * x ^ (9 : ℕ)) ^ δ :=
        Real.rpow_le_rpow (by positivity) hA hδ.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hx0.le]
        norm_num
  have hlarge : 1 ≤ (16 * Cscale) ^ δ * x ^ (9 * δ) := by
    have h1 := Real.one_le_rpow (show 1 ≤ 16 * Cscale by linarith) hδ.le
    have h2 := Real.one_le_rpow hx (show 0 ≤ 9 * δ by positivity)
    nlinarith
  have hroot : Real.sqrt (Csec * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ) ≤
      (Csec + 1) * ((16 * Cscale) ^ δ * x ^ (9 * δ)) := by
    calc
      _ ≤ Real.sqrt (Csec * ((16 * Cscale) ^ δ * x ^ (9 * δ))) := by gcongr
      _ = Real.sqrt Csec * Real.sqrt ((16 * Cscale) ^ δ * x ^ (9 * δ)) :=
        Real.sqrt_mul hCsec _
      _ ≤ (Csec + 1) * ((16 * Cscale) ^ δ * x ^ (9 * δ)) := by
        apply mul_le_mul
        · apply (Real.sqrt_le_left (by positivity)).2
          nlinarith
        · exact Real.sqrt_le_self_iff.mpr (Or.inr hlarge)
        · positivity
        · positivity
  have hcoeff : (Ccoeff * x ^ ρ) ^ 4 = Ccoeff ^ 4 * x ^ (4 * ρ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ρ) 4, ← Real.rpow_mul hx0.le]
    congr 2
    ring
  unfold directPaySecondaryWeight
  rw [hcoeff]
  calc
    _ ≤ C * (Ccoeff ^ 4 * x ^ (4 * ρ)) *
        ((1 + Real.log 16 + 6 / δ) * x ^ δ) * (Ca * Cscale ^ δ * x ^ δ) *
        ((16 : ℝ) ^ κ * x ^ (4 * κ)) *
        ((Csec + 1) * ((16 * Cscale) ^ δ * x ^ (9 * δ))) := by gcongr
    _ = B * x ^ (4 * ρ + 4 * κ + 11 * δ) := by
      dsimp [B]
      rw [show 4 * ρ + 4 * κ + 11 * δ = 4 * ρ + δ + δ + 4 * κ + 9 * δ by ring]
      simp only [Real.rpow_add hx0]
      ring
    _ ≤ (B + 1) * x ^ (4 * ρ + 4 * κ + 11 * δ) := by gcongr; linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSecondaryUniform

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directJoinedKSecondary_uniform
    {Cscale κ δ ρ η Cnonzero Csecondary Ccoeff Couter : ℝ}
    (hscale : 1 ≤ Cscale)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hC : 0 ≤ Cnonzero) (hCsec : 0 ≤ Csecondary) (hCo : 0 ≤ Couter) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M T R S : ℝ),
      4 ≤ x → 1 ≤ M → 1 ≤ T → x = 4 * M * T →
      1 ≤ R → 1 ≤ S → R * S ≤ x →
      ∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → (∀ n ∈ N, (n : ℝ) ≤ 2 * T) →
      ∀ (a : ℤ), |(a : ℝ)| ≤ Cscale * x → ∀ (F : ℕ), (F : ℝ) ≤ 2 * T →
      ∀ (K : WExtractedKey), K ∈ wExtractedKeyBox (x ^ η) →
      ∀ (j cap : Fin 5 → ℕ) (positive : Bool) (b : ℕ) (t : WExtractedTuple × ℤ),
      t ∈ wAnalyticDyadicBlock
        (wExtractedKeyFiber (wFloorCutoff M (x ^ η)) N (Ioc 0 ⌊R * S⌋₊)
          a (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive →
      wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
        Real.sqrt (directJoinedSecondary κ δ ρ Cnonzero Csecondary Ccoeff x a R S K F j cap) /
          T ^ 2 ≤
      C * x ^ (100 * (κ + δ + ρ + η)) *
        (T * R ^ (3 / 4 : ℝ) * S ^ (3 / 2 : ℝ) / Real.sqrt x) := by
  obtain ⟨Cw, hCw, hweight⟩ := directPayKSecondary_weight_paid
    (ρ := ρ) (Ccoeff := Ccoeff) hscale hκ hδ hC hCsec
  let B : ℝ := 2048 * (256 * Real.sqrt 8) * Cw * Couter
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := Real.sqrt B + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C ^ 2 := by
    dsimp [C]
    nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]
  refine ⟨C, hCpos, ?_⟩
  intro x M T R S hx hM hT hxMT hR hS hRS N hN hNT a ha F hF K hK j cap positive b t ht
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have hZ : 1 ≤ x ^ η := Real.one_le_rpow hx1 hη
  have hZ0 : 0 ≤ x ^ η := by positivity
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hD : (1 : ℝ) ≤ K.D := by
    exact_mod_cast (wExtractedKeyFiber_positive hN hQ (mem_filter.mp ht).1).1
  have hdZ := (directLocalScale_key_bounds hZ0 hK).2
  obtain ⟨hk, hr, hs⟩ := directLocalScale_fullLevel_coordinates hN (by positivity)
    hR0.le hS0.le ht
  have hn := directPaySecondary_n_bound hN hQ hNT ht
  have hH := directLocalScale_floor_frequency_le hM0 hZ0 hN hQ ht
  rw [directLocalScale_frequency_change_variables hM0.ne' hT0.ne' hxMT] at hH
  obtain ⟨hHg, hAg, hqg⟩ := directPayKSecondary_growth_data hscale hx hη hη1 hM hT hxMT
    hR hS hRS hN hNT ha hF hK ht
  have hw := hweight x hx1 a K F j ha hHg hAg hqg
  have hw0 := directPaySecondary_weight_nonneg (κ := κ) (δ := δ) (ρ := ρ)
    (Csec := Csecondary) (Ccoeff := Ccoeff) (x := x) hC a K F j
  have he := directPaySecondary_energy_local (δ := δ) (ρ := ρ) (Ccoeff := Ccoeff)
    (x := x) hκ hC hCsec hT0.le a R S K F j cap hF
  have hscalar := directPaySecondary_scalar hD (Nat.cast_nonneg K.D') hdZ
    (by positivity : 0 < (2 : ℝ) ^ j 1) (by positivity : 0 < (2 : ℝ) ^ j 2)
    (by positivity : 0 < (2 : ℝ) ^ j 3) (by positivity : 0 < (2 : ℝ) ^ j 4)
    hZ hx0 hT hR hS (show 0 ≤ Couter * x ^ ρ by positivity)
    (show 0 ≤ (256 * Real.sqrt 8) *
      directPaySecondaryWeight κ δ ρ Cnonzero Csecondary Ccoeff x a K F j by positivity)
    hk hn hr hs (by convert hH using 1; ring)
  apply directPaySecondary_root_of_sq
    (show 0 ≤ wBlockAmplitude K j by unfold wBlockAmplitude; positivity)
    (show 0 ≤ directJoinedMass ρ Couter x T j by unfold directJoinedMass; positivity)
    (by positivity) (by positivity) he
  apply hscalar.trans
  have hp : x ^ (4 * ρ + 4 * κ + 11 * δ) * x ^ ρ * (x ^ η) ^ 6 ≤
      (x ^ (100 * (κ + δ + ρ + η))) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ η) 6, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_natCast (x ^ (100 * (κ + δ + ρ + η))) 2,
      ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num only [Nat.cast_ofNat]
    linarith
  calc
    _ ≤ 2048 * ((256 * Real.sqrt 8) * (Cw * x ^ (4 * ρ + 4 * κ + 11 * δ))) *
        (Couter * x ^ ρ) * (x ^ η) ^ 6 * T ^ 2 * R * Real.sqrt R * S ^ 3 / x := by gcongr
    _ = B * (x ^ (4 * ρ + 4 * κ + 11 * δ) * x ^ ρ * (x ^ η) ^ 6) *
        (T ^ 2 * R * Real.sqrt R * S ^ 3 / x) := by dsimp [B]; ring
    _ ≤ C ^ 2 * (x ^ (100 * (κ + δ + ρ + η))) ^ 2 *
        (T ^ 2 * R * Real.sqrt R * S ^ 3 / x) := by gcongr
    _ = _ := by
      rw [← directPaySecondary_body_sq hx0.le hR0 hS0.le]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayZeroEnvelope

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayZero_envelope
    {x T ε : ℝ} (hx : 4 ≤ x) (_hT : 0 ≤ T) (hTx : T ≤ x) (hε : 0 ≤ ε)
    (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ)
    (hF : (F : ℝ) ≤ 2 * T) (hn : (2 : ℝ)^j 2 ≤ 2*T)
    (hs : (2 : ℝ)^j 4 ≤ x) (hd : (K.1.2.1 : ℝ) ≤ x)
    (hH : (2 : ℝ)^j 0 ≤ x^10) :
    wGramResonanceScaleEnvelope K F j ε ≤ x ^ (44 * ε) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hf : ((F / K.1.1 : ℕ) : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (Nat.div_le_self F K.1.1)).trans (hF.trans (by linarith))
  have hp : (wGramResonanceScaleProductMax K F j : ℝ) ≤ x^14 := by
    unfold wGramResonanceScaleProductMax
    push_cast
    simp only [pow_succ]
    calc
      _ ≤ (x^10*2)*(2*x)*(x*2) := by gcongr
      _ = 8*x^12 := by ring
      _ ≤ x^2*x^12 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = _ := by ring
  have hp2 : x^2 ≤ x^14 := by exact pow_le_pow_right₀ hx1 (by omega)
  have hq : (wGramResonanceScaleDivisorMax K F j : ℝ) ≤ x^16 := by
    unfold wGramResonanceScaleDivisorMax
    push_cast
    calc
      _ ≤ x*((2*x)*2)+x^14 := by
        rw [pow_succ]
        gcongr
        exact hn.trans (by linarith)
      _ = 4*x^2+x^14 := by ring
      _ ≤ 5*x^14 := by linarith
      _ ≤ x^2*x^14 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = _ := by ring
  calc
    _ ≤ (x^14 : ℝ)^(2*ε) * (x^16 : ℝ)^ε := by
      unfold wGramResonanceScaleEnvelope
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hp (by positivity))
        (Real.rpow_le_rpow (by positivity) hq hε) (by positivity) (by positivity)
    _ = x^(44*ε) := by
      rw [← Real.rpow_natCast x 14, ← Real.rpow_natCast x 16,
        ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayZeroSquare

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayZero_square
    {ε ρ Czero Ccoeff Couter x T Z R S : ℝ}
    (hCz : 0 ≤ Czero) (_hCc : 0 ≤ Ccoeff) (hCo : 0 ≤ Couter)
    (hx : 0 < x) (hT : 0 < T) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ)
    (hD : 0 < K.D) (hF : (F : ℝ) ≤ 2*T) (hn : (2 : ℝ)^j 2 ≤ 2*T)
    (hk : (2 : ℝ)^j 1 ≤ R*S) (hr : (2 : ℝ)^j 3 ≤ R)
    (hfreq : (2 : ℝ)^j 0 ≤
      32*((K.D : ℝ)*2^j 1*2^j 3*2^j 4)*Z*T/x) :
    (wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
      Real.sqrt (directJoinedZero ε ρ Czero Ccoeff x K F j) / T^2)^2 ≤
    1024 * (Ccoeff^4*Couter*Czero) * x^(5*ρ) *
      wGramResonanceScaleEnvelope K F j ε * Z * (R^2*S/x) := by
  have hd : (1 : ℝ) ≤ K.D := by exact_mod_cast hD
  have hf : ((F / K.1.1 : ℕ) : ℝ) ≤ 2*T :=
    (Nat.cast_le.mpr (Nat.div_le_self F K.1.1)).trans hF
  have hh := directPayZero_scalar hd (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Nat.cast_nonneg (F/K.1.1)) hT hx hZ hR hS
    hfreq hn hf hk hr
  have hm : 0 ≤ directJoinedMass ρ Couter x T j := by
    unfold directJoinedMass
    positivity
  have hz : 0 ≤ directJoinedZero ε ρ Czero Ccoeff x K F j := by
    unfold directJoinedZero
    exact mul_nonneg (by positivity) (wGramResonanceScaleEnvelope_nonneg K F j ε)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hz]
  have hp : (x^ρ)^5 = x^(5*ρ) := by
    rw [← Real.rpow_natCast (x^ρ) 5, ← Real.rpow_mul hx.le]
    congr 1
    ring
  calc
    _ = (Ccoeff^4*Couter*Czero) * x^(5*ρ) * wGramResonanceScaleEnvelope K F j ε *
      (((K.D : ℝ)*2^j 1*2^j 3*2^j 4)⁻¹ ^ 2 * (8*2^j 1*2^j 3*T) *
        (2^j 1*(2^j 3*2^j 2*2^j 0*(F/K.1.1 : ℕ)*2^j 4)) / (T^2)^2) := by
      unfold directJoinedMass directJoinedZero wGramResonanceScaleBoxCard wBlockAmplitude
      push_cast
      rw [← hp]
      ring
    _ ≤ (Ccoeff^4*Couter*Czero) * x^(5*ρ) * wGramResonanceScaleEnvelope K F j ε *
      (1024*Z*(R^2*S/x)) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity)
        (wGramResonanceScaleEnvelope_nonneg K F j ε))
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayZero

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayZero_uniform
    (ε ρ η Czero Ccoeff Couter : ℝ)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hCz : 0 ≤ Czero) (hCc : 0 ≤ Ccoeff) (hCo : 0 ≤ Couter) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M T R S : ℝ),
      4 ≤ x → 1 ≤ M → 1 ≤ T → x = 4*M*T →
      1 ≤ R → 1 ≤ S → R*S ≤ x →
      ∀ (N : Finset ℕ) (a : ℤ) (b : ℕ) (K : WExtractedKey)
        (F : ℕ) (j : Fin 5 → ℕ) (positive : Bool) (t : WExtractedTuple × ℤ),
      (∀ n ∈ N, 0 < n) → (∀ n ∈ N, (n : ℝ) ≤ 2*T) →
      (F : ℝ) ≤ 2*T → K ∈ wExtractedKeyBox (x^η) →
      t ∈ wAnalyticDyadicBlock
        (wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊R*S⌋₊) a
          (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive →
      wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
        Real.sqrt (directJoinedZero ε ρ Czero Ccoeff x K F j) / T^2 ≤
      C * x^(100*(ε+ρ+η)) * (R*Real.sqrt S/Real.sqrt x) := by
  let B := Ccoeff^4*Couter*Czero
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨32*(B+1), by positivity, ?_⟩
  intro x M T R S hx hM hT hMT hR hS hRS N a b K F j positive t hN hNT hF hK ht
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hTx : T ≤ x := by nlinarith
  have hRx : R ≤ x := (le_mul_of_one_le_right hR0 hS).trans hRS
  have hSx : S ≤ x := (le_mul_of_one_le_left hS0 hR).trans hRS
  have hZ : 0 ≤ x^η := Real.rpow_nonneg hx0.le η
  have hZx : x^η ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hη1
  have hQ : ∀ q ∈ Ioc 0 ⌊R*S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hD := (wExtractedKeyFiber_positive hN hQ (mem_filter.mp ht).1).1
  obtain ⟨hk, hr, hs⟩ := directLocalScale_fullLevel_coordinates hN
    (mul_nonneg hR0 hS0) hR0 hS0 ht
  have hn := directPayZero_n_le hN hQ ht hNT
  have hfreq := directLocalScale_floor_frequency_le hM0 hZ hN hQ ht
  rw [directLocalScale_frequency_change_variables hM0.ne' hT0.ne' hMT] at hfreq
  have hDx : (K.D : ℝ) ≤ x^3 :=
    (directLocalScale_key_bounds hZ hK).1.trans (by gcongr)
  have hd : (K.1.2.1 : ℝ) ≤ x := by
    have hh := (mem_wExtractedKeyBox_iff.mp hK).2.1
    exact ((Nat.cast_le.mpr hh).trans (Nat.floor_le hZ)).trans hZx
  have hHx : (2 : ℝ)^j 0 ≤ x^10 := by
    calc
      _ ≤ 32*((K.D : ℝ)*2^j 1*2^j 3*2^j 4)*(x^η)*T/x := hfreq
      _ ≤ 32*(x^3*x*x*x)*x*x/x := by
        gcongr
        · exact hk.trans hRS
        · exact hr.trans hRx
        · exact hs.trans hSx
      _ = 32*x^7 := by field_simp
      _ ≤ x^3*x^7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (x-4)]
      _ = _ := by ring
  have he := directPayZero_envelope hx hT0.le hTx hε K F j hF hn
    (hs.trans hSx) hd hHx
  have hh := directPayZero_square (ε := ε) (ρ := ρ) hCz hCc hCo hx0 hT0 hZ hR0 hS0 K F j hD
    hF hn hk hr hfreq
  have hpow : x^(5*ρ) * x^(44*ε) * x^η ≤ (x^(100*(ε+ρ+η)))^2 := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_natCast (x^(100*(ε+ρ+η))) 2, ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num
    linarith
  have hconst : 1024*B ≤ (32*(B+1))^2 := by nlinarith [sq_nonneg B]
  have hbase : (R*Real.sqrt S/Real.sqrt x)^2 = R^2*S/x := by
    rw [div_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hx0.le]
  have hfinal : (wBlockAmplitude K j * Real.sqrt (directJoinedMass ρ Couter x T j) *
      Real.sqrt (directJoinedZero ε ρ Czero Ccoeff x K F j) / T^2)^2 ≤
      (32*(B+1)*x^(100*(ε+ρ+η))*(R*Real.sqrt S/Real.sqrt x))^2 := by
    calc
      _ ≤ 1024*B*x^(5*ρ)*x^(44*ε)*x^η*(R^2*S/x) := by
        apply hh.trans
        dsimp [B]
        gcongr
      _ = (1024*B)*(x^(5*ρ)*x^(44*ε)*x^η)*(R^2*S/x) := by ring
      _ ≤ (32*(B+1))^2*(x^(100*(ε+ρ+η)))^2*(R^2*S/x) := by
        gcongr
      _ = _ := by rw [mul_pow, mul_pow, hbase]; ring
  exact (sq_le_sq₀ (by unfold wBlockAmplitude; positivity) (by positivity)).mp hfinal

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKCell

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_retained_cell_kscale (k m : ℕ) {Cscale ε η : ℝ}
    (hCscale : 1 ≤ Cscale)
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η < ε)
    (hbudget : 400*η ≤ ε/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M ν : ℝ),
      4 ≤ x → 1 ≤ M → ε ≤ ν → ν ≤ 1/10+ε/10 → x = 4*M*x^ν →
      ∀ (N : Finset ℕ), (∀ n ∈ N, x^ν ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x^ν) →
      ∀ (a : ℤ), a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      ∀ (K : WExtractedKey), K ∈ wExtractedKeyBox (x^η) →
      ∀ (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
        (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      (wAnalyticDyadicBlock (wExtractedKeyFiber (wFloorCutoff M (x^η)) N
        (Ioc 0 ⌊(x^c2RExponent ν ε)*(x^c2SExponent ν ε)⌋₊) a (c2FiveSmallMask x η)
        (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K) j positive).Nonempty →
      wBlockAmplitude K j *
        ‖∑ t ∈ wCoprimeFiber x N (x^c2SExponent ν ε)
          (wGramPrefix N a x η (x^c2RExponent ν ε) (x^c2SExponent ν ε)
            M (x^η) K b j cap positive) c,
          (wExtractedCoefficient (betaClean β a)
            (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ t.1 : ℂ) *
            wExtractedArithmeticPhase a t.2 t.1‖ ≤ C*(x^ν)^2*x^(-(ε/2)) := by
  obtain ⟨Cz,Cn,Cs,Ct,Cj,Ca,Cc,Co,hz,hn,hs,ht,hj,ha,hc,ho,hprod⟩ :=
    direct_retained_prefix_three_terms k m hη hη hη hη
  obtain ⟨Bz,hBz,hzero⟩ := directPayZero_uniform η η η Cz Cc Co
    hη.le hη.le hη.le hη1 hz.le hc.le ho.le
  obtain ⟨Bm,hBm,hmain⟩ := directPayKMain_uniform Cscale η η η η Cn Ct Cj Ca Cc Co
    hCscale hη.le hη hη.le hη.le hη1 hn.le ht.le hj.le ha.le ho.le
  obtain ⟨Bs,hBs,hsec⟩ := directJoinedKSecondary_uniform
    (κ := η) (δ := η) (ρ := η) (η := η) (Cnonzero := Cn)
    (Csecondary := Cs) (Ccoeff := Cc) (Couter := Co)
    hCscale hη.le hη hη.le hη.le hη1 hn.le hs.le ho.le
  refine ⟨Bz+Bs+Bm, by positivity, ?_⟩
  intro x M ν hx hM hεν hν hMT N hN a ha0 hax K hK b j cap positive c β γ ζ hβ hγ hζ hne
  obtain ⟨t,htmem⟩ := hne
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < x^ν := Real.rpow_pos_of_pos hx0 ν
  have hT1 : 1 ≤ x^ν := Real.one_le_rpow hx1 (by linarith)
  have hNT : ∀ n ∈ N, (n : ℝ) ≤ 2*x^ν := fun n hn => (hN n hn).2
  have hNp : ∀ n ∈ N, 0 < n := by
    intro n hn
    exact_mod_cast hT0.trans_le (hN n hn).1
  have hNX : ∀ n ∈ N, (n : ℝ) ≤ x := by
    intro n hn
    have hh := (hN n hn).2
    nlinarith
  have hF : (⌊2*x^ν⌋₊ : ℝ) ≤ 2*x^ν := Nat.floor_le (by positivity)
  have hNF : ∀ n ∈ N, n ≤ ⌊2*x^ν⌋₊ := fun n hn => Nat.le_floor (hNT n hn)
  obtain ⟨hR,hS,hRS,_⟩ := c2_extended_factor_levels hx1 hε hεν hν
  have hRSx : (x^c2RExponent ν ε)*(x^c2SExponent ν ε) ≤ x := by
    rw [hRS]
    calc
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one x
  have hRx : x^c2RExponent ν ε ≤ x :=
    (le_mul_of_one_le_right (by positivity) hS).trans hRSx
  have hSx : x^c2SExponent ν ε ≤ x :=
    (le_mul_of_one_le_left (by positivity) hR).trans hRSx
  have hp := hprod x hx1 N ⌊2*x^ν⌋₊ a x η (x^c2RExponent ν ε) (x^c2SExponent ν ε)
    M (x^η) (x^ν) ε K b j cap positive c β γ ζ ha0 (by positivity) (by positivity)
    hRx hSx hRSx (by linarith) (by positivity) (fun n hn => (hN n hn).1) hNT hNF hNX
    (by linarith) hηε (Real.rpow_le_rpow_of_exponent_le hx1 hεν) hβ hγ hζ
  have hzpay := hzero x M (x^ν) (x^c2RExponent ν ε) (x^c2SExponent ν ε)
    hx hM hT1 hMT hR hS hRSx N a b K ⌊2*x^ν⌋₊ j positive t hNp hNT hF hK htmem
  have hmpay := hmain x M (x^ν) (x^c2RExponent ν ε) (x^c2SExponent ν ε)
    hx hM hT1 hMT hR hS hRSx N hNp hNT a hax ⌊2*x^ν⌋₊ hF b K hK j cap positive t htmem
  have hspay := hsec x M (x^ν) (x^c2RExponent ν ε) (x^c2SExponent ν ε)
    hx hM hT1 hMT hR hS hRSx N hNp hNT a hax ⌊2*x^ν⌋₊ hF K hK j cap positive b t htmem
  have hzmono := c2_extended_zero_monomial hx1 hε hεν hν
    (show 100*(η+η+η) ≤ ε/4 by linarith)
  have hmmono := c2_extended_main_monomial hx1 hε hεν hν
    (show 100*(η+η+η+η) ≤ ε/4 by linarith)
  have hsmono := c2_extended_secondary_monomial hx1 hε hεν hν
    (show 100*(η+η+η+η) ≤ ε/4 by linarith)
  have hzfin := hzpay.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hzmono hBz.le)
  have hmfin := hmpay.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmmono hBm.le)
  have hsfin := hspay.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsmono hBs.le)
  have hzfin' := (div_le_iff₀ (sq_pos_of_pos hT0)).mp hzfin
  have hmfin' := (div_le_iff₀ (sq_pos_of_pos hT0)).mp hmfin
  have hsfin' := (div_le_iff₀ (sq_pos_of_pos hT0)).mp hsfin
  dsimp only at hp
  change _ ≤ wBlockAmplitude K j * Real.sqrt (directJoinedMass η Co x (x^ν) j) *
    (Real.sqrt (directJoinedZero η η Cz Cc x K ⌊2*x^ν⌋₊ j) +
     Real.sqrt (directJoinedSecondary η η η Cn Cs Cc x a (x^c2RExponent ν ε)
       (x^c2SExponent ν ε) K ⌊2*x^ν⌋₊ j cap) +
     Real.sqrt (directJoinedMain η η η Cn Ct Cj Ca Cc x a (x^c2RExponent ν ε)
       (x^c2SExponent ν ε) K ⌊2*x^ν⌋₊ j cap)) at hp
  apply hp.trans
  rw [mul_add, mul_add]
  nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKKey

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_key_kscale (k m : ℕ) {Cscale ε η : ℝ}
    (hCscale : 1 ≤ Cscale)
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η < ε)
    (hbudget : 400*η ≤ ε/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ M ν : ℝ,
      1 ≤ M → ε ≤ ν → ν ≤ 1/10+ε/10 → x = 4*M*x^ν →
      ∀ (N : Finset ℕ), (∀ n ∈ N, x^ν ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x^ν) →
      ∀ (a : ℤ), a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      ∀ (K : WExtractedKey), K ∈ wExtractedKeyBox (x^η) →
      ∀ (b : ℕ) (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      let U := wExtractedKeyFiber (wFloorCutoff M (x^η)) N
        (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) a (c2FiveSmallMask x η)
        (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K
      wAnalyticKeyPrefixMajorant U K (betaClean β a)
        (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a ≤
      C*(x^ν)^2*x^(η-ε/2)*((U.image wAnalyticDyadicKey).card : ℝ) := by
  obtain ⟨C,hC,hcell⟩ := direct_retained_cell_kscale k m hCscale hε hη hη1 hηε hbudget
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_wCoprimeLabel_image_card_le hη,
    eventually_ge_atTop (4 : ℝ)] with x hpartition hx
  intro M ν hM hεν hν hMT N hN a ha hax K hK b β γ ζ hβ hγ hζ
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < x^ν := Real.rpow_pos_of_pos hx0 ν
  have hNp : ∀ n ∈ N, 0 < n := by
    intro n hn
    exact_mod_cast hT0.trans_le (hN n hn).1
  have hNT : ∀ n ∈ N, (n : ℝ) ≤ 2*x^ν := fun n hn => (hN n hn).2
  have hRS := (c2_extended_factor_levels hx1 hε hεν hν).2.2.1
  let U := wExtractedKeyFiber (wFloorCutoff M (x^η)) N
    (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) a (c2FiveSmallMask x η)
    (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K
  have hQ : ∀ q ∈ Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hpair := wCoprimePairBound_extended_le hx hε hεν hν hNT
  have hblock (j : Fin 5 → ℕ) (positive : Bool) :
      wBlockAmplitude K j * wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j positive)
        j (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a ≤
      x^η*(C*(x^ν)^2*x^(-(ε/2))) := by
    apply direct_block_prefix_assembly x (x^c2SExponent ν ε) N U K j positive
      (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a
      (C*(x^ν)^2*x^(-(ε/2))) (x^η)
    · exact hpartition (wFloorCutoff M (x^η)) N _ a η _ _ b K
        (wAnalyticDyadicBlock U j positive) hNp hQ hpair (fun t ht => (mem_filter.mp ht).1)
    · positivity
    · intro c hc cap _hcap
      obtain ⟨t,ht,_⟩ := mem_image.mp hc
      have hne : (wAnalyticDyadicBlock (wExtractedKeyFiber (wFloorCutoff M (x^η)) N
          (Ioc 0 ⌊(x^c2RExponent ν ε)*(x^c2SExponent ν ε)⌋₊) a (c2FiveSmallMask x η)
          (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K) j positive).Nonempty := by
        simpa only [hRS] using (show (wAnalyticDyadicBlock U j positive).Nonempty from ⟨t,ht⟩)
      have hp := hcell x M ν hx hM hεν hν hMT N hN a ha hax K hK
        b j cap positive c β γ ζ hβ hγ hζ hne
      unfold wAnalyticPrefixSum
      rw [direct_prefix_coprime_commute]
      simpa only [wGramPrefix, hRS] using hp
  have hkey := direct_key_prefix_assembly U K (betaClean β a)
    (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a
    (x^η*(C*(x^ν)^2*x^(-(ε/2)))) ((U.image wAnalyticDyadicKey).card : ℝ)
    (by positivity) le_rfl (fun j _ positive => hblock j positive)
  apply hkey.trans_eq
  rw [Real.rpow_sub hx0]
  rw [Real.rpow_neg hx0.le]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKTotalCost

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_total_prefix_cost_kscale (i k m : ℕ) {Cscale ε η : ℝ}
    (hCscale : 1 ≤ Cscale)
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η < ε)
    (hbudget : 416*η ≤ ε/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ M ν : ℝ,
      1 ≤ M → ε ≤ ν → ν ≤ 1/10+ε/10 → x = 4*M*x^ν →
      ∀ (N : Finset ℕ), (∀ n ∈ N, x^ν ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x^ν) →
      ∀ (U : Finset ℕ) (α : ℕ → ℝ),
      (∀ n ∈ U, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*M) →
      (∀ n ∈ U, |α n| ≤ (fouvryTau i n : ℝ)) →
      ∀ (a : ℤ), a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      ∀ (K : WExtractedKey), K ∈ wExtractedKeyBox (x^η) →
      ∀ (b : ℕ) (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      let L := x^((5-5*ν)/9-ε)
      let V := wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊) a
        (c2FiveSmallMask x η) (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K
      3072*M*(∑ n ∈ U, α n^2)*(Nat.log 2 ⌈L^2/M*x^η⌉₊ + 1 : ℕ)*(x^η)^7*
        wAnalyticVariationConstant (Cscale*x^η)*
        wAnalyticKeyPrefixMajorant V K (betaClean β a)
          (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a ≤
      C*x^2*x^(-(ε/4)) := by
  obtain ⟨Ck,hCk,hkey⟩ := direct_key_kscale k m hCscale hε hη hη1 hηε (by linarith)
  obtain ⟨Ca,hCa,halpha⟩ := direct_alpha_mass_subpower i hη
  obtain ⟨Cv0,hCv0,hcost⟩ := direct_analytic_prefactor_subpower hη.le hη1 hη
  let Cv := Cscale^5*Cv0
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  refine ⟨192*Ca*Cv*Ck, by positivity, ?_⟩
  filter_upwards [hkey, eventually_ge_atTop (4 : ℝ)] with x hkx hx
  intro M ν hM hεν hν hMT N hN U α hU hα a ha hax K hK b β γ ζ hβ hγ hζ
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < x^ν := Real.rpow_pos_of_pos hx0 ν
  have hT1 : 1 ≤ x^ν := Real.one_le_rpow hx1 (by linarith)
  have hNp : ∀ n ∈ N, 0 < n := by
    intro n hn
    exact_mod_cast hT0.trans_le (hN n hn).1
  have hNX : ∀ n ∈ N, (n : ℝ) ≤ x := by
    intro n hn
    have hh := (hN n hn).2
    nlinarith
  have hMx : 2*M ≤ x := by nlinarith
  let L := x^((5-5*ν)/9-ε)
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hLx : L ≤ x := by
    calc
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one x
  let V := wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊) a
    (c2FiveSmallMask x η) (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K
  let d : ℝ := (V.image wAnalyticDyadicKey).card
  let J : ℝ := (Nat.log 2 ⌈L^2/M*x^η⌉₊ + 1 : ℕ)
  let v := wAnalyticVariationConstant (Cscale*x^η)
  let p := wAnalyticKeyPrefixMajorant V K (betaClean β a)
    (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a
  have hp : p ≤ Ck*(x^ν)^2*x^(η-ε/2)*d :=
    hkx M ν hM hεν hν hMT N hN a ha hax K hK b β γ ζ hβ hγ hζ
  have hc0 := hcost x L M (by linarith) hL0 hLx hM N hNp hNX a (c2FiveSmallMask x η)
    (x^c2RExponent ν ε) (x^c2SExponent ν ε) (highOmegaCutoff x) b K
  have hc : J*(x^η)^7*v*d ≤ Cv*x^(12*η+η) := by
    have hv := wAnalyticVariationConstant_kscale hCscale (show 0 ≤ x^η by positivity)
    calc
      _ ≤ J*(x^η)^7*(Cscale^5*wAnalyticVariationConstant (x^η))*d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv (by dsimp only [J]; positivity)) (Nat.cast_nonneg _)
      _ = Cscale^5*(J*(x^η)^7*wAnalyticVariationConstant (x^η)*d) := by ring
      _ ≤ Cscale^5*(Cv0*x^(12*η+η)) :=
        mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ = _ := by dsimp [Cv]; ring
  have hαb := halpha x M hx1 hM hMx U α hU hα
  have hv0 : 0 ≤ v := wAnalyticVariationConstant_nonneg (by positivity)
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hp0 : 0 ≤ p := wAnalyticKeyPrefixMajorant_nonneg _ _ _ _ _ _ _
  change 3072*M*(∑ n ∈ U, α n^2)*J*(x^η)^7*v*p ≤ _
  calc
    _ ≤ 3072*M*(Ca*M*x^η)*J*(x^η)^7*v*(Ck*(x^ν)^2*x^(η-ε/2)*d) := by gcongr
    _ = 3072*M*(Ca*M*x^η)*(J*(x^η)^7*v*d)*(Ck*(x^ν)^2*x^(η-ε/2)) := by ring
    _ ≤ 3072*M*(Ca*M*x^η)*(Cv*x^(12*η+η))*(Ck*(x^ν)^2*x^(η-ε/2)) := by gcongr
    _ = (192*Ca*Cv*Ck)*x^2*x^(15*η-ε/2) := by
      have hpow : x^η*x^(12*η+η)*x^(η-ε/2) = x^(15*η-ε/2) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      calc
        _ = (192*Ca*Cv*Ck)*(4*M*x^ν)^2*(x^η*x^(12*η+η)*x^(η-ε/2)) := by ring
        _ = _ := by rw [← hMT, hpow]
    _ ≤ _ := by
      gcongr
      linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKC2

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_wellFactorable_signedError_sq_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4*M*T z = x → ε ≤ ν → ν ≤ 1/10+ε/10 → T z = x^ν →
      ∀ U : Finset ℕ, (∀ n ∈ U, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*M) →
      ∀ α c : ℕ → ℝ, (∀ n ∈ U, |α n| ≤ (fouvryTau i n : ℝ)) →
      SignedWellFactorable j (x^((5-5*ν)/9-ε)) c →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError U (N z) (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) α (β z) c a ^ 2 ≤
        2*x^2/Real.log x^A := by
  obtain ⟨η,hη,hη1,hηε,hbudget⟩ := c2_direct_common_exponent hε
  obtain ⟨C,hC,hcost⟩ := direct_total_prefix_cost_kscale i k j hCscale hε hη hη1 hηε hbudget
  have hpow := direct_power_to_log C hC.le A (show 0 < ε/4 by positivity)
  filter_upwards [hcost, hpow,
    wellFactorable_signedError_sq_le_floor_prefix_kscale (i := i) (j := j) A
      hSW hT hN hβ hCscale hε hη] with x hcostx hpowx hreduce
  intro z M ν hM hMT hεν hν hTν U hU α c hα hc a ha hax
  obtain ⟨_hRS,γ,ζ,_hγs,_hζs,hγ,hζ,_hcγ,hred⟩ :=
    hreduce z M ν hM hMT hεν hν hTν U hU α c hα hc
  obtain ⟨b,_hb,K,hK,herr⟩ := hred a ha hax
  have hNT : ∀ n ∈ N z, x^ν ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x^ν := by
    simpa only [hTν] using hN z
  have heq : x = 4*M*x^ν := by rw [← hTν]; exact hMT.symm
  have hterm := hcostx M ν hM hεν hν heq (N z) hNT U α hU hα
    a ha hax K hK b (β z) γ ζ (hβ z) hγ hζ
  dsimp only at herr hterm
  calc
    _ ≤ _ := herr
    _ ≤ C*x^2*x^(-(ε/4)) + x^2/Real.log x^A := add_le_add hterm le_rfl
    _ ≤ x^2/Real.log x^A + x^2/Real.log x^A := add_le_add hpowx le_rfl
    _ = _ := by ring

theorem direct_wellFactorable_signedError_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4*M*T z = x → ε ≤ ν → ν ≤ 1/10+ε/10 → T z = x^ν →
      ∀ U : Finset ℕ, (∀ n ∈ U, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*M) →
      ∀ α c : ℕ → ℝ, (∀ n ∈ U, |α n| ≤ (fouvryTau i n : ℝ)) →
      SignedWellFactorable j (x^((5-5*ν)/9-ε)) c →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      |signedError U (N z) (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) α (β z) c a| ≤
        x/Real.log x^A := by
  filter_upwards [direct_wellFactorable_signedError_sq_kscale (i := i) (j := j) (2*A+2)
    hSW hT hN hβ hCscale hε, Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with x hsq hlog hx
  intro z M ν hM hMT hεν hν hTν U hU α c hα hc a ha hax
  have hh := hsq z M ν hM hMT hεν hν hTν U hU α c hα hc a ha hax
  have hl0 : 0 < Real.log x := by linarith
  have hden : (Real.log x^A)^2 * 2 ≤ Real.log x^(2*A+2) := by
    rw [pow_add, show 2*A = A*2 by omega, pow_mul]
    exact mul_le_mul_of_nonneg_left (by nlinarith : (2 : ℝ) ≤ Real.log x^2) (sq_nonneg _)
  have hr : 2*x^2/Real.log x^(2*A+2) ≤ (x/Real.log x^A)^2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hl0 _) (sq_pos_of_pos (pow_pos hl0 A))).2
    nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg x)]
  have hf := hh.trans hr
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hf)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9GridIndex

open scoped BigOperators

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable section

def fouvryG9GridIndex (ρ t : ℝ) : ℕ := ⌊Real.log t / Real.log ρ⌋₊

theorem fouvryG9GridIndex_bounds {ρ t : ℝ} (hρ : 1 < ρ) (ht : 1 ≤ t) :
    ρ ^ fouvryG9GridIndex ρ t ≤ t ∧ t < ρ ^ (fouvryG9GridIndex ρ t + 1) := by
  have hr : 0 < ρ := lt_trans zero_lt_one hρ
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have hq : 0 ≤ Real.log t / Real.log ρ :=
    div_nonneg (Real.log_nonneg ht) hl.le
  constructor
  · apply (Real.log_le_log_iff (pow_pos hr _) ht0).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le hq)
  · apply (Real.log_lt_log_iff ht0 (pow_pos hr _)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (Real.log t / Real.log ρ))

theorem fouvryG9GridIndex_mono {ρ t N : ℝ} (hρ : 1 < ρ)
    (ht : 1 ≤ t) (htN : t ≤ N) :
    fouvryG9GridIndex ρ t ≤ fouvryG9GridIndex ρ N := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one ht) htN) (Real.log_pos hρ).le

end

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9LongCoefficient

open scoped BigOperators

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable section

def fouvryG9LongLabels (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((range (N + 1)) ×ˢ (range (N + 1))).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1.Coprime N ∧
    (N : ℝ) ^ (1/3 : ℝ) ≤ z.1 ∧
    ρ ^ k.2.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) < ρ ^ (k.2.1 + 1) ∧
    ρ ^ k.2.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) < ρ ^ (k.2.2 + 1)

def fouvryG9LongProducts (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : Finset ℕ :=
  (fouvryG9LongLabels N ρ k).image fun z => z.1 * z.2

theorem fouvryG9LongProducts_bounds {N : ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {k : ℕ × ℕ × ℕ} {m : ℕ} (hm : m ∈ fouvryG9LongProducts N ρ k) :
    ρ ^ (k.2.1 + k.2.2) ≤ (m : ℝ) ∧
      (m : ℝ) < ρ ^ 2 * ρ ^ (k.2.1 + k.2.2) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
  obtain ⟨_, hs, ht, _, _, hslo, hshi, htlo, hthi⟩ := mem_filter.mp hz
  have hr : 0 < ρ := lt_trans zero_lt_one hρ
  rw [Nat.cast_mul, pow_add]
  constructor
  · exact mul_le_mul hslo htlo (pow_nonneg hr.le _) (Nat.cast_nonneg _)
  · have hh := mul_lt_mul hshi hthi.le
      (show (0 : ℝ) < z.2 by exact_mod_cast ht.pos)
      (pow_nonneg hr.le (k.2.1 + 1))
    rw [pow_succ, pow_succ] at hh
    nlinarith only [hh]

theorem fouvryG9LongProducts_le_two {N : ℕ} {ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5 / 4) {k : ℕ × ℕ × ℕ} {m : ℕ}
    (hm : m ∈ fouvryG9LongProducts N ρ k) :
    (m : ℝ) ≤ 2 * ρ ^ (k.2.1 + k.2.2) := by
  have hr : 0 < ρ := lt_trans zero_lt_one hρ
  have hs : ρ ^ 2 ≤ 2 := by nlinarith
  exact (fouvryG9LongProducts_bounds hρ hm).2.le.trans
    (mul_le_mul_of_nonneg_right hs (pow_nonneg hr.le _))

end

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9GridCost

open scoped BigOperators

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable section

theorem fouvryG9GridCost_log_window {n K x : ℝ} (hK : 1 ≤ K)
    (hn : 0 < n)
    (hlarge : 2 * Real.log K ≤ Real.log n) (hx : n / K ≤ x) :
    0 < x ∧ Real.log n / 2 ≤ Real.log x := by
  have hKpos : 0 < K := by linarith
  have hlower : 0 < n / K := div_pos hn hKpos
  have hmono := Real.log_le_log hlower hx
  rw [Real.log_div (ne_of_gt hn) (ne_of_gt hKpos)] at hmono
  exact ⟨lt_of_lt_of_le hlower hx, by linarith⟩

theorem fouvryG9GridCost_one {n K x E : ℝ} (A : ℕ) (hK : 1 ≤ K)
    (hn : 0 < n) (hlog : 1 ≤ Real.log n)
    (hlarge : 2 * Real.log K ≤ Real.log n)
    (hxlo : n / K ≤ x) (hxhi : x ≤ 4 * n)
    (hE : |E| ≤ x / Real.log x ^ (A + 4)) :
    |E| ≤ (4 * 2 ^ (A + 4)) * n / Real.log n ^ (A + 4) := by
  obtain ⟨hxpos, hxlog⟩ := fouvryG9GridCost_log_window hK hn hlarge hxlo
  have hln : 0 < Real.log n := by linarith
  have hlx : 0 < Real.log x := by linarith
  have hp : Real.log n ^ (A + 4) ≤
      2 ^ (A + 4) * Real.log x ^ (A + 4) := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ hln.le (show Real.log n ≤ 2 * Real.log x by linarith) (A + 4)
  apply hE.trans
  apply (div_le_div_iff₀ (pow_pos hlx _) (pow_pos hln _)).2
  calc
    x * Real.log n ^ (A + 4) ≤ (4 * n) *
        (2 ^ (A + 4) * Real.log x ^ (A + 4)) :=
      mul_le_mul hxhi hp (by positivity) (by positivity)
    _ = _ := by ring

theorem fouvryG9GridCost_scalar {n D C : ℝ} (A : ℕ)
    (hn : 0 ≤ n) (hl : 0 < Real.log n) (hDC : D * C ≤ Real.log n) :
    (D * Real.log n ^ 3) * (C * n / Real.log n ^ (A + 4)) ≤
      n / Real.log n ^ A := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hl _) (pow_pos hl _)).2
  have h := mul_le_mul_of_nonneg_right hDC
    (show 0 ≤ n * Real.log n ^ 3 * Real.log n ^ A by positivity)
  convert h using 1 <;> (try simp only [pow_add]) <;> ring

end

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end
