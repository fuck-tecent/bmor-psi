import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronBox
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ExplicitMajor
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SmallTwists
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MangoldtCauchy
import Conjectures.Goldbach.KcTargetThm113Powers.VaughanClosure

namespace GoldbachCor110

open Filter Finset Complex ArithmeticFunction KcThm26
open GoldbachPowers113 GoldbachPowers113.PerronBoundary GoldbachPowers113.Twist
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICombined GoldbachPreparation.VaughanClosure
open scoped Classical

noncomputable section

def markLam (N i : ℕ) : ℝ := (7 : ℝ) ^ (i - 1) * (91105 / 4) * Real.log (Real.log N)

def markScales (N : ℕ) : ℕ := ⌈6300000000 * Real.log (Real.log (N : ℝ)) / Real.log 2⌉₊

theorem log_subpower {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, K * (1 + Real.log L) ≤ L ^ b := by
  let D := max 1 K
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have h := (isLittleO_log_rpow_atTop hb).bound (show 0 < 1 / (2 * D) by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)] with L hl hlog _hL
  change ‖Real.log L‖ ≤ _ * ‖L ^ b‖ at hl
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hl
  calc K * (1 + Real.log L) ≤ D * (2 * Real.log L) :=
          mul_le_mul (le_max_right ..) (by linarith) (by linarith) hD.le
       _ ≤ D * (2 * ((1 / (2 * D)) * L ^ b)) := by gcongr
       _ = _ := by field_simp

theorem family_seven : ∀ᶠ N : ℕ in atTop, Family N 7 (markLam N) (91105 / 4) (1 / 1000) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (log_subpower (by norm_num : (0 : ℝ) < 1 / 1000) ((7 : ℝ) ^ 6 * (91105 / 4))),
    hl.eventually_ge_atTop 1] with N h hL
  have hlog := Real.log_nonneg hL
  refine ⟨by norm_num [markLam], ?_, ?_⟩
  · change (7 : ℝ) ^ 6 * (91105 / 4) * Real.log (Real.log N) ≤ _
    exact le_trans (by nlinarith only [hlog] : _ ≤ (7 : ℝ) ^ 6 * (91105 / 4) * (1 + Real.log (Real.log N))) h
  · intro i hi _
    have he : i = i - 1 + 1 := by omega
    simp only [markLam, Nat.add_sub_cancel]
    conv_rhs => rw [he, pow_succ]
    ring_nf
    exact le_rfl

theorem mark_scales_upper {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, (markScales N : ℝ) ≤ (Real.log (N : ℝ)) ^ b := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := 6300000000 / Real.log 2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [hl.eventually (log_subpower hb (K + 1)), hl.eventually_ge_atTop 1] with N h hL
  have hx := Real.log_nonneg hL
  change 0 ≤ Real.log (Real.log (N : ℝ)) at hx
  have he : 6300000000 * Real.log (Real.log N) / Real.log 2 = K * Real.log (Real.log N) := by dsimp [K]; ring
  change (⌈_⌉₊ : ℝ) ≤ _
  rw [he]
  exact (Nat.ceil_lt_add_one (mul_nonneg hk hx)).le.trans
    ((by nlinarith only [hk, hx] : _ ≤ (K + 1) * (1 + Real.log (Real.log N))).trans h)

theorem mark_scales_cover (N : ℕ) (hL : 0 < Real.log (N : ℝ)) {a : ℕ}
    (ha : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ)) : a ≤ 2 ^ markScales N := by
  have h2 : 0 < Real.log 2 := by positivity
  have h := Nat.le_ceil (6300000000 * Real.log (Real.log (N : ℝ)) / Real.log 2)
  have he := (div_le_iff₀ h2).mp h
  exact_mod_cast ha.trans (show (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ≤ (2 : ℝ) ^ markScales N by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by
      change _ ≤ (markScales N : ℝ) * Real.log 2 at he
      linarith))

def sevenTwist : ℝ := majorTwist (1 / 100) (26 / 5) (869 / 200)

theorem marked_prime_twists :
    ∀ᶠ N : ℕ in atTop, HypP N (869 / 200) sevenTwist ((91105 / 4) * Real.log (Real.log N)) := by
  obtain ⟨C, hC, h⟩ := prime_twist_interval
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow (r : ℝ) : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ r ≤ n := by
    have hf := ((isLittleO_log_rpow_rpow_atTop r (show (0 : ℝ) < 1 by norm_num)).bound zero_lt_one)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop 2] with n hn _h2
    change ‖(Real.log (n : ℝ)) ^ r‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  filter_upwards [hl.eventually_ge_atTop (max 100 (1024 * C)), hpow (2 * (91105 / 4)),
    hpow (869 / 200), eventually_ge_atTop 4] with N hL hp hqN hN
  let L := Real.log (N : ℝ)
  change max 100 (1024 * C) ≤ L at hL
  have hL100 := (le_max_left ..).trans hL
  have hLC := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA : sevenTwist = 8747 / 25 := by norm_num [sevenTwist, majorTwist]
  have hAl : 1 ≤ L ^ sevenTwist := Real.one_le_rpow hL1 (by rw [hA]; norm_num)
  have hBexp (s : ℝ) : Real.exp (s * Real.log L) = L ^ s := by rw [Real.rpow_def_of_pos hLp, mul_comm]
  intro κ _hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  change (κ : ℝ) ≤ L ^ (869 / 200 : ℝ) at hkL
  change |t| ≤ L ^ sevenTwist at ht
  change Real.exp ((91105 / 4) * Real.log L) / 2 ≤ P at hlo
  change P ≤ Real.exp (2 * ((91105 / 4) * Real.log L)) at hhi
  rw [hBexp] at hlo
  rw [← mul_assoc, hBexp] at hhi
  have hx := hhi.trans hp
  have hlower : 100 ≤ L ^ (91105 / 4 : ℝ) :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 91105 / 4 by norm_num))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab]; simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-sevenTwist))
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3 : ℝ) ≤ a)
  have _hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have _hkpos : (0 : ℝ) < (N * κ : ℕ) := by exact_mod_cast (NeZero.pos (N * κ))
  have hla : 1 ≤ Real.log (a : ℝ) := by
    have h10 : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
  have hlg : Real.log (b : ℝ) - Real.log a ≤ 1 := by
    have hr : (b : ℝ) ≤ 2 * a := by linarith
    have ha0 : (0 : ℝ) < a := by positivity
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hh := Real.log_le_log hb0 hr
    rw [Real.log_mul (by norm_num) ha0.ne'] at hh
    linarith only [hh, Real.log_two_lt_d9]
  have hbound := h χ t a b hχ ha3 hab hla
  have hfactor : 2 + (|t| + 1) * (Real.log b - Real.log a) ≤ 4 * L ^ sevenTwist := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ |t| + 1) hlg, ht, hAl]
  have hqn : (κ : ℝ) ≤ N := hkL.trans hqN
  have hlog : Real.log (2 * ((N * κ : ℕ) : ℝ) * b) ≤ 4 * L := by
    have harg : 2 * ((N * κ : ℕ) : ℝ) * b ≤ (N : ℝ) ^ 4 := by
      push_cast
      calc 2 * (N * κ : ℝ) * b ≤ 2 * ((N : ℝ) * N) * (2 * N) := by
             apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqn hNpos.le) (by norm_num))
               (by linarith) (by positivity) (by positivity)
           _ ≤ (N : ℝ) ^ 4 := by
             have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
             nlinarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 3)]
    calc Real.log (2 * ((N * κ : ℕ) : ℝ) * b) ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) harg
         _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlog0 : 0 ≤ Real.log (2 * ((N * κ : ℕ) : ℝ) * b) := Real.log_nonneg (by
    have hk1 : (1 : ℝ) ≤ N * κ := by exact_mod_cast (by nlinarith : 1 ≤ N * κ)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    push_cast; nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hb1])
  have hsqrt : Real.sqrt b ≤ 2 * Real.sqrt P := by
    have hbnn := Real.sqrt_nonneg (b : ℝ); have hpnn := Real.sqrt_nonneg P
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : 0 ≤ (b : ℝ)), Real.sq_sqrt hp0.le, hb,
      mul_self_le_mul_self hbnn (show Real.sqrt b ≤ Real.sqrt b by rfl), hp0, hbnn, hpnn,
      sq_nonneg (Real.sqrt b + 2 * Real.sqrt P)]
  have hbpow : L ^ (2 * sevenTwist + 3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2 * L ^ (2 * (2 * sevenTwist + 3)) ≤ L ^ (91105 / 4 : ℝ) := by
      calc 2 * L ^ (2 * (2 * sevenTwist + 3)) ≤ L ^ 1 * L ^ (2 * (2 * sevenTwist + 3)) := by
              rw [pow_one]; gcongr; linarith
           _ = L ^ (1 + 2 * (2 * sevenTwist + 3)) := by rw [Real.rpow_add hLp, Real.rpow_one, pow_one]
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hA]; norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2 * sevenTwist + 3)]; linarith only [hbig, hlo]
  have hsave : (128 * C) * L ^ (2 * sevenTwist + 2) ≤ Real.sqrt P := by
    calc (128 * C) * L ^ (2 * sevenTwist + 2) ≤ L * L ^ (2 * sevenTwist + 2) := by gcongr; linarith
         _ = L ^ (2 * sevenTwist + 3) := by
             simpa [Real.rpow_add hLp] using
               (show L ^ (1 + (2 * sevenTwist + 2)) = L ^ (2 * sevenTwist + 3) from
                 congrArg (fun r : ℝ => L ^ r) (by ring))
         _ ≤ _ := hbpow
  change _ ≤ P * L ^ (-sevenTwist)
  apply hbound.trans
  calc _ ≤ (4 * L ^ sevenTwist) * (C * (2 * Real.sqrt P) * (4 * L) ^ 2) := by
         exact mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
           (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
       _ = Real.sqrt P * ((128 * C) * L ^ (2 * sevenTwist + 2)) * L ^ (-sevenTwist) := by
         rw [Real.rpow_add hLp, show 2 * sevenTwist = sevenTwist + sevenTwist by ring, Real.rpow_add hLp,
           show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg hLp.le]
         field_simp; norm_num
       _ ≤ Real.sqrt P * Real.sqrt P * L ^ (-sevenTwist) := by gcongr
       _ = _ := by rw [Real.mul_self_sqrt hp0.le]

def sharpCut (N : ℕ) := Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ))
def supported (N a b n : ℕ) : Prop :=
  a < n ∧ n ≤ b ∧ n.Coprime N ∧ ∀ p ∈ n.primeFactors, sharpCut N < p
def clipped (N a b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if supported N a b n then g n else 0
def muC (m : ℕ) : ℂ := ((ArithmeticFunction.moebius m : ℤ) : ℂ)
def phase (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (I * (t : ℂ))

theorem phase_norm {n : ℕ} (hn : 0 < n) (t : ℝ) : ‖phase t n‖ = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [phase, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn']
  simp

theorem muC_norm (n : ℕ) : ‖muC n‖ ≤ 1 := by
  rw [muC, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem rough_alpha (N M a b : ℕ) (t : ℝ) (m : ℕ) :
    roughMobiusCoeff N M a b (sharpCut N) 0 t m = clipped N a b muC m * phase t m := by
  by_cases hh : supported N a b m
  · rw [clipped, ite_eq_left hh, roughMobiusCoeff]
    change a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, sharpCut N < p at hh
    rw [ite_eq_left hh]; simp [muC, phase, mul_comm I]
  · rw [clipped, ite_eq_right hh, roughMobiusCoeff]
    change ¬ (a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, sharpCut N < p) at hh
    rw [ite_eq_right hh, zero_mul]

def normalizedBeta (N u v : ℕ) (t : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((Real.log (N : ℝ)) ^ (-(99 / 100) : ℝ) : ℝ) : ℂ) * clipped N u v g n * phase t n

theorem mode_coeffs {N M a b u v : ℕ} (hL : 1 ≤ Real.log (N : ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) (t : ℝ) :
    let α := roughMobiusCoeff N M a b (sharpCut N) 0 t
    let β := normalizedBeta N u v t g
    Coeffs N (1 / 100) (99 / 100) a b u v α β ∧
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → sharpCut N < p) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  have hlc : 1 ≤ L ^ (1 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have zeroA (m : ℕ) (hm : ¬ supported N a b m) :
      roughMobiusCoeff N M a b (sharpCut N) 0 t m = 0 := by simp [rough_alpha, clipped, hm]
  have zeroB (n : ℕ) (hn : ¬ supported N u v n) : normalizedBeta N u v t g n = 0 := by
    simp [normalizedBeta, clipped, hn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    by_cases hm : supported N a b m
    · rw [rough_alpha, clipped, ite_eq_left hm, norm_mul, phase_norm (by have := hm.1; omega), mul_one]
      exact (muC_norm m).trans hlc
    · rw [zeroA _ hm, norm_zero]; exact (zero_le_one : (0 : ℝ) ≤ 1).trans hlc
  · intro n
    by_cases hn : supported N u v n
    · rw [normalizedBeta, clipped, ite_eq_left hn, norm_mul, norm_mul, phase_norm (by have := hn.1; omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      change L ^ (-(99 / 100) : ℝ) * ‖g n‖ ≤ L ^ (1 / 100 : ℝ)
      apply (mul_le_mul_of_nonneg_left (hg n (mem_Ioc.mpr ⟨hn.1, hn.2.1⟩)) (Real.rpow_nonneg hp.le _)).trans
      change L ^ (_ : ℝ) * L ≤ _
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hp]; norm_num
    · rw [zeroB _ hn, norm_zero]; exact (zero_le_one : (0 : ℝ) ≤ 1).trans hlc
  · intro m hm
    apply zeroA; intro hs
    apply hm
    refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1⟩
    by_cases he : m = 1
    · exact Or.inl he
    · exact Or.inr (hs.2.2.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he, Nat.minFac_dvd _, by have := hs.1; omega⟩))
  · intro n hn; exact zeroB n (fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩)
  · intro n hn hb p hpp hd
    by_contra! hc
    exact hb (zeroB _ (fun h => hc.not_gt (h.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpp, hd, by have := (mem_Ioc.mp hn).1; omega⟩))))

def primeLog (q : ℕ) : ℂ := if q.Prime then (Real.log (q : ℝ) : ℂ) else 0

theorem primeLog_bound (q : ℕ) : ‖primeLog q‖ ≤ vonMangoldt q := by
  by_cases hp : q.Prime
  · rw [primeLog, ite_eq_left hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _),
      vonMangoldt_apply_prime hp]
  · simp [primeLog, hp, vonMangoldt_nonneg]

theorem tau_budget : ∀ᶠ N : ℕ in atTop,
    (∑ y ∈ Icc 1 N, (y.divisors.card : ℝ) ^ 2) ≤ N * (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨K, hK, n₀, h⟩ := KcMaj.tau_bound
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (n₀ + 4), hl.eventually_ge_atTop (16 * K)] with N _hN hL
  let X := N + n₀ + 4
  let L := Real.log (N : ℝ)
  have hx : (X : ℝ) ≤ 2 * N := by exact_mod_cast (show X ≤ 2 * N by dsimp [X]; omega)
  have hp : 0 < (X : ℝ) := by dsimp [X]; positivity
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have he : Real.log X ≤ 2 * L := calc
    _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hp (hx.trans (by nlinarith only [hn, sq_nonneg ((N : ℝ) - 2)]))
    _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hxl : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have _hln := Real.log_natCast_nonneg N
  change 16 * K ≤ L at hL
  apply (h N).trans
  change K * X * Real.log X ^ 3 ≤ N * L ^ 4
  calc _ ≤ K * (2 * N) * (2 * L) ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left hx hK.le)
          (pow_le_pow_left₀ hxl he 3) (pow_nonneg hxl _) (by positivity)
       _ = (16 * K) * (N * L ^ 3) := by ring
       _ ≤ L * (N * L ^ 3) := mul_le_mul_of_nonneg_right hL (by dsimp [L]; positivity)
       _ = _ := by ring

def edgeWidth (N : ℕ) (d : ℝ) : ℕ := ⌈(N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 * d + 20))⌉₊

theorem width_budget (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    let X := (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 * d + 20))
    1 ≤ X ∧ X ≤ edgeWidth N d ∧ (edgeWidth N d : ℝ) ≤ 2 * X := by
  have hf := (isLittleO_log_rpow_rpow_atTop (2 * d + 20) (by norm_num : (0 : ℝ) < 1)).bound zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop (2 : ℕ)] with N hn hN
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  change ‖L ^ (2 * d + 20)‖ ≤ 1 * ‖(N : ℝ) ^ (1 : ℝ)‖ at hn
  rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hn
  let X := (N : ℝ) * L ^ (-(2 * d + 20))
  have hX : 1 ≤ X := by
    dsimp [X]; rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hL _)).mpr hn
  exact ⟨hX, Nat.le_ceil X, (Nat.ceil_lt_add_one (by linarith : 0 ≤ X)).le.trans (by linarith)⟩

theorem error_budget {N L d H S P A D : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hH : 1 ≤ N * L ^ (-(2 * d + 20))) (hlo : N * L ^ (-(2 * d + 20)) ≤ H)
    (hhi : H ≤ 2 * (N * L ^ (-(2 * d + 20)))) (hS : 0 ≤ S) (hS' : S ≤ N * L ^ 4)
    (_hP : 0 ≤ P) (hP' : P ≤ 4 * N) (_hA : 0 ≤ A) (hA' : A ≤ L)
    (hD : 0 ≤ D) (hD' : D ≤ L ^ d) :
    D * (A * Real.sqrt ((4 * H + 2) * S) + P * (4 * N / (L ^ (3 * d + 28) * H))) ≤ 32 * N * L ^ (-7 : ℝ) := by
  have hp : 0 < L := by linarith
  have hpH : 0 < H := by linarith
  have hpwr (s t : ℝ) := Real.rpow_add hp s t
  have hnear : Real.sqrt ((4 * H + 2) * S) ≤ 4 * N * L ^ (-d - 8) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul (by linarith only [hH, hhi] : 4 * H + 2 ≤ 10 * (N * L ^ (-(2 * d + 20))))
      hS' hS (by positivity)
    apply h.trans
    have e : L ^ (-(2 * d + 20)) * (L ^ 4) = (L ^ (-d - 8)) ^ 2 := by
      rw [← Real.rpow_natCast L 4, ← hpwr, ← Real.rpow_natCast (L ^ (-d - 8)) 2, ← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    calc _ = 10 * N ^ 2 * (L ^ (-(2 * d + 20)) * L ^ 4) := by ring
         _ ≤ _ := by rw [e]; nlinarith only [mul_nonneg (sq_nonneg N) (sq_nonneg (L ^ (-d - 8)))]
  have hfar : 4 * N / (L ^ (3 * d + 28) * H) ≤ 4 * L ^ (-d - 8) := by
    apply (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hpH)).mpr
    calc 4 * N = 4 * L ^ (-d - 8) * (L ^ (3 * d + 28) * (N * L ^ (-(2 * d + 20)))) := by
          have e : L ^ (-d - 8) * L ^ (3 * d + 28) * L ^ (-(2 * d + 20)) = 1 := by
            rw [← hpwr, ← hpwr, show -d - 8 + (3 * d + 28) + -(2 * d + 20) = 0 by ring, Real.rpow_zero]
          linear_combination -4 * N * e
         _ ≤ _ := by gcongr
  have hinner := add_le_add (mul_le_mul hA' hnear (Real.sqrt_nonneg _) hp.le)
    (mul_le_mul hP' hfar (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left hinner hD).trans
  apply (mul_le_mul_of_nonneg_right hD' (by positivity)).trans
  have e : L ^ d * L ^ (-d - 8) = L ^ (-8 : ℝ) := by rw [← hpwr]; congr 1; ring
  have e' : L * L ^ (-8 : ℝ) = L ^ (-7 : ℝ) := by
    nth_rw 1 [← Real.rpow_one L]; rw [← hpwr]; norm_num
  have e'' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-8 : ℝ) ≤ -7)
  calc _ = 4 * N * (L * (L ^ d * L ^ (-d - 8))) + 16 * N * (L ^ d * L ^ (-d - 8)) := by ring
       _ ≤ _ := by rw [e, e']; nlinarith only [mul_le_mul_of_nonneg_left e'' hN, mul_nonneg hN (Real.rpow_nonneg hp.le (-7))]

def centralLo (N : ℕ) := (N + 3) / 4
def centralHi (N : ℕ) := 3 * N / 4

theorem central_iff (N y : ℕ) : (centralLo N ≤ y ∧ y ≤ centralHi N) ↔ N ≤ 4 * y ∧ 4 * y ≤ 3 * N := by
  unfold centralLo centralHi; omega

theorem cutoff_height (G : ℝ) (hG : 0 < G) : ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N : ℝ)
    let T := L ^ G
    let α := (centralLo N : ℝ) - 1 / 2
    let β := ((centralHi N + 1 : ℕ) : ℝ) - 1 / 2
    let A := Real.log (β / α) + 2 * Real.log T + 3
    0 ≤ A ∧ A ≤ L ^ (1 / 100 : ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := Real.log 8 + 3 + 2 * G
  filter_upwards [hl.eventually (log_subpower (by norm_num : (0 : ℝ) < 1 / 100) K),
      hl.eventually_ge_atTop 1, eventually_ge_atTop (32 : ℕ)] with N hk hL hN
  intro L T α β A
  have hlp : 0 < L := by change 1 ≤ L at hL; linarith
  have hlL := Real.log_nonneg hL
  have hlo : N ≤ 4 * centralLo N := by dsimp [centralLo]; omega
  have hhi : centralHi N + 1 ≤ N := by dsimp [centralHi]; omega
  have hord : centralLo N ≤ centralHi N := by dsimp [centralLo, centralHi]; omega
  have hlo' : (N : ℝ) ≤ 4 * centralLo N := by exact_mod_cast hlo
  have hhi' : (centralHi N : ℝ) + 1 ≤ N := by exact_mod_cast hhi
  have hord' : (centralLo N : ℝ) ≤ centralHi N := by exact_mod_cast hord
  have hN' : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < α := by dsimp [α]; linarith
  have hβ : α ≤ β := by dsimp [α, β]; push_cast; linarith
  have hu : β / α ≤ 8 := by
    apply (div_le_iff₀ hp).mpr; dsimp [α, β]; push_cast; linarith
  have h1 := (one_le_div hp).mpr hβ
  have _h1' := Real.log_nonneg h1
  have hlog := Real.log_le_log (by linarith : 0 < β / α) hu
  have ht : Real.log T = G * Real.log L := Real.log_rpow hlp _
  change 0 ≤ Real.log (β / α) + 2 * Real.log T + 3 ∧ _ ≤ _
  dsimp only [A]
  rw [ht]
  have hlg : 0 ≤ Real.log 8 := by positivity
  change 0 ≤ Real.log L at hlL
  have _hg' := mul_nonneg hG.le hlL
  have hs : Real.log (β / α) + 2 * (G * Real.log L) + 3 ≤ K * (1 + Real.log L) := by
    dsimp [K]; nlinarith only [hlog, hG, hlL, mul_nonneg hlg hlL]
  exact ⟨by linarith, hs.trans hk⟩

theorem box_with_height {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N : ℝ)
    ∀ (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ m ∈ s, 1 ≤ m) → (∀ n ∈ r, 1 ≤ n) → (∀ m ∈ s, ∀ n ∈ r, m * n ≤ N) →
    ((s.card : ℝ) * r.card ≤ 4 * N) →
    (∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ L ^ d) →
    (∀ t : ℝ, |t| ≤ L ^ (3 * d + 28) →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B) →
    ‖∑ m ∈ s, ∑ n ∈ r, (if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then f m n else 0)‖ ≤
      L ^ (1 / 100 : ℝ) * B + 32 * N * L ^ (-7 : ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tau_budget, width_budget d, cutoff_height (3 * d + 28) (by linarith),
    hl.eventually_ge_atTop 1, eventually_ge_atTop (32 : ℕ)] with N hτ hH hA hL _hN
  intro L s r f B hB hs hr hprod hcard hsup hmode
  let H := edgeWidth N d
  let T := L ^ (3 * d + 28)
  let α := (centralLo N : ℝ) - 1 / 2
  let β := ((centralHi N + 1 : ℕ) : ℝ) - 1 / 2
  let A := Real.log (β / α) + 2 * Real.log T + 3
  obtain ⟨hA0, hA1⟩ := hA
  change 0 ≤ A at hA0
  change A ≤ L ^ (1 / 100 : ℝ) at hA1
  have hAL : A ≤ L := hA1.trans (by
    simpa using (Real.rpow_le_rpow_of_exponent_le (x := L) hL (by norm_num : (1 / 100 : ℝ) ≤ 1)))
  have hHH : (1 : ℝ) ≤ H := hH.1.trans hH.2.1
  have hp := perron_box (u := centralLo N) (v := centralHi N) (H := H) s r f T B (L ^ d)
    (by dsimp [centralLo]; omega) (by dsimp [centralHi, centralLo]; omega) (by dsimp [centralHi]; omega)
    (by exact_mod_cast hHH) (Real.one_le_rpow hL (by linarith)) (by positivity) hs hr hprod hmode hsup
  simp only [central_iff] at hp
  apply hp.trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hA1] : A - 1 ≤ L ^ (1 / 100 : ℝ)) hB)
    (error_budget (Nat.cast_nonneg N) hL hH.1 hH.2.1 hH.2.2 (sum_nonneg fun _ _ => sq_nonneg _) hτ
       (by positivity) hcard hA0 hAL (by positivity) le_rfl)

def betaTail (N n : ℕ) : ℂ := (tail (Vcut N) n : ℝ)

theorem betaTail_bound {N n : ℕ} (hn : n ≤ N) (hp : 0 < n) : ‖betaTail N n‖ ≤ Real.log N := by
  have h0 : 0 ≤ tail (Vcut N) n := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  rw [betaTail, Complex.norm_real, Real.norm_of_nonneg h0]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => vonMangoldt_nonneg)).trans
  rw [vonMangoldt_sum]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hn)

lemma rough_iff {N n : ℕ} (hn : 0 < n) :
    Rough ⌊sharpCut N⌋₊ n ↔ ∀ p ∈ n.primeFactors, sharpCut N < (p : ℝ) := by
  constructor
  · intro h p hp
    by_contra! e
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.le_floor e) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p pq pl pd
    exact (not_lt_of_ge ((Nat.le_floor_iff (Real.exp_pos _).le).mp pl))
      (h p (Nat.mem_primeFactors.mpr ⟨pq, pd, hn.ne'⟩))

end
end GoldbachCor110
