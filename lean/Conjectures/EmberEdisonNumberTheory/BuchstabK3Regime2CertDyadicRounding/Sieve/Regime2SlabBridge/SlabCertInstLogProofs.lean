import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstSciProofs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.External.NumericalConstants.ExplicitConstants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace BuchstabSwitching.SieveInst

noncomputable section

def ln2Lo64 : ℕ := 12786308645202649952
def ln2Hi64 : ℕ := 12786308645202668399
private def logTail64 : ℕ := 256

def inv2OddPairs64 : List (ℕ × ℕ) := [
  (36893488147419103232, 36893488147419103232),
  (12297829382473034410, 12297829382473034411),
  (7378697629483820646, 7378697629483820647),
  (5270498306774157604, 5270498306774157605),
  (4099276460824344803, 4099276460824344804),
  (3353953467947191202, 3353953467947191203),
  (2837960626724546402, 2837960626724546403),
  (2459565876494606882, 2459565876494606883),
  (2170205185142300190, 2170205185142300191),
  (1941762534074689643, 1941762534074689644),
  (1756832768924719201, 1756832768924719202),
  (1604064702061700140, 1604064702061700141),
  (1475739525896764129, 1475739525896764130),
  (1366425486941448267, 1366425486941448268),
  (1272189246462727697, 1272189246462727698),
  (1190112520884487201, 1190112520884487202)
]

def checkInv2OddPairs : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | j, (cLo, cHi) :: rest =>
    decide (cLo * (2 * j + 1) ≤ 2 * q64Scale) &&
    decide (2 * q64Scale ≤ cHi * (2 * j + 1)) &&
    checkInv2OddPairs (j + 1) rest

lemma inv2OddPairs64_ok : checkInv2OddPairs 0 inv2OddPairs64 = true := by decide

def logLoopList64 (u2Lo u2Hi : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, sLo, sHi => (sLo, sHi)
  | (cLo, cHi) :: rest, tLo, tHi, sLo, sHi =>
    logLoopList64 u2Lo u2Hi rest
      ((tLo * u2Lo) >>> 64) (Dyadic.ceilShr (tHi * u2Hi) 64)
      (sLo + ((tLo * cLo) >>> 64)) (sHi + Dyadic.ceilShr (tHi * cHi) 64)

lemma logLoopList64_sound {u : ℝ} (hu_nn : 0 ≤ u)
    {u2Lo u2Hi : ℕ} (hu2Lo : (u2Lo : ℝ) / (q64Scale : ℝ) ≤ u ^ 2)
    (hu2Hi : u ^ 2 ≤ (u2Hi : ℝ) / (q64Scale : ℝ)) :
    ∀ (ps : List (ℕ × ℕ)) (j tLo tHi sLo sHi : ℕ),
      checkInv2OddPairs j ps = true →
      (tLo : ℝ) / (q64Scale : ℝ) ≤ u ^ (2 * j + 1) →
      u ^ (2 * j + 1) ≤ (tHi : ℝ) / (q64Scale : ℝ) →
      let res := logLoopList64 u2Lo u2Hi ps tLo tHi sLo sHi
      ((res.1 : ℝ) - (sLo : ℝ)) / (q64Scale : ℝ) ≤
        ∑ m ∈ Finset.range ps.length, (2 : ℝ) * (1 / (2 * ((j + m : ℕ) : ℝ) + 1)) *
          u ^ (2 * (j + m) + 1) ∧
      ∑ m ∈ Finset.range ps.length, (2 : ℝ) * (1 / (2 * ((j + m : ℕ) : ℝ) + 1)) *
          u ^ (2 * (j + m) + 1) ≤
        ((res.2 : ℝ) - (sHi : ℝ)) / (q64Scale : ℝ)
  | [], _, _, _, sLo, sHi, _, _, _ => by simp [logLoopList64]
  | (cLo, cHi) :: rest, j, tLo, tHi, sLo, sHi, hchk, htLo, htHi => by
    simp only [checkInv2OddPairs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hq_pos := q64Scale_pos
    have hcLo : (cLo : ℝ) / (q64Scale : ℝ) ≤ 2 / (2 * (j : ℝ) + 1) := by
      rw [div_le_div_iff₀ hq_pos hd_pos]; exact_mod_cast hchk.1.1
    have hcHi : 2 / (2 * (j : ℝ) + 1) ≤ (cHi : ℝ) / (q64Scale : ℝ) := by
      rw [div_le_div_iff₀ hd_pos hq_pos]; exact_mod_cast hchk.1.2
    have hterm_lo : (((tLo * cLo) >>> 64 : ℕ) : ℝ) / (q64Scale : ℝ) ≤
        (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) := by
      have h1 := (q64MulLb_le tLo cLo).trans (mul_le_mul htLo hcLo (by positivity) (pow_nonneg hu_nn _))
      linarith [show (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) = u ^ (2 * j + 1) * (2 / (2 * (j : ℝ) + 1)) by ring]
    have hterm_hi : (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) ≤
        (Dyadic.ceilShr (tHi * cHi) 64 : ℝ) / (q64Scale : ℝ) := by
      have h1 := (mul_le_mul htHi hcHi (by positivity) (by positivity)).trans (le_q64MulUb tHi cHi)
      linarith [show (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) = u ^ (2 * j + 1) * (2 / (2 * (j : ℝ) + 1)) by ring]
    have htLo1 : (((tLo * u2Lo) >>> 64 : ℕ) : ℝ) / (q64Scale : ℝ) ≤ u ^ (2 * (j + 1) + 1) := by
      have h1 := (q64MulLb_le tLo u2Lo).trans (mul_le_mul htLo hu2Lo (by positivity) (pow_nonneg hu_nn _))
      rw [← pow_add, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at h1
      exact h1
    have htHi1 : u ^ (2 * (j + 1) + 1) ≤ (Dyadic.ceilShr (tHi * u2Hi) 64 : ℝ) / (q64Scale : ℝ) := by
      have h1 := (mul_le_mul htHi hu2Hi (sq_nonneg u) (by positivity)).trans (le_q64MulUb tHi u2Hi)
      rw [← pow_add, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at h1
      exact h1
    have hrec := logLoopList64_sound hu_nn hu2Lo hu2Hi rest (j + 1)
      ((tLo * u2Lo) >>> 64) (Dyadic.ceilShr (tHi * u2Hi) 64)
      (sLo + ((tLo * cLo) >>> 64)) (sHi + Dyadic.ceilShr (tHi * cHi) 64) hchk.2 htLo1 htHi1
    dsimp only [logLoopList64] at hrec ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    have hshift : ∑ x ∈ Finset.range rest.length, (2 : ℝ) * (1 / (2 * ((j + (x + 1) : ℕ) : ℝ) + 1)) *
        u ^ (2 * (j + (x + 1)) + 1) =
        ∑ m ∈ Finset.range rest.length, (2 : ℝ) * (1 / (2 * (((j + 1 + m : ℕ) : ℝ)) + 1)) *
          u ^ (2 * (j + 1 + m) + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show j + (m + 1) = j + 1 + m by omega]
    rw [hshift]; simp only [Nat.add_zero]
    push_cast at hrec ⊢
    set res := logLoopList64 u2Lo u2Hi rest ((tLo * u2Lo) >>> 64) (Dyadic.ceilShr (tHi * u2Hi) 64)
      (sLo + ((tLo * cLo) >>> 64)) (sHi + Dyadic.ceilShr (tHi * cHi) 64)
    have hs1 : ((res.1 : ℝ) - (sLo : ℝ)) / (q64Scale : ℝ) =
        ((res.1 : ℝ) - ((sLo : ℝ) + (((tLo * cLo) >>> 64 : ℕ) : ℝ))) / (q64Scale : ℝ) +
          (((tLo * cLo) >>> 64 : ℕ) : ℝ) / (q64Scale : ℝ) := by ring
    have hs2 : ((res.2 : ℝ) - (sHi : ℝ)) / (q64Scale : ℝ) =
        ((res.2 : ℝ) - ((sHi : ℝ) + (Dyadic.ceilShr (tHi * cHi) 64 : ℝ))) / (q64Scale : ℝ) +
          (Dyadic.ceilShr (tHi * cHi) 64 : ℝ) / (q64Scale : ℝ) := by ring
    rw [hs1, hs2]; exact ⟨add_le_add hrec.1 hterm_lo, add_le_add hrec.2 hterm_hi⟩

def checkLogDyadic (x : Dyadic) (w : LogWitness) (lo hi : Dyadic) : Bool :=
  let p2 := 1 <<< w.b
  let a := x.m - p2
  let b := x.m + p2
  let okB := decide (0 < x.m) && decide (dyadicBias ≤ w.b + x.e) &&
    decide (p2 ≤ x.m) && decide (x.m < 2 * p2) &&
    decide (w.mU * b ≤ (a <<< 64)) && decide ((a <<< 64) ≤ (w.mU + 1) * b)
  if !okB then false
  else
    let k := w.b + x.e - dyadicBias
    let u2Lo := (w.mU * w.mU) >>> 64
    let u2Hi := Dyadic.ceilShr ((w.mU + 1) * (w.mU + 1)) 64
    let (sLo, sHi) := logLoopList64 u2Lo u2Hi inv2OddPairs64 w.mU (w.mU + 1) 0 0
    let resLo := Dyadic.ofQ64 (k * ln2Lo64 + sLo)
    let resHi := Dyadic.ofQ64 (k * ln2Hi64 + sHi + logTail64)
    lo.ble resLo && resHi.ble hi

lemma checkLogDyadic_sound (consts : External.CertifiedConstants) {x : Dyadic} {w : LogWitness}
    {lo hi : Dyadic} (h : checkLogDyadic x w lo hi = true) :
    lo.toReal ≤ Real.log x.toReal ∧ Real.log x.toReal ≤ hi.toReal := by
  unfold checkLogDyadic at h; dsimp only at h
  cases hok : decide (0 < x.m) && decide (dyadicBias ≤ w.b + x.e) &&
      decide (1 <<< w.b ≤ x.m) && decide (x.m < 2 * (1 <<< w.b)) &&
      decide (w.mU * (x.m + 1 <<< w.b) ≤ (x.m - 1 <<< w.b) <<< 64) &&
      decide ((x.m - 1 <<< w.b) <<< 64 ≤ (w.mU + 1) * (x.m + 1 <<< w.b)) with
  | false => rw [hok] at h; simp at h
  | true =>
  rw [hok] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hok
  rcases hok with ⟨⟨⟨⟨⟨hx_pos, hbias⟩, hp2_lo⟩, hp2_hi⟩, hu_lo⟩, hu_hi⟩
  set p2 : ℕ := 2 ^ w.b
  set a : ℕ := x.m - p2
  set b : ℕ := x.m + p2
  set k : ℕ := w.b + x.e - dyadicBias
  set u : ℝ := (a : ℝ) / (b : ℝ)
  have hp2_pos : 0 < p2 := by positivity
  have hb_pos : 0 < b := by omega
  have hu_nn : 0 ≤ u := by positivity
  have hu_lt_third : u < (1 / 3 : ℝ) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hb_pos) (by norm_num)]
    exact_mod_cast (by omega : a * 3 < 1 * b)
  have hu_abs : |u| < 1 := by rw [abs_of_nonneg hu_nn]; linarith
  have hlog_x : Real.log x.toReal = (k : ℝ) * Real.log 2 + Real.log ((x.m : ℝ) / (p2 : ℝ)) := by
    unfold Dyadic.toReal
    have hm_pos : (0 : ℝ) < (x.m : ℝ) := by exact_mod_cast hx_pos
    have hp2_r : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2_pos
    have hpow : (2 : ℝ) ^ x.e * (2 : ℝ) ^ w.b = (2 : ℝ) ^ dyadicBias * (2 : ℝ) ^ k := by
      rw [← pow_add, ← pow_add, add_comm x.e w.b, Nat.add_sub_of_le hbias]
    have hx_split : (x.m : ℝ) * (2 : ℝ) ^ x.e / Dyadic.twoPowBias =
        (2 : ℝ) ^ k * ((x.m : ℝ) / (p2 : ℝ)) := by
      rw [div_eq_iff Dyadic.twoPowBias_pos.ne', Dyadic.twoPowBias_eq]
      calc (x.m : ℝ) * (2 : ℝ) ^ x.e
          = ((x.m : ℝ) / (p2 : ℝ)) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ w.b) := by
            dsimp only [p2]; rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp [hp2_r.ne']
        _ = ((x.m : ℝ) / (p2 : ℝ)) * ((2 : ℝ) ^ dyadicBias * (2 : ℝ) ^ k) := by rw [hpow]
        _ = (2 : ℝ) ^ k * ((x.m : ℝ) / (p2 : ℝ)) * (2 : ℝ) ^ dyadicBias := by ring
    rw [hx_split, Real.log_mul (by positivity) (div_pos hm_pos hp2_r).ne', Real.log_pow]
  have hlog_y : Real.log ((x.m : ℝ) / (p2 : ℝ)) = Real.log (1 + u) - Real.log (1 - u) := by
    have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have ha_real : (a : ℝ) = (x.m : ℝ) - (p2 : ℝ) := Nat.cast_sub hp2_lo
    have hb_eq : (b : ℝ) = (x.m : ℝ) + (p2 : ℝ) := by push_cast [b]; rfl
    have h1pu : 1 + u = (2 * (x.m : ℝ)) / (b : ℝ) := by
      simp only [u]; rw [one_add_div hb_real.ne', ha_real, hb_eq]; ring
    have h1mu : 1 - u = (2 * (p2 : ℝ)) / (b : ℝ) := by
      simp only [u]; rw [one_sub_div hb_real.ne', ha_real, hb_eq]; ring
    have hp2_real : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2_pos
    have hnum_pos : (0 : ℝ) < (x.m : ℝ) := by exact_mod_cast hx_pos
    rw [← Real.log_div (by rw [h1pu]; positivity) (by rw [h1mu]; positivity), h1pu, h1mu]
    congr 1; field_simp [hb_real.ne', hp2_real.ne']
  have hhasSum := hlog_y ▸ Real.hasSum_log_sub_log_of_abs_lt_one hu_abs
  set f : ℕ → ℝ := fun j => (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1)
  have hsum_le : ∑ j ∈ Finset.range 16, f j ≤ Real.log ((x.m : ℝ) / (p2 : ℝ)) :=
    sum_le_hasSum (Finset.range 16) (fun j _ => by positivity) hhasSum
  have hsum_ge : Real.log ((x.m : ℝ) / (p2 : ℝ)) ≤
      (∑ j ∈ Finset.range 16, f j) + (logTail64 : ℝ) / (q64Scale : ℝ) := by
    have hsplit := hhasSum.summable.sum_add_tsum_nat_add 16
    have hu2_lt1 : u ^ 2 < 1 / 9 := by
      have : u ^ 2 < (1 / 3 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu_lt_third
      linarith
    have hgeom : HasSum (fun m : ℕ => (u ^ 2) ^ m) (1 - u ^ 2)⁻¹ :=
      hasSum_geometric_of_lt_one (sq_nonneg u) (by linarith)
    have htail_le : ∀ m : ℕ, f (m + 16) ≤ ((2 / 33 : ℝ) * u ^ 33) * (u ^ 2) ^ m := by
      intro m
      have hden_le : (1 : ℝ) / (2 * ((m + 16 : ℕ) : ℝ) + 1) ≤ 1 / 33 :=
        one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
      dsimp only [f]; rw [show u ^ (2 * (m + 16) + 1) = u ^ 33 * (u ^ 2) ^ m by ring]
      linarith [show (2 : ℝ) * (1 / (2 * ((m + 16 : ℕ) : ℝ) + 1)) * (u ^ 33 * (u ^ 2) ^ m) ≤
        (2 : ℝ) * (1 / 33) * (u ^ 33 * (u ^ 2) ^ m) by gcongr]
    have htsum_bound : ∑' m : ℕ, f (m + 16) ≤ ((2 / 33 : ℝ) * u ^ 33) * (1 - u ^ 2)⁻¹ := by
      have hsum_m := hhasSum.summable.comp_injective (add_left_injective 16)
      have h1 := Summable.tsum_le_tsum htail_le hsum_m (hgeom.summable.mul_left _)
      rwa [tsum_mul_left, hgeom.tsum_eq] at h1
    have hnum_tail : ((2 / 33 : ℝ) * u ^ 33) * (1 - u ^ 2)⁻¹ ≤ (logTail64 : ℝ) / (q64Scale : ℝ) := by
      have hu33 : u ^ 33 ≤ (1 / 3 : ℝ) ^ 33 := pow_le_pow_left₀ hu_nn hu_lt_third.le 33
      have hinv : (1 - u ^ 2)⁻¹ ≤ (9 / 8 : ℝ) := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hu33_nn : 0 ≤ (2 / 33 : ℝ) * u ^ 33 := mul_nonneg (by norm_num) (pow_nonneg hu_nn 33)
      have hmul : ((2 / 33 : ℝ) * u ^ 33) * (1 - u ^ 2)⁻¹ ≤
          ((2 / 33 : ℝ) * (1 / 3 : ℝ) ^ 33) * (9 / 8 : ℝ) :=
        mul_le_mul (by gcongr) hinv (inv_nonneg.mpr (by linarith)) (by positivity)
      refine hmul.trans ?_
      rw [Dyadic.q64Scale_real_eq]; unfold logTail64; norm_num
    linarith [hsplit, hhasSum.tsum_eq]
  have huLo : (w.mU : ℝ) / (q64Scale : ℝ) ≤ u := by
    rw [div_le_div_iff₀ q64Scale_pos (by exact_mod_cast hb_pos)]
    have hq : q64Scale = 2 ^ 64 := by unfold q64Scale; rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [← hq] at hu_lo; exact_mod_cast hu_lo
  have huHi : u ≤ ((w.mU + 1 : ℕ) : ℝ) / (q64Scale : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hb_pos) q64Scale_pos]
    have hq : q64Scale = 2 ^ 64 := by unfold q64Scale; rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [← hq] at hu_hi; exact_mod_cast hu_hi
  have hu2Lo : (((w.mU * w.mU) >>> 64 : ℕ) : ℝ) / (q64Scale : ℝ) ≤ u ^ 2 :=
    (q64MulLb_le w.mU w.mU).trans (sq u ▸ mul_le_mul huLo huLo (by positivity) (by positivity))
  have hu2Hi : u ^ 2 ≤ (Dyadic.ceilShr ((w.mU + 1) * (w.mU + 1)) 64 : ℝ) / (q64Scale : ℝ) :=
    (sq u ▸ mul_le_mul huHi huHi hu_nn (by positivity)).trans (le_q64MulUb (w.mU + 1) (w.mU + 1))
  have hloop := logLoopList64_sound hu_nn hu2Lo hu2Hi inv2OddPairs64 0 w.mU (w.mU + 1) 0 0
    inv2OddPairs64_ok (by simpa using huLo) (by simpa using huHi)
  have hlen : inv2OddPairs64.length = 16 := rfl
  simp only [hlen, Nat.cast_zero, sub_zero, Nat.zero_add] at hloop
  have hlog2_lo : (ln2Lo64 : ℝ) / (q64Scale : ℝ) ≤ Real.log 2 := by
    have h1 : (ln2Lo64 : ℝ) / (q64Scale : ℝ) ≤ (0.693147180559945 : ℝ) := by
      rw [Dyadic.q64Scale_real_eq]; unfold ln2Lo64; norm_num
    exact h1.trans consts.ln2_bounds.1
  have hlog2_hi : Real.log 2 ≤ (ln2Hi64 : ℝ) / (q64Scale : ℝ) := by
    have h1 : (0.693147180559946 : ℝ) ≤ (ln2Hi64 : ℝ) / (q64Scale : ℝ) := by
      rw [Dyadic.q64Scale_real_eq]; unfold ln2Hi64; norm_num
    exact consts.ln2_bounds.2.trans h1
  set lp := logLoopList64 ((w.mU * w.mU) >>> 64) (Dyadic.ceilShr ((w.mU + 1) * (w.mU + 1)) 64)
    inv2OddPairs64 w.mU (w.mU + 1) 0 0
  have hlo_b := Dyadic.ble_sound h.1
  have hhi_b := Dyadic.ble_sound h.2
  rw [Dyadic.ofQ64_toReal] at hlo_b hhi_b
  push_cast at hlo_b hhi_b
  rw [add_div, mul_div_assoc] at hlo_b
  rw [add_div, add_div, mul_div_assoc] at hhi_b
  constructor
  · have := mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg k)
    linarith [hlog_x, hloop.1, hsum_le, hlo_b]
  · have := mul_le_mul_of_nonneg_left hlog2_hi (Nat.cast_nonneg k)
    linarith [hlog_x, hloop.2, hsum_ge, hhi_b]

def checkLogNat (n : ℕ) (w : LogWitness) (lo hi : Dyadic) : Bool :=
  checkLogDyadic (Dyadic.ofNat n) w lo hi

lemma checkLogNat_sound (consts : External.CertifiedConstants) {n : ℕ} {w : LogWitness}
    {lo hi : Dyadic} (h : checkLogNat n w lo hi = true) :
    lo.toReal ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ hi.toReal := by
  simpa [checkLogNat, Dyadic.ofNat_toReal] using checkLogDyadic_sound consts h

def log27000Lo : Dyadic := Dyadic.ofQ64 188223052931078346056
def log27000Hi : Dyadic := Dyadic.ofQ64 188223052931078604594
private def log27000W : LogWitness := ⟨14, 4513890722074972339⟩

private lemma checkLogDyadic_of_checks (x : Dyadic) (w : LogWitness) (lo hi : Dyadic)
    (hInput :
      let p2 := 1 <<< w.b
      let a := x.m - p2
      let b := x.m + p2
      (decide (0 < x.m) && decide (dyadicBias ≤ w.b + x.e) &&
        decide (p2 ≤ x.m) && decide (x.m < 2 * p2) &&
        decide (w.mU * b ≤ (a <<< 64)) && decide ((a <<< 64) ≤ (w.mU + 1) * b)) = true)
    (sLo sHi : ℕ)
    (hLoop : logLoopList64 ((w.mU * w.mU) >>> 64)
        (Dyadic.ceilShr ((w.mU + 1) * (w.mU + 1)) 64)
        inv2OddPairs64 w.mU (w.mU + 1) 0 0 = (sLo, sHi))
    (hLo : lo.ble (Dyadic.ofQ64 ((w.b + x.e - dyadicBias) * ln2Lo64 + sLo)) = true)
    (hHi : (Dyadic.ofQ64 ((w.b + x.e - dyadicBias) * ln2Hi64 + sHi + logTail64)).ble hi = true) :
    checkLogDyadic x w lo hi = true := by
  unfold checkLogDyadic
  dsimp only
  rw [hInput]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hLoop]
  exact Bool.and_eq_true_iff.mpr ⟨hLo, hHi⟩

private lemma log27000_input_ok :
    let x := Dyadic.ofNat 27000
    let w := log27000W
    let p2 := 1 <<< w.b
    let a := x.m - p2
    let b := x.m + p2
    (decide (0 < x.m) && decide (dyadicBias ≤ w.b + x.e) &&
      decide (p2 ≤ x.m) && decide (x.m < 2 * p2) &&
      decide (w.mU * b ≤ (a <<< 64)) && decide ((a <<< 64) ≤ (w.mU + 1) * b)) = true := rfl

-- The free suffix keeps each reduction confined to four terms of the series.
private lemma log27000_loop_part1 (rest : List (ℕ × ℕ)) :
    logLoopList64 1104542317572098154 1104542317572098156 (inv2OddPairs64.take 4 ++ rest)
      4513890722074972339 4513890722074972340 0 0 =
    logLoopList64 1104542317572098154 1104542317572098156 rest
      58023188207396 58023188207397 9214718338754769380 9214718338754769388 := rfl

private lemma log27000_loop_part2 (rest : List (ℕ × ℕ)) :
    logLoopList64 1104542317572098154 1104542317572098156 ((inv2OddPairs64.drop 4).take 4 ++ rest)
      58023188207396 58023188207397 9214718338754769380 9214718338754769388 =
    logLoopList64 1104542317572098154 1104542317572098156 rest
      745851102 745851103 9214731898148529123 9214731898148529136 := rfl

private lemma log27000_loop_part3 (rest : List (ℕ × ℕ)) :
    logLoopList64 1104542317572098154 1104542317572098156 ((inv2OddPairs64.drop 8).take 4 ++ rest)
      745851102 745851103 9214731898148529123 9214731898148529136 =
    logLoopList64 1104542317572098154 1104542317572098156 rest
      9587 9588 9214731898241245918 9214731898241245937 := rfl

private lemma log27000_loop_part4 (rest : List (ℕ × ℕ)) :
    logLoopList64 1104542317572098154 1104542317572098156 ((inv2OddPairs64.drop 12).take 4 ++ rest)
      9587 9588 9214731898241245918 9214731898241245937 =
    logLoopList64 1104542317572098154 1104542317572098156 rest
      0 1 9214731898241246728 9214731898241246752 := rfl

private lemma log27000_loop :
    logLoopList64 ((log27000W.mU * log27000W.mU) >>> 64)
      (Dyadic.ceilShr ((log27000W.mU + 1) * (log27000W.mU + 1)) 64)
      inv2OddPairs64 log27000W.mU (log27000W.mU + 1) 0 0 = (9214731898241246728, 9214731898241246752) := by
  have hLo : (log27000W.mU * log27000W.mU) >>> 64 = 1104542317572098154 := rfl
  have hHi : Dyadic.ceilShr ((log27000W.mU + 1) * (log27000W.mU + 1)) 64 =
      1104542317572098156 := rfl
  rw [hLo, hHi]
  calc
    logLoopList64 1104542317572098154 1104542317572098156 inv2OddPairs64
      4513890722074972339 4513890722074972340 0 0 =
        logLoopList64 1104542317572098154 1104542317572098156 (inv2OddPairs64.drop 4)
          58023188207396 58023188207397 9214718338754769380 9214718338754769388 :=
      log27000_loop_part1 (inv2OddPairs64.drop 4)
    _ =
        logLoopList64 1104542317572098154 1104542317572098156 (inv2OddPairs64.drop 8)
          745851102 745851103 9214731898148529123 9214731898148529136 :=
      log27000_loop_part2 (inv2OddPairs64.drop 8)
    _ =
        logLoopList64 1104542317572098154 1104542317572098156 (inv2OddPairs64.drop 12)
          9587 9588 9214731898241245918 9214731898241245937 :=
      log27000_loop_part3 (inv2OddPairs64.drop 12)
    _ =
        (9214731898241246728, 9214731898241246752) :=
      log27000_loop_part4 []

private lemma log27000_lower_ok :
    log27000Lo.ble (Dyadic.ofQ64 ((log27000W.b + (Dyadic.ofNat 27000).e - dyadicBias) *
      ln2Lo64 + 9214731898241246728)) = true := rfl

private lemma log27000_upper_ok :
    (Dyadic.ofQ64 ((log27000W.b + (Dyadic.ofNat 27000).e - dyadicBias) *
      ln2Hi64 + 9214731898241246752 + logTail64)).ble log27000Hi = true := rfl

private lemma checkLog27000_ok : checkLogNat 27000 log27000W log27000Lo log27000Hi = true :=
  checkLogDyadic_of_checks (Dyadic.ofNat 27000) log27000W log27000Lo log27000Hi
    log27000_input_ok 9214731898241246728 9214731898241246752 log27000_loop
    log27000_lower_ok log27000_upper_ok

lemma log27000_bounds (consts : External.CertifiedConstants) :
    log27000Lo.toReal ≤ Real.log (27000 : ℝ) ∧ Real.log (27000 : ℝ) ≤ log27000Hi.toReal :=
  checkLogNat_sound consts checkLog27000_ok

end

end BuchstabSwitching.SieveInst
