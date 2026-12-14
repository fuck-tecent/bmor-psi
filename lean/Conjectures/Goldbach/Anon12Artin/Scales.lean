import Conjectures.Goldbach.Anon12Artin.Box
import Conjectures.Goldbach.Anon12Artin.Window

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Filter

noncomputable section

def step (X : ℕ) := (X : ℝ) ^ (1/1000 : ℝ)

def level (X : ℕ) := ⌊step X⌋₊

def secondFactor (both : Bool) (q : ℕ) : ℝ := if both then 1 else q

def budget (both : Bool) (X q : ℕ) := scale X / secondFactor both q / q

def moduli (both : Bool) (b : ℤ) (X : ℕ) :=
  if both then band (lowerEdge X) (upperEdge X) else band (2*b.natAbs+3 : ℕ) (cutoff X)

lemma step_pow (X : ℕ) : step X ^ 1000 = X := by
  rw [step, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma step_sqrt (X : ℕ) : step X ^ 500 = Real.sqrt X := by
  rw [step, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

lemma level_grows : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1/1000 by norm_num)).comp
    tendsto_natCast_atTop_atTop)

lemma step_large : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log X ∧ Real.log X ≤ step X ∧
    Real.log X/2000 ≤ Real.log (level X) := by
  filter_upwards [log_eventual 2000, loglog_small (by norm_num : (0 : ℝ) < 1/1000),
    eventually_gt_atTop 1] with X hl hll hx
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpos : 0 < step X := by unfold step; positivity
  have he : Real.log (step X) = 1/1000 * Real.log X := Real.log_rpow hx0 _
  have hle := (Real.log_le_log_iff (by linarith : 0 < Real.log X) hpos).mp (hll.trans_eq he.symm)
  have hf := Nat.div_two_lt_floor (show 1 ≤ step X by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < step X/2) hf.le
  rw [Real.log_div hpos.ne' (by norm_num)] at hlog
  exact ⟨by linarith, hle, by unfold level; linarith [Real.log_two_lt_d9]⟩

lemma moduli_bounds {both : Bool} {b : ℤ} {X q : ℕ} (hl : 2 ≤ Real.log X)
    (hle : Real.log X ≤ step X) (hq : q ∈ moduli both b X) :
    q.Prime ∧ (q : ℝ) ≤ step X ^ 502 ∧ secondFactor both q ≤ step X ^ 6 := by
  have hs : 1 ≤ step X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  cases both
  · have hh := (mem_band (by positivity : 0 ≤ ((2*b.natAbs+3 : ℕ) : ℝ))
      (show 0 ≤ cutoff X by unfold cutoff; positivity)).mp hq
    have hq6 := hh.1.2.trans (pow_le_pow_left₀ hl0.le hle 6)
    exact ⟨hh.2, hq6.trans (pow_le_pow_right₀ hs (by decide)), hq6⟩
  · have hh := (mem_band (show 0 ≤ lowerEdge X by unfold lowerEdge cutoff; positivity)
      (show 0 ≤ upperEdge X by unfold upperEdge; positivity)).mp hq
    refine ⟨hh.2, hh.1.2.trans ?_, one_le_pow₀ hs⟩
    rw [upperEdge, ← step_sqrt, show (502 : ℕ) = 500+2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hle 2) (by positivity)

lemma budget_nonneg (both : Bool) (X q : ℕ) : 0 ≤ budget both X q := by
  unfold budget secondFactor scale
  split <;> positivity

lemma error_budget {both : Bool} {b : ℤ} {X q : ℕ} (hl : 2 ≤ Real.log X)
    (hle : Real.log X ≤ step X) (hq : q ∈ moduli both b X) :
    ((limited X (level X) q).card : ℝ) + ((level X ^ 16 : ℕ) : ℝ)^2 * (step X ^ 950 / q) ≤
      5 * budget both X q := by
  obtain ⟨hp,hqmax,hfac⟩ := moduli_bounds hl hle hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.pos
  have hf0 : 0 < secondFactor both q := by unfold secondFactor; split <;> positivity
  have hs : 1 ≤ step X := by linarith
  have hs0 : 0 < step X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hz : (level X : ℝ) ≤ step X := Nat.floor_le hs0.le
  have hroot : Real.sqrt X ≤ step X ^ 502 := by
    rw [← step_sqrt]; exact pow_le_pow_right₀ hs (by decide)
  have hprice : 2 * (level X : ℝ) * (Real.sqrt X + q) ≤ 4 * step X ^ 982 := by
    calc
      _ ≤ 2 * step X * (step X ^ 502 + step X ^ 502) := by gcongr
      _ = 4 * step X ^ 503 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by norm_num)
  have herr : ((level X ^ 16 : ℕ) : ℝ)^2 * step X ^ 950 ≤ step X ^ 982 := by
    rw [Nat.cast_pow, ← pow_mul, show (982 : ℕ) = 16*2+950 by rfl, pow_add]
    gcongr
  have hlast : step X ^ 982 * Real.log X ^ 2 * secondFactor both q ≤ X := by
    calc
      _ ≤ step X ^ 982 * step X ^ 2 * step X ^ 6 := by gcongr
      _ = step X ^ 990 := by ring
      _ ≤ step X ^ 1000 := pow_le_pow_right₀ hs (by decide)
      _ = _ := step_pow X
  refine (add_le_add (limited_bound X (level X) hp) le_rfl).trans ?_
  calc
    _ = (2 * level X * (Real.sqrt X + q) + ((level X ^ 16 : ℕ) : ℝ)^2 * step X ^ 950) / q := by
      field_simp
    _ ≤ (5 * step X ^ 982) / q := div_le_div_of_nonneg_right (by linarith only [hprice,herr]) hq0.le
    _ ≤ _ := by
      unfold budget scale
      field_simp
      linarith only [hlast]

lemma scaled_normalizer (both : Bool) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ,
    c * Real.log X ^ dimension both ≤
      normalizer (level X ^ 16) (sieving (level X) q) (probability both) := by
  obtain ⟨base,hbase,hmain⟩ := uniform_normalizer both
  refine ⟨base / 2000 ^ dimension both, by positivity, ?_⟩
  filter_upwards [level_grows.eventually hmain, step_large] with X hx hl
  intro q
  refine le_trans ?_ (hx q)
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hl.1]) hl.2.2 _) hbase.le

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
