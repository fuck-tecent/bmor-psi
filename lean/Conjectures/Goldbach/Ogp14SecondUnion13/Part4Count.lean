import Conjectures.Goldbach.Ogp14SecondUnion13.Part1Base
import Conjectures.Goldbach.Ogp14Artin

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Filter Finset Real IdealCount SieveBalance Artin
open scoped Classical Topology
noncomputable section
namespace SecondUnion.Small

lemma li_upper {x : ℝ} (hx : 4 ≤ x) : li x ≤ (2 / log 2 + 2) * (x / log x) := by
  have hx0 : 0 < x := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl := log_pos (show 1 < x by linarith)
  have ha : 2 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hb : √x ≤ x := (sqrt_le_left hx0.le).mpr (by nlinarith)
  have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_log.mono ?_) ?_
    · intro t ht
      show t ≠ 0
      linarith [ht.1]
    · intro t ht
      exact (log_pos (show 1 < t by linarith [ht.1])).ne'
  have hlo := hi 2 _ le_rfl ha
  have hhi := hi _ _ ha hb
  have bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
      (hi : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a b) :
      (∫ t in a..b, 1 / log t) ≤ b / log a := by
    have hp := log_pos (show 1 < a by linarith)
    have ht := intervalIntegral.integral_mono_on hab hi
      (intervalIntegrable_const (c := 1 / log a))
      (fun t ht => one_div_le_one_div_of_le hp (log_le_log (by linarith) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at ht
    exact ht.trans (by field_simp; linarith)
  rw [li, ← intervalIntegral.integral_add_adjacent_intervals hlo hhi]
  refine (add_le_add (bound _ _ le_rfl ha hlo) (bound _ _ ha hb hhi)).trans ?_
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
  rw [log_sqrt hx0.le] at ht ⊢
  have hs : √x * log x ≤ 2 * x := by
    nlinarith only [sq_sqrt hx0.le, mul_le_mul_of_nonneg_left ht (sqrt_nonneg x), sqrt_nonneg x]
  rw [add_mul]
  exact add_le_add (by field_simp; linarith) (by apply le_of_eq; ring)

-- Keep the logarithm in the ideal theorem. Each field is charged its
-- degree and logarithmic discriminant, uniformly over the entire family.
lemma degree_log :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 4 ≤ x → ∀ F : NF,
      |cnt (ones F) ⌊x⌋₊ - li x| ≤ C * √x * log x * wt F := by
  obtain ⟨c,hc,h⟩ := (show DegreeInput from Conjectures.Erdos.Ea14DegreeOneCount)
  refine ⟨2*c+1,by linarith,fun x hx F => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr (by linarith [exp_one_lt_d9])
  have h2 : log (2*x) ≤ 2 * log x := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ x by linarith)]
  have hwt : height F + deg F * log (2*x) ≤ 2 * log x * wt F := by
    unfold wt
    nlinarith only [mul_le_mul_of_nonneg_left h2 (dnn F), hnn F, hl,
      mul_le_mul_of_nonneg_right hl (hnn F)]
  rw [by_prime_norm, li]
  simp only [one_div]
  refine (h F.K x (by linarith)).trans ?_
  change c * √x * (height F + deg F * log (2*x)) ≤ _
  refine (mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ c * √x)).trans ?_
  have hw := zero_le_one.trans (w1 F)
  have hp : 0 < log x := by linarith
  nlinarith only [show 0 ≤ √x * log x * wt F by positivity]

-- Singleton specialization of Artin.field_estimates, before its power loss.
theorem single_data {W' : WeierstrassCurve ℤ} [(Rational W').IsElliptic]
    {r : ℕ} (P : Fin r → (FiniteLevel.Curve W').Point) :
    ∃ L : ℝ, 0 < L ∧ ∀ l : ℕ, l.Prime → ∃ v : Data,
      v.represents (Cutoff.event P {l} ∅) ∧
      v.cost (Cutoff.event P {l} ∅) ≤ L * ((2*(l:ℝ)+1) * (1 + log l)) := by
  obtain ⟨D,B,hB⟩ := compatible_family P
  obtain ⟨C,hc,hd⟩ := discriminant r B
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hc' : 0 < C := by linarith
  refine ⟨C + 2 * ((B.card : ℝ) + 1 / log 2), by positivity, fun l hl => ?_⟩
  have pa : Cutoff.primes {l} := by simpa [Cutoff.primes] using hl
  obtain ⟨e⟩ := expand D hB (fun _ => two_terms _) {l} pa
  obtain ⟨v,hv,hbad,hm,high⟩ := materialize e C
    (fun i => hd _ pa (e.s i) (e.degree i) (e.unram i))
  refine ⟨v,hv,?_⟩
  simpa only [budget, Cutoff.modN, prod_singleton] using
    data_bounds {l} B pa _ v hbad hm C hc high

lemma cutoff_le (X : ℕ) (hx : 4 ≤ (X:ℝ)) : cutoff X ≤ X := by
  have hx0 : 0 < (X:ℝ) := by linarith
  have hl : 1 ≤ log X := (le_log_iff_exp_le hx0).mpr (by linarith [exp_one_lt_d9])
  apply Nat.floor_le_of_le
  refine (div_le_self (by positivity) (one_le_pow₀ hl)).trans ?_
  simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ X by linarith)
    (show (1:ℝ)/4 ≤ 1 by norm_num)

theorem single_error {W' : WeierstrassCurve ℤ} [(Rational W').IsElliptic]
    {r : ℕ} (P : Fin r → (FiniteLevel.Curve W').Point) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, l.Prime → ∃ d : ℝ,
      Tendsto (FiniteLevel.ratio (Cutoff.event P {l} ∅)) atTop (𝓝 d) ∧
      ∀ X : ℕ, 4 ≤ (X:ℝ) → l ≤ X →
        |(((primes X).filter (Cutoff.event P {l} ∅)).card : ℝ) - d * li X| ≤
          C * (l * √X * (log X)^2) := by
  obtain ⟨L,hL,hv⟩ := single_data P
  obtain ⟨K,hK,hu⟩ := degree_log
  have hk : 0 < K := by linarith
  refine ⟨6*K*L,by positivity,fun l hl => ?_⟩
  obtain ⟨v,hrep,hcost⟩ := hv l hl
  refine ⟨v.mean,v.coefficient _ hrep,fun X hx hlx => ?_⟩
  have hx0 : 0 < (X:ℝ) := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hx0).mpr (by linarith [exp_one_lt_d9])
  have hb := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr (by linarith : (1:ℝ) ≤ X))) hlog
  have h := v.count _ hrep hb (hu X hx)
  rw [Nat.floor_natCast, bit_count] at h
  have hl1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl.one_le
  have ht := log_le_log (by linarith : 0 < (l:ℝ)) (Nat.cast_le.mpr hlx)
  have hh : (2*(l:ℝ)+1) * (1 + log l) ≤ (3*l) * (2 * log X) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [log_nonneg hl1]) (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (hcost.trans
    (mul_le_mul_of_nonneg_left hh hL.le)) (zero_le_one.trans hb)).trans_eq ?_)
  ring

end SecondUnion.Small
