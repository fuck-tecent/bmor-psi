import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Weight

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
    [(Rational W).IsElliptic]

theorem approx (hr : 7 ≤ r) (hi : Free P) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
        |total (score P) X - mainTerm P Z * li X| ≤ C*X^(1-saving r+e) := by
  intro e he
  obtain ⟨C,hc,hu⟩ := exact_estimate P (e/2) (half_pos he)
  obtain ⟨H,hh,hxq⟩ := upper_bound P (by omega) hi
  let L := 4+1/(e/2)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*(H+5*C),by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with X h hx
  intro Z hz hz'
  have hr' : (7:ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hz1 := (Real.one_le_rpow hx (exponents hr').1.le).trans hz
  have hz0 : 0 < Z := zero_lt_one.trans_le hz1
  have hu' : X^alpha r ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (exponents hr').2.1
  obtain ⟨hp,hq⟩ := powers hr' hx hz hz'
  have ht := (hxq X Z hx0 hz0).trans (mul_le_mul_of_nonneg_left hq hh.le)
  have hs := (le_add_of_nonneg_left (div_nonneg hx0.le hz0.le)).trans hp
  have log0 := Real.log_nonneg (show 1 ≤ 3*X by linarith)
  have log1 : Real.log (3*X) ≤ L*X^(e/2) :=
    (le_add_of_nonneg_left zero_le_one).trans (logs (e/2) X (half_pos he) hx)
  have h1 := (truncate P hx hz1).trans (mul_le_mul log1 ht
    (show 0 ≤ upper P X Z by unfold upper total; apply sum_nonneg; intros; split <;> positivity)
    (by positivity))
  have h2 := finite_error P hx hz1 (by linarith : Z ≤ 3*X)
    (by positivity : 0 < C*X^(e/2)*X^((1:ℝ)/2)) h
  rw [mul_assoc (Real.log _) (_ * _ * _) (Z^2),mul_assoc (C*_) _ (Z^2)] at h2
  have h3 := h2.trans (mul_le_mul log1
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*X^(e/2)))
    (by positivity) (by positivity))
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h3).trans ?_)
  rw [Real.rpow_add hx0 (1-saving r),show X^e = X^(e/2)*X^(e/2) by
    rw [← Real.rpow_add hx0,add_halves]]
  have hb := le_mul_of_one_le_right (show 0 ≤ L*X^(e/2)*(H*X^(1-saving r)) by positivity)
    (Real.one_le_rpow hx (half_pos he).le)
  linarith only [hb]

include P in
lemma prime_lower :
    ∀ᶠ X : ℝ in atTop, li X ≤ 6 * ((primesTo ⌊X⌋₊).card : ℝ) := by
  obtain ⟨C,hc,hu⟩ := estimate P (1/8) (by norm_num)
  have h1 : 1 ≤ coeff P 1 := by
    have hs := (orb P 1).size.trans (space_size P)
    have hn : (orb P 1).n ≠ 0 := by
      intro e
      have : IsEmpty (Fin (orb P 1).n) := by rw [e]; infer_instance
      simp at hs
    simp only [coeff,dite_eq_left one_ne_zero,Nat.cast_one,one_pow,div_one]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ht : Tendsto (fun X : ℝ => (2*C/(1/8))*X^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul (2*C/(1/8))
  filter_upwards [hu,eventually_ge_atTop (4:ℝ),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with X h hx he
  have hx0 : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) (li_bounds hx).1
  have hh := h 1 (by decide) (by push_cast; linarith)
  rw [Nat.cast_one,one_pow,mul_one,mul_assoc,← Real.rpow_add hx0] at hh
  have hn := normalize (k := 1/2) hx (by norm_num : (0:ℝ) < 1/8) hc
    (show |total (tors P 1) X - coeff P 1 * li X| ≤ C*X^(1-1/2+1/8) by
      convert hh using 2; norm_num)
  rw [show -(1/2:ℝ)+2*(1/8) = -(1/4:ℝ) by norm_num] at hn
  have hs : (1:ℝ)/2 ≤ total (tors P 1) X / li X := by
    change 2*C/(1/8)*X^(-(1/4:ℝ)) < 1/2 at he
    linarith [(abs_le.mp hn).1]
  have hm : total (tors P 1) X ≤ ((primesTo ⌊X⌋₊).card:ℝ) * 3 := by
    unfold total
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => (le_abs_self _).trans ?_
    simpa using tors_le (n := 1) P p (mem_filter.mp hp).2
  linarith [(le_div_iff₀ hli).mp hs]

theorem mean_bound (hr : 7 ≤ r) (hi : Free P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, total (score P) X ≤ B*(primesTo X).card := by
  obtain ⟨D,hd,_⟩ := local_limit (r := r) (by exact_mod_cast hr) (approx P hr hi)
  have hp : 0 < |D|+1 := by positivity
  refine ⟨(|D|+1)*6,by positivity,?_⟩
  have he := hd.eventually (gt_mem_nhds (show D < |D|+1 by linarith [le_abs_self D]))
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
  have hπ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (prime_lower P)
  filter_upwards [he,hπ,eventually_ge_atTop (4:ℕ)] with X h hX hx
  have hx4 : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hlog := Real.log_pos (show (1:ℝ) < X by linarith)
  have hx0 : (0:ℝ) < X := by linarith
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) (li_bounds hx4).1
  rw [Nat.floor_natCast] at hX
  rw [mul_assoc]
  exact ((div_lt_iff₀ hli).mp h).le.trans (mul_le_mul_of_nonneg_left hX hp.le)
