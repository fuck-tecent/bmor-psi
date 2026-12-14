import Mathlib
-- Uses Goldbach community proofs from the pinned local checkout.
namespace OSeven
-- MertensAbelBridge, through its baseline identity.

namespace GoldbachMertensSum

open Finset MeasureTheory
open scoped Interval

noncomputable section

def theta (t : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p:ℝ)

def w (t : ℝ) : ℝ := 1/(t*Real.log t)

def g (t : ℝ) : ℝ := (Real.log t+1)/(t^2*(Real.log t)^2)

private def coefficient (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p:ℝ) else 0

private theorem theta_eq_prefix (t : ℝ) :
    theta t = ∑ p ∈ Icc 0 ⌊t⌋₊, coefficient p := by
  have h : Icc 0 ⌊t⌋₊ = insert 0 (Icc 1 ⌊t⌋₊) := by
    ext p
    simp only [mem_Icc, mem_insert]
    omega
  rw [theta, sum_filter, h, sum_insert (by simp)]
  simp [coefficient, Nat.not_prime_zero]

theorem w_hasDerivAt {t : ℝ} (ht : 2 ≤ t) : HasDerivAt w (-g t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hden : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log t+1) t := by
    simpa only [id_eq, one_mul, mul_inv_cancel₀ ht0] using
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0)
  change HasDerivAt (fun y : ℝ => 1/(y * Real.log y)) (-g t) t
  simpa only [g, mul_pow, zero_mul, zero_sub, one_mul, neg_div] using
    (hasDerivAt_const t (1:ℝ)).fun_div hden (mul_ne_zero ht0 hlog)

theorem g_continuousOn {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn g (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hlog)
  unfold g
  exact ContinuousAt.continuousWithinAt (by fun_prop)

theorem theta_mul_g_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => theta t*g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn g (Set.Icc a b) := (g_continuousOn ha).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (m := 0) coefficient (show 0 ≤ a by linarith) hg
  simpa only [← theta_eq_prefix, mul_comm] using h

/-- Abel summation for the reciprocal-prime sum with real endpoints. -/
theorem abel_reciprocal_sum {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
      theta b*w b-theta a*w a + ∫ t in a..b, theta t*g t := by
  have hsum :
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
        ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w p*coefficient p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p
    · have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hlog : Real.log (p:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ite_true, w, coefficient]
      field_simp
    · simp [hp, coefficient]
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul coefficient (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← theta_eq_prefix] at hform
  have hint : (∫ t in a..b, deriv w t * theta t) = -(∫ t in a..b, theta t*g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have hta : a ≤ t := by
      rw [Set.uIcc_of_le hab] at ht
      exact ht.1
    change deriv w t * theta t = -(theta t * g t)
    rw [(w_hasDerivAt (ha.trans hta)).deriv]
    ring
  rw [hsum, hform, hint]
  ring

end
end GoldbachMertensSum

namespace GoldbachMertensSmooth

open MeasureTheory

/-- Integrability of the smooth term in the Abel formula. -/
theorem baseline_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))
      volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht2 : 2 ≤ t := ha.trans ht.1
  have htn : t ≠ 0 := by linarith
  have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
  have hid : ContinuousAt (fun t : ℝ => t) t := continuousAt_id
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ htn) (pow_ne_zero _ hln)
  exact (hid.mul ((hlog.add continuousAt_const).div
    ((hid.pow 2).mul (hlog.pow 2)) hden)).continuousWithinAt

private theorem primitive_derivative (t : ℝ) (ht : 2 ≤ t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x)
      (t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have htn : t ≠ 0 := by linarith
  have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hLogLog := Real.hasDerivAt_log_log htn (by linarith : t ≠ 1) (by linarith : t ≠ -1)
  have hInv := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log htn) hln
  convert hLogLog.sub hInv using 1
  field_simp [htn, hln]
  ring

/-- The smooth endpoint and integral contributions give the difference of the iterated logarithms. -/
theorem baseline {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (1 / (b * Real.log b)) - a * (1 / (a * Real.log a)) +
      (∫ t in a..b, t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) =
        Real.log (Real.log b) - Real.log (Real.log a) := by
  have hPrim (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x)
        (t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
    rw [Set.uIcc_of_le hab] at ht
    exact primitive_derivative t (ha.trans ht.1)
  have hEndpoint (t : ℝ) (ht : 2 ≤ t) :
      t * (1 / (t * Real.log t)) = 1 / Real.log t := by
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [htn, hln]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim (baseline_integrable ha hab),
    hEndpoint b (ha.trans hab), hEndpoint a ha]
  ring

end GoldbachMertensSmooth

-- KcShiftLem113HybridMeanValue

-- The smoothed integral and its kernel follow KcShiftLem42DirichletMeanValue
-- by l1ssandra. Here the smoothing width uses the spacing in one residue class.

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace K113Finite

private lemma cpow_I_mul_eq_exp {u : ℕ} (hu : 1 ≤ u) (τ : ℝ) :
    (u : ℂ) ^ (Complex.I * (τ : ℂ)) =
      Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hu_pos.le]
  congr 1
  ring

private lemma integral_exp_I_mul_bound {a b ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤ 2 / |ξ| := by
  have hIξ : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) / (Complex.I * (ξ : ℂ)))
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => Complex.I * (ξ : ℂ) * (x : ℂ)) (Complex.I * (ξ : ℂ)) t := by
      simpa using h1.const_mul (Complex.I * (ξ : ℂ))
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (Complex.I * (ξ : ℂ))) t := h2.cexp
    simpa [mul_div_cancel_right₀ _ hIξ] using h3.div_const (Complex.I * (ξ : ℂ))
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, norm_div,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (b : ℂ) = ((ξ * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (ξ * b)
  have ha : ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (a : ℂ) = ((ξ * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (ξ * a)
  have htri : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) -
      Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ +
          ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hb, ha]; norm_num
  exact div_le_div_of_nonneg_right htri (abs_nonneg ξ)

private lemma log_diff_ge {u v : ℕ} {U : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (huU : (u : ℝ) ≤ U) (hvU : (v : ℝ) ≤ U) (huv : u ≠ v) :
    ((Nat.dist u v : ℕ) : ℝ) / U ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hU_pos : (0 : ℝ) < U := lt_of_lt_of_le hu_pos huU
  suffices hlt : ∀ {a b : ℕ}, 1 ≤ a → a < b → (b : ℝ) ≤ U →
      ((b - a : ℕ) : ℝ) / U ≤ Real.log (b : ℝ) - Real.log (a : ℝ) by
    rcases lt_or_gt_of_ne huv with h | h
    · have hle : Real.log (u : ℝ) ≤ Real.log (v : ℝ) :=
        Real.log_le_log hu_pos (by exact_mod_cast h.le)
      rw [abs_of_nonpos (by linarith), neg_sub, Nat.dist_eq_sub_of_le h.le]
      exact hlt hu1 h hvU
    · have hle : Real.log (v : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log hv_pos (by exact_mod_cast h.le)
      rw [abs_of_nonneg (by linarith), Nat.dist_eq_sub_of_le_right h.le]
      exact hlt hv1 h huU
  intro a b ha hab hbU
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog : 1 - ((b : ℝ) / (a : ℝ))⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne', inv_div] at hlog
  have h1 : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub hab.le]
    field_simp [hb_pos.ne']
  have h2 : ((b - a : ℕ) : ℝ) / U ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb_pos hbU
  linarith

private lemma sum_inv_cube_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 - 1 / (n : ℝ) by
    by_cases hN : N = 0
    · subst hN; simp
    · have h1 := h N (by omega)
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 3) ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      linarith

-- Distances in a single residue class are multiples of the modulus.
private lemma dist_scaled {q u v : ℕ} (h : (u : ZMod q) = (v : ZMod q)) :
    (Nat.dist u v / q) * q = Nat.dist u v := by
  have hm := (ZMod.natCast_eq_natCast_iff u v q).mp h
  apply Nat.div_mul_cancel
  rcases le_total u v with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    exact hm.dvd'
  · rw [Nat.dist_eq_sub_of_le_right hle]
    exact hm.symm.dvd'

private lemma sum_inv_dist_cube_le {N q u : ℕ} {I : Finset ℕ}
    (hu : u ∈ I) (hI : I ⊆ Finset.Icc 1 N)
    (hsame : ∀ v ∈ I, (u : ZMod q) = (v : ZMod q)) :
    ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 ≤ 4 := by
  let d := fun v => Nat.dist u v / q
  have hd (v : ℕ) (hv : v ∈ I) : d v * q = Nat.dist u v := dist_scaled (hsame v hv)
  have hmem (v : ℕ) (hv : v ∈ I.erase u) : d v ∈ Finset.Icc 1 N := by
    obtain ⟨hne, hvi⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! h
      have hz : d v = 0 := by omega
      have := hd v hvi
      rw [hz, zero_mul] at this
      have := Nat.dist_pos_of_ne hne.symm
      omega
    · apply (Nat.div_le_self _ _).trans
      have huN := (Finset.mem_Icc.mp (hI hu)).2
      have hvN := (Finset.mem_Icc.mp (hI hvi)).2
      rcases le_total u v with h | h
      · rw [Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; omega
  let Slt := (I.erase u).filter (fun v => v < u)
  let Sgt := (I.erase u).filter (fun v => ¬ v < u)
  have hsplit : ∑ v ∈ I.erase u, (1 : ℝ) / (d v : ℝ) ^ 3 =
      (∑ v ∈ Slt, (1 : ℝ) / (d v : ℝ) ^ 3) +
      (∑ v ∈ Sgt, (1 : ℝ) / (d v : ℝ) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbound (S : Finset ℕ) (hS : S ⊆ I.erase u) (hinj : Set.InjOn d ↑S) :
      ∑ v ∈ S, (1 : ℝ) / (d v : ℝ) ^ 3 ≤ 2 := by
    have hsub : S.image d ⊆ Finset.Icc 1 N := by
      intro k hk
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
      exact hmem v (hS hv)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 3)
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_image hinj] at hle
    exact hle.trans (sum_inv_cube_le N)
  have hlt := hbound Slt (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    obtain ⟨hae, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbe, hb'⟩ := Finset.mem_filter.mp hb
    have heq := congrArg (fun k : ℕ => k * q) hab
    change d a * q = d b * q at heq
    rw [hd _ (Finset.mem_erase.mp hae).2, hd _ (Finset.mem_erase.mp hbe).2,
      Nat.dist_eq_sub_of_le_right ha'.le, Nat.dist_eq_sub_of_le_right hb'.le] at heq
    omega)
  have hgt := hbound Sgt (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    obtain ⟨hae, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbe, hb'⟩ := Finset.mem_filter.mp hb
    have heq := congrArg (fun k : ℕ => k * q) hab
    change d a * q = d b * q at heq
    rw [hd _ (Finset.mem_erase.mp hae).2, hd _ (Finset.mem_erase.mp hbe).2,
      Nat.dist_eq_sub_of_le (le_of_not_gt ha'), Nat.dist_eq_sub_of_le (le_of_not_gt hb')] at heq
    omega)
  change ∑ v ∈ I.erase u, (1 : ℝ) / (d v : ℝ) ^ 3 ≤ 4
  linarith

private noncomputable def kernelVal (T₀ T δ ξ : ℝ) : ℂ :=
  ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
    (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) *
    (∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) *
    (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))

private lemma kernelVal_zero {T₀ T δ : ℝ} (hδ : 0 < δ) :
    kernelVal T₀ T δ 0 = ((T + 4 * δ : ℝ) : ℂ) := by
  unfold kernelVal
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul, mul_one]
  push_cast
  have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  field_simp [hδne]
  ring

private lemma kernelVal_norm_le {T₀ T δ ξ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0) :
    ‖kernelVal T₀ T δ ξ‖ ≤ 2 / (δ ^ 2 * |ξ| ^ 3) := by
  unfold kernelVal
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * δ ^ 2))]
  have h1 := integral_exp_I_mul_bound (a := T₀ - 2 * δ) (b := T₀ + T + 2 * δ) hξ
  have h2 := integral_exp_I_mul_bound (a := -δ) (b := δ) hξ
  have hbd1 : (1 / (4 * δ ^ 2)) *
      ‖∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))‖ *
      ‖∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ *
      ‖∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤
      (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) := by
    gcongr
  have heq : (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) = 2 / (δ ^ 2 * |ξ| ^ 3) := by
    have hξa : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    field_simp [hδ.ne', hξa]
    ring
  linarith

private lemma triple_avg_ge {T₀ T δ : ℝ} (_hT : 0 ≤ T) (hδ : 0 < δ)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    (∫ τ in T₀..(T₀ + T), g τ) ≤
      (1 / (4 * δ ^ 2)) *
        ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
  have hinner : ∀ x ∈ Set.uIcc (-δ) δ, ∀ y ∈ Set.uIcc (-δ) δ,
      (∫ τ in T₀..(T₀ + T), g τ) ≤ ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    intro x hx y hy
    rw [Set.uIcc_of_le (by linarith)] at hx hy
    have hshift : (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) =
        ∫ τ in (T₀ - 2 * δ + (x + y))..(T₀ + T + 2 * δ + (x + y)), g τ := by
      have hfn : (fun s : ℝ => g (s + x + y)) = fun s : ℝ => g (s + (x + y)) := by
        ext s; ring_nf
      rw [hfn, intervalIntegral.integral_comp_add_right]
    rw [hshift]
    have hlo : T₀ - 2 * δ + (x + y) ≤ T₀ := by linarith [hx.2, hy.2]
    have hhi : T₀ + T ≤ T₀ + T + 2 * δ + (x + y) := by linarith [hx.1, hy.1]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) T₀)
      (hg_cont.intervalIntegrable (μ := volume) T₀ (T₀ + T))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) (T₀ + T))
      (hg_cont.intervalIntegrable (μ := volume) (T₀ + T) (T₀ + T + 2 * δ + (x + y)))
    have hnn1 : 0 ≤ ∫ τ in (T₀ - 2 * δ + (x + y))..T₀, g τ :=
      intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
    have hnn2 : 0 ≤ ∫ τ in (T₀ + T)..(T₀ + T + 2 * δ + (x + y)), g τ :=
      intervalIntegral.integral_nonneg hhi (fun t _ => hg_nn t)
    linarith
  let I0 := ∫ τ in T₀..(T₀ + T), g τ
  have hcont_xy : ∀ x : ℝ, Continuous (fun y : ℝ =>
      ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
    intro x
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hcont_x : Continuous (fun x : ℝ =>
      ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hstep1 : ∀ x ∈ Set.uIcc (-δ) δ,
      (2 * δ) * I0 ≤ ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    intro x hx
    have hconst : (2 * δ) * I0 = ∫ _y in (-δ)..δ, I0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) ((hcont_xy x).intervalIntegrable _ _)
    intro y hy
    exact hinner x hx y (by rw [Set.uIcc_of_le (by linarith)]; exact hy)
  have hstep2 : (4 * δ ^ 2) * I0 ≤
      ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
    have hconst : (4 * δ ^ 2) * I0 = ∫ _x in (-δ)..δ, (2 * δ) * I0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hcont_x.intervalIntegrable _ _)
    intro x hx
    exact hstep1 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
  have hmul := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 1 / (4 * δ ^ 2))
  have hcancel : (1 / (4 * δ ^ 2)) * ((4 * δ ^ 2) * I0) = I0 := by
    field_simp [hδ.ne']
  linarith

private lemma triple_exp_integral (T₀ T δ ξ : ℝ) :
    ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
      (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
        Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ))) =
      kernelVal T₀ T δ ξ := by
  have hsplit : ∀ x y s : ℝ,
      Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) := by
    intro x y s
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  have hpull1 : (∫ y in (-δ)..δ,
      Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
        ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) =
      (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) *
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) :=
    intervalIntegral.integral_mul_const _ _
  simp_rw [hpull1, intervalIntegral.integral_mul_const]
  unfold kernelVal
  ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma residueBound {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) (T₀ T U : ℝ)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (c : ℕ → ℂ) :
    let S := (Finset.Icc 1 (Nat.floor U)).filter (fun u : ℕ => (u : ZMod q) = ↑r)
    (∫ τ in Set.Icc T₀ (T₀ + T),
      ‖∑ u ∈ S, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤
      (T + 12 * (U / (q : ℝ))) * ∑ u ∈ S, ‖c u‖ ^ 2 := by
  classical
  let N := Nat.floor U
  let I := (Finset.Icc 1 N).filter (fun u : ℕ => (u : ZMod q) = ↑r)
  let δ := U / (q : ℝ)
  have hU_pos : 0 < U := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hδ_pos : 0 < δ := div_pos hU_pos hq_pos
  have hI : I ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hsame {u v : ℕ} (hu : u ∈ I) (hv : v ∈ I) : (u : ZMod q) = (v : ZMod q) :=
    (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  dsimp only
  let F : ℝ → ℂ := fun τ => ∑ u ∈ I, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
  have hIcc_eq : (∫ τ in Set.Icc T₀ (T₀ + T), ‖F τ‖ ^ 2) = ∫ τ in T₀..(T₀ + T), ‖F τ‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [hIcc_eq]
  have hF_eq : ∀ τ : ℝ, F τ =
      ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    intro τ
    apply Finset.sum_congr rfl
    intro u hu
    rw [cpow_I_mul_eq_exp (Finset.mem_Icc.mp (hI hu)).1]
  have hF_cont : Continuous (fun τ : ℝ => ‖F τ‖ ^ 2) := by
    have hFc : Continuous F := by
      have : F = fun τ : ℝ =>
          ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
        funext hF_eq
      rw [this]
      fun_prop
    exact (continuous_norm.comp hFc).pow 2
  have havg := triple_avg_ge (T₀ := T₀) hT hδ_pos (fun τ => ‖F τ‖ ^ 2) hF_cont (fun _ => sq_nonneg _)
  have hexpand : ∀ t : ℝ, (‖F t‖ ^ 2 : ℝ) =
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))).re := by
    intro t
    have hnorm : (‖F t‖ ^ 2 : ℝ) = (F t * starRingEnd ℂ (F t)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm, hF_eq t, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj_exp]
    have hmul_exp : Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (c v) * Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))))
        = c u * starRingEnd ℂ (c v) *
          (Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hmul_exp]
  have hrhs_eq :
      (1 / (4 * δ ^ 2)) *
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
    let term : ℕ → ℕ → ℝ → ℂ := fun u v t =>
      c u * starRingEnd ℂ (c v) *
        Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))
    have hre_s : ∀ x y : ℝ,
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x y
      simp_rw [hexpand]
      have hcs : Continuous (fun s : ℝ => ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcs.intervalIntegrable _ _)
    have hre_y : ∀ x : ℝ,
        (∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      intro x
      simp_rw [hre_s]
      have hcy : Continuous (fun y : ℝ =>
          ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcy.intervalIntegrable _ _)
    have hre_x :
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ‖F (s + x + y)‖ ^ 2) =
        (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
          ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
      simp_rw [hre_y]
      have hcx : Continuous (fun x : ℝ =>
          ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
            ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact Complex.reCLM.intervalIntegral_comp_comm (hcx.intervalIntegrable _ _)
    rw [hre_x]
    have hmul_re : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := by
      intro r z; simp
    rw [hmul_re]
    congr 1
    have hsum_s : ∀ x y : ℝ,
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y) := by
      intro x y
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        intro v _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro u _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hsum_s]
    have hsum_y : ∀ x : ℝ,
        (∫ y in (-δ)..δ, ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) =
        ∑ u ∈ I, ∑ v ∈ I, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y) := by
      intro x
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        intro v _
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
      · intro u _
        refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
        have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    simp_rw [hsum_y]
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [term]
        simp_rw [intervalIntegral.integral_const_mul]
        rw [← mul_assoc, mul_comm ((1 / (4 * δ ^ 2) : ℝ) : ℂ) (c u * starRingEnd ℂ (c v)),
          mul_assoc, triple_exp_integral]
      · intro v _
        have hct : Continuous (fun x : ℝ =>
            ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    · intro u _
      refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
      have hct : Continuous (fun x : ℝ =>
          ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), term u v (s + x + y)) := by
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      exact hct.intervalIntegrable _ _
  have hbound :
      (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
        kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
      (T + 12 * δ) * ∑ u ∈ I, ‖c u‖ ^ 2 := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hsplit_uv : ∀ u ∈ I,
        (∑ v ∈ I, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) =
        (T + 4 * δ) * ‖c u‖ ^ 2 +
        ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
      intro u hu
      rw [← Finset.add_sum_erase I _ hu]
      congr 1
      rw [sub_self, kernelVal_zero hδ_pos, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl hsplit_uv, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoff :
        (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
        8 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
      have hterm : ∀ u ∈ I, ∀ v ∈ I.erase u,
          (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
          δ * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
        intro u hu v hv
        have hvI : v ∈ I := (Finset.mem_erase.mp hv).2
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (hI hu)).1
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (hI hvI)).1
        have huU : (u : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI hu)).2) (Nat.floor_le hU_pos.le)
        have hvU : (v : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI hvI)).2) (Nat.floor_le hU_pos.le)
        have hd := dist_scaled (hsame hu hvI)
        have hdp : 0 < Nat.dist u v / q := by
          by_contra! hz
          have hzero : Nat.dist u v / q = 0 := Nat.eq_zero_of_le_zero hz
          rw [hzero, zero_mul] at hd
          have := Nat.dist_pos_of_ne huv
          omega
        have hdist_pos : (0 : ℝ) < ((Nat.dist u v / q : ℕ) : ℝ) := by exact_mod_cast hdp
        have hdR : ((Nat.dist u v / q : ℕ) : ℝ) * (q : ℝ) = ((Nat.dist u v : ℕ) : ℝ) := by
          exact_mod_cast hd
        have hlog_ge : ((Nat.dist u v / q : ℕ) : ℝ) / δ ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
          have heq : ((Nat.dist u v / q : ℕ) : ℝ) / δ = ((Nat.dist u v : ℕ) : ℝ) / U := by
            dsimp only [δ]
            rw [← hdR]
            field_simp
          rw [heq]
          exact log_diff_ge hu1 hv1 huU hvU huv
        have hξ_pos : 0 < |Real.log (u : ℝ) - Real.log (v : ℝ)| :=
          lt_of_lt_of_le (div_pos hdist_pos hδ_pos) hlog_ge
        have hξ_ne : Real.log (u : ℝ) - Real.log (v : ℝ) ≠ 0 := abs_pos.mp hξ_pos
        have hk1 := kernelVal_norm_le (T₀ := T₀) (T := T) hδ_pos hξ_ne
        have hk2 : 2 / (δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
            2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
          have hpow : (((Nat.dist u v / q : ℕ) : ℝ) / δ) ^ 3 ≤
              |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 :=
            pow_le_pow_left₀ (by positivity) hlog_ge 3
          have hden : ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ ≤
              δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 := by
            have := mul_le_mul_of_nonneg_left hpow (sq_nonneg δ)
            have heq : δ ^ 2 * (((Nat.dist u v / q : ℕ) : ℝ) / δ) ^ 3 =
                ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ := by
              field_simp [hδ_pos.ne']
            linarith
          have h2 : 2 / (δ ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
              2 / (((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          have heq2 : 2 / (((Nat.dist u v / q : ℕ) : ℝ) ^ 3 / δ) =
              2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
            field_simp [hδ_pos.ne', hdist_pos.ne']
          linarith
        have hre_le : (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
            ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
          calc _ ≤ ‖c u * starRingEnd ℂ (c v) *
                kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := Complex.re_le_norm _
            _ = ‖c u‖ * ‖c v‖ * ‖kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := by
                rw [norm_mul, norm_mul, RCLike.norm_conj]
            _ ≤ ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left (hk1.trans hk2) (by positivity)
        have hamgm : 2 * (‖c u‖ * ‖c v‖) ≤ ‖c u‖ ^ 2 + ‖c v‖ ^ 2 := by
          nlinarith [sq_nonneg (‖c u‖ - ‖c v‖)]
        have heq3 : ‖c u‖ * ‖c v‖ * (2 * δ / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) =
            (2 * (‖c u‖ * ‖c v‖)) * (δ * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by ring
        have heq4 : δ * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) =
            (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (δ * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by ring
        rw [heq4]
        exact hre_le.trans (by rw [heq3]; exact mul_le_mul_of_nonneg_right hamgm (by positivity))
      have hsum1 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T δ (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
          ∑ u ∈ I, ∑ v ∈ I.erase u,
            (δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) +
             δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        have := hterm u hu v hv
        linarith
      have hsymm :
          (∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) =
          ∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3) := by
        have hswap : ∀ f : ℕ → ℕ → ℝ,
            (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) = ∑ u ∈ I, ∑ v ∈ I.erase u, f v u := by
          intro f
          have h1 : (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f u v := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
          have h2 : (∑ u ∈ I, ∑ v ∈ I.erase u, f v u) =
              ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f v u := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
            apply Finset.sum_congr rfl
            intro v hv
            rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
          rw [h1, h2, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : u = v <;> simp [h, eq_comm]
        rw [hswap (fun u v => δ * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3))]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [Nat.dist_comm]
      have hsum2 :
          (∑ u ∈ I, ∑ v ∈ I.erase u, δ * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3)) ≤
          4 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
        calc _ = ∑ u ∈ I, (δ * ‖c u‖ ^ 2) * ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v / q : ℕ) : ℝ) ^ 3 := by
              apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
          _ ≤ ∑ u ∈ I, (δ * ‖c u‖ ^ 2) * 4 := by
              apply Finset.sum_le_sum
              intro u hu
              exact mul_le_mul_of_nonneg_left (sum_inv_dist_cube_le (q := q) hu hI (fun _ hv => hsame hu hv)) (by positivity)
          _ = 4 * δ * ∑ u ∈ I, ‖c u‖ ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      simp_rw [Finset.sum_add_distrib] at hsum1
      linarith
    linarith
  linarith

end K113Finite

-- The Parseval calculation follows BeattyCommonExceptions by lifesize.

namespace K113Orth
open scoped BigOperators ComplexConjugate

private theorem norm_sq_transform {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℂ) (f : J → ℂ) (Q : ℝ)
    (horth : ∀ x y, ∑ a, w a x * conj (w a y) = if x = y then (Q:ℂ) else 0) :
    ∑ a, ‖∑ x, w a x * f x‖^2 = Q * ∑ x, ‖f x‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj']
  calc
    (∑ a, (∑ x, w a x * f x) * conj (∑ y, w a y * f y)) =
        ∑ a, ∑ x, ∑ y, (w a x * conj (w a y)) * (f x * conj (f y)) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (∑ a, w a x * conj (w a y)) * (f x * conj (f y)) := by
      rw [Finset.sum_comm]
      congr 1 with x
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [horth, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]

private theorem unit_parseval {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ r : (ZMod q)ˣ, χ r * f r‖^2 =
      (q.totient:ℝ) * ∑ r, ‖f r‖^2 := by
  classical
  apply norm_sq_transform
  intro r s
  have hconj (χ : DirichletCharacter ℂ q) :
      conj (χ s) = χ ((s:ZMod q)⁻¹) := by
    change star (χ s) = _
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ ((s:ZMod q)⁻¹) * χ r :=
      Finset.sum_congr rfl fun χ _ => by rw [hconj, mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ s.isUnit]
      simp [Units.val_inj, eq_comm]

private lemma select_unit {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (x : ZMod q) (f : ZMod q → M) :
    (∑ r : (ZMod q)ˣ, if x = ↑r then f r else 0) = if IsUnit x then f x else 0 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [Units.val_inj]
  · have h (r : (ZMod q)ˣ) : x ≠ ↑r := fun he => hx (he ▸ r.isUnit)
    simp [hx, h]

private lemma charOrth {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ ψ : DirichletCharacter ℂ q, ‖∑ u ∈ S, a u * ψ (u : ZMod q)‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ,
        ‖∑ u ∈ S.filter (fun u : ℕ => (u : ZMod q) = ↑r), a u‖ ^ 2 := by
  classical
  rw [← unit_parseval]
  apply Finset.sum_congr rfl
  intro χ _
  congr 2
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [select_unit (u : ZMod q) (fun x => χ x * a u)]
  by_cases hu : IsUnit (u : ZMod q)
  · simp [hu, mul_comm]
  · simp [hu, χ.map_nonunit hu]

private lemma energyPartition {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℂ) :
    (∑ r : (ZMod q)ˣ, ∑ u ∈ S.filter (fun u : ℕ => (u : ZMod q) = ↑r), ‖c u‖ ^ 2) ≤
      ∑ u ∈ S, ‖c u‖ ^ 2 := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [select_unit (u : ZMod q) (fun _ => ‖c u‖ ^ 2)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

end K113Orth

-- Each pair of dyadic shells contributes a geometric factor of one eighth.

namespace K113Weight

open MeasureTheory Set
open scoped ENNReal

private lemma weight_fraction {t : ℝ} (ht : 0 < t) (s x : ℝ) :
    (1 + |x - s| / t) ^ (-(4 : ℝ)) = (t / (t + |x - s|)) ^ 4 := by
  rw [Real.rpow_neg (by positivity)]
  norm_num [← inv_pow]
  congr 1
  field_simp

private lemma scale_decay (j : ℕ) {A B t d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < t) (hd : t ≤ d) :
    (t / ((2 : ℝ) ^ j * d)) ^ 4 * (16*A*((2 : ℝ) ^ j * d + B)) ≤
      (1 / 8 : ℝ) ^ j * (16 * (t/d)^3 * A * (t+B)) := by
  let r := (2 : ℝ)^j
  have hr : 1 ≤ r := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hdp := ht.trans_le hd
  have htd : t ≤ r * d := hd.trans (le_mul_of_one_le_left hdp.le hr)
  have hfrac : t / (r*d) ≤ 1 := (div_le_one (by positivity)).2 htd
  have hsmall : (t / (r*d))^4 * B ≤ (t / (r*d))^3 * B := by
    apply mul_le_mul_of_nonneg_right _ hB
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hfrac
  have hpow : (r^3)⁻¹ = (1/8 : ℝ)^j := by
    dsimp [r]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num [← inv_pow]
  change (t/(r*d))^4 * (16*A*(r*d+B)) ≤ _
  calc
    _ = 16*A*((t/(r*d))^3*t + (t/(r*d))^4*B) := by
      field_simp
    _ ≤ 16*A*((t/(r*d))^3*t + (t/(r*d))^3*B) := by gcongr
    _ = (r^3)⁻¹ * (16*(t/d)^3*A*(t+B)) := by
      field_simp
    _ = _ := by rw [hpow]

private lemma weighted (F : ℝ → ℝ) (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ a l : ℝ, 0 ≤ l → (∫ x in Set.Icc a (a+l), F x) ≤ 16*A*(l+B))
    (t s : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, (1+|x-s|/t)^(-(4:ℝ))*F x) ≤ 80*A*(t+B) ∧
      ∀ d : ℝ, t ≤ d → (∫ x in {x : ℝ | d < |x-s|}, (1+|x-s|/t)^(-(4:ℝ))*F x) ≤
        304*(t/d)^3*A*(t+B) := by
  let G := fun x : ℝ => (t / (t + |x-s|))^4 * F x
  have hg : Continuous G := by
    dsimp [G]
    exact (((continuous_const.div (continuous_const.add (continuous_id.sub continuous_const).abs)
      (fun x => ne_of_gt (by dsimp; positivity))).pow 4).mul hc)
  have hgn : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by positivity) (hn x)
  let m := fun (S : Set ℝ) => ∫⁻ x in S, ENNReal.ofReal (G x)
  have hlocal (a l b : ℝ) (hl : 0 ≤ l) (hb : 0 ≤ b)
      (hw : ∀ x ∈ Set.Icc a (a+l), (t / (t+|x-s|))^4 ≤ b) :
      m (Set.Icc a (a+l)) ≤ ENNReal.ofReal (b * (16*A*(l+B))) := by
    dsimp [m]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc) (ae_of_all _ hgn)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ x in Set.Icc a (a+l), b * F x := by
        apply setIntegral_mono_on hg.integrableOn_Icc (hc.const_mul b).integrableOn_Icc measurableSet_Icc
        intro x hx
        exact mul_le_mul_of_nonneg_right (hw x hx) (hn x)
      _ = b * ∫ x in Set.Icc a (a+l), F x := integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (h a l hl) hb
  let R := fun (d : ℝ) (j : ℕ) => (2 : ℝ)^j * d
  let pos := fun (d : ℝ) (j : ℕ) => Set.Icc (s + R d j) (s + R d j + R d j)
  let neg := fun (d : ℝ) (j : ℕ) => Set.Icc (s - 2*R d j) (s - 2*R d j + R d j)
  have hcover (d : ℝ) (hd : 0 < d) :
      {x : ℝ | d < |x-s|} ⊆ ⋃ j : ℕ, pos d j ∪ neg d j := by
    intro x hx
    change d < |x-s| at hx
    obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (x := |x-s|/d) ((one_le_div hd).2 hx.le)
      (show (1 : ℝ) < 2 by norm_num)
    have h1 := (le_div_iff₀ hd).1 hlo
    have h2 := (div_lt_iff₀ hd).1 hhi
    rw [pow_succ] at h2
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rcases le_total s x with hs | hs
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h1 h2
      change s+2^j*d ≤ x ∧ x ≤ s+2^j*d+2^j*d
      constructor <;> linarith
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hs)] at h1 h2
      change s-2*(2^j*d) ≤ x ∧ x ≤ s-2*(2^j*d)+2^j*d
      constructor <;> linarith
  have htail (d : ℝ) (hd : t ≤ d) : m {x : ℝ | d < |x-s|} ≤
      ENNReal.ofReal (40*(t/d)^3*A*(t+B)) := by
    have hdp := ht.trans_le hd
    let C := 32*(t/d)^3*A*(t+B)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpiece (j : ℕ) : m (pos d j ∪ neg d j) ≤ ENNReal.ofReal ((1/8 : ℝ)^j * C) := by
      let r := R d j
      have hr : 0 < r := by dsimp [r, R]; positivity
      have step (a : ℝ) (ha : ∀ x ∈ Set.Icc a (a+r), r ≤ |x-s|) :
          m (Set.Icc a (a+r)) ≤ ENNReal.ofReal ((1/8 : ℝ)^j * (16*(t/d)^3*A*(t+B))) := by
        refine (hlocal a r ((t/r)^4) hr.le (by positivity) ?_).trans ?_
        · intro x hx
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_left ht.le hr (by linarith [ha x hx])
        · exact ENNReal.ofReal_le_ofReal (scale_decay j hA hB ht hd)
      have p := step (s+r) (fun x hx => le_trans (by linarith [hx.1]) (le_abs_self (x-s)))
      have n := step (s-2*r) (fun x hx => le_trans (by linarith [hx.2]) (neg_le_abs (x-s)))
      let b := (1/8 : ℝ)^j * (16*(t/d)^3*A*(t+B))
      have hb : 0 ≤ b := by dsimp [b]; positivity
      calc
        _ ≤ m (pos d j) + m (neg d j) := lintegral_union_le ..
        _ ≤ ENNReal.ofReal b + ENNReal.ofReal b := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_add hb hb]; congr 1; dsimp [b,C]; ring
    have hser := (hasSum_geometric_of_lt_one (show 0 ≤ (1/8 : ℝ) by norm_num) (by norm_num)).mul_right C
    calc
      _ ≤ m (⋃ j : ℕ, pos d j ∪ neg d j) := lintegral_mono_set (hcover d hdp)
      _ ≤ ∑' j : ℕ, m (pos d j ∪ neg d j) := lintegral_iUnion_le ..
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1/8 : ℝ)^j*C) := tsum_le_tsum hpiece
      _ = ENNReal.ofReal ((1-(1/8 : ℝ))⁻¹*C) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) hC) hser.summable,
          hser.tsum_eq]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        norm_num
        nlinarith [show 0 ≤ (t/d)^3*A*(t+B) by positivity]
  let central := Set.Icc (s-t) (s-t + 2*t)
  have hcenter : m central ≤ ENNReal.ofReal (32*A*(t+B)) := by
    refine (hlocal (s-t) (2*t) 1 (by positivity) (by norm_num) ?_).trans ?_
    · intro x _
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith [abs_nonneg (x-s)]))
    · apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hA hB]
  have hline : m Set.univ ≤ ENNReal.ofReal (80*A*(t+B)) := by
    have hcov : Set.univ ⊆ central ∪ {x : ℝ | t < |x-s|} := by
      intro x _
      by_cases hxt : |x-s| ≤ t
      · left
        obtain ⟨hl,hr⟩ := abs_le.mp hxt
        exact ⟨by linarith, by linarith⟩
      · exact Or.inr (lt_of_not_ge hxt)
    have ht' := htail t (le_refl t)
    rw [div_self ht.ne'] at ht'
    calc
      _ ≤ m (central ∪ {x : ℝ | t < |x-s|}) := lintegral_mono_set hcov
      _ ≤ m central + m {x : ℝ | t < |x-s|} := lintegral_union_le ..
      _ ≤ ENNReal.ofReal (32*A*(t+B)) + ENNReal.ofReal (40*1^3*A*(t+B)) := by gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [show 0 ≤ A*(t+B) by positivity]
  have transfer (S : Set ℝ) (c : ℝ) (hc' : 0 ≤ c) (hmc : m S ≤ ENNReal.ofReal c) :
      (∫ x in S, G x) ≤ c := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgn) hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hc' hmc
  simp_rw [weight_fraction ht]
  constructor
  · simpa [G] using transfer Set.univ _ (by positivity) hline
  · intro d hd
    have hdp := ht.trans_le hd
    apply (transfer _ _ (by positivity) (htail d hd)).trans
    nlinarith [show 0 ≤ (t/d)^3*A*(t+B) by positivity]

end K113Weight

namespace K113

private noncomputable def polynomial (S : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ u ∈ S, a u * (u : ℂ) ^ (Complex.I * (x : ℂ))

private lemma continuousPolynomial (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (a : ℕ → ℂ) :
    Continuous (polynomial S a) := by
  apply continuous_finsetSum
  intro u hu
  have hz : (u : ℂ) ≠ 0 := by exact_mod_cast (hS u hu).ne'
  apply continuous_const.mul
  exact (continuous_const.mul Complex.continuous_ofReal).const_cpow (.inl hz)

private lemma polynomialNorm (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (a : ℕ → ℂ) (x : ℝ) :
    ‖polynomial S a x‖ ≤ ∑ u ∈ S, ‖a u‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hS u hu)]
  simp [Complex.mul_re]

private lemma integrableWeightedPolynomial (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u)
    (a : ℕ → ℂ) (t s : ℝ) (ht : 0 < t) :
    Integrable fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ)) * ‖polynomial S a x‖ ^ 2 := by
  have h₀ := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 4) (by norm_num)
  have hw : Integrable (fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ))) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos ht] using
      (h₀.comp_div ht.ne').comp_sub_right s
  apply hw.mul_bdd ((continuousPolynomial S hS a).norm.pow 2).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖‖polynomial S a x‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (polynomialNorm S hS a x) 2

private lemma averageBound {q : ℕ} [NeZero q] (U : ℝ) (hU : 1 ≤ U) (c : ℕ → ℂ)
    (a l : ℝ) (hl : 0 ≤ l) :
    (∫ x in Set.Icc a (a + l), ∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial (Finset.Icc 1 (Nat.floor U)) (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) ≤
    16 * ((Nat.totient q : ℝ) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) *
      (l + U / (q : ℝ)) := by
  classical
  let I := Finset.Icc 1 (Nat.floor U)
  let S := fun r : (ZMod q)ˣ => I.filter (fun u : ℕ => (u : ZMod q) = ↑r)
  let R := fun (r : (ZMod q)ˣ) (x : ℝ) => ‖polynomial (S r) c x‖ ^ 2
  have hR (r : (ZMod q)ˣ) : Continuous (R r) :=
    (continuousPolynomial (S r) (fun u hu => (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1) c).norm.pow 2
  have horth (x : ℝ) : (∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial I (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, R r x := by
    have hswap (ψ : DirichletCharacter ℂ q) (u : ℕ) :
        c u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (x : ℂ)) =
        c u * (u : ℂ) ^ (Complex.I * (x : ℂ)) * ψ (u : ZMod q) := mul_right_comm ..
    simpa only [polynomial, hswap, R, S] using
      K113Orth.charOrth (q := q) I (fun u => c u * (u : ℂ) ^ (Complex.I * (x : ℂ)))
  change (∫ x in Set.Icc a (a+l), ∑ ψ : DirichletCharacter ℂ q,
      ‖polynomial I (fun u => c u * ψ (u : ZMod q)) x‖ ^ 2) ≤ _
  simp_rw [horth]
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => (hR r).integrableOn_Icc)]
  have hδ : 0 ≤ U / (q : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hE : 0 ≤ ∑ u ∈ I, ‖c u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ,
          (l + 12 * (U / (q : ℝ))) * ∑ u ∈ S r, ‖c u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => K113Finite.residueBound r a l U hl hU c))
        (Nat.cast_nonneg _)
    _ = (Nat.totient q : ℝ) * ((l + 12 * (U / (q : ℝ))) *
          ∑ r : (ZMod q)ˣ, ∑ u ∈ S r, ‖c u‖ ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ (Nat.totient q : ℝ) * (16 * (l + U / (q : ℝ)) * ∑ u ∈ I, ‖c u‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (K113Orth.energyPartition (q := q) I c) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hE)
    _ = _ := by ring

end K113

open K113 in
theorem hybrid : (∀ (q : ℕ) [NeZero q], ∀ (T₀ T U : ℝ), 0 ≤ T → 1 ≤ U → ∀ c : ℕ → ℂ,
  let P := fun (ψ : DirichletCharacter ℂ q) (τ : ℝ) => ∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ));
  (∑ ψ : DirichletCharacter ℂ q, ∫ τ in Set.Icc T₀ (T₀ + T), ‖P ψ τ‖ ^ 2 ≤
    16 * (Nat.totient q : ℝ) * (T + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
  (∀ T₂ σ₀ : ℝ, 0 < T₂ →
    (∑ ψ : DirichletCharacter ℂ q, ∫ τ : ℝ, (1 + |τ - σ₀| / T₂) ^ (-(4 : ℝ)) * ‖P ψ τ‖ ^ 2 ≤
      80 * (Nat.totient q : ℝ) * (T₂ + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
    (∀ D : ℝ, T₂ ≤ D →
      (∑ ψ : DirichletCharacter ℂ q, ∫ τ in {τ : ℝ | D < |τ - σ₀|}, (1 + |τ - σ₀| / T₂) ^ (-(4 : ℝ)) * ‖P ψ τ‖ ^ 2 ≤
        304 * (T₂ / D) ^ 3 * (Nat.totient q : ℝ) * (T₂ + U / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2)))) := by
  classical
  intro q _ T₀ T U hT hU c
  let I := Finset.Icc 1 (Nat.floor U)
  let P (ψ : DirichletCharacter ℂ q) := polynomial I (fun u => c u * ψ (u : ZMod q))
  let F := fun x : ℝ => ∑ ψ : DirichletCharacter ℂ q, ‖P ψ x‖ ^ 2
  let A := (Nat.totient q : ℝ) * ∑ u ∈ I, ‖c u‖ ^ 2
  let B := U / (q : ℝ)
  have hI (u : ℕ) (hu : u ∈ I) : 0 < u := (Finset.mem_Icc.mp hu).1
  have hP (ψ : DirichletCharacter ℂ q) : Continuous (P ψ) :=
    continuousPolynomial I hI _
  have hF : Continuous F := continuous_finsetSum _ fun ψ _ => (hP ψ).norm.pow 2
  have hpos (x : ℝ) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hmean (a l : ℝ) (hl : 0 ≤ l) : (∫ x in Set.Icc a (a+l), F x) ≤ 16*A*(l+B) :=
    averageBound U hU c a l hl
  constructor
  · change (∑ ψ, ∫ x in Set.Icc T₀ (T₀+T), ‖P ψ x‖ ^ 2) ≤ _
    have hi (ψ : DirichletCharacter ℂ q) :
        IntegrableOn (fun x => ‖P ψ x‖ ^ 2) (Set.Icc T₀ (T₀+T)) :=
      ((hP ψ).norm.pow 2).integrableOn_Icc
    rw [← integral_finsetSum Finset.univ (fun ψ _ => hi ψ)]
    exact (hmean T₀ T hT).trans_eq (by dsimp [A, B, I]; ring)
  · intro t s ht
    let W := fun x : ℝ => (1 + |x-s| / t) ^ (-(4:ℝ))
    have hi (ψ : DirichletCharacter ℂ q) : Integrable (fun x => W x * ‖P ψ x‖ ^ 2) :=
      integrableWeightedPolynomial I hI _ t s ht
    have hsum (x : ℝ) : (∑ ψ, W x * ‖P ψ x‖ ^ 2) = W x * F x := (Finset.mul_sum ..).symm
    obtain ⟨hfull, htail⟩ := K113Weight.weighted F hF hpos A B hA hB hmean t s ht
    constructor
    · change (∑ ψ, ∫ x : ℝ, W x * ‖P ψ x‖ ^ 2) ≤ _
      rw [← integral_finsetSum Finset.univ (fun ψ _ => hi ψ)]
      simp_rw [hsum]
      exact hfull.trans_eq (by dsimp [A, B, I]; ring)
    · intro d hd
      change (∑ ψ, ∫ x in {x : ℝ | d < |x-s|}, W x * ‖P ψ x‖ ^ 2) ≤ _
      rw [← integral_finsetSum Finset.univ (fun ψ _ => (hi ψ).integrableOn)]
      simp_rw [hsum]
      exact (htail d hd).trans_eq (by dsimp [A, B, I]; ring)
end OSeven

namespace OSeven
open Filter Finset MeasureTheory GoldbachMertensSum
noncomputable section

def band (n b : ℕ) := (Ioc (n^16) (n^b)).filter Nat.Prime
def mass (s : Finset ℕ) := ∑ p ∈ s, 1/(p:ℝ)

lemma prime_mass (R : ℝ) : ∃ b : ℕ, 16 ≤ b ∧ ∀ᶠ n : ℕ in atTop,
    1 ≤ mass (band n b) ∧ 4*R ≤ mass (band n b) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (16:ℕ)).and
    (hl.eventually_ge_atTop (Real.log 16 + 10 + 8*|R|))).exists
  refine ⟨b,hb,?_⟩
  have hθ : ∀ᶠ t : ℝ in atTop, t/2 ≤ theta t ∧ theta t ≤ 2*t := by
    filter_upwards [Chebyshev.tendsto_theta_div_atTop.eventually
      (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)),
      eventually_gt_atTop (0:ℝ)] with t ht ht0
    have he : theta t = Chebyshev.theta t := by
      rw [theta, Chebyshev.theta, show Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ by ext p; simp; omega]
    rw [he]
    exact ⟨by linarith [(lt_div_iff₀ ht0).mp ht.1], ((div_lt_iff₀ ht0).mp ht.2).le⟩
  obtain ⟨a,ha⟩ := eventually_atTop.1 hθ
  filter_upwards [hl.eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop a,
    eventually_ge_atTop (2:ℕ)] with n hnlog hn hn2
  let x := (n:ℝ)^16
  let y := (n:ℝ)^b
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hnx : (n:ℝ) ≤ x := le_self_pow₀ (by linarith) (by decide)
  have hx : 2 ≤ x := hn'.trans hnx
  have hxy : x ≤ y := pow_le_pow_right₀ (by linarith) hb
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxl : 1 ≤ Real.log x := hnlog.trans (Real.log_le_log (by linarith) hnx)
  have hyl : 1 ≤ Real.log y := hxl.trans (Real.log_le_log hx0 hxy)
  have hI : (∫ t in x..y, t*g t)/2 ≤ ∫ t in x..y, theta t*g t := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on hxy
      ((GoldbachMertensSmooth.baseline_integrable hx hxy).div_const 2)
      (theta_mul_g_integrable hx hxy)
    intro t ht
    have hg : 0 ≤ g t := by
      have hlt := Real.log_nonneg (show 1 ≤ t by linarith [ht.1])
      unfold g
      positivity
    change t*g t / 2 ≤ theta t * g t
    linarith [mul_le_mul_of_nonneg_right (ha t (hn.trans (hnx.trans ht.1))).1 hg]
  have hs := GoldbachMertensSmooth.baseline hx hxy
  change y*w y - x*w x + (∫ t in x..y, t*g t) = _ at hs
  have hsm : Real.log (Real.log y) - Real.log (Real.log x) = Real.log b - Real.log 16 := by
    have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    dsimp [x,y]
    rw [Real.log_pow, Real.log_pow, Real.log_mul hb0.ne' (by linarith),
      Real.log_mul (by norm_num) (by linarith)]
    push_cast
    ring
  rw [hsm] at hs
  have hw (t : ℝ) (ht : 0 < t) (hlg : 1 ≤ Real.log t) : 0 ≤ w t ∧ t*w t ≤ 1 := by
    have hpos : 0 < Real.log t := by linarith
    unfold w
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hwx := hw x hx0 hxl
  have hwy := hw y hy0 hyl
  have ht := mul_le_mul_of_nonneg_right (ha x (hn.trans hnx)).2 hwx.1
  have hp := mul_nonneg (show 0 ≤ theta y by
    linarith [(ha y (hn.trans (hnx.trans hxy))).1]) hwy.1
  have hm : mass (band n b) = theta y*w y - theta x*w x + ∫ t in x..y, theta t*g t := by
    rw [← abel_reciprocal_sum hx hxy]
    simp only [mass, band, x, y, ← Nat.cast_pow, Nat.floor_natCast]
  rw [hm]
  constructor <;> linarith [hwx.2,hwy.2,mul_nonneg hx0.le hwx.1,le_abs_self R,abs_nonneg R]
end
end OSeven

namespace OSeven
open Filter Finset MeasureTheory
noncomputable section

def rot (v : ℝ) := Complex.exp (Complex.I * (v:ℂ))
lemma norm_rot (v : ℝ) : ‖rot v‖ = 1 := Complex.norm_exp_I_mul_ofReal v
lemma rot_add (v w : ℝ) : rot (v+w) = rot v * rot w := by
  simp [rot, mul_add, Complex.exp_add]
lemma rot_sub (v w : ℝ) : ‖rot v - rot w‖ ≤ |v-w| := by
  have h := rot_add (v-w) w
  rw [sub_add_cancel] at h
  rw [h, ← sub_one_mul, norm_mul, norm_rot, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def wave (s : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) :=
  ∑ p ∈ s, (1 / (p:ℂ)) * χ p * rot (v * Real.log p)

def energy (s : Finset ℕ) (r : ℕ) (v : ℝ) :=
  ∑ χ : DirichletCharacter ℂ (r+1), ‖wave s χ v‖^2

lemma contE (s : Finset ℕ) (r : ℕ) : Continuous (energy s r) := by
  unfold energy wave rot
  apply continuous_finsetSum
  intro χ _
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro p _
  fun_prop

lemma meanE (n b r : ℕ) (hn : 1 ≤ (n:ℝ)) (hr : r < n^2) (d : ℝ) :
    (∫ v in Set.Icc d (d+(n:ℝ)^b), energy (band n b) r v) ≤
      32 * (n:ℝ)^2 * (n:ℝ)^b * (mass (band n b) / (n:ℝ)^16) := by
  let s := band n b
  let T := (n:ℝ)^b
  let c := fun p : ℕ => if p ∈ s then 1 / (p:ℂ) else 0
  let J := Icc 1 ⌊T⌋₊
  have hT : 1 ≤ T := one_le_pow₀ hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ∈ J := by
    obtain ⟨hh,hp'⟩ := mem_filter.mp hp
    refine ⟨hp'.pos, mem_Icc.mpr ⟨hp'.pos,Nat.le_floor ?_⟩⟩
    dsimp [T]
    exact_mod_cast (mem_Ioc.mp hh).2
  have hsum {E : Type} [AddCommMonoid E] (f : ℕ → E) (hf : ∀ p, p ∉ s → f p = 0) :
      ∑ p ∈ J, f p = ∑ p ∈ s, f p :=
    (sum_subset (show s ⊆ J from fun p hp => (hs p hp).2) (fun p _ hp => hf p hp)).symm
  have hsq : ∑ p ∈ J, ‖c p‖^2 ≤ mass s / (n:ℝ)^16 := by
    rw [hsum _ (by intro p hp; simp [c,hp]), mass, sum_div]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).1
    have hnp : (n:ℝ)^16 ≤ p := by
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    simp only [c, ite_eq_left hp, norm_div, norm_one, Complex.norm_natCast, sq]
    rw [← mul_one_div (1/(p:ℝ)) ((n:ℝ)^16)]
    gcongr
  have he (χ : DirichletCharacter ℂ (r+1)) (v : ℝ) :
      (∑ p ∈ J, c p * χ p * (p:ℂ) ^ (Complex.I * (v:ℂ))) = wave s χ v := by
    rw [hsum _ (by intro p hp; simp [c,hp])]
    apply sum_congr rfl
    intro p hp
    have hp0 := (hs p hp).1
    have hz : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    simp only [c, ite_eq_left hp, Complex.cpow_def_of_ne_zero hz, rot, Complex.ofReal_mul]
    rw [← Complex.ofReal_natCast p, ← Complex.ofReal_log (by positivity)]
    ring_nf
  have h := (hybrid (r+1) d T T (by linarith) hT c).1
  dsimp only at h
  change (∑ χ : DirichletCharacter ℂ (r+1), ∫ v in Set.Icc d (d+T),
    ‖∑ p ∈ J, c p * χ p * (p:ℂ) ^ (Complex.I * (v:ℂ))‖^2) ≤ _ at h
  simp_rw [he] at h
  have hc (χ : DirichletCharacter ℂ (r+1)) :
      Continuous (fun v => ‖wave s χ v‖^2) := by
    unfold wave rot
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro p _
    fun_prop
  rw [← integral_finsetSum univ (fun χ _ => (hc χ).integrableOn_Icc)] at h
  have hq : (↑(r+1).totient:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.totient_le (r+1)).trans hr
  have hdiv : T / (↑(r+1 : ℕ):ℝ) ≤ T := div_le_self (by linarith) (by simp)
  apply h.trans
  calc
    _ ≤ 16 * (n:ℝ)^2 * (T+T) * (mass s / (n:ℝ)^16) := by gcongr
    _ = _ := by dsimp [s,T]; ring
end
end OSeven

namespace OSeven
open Filter Finset MeasureTheory
noncomputable section
lemma avg_sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ) (T H : ℝ)
    (hc : ∀ i, Continuous (F i))
    (hb : ∀ i ∈ s, (∫ x in Set.Icc 0 T, F i x) ≤ H) :
    (∫ x in Set.Icc 0 T, ∑ i ∈ s, F i x) ≤ s.card * H := by
  rw [integral_finsetSum s (fun i _ => (hc i).integrableOn_Icc)]
  exact (sum_le_sum hb).trans_eq (by simp)

set_option maxHeartbeats 1200000 in
lemma grid (n b : ℕ) (hn : 1000 ≤ (n:ℝ)) (hm : 1 ≤ mass (band n b))
    (d : ℕ → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (n:ℝ)^b ∧ ∀ l < n^6, ∀ q : ℕ, 1 ≤ q → q ≤ n^2 →
      ∀ χ : DirichletCharacter ℂ q, ‖wave (band n b) χ (t+d l)‖ ≤ mass (band n b)/4 := by
  let s := band n b
  let T := (n:ℝ)^b
  let W := mass s
  let H := 32 * (n:ℝ)^2 * T * (W / (n:ℝ)^16)
  let F := fun l : ℕ => fun r : ℕ => fun t : ℝ => energy s r (t+d l)
  let G := fun l : ℕ => fun t : ℝ => ∑ r ∈ range (n^2), F l r t
  let U := fun t : ℝ => ∑ l ∈ range (n^6), G l t
  have hn0 : 0 < (n:ℝ) := by linarith
  have ht : 0 < T := by unfold T; positivity
  have hw : 1 ≤ W := hm
  have hw0 : 0 < W := by linarith
  have cf (l r : ℕ) : Continuous (F l r) := (contE s r).comp (continuous_id'.add continuous_const)
  have cg (l : ℕ) : Continuous (G l) := continuous_finsetSum _ fun r _ => cf l r
  have cu : Continuous U := continuous_finsetSum _ fun l _ => cg l
  have ef (l r : ℕ) (hr : r ∈ range (n^2)) : (∫ t in Set.Icc 0 T, F l r t) ≤ H := by
    have h := meanE n b r (by linarith) (mem_range.mp hr) (d l)
    change (∫ t in Set.Icc (d l) (d l + T), energy s r t) ≤ H at h
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : d l ≤ d l+T)] at h
    unfold F
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_add_right, zero_add, add_comm T]
    exact h
  have eg (l : ℕ) : (∫ t in Set.Icc 0 T, G l t) ≤ (n:ℝ)^2 * H := by
    simpa only [card_range,Nat.cast_pow] using avg_sum (range (n^2)) (F l) T H (cf l) (ef l)
  have eu : (∫ t in Set.Icc 0 T, U t) ≤ (n:ℝ)^6 * ((n:ℝ)^2 * H) := by
    have e := avg_sum (range (n^6)) G T ((n:ℝ)^2 * H) cg (fun l _ => eg l)
    rw [card_range, Nat.cast_pow] at e
    exact e
  have small : (n:ℝ)^6 * ((n:ℝ)^2 * H) < T * (W/4)^2 := by
    unfold H
    have hn6 : 512 < (n:ℝ)^6 := by
      exact lt_of_lt_of_le (by linarith : (512:ℝ) < n) (le_self_pow₀ (by linarith) (by decide))
    have h6 := hn6.trans_le (le_mul_of_one_le_right (by positivity) hw)
    field_simp
    nlinarith
  obtain ⟨t,ht',hu⟩ : ∃ t ∈ Set.Icc 0 T, U t < (W/4)^2 := by
    by_contra! h
    have hi := setIntegral_mono_on (μ := volume) (f := fun _ => (W/4)^2) (g := U)
      (integrableOn_const (by simp)) cu.integrableOn_Icc measurableSet_Icc h
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left ht.le,smul_eq_mul] at hi
    exact small.not_ge (hi.trans eu)
  refine ⟨t,ht'.1,ht'.2,?_⟩
  intro l hl q hq hq' χ
  cases q with
  | zero => omega
  | succ r =>
    have fn (l r : ℕ) : 0 ≤ F l r t := sum_nonneg fun _ _ => sq_nonneg _
    have gn (l : ℕ) : 0 ≤ G l t := sum_nonneg fun r _ => fn l r
    have h1 : G l t ≤ U t := single_le_sum (fun i _ => gn i) (mem_range.mpr hl)
    have h2 : F l r t ≤ G l t := single_le_sum (fun i _ => fn l i) (mem_range.mpr hq')
    have h3 : ‖wave s χ (t+d l)‖^2 ≤ F l r t :=
      single_le_sum (f := fun ψ : DirichletCharacter ℂ (r+1) => ‖wave s ψ (t+d l)‖^2) (fun _ _ => sq_nonneg _) (mem_univ χ)
    exact le_of_sq_le_sq (h3.trans (h2.trans (h1.trans hu.le))) (by change 0 ≤ W/4; positivity)
end
end OSeven

namespace OSeven
open Filter Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

lemma wave_close (s : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (x y : ℝ)
    (h : ∀ p ∈ s, |x-y| * Real.log p ≤ 1/4) :
    ‖wave s χ x - wave s χ y‖ ≤ mass s / 4 := by
  rw [wave,wave, ← sum_sub_distrib, mass, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [← mul_sub, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 := rot_sub (x * Real.log p) (y * Real.log p)
  rw [← sub_mul, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)] at h1
  calc
    _ ≤ (1 / (p:ℝ)) * 1 * (1/4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one _) (by positivity))
        (h1.trans (h p hp)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma uniform_wave (n b : ℕ) (hn : 1000 ≤ (n:ℝ)) (hm : 1 ≤ mass (band n b))
    (hb : (b:ℝ) ≤ n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (n:ℝ)^b ∧ ∀ u : ℝ, |u| ≤ (n:ℝ)^2 →
    ∀ q : ℕ, 1 ≤ q → q ≤ n^2 → ∀ χ : DirichletCharacter ℂ q,
      ‖wave (band n b) χ (t+u)‖ ≤ mass (band n b)/2 := by
  let x := (n:ℝ)
  have hx : 1000 ≤ x := hn
  have hx0 : 0 < x := by linarith
  let d := fun l : ℕ => (l:ℝ)/x^3 - x^2
  obtain ⟨t,ht,ht',hg⟩ := grid n b hn hm d
  refine ⟨t,ht,ht',?_⟩
  intro u hu q hq hq' χ
  obtain ⟨hu1,hu2⟩ := abs_le.mp (show |u| ≤ x^2 from hu)
  let l := ⌊(u+x^2)*x^3⌋₊
  have hl : (l:ℝ) ≤ (u+x^2)*x^3 := Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  have hl' : (u+x^2)*x^3 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl6 : l < n^6 := by
    have : (l:ℝ) < x^6 := calc
      _ ≤ (x^2+x^2)*x^3 := hl.trans (by gcongr)
      _ = 2*x^5 := by ring
      _ < x*x^5 := by gcongr; linarith
      _ = _ := by ring
    dsimp [x] at this
    exact_mod_cast this
  have hd : |t+u-(t+d l)| ≤ 1/x^3 := by
    unfold d
    have h1 : (l:ℝ)/x^3 ≤ u+x^2 := (div_le_iff₀ (by positivity)).mpr hl
    rw [abs_of_nonneg (by linarith)]
    have h2 : u+x^2 < ((l:ℝ)+1)/x^3 := (lt_div_iff₀ (by positivity)).mpr hl'
    rw [add_div] at h2
    linarith
  have hc := wave_close (band n b) χ (t+u) (t+d l) (by
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hpb : (p:ℝ) ≤ x^b := by
      dsimp [x]
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hlg := Real.log_le_log hp0 hpb
    rw [Real.log_pow] at hlg
    have hlog : Real.log p ≤ x^2 := hlg.trans (by
      rw [sq]
      exact mul_le_mul hb (by linarith [Real.log_le_sub_one_of_pos hx0])
        (Real.log_natCast_nonneg _) hx0.le)
    calc
      _ ≤ (1/x^3)*x^2 := mul_le_mul hd hlog (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ 1/4 := by field_simp; linarith)
  linarith [hg l hl6 q hq hq' χ,
    norm_le_norm_sub_add (wave (band n b) χ (t+u)) (wave (band n b) χ (t+d l))]

def twist (t : ℝ) (n : ℕ) := rot (-(t * Real.log n))
lemma twist_mul (t : ℝ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    twist t (a*b) = twist t a * twist t b := by
  unfold twist
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add,neg_add,rot_add]

lemma identity {q : ℕ} (χ : DirichletCharacter ℂ q) (t u : ℝ) (p : ℕ) :
    (twist t p * star (χ p) * Complex.exp (-Complex.I * u * Real.log p)).re =
      (χ p * rot ((t+u)*Real.log p)).re := by
  rw [← Complex.conj_re (χ p * _), map_mul, rot, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, twist, rot,
    mul_comm _ (conj _),mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

lemma lower {q : ℕ} (χ : DirichletCharacter ℂ q) (t u : ℝ) (s J : Finset ℕ)
    (hs : s ⊆ J) (h : ‖wave s χ (t+u)‖ ≤ mass s/2) :
    mass s/2 ≤ ∑ p ∈ J,
      (1 - (twist t p * star (χ p) * Complex.exp (-Complex.I * u * Real.log p)).re) / (p:ℝ) := by
  simp_rw [identity]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by
    intro p _ _
    apply div_nonneg _ (by positivity)
    refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul,norm_rot,mul_one]
    exact χ.norm_le_one _))
  have he : (∑ p ∈ s, (1 - (χ p * rot ((t+u)*Real.log p)).re) / (p:ℝ)) =
      mass s - (wave s χ (t+u)).re := by
    rw [mass,wave,Complex.re_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.re_ofReal_mul]
    ring
  rw [he]
  linarith [(wave s χ (t+u)).re_le_norm]
end
end OSeven

namespace OSeven
open Finset
noncomputable section
def wt (P : Polynomial ℤ) := ∑ k ∈ range (P.natDegree+1), (P.coeff k).natAbs
lemma pbound {C M D y : ℕ} {P : Polynomial ℤ} (hP : P.natDegree ≤ D) (hc : wt P ≤ C)
    (hy : y ≤ M) (hm : 1 ≤ M) : (P.eval (y:ℤ)).natAbs ≤ C*M^D := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))
  rw [wt, sum_mul]
  apply sum_le_sum
  intro k hk
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hy k).trans
    (Nat.pow_le_pow_right hm ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hP)))

lemma near {a b N T : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < N)
    (hc : N ≤ 4*a) (hd : 16*T*((b:ℤ)-a).natAbs ≤ N) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) :
    |t * Real.log a - t * Real.log b| ≤ 1/2 := by
  have a0 : (0:ℝ) < a := by positivity
  have b0 : (0:ℝ) < b := by positivity
  have hN : (0:ℝ) < N := by positivity
  have hA : (N:ℝ) ≤ 4*a := by exact_mod_cast hc
  have hΔ : 16 * (T:ℝ) * |(b:ℝ)-a| ≤ N := by
    have h : (16:ℤ)*T*|(b:ℤ)-a| ≤ N := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact_mod_cast h
  by_cases h0 : T = 0
  · subst T
    have : t = 0 := le_antisymm (by simpa using ht') ht
    simp [this]
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hΔ' : 16 * |(b:ℝ)-a| ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg ((b:ℝ)-a))]
  have hB : (N:ℝ) ≤ 8*b := by linarith [neg_le_abs ((b:ℝ)-a)]
  have upper (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hY : (N:ℝ) ≤ 8*y)
      (hxy : x-y ≤ |(b:ℝ)-a|) : t * Real.log x - t * Real.log y ≤ 1/2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne', div_sub_one hy.ne'] at hlog
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left hlog ht).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hy]
    have h1 := mul_le_mul hxy ht' ht (abs_nonneg _)
    nlinarith
  exact abs_sub_le_iff.mpr ⟨upper _ _ a0 b0 hB (by linarith [neg_le_abs ((b:ℝ)-a)]),
    upper _ _ b0 a0 (by linarith) (le_abs_self _)⟩

lemma root_box {M D : ℕ} (hd : 0 < D) :
    ⌊((↑(M^D:ℕ)):ℝ)^(1/(D:ℝ))⌋₊ = M := by
  have hD : (D:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel hD,
    Real.rpow_one, Nat.floor_natCast]
end
end OSeven

namespace OSeven
open Finset
noncomputable section

variable {k : ℕ} {i j : Fin (k+1)}

def slot (i j : Fin (k+1)) (N : ℕ) (t : ℝ) (l : Fin (k+1)) (a : ℕ) :=
  (if l = i then (if N ≤ 4*a then rot (t * Real.log a) else 0) else 1) *
    (if l = j then twist t a else 1)

lemma slot_j (hij : i ≠ j) (N : ℕ) (t : ℝ) : slot i j N t j = twist t := by
  ext1
  simp [slot,Ne.symm hij]

lemma slot_norm (i j : Fin (k+1)) (N : ℕ) (t : ℝ) (l : Fin (k+1)) (a : ℕ) :
    ‖slot i j N t l a‖ ≤ 1 := by
  unfold slot twist
  split_ifs <;> simp [norm_rot]

def val (P : Fin (k+1) → Polynomial ℤ) (z : ℕ × ℕ) (l : Fin (k+1)) :=
  (z.1 : ℤ) + (P l).eval (z.2:ℤ)

def term (P : Fin (k+1) → Polynomial ℤ) (i j : Fin (k+1)) (N : ℕ) (t : ℝ) (z : ℕ × ℕ) :=
  ∏ l, slot i j N t l (val P z l).toNat

lemma term_bound {P : Fin (k+1) → Polynomial ℤ} {M D T C N : ℕ}
    (hd : (P j - P i).natDegree < D) (hw : wt (P j - P i) ≤ C)
    (hM : 16*T*C ≤ M) (hm : 1 ≤ M) (hN : N = M^D)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) {z : ℕ × ℕ}
    (hy : z.2 ≤ M) (hv : ∀ l, 0 < val P z l) :
    (if N ≤ 4*(val P z i).toNat then (1:ℝ)/2 else 0) ≤ (term P i j N t z).re := by
  have hN0 : 0 < N := hN.symm ▸ pow_pos hm D
  have ha : 0 < (val P z i).toNat := by have := hv i; omega
  have hb : 0 < (val P z j).toNat := by have := hv j; omega
  have hdiff : (↑(val P z j).toNat:ℤ) - (val P z i).toNat =
      (P j - P i).eval (z.2:ℤ) := by
    rw [Int.toNat_of_nonneg (hv j).le, Int.toNat_of_nonneg (hv i).le, Polynomial.eval_sub]
    unfold val
    ring
  have hΔ : 16*T*((↑(val P z j).toNat:ℤ) - (val P z i).toNat).natAbs ≤ N := by
    rw [hdiff]
    calc
      _ ≤ 16*T*(C*M^(D-1)) :=
        Nat.mul_le_mul_left _ (pbound (by omega) hw hy hm)
      _ = 16*T*C*M^(D-1) := by ring
      _ ≤ M*M^(D-1) := Nat.mul_le_mul_right _ hM
      _ = N := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D), hN]
  unfold term slot
  rw [prod_mul_distrib,prod_ite_eq',prod_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  split
  · rename_i hc
    rw [twist, ← rot_add, ← sub_eq_add_neg]
    have h := rot_sub (t * Real.log (val P z i).toNat - t * Real.log (val P z j).toNat) 0
    rw [sub_zero, show rot 0 = 1 by simp [rot]] at h
    have hp := h.trans (near ha hb hN0 hc hΔ t ht ht')
    have hr := (Complex.re_le_norm (1 - rot (t * Real.log (val P z i).toNat -
      t * Real.log (val P z j).toNat)))
    rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at hr
    linarith
  · simp

set_option maxHeartbeats 1000000 in
lemma corr {P : Fin (k+1) → Polynomial ℤ} {D T C L : ℕ}
    (hd : (P j - P i).natDegree < D) (hw : wt (P j - P i) ≤ C)
    (hD : ∀ l, (P l).natDegree ≤ D) (hw' : ∀ l, wt (P l) ≤ C)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (htl : T ≤ L)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) :
    let M := 16*C*L
    let N := M^D
    let S := Icc 1 N ×ˢ Icc 1 M
    let V := S.filter (fun z => ∀ l, 0 < val P z l)
    S.card * (1/(64*(C:ℝ))) ≤ ‖∑ z ∈ V, term P i j N t z‖ := by
  classical
  intro M N S V
  have hd0 : D ≠ 0 := by omega
  have hm : 1 ≤ M := by change 0 < 16*C*L; positivity
  have hLM : L ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hM : 16*T*C ≤ M := by
    change 16*T*C ≤ 16*C*L
    rw [mul_right_comm]
    gcongr
  let W := Ioc (N/2) N ×ˢ Icc 1 L
  have good (z : ℕ × ℕ) (hz : z ∈ W) :
      z ∈ V ∧ N ≤ 4*(val P z i).toNat := by
    obtain ⟨hz1,hz2⟩ := mem_product.mp hz
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hz1
    obtain ⟨hy,hy'⟩ := mem_Icc.mp hz2
    have hzS : z ∈ S := mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hn'⟩,
      mem_Icc.mpr ⟨hy,hy'.trans hLM⟩⟩
    have hzv (l : Fin (k+1)) : (N:ℤ) ≤ 4 * val P z l ∧ 0 < val P z l := by
      have h0 := pbound (hD l) (hw' l) hy' hl
      have h1 : 16 * (P l |>.eval (z.2:ℤ)).natAbs ≤ N := calc
        _ ≤ 16*(C*L^D) := Nat.mul_le_mul_left _ h0
        _ = (16*C)*L^D := by ring
        _ ≤ (16*C)^D*L^D := Nat.mul_le_mul_right _ (Nat.le_self_pow hd0 _)
        _ = N := (mul_pow _ _ _).symm
      unfold val
      omega
    refine ⟨mem_filter.mpr ⟨hzS,fun l => (hzv l).2⟩,?_⟩
    have h := (hzv i).1
    omega
  have pos (z : ℕ × ℕ) (hz : z ∈ V) := term_bound hd hw hM hm (show N = M^D from rfl)
    ht ht' (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).2 (mem_filter.mp hz).2
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ ≤ (W.card:ℝ)*(1/2) := by
      have hhalf : N ≤ 2*(N-N/2) := by omega
      have hhalf' : (N:ℝ) ≤ 2*(↑(N-N/2:ℕ):ℝ) := by exact_mod_cast hhalf
      change ((↑((Icc 1 N ×ˢ Icc 1 M).card)):ℝ)*_ ≤ _
      simp only [W,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.card_Ioc,Nat.cast_mul]
      have hc' : (0:ℝ) < C := by positivity
      dsimp [M]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hhalf' (Nat.cast_nonneg (α := ℝ) L)]
    _ = ∑ _z ∈ W, (1:ℝ)/2 := by simp
    _ ≤ ∑ z ∈ W, (term P i j N t z).re := by
      apply sum_le_sum
      intro z hz
      have h := pos z (good z hz).1
      rwa [ite_eq_left (good z hz).2] at h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => (good z hz).1) (by
      intro z hz _
      exact le_trans (by split <;> norm_num) (pos z hz))
end
end OSeven

namespace OSeven
open Finset

lemma scale (K C D b n : ℕ) (hK : 16 ≤ K) (hc : 1 ≤ C) (hd : 0 < D)
    (hn : 1000 ≤ (n:ℝ)) (hnK : Real.log K ≤ n) (hnC : Real.log (16*(C:ℝ)) ≤ n)
    (hnD : 4+2*(D:ℝ)*((b:ℝ)+2) ≤ n) :
    let L := n^(b+1)
    let M := 16*C*L
    let N := M^D
    let X := ((K*N:ℕ):ℝ)
    n ≤ N ∧ (n:ℝ)^b ≤ X/2 ∧ 0 ≤ Real.log X ∧ Real.log X ≤ (n:ℝ)^2 ∧
      1 ≤ Real.log (2*X^2) ∧ Real.log (2*X^2) ≤ (n:ℝ)^2 := by
  intro L M N X
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have hLM : L ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hMN : M ≤ N := Nat.le_self_pow hd.ne' _
  have hnN := (Nat.le_self_pow (Nat.succ_ne_zero b) n).trans (hLM.trans hMN)
  have hN : 1 ≤ N := hn1.trans hnN
  have hK0 : 0 < K := by omega
  have hX : (16:ℝ) ≤ X := by
    unfold X
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_right K hN)
  have hX0 : 0 < X := by linarith
  have hX1 : 2 ≤ X := by linarith
  have hX2 : 1 ≤ Real.log (2*X^2) := by
    have h := Real.log_le_log (show (0:ℝ)<2 by norm_num) hX1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hn0 : (0:ℝ) < n := by linarith
  have hlog : Real.log X ≤ (n:ℝ) + D*((b:ℝ)+2)*n := by
    dsimp [X,N,M,L]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    rw [mul_assoc (D:ℝ)]
    apply add_le_add hnK
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.log_le_sub_one_of_pos hn0]
  have hend : Real.log (2*X^2) ≤ (n:ℝ)^2 := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hnD hn0.le,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨hnN,?_, Real.log_nonneg (by linarith),?_, hX2,hend⟩
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    have hT : n^b ≤ N := (Nat.pow_le_pow_right hn1 (Nat.le_succ b)).trans (hLM.trans hMN)
    unfold X
    exact_mod_cast Nat.mul_le_mul (show 2 ≤ K by omega) hT
  · nlinarith [mul_le_mul_of_nonneg_right hnD hn0.le]
end OSeven

open OSeven Filter in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Ogp07Obstruction : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    ∀ j, (∃ i, i ≠ j ∧ (P j-P i).natDegree < D) →
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, ∀ A : ℕ, ∃ N : ℕ, A ≤ N ∧ 16 ≤ N ∧
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∃ f : Fin (k+1) → ℕ → ℂ, B (f j) ∧ f j 1 = 1 ∧ (∀ i n, 0 < n → ‖f i n‖ ≤ 1) ∧
    R ≤ m X (Real.log X) (f j) ∧ S.card*c ≤ ‖∑ z ∈ V, ∏ i, f i (v z i).toNat‖) := by
  classical
  intro B m k P _ _ _ _ D F G j hj
  obtain ⟨i,hij,hd⟩ := hj
  have hD : 0 < D := Nat.zero_lt_of_lt hd
  let C := 1 + wt (P j - P i) + ∑ l, wt (P l)
  have hc : 1 ≤ C := by unfold C; omega
  have hc0 : (0:ℝ) < C := by positivity
  have hwt : wt (P j - P i) ≤ C := by unfold C; omega
  have hw (l) : wt (P l) ≤ C := by
    have h := Finset.single_le_sum (f := fun r => wt (P r)) (fun r _ => Nat.zero_le _) (Finset.mem_univ l)
    unfold C
    omega
  have hdeg (l) : (P l).natDegree ≤ D := Finset.le_sup (f := fun r => (P r).natDegree) (Finset.mem_univ l)
  refine ⟨1/(64*(C:ℝ)),by positivity,?_⟩
  intro R A
  let K := (16+2*∑ l, ∑ a ∈ Finset.range (D+1), ((P l).coeff a).natAbs : ℕ)
  have hK : 16 ≤ K := Nat.le_add_right _ _
  obtain ⟨b,hb,hm⟩ := prime_mass R
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨n,⟨hm1,hm2⟩,hnA,hnb,hn,hnK,hnC,hnD⟩ :=
    (hm.and ((eventually_ge_atTop A).and ((eventually_ge_atTop b).and
      ((hcast.eventually_ge_atTop 1000).and ((hcast.eventually_ge_atTop (Real.log K)).and
        ((hcast.eventually_ge_atTop (Real.log (16*(C:ℝ)))).and
          (hcast.eventually_ge_atTop (4+2*(D:ℝ)*((b:ℝ)+2))))))))).exists
  let L := n^(b+1)
  let M := 16*C*L
  let N := M^D
  let X := ((K*N:ℕ):ℝ)
  have hn1 : 1 ≤ n := by omega
  have hL : 1 ≤ L := one_le_pow₀ hn1
  have htL : n^b ≤ L := Nat.pow_le_pow_right hn1 (Nat.le_succ b)
  obtain ⟨hnN,hT,hx,hx',hlog,hlog'⟩ := scale K C D b n hK hc hD hn hnK hnC hnD
  obtain ⟨t,ht,ht',hu⟩ := uniform_wave n b hn hm1 (by exact_mod_cast hnb)
  refine ⟨N,hnA.trans hnN,(show 16 ≤ n by omega).trans hnN,?_⟩
  intro S v V LL XX
  refine ⟨slot i j N t,?_,?_,fun l a _ => slot_norm i j N t l a,?_,?_⟩
  · rw [slot_j hij]
    exact ⟨fun a _ => (norm_rot _).le,fun a b ha hb _ => twist_mul t a b ha hb⟩
  · rw [slot_j hij]
    simp [twist,rot]
  · rw [slot_j hij]
    change R ≤ m X (Real.log X) (twist t)
    have hq1 : 1 ≤ Real.log (2*X^2) ^ (1/125 : ℝ) := Real.one_le_rpow hlog (by norm_num)
    apply le_csInf
    · exact ⟨_,1,le_rfl,by simpa using hq1,1,0,by rw [abs_zero]; exact hx,rfl⟩
    · rintro r ⟨q,hq,hq',χ,u,hU,rfl⟩
      have hqn : q ≤ n^2 := by
        have hqq := hq'.trans ((Real.rpow_le_self_of_one_le hlog (by norm_num : (1/125:ℝ) ≤ 1)).trans hlog')
        exact_mod_cast hqq
      have hsub : band n b ⊆ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime := by
        intro p hp
        obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
        have hpb := (Finset.mem_Ioc.mp hp1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2.two_le, Nat.le_floor ?_⟩,hp2⟩
        exact le_trans (by exact_mod_cast hpb : (p:ℝ) ≤ (n:ℝ)^b) hT
      exact le_trans (by linarith : R ≤ mass (band n b)/2)
        (lower χ t u _ _ hsub (hu u (hU.trans hx') q hq hqn χ))
  · have htT : t ≤ (↑(n^b:ℕ):ℝ) := by rw [Nat.cast_pow]; exact ht'
    have h := corr hd hwt hdeg hw hc hL htL ht htT
    dsimp only [V,S,N]
    rw [root_box hD]
    exact h
