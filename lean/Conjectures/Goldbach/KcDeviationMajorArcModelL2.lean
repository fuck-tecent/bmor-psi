import Mathlib

/-
  The L2 deviation of the major-arc model, task L-goldbach-kc-deviation-major-arc-model-l2.

  The file is self-contained apart from the Mathlib library itself, and it proves
  Conjectures.Goldbach.KcDeviationMajorArcModelL2 with the explicit constant
  C = exp (pi^2) * 10000.

  Contents
    Block 1  six kernel identities (kc_kernel_eq, kc_integral_eval, kc_integral_bound,
             kc_int_sep, kc_denom_sum_lt, kc_sq_sum_eq).
    Block 2  the complex kernel w u = 1/N - 2 pi i u and its squared modulus.
    Block 3  the arc predicate kcIn, the arc set kcArc, kcIn_iff_mem, measurability.
    Block 4  disjointness of two distinct arcs of the model (kc_disjoint).
    Block 5  the squared modulus of a sum with at most one non-zero term, the pointwise
             size of one summand, the per-arc integral bound, and the totient budget
             (the sum of 1/phi(v) over v at most X is at most exp (pi^2) (1 + log X)).
    Block 6  the assembly: expansion of the square of the model sum over the finset of
             pairs, term-by-term integration, the sum over a of a constant, the totient
             budget, and the closing elementary arithmetic with the explicit constant.

  No extra assumptions are left over and every statement below is proved outright.
-/

open MeasureTheory intervalIntegral
open Classical
open scoped BigOperators

noncomputable section

private lemma kc_if_pos {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private lemma kc_if_neg {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private lemma kc_div_mul_inv (A B K : ℝ) : A / (B * K) = A / B * K⁻¹ := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-! ## Block 1: the kernel identities (previously verified assets) -/

lemma kc_kernel_eq (N u : ℝ) (hNpos : 0 < N) :
    (N⁻¹ ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹
      = (4 * Real.pi ^ 2)⁻¹ * (((2 * Real.pi * N)⁻¹) ^ 2 + u ^ 2)⁻¹ := by
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hp0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma kc_integral_eval (N : ℝ) (hN : 3 ≤ N) :
    (∫ u in (-1:ℝ)..1, (N⁻¹ ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹)
      = (N / Real.pi) * Real.arctan (2 * Real.pi * N) := by
  have hNpos : (0:ℝ) < N := by linarith
  have hc' : 2 * Real.pi * N ≠ 0 := by positivity
  have hc : (2 * Real.pi * N)⁻¹ ≠ 0 := inv_ne_zero hc'
  have key : ∀ u : ℝ, (N⁻¹ ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹
      = (4 * Real.pi ^ 2)⁻¹ * (((2 * Real.pi * N)⁻¹) ^ 2 + u ^ 2)⁻¹ :=
    fun u => kc_kernel_eq N u hNpos
  simp only [key]
  rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc]
  have hcinv : ((2 * Real.pi * N)⁻¹)⁻¹ = 2 * Real.pi * N := inv_inv _
  have hb : (1:ℝ) / (2 * Real.pi * N)⁻¹ = 2 * Real.pi * N := by
    rw [one_div, hcinv]
  have ha : (-1:ℝ) / (2 * Real.pi * N)⁻¹ = -(2 * Real.pi * N) := by
    rw [div_eq_iff hc, neg_mul, mul_inv_cancel₀ hc']
  rw [hcinv, hb, ha, Real.arctan_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  field_simp
  ring

lemma kc_integral_bound (N : ℝ) (hN : 3 ≤ N) :
    (∫ u in (-1:ℝ)..1, (N⁻¹ ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹) ≤ N / 2 := by
  rw [kc_integral_eval N hN]
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hlt : Real.arctan (2 * Real.pi * N) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpos : (0:ℝ) < N / Real.pi := by positivity
  have h1 : (N / Real.pi) * Real.arctan (2 * Real.pi * N) < (N / Real.pi) * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left hlt hpos
  have h2 : (N / Real.pi) * (Real.pi / 2) = N / 2 := by
    field_simp
  linarith

lemma kc_int_sep (M : ℤ) (hM : M ≠ 0) (v v' : ℕ) (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (hMlt : |M| < (v : ℤ) * v') (m : ℤ) :
    1 / ((v : ℝ) * v') ≤ |(M : ℝ) / ((v : ℝ) * v') - (m : ℝ)| := by
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hv'R : (0:ℝ) < (v':ℝ) := by exact_mod_cast hv'
  have hden : (0:ℝ) < (v:ℝ) * v' := mul_pos hvR hv'R
  have hdenZ : (0:ℤ) < (v:ℤ) * v' := by
    have h1 : (0:ℤ) < (v:ℤ) := by exact_mod_cast hv
    have h2 : (0:ℤ) < (v':ℤ) := by exact_mod_cast hv'
    exact mul_pos h1 h2
  have hne : (M - m * ((v : ℤ) * (v' : ℤ))) ≠ 0 := by
    intro h
    have hM' : M = m * ((v:ℤ) * (v':ℤ)) := by omega
    rcases lt_trichotomy m 0 with hm | hm | hm
    · rw [hM', abs_of_nonpos (by nlinarith)] at hMlt
      nlinarith
    · subst hm
      rw [hM'] at hM
      simp at hM
    · rw [hM', abs_of_nonneg (by nlinarith)] at hMlt
      nlinarith
  have hone : (1:ℤ) ≤ |M - m * ((v : ℤ) * (v' : ℤ))| := by
    rcases lt_trichotomy (M - m * ((v : ℤ) * (v' : ℤ))) 0 with hn | hn | hn
    · rw [abs_of_nonpos (le_of_lt hn)]; omega
    · exact absurd hn hne
    · rw [abs_of_nonneg (le_of_lt hn)]; omega
  have hone' : (1:ℝ) ≤ |(((M - m * ((v : ℤ) * (v' : ℤ)) : ℤ)) : ℝ)| := by
    exact_mod_cast hone
  have hrw : (M : ℝ) / ((v : ℝ) * v') - (m : ℝ)
      = (((M - m * ((v : ℤ) * (v' : ℤ)) : ℤ)) : ℝ) / ((v : ℝ) * v') := by
    push_cast
    field_simp
  rw [hrw, abs_div, abs_of_pos hden]
  gcongr

lemma kc_denom_sum_lt (Q : ℝ) (v v' qm : ℕ) (hqm : (qm : ℝ) ≤ Q)
    (hv : v ≤ qm) (hv' : v' ≤ qm) (hne : v ≠ v') :
    (v : ℝ) + v' < 2 * Q := by
  rcases lt_or_ge ((qm : ℝ)) Q with h | h
  · have h2 : v + v' ≤ 2 * qm := by omega
    have : (v : ℝ) + v' ≤ 2 * (qm : ℝ) := by exact_mod_cast h2
    nlinarith
  · have hqme : (qm : ℝ) = Q := le_antisymm hqm h
    have h2 : v + v' ≤ 2 * qm := by omega
    rcases lt_or_eq_of_le h2 with h' | h'
    · have h3 : (v : ℝ) + v' < 2 * (qm : ℝ) := by exact_mod_cast h'
      nlinarith
    · have hve : v = qm := by omega
      have hv'e : v' = qm := by omega
      exact absurd (hve.trans hv'e.symm) hne

lemma kc_sq_sum_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i * g j = 0) :
    (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have h1 : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → g i * g j = 0 :=
      fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have h2 : g a * (∑ i ∈ t, g i) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact h a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun hh => hat (hh ▸ hi))
    have h3 : (∑ i ∈ t, g i) ^ 2 = ∑ i ∈ t, (g i) ^ 2 := ih h1
    calc (g a + ∑ i ∈ t, g i) ^ 2
        = (g a) ^ 2 + 2 * (g a * (∑ i ∈ t, g i)) + (∑ i ∈ t, g i) ^ 2 := by ring
      _ = (g a) ^ 2 + (∑ i ∈ t, g i) ^ 2 := by rw [h2]; ring
      _ = (g a) ^ 2 + ∑ i ∈ t, (g i) ^ 2 := by rw [h3]

/-! ## Block A/2: the complex kernel and its squared norm -/

/-- The major-arc kernel `w u = N⁻¹ - 2π i u`. -/
private def kcW (N : ℝ) (u : ℝ) : ℂ := (N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)

private lemma kc_w_eq (N u : ℝ) :
    kcW N u = ((N⁻¹ : ℝ) : ℂ) - ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
  unfold kcW
  rw [← Complex.ofReal_inv]
  push_cast
  ring

private lemma kc_normSq_form (a b : ℝ) :
    Complex.normSq ((a : ℂ) - (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero]
  ring

/-- `‖w u‖ ^ 2 = N⁻² + 4π²u²`. -/
private lemma kc_norm_w_sq (N u : ℝ) :
    ‖kcW N u‖ ^ 2 = (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2 := by
  rw [kc_w_eq, Complex.sq_norm, kc_normSq_form]
  ring

/-! ## Block A/3: arcs, membership predicate and the model sum -/

/-- The arc membership predicate, written exactly as in the frozen statement. -/
private def kcIn (v a : ℕ) (Q x : ℝ) : Prop :=
  ∃ k : ℤ, |x - (a : ℝ) / (v : ℝ) - (k : ℝ)| ≤ 1 / (2 * (v : ℝ) * Q)

/-- The arc as an explicit union of closed intervals. -/
private def kcArc (v a : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ k : ℤ, Set.Icc ((a : ℝ) / (v : ℝ) + (k : ℝ) - 1 / (2 * (v : ℝ) * Q))
                  ((a : ℝ) / (v : ℝ) + (k : ℝ) + 1 / (2 * (v : ℝ) * Q))

private lemma kcIn_iff_mem (v a : ℕ) (Q x : ℝ) (hQ : 0 ≤ Q) (hv : 1 ≤ v) :
    kcIn v a Q x ↔ x ∈ kcArc v a Q := by
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hr : (0:ℝ) ≤ 1 / (2 * (v : ℝ) * Q) := by
    have : (0:ℝ) ≤ 2 * (v:ℝ) * Q := by positivity
    positivity
  simp only [kcIn, kcArc, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨k, hk⟩
    rw [abs_le] at hk
    exact ⟨k, by constructor <;> linarith [hk.1, hk.2]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

private lemma kcArc_measurableSet (v a : ℕ) (Q : ℝ) : MeasurableSet (kcArc v a Q) := by
  unfold kcArc
  exact MeasurableSet.iUnion fun k => isClosed_Icc.measurableSet

/-- The single-arc summand. -/
private def kcZ (N Q : ℝ) (v a : ℕ) (x : ℝ) : ℂ := by
  classical
  exact if kcIn v a Q x then
    ((ArithmeticFunction.moebius v : ℤ) : ℂ)
      / ((Nat.totient v : ℂ) * kcW N (x - (a : ℝ) / (v : ℝ)))
  else 0

/-- The model sum `J`. -/
private def kcJ (N Q : ℝ) (x : ℝ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
    ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), kcZ N Q v a x

/-! ## Block B: separation and disjointness of the arcs -/

private lemma kc_sep_eq (v v' : ℕ) (hv : v ≠ 0) (hv' : v' ≠ 0) (m : ℤ) (a a' : ℕ) :
    (a : ℝ) / (v : ℝ) - (a' : ℝ) / (v' : ℝ) - (m : ℝ)
      = (((a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ) - m * ((v : ℤ) * (v' : ℤ)) : ℤ) : ℝ)
          / ((v : ℝ) * (v' : ℝ)) := by
  push_cast
  field_simp

private lemma kc_sep_bound (v v' : ℕ) (hv : 1 ≤ v) (hv' : 1 ≤ v') (m : ℤ) (a a' : ℕ)
    (hM : (a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ) - m * ((v : ℤ) * (v' : ℤ)) ≠ 0) :
    1 / ((v : ℝ) * (v' : ℝ))
      ≤ |(a : ℝ) / (v : ℝ) - (a' : ℝ) / (v' : ℝ) - (m : ℝ)| := by
  have hv0 : v ≠ 0 := by omega
  have hv0' : v' ≠ 0 := by omega
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hvR' : (0:ℝ) < (v':ℝ) := by exact_mod_cast hv'
  have hden : (0:ℝ) < (v:ℝ) * (v':ℝ) := mul_pos hvR hvR'
  have h2 : (1:ℝ) ≤ |((((a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ)
      - m * ((v : ℤ) * (v' : ℤ)) : ℤ)) : ℝ)| := by
    have h1 : (1:ℤ) ≤ |(a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ) - m * ((v : ℤ) * (v' : ℤ))| := by
      rcases lt_trichotomy ((a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ)
        - m * ((v : ℤ) * (v' : ℤ))) 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · exact absurd h hM
      · rw [abs_of_pos h]; omega
    exact_mod_cast h1
  rw [kc_sep_eq v v' hv0 hv0' m a a', abs_div, abs_of_pos hden]
  gcongr

/-- Two distinct fractions with the same denominator are `≥ 1/v` apart on the circle. -/
private lemma kc_sep_same (v : ℕ) (hv : 1 ≤ v) (a a' : ℕ) (ha : a < v) (ha' : a' < v)
    (hne : a ≠ a') (m : ℤ) :
    1 / (v : ℝ) ≤ |(a : ℝ) / (v : ℝ) - (a' : ℝ) / (v : ℝ) - (m : ℝ)| := by
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hA : ((a : ℤ) - (a' : ℤ) - m * (v : ℤ)) ≠ 0 := by
    intro h0
    have h1 : (a : ℤ) - (a' : ℤ) = m * (v : ℤ) := by linarith
    have habs : |(a : ℤ) - (a' : ℤ)| < (v : ℤ) := by
      have h1 : (0:ℤ) ≤ (a:ℤ) := by exact_mod_cast Nat.zero_le a
      have h2 : (a:ℤ) < (v:ℤ) := by exact_mod_cast ha
      have h3 : (0:ℤ) ≤ (a':ℤ) := by exact_mod_cast Nat.zero_le a'
      have h4 : (a':ℤ) < (v:ℤ) := by exact_mod_cast ha'
      rw [abs_lt]; constructor <;> omega
    have hane : ((a : ℤ) - (a' : ℤ)) ≠ 0 := by
      intro hh
      exact hne (by omega)
    have hvabs : |(v:ℤ)| = (v:ℤ) := by
      rw [abs_of_nonneg]; exact_mod_cast Nat.zero_le v
    rw [h1, abs_mul, hvabs] at habs
    have hm0 : m ≠ 0 := by
      intro hh; rw [hh] at h1; simp at h1; exact hane h1
    have hm1 : (1:ℤ) ≤ |m| := by
      rcases lt_trichotomy m 0 with hh | hh | hh
      · rw [abs_of_neg hh]; omega
      · exact absurd hh hm0
      · rw [abs_of_pos hh]; omega
    have hv1 : (1:ℤ) ≤ (v:ℤ) := by exact_mod_cast hv
    have hprod : (v:ℤ) ≤ |m| * (v:ℤ) := by
      calc (v:ℤ) = 1 * (v:ℤ) := by ring
        _ ≤ |m| * (v:ℤ) := by exact mul_le_mul_of_nonneg_right hm1 (by omega)
    linarith
  have h1 : (1:ℝ) ≤ |((((a : ℤ) - (a' : ℤ) - m * (v : ℤ) : ℤ)) : ℝ)| := by
    have h2 : (1:ℤ) ≤ |(a : ℤ) - (a' : ℤ) - m * (v : ℤ)| := by
      rcases lt_trichotomy ((a : ℤ) - (a' : ℤ) - m * (v : ℤ)) 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · exact absurd h hA
      · rw [abs_of_pos h]; omega
    exact_mod_cast h2
  have he : (a : ℝ) / (v : ℝ) - (a' : ℝ) / (v : ℝ) - (m : ℝ)
      = (((a : ℤ) - (a' : ℤ) - m * (v : ℤ) : ℤ) : ℝ) / (v : ℝ) := by
    push_cast
    field_simp
  rw [he, abs_div, abs_of_pos hvR]
  gcongr

private lemma kc_abs_sub_le (P Q : ℝ) : |P - Q| ≤ |P| + |Q| := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [le_abs_self P, neg_le_abs P, le_abs_self Q, neg_le_abs Q]

/-- **Block B**: two distinct pairs of indices of the model give disjoint arcs. -/
private lemma kc_disjoint {Q : ℝ} (hQ1 : 1 < Q) {qm : ℕ} (hqm : ((qm:ℕ) : ℝ) ≤ Q)
    {v a v' a' : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ qm) (hv'1 : 1 ≤ v') (hv'2 : v' ≤ qm)
    (ha : a < v) (ha' : a' < v') (hc : Nat.Coprime a v) (hc' : Nat.Coprime a' v')
    {x : ℝ} (hxv : kcIn v a Q x) (hxv' : kcIn v' a' Q x) : v = v' ∧ a = a' := by
  classical
  obtain ⟨k, hk⟩ := hxv
  obtain ⟨k', hk'⟩ := hxv'
  have hQpos : (0:ℝ) < Q := by linarith
  have hkey : |(a:ℝ)/(v:ℝ) - (a':ℝ)/(v':ℝ) - (((k'-k : ℤ)):ℝ)|
      ≤ 1/(2*(v:ℝ)*Q) + 1/(2*(v':ℝ)*Q) := by
    have e : (a:ℝ)/(v:ℝ) - (a':ℝ)/(v':ℝ) - (((k'-k : ℤ)):ℝ)
        = (x - (a':ℝ)/(v':ℝ) - (k':ℝ)) - (x - (a:ℝ)/(v:ℝ) - (k:ℝ)) := by
      push_cast; ring
    rw [e]
    have h1 := kc_abs_sub_le (x - (a':ℝ)/(v':ℝ) - (k':ℝ)) (x - (a:ℝ)/(v:ℝ) - (k:ℝ))
    linarith
  rcases eq_or_ne v v' with hvv | hvv
  · subst hvv
    rcases eq_or_ne a a' with haa | haa
    · exact ⟨rfl, haa⟩
    · exfalso
      have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv1
      have h2r : (1:ℝ)/(2*(v:ℝ)*Q) + 1/(2*(v:ℝ)*Q) = 1/((v:ℝ)*Q) := by
        field_simp; ring
      rw [h2r] at hkey
      have hsep := kc_sep_same v hv1 a a' ha ha' haa (k'-k)
      have hle : (1:ℝ)/(v:ℝ) ≤ 1/((v:ℝ)*Q) := le_trans hsep hkey
      have hvQ : (0:ℝ) < (v:ℝ)*Q := by positivity
      have h3 : (1:ℝ)/((v:ℝ)*Q) * ((v:ℝ)*Q) = 1 := by field_simp
      have h4 : (1:ℝ)/(v:ℝ) * ((v:ℝ)*Q) = Q := by field_simp
      have h5 := mul_le_mul_of_nonneg_right hle hvQ.le
      rw [h3, h4] at h5
      linarith
  · exfalso
    have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv1
    have hvR' : (0:ℝ) < (v':ℝ) := by exact_mod_cast hv'1
    have hMne : ((a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ)
        - ((k'-k : ℤ)) * ((v : ℤ) * (v' : ℤ))) ≠ 0 := by
      intro h0
      have h1 : ((a : ℤ) * (v' : ℤ))
          = (a' : ℤ) * (v : ℤ) + ((k'-k : ℤ)) * ((v:ℤ)*(v':ℤ)) := by linarith
      have hd1 : (v : ℤ) ∣ ((a * v' : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact ⟨(a' : ℤ) + ((k'-k : ℤ)) * (v' : ℤ), by rw [h1]; ring⟩
      have hd1n : v ∣ a * v' := by exact_mod_cast hd1
      have hdv : v ∣ v' := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mpr hc) hd1n
      have h2 : ((a' : ℤ) * (v : ℤ))
          = (a : ℤ) * (v' : ℤ) - ((k'-k : ℤ)) * ((v:ℤ)*(v':ℤ)) := by linarith
      have hd2 : (v' : ℤ) ∣ ((a' * v : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact ⟨(a : ℤ) - ((k'-k : ℤ)) * (v : ℤ), by rw [h2]; ring⟩
      have hd2n : v' ∣ a' * v := by exact_mod_cast hd2
      have hdv' : v' ∣ v := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mpr hc') hd2n
      exact hvv (Nat.dvd_antisymm hdv hdv')
    have hsep := kc_sep_bound v v' hv1 hv'1 (k'-k) a a' hMne
    have hsum : (1:ℝ)/(2*(v:ℝ)*Q) + 1/(2*(v':ℝ)*Q)
        = ((v:ℝ) + (v':ℝ)) / (2*Q*((v:ℝ)*(v':ℝ))) := by
      field_simp; ring
    rw [hsum] at hkey
    have hpos : (0:ℝ) < 2*Q*((v:ℝ)*(v':ℝ)) := by positivity
    have h3 : (1:ℝ)/((v:ℝ)*(v':ℝ)) * (2*Q*((v:ℝ)*(v':ℝ)))
        ≤ (((v:ℝ)+(v':ℝ)) / (2*Q*((v:ℝ)*(v':ℝ)))) * (2*Q*((v:ℝ)*(v':ℝ))) :=
      mul_le_mul_of_nonneg_right (le_trans hsep hkey) hpos.le
    have e1 : (1:ℝ)/((v:ℝ)*(v':ℝ)) * (2*Q*((v:ℝ)*(v':ℝ))) = 2*Q := by
      field_simp
    have e2 : (((v:ℝ)+(v':ℝ)) / (2*Q*((v:ℝ)*(v':ℝ)))) * (2*Q*((v:ℝ)*(v':ℝ)))
        = (v:ℝ)+(v':ℝ) := by
      field_simp
    rw [e1, e2] at h3
    have hlt := kc_denom_sum_lt Q v v' qm hqm hv2 hv'2 hvv
    linarith

/-! ## Block C: the square of the sum is the sum of the squares -/

private lemma kc_norm_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i = 0 ∨ g j = 0) :
    ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have h1 : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → g i = 0 ∨ g j = 0 :=
      fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have h3 := ih h1
    by_cases hga : g a = 0
    · rw [hga, zero_add, h3]
      simp
    · have h2 : ∀ i ∈ t, g i = 0 := by
        intro i hi
        rcases h a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun hh => hat (hh ▸ hi)) with h' | h'
        · exact absurd h' hga
        · exact h'
      have h2' : (∑ i ∈ t, g i) = 0 := Finset.sum_eq_zero h2
      have h2'' : (∑ i ∈ t, ‖g i‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [h2 i hi]; simp
      rw [h2', h2'']
      simp

/-! ## Block D: pointwise size of the summand and the per-arc integral bound -/

/-- Pointwise: the squared modulus of a single summand, in terms of the real kernel. -/
private lemma kc_norm_z_sq {N Q : ℝ} {v a : ℕ} {x : ℝ} :
    ‖kcZ N Q v a x‖ ^ 2
      = if kcIn v a Q x then
          (((((ArithmeticFunction.moebius v : ℤ)) : ℝ)) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * (((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a : ℝ) / (v : ℝ)) ^ 2)⁻¹)
        else 0 := by
  classical
  by_cases h : kcIn v a Q x
  · rw [kcZ, kc_if_pos h, kc_if_pos h]
    have hw : ‖kcW N (x - (a : ℝ) / (v : ℝ))‖ ^ 2
        = (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a : ℝ) / (v : ℝ)) ^ 2 := kc_norm_w_sq N _
    rw [show ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)
          / ((Nat.totient v : ℂ) * kcW N (x - (a : ℝ) / (v : ℝ)))‖ ^ 2
        = ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)‖ ^ 2
          / (‖(Nat.totient v : ℂ)‖ ^ 2 * ‖kcW N (x - (a : ℝ) / (v : ℝ))‖ ^ 2) from by
      rw [Complex.norm_div, Complex.norm_mul, div_pow, mul_pow]]
    rw [Complex.norm_intCast, Complex.norm_natCast, hw]
    simp only [sq_abs]
    exact kc_div_mul_inv _ _ _
  · rw [kcZ, kc_if_neg h, kc_if_neg h]
    simp

/-- **Block D**: the mass of the kernel over one major arc is at most `cst * N / 2`.
No geometry of the arc is needed: the indicator is simply dropped and the substitution
`t = x - a/v` moves the range inside `[-1, 1]`. -/
private lemma kc_arc_sq_integral (N Q : ℝ) (hN : 3 ≤ N) (cst : ℝ) (hcst : 0 ≤ cst)
    (v a : ℕ) (hv : 1 ≤ v) (ha : a < v) :
    (∫ x in (0:ℝ)..1,
        (if kcIn v a Q x then cst * (((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹)
          else 0))
      ≤ cst * (N / 2) := by
  classical
  set c : ℝ := (a:ℝ)/(v:ℝ) with hc
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hc0 : (0:ℝ) ≤ c := by
    rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hvR]
    exact_mod_cast le_of_lt ha
  have hNpos : (0:ℝ) < N := by linarith
  have hposK : ∀ u : ℝ, (0:ℝ) < (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2 := by
    intro u; positivity
  have hcont : Continuous (fun u : ℝ => ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹) := by
    have hbase : Continuous (fun u : ℝ => (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2) := by fun_prop
    exact hbase.inv₀ (fun u => ne_of_gt (hposK u))
  have hnn : ∀ u : ℝ, 0 ≤ ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ :=
    fun u => (inv_pos.mpr (hposK u)).le
  have h1 : (∫ x in (0:ℝ)..1,
        (if kcIn v a Q x then cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ else 0))
      ≤ ∫ x in (0:ℝ)..1, cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hKbd : ∀ u : ℝ, ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ ≤ N ^ 2 := by
      intro u
      have h1 : (0:ℝ) < (N⁻¹) ^ 2 := by positivity
      have h2 : (N⁻¹) ^ 2 ≤ (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2 := by
        have hh : (0:ℝ) ≤ 4 * Real.pi ^ 2 * u ^ 2 := by positivity
        linarith
      have h3 : ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ ≤ ((N⁻¹) ^ 2)⁻¹ :=
        (inv_le_inv₀ (lt_of_lt_of_le h1 h2) h1).mpr h2
      have h4 : ((N⁻¹) ^ 2)⁻¹ = N ^ 2 := by
        rw [inv_pow, inv_inv]
      rwa [h4] at h3
    refine MeasureTheory.integral_mono_of_nonneg
      (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      (f := fun x : ℝ =>
        if kcIn v a Q x then cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ else 0)
      (g := fun x : ℝ => cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹) ?_ ?_ ?_
    · filter_upwards with x
      show (0:ℝ) ≤ (if kcIn v a Q x then cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ else 0)
      split_ifs with hx
      · exact mul_nonneg hcst (hnn (x - c))
      · exact le_refl 0
    · refine MeasureTheory.Integrable.of_bound ?_ (cst * N ^ 2) (Filter.Eventually.of_forall ?_)
      · exact ((hcont.comp (by fun_prop : Continuous fun x : ℝ => x - c)).const_mul cst).aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcst (hnn (x - c)))]
        exact mul_le_mul_of_nonneg_left (hKbd (x - c)) hcst
    · filter_upwards with x
      show (if kcIn v a Q x then cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ else 0)
        ≤ cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹
      split_ifs with hx
      · exact le_rfl
      · exact mul_nonneg hcst (hnn (x - c))
  have h2 : (∫ x in (0:ℝ)..1, cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹)
      = cst * ∫ x in (0:ℝ)..1, ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ :=
    intervalIntegral.integral_const_mul cst _
  have h3 : (∫ x in (0:ℝ)..1, ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹)
      ≤ ∫ u in (-1:ℝ)..1, ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹) c]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hnn) (hcont.intervalIntegrable _ _)
  calc (∫ x in (0:ℝ)..1,
        (if kcIn v a Q x then cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ else 0))
      ≤ ∫ x in (0:ℝ)..1, cst * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ := h1
    _ = cst * ∫ x in (0:ℝ)..1, ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - c) ^ 2)⁻¹ := h2
    _ ≤ cst * (N / 2) := mul_le_mul_of_nonneg_left (le_trans h3 (kc_integral_bound N hN)) hcst

/-! ## Block E: the elementary totient budget `Σ_{v ≤ X} μ²(v)/φ(v) ≤ e^{π²}(1 + log X)` (copied verbatim from PacketTotientHarmonicBudget) -/

private lemma kcb_harm (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa using h

private lemma kcb_factor (p : ℕ) (hp : 2 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 ≤ 1 + 6 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have e : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div, div_pow, div_le_iff₀ (by nlinarith)]
  have : (1 + 6 / (p : ℝ)) = ((p : ℝ) + 6) / p := by field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hp0]
  nlinarith [sq_nonneg ((p : ℝ) - 2), mul_pos hp0 hp0]

private lemma kcb_euler (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / ((q.totient : ℝ)) ^ 2 ≤ (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 6 / (p : ℝ)) := by
  have ht : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors q
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) this
    push_cast at h2
    exact h2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hP : (0 : ℝ) < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hpos
  have e : (q : ℝ) / ((q.totient : ℝ)) ^ 2
      = (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 := by
    rw [ht, Finset.prod_pow, Finset.prod_inv_distrib]
    field_simp
  rw [e]
  have hq1 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => by have := hpos p hp; positivity) (fun p hp => kcb_factor p (Nat.prime_of_mem_primeFactors hp).two_le)) hq1

private lemma kcb_mult (X D : ℕ) (hD : 0 < D) (w : ℝ) (hw : 0 ≤ w) :
    (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ w / D * (1 + Real.log (X : ℝ)) := by
  have hsub : (Finset.Icc 1 X).filter (fun q => D ∣ q) ⊆ (Finset.Icc 1 X).image (fun m => D * m) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hq
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · nlinarith
  calc (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ ∑ q ∈ (Finset.Icc 1 X).image (fun m => D * m), w * (1 / (q : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _; positivity
    _ = ∑ m ∈ Finset.Icc 1 X, w * (1 / ((D * m : ℕ) : ℝ)) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hD h
    _ = w / D * ∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        push_cast
        field_simp
    _ ≤ w / D * (1 + Real.log (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (kcb_harm X)
        have : (0 : ℝ) < D := by exact_mod_cast hD
        positivity

private lemma kcb_primes_sq (X : ℕ) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (6 / ((p : ℝ)) ^ 2) ≤ 6 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 1 (X + 1)
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆ Finset.Ioo 1 (X + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Ioo]
    have := hp.2.two_le
    omega
  calc ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (6 / ((p : ℝ)) ^ 2)
      = 6 * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (((p : ℝ)) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; rw [div_eq_mul_inv]
    _ ≤ 6 * ∑ p ∈ Finset.Ioo 1 (X + 1), (((p : ℝ)) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intros; positivity
    _ ≤ 6 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        norm_num at h
        linarith
    _ = 6 := by ring

private lemma kcb_budget :
    ∀ X : ℕ, (∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2) ≤ Real.exp (Real.pi^2) * (1 + Real.log (X : ℝ)) := by
  intro X
  classical
  set P : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime with hPdef
  set w : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (6 / (p : ℝ)) with hw
  have hPf : ∀ q ∈ Finset.Icc 1 X, q.primeFactors ⊆ P := by
    intro q hq p hp
    have hq' := Finset.mem_Icc.mp hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    simp only [hPdef, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_le, le_trans (Nat.le_of_dvd (by omega) hd) hq'.2⟩, hpp⟩
  have step1 : ∀ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2
      ≤ ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    refine (kcb_euler q (by omega)).trans ?_
    rw [Finset.prod_one_add]
    rw [← Finset.mul_sum]
    apply le_of_eq
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.trans (hPf q hq), h⟩
      · intro h; exact h.2
    · intros; rfl
  have step2 : ∀ s ∈ P.powerset,
      (∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0))
        ≤ (∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
    intro s hs
    have hsP : ∀ p ∈ s, p.Prime := by
      intro p hp
      have := Finset.mem_powerset.mp hs hp
      simp only [hPdef, Finset.mem_filter] at this
      exact this.2
    have hD : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
    have hw0 : 0 ≤ w s := Finset.prod_nonneg (fun p _ => by positivity)
    have hval : w s / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2) := by
      rw [hw]; simp only
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast (hsP p hp).pos
      field_simp
    rw [← hval]
    refine le_trans ?_ (kcb_mult X _ hD (w s) hw0)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun q => ∏ p ∈ s, p ∣ q)]
    have h0 : (∑ q ∈ (Finset.Icc 1 X).filter (fun q => ¬ ∏ p ∈ s, p ∣ q),
        (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      rw [kc_if_neg]; · simp
      intro hsub
      apply hq'.2
      apply Finset.prod_primes_dvd q (fun p hp => (hsP p hp).prime)
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (hsub hp)
    rw [h0, add_zero]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq1 := (Finset.mem_Icc.mp hq'.1).1
    rw [kc_if_pos]
    · ring
    · intro p hp
      rw [Nat.mem_primeFactors]
      refine ⟨hsP p hp, ?_, by omega⟩
      exact (Finset.dvd_prod_of_mem _ hp).trans hq'.2
  have hprod : ∑ s ∈ P.powerset, ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2) ≤ Real.exp 6 := by
    rw [← Finset.prod_one_add]
    refine (Real.prod_one_add_le_exp_sum P (fun i => by positivity)).trans ?_
    exact Real.exp_le_exp.mpr (kcb_primes_sq X)
  have hexp : Real.exp 6 ≤ Real.exp (Real.pi ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_three]
  have hH : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := kcb_harm X
    refine le_trans (Finset.sum_nonneg (fun m _ => by positivity)) this
  calc (∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2)
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ s ∈ P.powerset, ∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_comm
    _ ≤ ∑ s ∈ P.powerset, (∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) :=
        Finset.sum_le_sum step2
    _ = (∑ s ∈ P.powerset, ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (hprod.trans hexp) hH

/-- The `μ²(v)/φ(v)` budget used downstream: drop `μ² ≤ 1` and `φ(v) ≤ v`. -/
private lemma kc_totient_sum_le (X : ℕ) :
    (∑ v ∈ Finset.Icc 1 X, (1 : ℝ) / (v.totient : ℝ))
      ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log (X : ℝ)) := by
  refine (Finset.sum_le_sum ?_).trans (kcb_budget X)
  intro v hv
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  have hvt : (0:ℝ) < (v.totient:ℝ) := by
    have h := Nat.totient_pos.mpr (by omega : 0 < v)
    exact_mod_cast h
  have hle : (v.totient:ℝ) ≤ (v:ℝ) := by exact_mod_cast Nat.totient_le v
  have hφ2 : (0:ℝ) < (v.totient:ℝ)^2 := by positivity
  have key : (1:ℝ)/(v.totient:ℝ) * (v.totient:ℝ)^2 = (v.totient:ℝ) := by
    field_simp
  rw [le_div_iff₀ hφ2, key]
  exact hle

/-! ## Block F: term-by-term integration, the totient summation, and the closing arithmetic -/

private lemma kcZ_eq_zero {N Q : ℝ} {v a : ℕ} {x : ℝ} (h : ¬ kcIn v a Q x) :
    kcZ N Q v a x = 0 := by
  classical
  have hdef : kcZ N Q v a x
      = (if kcIn v a Q x then
          ((ArithmeticFunction.moebius v : ℤ) : ℂ)
            / ((Nat.totient v : ℂ) * kcW N (x - (a : ℝ) / (v : ℝ))) else 0) := rfl
  rw [hdef, kc_if_neg h]

private lemma kcZ_in_of_ne {N Q : ℝ} {v a : ℕ} {x : ℝ} (h : kcZ N Q v a x ≠ 0) :
    kcIn v a Q x := by
  by_contra hc
  exact h (kcZ_eq_zero hc)

/-- Pointwise: the square of the model sum is the sum of the squares of its terms.
This is Block 4 lifted to the finset of pairs: two distinct pairs of the model have
disjoint arcs, so at most one term of the double sum is non-zero. -/
private lemma kc_normJ_sq (N Q : ℝ) (hQ1 : 1 < Q) (x : ℝ) :
    ‖kcJ N Q x‖ ^ 2
      = ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), ‖kcZ N Q v a x‖ ^ 2 := by
  classical
  have hQ0 : (0:ℝ) ≤ Q := by linarith
  have hqm : ((Nat.floor Q : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ0
  have houter : ‖kcJ N Q x‖ ^ 2
      = ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ‖∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), kcZ N Q v a x‖ ^ 2 := by
    unfold kcJ
    refine kc_norm_sum_sq _ _ ?_
    intro v hv v' hv' hne
    by_cases h0 : (∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), kcZ N Q v a x) = 0
    · exact Or.inl h0
    · refine Or.inr (Finset.sum_eq_zero fun a' ha' => ?_)
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hv2 : v ≤ Nat.floor Q := (Finset.mem_Icc.mp hv).2
      have hv'1 : 1 ≤ v' := (Finset.mem_Icc.mp hv').1
      have hv'2 : v' ≤ Nat.floor Q := (Finset.mem_Icc.mp hv').2
      obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      have ha_lt : a < v := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha_c : Nat.Coprime a v := (Finset.mem_filter.mp ha).2
      have hin : kcIn v a Q x := kcZ_in_of_ne hane
      by_contra hne'
      have ha'lt : a' < v' := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
      have ha'c : Nat.Coprime a' v' := (Finset.mem_filter.mp ha').2
      have hin' : kcIn v' a' Q x := kcZ_in_of_ne hne'
      exact hne (kc_disjoint hQ1 hqm hv1 hv2 hv'1 hv'2 ha_lt ha'lt ha_c ha'c hin hin').1
  rw [houter]
  refine Finset.sum_congr rfl fun v hv => ?_
  refine kc_norm_sum_sq _ _ ?_
  intro a ha a' ha' hne
  by_cases h0 : kcZ N Q v a x = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    by_contra h0'
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hv2 : v ≤ Nat.floor Q := (Finset.mem_Icc.mp hv).2
    have ha_lt : a < v := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha'lt : a' < v := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
    have ha_c : Nat.Coprime a v := (Finset.mem_filter.mp ha).2
    have ha'c : Nat.Coprime a' v := (Finset.mem_filter.mp ha').2
    have hin : kcIn v a Q x := kcZ_in_of_ne h0
    have hin' : kcIn v a' Q x := kcZ_in_of_ne h0'
    exact hne (kc_disjoint hQ1 hqm hv1 hv2 hv1 hv2 ha_lt ha'lt ha_c ha'c hin hin').2

/-- The square of a Moebius value is at most one. -/
private lemma kc_moebius_sq_le_one (v : ℕ) :
    (((ArithmeticFunction.moebius v : ℤ)) : ℝ) ^ 2 ≤ 1 := by
  have h1 : ((|(ArithmeticFunction.moebius v : ℤ)| : ℤ) : ℝ) ≤ 1 := by
    have h2 : |(ArithmeticFunction.moebius v : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    exact_mod_cast h2
  rw [← sq_abs, ← Int.cast_abs]
  calc (((|(ArithmeticFunction.moebius v : ℤ)| : ℤ) : ℝ)) ^ 2 ≤ (1:ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
    _ = 1 := by norm_num

private lemma kc_totient_cast_pos {v : ℕ} (hv : 1 ≤ v) : (0:ℝ) < (Nat.totient v : ℝ) := by
  have h : 0 < Nat.totient v := Nat.totient_pos.mpr (by omega : 0 < v)
  exact_mod_cast h

private lemma kc_coef_sq_le_one {v : ℕ} (hv : 1 ≤ v) :
    ((((ArithmeticFunction.moebius v : ℤ)) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) ≤ 1 := by
  have hvphi : (0:ℝ) < (Nat.totient v : ℝ) := kc_totient_cast_pos hv
  have hphi1 : (1:ℝ) ≤ (Nat.totient v : ℝ) := by
    have h : 1 ≤ Nat.totient v := Nat.totient_pos.mpr (by omega : 0 < v)
    exact_mod_cast h
  have hsq0 : (0:ℝ) < ((Nat.totient v : ℝ)) ^ 2 := by positivity
  have hsq1 : (1:ℝ) ≤ ((Nat.totient v : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hphi1 2
    simpa using h
  rw [div_le_one hsq0]
  exact le_trans (kc_moebius_sq_le_one v) hsq1

private lemma kc_kernel_le_N_sq {N u : ℝ} (hNpos : 0 < N) :
    ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ ≤ N ^ 2 := by
  have h1 : (0:ℝ) < (N⁻¹) ^ 2 := by positivity
  have h2 : (N⁻¹) ^ 2 ≤ (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2 := by
    have hh : (0:ℝ) ≤ 4 * Real.pi ^ 2 * u ^ 2 := by positivity
    linarith
  have h3 : ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2)⁻¹ ≤ ((N⁻¹) ^ 2)⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le h1 h2) h1).mpr h2
  have h4 : ((N⁻¹) ^ 2)⁻¹ = N ^ 2 := by rw [inv_pow, inv_inv]
  rwa [h4] at h3

private lemma kc_norm_z_sq_le {N Q : ℝ} (hN : 3 ≤ N) {v a : ℕ} (hv : 1 ≤ v) (x : ℝ) :
    ‖kcZ N Q v a x‖ ^ 2 ≤ N ^ 2 := by
  classical
  have hNpos : (0:ℝ) < N := by linarith
  have hposK : (0:ℝ) < (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2 := by positivity
  rw [kc_norm_z_sq]
  split_ifs with h
  · have hK : ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹ ≤ N ^ 2 :=
      kc_kernel_le_N_sq hNpos
    have hK0 : (0:ℝ) ≤ ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹ :=
      (inv_pos.mpr hposK).le
    have hmul := mul_le_mul (kc_coef_sq_le_one hv) hK hK0 (by norm_num : (0:ℝ) ≤ 1)
    rwa [one_mul] at hmul
  · exact sq_nonneg N

private lemma kc_aestrong_z_sq {N Q : ℝ} (hN : 3 ≤ N) (hQ0 : 0 ≤ Q) {v a : ℕ} (hv : 1 ≤ v) :
    AEStronglyMeasurable (fun x : ℝ => ‖kcZ N Q v a x‖ ^ 2)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  classical
  have hNpos : (0:ℝ) < N := by linarith
  have hset : MeasurableSet {x : ℝ | kcIn v a Q x} := by
    have heq : {x : ℝ | kcIn v a Q x} = kcArc v a Q := Set.ext fun x => kcIn_iff_mem v a Q x hQ0 hv
    rw [heq]
    exact kcArc_measurableSet v a Q
  have hposK : ∀ u : ℝ, (0:ℝ) < (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * u ^ 2 := by
    intro u
    positivity
  have hcont : Continuous (fun x : ℝ => ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) := by
    have hbase : Continuous (fun x : ℝ => (N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2) := by
      fun_prop
    exact hbase.inv₀ (fun x => ne_of_gt (hposK (x - (a:ℝ)/(v:ℝ))))
  have hfun : (fun x : ℝ => ‖kcZ N Q v a x‖ ^ 2)
      = fun x : ℝ => if kcIn v a Q x then
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) else 0 := by
    funext x
    exact kc_norm_z_sq
  rw [hfun]
  refine (Measurable.ite hset ?_ measurable_const).aestronglyMeasurable
  exact Measurable.const_mul hcont.measurable
    ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2))

private lemma kc_integrable_z_sq {N Q : ℝ} (hN : 3 ≤ N) (hQ0 : 0 ≤ Q) {v a : ℕ} (hv : 1 ≤ v) :
    Integrable (fun x : ℝ => ‖kcZ N Q v a x‖ ^ 2) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  refine Integrable.of_bound (kc_aestrong_z_sq hN hQ0 hv) (N ^ 2) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖kcZ N Q v a x‖)]
  exact kc_norm_z_sq_le hN hv x

/-- The model summand is small enough for the interval integral bound. -/
private lemma kc_term_integral_le {N Q : ℝ} (hN : 3 ≤ N) {v a : ℕ} (hv : 1 ≤ v) (ha : a < v) :
    (∫ x in Set.Ioc (0:ℝ) 1, ‖kcZ N Q v a x‖ ^ 2)
      ≤ ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)) := by
  classical
  have hcoef0 : (0:ℝ) ≤ (((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) := by
    have hphi : (0:ℝ) < (Nat.totient v : ℝ) := kc_totient_cast_pos hv
    positivity
  have h1 : (∫ x in Set.Ioc (0:ℝ) 1, ‖kcZ N Q v a x‖ ^ 2)
      = ∫ x in Set.Ioc (0:ℝ) 1, (if kcIn v a Q x then
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) else 0) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact kc_norm_z_sq
  have h2 : (∫ x in Set.Ioc (0:ℝ) 1, (if kcIn v a Q x then
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) else 0))
      = ∫ x in (0:ℝ)..1, (if kcIn v a Q x then
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) else 0) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h3 : (∫ x in (0:ℝ)..1, (if kcIn v a Q x then
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2)
            * ((N⁻¹) ^ 2 + 4 * Real.pi ^ 2 * (x - (a:ℝ)/(v:ℝ)) ^ 2)⁻¹) else 0))
      ≤ ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)) :=
    kc_arc_sq_integral N Q hN _ hcoef0 v a hv ha
  exact (h1.trans h2).trans_le h3

private lemma kc_card_coprime_filter (v : ℕ) :
    ((Finset.range v).filter (fun a => Nat.Coprime a v)).card = Nat.totient v := by
  have h : (Finset.range v).filter (fun a => Nat.Coprime a v)
      = (Finset.range v).filter (fun a => Nat.Coprime v a) :=
    Finset.filter_congr fun a _ => Nat.coprime_comm
  rw [h, ← Nat.totient_eq_card_coprime]

/-- The energy bound: the integral of the squared model sum is at most
`N/2` times the totient budget. -/
private lemma kc_energy_le (N Q : ℝ) (hN : 3 ≤ N) (hQ1 : 1 < Q) :
    (∫ x in (0:ℝ)..1, ‖kcJ N Q x‖ ^ 2)
      ≤ (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log ((Nat.floor Q : ℕ) : ℝ))) := by
  classical
  have hQ0 : (0:ℝ) ≤ Q := by linarith
  set S : Finset (Sigma fun _ : ℕ => ℕ) :=
    (Finset.Icc 1 (Nat.floor Q)).sigma (fun v => (Finset.range v).filter (fun a => Nat.Coprime a v))
    with hS
  have hstep1 : (∫ x in (0:ℝ)..1, ‖kcJ N Q x‖ ^ 2)
      ≤ ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v),
            ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h1 : (∫ x in Set.Ioc (0:ℝ) 1, ‖kcJ N Q x‖ ^ 2)
        = ∫ x in Set.Ioc (0:ℝ) 1, ∑ p ∈ S, ‖kcZ N Q p.1 p.2 x‖ ^ 2 := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [kc_normJ_sq N Q hQ1 x]
      exact Finset.sum_sigma' (Finset.Icc 1 (Nat.floor Q))
        (fun v => (Finset.range v).filter (fun a => Nat.Coprime a v))
        (fun v a => ‖kcZ N Q v a x‖ ^ 2)
    have h2 : (∫ x in Set.Ioc (0:ℝ) 1, ∑ p ∈ S, ‖kcZ N Q p.1 p.2 x‖ ^ 2)
        = ∑ p ∈ S, ∫ x in Set.Ioc (0:ℝ) 1, ‖kcZ N Q p.1 p.2 x‖ ^ 2 := by
      refine MeasureTheory.integral_finsetSum _ (fun p hp => ?_)
      have hp' : p.1 ∈ Finset.Icc 1 (Nat.floor Q) := (Finset.mem_sigma.mp (by rw [hS] at hp; exact hp)).1
      exact kc_integrable_z_sq hN hQ0 (Finset.mem_Icc.mp hp').1
    have h3 : (∑ p ∈ S, ∫ x in Set.Ioc (0:ℝ) 1, ‖kcZ N Q p.1 p.2 x‖ ^ 2)
        ≤ ∑ p ∈ S,
            ((((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) ^ 2 / ((Nat.totient p.1 : ℝ)) ^ 2) * (N / 2)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' : p.1 ∈ Finset.Icc 1 (Nat.floor Q) := (Finset.mem_sigma.mp (by rw [hS] at hp; exact hp)).1
      have hp2 : p.2 ∈ (Finset.range p.1).filter (fun a => Nat.Coprime a p.1) :=
        (Finset.mem_sigma.mp (by rw [hS] at hp; exact hp)).2
      have ha : p.2 < p.1 := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      exact kc_term_integral_le hN (Finset.mem_Icc.mp hp').1 ha
    have h4 : (∑ p ∈ S,
            ((((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) ^ 2 / ((Nat.totient p.1 : ℝ)) ^ 2) * (N / 2)))
        = ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
            ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v),
              ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)) := by
      rw [hS]
      exact (Finset.sum_sigma' (Finset.Icc 1 (Nat.floor Q))
        (fun v => (Finset.range v).filter (fun a => Nat.Coprime a v))
        (fun v a => ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)))).symm
    exact (h1.trans h2).trans_le (h3.trans h4.le)
  have hstep2 : (∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v),
            ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)))
      = (N / 2) * (∑ v ∈ Finset.Icc 1 (Nat.floor Q),
            ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / (Nat.totient v : ℝ)))) := by
    have hmid : (∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v),
            ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2)))
        = ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
            ((Nat.totient v : ℝ)
              * ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / ((Nat.totient v : ℝ)) ^ 2) * (N / 2))) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_const, kc_card_coprime_filter v, nsmul_eq_mul]
    rw [hmid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hphi : (Nat.totient v : ℝ) ≠ 0 := ne_of_gt (kc_totient_cast_pos hv1)
    field_simp
  have hstep3 : (N / 2) * (∑ v ∈ Finset.Icc 1 (Nat.floor Q),
          ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / (Nat.totient v : ℝ))))
      ≤ (N / 2) * (∑ v ∈ Finset.Icc 1 (Nat.floor Q), (1 / (Nat.totient v : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine Finset.sum_le_sum fun v hv => ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hphi : (0:ℝ) < (Nat.totient v : ℝ) := kc_totient_cast_pos hv1
    have hinv : (0:ℝ) ≤ ((Nat.totient v : ℝ))⁻¹ := (inv_pos.mpr hphi).le
    calc ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / (Nat.totient v : ℝ)))
        = ((((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2) * ((Nat.totient v : ℝ))⁻¹) := by
          rw [div_eq_mul_inv]
      _ ≤ (1 : ℝ) * ((Nat.totient v : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (kc_moebius_sq_le_one v) hinv
      _ = 1 / (Nat.totient v : ℝ) := by rw [one_mul, one_div]
  have hstep4 : (N / 2) * (∑ v ∈ Finset.Icc 1 (Nat.floor Q), (1 / (Nat.totient v : ℝ)))
      ≤ (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log ((Nat.floor Q : ℕ) : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact kc_totient_sum_le (Nat.floor Q)
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4))

/-- The closing arithmetic, with the explicit constant `exp (pi^2) * 10000`. -/
private lemma kc_arith (N : ℝ) (hN : 3 ≤ N) :
    (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log (1.9 * Real.sqrt N)))
      ≤ (Real.exp (Real.pi ^ 2) * 10000) * N * Real.log (3 * N) := by
  have hNpos : (0:ℝ) < N := by linarith
  have hsqrt : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hlogQ : Real.log (1.9 * Real.sqrt N) = Real.log 1.9 + Real.log N / 2 := by
    rw [Real.log_mul (by norm_num) hsqrt, Real.log_sqrt (le_of_lt hNpos)]
  have hlog19 : Real.log 1.9 ≤ 1 := by
    have hlt : (1.9:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
    have h : Real.log 1.9 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (le_of_lt hlt)
    rwa [Real.log_exp] at h
  have hlog3 : 1 ≤ Real.log 3 := by
    have h : Real.log (Real.exp 1) ≤ Real.log 3 :=
      Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    rwa [Real.log_exp] at h
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hexp : (0:ℝ) < Real.exp (Real.pi ^ 2) := Real.exp_pos _
  have h3N : Real.log (3 * N) = Real.log 3 + Real.log N := Real.log_mul (by norm_num) (ne_of_gt hNpos)
  have hkey : 1 + Real.log (1.9 * Real.sqrt N) ≤ 20000 * Real.log (3 * N) := by
    rw [hlogQ, h3N]
    nlinarith [hlog19, hlog3, hlogN]
  calc (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log (1.9 * Real.sqrt N)))
      ≤ (N / 2) * (Real.exp (Real.pi ^ 2) * (20000 * Real.log (3 * N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left hkey (le_of_lt hexp)
    _ = (Real.exp (Real.pi ^ 2) * 10000) * N * Real.log (3 * N) := by ring

private lemma kc_main_bound (N : ℝ) (hN : 3 ≤ N) :
    (∫ x in (0:ℝ)..1, ‖kcJ N (1.9 * Real.sqrt N) x‖ ^ 2)
      ≤ (Real.exp (Real.pi ^ 2) * 10000) * N * Real.log (3 * N) := by
  classical
  have hsqrt1 : (1:ℝ) ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ N)
    rwa [Real.sqrt_one] at h
  have hQ1 : 1 < 1.9 * Real.sqrt N := by nlinarith
  have hQ0 : (0:ℝ) ≤ 1.9 * Real.sqrt N := by linarith
  have hfloor : ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) ≤ 1.9 * Real.sqrt N := Nat.floor_le hQ0
  have hfl1 : (1:ℕ) ≤ Nat.floor (1.9 * Real.sqrt N) := Nat.le_floor (by linarith)
  have hflpos : (0:ℝ) < ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) := by
    have h : (0:ℕ) < Nat.floor (1.9 * Real.sqrt N) := by omega
    exact_mod_cast h
  have hlog : Real.log ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) ≤ Real.log (1.9 * Real.sqrt N) :=
    Real.log_le_log hflpos hfloor
  have hb := kc_energy_le N (1.9 * Real.sqrt N) hN hQ1
  calc (∫ x in (0:ℝ)..1, ‖kcJ N (1.9 * Real.sqrt N) x‖ ^ 2)
      ≤ (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ))) := hb
    _ ≤ (N / 2) * (Real.exp (Real.pi ^ 2) * (1 + Real.log (1.9 * Real.sqrt N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        linarith
    _ ≤ (Real.exp (Real.pi ^ 2) * 10000) * N * Real.log (3 * N) := kc_arith N hN

end

theorem Conjectures.Goldbach.KcDeviationMajorArcModelL2 : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N → let Q := 1.9 * Real.sqrt N; let w := fun u : ℝ => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)); let J := fun x : ℝ => ∑ v ∈ Finset.Icc 1 (Nat.floor Q), ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), if ∃ k : ℤ, |x - (a : ℝ) / (v : ℝ) - (k : ℝ)| ≤ 1 / (2 * (v : ℝ) * Q) then ((ArithmeticFunction.moebius v : ℤ) : ℂ) / ((Nat.totient v : ℂ) * w (x - (a : ℝ) / (v : ℝ))) else 0; (∫ x in (0 : ℝ)..1, ‖J x‖ ^ 2) ≤ C * N * Real.log (3 * N)
) := by
  refine ⟨Real.exp (Real.pi ^ 2) * 10000, ?_, ?_⟩
  · exact mul_pos (Real.exp_pos (Real.pi ^ 2)) (by norm_num)
  · intro N hN
    exact kc_main_bound N hN
