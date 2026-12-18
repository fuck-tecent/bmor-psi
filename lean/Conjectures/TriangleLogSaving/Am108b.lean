import Mathlib

open MeasureTheory
open scoped Real ComplexConjugate
namespace Round108

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x:ℂ))


noncomputable def T0 (d : ℝ) := 2*π/d
noncomputable def fr (d c : ℝ) (j : ℤ) := d*((⌊(j:ℝ)/d-c+1/2⌋:ℝ)+c)

lemma sep (d c : ℝ) (hd : 0 < d) (hd' : d < 1/2) : StrictMono (fr d c) := by
  intro n m h
  have hnm : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show n+1 ≤ m from h)
  have hnm' : (n:ℝ)/d + 1 ≤ (m:ℝ)/d := by
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hd]; linarith
  unfold fr
  apply mul_lt_mul_of_pos_left _ hd
  apply add_lt_add_left
  linarith [Int.floor_le ((n:ℝ)/d-c+1/2), Int.lt_floor_add_one ((m:ℝ)/d-c+1/2)]

theorem wave_pair (d c₀ : ℝ) (hd : 0 < d) (hd' : d < 1/2) (n m : ℤ) (a b : ℂ) :
    (∫ x in Set.Icc (-(T0 d)) (T0 d),
      (a * phase (fr d c₀ n*x)) * star (b * phase (fr d c₀ m*x))) =
    if n = m then ((2*T0 d : ℝ) : ℂ) * (a * star b) else 0 := by
  let T := T0 d
  have ht : 0 ≤ T := by unfold T T0; positivity
  let c : ℂ := ((fr d c₀ n:ℂ) - (fr d c₀ m:ℂ)) * Complex.I
  have he (x : ℝ) : (a * phase (fr d c₀ n*x)) * star (b * phase (fr d c₀ m*x)) =
      a * star b * Complex.exp (c * (x:ℂ)) := by
    rw [phase, phase, star_mul, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_comm (Complex.exp (-Complex.I * ((fr d c₀ m*x:ℝ):ℂ))) _, mul_mul_mul_comm,
      ← Complex.exp_add]
    unfold c
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ht)]
  by_cases h : n = m
  · subst m
    simp [c, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ((Complex.ofReal_injective.ne) ((sep d c₀ hd hd').injective.ne h))) Complex.I_ne_zero
    have he' : Complex.exp (c * (T:ℂ)) = 1 := by
      have hi := Complex.exp_int_mul_two_pi_mul_I (⌊(n:ℝ)/d-c₀+1/2⌋-⌊(m:ℝ)/d-c₀+1/2⌋)
      unfold c T T0 fr
      push_cast at hi ⊢
      convert hi using 2
      have hdc := Complex.ofReal_ne_zero.mpr hd.ne'
      field_simp
      ring
    have he'' : Complex.exp (c * ((-T:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, he', inv_one]
    rw [ite_eq_right h, integral_exp_mul_complex hc, he', he'', sub_self, zero_div, mul_zero]

theorem periodic_parseval (d c₀ : ℝ) (hd : 0 < d) (hd' : d < 1/2) (N : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x in Set.Icc (-(T0 d)) (T0 d), ‖∑ n ∈ N, b n * phase (fr d c₀ n*x)‖^2) =
      2*T0 d * ∑ n ∈ N, ‖b n‖^2 := by
  let T := T0 d
  let V := fun n : ℤ => fun x : ℝ => b n * phase (fr d c₀ n*x)
  let R := fun n m : ℤ => fun x : ℝ => V n x * star (V m x)
  have hcont (n m : ℤ) : Continuous (R n m) := by
    unfold R V phase
    fun_prop
  have hcell (n : ℤ) :
      (∫ x in Set.Icc (-T) T, ∑ m ∈ N, R n m x) =
      ∑ m ∈ N, if n = m then ((2*T:ℝ):ℂ) * (b n * star (b m)) else 0 := by
    rw [integral_finsetSum N (fun m _ => (hcont n m).integrableOn_Icc)]
    exact Finset.sum_congr rfl fun m _ => wave_pair d c₀ hd hd' n m (b n) (b m)
  have he (x : ℝ) : ((‖∑ n ∈ N, b n * phase (fr d c₀ n*x)‖^2:ℝ):ℂ) =
       ∑ n ∈ N, ∑ m ∈ N, R n m x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  have hc (n : ℤ) : Continuous (fun x => ∑ m ∈ N, R n m x) :=
    continuous_finsetSum _ fun m _ => hcont n m
  rw [integral_finsetSum N (fun n _ => (hc n).integrableOn_Icc)]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hcell]
  simp [hn, Complex.mul_conj', Complex.ofReal_pow, T]

end Round108
open Round108

theorem Conjectures.TriangleLogSaving.Am108b : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ d : ℝ, 0 < d → d < 1/2 →
 ∃ B : ℝ, 0 < B ∧ ∀ c : ℝ,
 let w := fun j : ℤ => d*((⌊(j:ℝ)/d-c+1/2⌋:ℝ)+c)
 ∀ (I : Finset ℤ) (a : ℤ → ℂ),
 let F := fun t : ℝ => ∑ j ∈ I, a j * e (w j*t)
 let V := (∫ t in Set.Icc (-Real.pi) Real.pi, ‖F t‖^2)/(2*Real.pi)
 V ≤ B*(∑ j ∈ I, ‖a j‖^2) := by
  intro e d hd hd'
  refine ⟨2/d, by positivity, ?_⟩
  intro c w I a F V
  have hT : Real.pi ≤ T0 d := by
    rw [T0, le_div_iff₀ hd]
    nlinarith [Real.pi_pos]
  have hc : Continuous F := by
    unfold F e
    fun_prop
  have hsq : Continuous (fun t => ‖F t‖^2) := hc.norm.pow 2
  have hm : (∫ t in Set.Icc (-Real.pi) Real.pi, ‖F t‖^2) ≤
      ∫ t in Set.Icc (-(T0 d)) (T0 d), ‖F t‖^2 := by
    apply setIntegral_mono_set hsq.integrableOn_Icc
      (ae_of_all _ (fun _ => sq_nonneg _))
    exact Filter.Eventually.of_forall (Set.Icc_subset_Icc (neg_le_neg hT) hT)
  have heq : (∫ t in Set.Icc (-(T0 d)) (T0 d), ‖F t‖^2) =
      2*T0 d * ∑ j ∈ I, ‖a j‖^2 := periodic_parseval d c hd hd' I a
  unfold V
  apply (div_le_div_of_nonneg_right (hm.trans_eq heq) (by positivity : 0 ≤ 2*Real.pi)).trans_eq
  unfold T0
  have hp := Real.pi_pos
  field_simp
