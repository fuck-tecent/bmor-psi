import Mathlib
open MeasureTheory
open scoped Classical
namespace Torus93
noncomputable section
open scoped ComplexConjugate
open Complex (I)
variable {K : ℕ}
abbrev X (m : ℕ) := Fin m → ℝ
abbrev V (m : ℕ) := Fin m → ℤ
def μ (m : ℕ) := (volume : Measure (X m)).restrict (Set.Icc (0:X m) (fun _ => 1))
def χ (k : V K) (x : X K) := Complex.exp (I*((2*Real.pi*∑ i, (k i:ℝ)*x i:ℝ):ℂ))
lemma normχ (k : V K) (x : X K) : ‖χ k x‖ = 1 := by
  simp [χ, Complex.norm_exp]
lemma contχ (k : V K) : Continuous (χ k) := by
  unfold χ
  fun_prop
lemma mulχ (k l : V K) (x : X K) : χ (k+l) x = χ k x * χ l x := by
  simp only [χ, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
    Complex.ofReal_add, Complex.exp_add]
lemma subχ (k l : V K) (x : X K) : χ (k-l) x = χ k x * star (χ l x) := by
  change χ _ _ = _ * conj (χ l x)
  simp only [χ, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, mul_sub,
    Complex.ofReal_sub, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
  rw [sub_eq_add_neg]

def z (j : ℤ) : ℂ := (j:ℂ) * (2*Real.pi*I)
lemma mono (j : ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1, Complex.exp (z j * x)) = if j=0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj, z]
  have hn : z j ≠ 0 := by
    unfold z
    exact mul_ne_zero (by exact_mod_cast hj)
      (mul_ne_zero (by exact_mod_cast (show 2*Real.pi ≠ 0 by positivity)) Complex.I_ne_zero)
  rw [ite_eq_right hj, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => Complex.exp (z j*t)/z j) (Complex.exp (z j*x)) x := by
    convert (((hasDerivAt_id' x).ofReal_comp.const_mul (z j)).cexp.div_const (z j)) using 1
    simp [hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [z, Complex.exp_int_mul_two_pi_mul_I]

lemma orth (k : V K) : (∫ x, χ k x ∂μ K) = if k=0 then 1 else 0 := by
  have he : χ k = fun x : X K => ∏ i, Complex.exp (z (k i)*x i) := by
    ext1 x
    rw [← Complex.exp_sum]
    unfold χ
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, Finset.mul_sum, z]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [he, μ, volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp (z (k i)*(t:ℂ)))]
  simp only [Pi.zero_apply, mono, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const_one]
  simp [funext_iff]

theorem recover (v : ℕ → V K) (S : Finset ℕ) (k : V K) :
    let f := fun x => ∑ n ∈ S, χ (v n) x / (Real.sqrt n:ℂ)
    let ψ := fun x => f x / star (f x)
    let C := fun l => ∫ x, ψ x * star (χ l x) ∂μ K
    (∑ n ∈ S, C (k+v n)/(Real.sqrt n:ℂ)) =
      (∑ n ∈ S, if v n = k then (1:ℂ)/(Real.sqrt n:ℂ) else 0) := by
  intro f ψ C
  have hf : Continuous f := by
    exact continuous_finsetSum _ (fun n _ => (contχ (v n)).div_const _)
  have hi (l : V K) : Integrable (fun x => ψ x * star (χ l x)) (μ K) := by
    have hc : Integrable (fun _ : X K => (1:ℝ)) (μ K) :=
      integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    apply hc.mono'
    · exact ((hf.measurable.div hf.star.measurable).mul
        (contχ l).star.measurable).aestronglyMeasurable
    · filter_upwards with x
      by_cases h : f x = 0
      · simp [ψ,h]
      simp [ψ,normχ,h]
  let L := fun n x => ψ x * star (χ (k+v n) x)/(Real.sqrt n:ℂ)
  let R := fun n x => χ (v n-k) x/(Real.sqrt n:ℂ)
  have eq (x : X K) : (∑ n ∈ S, L n x) = ∑ n ∈ S, R n x := by
    calc
      _ = (ψ x * star (χ k x)) * star (f x) := by
        simp only [f, star_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        simp only [L, mulχ, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
        ring
      _ = f x * star (χ k x) := by
        rw [mul_right_comm]
        by_cases h : f x = 0
        · simp [h]
        rw [show ψ x = f x/star (f x) from rfl, div_mul_cancel₀ _ (star_ne_zero.mpr h)]
      _ = _ := by
        simp only [f, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        unfold R
        rw [subχ]
        ring
  have hL (n : ℕ) : Integrable (L n) (μ K) := (hi _).div_const _
  have hR (n : ℕ) : Integrable (R n) (μ K) :=
    ((contχ _).div_const _).continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ x, ∑ n ∈ S, L n x ∂μ K := by
      rw [integral_finsetSum S (fun n _ => hL n)]
      simp only [L,integral_div,C]
    _ = ∫ x, ∑ n ∈ S, R n x ∂μ K := by simp_rw [eq]
    _ = _ := by
      rw [integral_finsetSum S (fun n _ => hR n)]
      simp only [R, integral_div, orth, sub_eq_zero]
      apply Finset.sum_congr rfl
      intro n _
      split <;> simp
end
 
end Torus93

theorem Conjectures.TriangleLogSaving.Am93b : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ K : ℕ, 2 ≤ K →
 let X := Fin K → ℝ
 let V := Fin K → ℤ
 let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
 let v := fun (n : ℕ) (i : Fin K) => (n.factorization (i.val+1):ℤ)
 let χ := fun (k : V) (x : X) => e (2*Real.pi*∑ i, (k i:ℝ)*x i)
 let I := Finset.Icc 1 K
 let f := fun x => ∑ n ∈ I, χ (v n) x / (Real.sqrt n:ℂ)
 let ψ := fun x => f x / star (f x)
 let C := fun k => ∫ x, ψ x * star (χ k x) ∂μ

 ∀ k : V, (∑ n ∈ I, C (k+v n)/(Real.sqrt n:ℂ)) =
 (∑ n ∈ I, if v n = k then (1:ℂ)/(Real.sqrt n:ℂ) else 0)) := by
  intro e K _ X V μ v χ I f ψ C k
  exact Torus93.recover v I k
