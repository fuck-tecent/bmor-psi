import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
## Dirichlet series from Laplace transforms

For nonnegative coefficients we also use the converse to the usual Mellin
interchange. Finite sums have explicit gamma integrals, so their
integrals are bounded by the integral of the Laplace series. Conversely,
Fatou's lemma supplies integrability from summability of the integrals.

The complex interchange uses David Loeffler's `hasSum_mellin` from Mathlib's
`NumberTheory.LSeries.MellinEqDirichlet`.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace CesOsc

def mellTail (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * (f t : ℂ)

namespace LaplaceDirichlet

variable {b : ℕ → ℝ} {σ : ℝ} {f : ℝ → ℝ} {z : ℂ}

private def kernel (b : ℕ → ℝ) (σ : ℝ) (n : ℕ) (t : ℝ) :=
  t ^ (σ - 1) * (b n * Real.exp (-(n : ℝ) * t))

private lemma kernel_int (h0 : b 0 = 0) (hσ : 0 < σ) (n : ℕ) :
    IntegrableOn (kernel b σ n) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), kernel b σ n t) = Real.Gamma σ * (b n / (n : ℝ) ^ σ) := by
  by_cases hn : n = 0
  · have hk : kernel b σ 0 = fun _ => 0 := by ext; simp [kernel, h0]
    simp [hn, hk, h0]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : kernel b σ n =
      fun t : ℝ => b n * (t ^ (σ - 1) * Real.exp (-((n : ℝ) * t))) := by
    funext t
    simp only [kernel, neg_mul]
    ring
  rw [heq, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hn']
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := σ - 1) (by linarith) (p := 1) zero_lt_one hn'
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using h.const_mul (b n)
  · rw [one_div, Real.inv_rpow hn'.le, div_eq_mul_inv]
    ring

private lemma kernel_nonneg (hb : ∀ n, 0 ≤ b n) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ kernel b σ n t := by
  unfold kernel
  have := hb n
  positivity

/-- Positivity gives both directions of absolute convergence. -/
lemma integrable_iff (h0 : b 0 = 0) (hb : ∀ n, 0 ≤ b n)
    (hL : ∀ t : ℝ, 0 < t → HasSum (fun n => b n * Real.exp (-(n : ℝ) * t)) (f t))
    (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * f t) (Ioi 0) ↔
      Summable (fun n : ℕ => b n / (n : ℝ) ^ σ) := by
  let partialSum (S : Finset ℕ) (t : ℝ) := ∑ n ∈ S, kernel b σ n t
  have hi (S : Finset ℕ) : IntegrableOn (partialSum S) (Ioi 0) :=
    integrable_finsetSum S (fun n _ => (kernel_int h0 hσ n).1)
  have he (S : Finset ℕ) : (∫ t in Ioi (0 : ℝ), partialSum S t) =
      Real.Gamma σ * ∑ n ∈ S, b n / (n : ℝ) ^ σ := by
    unfold partialSum
    rw [integral_finsetSum S (fun n _ => (kernel_int h0 hσ n).1), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => (kernel_int h0 hσ n).2)
  have hf {t : ℝ} (ht : 0 < t) :
      HasSum (fun n => kernel b σ n t) (t ^ (σ - 1) * f t) :=
    (hL t ht).mul_left _
  have hg := Real.Gamma_pos_of_pos hσ
  have hnn (n : ℕ) : 0 ≤ b n / (n : ℝ) ^ σ :=
    div_nonneg (hb n) (by positivity)
  constructor
  · intro h
    apply summable_of_sum_le (c := (∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * f t) / Real.Gamma σ)
      hnn
    intro S
    rw [le_div_iff₀ hg, mul_comm, ← he S]
    refine setIntegral_mono_on (hi S) h measurableSet_Ioi (fun t ht => ?_)
    rw [← (hf ht).tsum_eq]
    exact (hf ht).summable.sum_le_tsum S (fun n _ => kernel_nonneg hb n ht)
  · intro hs
    refine integrable_of_tendsto (G := fun n => partialSum (Finset.range n))
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (hf ht).tendsto_sum_nat))
      (fun n => (hi _).aestronglyMeasurable) ?_
    let C := Real.Gamma σ * ∑' n : ℕ, b n / (n : ℝ) ^ σ
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal C)
      (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_)))
      ENNReal.ofReal_lt_top)
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi (Finset.range n))]
    apply ENNReal.ofReal_le_ofReal
    have hps {t : ℝ} (ht : 0 < t) : 0 ≤ partialSum (Finset.range n) t :=
      Finset.sum_nonneg (fun i _ => kernel_nonneg hb i ht)
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi
      (g := partialSum (Finset.range n)) (fun t ht => Real.norm_of_nonneg (hps ht)))) ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hnn i)) hg.le

lemma summable_dir_iff (h0 : b 0 = 0) (z : ℂ) :
    Summable (fun n : ℕ => (b n : ℂ) / (n : ℂ) ^ z) ↔
      Summable (fun n : ℕ => |b n| / (n : ℝ) ^ z.re) := by
  rw [← summable_norm_iff]
  apply summable_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, h0]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

lemma mell_eq (h0 : b 0 = 0)
    (hL : ∀ t : ℝ, 0 < t → HasSum (fun n => b n * Real.exp (-(n : ℝ) * t)) (f t))
    (hz : 0 < z.re) (hs : Summable (fun n : ℕ => |b n| / (n : ℝ) ^ z.re))
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (f t : ℂ)) (Ioi 0)) :
    mell01 f z + mellTail f z = Complex.Gamma z * dir b z := by
  have hM := hasSum_mellin (a := fun n => (b n : ℂ)) (p := fun n => (n : ℝ))
      (F := fun t => (f t : ℂ))
      (fun n => by
        by_cases hn : n = 0
        · exact Or.inl (by simp [hn, h0])
        · exact Or.inr (by exact_mod_cast Nat.pos_of_ne_zero hn))
      hz (fun t ht => by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
          Complex.ofRealCLM.hasSum (hL t ht))
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (Ioc_subset_Ioi_self)) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  unfold mell01 mellTail dir
  rw [← hsplit, ← tsum_mul_left]
  simpa only [mellin, smul_eq_mul, Complex.ofReal_natCast, mul_div_assoc] using hM.tsum_eq.symm

end LaplaceDirichlet
end CesOsc
