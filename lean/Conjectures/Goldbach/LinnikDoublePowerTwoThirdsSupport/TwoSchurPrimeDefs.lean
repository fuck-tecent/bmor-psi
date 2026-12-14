import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurMinor
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDetectDefs

/- TwoSchurFejer -/
section

/-! Fejér expansion for a paired test. Adapted from kronos-00,
LinnikK3GrhOutsideL2Mass.BadMinorArc, weightedModeTest and boxMode_lowRows.
We pair with an independent signal on the real interval. -/
namespace Lin2.Schur
open Finset MeasureTheory
open LinnikK3Outside.BadMinorArc (T boxKernel fejer tent tent_range fejer_expansion
  fejer_nonneg fejer_continuous)
open scoped ComplexConjugate
noncomputable section

variable {A : Set ℝ}

def allModes (M : ℕ) := LinnikK3Outside.BadMinorArc.band (2*M)

def test (Z : ℕ) (c : ℕ → ℝ → ℂ) (r : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Ico Z (2*Z), c n x * fourier (r*(n:ℤ)) (x : T)

theorem test_cont (Z : ℕ) (c : ℕ → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) (r : ℤ) :
    Continuous (test Z c r) :=
  continuous_finsetSum _ (fun n _ => (hc n).mul ((fourier _).continuous.comp
    (AddCircle.continuous_mk' 1)))

private theorem fourier_sub_smul (r a b : ℤ) (x y : T) :
    fourier r (a • x - b • y) =
      fourier (r*a) x * fourier (-(r*b)) y := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, smul_smul,
    AddCircle.toCircle_add, Circle.coe_mul, neg_zsmul]

def gram (M Z : ℕ) (c : ℕ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ Ico Z (2*Z), ∑ j ∈ Ico Z (2*Z),
    (c n p.1 * conj (c j p.2)) * (fejer (2*M) ((n:ℤ) • (p.1:T) - (j:ℤ) • (p.2:T)) : ℂ)

theorem gram_cont (M Z : ℕ) (c : ℕ → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) :
    Continuous (gram M Z c) := by
  unfold gram
  refine continuous_finsetSum _ (fun n _ => continuous_finsetSum _ (fun j _ => ?_))
  exact (((hc n).comp continuous_fst).mul (Complex.continuous_conj.comp
    ((hc j).comp continuous_snd))).mul
    (Complex.continuous_ofReal.comp ((fejer_continuous (2*M)).comp (by fun_prop)))

theorem gram_eq (ha : A ⊆ line) (M Z : ℕ) (c : ℕ → ℝ → ℂ)
    (hc : ∀ n, Continuous (c n)) :
    ((∑ r ∈ allModes M, tent (2*M) r * ‖∫ x in A, test Z c r x‖^2 : ℝ) : ℂ) =
      ∫ p, gram M Z c p ∂((volume.restrict A).prod (volume.restrict A)) := by
  let μ : Measure ℝ := volume.restrict A
  let H (r : ℤ) (p : ℝ × ℝ) := (tent (2*M) r : ℂ) * (test Z c r p.1 * conj (test Z c r p.2))
  have hH (r : ℤ) : Continuous (H r) := by
    exact continuous_const.mul (((test_cont Z c hc r).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((test_cont Z c hc r).comp continuous_snd)))
  have hRow (r : ℤ) : ((tent (2*M) r * ‖∫ x in A, test Z c r x‖^2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, H r p ∂(μ.prod μ) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    dsimp only [H]
    rw [integral_const_mul,
      integral_prod_mul (test Z c r) (fun y => conj (test Z c r y)), integral_conj]
    unfold μ
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun r _ => int_pair ha ha (hH r))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have hpoint (r : ℤ) (n j : ℕ) :
      ((tent (2*M) r : ℂ) * ((c n p.1 * fourier (r*(n:ℤ)) (p.1:T)) *
        conj (c j p.2 * fourier (r*(j:ℤ)) (p.2:T)))) =
      (c n p.1 * conj (c j p.2)) *
        ((tent (2*M) r : ℂ) * fourier r ((n:ℤ) • (p.1:T) - (j:ℤ) • (p.2:T))) := by
    rw [map_mul, ← fourier_neg, fourier_sub_smul]
    ring
  have hrow (r : ℤ) : H r p =
      ∑ n ∈ Ico Z (2*Z), ∑ j ∈ Ico Z (2*Z), ((tent (2*M) r : ℂ) *
        ((c n p.1 * fourier (r*(n:ℤ)) (p.1:T)) * conj (c j p.2 * fourier (r*(j:ℤ)) (p.2:T)))) := by
    unfold H test
    rw [map_sum, sum_mul]
    simp only [mul_sum]
  simp only [hrow, gram, fejer_expansion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact sum_congr rfl (fun r _ => hpoint r n j)

def quad (M Z : ℕ) (f : ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  kernel M Z p.1 p.2 * (‖f p.1‖ * ‖f p.2‖)

theorem quad_cont (M Z : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (quad M Z f) :=
  (kernel_cont M Z).mul ((hf.norm.comp continuous_fst).mul (hf.norm.comp continuous_snd))

theorem gram_le (ha : A ⊆ line) (M Z : ℕ) (c : ℕ → ℝ → ℂ)
    (hc : ∀ n, Continuous (c n)) {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ n ∈ Ico Z (2*Z), ∀ x, ‖c n x‖ ≤ ‖f x‖) :
    (∑ r ∈ allModes M, tent (2*M) r * ‖∫ x in A, test Z c r x‖^2) ≤
      ∫ p, quad M Z f p ∂((volume.restrict A).prod (volume.restrict A)) := by
  have hG := int_pair ha ha (gram_cont M Z c hc)
  have hrepr := congrArg Complex.re (gram_eq ha M Z c hc)
  have heq : (∫ p, gram M Z c p ∂((volume.restrict A).prod (volume.restrict A))).re =
      ∫ p, (gram M Z c p).re ∂((volume.restrict A).prod (volume.restrict A)) :=
    (integral_re hG).symm
  rw [Complex.ofReal_re, heq] at hrepr
  rw [hrepr]
  refine integral_mono (int_pair ha ha (Complex.continuous_re.comp (gram_cont M Z c hc))) (int_pair ha ha (quad_cont M Z hf))
    fun p => ?_
  refine (Complex.re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  unfold quad kernel boxKernel
  simp only [sum_mul]
  apply sum_le_sum
  intro n hn
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro j hj
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejer_nonneg ..), Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb n hn _) (hb j hj _) (norm_nonneg _) (norm_nonneg _)) (fejer_nonneg ..)

theorem tent_pad {M : ℕ} (hM : 0 < M) (V : ℤ → ℂ) :
    (∑ k ∈ Icc 1 M, ‖V (k:ℤ)‖ ^ 2) ≤
    2 * ∑ r ∈ allModes M, tent (2*M) r * ‖V r‖ ^ 2 := by
  let I := Icc 1 M
  let g : ℕ → ℤ := fun k => (k:ℤ)
  have hg : Function.Injective g := by intro u v huv; dsimp [g] at huv; omega
  have hsub : I.image g ⊆ allModes M := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    exact LinnikK3Outside.BadMinorArc.mem_band.mpr (by dsimp [g]; omega)
  let F : ℤ → ℝ := fun r => 2*(tent (2*M) r * ‖V r‖^2)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ I, F (g k) := by
      apply sum_le_sum
      intro k hk
      have hkp := mem_Icc.mp hk
      have hD : (0:ℝ) < ((2*M:ℕ):ℝ) := by positivity
      have ht' : (1/2:ℝ) ≤ tent (2*M) (g k) := by
        rw [tent, le_div_iff₀ hD]
        have h : M ≤ 2*M-(g k).natAbs := by dsimp [g]; omega
        have hh : (M:ℝ) ≤ ((2*M-(g k).natAbs : ℕ) : ℝ) := by exact_mod_cast h
        push_cast
        linarith
      change ‖V (g k)‖^2 ≤ 2*(tent (2*M) (g k) * ‖V (g k)‖^2)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    _ = ∑ r ∈ I.image g, F r := (sum_image hg.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (tent_range ..).1 (sq_nonneg _)))

end
end Lin2.Schur

end

/- TwoSchurPrimeDefs -/
section

/-! For short prime factors the multiplicity of a nonzero frequency
is at most its number of distinct prime divisors. -/
namespace Lin2
open Finset
noncomputable section

def Detector.primeCost {N : ℕ} {A : Set ℝ} (P : Detector N A) (Z : ℕ) : ℝ :=
  (Z:ℝ)^2 * ‖P.coeff 0‖ + ∑ h ∈ P.freq, (h.natAbs.primeFactors.card:ℝ) * ‖P.coeff h‖

theorem Detector.primeCost_nonneg {N : ℕ} {A : Set ℝ} (P : Detector N A) (Z : ℕ) :
    0 ≤ P.primeCost Z := by
  unfold Detector.primeCost
  positivity

end
end Lin2

end
