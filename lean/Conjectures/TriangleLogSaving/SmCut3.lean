import Mathlib

/- Fourier orthogonality on the unit cube gives both moments.
At z = -I*K the n=1 term dominates the finite tail, so the zero set on
a compact real segment is finite by analyticity. -/
section


open MeasureTheory Complex
open scoped ComplexConjugate
namespace MC3Torus

noncomputable section
variable {K : ℕ}
abbrev X (K : ℕ) := Fin (K+1) → ℝ
def cube (K : ℕ) := Set.Icc (0 : X K) (fun _ => 1)
def wave (a : Fin (K+1) → ℕ) (x : X K) : ℂ :=
  Complex.exp (I * ((∑ p : Fin (K+1), (a p : ℝ) * (2*Real.pi*x p) : ℝ) : ℂ))

theorem wc (a : Fin (K+1) → ℕ) : Continuous (wave a) := by
  unfold wave
  fun_prop

theorem wave_zero (x : X K) : wave 0 x = 1 := by
  simp [wave]

def factor (m n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((((m:ℂ)-(n:ℂ))*(2*Real.pi*I))*x)

theorem factor_mean (m n : ℕ) :
    (∫ x in Set.Icc (0:ℝ) 1, factor m n x) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    simp [factor, Real.volume_real_Icc]
  have hc : (m:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd : ((m:ℂ)-(n:ℂ))*(2*Real.pi*I) ≠ 0 := by
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [ite_eq_right h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold factor
  rw [integral_exp_mul_complex hd]
  simp [sub_mul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I]

theorem pair_factor (a b : Fin (K+1) → ℕ) (x : X K) :
    wave a x * conj (wave b x) = ∏ p, factor (a p) (b p) (x p) := by
  unfold wave factor
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

theorem orth (a b : Fin (K+1) → ℕ) :
    (∫ x in cube K, wave a x * conj (wave b x)) = if a = b then 1 else 0 := by
  classical
  simp_rw [pair_factor]
  unfold cube
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i => factor (a i) (b i))]
  simp only [Pi.zero_apply, factor_mean]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext h)
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem mass (K : ℕ) (u : ℂ) : (∫ _x in cube K, u) = u := by
  have h := orth (K:=K) 0 0
  simp only [wave_zero, map_one, mul_one, ↓reduceIte] at h
  simpa only [mul_one] using (integral_const_mul (μ:=volume.restrict (cube K)) u
      (fun _ => (1:ℂ))).trans (congrArg (u * ·) h)

theorem energy (S : Finset ℕ) (a : ℕ → Fin (K+1) → ℕ) (v : ℕ → ℂ)
    (ha : Set.InjOn a (↑S : Set ℕ)) :
    (∫ x in cube K, ‖∑ n ∈ S, v n * wave (a n) x‖^2) = ∑ n ∈ S, ‖v n‖^2 := by
  classical
  let B (i j : ℕ) (x : X K) := (v i * conj (v j)) * (wave (a i) x * conj (wave (a j) x))
  have hB (i j : ℕ) : Continuous (B i j) := by
    unfold B
    exact continuous_const.mul ((wc _).mul (wc _).star)
  have hpoint (x : X K) : ((‖∑ i ∈ S, v i * wave (a i) x‖^2 : ℝ) : ℂ)
      = ∑ i ∈ S, ∑ j ∈ S, B i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold B
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hpoint]
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun i _ => (show Continuous (fun x => ∑ j ∈ S, B i j x) from
    continuous_finsetSum _ (fun j _ => hB i j)).integrableOn_Icc)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun j _ => (hB i j).integrableOn_Icc)]
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold B
    rw [integral_const_mul, orth, ite_eq_left rfl, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro j hj hne
    have hd : a i ≠ a j := fun h => hne (ha hi hj h).symm
    unfold B
    rw [integral_const_mul, orth, ite_eq_right hd, mul_zero]

end
end MC3Torus
end

namespace MC3Torus.Dirichlet
noncomputable section
open MeasureTheory Finset Complex

variable {K : ℕ}

def label (K n : ℕ) : Fin (K+1) → ℕ := fun p => n.factorization p.val

lemma label_inj (K : ℕ) : Set.InjOn (label K) (↑(Icc 1 K) : Set ℕ) := by
  intro n hn m hm he
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
  apply Nat.factorization_inj (show n ≠ 0 by omega) (show m ≠ 0 by omega)
  ext p
  by_cases hp : p ≤ K
  · exact congrFun he ⟨p, by omega⟩
  rw [Nat.factorization_eq_zero_of_lt (show n < p by omega),
    Nat.factorization_eq_zero_of_lt (show m < p by omega)]

def W (n : ℕ) (z : ℂ) : ℂ := (n:ℂ) ^ (-1/2 - I*z)

def P (x : X K) (z : ℂ) : ℂ := ∑ n ∈ Icc 1 K, wave (label K n) x * W n z

lemma derive (x : X K) (z : ℂ) :
    HasDerivAt (P x) (∑ n ∈ Icc 1 K, wave (label K n) x * (W n z * log (n:ℂ) * (-I))) z := by
  apply HasDerivAt.fun_sum
  intro n hn
  have hp : 1 ≤ n := (mem_Icc.mp hn).1
  have hz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : HasDerivAt (fun w : ℂ => -1/2-I*w) (-I) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul I).const_sub (-1/2)
  exact (hd.const_cpow (Or.inl hz)).const_mul _

lemma w_sq (n : ℕ) (hn : 1 ≤ n) (u : ℝ) : ‖W n u‖ ^ 2 = 1 / (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [W, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
    ← Real.rpow_mul_natCast hp.le]
  have h : (-1/2 - I*(u:ℂ)).re * ((2:ℕ):ℝ) = -1 := by
    simp
  rw [h,Real.rpow_neg_one,one_div]

lemma d_sq (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    ‖W n u * log (n:ℂ) * (-I)‖ ^ 2 = Real.log (n:ℝ)^2 / (n:ℝ) := by
  rw [norm_mul,norm_neg,Complex.norm_I,mul_one,norm_mul,mul_pow,w_sq n hn u,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity),
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem mean (K : ℕ) (u : ℝ) :
    (∫ x in cube K, ‖P x u‖ ^ 2) = ∑ n ∈ Icc 1 K, 1/(n:ℝ) := by
  have he (x : X K) : P x u = ∑ n ∈ Icc 1 K, W n u * wave (label K n) x :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [he]
  rw [energy _ _ _ (label_inj K)]
  exact sum_congr rfl (fun n hn => w_sq n (mem_Icc.mp hn).1 u)

theorem derivative_mean (K : ℕ) (u : ℝ) :
    (∫ x in cube K, ‖deriv (P x) u‖ ^ 2) = ∑ n ∈ Icc 1 K, Real.log (n:ℝ)^2 / (n:ℝ) := by
  have he (x : X K) : deriv (P x) u =
      ∑ n ∈ Icc 1 K, (W n u * log (n:ℂ) * (-I)) * wave (label K n) x :=
    (derive x u).deriv.trans (sum_congr rfl (fun _ _ => mul_comm _ _))
  simp_rw [he]
  rw [energy _ _ _ (label_inj K)]
  exact sum_congr rfl (fun n hn => d_sq n (mem_Icc.mp hn).1 u)
end
end MC3Torus.Dirichlet


namespace MC3Torus.Dirichlet
noncomputable section
open MeasureTheory Finset Complex

variable {K : ℕ}

private lemma witness (hK : 2 ≤ K) (x : X K) :
    P x (-I*(K:ℂ)) ≠ 0 := by
  let z := -I*(K:ℂ)
  let f := fun n : ℕ => wave (label K n) x * W n z
  let S := (Icc 1 K).erase 1
  have hne : 1 ∈ Icc 1 K := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hc : S.card ≤ K := by
    unfold S
    rw [card_erase_of_mem hne,Nat.card_Icc]
    omega
  have hnorm (n : ℕ) : ‖f n‖ = ‖W n z‖ := by
    unfold f
    rw [norm_mul]
    simp only [wave,norm_exp_I_mul_ofReal,one_mul]
  have h1 : ‖f 1‖ = 1 := by simp [hnorm,W]
  have hlt (n : ℕ) (hn : n ∈ S) : ‖f n‖ ≤ ((2:ℝ)^K)⁻¹ := by
    obtain ⟨hn1,hn2⟩ := mem_erase.mp hn
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := mem_Icc.mp hn2; omega)
    have hp : (0:ℝ) < n := by linarith
    rw [hnorm,W,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp]
    have he : (-1/2 - I*z).re ≤ -(K:ℝ) := by
      unfold z
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ)) he).trans ?_
    have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) h2
      (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) K))
    rwa [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast] at hh
  have hs : ‖∑ n ∈ S, f n‖ < 1 := by
    have hh : (K:ℝ) < (2:ℝ)^K := by exact_mod_cast Nat.lt_two_pow_self (n:=K)
    have hh' : (S.card:ℝ) < (2:ℝ)^K := lt_of_le_of_lt (by exact_mod_cast hc) hh
    refine lt_of_le_of_lt ((norm_sum_le S f).trans (sum_le_card_nsmul _ _ _ hlt)) ?_
    rw [nsmul_eq_mul,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
    exact hh'
  intro he
  have hsum : (∑ n ∈ S, f n) + f 1 = 0 := (sum_erase_add _ f hne).trans he
  rw [eq_neg_of_add_eq_zero_left hsum,norm_neg,h1] at hs
  exact lt_irrefl _ hs

theorem zeros (hK : 2 ≤ K) (x : X K) (t l : ℝ) :
    volume {y ∈ Set.Icc t (t+l) | P x (y:ℂ) = 0} = 0 := by
  have hd : Differentiable ℂ (P x) := fun z => (derive x z).differentiableAt
  have ha : AnalyticOnNhd ℂ (P x) Set.univ := fun z _ => hd.analyticAt z
  have hc := ha.preimage_zero_mem_codiscreteWithin (witness hK x)
    (Set.mem_univ _) isConnected_univ
  have hk := (isCompact_Icc (a:=t) (b:=t+l)).image Complex.continuous_ofReal
  have hf := hk.finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono (Set.subset_univ _)) hc)
  apply Set.Countable.measure_zero
  refine (hf.countable.preimage Complex.ofReal_injective).mono ?_
  intro y hy
  exact ⟨⟨y,hy.1,rfl⟩,fun h => h hy.2⟩
end
end MC3Torus.Dirichlet

theorem Conjectures.TriangleLogSaving.SmCut3 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (K : ℕ) (u t l : ℝ), 2 ≤ K → 0 < l →
  let X := Fin (K + 1) → ℝ
  let B : Set X := Set.Icc (0 : X) (fun _ => 1)
  let F : X → ℂ → ℂ := fun x z =>
    ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K + 1),
      (n.factorization p.val : ℝ) * (2 * Real.pi * x p)) * (n : ℂ) ^ (-1 / 2 - Complex.I * z)
  (∫ x in B, ‖F x (u : ℂ)‖ ^ 2) = (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) ∧
  (∫ x in B, ‖deriv (F x) (u : ℂ)‖ ^ 2) = (∑ n ∈ Finset.Icc 1 K, (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ∧
  (∀ x : X, MeasureTheory.volume {y ∈ Set.Icc t (t + l) | F x (y : ℂ) = 0} = 0)) := by
  intro e K u t l hK _ X B F
  exact ⟨MC3Torus.Dirichlet.mean K u,MC3Torus.Dirichlet.derivative_mean K u,
    fun x => MC3Torus.Dirichlet.zeros hK x t l⟩
