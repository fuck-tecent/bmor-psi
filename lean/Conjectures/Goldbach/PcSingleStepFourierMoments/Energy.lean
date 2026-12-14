import Conjectures.Goldbach.PcSingleStepFourierMoments.Fourier

noncomputable section
namespace PCMom
open Finset Real
open scoped ComplexConjugate InnerProductSpace

theorem e_ne {x : ℝ} (hx : 0 < |x|) (hx' : |x| < 1) : e x ≠ 1 := by
  intro h
  have he := eh x
  rw [h,sub_self,norm_zero] at he
  have hs : S x = S |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,sneg]
  rw [hs,S,abs_of_pos (sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right pi_pos hx'))] at he
  linarith [sin_pos_of_pos_of_lt_pi (by positivity : 0 < π*|x|)
    (mul_lt_of_lt_one_right pi_pos hx')]

theorem ortho {j k b : ℕ} (hj : j < b) (hk : k < b) (v : ℝ) :
    (∑ a ∈ range b, conj (e (j*((a+v)/b))) * e (k*((a+v)/b))) =
      if j = k then (b:ℂ) else 0 := by
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let x := ((k:ℝ)-j)/b
  have hc : ∀ a : ℕ, conj (e (j*((a+v)/b))) * e (k*((a+v)/b)) = e (x*v) * e x ^ a := by
    intro a
    rw [econj,← eadd,← epow,← eadd]
    congr 1
    dsimp [x]
    ring
  simp only [hc,← mul_sum]
  by_cases h : j = k
  · subst j
    simp [x,ez]
  rw [ite_eq_right h]
  have hne : (k:ℝ) ≠ j := by exact_mod_cast (Ne.symm h)
  have ht : |x| < 1 := by
    unfold x
    rw [abs_div,abs_of_pos hbp,div_lt_one hbp,abs_lt]
    have h1 : (j:ℝ) < b := by exact_mod_cast hj
    have h2 : (k:ℝ) < b := by exact_mod_cast hk
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]
  have hx : 0 < |x| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) hbp.ne')
  rw [geom_sum_eq (e_ne hx ht),← epow,
    show (b:ℝ)*x = ((↑k-↑j:ℤ):ℝ) by
      unfold x
      push_cast
      rw [mul_div_cancel₀ _ hbp.ne'],eint,sub_self,zero_div,mul_zero]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def transform (m : ℕ) (F : ℕ → H) (x : ℝ) := ∑ j ∈ range m, e (j*x) • F j
def T (m : ℕ) (F : ℕ → H) (x : ℝ) := (m:ℂ)⁻¹ • transform m F x
def energy (m : ℕ) (F : ℕ → H) := (m:ℝ)⁻¹ * ∑ j ∈ range m, ‖F j‖^2

theorem gram {b m : ℕ} (hm : m ≤ b) (F : ℕ → H) (v : ℝ) :
    (∑ a ∈ range b, ⟪transform m F ((a+v)/b), transform m F ((a+v)/b)⟫_ℂ) =
    (b:ℂ) * ∑ j ∈ range m, ⟪F j, F j⟫_ℂ := by
  simp only [transform,sum_inner]
  simp only [inner_sum,inner_smul_left]
  simp only [inner_smul_right,← mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,sum_eq_single j]
  · rw [← sum_mul,ortho ((mem_range.mp hj).trans_le hm) ((mem_range.mp hj).trans_le hm),ite_eq_left rfl]
  · intro k hk hne
    rw [← sum_mul,ortho ((mem_range.mp hj).trans_le hm) ((mem_range.mp hk).trans_le hm),
      ite_eq_right hne.symm,zero_mul]
  · exact fun h => (h hj).elim

theorem parseval {b m : ℕ} (hm : m ≤ b) (F : ℕ → H) (v : ℝ) :
    samples b v (fun x => ‖T m F x‖^2) = ((b:ℝ)/m) * energy m F := by
  have h := gram hm F v
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hr : (∑ a ∈ range b, ‖transform m F ((a+v)/b)‖^2) =
      (b:ℝ) * ∑ j ∈ range m, ‖F j‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  simp only [samples,T,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,← mul_sum,hr,energy]
  ring

theorem gsumSq {b m : ℕ} (hm : m ≤ b) (hp : 0 < m) (v : ℝ) :
    samples b v (fun x => G m x ^ 2) = (b:ℝ)/m := by
  have h := parseval hm (fun _ => (1:ℂ)) v
  have h0 : (m:ℝ) ≠ 0 := by positivity
  simpa [G,K,T,transform,energy,smul_eq_mul,h0] using h

def pair (u v : H) (j : ℕ) := if Even j then u else v

omit [InnerProductSpace ℂ H] in
theorem pair_sum (u v : H) (n : ℕ) :
    ∑ j ∈ range (2*n+1), ‖pair u v j‖^2 =
      (n:ℝ) * (‖u‖^2 + ‖v‖^2) + ‖u‖^2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    have h1 : ¬ Even (2*n+1) := by simp
    have h2 : Even (2*n+1+1) := ⟨n+1,by omega⟩
    rw [pair,pair,ite_eq_left h2,ite_eq_right h1]
    push_cast
    ring

def U (u v : H) := (2:ℂ)⁻¹ • (u+v)
def V (u v : H) := (2:ℂ)⁻¹ • (u-v)

theorem uvBound {m : ℕ} (hm : Odd m) (u v : H) :
    (m-1:ℝ)*(‖U u v‖^2+‖V u v‖^2) ≤ (m:ℝ)*energy m (pair u v) ∧
    (m:ℝ)*energy m (pair u v) ≤ (m+1:ℝ)*(‖U u v‖^2+‖V u v‖^2) := by
  obtain ⟨n,rfl⟩ := hm
  rw [energy,mul_inv_cancel_left₀ (by positivity : (↑(2*n+1:ℕ):ℝ) ≠ 0),pair_sum]
  simp only [U,V,norm_smul,norm_inv,Complex.norm_ofNat,mul_pow]
  push_cast
  have h := parallelogram_law_with_norm ℂ u v
  constructor <;> nlinarith only [h,congrArg (fun z : ℝ => (n:ℝ)*z) h,sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem pair_eq (u v : H) (j : ℕ) : pair u v j = U u v + e (j*(1/2:ℝ)) • V u v := by
  have he : e (1/2) = -1 := by
    rw [e,show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
  rw [epow,he,pair,U,V]
  rcases Nat.even_or_odd j with h|h
  · rw [ite_eq_left h,h.neg_one_pow,one_smul,← smul_add]
    rw [add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_one_pow,neg_one_smul,← sub_eq_add_neg,← smul_sub]
    rw [show u+v-(u-v)=v+v by abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem twoK (m : ℕ) (u v : H) (x : ℝ) :
    T m (pair u v) x = K m x • U u v + K m (x+1/2) • V u v := by
  simp only [T,transform,pair_eq,smul_add,sum_add_distrib,K,
    mul_smul,sum_smul,mul_add,eadd]

end PCMom
