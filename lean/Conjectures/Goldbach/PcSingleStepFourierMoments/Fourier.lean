import Conjectures.Goldbach.PcSingleStepFourierMoments.Sin

noncomputable section
open Real Finset
open scoped ComplexConjugate InnerProductSpace
namespace PCMom

def e (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)
def K (m : ℕ) (x : ℝ) := (m:ℂ)⁻¹ * ∑ j ∈ range m, e (j*x)
def G (m : ℕ) (x : ℝ) := ‖K m x‖
def w (x : ℝ) := 1 + 1/5 * P (S x)
def W (m : ℕ) (x : ℝ) := P (G m x) * w x

theorem enorm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem eadd (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem epow (j : ℕ) (x : ℝ) : e (j*x) = e x ^ j := by
  rw [e,e,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring
theorem eint (j : ℤ) : e j = 1 := by
  rw [e,Complex.exp_eq_one_iff]
  refine ⟨j,?_⟩
  push_cast
  ring
theorem eper (x : ℝ) (k : ℤ) : e (x+k) = e x := by rw [eadd,eint,mul_one]
theorem ez : e 0 = 1 := by simpa using eint 0
theorem econj (x : ℝ) : conj (e x) = e (-x) := by
  simp [e,← Complex.exp_conj,map_ofNat]
theorem eh (x : ℝ) : ‖e x - 1‖ = 2*S x := by
  rw [e,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*π*x/2=π*x by ring,S]

theorem Kper (m : ℕ) (x : ℝ) (k : ℤ) : K m (x+k) = K m x := by
  unfold K
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_add,show (j:ℝ)*k = ((↑j*k:ℤ):ℝ) by push_cast; rfl,eper]

theorem Geq (m : ℕ) (x : ℝ) : G m x = (m:ℝ)⁻¹ * ‖∑ j ∈ range m, e (j*x)‖ := by
  rw [G,K,norm_mul,norm_inv,Complex.norm_natCast]
theorem gn (m : ℕ) (x : ℝ) : 0 ≤ G m x := norm_nonneg _
theorem gu (m : ℕ) (x : ℝ) : G m x ≤ 1 := by
  rw [Geq]
  have h := norm_sum_le (range m) (fun j => e (j*x))
  simp only [enorm,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹)).trans
    (inv_mul_le_one_of_le₀ le_rfl (by positivity))
theorem gz {m : ℕ} (hm : 0 < m) : G m 0 = 1 := by
  have h : (m:ℝ) ≠ 0 := by positivity
  simp [Geq,ez,h]
theorem gneg (m : ℕ) (x : ℝ) : G m (-x) = G m x := by
  have h : K m (-x) = conj (K m x) := by
    simp [K,map_sum,econj]
  rw [G,h,RCLike.norm_conj,G]
theorem sineK (m : ℕ) (x : ℝ) : G m x * S x = (m:ℝ)⁻¹ * S (m*x) := by
  have h : (∑ j ∈ range m, e (j*x)) * (e x - 1) = e (m*x) - 1 := by
    simp only [epow,geom_sum_mul]
  have hn := congrArg norm h
  rw [norm_mul,eh,eh] at hn
  rw [Geq]
  linear_combination (m:ℝ)⁻¹/2 * hn
theorem wper (x : ℝ) (k : ℤ) : w (x+k) = w x := by rw [w,w,speriod]
theorem Wper (m : ℕ) (x : ℝ) (k : ℤ) : W m (x+k) = W m x := by
  rw [W,W,G,G,Kper,wper]
theorem Wneg (m : ℕ) (x : ℝ) : W m (-x) = W m x := by
  rw [W,W,gneg,w,w,sneg]
theorem Wsplit (m : ℕ) (x : ℝ) : W m x = P (G m x) + P ((m:ℝ)⁻¹*S (m*x))/5 := by
  rw [W,w,← sineK,pmul (gn _ _) (sn _)]
  ring

def samples (b : ℕ) (t : ℝ) (f : ℝ → ℝ) := ∑ j ∈ range b, f ((j+t)/b)

theorem sample_shift {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, ∀ k : ℤ, f (x+k) = f x) (t : ℝ) (n : ℤ) :
    samples b (t+n) f = samples b t f := by
  have h : Function.Periodic (fun t => samples b t f) 1 := by
    intro y
    change samples b (y+1) f = samples b y f
    have he := sum_range_succ (fun j : ℕ => f (((j:ℝ)+y)/b)) b
    rw [sum_range_succ'] at he
    have h0 : (b:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_zero,zero_add,
      show ((b:ℝ)+y)/b = y/b + (↑(1:ℤ):ℝ) by push_cast; field_simp; ring, hf] at he
    unfold samples
    apply Eq.trans _ (add_right_cancel he)
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)]
  simpa [zsmul_eq_mul] using (h.zsmul n t)

theorem sample_split {b J L : ℕ} (hb : 0 < b) (h : J+1+L=b)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, ∀ k : ℤ, f (x+k) = f x) (t : ℝ) :
    samples b t f = f (t/b) +
      (∑ i ∈ range J, f (((i:ℝ)+1+t)/b)) +
      ∑ i ∈ range L, f ((t-((i:ℝ)+1))/b) := by
  unfold samples
  conv => lhs; arg 1; rw [← h]
  rw [sum_range_add,sum_range_succ',add_comm _ (f _), Nat.cast_zero,zero_add]
  congr 1
  · simp
  · rw [← sum_range_reflect (fun i => f (((↑(J+1+i:ℕ):ℝ)+t)/b)) L]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hh : (↑(J+1+(L-1-i):ℕ):ℝ)+t = t-((i:ℝ)+1)+b := by
      have he : J+1+(L-1-i)+i+1=b := by omega
      have h' := congrArg (Nat.cast (R:=ℝ)) he
      push_cast only [Nat.cast_add,Nat.cast_one] at h' ⊢
      linarith
    rw [hh,add_div,div_self (by positivity : (b:ℝ) ≠ 0)]
    simpa using hf ((t-((i:ℝ)+1))/b) 1

end PCMom
