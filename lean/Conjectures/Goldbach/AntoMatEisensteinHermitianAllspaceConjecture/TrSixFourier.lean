import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSix

namespace TrSix

open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {M : ℕ} [NeZero M]

def phase (r : ZMod M) (x : ℤ) : ℂ := ZMod.stdAddChar (-(r * (x : ZMod M)))

def raw (T : ℕ) (a b c : ℤ) (r : ZMod M) : ℂ :=
  ∑ t ∈ range T, phase r (a*(t:ℤ)^2+b*(t:ℤ)+c)

def wave (T : ℕ) (a b c : ℤ) (r : ZMod M) : ℂ := raw T a b c r / (T:ℂ)

lemma phase_add (r : ZMod M) (x y : ℤ) :
    phase r x * phase r y = phase r (x+y) := by
  unfold phase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

lemma phase_sub (r : ZMod M) (x y : ℤ) :
    phase r x * conj (phase r y) = phase r (x-y) := by
  rw [sub_eq_add_neg,← phase_add]
  congr 1
  unfold phase
  rw [Int.cast_neg,mul_neg,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  simp

lemma orthogonality (x : ℤ) (hx : x.natAbs < M) :
    (∑ r : ZMod M, phase r x) = if x = 0 then (M:ℂ) else 0 := by
  by_cases he : x = 0
  · simp [phase,he,ZMod.card]
  simp only [he, ↓reduceIte]
  have hx' : (x : ZMod M) ≠ 0 := by
    intro h
    apply he
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x M).mp h) (by simpa using hx)
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M (neg_ne_zero.mpr hx'))
  refine Eq.trans (sum_congr rfl ?_) h
  intro r _
  rw [AddChar.mulShift_apply,phase,mul_comm r,neg_mul]

lemma raw_cube (T : ℕ) (a b c : ℤ) (r : ZMod M) :
    (raw T a b c r)^3 = ∑ x ∈ cube T, phase r (val a b x + 3*c) := by
  unfold raw cube
  rw [sum_pow']
  apply sum_congr rfl
  intro x _
  rw [Fin.prod_univ_three,phase_add,phase_add,val,Fin.sum_univ_three]
  congr 1
  ring

lemma raw_six (T : ℕ) (a b c : ℤ) (r : ZMod M) :
    (‖raw T a b c r‖ ^ 6 : ℝ) = (∑ z ∈ cube T ×ˢ cube T,
      phase r (val a b z.1 - val a b z.2) : ℂ) := by
  rw [show 6 = 3*2 by rfl,pow_mul,← norm_pow,Complex.ofReal_pow,← Complex.mul_conj',
    raw_cube,map_sum,sum_mul_sum,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [phase_sub,add_sub_add_right_eq_sub]

lemma val_size {T : ℕ} {x : Vec} (hx : x ∈ cube T) (a b : ℤ) :
    (val a b x).natAbs ≤ 3*(a.natAbs*T^2+b.natAbs*T) := by
  have bound (i : Fin 3) : (a*(x i : ℤ)^2+b*(x i : ℤ)).natAbs ≤
      a.natAbs*T^2+b.natAbs*T := by
    have hi := (mem_range.mp (Fintype.mem_piFinset.mp hx i)).le
    have h1 : (a*(x i : ℤ)^2).natAbs ≤ a.natAbs*T^2 := by
      rw [Int.natAbs_mul,pow_two,Int.natAbs_mul,Int.natAbs_natCast,pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi)
    have h2 : (b*(x i : ℤ)).natAbs ≤ b.natAbs*T := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ hi
    omega
  rw [val,Fin.sum_univ_three]
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  omega

lemma raw_moment (T : ℕ) (a b c : ℤ) (hM : 6*(a.natAbs*T^2+b.natAbs*T) < M) :
    (∑ r : ZMod M, ‖raw T a b c r‖^6) = ((pairs T a b).card : ℝ) * M := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [raw_six]
  rw [sum_comm]
  have hsum : ((pairs T a b).card : ℂ) * M =
      ∑ z ∈ cube T ×ˢ cube T, if val a b z.1 = val a b z.2 then (M : ℂ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [hsum]
  apply sum_congr rfl
  intro z hz
  have h1 := val_size (mem_product.mp hz).1 a b
  have h2 := val_size (mem_product.mp hz).2 a b
  rw [orthogonality _ (by omega)]
  simp only [sub_eq_zero]

theorem sixth (T : ℕ) (a b c : ℤ) (ha : a ≠ 0) (hT : 0 < T)
    (hM : 6*(a.natAbs*T^2+b.natAbs*T) < M) :
    (∑ r : ZMod M, ‖wave T a b c r‖^6) ≤ 10000*(M:ℝ)/(T:ℝ)^2 := by
  simp only [wave,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [raw_moment T a b c hM]
  have hcount : ((pairs T a b).card : ℝ) ≤ 10000*(T:ℝ)^4 := by
    have h : (pairs T a b).card ≤ 10000*T^4 := count T a b ha
    exact_mod_cast h
  calc
    _ ≤ (10000*(T:ℝ)^4*M)/T^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)
    _ = _ := by have := (show (0:ℝ) < T by exact_mod_cast hT); field_simp

end
end TrSix
