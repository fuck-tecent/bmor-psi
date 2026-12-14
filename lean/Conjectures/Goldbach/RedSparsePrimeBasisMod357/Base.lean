import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Defs
namespace Sparse
open Finset ZMod AddChar
noncomputable section

def ch {n : ℕ} [NeZero n] (j a : ZMod n) : ℂ := stdAddChar (a*j)
variable {n : ℕ} [NeZero n]
lemma orth (a : ZMod n) : ∑ j, ch j a = if a=0 then (n:ℂ) else 0 := by
  unfold ch
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)
lemma orth' {j : ZMod n} (hj : j ≠ 0) : ∑ a, ch j a = 0 := by
  simpa only [ch,mul_comm j,ite_eq_right hj] using orth j
lemma nc (j a : ZMod n) : ‖ch j a‖ = 1 := Circle.norm_coe _
lemma cz (a : ZMod n) : ch 0 a = 1 := by simp [ch]
lemma zc (a : ZMod n) : ch a 0 = 1 := by simp [ch]
lemma ca (j a b : ZMod n) : ch j (a+b) = ch j a * ch j b := by
  unfold ch
  rw [add_mul,map_add_eq_mul]

def X (B : Finset ℕ) (j : ZMod 5) (k : ZMod 7) : ℂ :=
  ∑ p ∈ B, ch j p * ch k p
def Y (B : Finset ℕ) (a : ZMod 5) (k : ZMod 7) : ℂ :=
  ∑ b : ZMod 7, (F B a b : ℂ) * ch k b
def C (B : Finset ℕ) (a : ZMod 5) : ℝ :=
  ∑ b : ZMod 7, (F B a b : ℝ)

lemma xzero (B : Finset ℕ) : X B 0 0 = (B.card:ℂ) := by simp [X,cz]
lemma yzero (B : Finset ℕ) (a : ZMod 5) : Y B a 0 = (C B a:ℂ) := by
  simp [Y,C,cz]
lemma xrow (B : Finset ℕ) (hb : ∀ p ∈ B, (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0)
    (k : ZMod 7) : ∑ j, X B j k = 0 := by
  unfold X
  rw [sum_comm]
  exact sum_eq_zero fun p hp => by rw [← sum_mul,orth,ite_eq_right (hb p hp).1,zero_mul]
lemma xcol (B : Finset ℕ) (hb : ∀ p ∈ B, (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0) :
    ∑ k, X B 0 k = 0 := by
  unfold X
  rw [sum_comm]
  exact sum_eq_zero fun p hp => by simp [cz,orth,(hb p hp).2]

lemma cells (B : Finset ℕ) (f : ZMod 5 → ZMod 7 → ℂ) :
    (∑ a, ∑ b, (F B a b : ℂ)*f a b) =
      ∑ pq ∈ (B ×ˢ B), f (↑(pq.1+pq.2 : ℕ)) (↑(pq.1+pq.2 : ℕ)) := by
  classical
  have h (a : ZMod 5) (b : ZMod 7) : (F B a b : ℂ)*f a b =
      ∑ pq ∈ (B ×ˢ B), if (↑(pq.1+pq.2 : ℕ):ZMod 5) = a ∧
        (↑(pq.1+pq.2 : ℕ):ZMod 7) = b then f a b else 0 := by
    simp only [← sum_filter,sum_const,nsmul_eq_mul,F]
    rfl
  simp_rw [h]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro pq _
  simp [ite_and]

lemma square_X (B : Finset ℕ) (j : ZMod 5) (k : ZMod 7) :
    X B j k ^ 2 = ∑ a, Y B a k*ch j a := by
  have h := cells B (fun a b => ch k b * ch j a)
  simp only [Y,sum_mul,mul_assoc]
  rw [h]
  simp only [X,sq,sum_mul,mul_sum,sum_product,Nat.cast_add,ca]
  refine sum_congr rfl ?_
  intro p hp
  refine sum_congr rfl ?_
  intro q hq
  ring
lemma sq0 (B : Finset ℕ) (j : ZMod 5) :
    X B j 0 ^ 2 = ∑ a, (C B a:ℂ)*ch j a := by
  simp only [square_X,yzero]
lemma mass (B : Finset ℕ) : ∑ a, C B a = (B.card:ℝ)^2 := by
  have h := sq0 B 0
  simp only [xzero,cz,mul_one] at h
  exact_mod_cast h.symm
end
end Sparse
