import Mathlib

namespace Sesame7.Bass
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix

variable {N D : ℕ}

abbrev V (N : ℕ) := Fin N → ℂ
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def ip (x y : V N) : ℝ := (star x ⬝ᵥ y).re
def q (x : V N) := ip x x

lemma ip_sum (x : V N) (y : Fin D → V N) :
    ip x (∑ i, y i) = ∑ i, ip x (y i) := by
  simp only [ip,dotProduct_sum,Complex.re_sum]

lemma sym (x y : V N) : ip x y = ip y x := by
  rw [ip,ip,Matrix.star_dotProduct,Complex.star_def,Complex.conj_re]

lemma symmA {A : M N} (h : A.IsHermitian) (x y : V N) :
    ip x (A *ᵥ y) = ip (A *ᵥ x) y := by
  rw [ip,ip,star_mulVec,h.eq,dotProduct_mulVec]

lemma ip_scale (r : ℝ) (x y : V N) : ip x ((r:ℂ) • y) = r * ip x y := by
  rw [ip,ip,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]

lemma scale_ip (r : ℝ) (x y : V N) : ip ((r:ℂ) • x) y = r * ip x y := by
  rw [sym,ip_scale,sym]

lemma ip_sub (x y z : V N) : ip x (y-z) = ip x y - ip x z := by
  rw [ip,ip,ip,dotProduct_sub,Complex.sub_re]

lemma sub_ip (x y z : V N) : ip (x-y) z = ip x z - ip y z := by
  rw [sym, ip_sub, sym z x, sym z y]

lemma q_scale (r : ℝ) (x : V N) : q ((r:ℂ) • x) = r^2 * q x := by
  rw [q,q,scale_ip,ip_scale,sq,mul_assoc]

lemma q_sub (x y : V N) : q (x-y) = q x - 2*ip x y + q y := by
  rw [q,q,q,sub_ip,ip_sub,ip_sub,sym y x]
  ring

lemma q_eq (x : V N) : q x = ∑ i, ‖x i‖^2 := by
  unfold q ip
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (conj (x i) * x i).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma q_nonneg (x : V N) : 0 ≤ q x := by
  rw [q_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma q_pos {x : V N} (hx : x ≠ 0) : 0 < q x := by
  have h := (show (1:M N).PosDef from Matrix.PosDef.one).re_dotProduct_pos hx
  rw [one_mulVec] at h
  exact h

lemma q_neg (x : V N) : q (-x) = q x := by simp [q_eq]

lemma proj {E : M N} (h : E.IsHermitian) (he : E * E = E) (v : V N) :
    q (E *ᵥ v) ≤ q v := by
  have a : ip v (E *ᵥ v) = q (E *ᵥ v) := by
    unfold q
    rw [← symmA h, mulVec_mulVec, he]
  have b := q_nonneg (v - E *ᵥ v)
  rw [q_sub,a] at b
  linarith

lemma unit_of_null {A : M N} (h : ∀ x, A *ᵥ x = 0 → x = 0) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  exact sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub, he,sub_self]))

end
end Sesame7.Bass
