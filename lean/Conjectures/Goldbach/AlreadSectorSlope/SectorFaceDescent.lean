import Conjectures.Goldbach.AlreadSectorSlope.SectorFaceShift

/-!
# 根重数控制的字典序归纳

秩由最高层的最小横指数和当前扇带指数构成。
对整数幂平移，首项不增且扇带指数减小。
对倒数幂变换，在非零根处可扣除最低幂因子，给出更强的根重数上界，
使首项严格下降。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P Q : Poly} {r n k M R d A : ℕ} {c σ : ℤ}

/-- 非零实系数多项式在任一点的根重数不超过次数。 -/
theorem root_le {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    p.rootMultiplicity a ≤ p.natDegree := by
  have h := Polynomial.natDegree_le_of_dvd (p.pow_rootMultiplicity_dvd a) hp
  simpa [natDegree_pow] using h

/-- 在非零点的重数至多为最高和最低非零次数之差。 -/
theorem root_span {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    p.natTrailingDegree + p.rootMultiplicity a ≤ p.natDegree := by
  let i := p.natTrailingDegree
  have hd : X^i ∣ p := X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨q,he⟩ := hd
  have hn : X^i * q ≠ 0 := he ▸ hp
  have hr : rootMultiplicity a (X^i) = 0 := rootMultiplicity_eq_zero (by
    simp [Polynomial.IsRoot.def,ha])
  change i + p.rootMultiplicity a ≤ p.natDegree
  rw [he,rootMultiplicity_mul hn,hr,zero_add,
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_X_pow]
  exact Nat.add_le_add_left (root_le (right_ne_zero_of_mul hn) a) _

/-- 把整系数嵌入实数域时多项式次数不变。 -/
theorem asReal_degree (p : ℤ[X]) : (asReal p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ)
    from Int.cast_injective) _

/-- 以最高层最低横指数为第一分量，以扇带指数 r 为第二分量。 -/
noncomputable def rank (P : Poly) (r M : ℕ) : ℕ × ℕ :=
  ((face P r 1 M 0).natTrailingDegree,r)

/-- 两个自然数的严格字典序，优先比较第一分量。 -/
def Earlier (a b : ℕ × ℕ) : Prop := Prod.Lex (· < ·) (· < ·) a b

/-- 整数幂次换元保留该内层面的最大权重，所得秩严格小于旧秩。 -/
theorem smaller_integral (hn : 0 < n) (hl : n < r)
    (ho : TopLayer P r 1 R) (hi : TopLayer P n 1 M)
    (hd : 0 < d) (ha : 0 < A) (hs : σ ≠ 0)
    (he : ∀ z, value Q (shear d c σ n z) = (A:ℤ)*value P z) :
    TopLayer Q n 1 M ∧ Earlier (rank Q n M) (rank P r R) := by
  have hr := hn.trans hl
  refine ⟨shift_top hn one_pos hi hd ha hs hn one_pos (integral_shift he),?_⟩
  -- 分别取内层面的最高横指数和旧边界面的最低横指数。
  obtain ⟨e,he',em,_⟩ := face_max hn one_pos 0 hi.1
  obtain ⟨a,ha',am,_⟩ := face_min hr one_pos 0 ho.1
  have hz := (face_nonzero hn one_pos 0).mpr hi.1
  unfold Earlier rank
  rw [← am]
  -- 新最低横指数等于旧根重数，先以旧面次数控制它。
  apply integral_drop hl (hi.active he') (ho.active ha')
  rw [em,(integral_shift he M).multiplicity hd ha hs,← asReal_degree]
  exact root_le (asReal_ne hz) _

/-- 倒数幂次换元后，先看旧面纵指数跨度，再以层内等权关系得到严格秩下降。 -/
theorem smaller_reciprocal (hk : 1 < k) (hr : 0 < r)
    (ho : TopLayer P r 1 R) (hi : TopLayer P 1 k M)
    (hp : 0 < (rank P r R).1) (hd : 0 < d) (ha : 0 < A) (hs : σ ≠ 0) (hc : c ≠ 0)
    (he : ∀ z : Pt, value Q (shear d c σ k z.swap) = (A:ℤ)*value P z) :
    TopLayer Q k 1 M ∧ Earlier (rank Q k M) (rank P r R) := by
  have hk' : 0 < k := by omega
  refine ⟨shift_top one_pos hk' hi hd ha hs hk' one_pos (reciprocal_shift he),?_⟩
  -- 取旧边界的最小横指数，并取内层面的两个纵指数端点。
  obtain ⟨a,ha',am,_⟩ := face_min hr one_pos 0 ho.1
  obtain ⟨e,he',em,_⟩ := face_min one_pos hk' 1 hi.1
  obtain ⟨b,hb',bm,_⟩ := face_max one_pos hk' 1 hi.1
  have hz := (face_nonzero one_pos hk' 1).mpr hi.1
  have hc' : (c:ℝ)/d ≠ 0 := div_ne_zero (by exact_mod_cast hc) (by positivity)
  -- 平移中心不是零，故可用纵向跨度控制新最低横指数。
  have len := root_span (asReal_ne hz) hc'
  rw [asReal_trailing,asReal_degree,← em,← bm,
    ← (reciprocal_shift he M).multiplicity hd ha hs] at len
  -- 两个端点有相同权重，纵向跨度乘 k 等于横向指数之差。
  have same := (layer_mem.mp he').2.trans (layer_mem.mp hb').2.symm
  simp only [weight,one_mul] at same
  have bound := Nat.mul_le_mul_left k len
  rw [Nat.mul_add] at bound
  have hle : k * (face Q k 1 M 0).natTrailingDegree ≤ e 0 := by omega
  have hlt : 1 < k*r := hk.trans_le (by simpa using Nat.mul_le_mul_left k hr)
  change 0 < (face P r 1 R 0).natTrailingDegree at hp
  unfold Earlier rank
  rw [← am]
  -- 新首项为零时用旧首项为正，否则用 k 倍的严格放大。
  rcases Nat.eq_zero_or_pos (face Q k 1 M 0).natTrailingDegree with h|h
  · exact Prod.Lex.left _ _ (by omega)
  · exact reciprocal_drop hlt (hi.active he') (ho.active ha') hk h hle

end Conjectures.Goldbach.SectorPacking.Newton
