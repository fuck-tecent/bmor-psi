import Conjectures.Goldbach.AlreadSectorSlope.SectorDyadicSparse

/-!
# 把一般斜率的差商界和导数界合并

一个方向的差商估计给出单盒内的两个计数项，形状为 Y^λ 与 N^a Y^(-b)。
导数估计在非空盒上给出 Y^(λ+η) ≤ C N。只要 η 和 b 都严格为正，
两项都可以用含负次幂的线性界控制。最后与平凡盒界插值。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 放大一个共同常数便能收容两个计数项。 -/
theorem combine_box (A L a b η C N Y n : ℝ)
    (ha : a ≤ 1) (hc : 0 < C) (hn : 1 ≤ N) (hy : 1 ≤ Y)
    (triv : n ≤ C*Y^A) (height : Y^(L+η) ≤ C*N)
    (count : n ≤ C*(Y^L + N^a*Y^(-b))) :
    n ≤ C*(C+1)*Y^A ∧ n ≤ C*(C+1)*N*Y^(-min η b) := by
  have yn : 0 < Y := zero_lt_one.trans_le hy
  have nn : 0 < N := zero_lt_one.trans_le hn
  -- 用高度不等式吸收首项的尺度增长，保留至少一个正的衰减指数。
  have h₁ : Y^L ≤ C*N*Y^(-min η b) := by
    calc
      Y^L = Y^(L+η)*Y^(-η) := by rw [← Real.rpow_add yn,add_neg_cancel_right]
      _ ≤ C*N*Y^(-min η b) := by
        apply mul_le_mul height _ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg (min_le_left _ _))
  -- 由 N 至少为一且 a 不超过一，第二项对 N 至多线性增长。
  have h₂ : N^a*Y^(-b) ≤ N*Y^(-min η b) := by
    apply mul_le_mul _ _ (by positivity) nn.le
    · simpa using Real.rpow_le_rpow_of_exponent_le hn ha
    · exact Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg (min_le_right _ _))
  refine ⟨triv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le
    (by linarith)) (by positivity)),?_⟩
  exact count.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le).trans (le_of_eq (by ring)))

/-- 与实数尺度上的任意固定幂界合用，严格的两个指数条件已足够。 -/
theorem general_sparse (P H : Poly) (S : Set Pt) (hH : H ≠ 0)
    (pos : ∀ z ∈ S, value H z ≠ 0 → 0 < z.2)
    (A L a b η C : ℝ) (hA : 0 ≤ A) (ha : a ≤ 1) (hb : 0 < b)
    (hη : 0 < η) (hc : 0 < C)
    (boxes : ∀ N : ℕ, 0 < N → ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset Pt, T.Nonempty →
      (∀ z ∈ T, InBox P H S N Y z) →
      (T.card:ℝ) ≤ C*Y^A ∧ Y^(L+η) ≤ C*(N:ℝ) ∧
      (T.card:ℝ) ≤ C*(Y^L + (N:ℝ)^a*Y^(-b))) :
    OffSparse P S := by
  -- 两项统一取较弱的衰减指数，仍足以逐尺度求和。
  refine dyadic_sparse P H S hH pos A (min η b) (C*(C+1)) hA (lt_min hη hb) (by positivity) ?_
  intro N hn Y hy T ht
  have hp : 0 < Y := zero_lt_one.trans_le hy
  -- 高度估计仅对非空盒有要求，空盒的两条计数上界自动成立。
  rcases T.eq_empty_or_nonempty with rfl|h
  · rw [Finset.card_empty,Nat.cast_zero]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨h₁,h₂,h₃⟩ := boxes N hn Y hy T h ht
  exact combine_box _ _ _ _ _ _ _ _ _ ha hc (by exact_mod_cast hn) hy h₁ h₂ h₃

/-- 严格阈值时可以先取足够小的正误差，随后两种计数收益都会严格为正。 -/
theorem select_exponents (L M : ℝ) (m : ℕ) (hL : 0 < L) (hm : 0 < m)
    (h : L + m*(1+L) < M) :
    ∃ ε η b : ℝ, 0 < ε ∧ 0 < η ∧ 0 < b ∧
      M - m*(1+L) - ε = L + η ∧ 1+L-M/m = -b ∧ 1/(m:ℝ) ≤ 1 := by
  -- 严格阈值留下的正余量分成两半，分别用于偏导损失和高度节省。
  let ε := (M-(L+m*(1+L)))/2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨ε,ε,M/m-(1+L),he,he,sub_pos.mpr ((lt_div_iff₀ hm').mpr ?_),?_,by ring,?_⟩
  · nlinarith
  · unfold ε
    ring
  · exact (div_le_iff₀ hm').mpr (by rw [one_mul]; exact_mod_cast hm)

end Conjectures.Goldbach.SectorPacking.Newton
