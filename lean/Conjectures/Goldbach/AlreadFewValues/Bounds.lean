import Conjectures.Goldbach.AlreadFewValues.Norm

/-!
# 值集的计数运算
把对数平方根移到左边，便于求并与拉回。正指数的幂次节省自动强于该界。
本模块也完成所有正定对角二次范数的求和。
-/
namespace Conjectures.Goldbach.ValueCount
open Finset

/-- 只计算互异整数的兰道型上界。 -/
def Sparse (S : Set ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℤ,
    (∀ t ∈ T, t ∈ S ∧ |(t:ℝ)| ≤ N) → (T.card:ℝ)*Real.sqrt (Real.log N) ≤ C*N

/-- 子集保持上界。 -/
theorem Sparse.mono {S U : Set ℤ} (h : Sparse U) (hs : S ⊆ U) : Sparse S := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun N hn T ht => h N hn T fun t hh => ⟨hs (ht t hh).1,(ht t hh).2⟩⟩

/-- 将有限样本按是否属于第一集合拆开。 -/
theorem Sparse.union {S U : Set ℤ} (h : Sparse S) (g : Sparse U) : Sparse (S ∪ U) := by
  classical
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨B,hb,g⟩ := g
  refine ⟨C+B,by positivity,fun N hn T ht => ?_⟩
  have h₁ := h N hn (T.filter (· ∈ S)) (by
    intro t hh
    exact ⟨(mem_filter.mp hh).2,(ht _ (mem_filter.mp hh).1).2⟩)
  have h₂ := g N hn (T.filter (· ∉ S)) (by
    intro t hh
    obtain ⟨hm,hs⟩ := mem_filter.mp hh
    exact ⟨(ht _ hm).1.resolve_left hs,(ht _ hm).2⟩)
  rw [← card_filter_add_card_filter_not (s := T) (· ∈ S),Nat.cast_add,add_mul,add_mul]
  exact add_le_add h₁ h₂

/-- 单射放缩不影响结论。 -/
theorem Sparse.pull {S U : Set ℤ} (h : Sparse U) (f : ℤ → ℤ)
    (hi : Function.Injective f) (hs : Set.MapsTo f S U) (A : ℝ) (ha : 1 ≤ A)
    (hb : ∀ t : ℤ, |(f t:ℝ)| ≤ A*(1+|(t:ℝ)|)) : Sparse S := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C*(2*A),by positivity,fun N hn T ht => ?_⟩
  have np : 0 < N := by linarith
  have le : N ≤ 2*A*N := le_mul_of_one_le_left np.le (by linarith)
  have bound := h _ (hn.trans le) (T.image f) (by
    intro r hr
    obtain ⟨t,hh,rfl⟩ := mem_image.mp hr
    exact ⟨hs (ht t hh).1,(hb t).trans (by
      have := (ht t hh).2; nlinarith)⟩)
  rw [card_image_of_injective _ hi,← mul_assoc C] at bound
  exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log np le))
    (Nat.cast_nonneg T.card)) bound

/-- 非常值整数仿射变换的特例。 -/
theorem Sparse.affine {S U : Set ℤ} (h : Sparse U) (a b : ℤ) (ha : a ≠ 0)
    (hs : ∀ t ∈ S, a*t+b ∈ U) : Sparse S := by
  apply h.pull (fun t => a*t+b) (fun _ _ he => mul_left_cancel₀ ha (add_right_cancel he))
    (fun _ ht => hs _ ht) (1+|(a:ℝ)|+|(b:ℝ)|) (by linarith [abs_nonneg (a:ℝ),abs_nonneg (b:ℝ)])
  intro t
  push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (a:ℝ),abs_nonneg (b:ℝ),abs_nonneg (t:ℝ),
    mul_nonneg (abs_nonneg (b:ℝ)) (abs_nonneg (t:ℝ))]

/-- 用 log N ≤ N^(2δ)/(2δ) 吸收任意正的幂次节省。 -/
theorem Sparse.power {S : Set ℤ} (d C : ℝ) (hd : 0 < d) (hc : 0 ≤ C)
    (h : ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℤ,
      (∀ t ∈ T, t ∈ S ∧ |(t:ℝ)| ≤ N) → (T.card:ℝ) ≤ C*N^(1-d)) : Sparse S := by
  refine ⟨C*Real.sqrt (1/(2*d)),by positivity,fun N hn T ht => ?_⟩
  have np : 0 < N := by linarith
  have le := Real.sqrt_le_sqrt (Real.log_le_rpow_div np.le (by positivity : 0 < 2*d))
  rw [div_eq_mul_one_div,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (N^(2*d)),
    ← Real.rpow_mul np.le,show 2*d*(1/2)=d by ring] at le
  refine (mul_le_mul (h N hn T ht) le (by positivity) (by positivity)).trans_eq ?_
  rw [show C*N^(1-d)*(N^d*Real.sqrt (1/(2*d))) = C*Real.sqrt (1/(2*d))*(N^(1-d)*N^d) by ring,← Real.rpow_add np,sub_add_cancel,Real.rpow_one]

/-- 平方根上界的特例。 -/
theorem Sparse.root {S : Set ℤ} (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℤ,
      (∀ t ∈ T, t ∈ S ∧ |(t:ℝ)| ≤ N) → (T.card:ℝ) ≤ C*Real.sqrt N) : Sparse S := by
  apply Sparse.power (1/2) C (by norm_num) hc
  simpa only [show (1:ℝ)-1/2=1/2 by ring,← Real.sqrt_eq_rpow] using h

/-- 单点集合。 -/
theorem Sparse.single (a : ℤ) : Sparse {a} := by
  apply Sparse.root 1 zero_le_one
  intro N hn T ht
  have hc : T.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    (show i = a from (ht i hi).1).trans (show j = a from (ht j hj).1).symm
  rw [one_mul]
  exact (show (T.card:ℝ) ≤ 1 by exact_mod_cast hc).trans (Real.one_le_sqrt.mpr (by linarith))

/-- 对角范数的值集。 -/
def Norms (D : ℕ) : Set ℤ := {n | ∃ x y : ℤ, x^2+D*y^2 = n}

/-- 分层求和，每层按 b 的负二分之三次幂估计。 -/
theorem norm_positive (D : ℕ) (hd : 0 < D) : Sparse {n ∈ Norms D | 0 < n} := by
  classical
  let w := fun b : ℕ => ((b:ℝ)^(3/2:ℝ))⁻¹
  have hw : Summable w := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have wn (b) : 0 ≤ w b := by unfold w; positivity
  have kp : 0 ≤ layerConst D := by unfold layerConst; positivity
  have tp : 0 ≤ ∑' b, w b := tsum_nonneg wn
  let U := Icc 1 (2*D)
  refine ⟨U.card * layerConst D * (∑' b, w b),by positivity,fun X hx T ht => ?_⟩
  let V := Icc 1 ⌊X⌋₊
  let sets := fun c b : ℕ => (layer D b X).image (fun s => ((c*(b^2*s):ℕ):ℤ))
  have sub : T ⊆ U.biUnion (fun c => V.biUnion (sets c)) := by
    intro t h
    obtain ⟨⟨⟨x,y,he⟩,hp⟩,hle⟩ := ht t h
    let n := t.toNat
    have en : (n:ℤ) = t := Int.toNat_of_nonneg hp.le
    have hn : 0 < n := by omega
    have nx : (n:ℝ) ≤ X := by exact_mod_cast (show ((n:ℤ):ℝ) ≤ X by
      rw [en]; exact (le_abs_self _).trans hle)
    obtain ⟨c,hc,b,hb,s,sp,hs,e⟩ := factor_norm D n hd hn x y (he.trans en.symm)
    refine mem_biUnion.mpr ⟨c,hc,mem_biUnion.mpr ⟨b,Icc_subset_Icc_right (Nat.le_floor nx) hb,
      mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨sp,Nat.le_floor ?_⟩,hs⟩,by rw [e,en]⟩⟩⟩
    have bp : 0 < b := (mem_Icc.mp hb).1
    have le : s*b^2 ≤ n := by
      rw [← e,mul_comm s]
      exact Nat.le_mul_of_pos_left _ (mem_Icc.mp hc).1
    exact (le_div_iff₀ (by positivity)).mpr ((show (s:ℝ)*b^2 ≤ n by exact_mod_cast le).trans nx)
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have xp : 0 < X := by linarith
  have card : (T.card:ℝ) ≤ ∑ _c ∈ U, ∑ b ∈ V, ((layer D b X).card:ℝ) := by
    exact_mod_cast ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun c _ =>
      card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le))))
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hl)
  rw [mul_assoc,← sq,Real.sq_sqrt hl.le]
  refine (mul_le_mul_of_nonneg_right card hl.le).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc, sum_mul]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb =>
    layer_bound D hd X hx b (mem_Icc.mp hb).1)) (Nat.cast_nonneg U.card)).trans ?_
  rw [← mul_sum]
  change (U.card:ℝ)*(layerConst D*X*Real.sqrt (Real.log X)*∑ b ∈ V, w b) ≤ _
  calc
    _ ≤ (U.card:ℝ)*(layerConst D*X*Real.sqrt (Real.log X)*∑' b, w b) := by
      gcongr
      exact hw.sum_le_tsum V (fun i _ => wn i)
    _ = _ := by ring

/-- 添加零这一可能值。 -/
theorem norm_sparse (D : ℕ) (hd : 0 < D) : Sparse (Norms D) := by
  apply ((Sparse.single 0).union (norm_positive D hd)).mono
  intro n hn
  have h : 0 ≤ n := by
    obtain ⟨x,y,rfl⟩ := hn
    positivity
  exact h.eq_or_lt.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨hn,e⟩)

end Conjectures.Goldbach.ValueCount
