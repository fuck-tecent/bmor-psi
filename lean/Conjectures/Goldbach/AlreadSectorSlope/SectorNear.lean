import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonBand

/-!
# 从两侧平移带恢复根邻域

换元后的正扇带只处理原根的一侧。先分别取得两个符号的结果，
将换元后横坐标恰为零的点并入例外曲线，再用归一化比值的连续性同时满足两侧宽度。
保留原区域参数 S，可以在初始扇区边界直接处理空的一侧。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 第一象限内满足 Bu ≤ v^r 的正扇带。 -/
def strip (r : ℕ) (B : ℤ) : Set Pt :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ B*z.1 ≤ z.2^r}

/-- 存在足够窄的一条正扇带，其上有曲线外的幂次节省。 -/
def Thin (P : Poly) (r : ℕ) : Prop :=
  ∃ B : ℤ, 0 < B ∧ OffSparse P (strip r B)

/-- 在指定原区域中，换元后落入某条正扇带的点具有所需上界。 -/
def Along (P : Poly) (S : Set Pt) (f : Pt → Pt) (r : ℕ) : Prop :=
  ∃ B : ℤ, 0 < B ∧ OffSparse P (S ∩ f ⁻¹' strip r B)

/-- 在指定区域内某个固定方向的充分高、充分窄的邻域上有曲线外上界。 -/
def Near (P : Poly) (S : Set Pt) (L a : ℝ) : Prop :=
  ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (S ∩ band L a δ V)

variable {P Q : Poly} {S : Set Pt} {f : Pt → Pt} {r k d A : ℕ} {c : ℤ} {L a : ℝ}

/-- 换元后的扇带上界可以用单射和清分母恒等式拉回。 -/
theorem Thin.along (h : Thin Q r) (S : Set Pt) (hf : Chart f) (ha : 0 < A)
    (he : ∀ z, value Q (f z) = (A:ℤ)*value P z) : Along P S f r := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,hf.transfer (fun _ hz => hz.2) ha he h⟩

/-- 若新横坐标处处非正，换元后落入正扇带的部分为空。 -/
theorem Along.empty (hf : ∀ z ∈ S, (f z).1 ≤ 0) : Along P S f r := by
  refine ⟨1,one_pos,OffSparse.curve 1 one_ne_zero ?_⟩
  exact fun z hz => ((not_lt_of_ge (hf z hz.1)) hz.2.1).elim

/-- 缩小原区域保留单侧扇带结论。 -/
theorem Along.mono {U : Set Pt} (h : Along P S f r) (hu : U ⊆ S) : Along P U f r := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,h.mono (fun _ hz => ⟨hu hz.1,hz.2⟩)⟩

/-- 缩小原区域保留方向邻域结论。 -/
theorem Near.mono {U : Set Pt} (h : Near P S L a) (hu : U ⊆ S) : Near P U L a := by
  obtain ⟨δ,V,hd,hv,h⟩ := h
  exact ⟨δ,V,hd,hv,h.mono (fun _ hz => ⟨hu hz.1,hz.2⟩)⟩

/-- 换元后落在纵轴上的点由一个非零拉回多项式的零集覆盖。 -/
theorem Chart.axis (h : Chart f) (P : Poly) : OffSparse P {z | (f z).1 = 0} := by
  obtain ⟨K,hK,eq⟩ := h.pull_ne (X 0) (X_ne_zero _)
  refine OffSparse.curve K hK ?_
  intro z hz
  change value K z = 0
  rw [eq,value,eval_X]
  exact hz

/-- 把归一化坐标的实数上界还原为整数扇带成员条件。 -/
private theorem strip_bound (B : ℤ) (hB : 0 < B) (z : Pt)
    (hx : 0 < z.1) (hy : 0 < z.2)
    (hl : (z.1:ℝ)/(z.2:ℝ)^r ≤ 1/(B:ℝ)) : z ∈ strip r B := by
  refine ⟨hx,hy,?_⟩
  have hz := (div_le_div_iff₀ (by positivity) (by positivity)).mp hl
  rw [mul_comm,one_mul] at hz
  exact_mod_cast hz

/-- 两个符号对应的正带加上中轴，借归一化比值的连续性覆盖整个根邻域。 -/
theorem Near.of_sides (hf : Chart f) (g : ℝ → ℝ) (hg : ContinuousAt g a) (ha : g a = 0)
    (hy : ∀ z : Pt, 0 < z.1 → 0 < z.2 → 0 < (f z).2)
    (eq : ∀ z : Pt, 0 < z.1 → 0 < z.2 →
      ((f z).1:ℝ)/((f z).2:ℝ)^r = g ((z.1:ℝ)/(z.2:ℝ)^L))
    (hpos : Along P S f r)
    (hneg : Along P S (fun z => (-(f z).1,(f z).2)) r) : Near P S L a := by
  -- 两个方向的扇带可以有不同的宽度参数。
  obtain ⟨B,hB,hpos⟩ := hpos
  obtain ⟨C,hC,hneg⟩ := hneg
  -- 取两个归一化宽度的较小者，再由连续性反取半径。
  have hε : 0 < min (1/(B:ℝ)) (1/(C:ℝ)) := by positivity
  obtain ⟨δ,hd,hsub⟩ := Metric.continuousAt_iff.mp hg _ hε
  refine ⟨δ,1,hd,le_rfl,((hpos.union hneg).union (hf.axis P)).mono ?_⟩
  intro z hz
  obtain ⟨hs,hx,hv,hi⟩ := hz
  have hv' : 0 < z.2 := by exact_mod_cast (show (0:ℝ) < z.2 by linarith)
  have h := hsub (x := (z.1:ℝ)/(z.2:ℝ)^L) (by rwa [Real.dist_eq])
  rw [Real.dist_eq,ha,sub_zero,← eq z hx hv',lt_min_iff] at h
  -- 按换元后横坐标的符号分成负侧、中轴与正侧。
  rcases lt_trichotomy (f z).1 0 with hn|he|hp
  · left
    right
    refine ⟨hs,strip_bound C hC (-(f z).1,(f z).2) (neg_pos.mpr hn) (hy z hx hv') ?_⟩
    simp only [Int.cast_neg,neg_div]
    exact (neg_le_abs _).trans h.2.le
  · exact Or.inr he
  · exact Or.inl (Or.inl ⟨hs,strip_bound B hB (f z) hp (hy z hx hv')
      ((le_abs_self _).trans h.1.le)⟩)

/-- 正整数幂方向采用线性函数 x ↦ dx−c 将根移到零。 -/
theorem Near.integral (hd : 0 < d) (hr : 0 < r) (ha : a = (c:ℝ)/d)
    (h : ∀ σ : ℤ, σ^2 = 1 → Along P S (shear d c σ r) r) : Near P S (r:ℝ) a := by
  -- 把通用的双侧覆盖应用到线性函数，该函数在 c/d 处为零。
  apply Near.of_sides (shear_chart hd c (show (1:ℤ)^2 = 1 by decide) hr)
    (fun x => (d:ℝ)*x-c) (by fun_prop) _ (fun _ _ hy => hy) _ (h 1 (by decide))
  · have e : (fun z => (-(shear d c 1 r z).1,(shear d c 1 r z).2)) = shear d c (-1) r := by
      funext z
      simp [shear]
    rw [e]
    exact h (-1) (by decide)
  · rw [ha,mul_div_cancel₀ _ (by positivity),sub_self]
  -- 将 d(u/v^r)−c 写成换元后的横坐标除以纵坐标的 r 次幂。
  · intro z _ hy
    simp only [shear,one_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Real.rpow_natCast]
    rw [sub_div,mul_div_cancel_right₀ _ (by positivity),mul_div_assoc]

/-- 倒数幂方向采用函数 x ↦ d/x^k−c 将正根移到零。 -/
theorem Near.reciprocal (hd : 0 < d) (hk : 0 < k) (ha : 0 < a)
    (he : 1 / a^k = (c:ℝ)/d)
    (h : ∀ σ : ℤ, σ^2 = 1 → Along P S (fun z => shear d c σ k z.swap) k) :
    Near P S (1/(k:ℝ)) a := by
  -- 正根条件使含倒数的函数在中心连续。
  apply Near.of_sides (reciprocal_chart hd c (show (1:ℤ)^2 = 1 by decide) hk)
    (fun x => (d:ℝ)*(1/x^k)-c) (by fun_prop (disch := positivity)) _
    (fun _ hx _ => hx) _ (h 1 (by decide))
  · simpa [shear] using h (-1) (by decide)
  · rw [he,mul_div_cancel₀ _ (by positivity),sub_self]
  -- 恒等式 v/u^k = 1/(u/v^(1/k))^k 确认换元后的比值。
  · intro z hx hy
    have hy' : (0:ℝ) < z.2 := by exact_mod_cast hy
    simp only [shear,one_mul,Prod.fst_swap,Prod.snd_swap,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_pow]
    rw [sub_div,mul_div_cancel_right₀ _ (by positivity),mul_div_assoc,div_pow,
      ← Real.rpow_mul_natCast hy'.le,one_div_mul_eq_div,div_self (by positivity : (k:ℝ) ≠ 0),
      Real.rpow_one,one_div,inv_div]

end Conjectures.Goldbach.SectorPacking.Newton
