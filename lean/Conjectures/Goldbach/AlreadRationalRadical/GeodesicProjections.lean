import Conjectures.Goldbach.AlreadRationalRadical.RankLattices

/-! 在非正曲率空间中构造测地线与凸集投影，比较距离和配对。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M44698 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 规定CAT0的条件 -/
class CAT0 (X:Type*) [MetricSpace X]:Prop extends CompleteSpace X where
  exists_mid_dist_sq_le: ∀ x y:X, ∃ m:X, ∀ z,
    dist z m^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4
end APF
end
end

/- P.M27586 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
/-- 分情形证Icc (0:ℝ) 1包含于S -/
theorem iccS {S:Set ℝ} (hc:IsClosed S) (h0:0 ∈ S) (h1:1 ∈ S)
    (hm: ∀ s ∈ S, ∀ t ∈ S, (s+t)/2 ∈ S):Icc (0:ℝ) 1 ⊆ S := by
  intro t ht
  obtain ⟨a, ⟨haS, hat⟩, ha⟩ := (isCompact_Icc.inter_left hc:IsCompact (S ∩ Icc 0 t)).exists_isGreatest
    ⟨0, h0, le_rfl, ht.1⟩
  obtain ⟨b, ⟨hbSAux, hbt⟩, hb⟩ := (isCompact_Icc.inter_left hc:IsCompact (S ∩ Icc t 1)).exists_isLeast
    ⟨1, h1, ht.2, le_rfl⟩
  have hab := hm a haS b hbSAux
  rcases le_total ((a+b)/2) t with h | h
  · have:(a+b)/2 ≤ a := ha ⟨hab, by linarith [hat.1, hbt.1, ht.1], h⟩
    have:t = a := by linarith [hat.2, hbt.1]
    exact this ▸ haS
  · have:b ≤ (a+b)/2 := hb ⟨hab, h, by linarith [hat.2, hbt.2, ht.2]⟩
    have:t = b := by linarith [hat.2, hbt.1]
    exact this ▸ hbSAux
variable {X:Type*} [MetricSpace X]
/-- 用和控制dist z p^2 -/
def Dist3 (x y:X) (t:ℝ) (p:X):Prop :=
  ∀ z, dist z p^2 ≤ (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2
variable {x y p q:X} {s t:ℝ}
/-- 线性组合得dist x p≤t*dist x y -/
theorem Dist3.distBd88 (h:Dist3 x y t p) (ht:t ∈ Icc (0:ℝ) 1):dist x p ≤ t*dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have := h x
  rw [dist_self] at this
  linarith
/-- 改写得dist p y≤(1-t)*dist x y -/
theorem Dist3.distBd158 (h:Dist3 x y t p) (ht:t ∈ Icc (0:ℝ) 1):dist p y ≤ (1-t)*dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg)
  have := h y
  rw [dist_self, dist_comm y x, dist_comm y p] at this
  linarith
/-- 线性组合得dist x p=t*dist x y -/
theorem Dist3.left (h:Dist3 x y t p) (ht:t ∈ Icc (0:ℝ) 1):dist x p = t*dist x y := by
  linarith [h.distBd88 ht, h.distBd158 ht, dist_triangle x p y]
/-- 推出dist p y=(1-t)*dist x y -/
theorem Dist3.right (h:Dist3 x y t p) (ht:t ∈ Icc (0:ℝ) 1):dist p y = (1-t)*dist x y := by
  linarith [h.distBd88 ht, h.distBd158 ht, dist_triangle x p y]
/-- 改写得dist p q=|s-t|*dist x y -/
theorem Dist3.dist11 (hp:Dist3 x y s p) (hq:Dist3 x y t q) (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
    dist p q = |s-t| * dist x y := by
  apply le_antisymm
  · refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg _) dist_nonneg)
    have := hq p
    rw [dist_comm p x, hp.left hs, hp.right hs] at this
    rw [mul_pow, sq_abs]
    linarith
  · have := abs_dist_sub_le p q x
    rwa [dist_comm p x, dist_comm q x, hp.left hs, hq.left ht, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg] at this
/-- 线性组合得Dist3 x y ((s+t)/2) m -/
theorem Dist3.mid (hp:Dist3 x y s p) (hq:Dist3 x y t q) (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) {m:X}
    (hm: ∀ z, dist z m^2 ≤ (dist z p^2+dist z q^2)/2-dist p q^2/4) :
    Dist3 x y ((s+t)/2) m := fun z => by
  have h := hm z
  rw [hp.dist11 hq hs ht, mul_pow, sq_abs] at h
  linarith [hp z, hq z]
/-- 由同余性证条件集闭 -/
theorem clIcc [CompleteSpace X] (x y:X):IsClosed {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ p, Dist3 x y t p} := by
  refine IsSeqClosed.isClosed fun u t hu hut => ⟨isClosed_Icc.mem_of_tendsto hut (.of_forall fun n => (hu n).1), ?_⟩
  choose p hp using fun n => (hu n).2
  have hc:CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.1 hut.cauchySeq).mul_const (dist x y)
    rw [zero_mul] at h
    exact h.congr fun n => by rw [(hp n.1).dist11 (hp n.2) (hu _).1 (hu _).1, Real.dist_eq]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist ha).pow 2) ?_ fun n => hp n z⟩
  exact (((hut.const_sub 1).mul_const _).add (hut.mul_const _)).sub ((hut.mul (hut.const_sub 1)).mul_const _)
/-- 选取p控制dist z p^2 -/
theorem distBd175 [CAT0 X] (x y:X) (t:ℝ): ∃ p:X, t ∈ Icc (0:ℝ) 1 → ∀ z,
    dist z p^2 ≤ (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2 := by
  by_cases ht:t ∈ Icc (0:ℝ) 1
  · have h := iccS (clIcc x y) ⟨by simp, x, fun z => by simp⟩
      ⟨by simp, y, fun z => by simp⟩ ?_ ht
    · obtain ⟨p, hp⟩ := h.2
      exact ⟨p, fun _ => hp⟩
    · rintro r ⟨hr, p, hp⟩ s ⟨hs, q, hq⟩
      obtain ⟨m, hm⟩ := CAT0.exists_mid_dist_sq_le p q
      exact ⟨⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩, m, hp.mid hq hr hs hm⟩
  · exact ⟨x, fun h => absurd h ht⟩
end APF.CAT0.MetMid
end

/- P.M08252 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 选取p控制dist z p^2 -/
theorem distBd37 (x y:X) (t:ℝ): ∃ p:X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p^2 ≤ (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2 :=
  MetMid.distBd175 x y t
/-- 选取满足条件的geodesicPt -/
def geodesicPt (x y:X) (t:ℝ):X := (distBd37 x y t).choose
/-- 取值为geodesicPt x y (1/2) -/
def mid (x y:X):X := geodesicPt x y (1/2)
/-- 控制测地插值之间的距离 -/
theorem distle (x y z:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1):dist z (geodesicPt x y t)^2 ≤
    (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2 :=
  (distBd37 x y t).choose_spec ht z
/-- 要求geodesicPt x y t∈K -/
def IsGeodesicallyConvex (K:Set X):Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodesicPt x y t ∈ K
/-- 用f控制(1-t)*f x+t*f y -/
def IsGeodesicallyConcave (f:X → ℝ):Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t)*f x+t*f y ≤ f (geodesicPt x y t)
/-- 要求ClNonemp含closed及convex -/
structure ClNonemp (K:Set X):Prop where
  closed:IsClosed K
  convex:IsGeodesicallyConvex K
  ne:K.Nonempty
/-- 逐分支定义distUnder -/
def distUnder (x:ℕ → X):ℕ → X
  | 0 => x 0
  | n+1 => geodesicPt (distUnder x n) (x (n+1)) (1/(n+2))
/-- 将dist化为差 -/
def DistUnder (γ:ℝ≥0 → X) (c:ℝ):Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ)-t|
/-- 用商定义limTop -/
def limTop (γ:ℝ≥0 → X) (n:X):ℝ :=
  limUnder atTop fun t:ℝ≥0 => (dist (γ 0) (γ t)^2-dist n (γ t)^2)/(2*t)
end CAT0
end APF
end
end

/- P.M77540 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 推出Dist3 x y t (geodesicPt x y t) -/
theorem distH3 (x y:X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):Dist3 x y t (geodesicPt x y t) := fun z => distle x y z ht
/-- 1/2:ℝ属于Icc (0:ℝ) 1 -/
theorem latIffDen:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
/-- 将dist值化为t*dist x y -/
theorem dist13 (x y:X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):dist x (geodesicPt x y t) = t*dist x y :=
  (distH3 x y ht).left ht
/-- 将dist值化为(1-t)*dist x y -/
theorem dist16 (x y:X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):dist (geodesicPt x y t) y = (1-t)*dist x y :=
  (distH3 x y ht).right ht
/-- 核对距离与dist相等 -/
theorem dist109 (x y:X) {s t:ℝ} (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPt x y s) (geodesicPt x y t) = |s-t| * dist x y := (distH3 x y hs).dist11 (distH3 x y ht) hs ht
/-- 双向比较得p=geodesicPt x y t -/
theorem pId {x y p:X} {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) (h₁:dist x p ≤ t*dist x y)
    (h₂:dist p y ≤ (1-t)*dist x y):p = geodesicPt x y t := by
  have e₁:dist p x = t*dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂:dist p y = (1-t)*dist x y := by linarith [dist_triangle x p y]
  have h := distle x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
/-- 化简得geodesicPt x y 0=x -/
theorem xE64 (x y:X):geodesicPt x y 0 = x := (pId (by simp) (by simp) (by simp)).symm
/-- 线性组合核对geodesicPt的等式 -/
theorem subE58 (x y:X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):geodesicPt x y t = geodesicPt y x (1-t) := by
  refine pId ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist16 x y ht, dist_comm]
  · rw [dist_comm, dist13 x y ht, dist_comm, sub_sub_cancel]
/-- 改写证mid的对称性 -/
theorem mid2 (x y:X):mid x y = mid y x := by
  rw [mid, subE58 x y latIffDen, mid]
  norm_num
/-- 把距离界分成两段 -/
theorem distBd20 (x y z:X):dist z (mid x y)^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4 := by
  linarith [show dist z (mid x y)^2 ≤ _ from distle x y z latIffDen]
/-- (1-t)*r+t*s属于Icc (0:ℝ) 1 -/
theorem addIcc {r s t:ℝ} (hr:r ∈ Icc (0:ℝ) 1) (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
    (1-t)*r+t*s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
/-- 改写证合并嵌套的测地插值 -/
theorem add251 (x y:X) {r s t:ℝ} (hr:r ∈ Icc (0:ℝ) 1) (hs:s ∈ Icc (0:ℝ) 1)
    (ht:t ∈ Icc (0:ℝ) 1):geodesicPt (geodesicPt x y r) (geodesicPt x y s) t = geodesicPt x y ((1-t)*r+t*s) := by
  have hu := addIcc hr hs ht
  refine (pId ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [dist109 x y hr hu, dist109 x y hr hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist109 x y hu hs, dist109 x y hr hs,
      show (1-t)*r+t*s-s = (1-t)*(r-s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]
/-- 化简证f与geodesicPt换序 -/
theorem iccDistEq {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:LipschitzWith 1 f) {x y:X}
    (h:dist (f x) (f y) = dist x y) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):f (geodesicPt x y t) = geodesicPt (f x) (f y) t := by
  refine pId ht ?_ ?_
  · simpa [h, dist13 x y ht] using hf.dist_le_mul x (geodesicPt x y t)
  · simpa [h, dist16 x y ht] using hf.dist_le_mul (geodesicPt x y t) y
/-- 控制测地插值之间的距离 -/
theorem distBd170 (x y y':X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPt x y t) (geodesicPt x y' t) ≤ t*dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := distle x y' (geodesicPt x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (distle x y y' ht) ht.1
  rw [dist_comm _ x, dist13 x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith
/-- 控制测地插值之间的距离 -/
theorem distBd39 (x y x' y':X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPt x y t) (geodesicPt x' y' t) ≤ (1-t)*dist x x'+t*dist y y' := by
  have h₁ := distBd170 x y y' ht
  have h₂ := distBd170 y' x x' (t := 1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← subE58 x y' ht, ← subE58 x' y' ht] at h₂
  linarith [dist_triangle (geodesicPt x y t) (geodesicPt x y' t) (geodesicPt x' y' t)]
/-- 由squeeze_zero推得tendstoGt7 -/
theorem tendstoGt7 {α:Type*} {l:Filter α} {x y:α → X} {t:α → ℝ} {a b:X} {τ:ℝ}
    (hx:Tendsto x l (𝓝 a)) (hy:Tendsto y l (𝓝 b)) (ht:Tendsto t l (𝓝 τ)) (h: ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ:τ ∈ Icc (0:ℝ) 1):Tendsto (fun i => geodesicPt (x i) (y i) (t i)) l (𝓝 (geodesicPt a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dist109 a b (h i) hτ]
  linarith [distBd39 (x i) (y i) a b (h i), dist_triangle (geodesicPt (x i) (y i) (t i)) (geodesicPt a b (t i)) (geodesicPt a b τ)]
/-- 用和控制乘t的积 -/
theorem distBd190 (x x' y y':X) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
    t*(1-t)*(dist x y'^2+dist x' y^2-dist x y^2-dist x' y'^2)
      ≤ (1-t)^2*dist x x'^2+t^2*dist y y'^2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (distle x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (distle x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geodesicPt x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1-t)*dist x (geodesicPt x' y t)-t*dist y' (geodesicPt x' y t))]
/-- 把距离界分成两段 -/
theorem distBd43 (a b c d:X) :
    dist a c^2+dist b d^2 ≤ dist a b^2+dist b c^2+dist c d^2+dist d a^2 := by
  have h := distBd190 a b d c latIffDen
  rw [dist_comm a d, dist_comm d c] at h
  linarith
/-- 以乘2的积约束和 -/
theorem distBd4 (x x' y y':X):dist x y'^2+dist x' y^2-dist x y^2-dist x' y'^2
    ≤ 2*dist x x'*dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := distBd190 x x' y y' (t := dist x x'/(dist x x'+dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1-dist x x'/(dist x x'+dist y y') = dist y y'/(dist x x'+dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring
end APF.CAT0.MetMid
end

/- P.M16536 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 把幂化为和 -/
def valPrimes (z x y:X) (t:ℝ):Prop :=
  dist z (geodesicPt x y t)^2 = (1-t)*dist z x^2+t*dist z y^2-t*(1-t)*dist x y^2
/-- 环化简得valPrimes z y x (1-t) -/
theorem valPrimes.symm {z x y:X} {t:ℝ} (h:valPrimes z x y t) (ht:t ∈ Icc (0:ℝ) 1):valPrimes z y x (1-t) := by
  rw [valPrimes, ← subE58 x y ht, h, dist_comm y x]
  ring
/-- 清分母得valPrimes z x y t -/
theorem valPrimes.lam2 {z x y:X} {τ t:ℝ} (h:valPrimes z x y τ) (h0:0 < τ) (hle:τ ≤ t) (h1:t ≤ 1) :
    valPrimes z x y t := by
  have htp:0 < t := h0.trans_le hle
  have ht:t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩: ∃ r, τ = r*t := ⟨τ/t, by field_simp⟩
  have hr0:0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr:r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := add251 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [xE64, mul_zero, zero_add] at e
  have hcnAux := distle x (geodesicPt x y t) z hr
  rw [e, h, dist13 x y ht] at hcnAux
  exact le_antisymm (distle x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)
/-- 线性组合得valPrimes z x y t -/
theorem valPrimes.all {z x y:X} {τ t:ℝ} (h:valPrimes z x y τ) (hτ:τ ∈ Ioo (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
    valPrimes z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.lam2 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).lam2 (t := 1-t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩
/-- 双向比较得valPrimes y z x (1/2) -/
theorem valPrimes.valPrimes3 {z x y:X} (h:valPrimes z x y (1/2)):valPrimes y z x (1/2) := by
  have analyticAtEqEval:(1/3:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (distle z x y latIffDen) ?_
  rw [valPrimes] at h
  have hzu := dist13 z x latIffDen
  have hxu := dist16 z x latIffDen
  generalize geodesicPt z x (1/2) = u at hzu hxu ⊢
  have hz := distle u y z analyticAtEqEval
  have hx := distle u y x analyticAtEqEval
  have hy := dist16 u y analyticAtEqEval
  generalize geodesicPt u y (1/3) = q at hz hx hy
  have hq := distle x y q latIffDen
  have htriAux := dist_triangle z q (geodesicPt x y (1/2))
  have hP:0 ≤ dist z (geodesicPt x y (1/2)) := dist_nonneg
  generalize geodesicPt x y (1/2) = p at h hq htriAux hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP htriAux 2
  have infPlace41:dist z q-2*dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3*dist q p by linarith) 2
  linarith
/-- 1/2:ℝ属于Ioo (0:ℝ) 1 -/
theorem iooMem2:(1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
/-- 推出valPrimes y z x t -/
theorem valPrimes.toAffPt22 {z x y:X} {τ t:ℝ} (h:valPrimes z x y τ) (hτ:τ ∈ Ioo (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
    valPrimes y z x t := (h.all hτ latIffDen).valPrimes3.all iooMem2 ht
/-- 展开测地线上的距离平方 -/
theorem dist60 {x y z:X} {τ:ℝ} (hτ:τ ∈ Ioo (0:ℝ) 1) (h:valPrimes z x y τ) {s t:ℝ}
    (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1):dist (geodesicPt z x s) (geodesicPt z y t)^2 =
      s^2*dist z x^2+t^2*dist z y^2-s*t*(dist z x^2+dist z y^2-dist x y^2) := by
  have h₁:valPrimes y z x s := h.toAffPt22 hτ hs
  have h₂:valPrimes y z x (1/2*s) := h.toAffPt22 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := add251 z x (left_mem_Icc.2 zero_le_one) hs latIffDen
  rw [xE64, mul_zero, zero_add] at e
  have h₃:valPrimes y z (geodesicPt z x s) (1/2) := by
    rw [valPrimes, e, h₂, h₁, dist13 z x hs]
    ring
  have h₄ := (h₃.toAffPt22 iooMem2 (t := 1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [valPrimes, ← subE58 z y ht, dist_comm (geodesicPt z x s) y, h₁, dist_comm (geodesicPt z x s) z,
    dist13 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring
end APF.CAT0.MetMid
end

/- P.M08623 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
variable {X:Type*} [MetricSpace X]
section
variable [CAT0 X]
/-- 构造clA2的见证 -/
theorem clA2 {K:Set X} (h:IsGeodesicallyConvex K):IsGeodesicallyConvex (closure K) := by
  intro a ha b hb t ht
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 ha
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 hb
  exact mem_closure_iff_seq_limit.2 ⟨fun n => geodesicPt (x n) (y n) t, fun n => h _ (hx n) _ (hy n) t ht,
    tendstoGt7 hxa hyb tendsto_const_nhds (fun _ => ht) ht⟩
/-- 按定义得ClNonemp (range f) -/
theorem range23 {Y:Type*} [MetricSpace Y] [CAT0 Y] [Nonempty X] {f:X → Y} (hf:Isometry f) :
    ClNonemp (range f) := by
  refine ⟨hf.isClosedEmbedding.isClosed_range, ?_, range_nonempty f⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t ht
  exact ⟨geodesicPt x y t, iccDistEq hf.lipschitzWith (hf.dist_eq x y) ht⟩
/-- 子模系中有CAT0 K -/
theorem toCompleteCl {K:Set X} (h:ClNonemp K):CAT0 K where
  toCompleteSpace := h.closed.completeSpace_coe
  exists_mid_dist_sq_le x y := ⟨⟨mid (x:X) y, h.convex _ x.2 _ y.2 _ latIffDen⟩, fun z => distBd20 (x:X) y z⟩
end
/-- 线性组合得CauchySeq m -/
theorem cauchySeq3 {x y m:ℕ → X} {a b:X} (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b))
    (hm: ∀ n, Dist3 (x n) (y n) (1/2) (m n)):CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have p₁:Tendsto (Prod.fst:ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have p₂:Tendsto (Prod.snd:ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have d₁ := (hx.dist hy).comp p₁
  have d₂ := (hx.dist hy).comp p₂
  have hlim := ((((((d₁.div_const 2).add ((hx.comp p₁).dist (hx.comp p₂))).pow 2).add
    (((d₁.div_const 2).add ((hy.comp p₁).dist (hy.comp p₂))).pow 2)).div_const 2).sub
    ((d₂.pow 2).div_const 4)).sqrt
  rw [dist_self, dist_self, show ((dist a b/2+0)^2+(dist a b/2+0)^2)/2-dist a b^2/4 = 0 by ring,
    Real.sqrt_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le ?_) hlim
  have h₁:dist (m n.1) (x n.2) ≤ dist (x n.1) (y n.1)/2+dist (x n.1) (x n.2) := by
    linarith [(hm n.1).distBd88 latIffDen, dist_triangle_left (m n.1) (x n.2) (x n.1)]
  have h₂:dist (m n.1) (y n.2) ≤ dist (x n.1) (y n.1)/2+dist (y n.1) (y n.2) := by
    linarith [(hm n.1).distBd158 latIffDen, dist_triangle (m n.1) (y n.1) (y n.2)]
  simp only [Function.comp]
  linarith [hm n.2 (m n.1), pow_le_pow_left₀ dist_nonneg h₁ 2, pow_le_pow_left₀ dist_nonneg h₂ 2]
/-- 线性组合得CAT0 X -/
theorem priorityGroup [CompleteSpace X] {D:Set X} (hD:Dense D) (h: ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4):CAT0 X := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hD a)
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 (hD b)
  choose m hm using fun n => h _ (hx n) _ (hy n)
  have hm': ∀ n z, dist z (m n)^2 ≤ (dist z (x n)^2+dist z (y n)^2)/2-dist (x n) (y n)^2/4 :=
    fun n z => hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop)) z
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq3 (m := m) hxa hyb fun n z => by linarith [hm' n z])
  refine ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2) ?_ fun n => hm' n z⟩
  exact ((((tendsto_const_nhds.dist hxa).pow 2).add ((tendsto_const_nhds.dist hyb).pow 2)).div_const 2).sub
    (((hxa.dist hyb).pow 2).div_const 4)
end APF.CAT0.MetMid
end

/- P.M03765 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 控制测地插值之间的距离 -/
theorem distgeodesicle (x y x' y':X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPt x y t) (geodesicPt x' y' t) ≤ (1-t)*dist x x'+t*dist y y' :=
  MetMid.distBd39 x y x' y' ht
/-- 以乘2的积约束和 -/
theorem distBd4 (x x' y y':X):dist x y'^2+dist x' y^2-dist x y^2-dist x' y'^2
    ≤ 2*dist x x'*dist y y' :=
  MetMid.distBd4 x x' y y'
/-- f与geodesicPt换序 -/
theorem iccDistEq {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:LipschitzWith 1 f) {x y:X}
    (h:dist (f x) (f y) = dist x y) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1):f (geodesicPt x y t) = geodesicPt (f x) (f y) t :=
  MetMid.iccDistEq hf h ht
/-- 将dist值化为t*dist x y -/
theorem dist13 (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1):dist x (geodesicPt x y t) = t*dist x y :=
  MetMid.dist13 x y ht
/-- 将dist值化为(1-t)*dist x y -/
theorem dist16 (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPt x y t) y = (1-t)*dist x y :=
  MetMid.dist16 x y ht
/-- 推出p=geodesicPt x y t -/
theorem pId {x y p:X} {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) (h₁:dist x p ≤ t*dist x y)
    (h₂:dist p y ≤ (1-t)*dist x y):p = geodesicPt x y t :=
  MetMid.pId ht h₁ h₂
/-- 子模系中mid的对称性 -/
theorem mid2 (x y:X):mid x y = mid y x :=
  MetMid.mid2 x y
/-- 把距离界分成两段 -/
theorem distBd20 (x y z:X):dist z (mid x y)^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4 :=
  MetMid.distBd20 x y z
/-- 把距离界分成两段 -/
theorem distBd43 (a b c d:X) :
    dist a c^2+dist b d^2 ≤ dist a b^2+dist b c^2+dist c d^2+dist d a^2 :=
  MetMid.distBd43 a b c d
/-- 展开测地线上的距离平方 -/
theorem dist60 {x y z:X} {τ:ℝ} (hτ:τ ∈ Set.Ioo (0:ℝ) 1) (h:dist z (geodesicPt x y τ)^2 =
    (1-τ)*dist z x^2+τ*dist z y^2-τ*(1-τ)*dist x y^2) {s t:ℝ}
    (hs:s ∈ Set.Icc (0:ℝ) 1) (ht:t ∈ Set.Icc (0:ℝ) 1):dist (geodesicPt z x s) (geodesicPt z y t)^2 =
      s^2*dist z x^2+t^2*dist z y^2-s*t*(dist z x^2+dist z y^2-dist x y^2) :=
  MetMid.dist60 hτ h hs ht
/-- f与geodesicPt换序 -/
theorem lipschitzEqEq {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:Isometry f) (x y:X)
    {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1):f (geodesicPt x y t) = geodesicPt (f x) (f y) t :=
  iccDistEq hf.lipschitzWith (hf.dist_eq x y) ht
/-- 将数乘写作geodesicPt值 -/
theorem isoClEq {G:Type*} [SMul G X] [IsIsometricSMul G X] (g:G) (x y:X) {t:ℝ}
    (ht:t ∈ Set.Icc (0:ℝ) 1):g • geodesicPt x y t = geodesicPt (g • x) (g • y) t := lipschitzEqEq (isometry_smul X g) x y ht
/-- 核验子模系中的closure -/
theorem IsGeodesicallyConvex.exCharZeroIsCl2 {K:Set X} (h:IsGeodesicallyConvex K):IsGeodesicallyConvex (closure K) :=
  MetMid.clA2 h
/-- 验证memInter -/
theorem IsGeodesicallyConvex.memInter {ι:Sort*} {K:ι → Set X} (h: ∀ i, IsGeodesicallyConvex (K i)):IsGeodesicallyConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
/-- 构造ClNonemp所需见证 -/
theorem ClNonemp.evalE23 [Nonempty X]:ClNonemp (Set.univ:Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
/-- 推出ClNonemp (⋂ i,K i) -/
theorem ClNonemp.memInter {ι:Sort*} {K:ι → Set X} (h: ∀ i, ClNonemp (K i)) (ne:(⋂ i, K i).Nonempty) :
    ClNonemp (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .memInter fun i => (h i).convex, ne⟩
/-- 由mem_ofPred_eq推得memEqSpaceEq -/
theorem memEqSpaceEq {Y:Type*} [MetricSpace Y] [CAT0 Y] {f g:X → Y} (hf:Isometry f)
    (hg:Isometry g):IsGeodesicallyConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [lipschitzEqEq hf x y ht, lipschitzEqEq hg x y ht, hx, hy]
/-- 推出ClNonemp (Set.range f) -/
theorem range23 {Y:Type*} [MetricSpace Y] [CAT0 Y] [Nonempty X] {f:X → Y} (hf:Isometry f) :
    ClNonemp (Set.range f) :=
  MetMid.range23 hf
/-- 子模系中有CAT0 K -/
theorem ClNonemp.iccI {K:Set X} (h:ClNonemp K):CAT0 K :=
  MetMid.toCompleteCl h
omit [CAT0 X] in
/-- 子模系中有CAT0 X -/
theorem priorityGroup [CompleteSpace X] {D:Set X} (hD:Dense D) (h: ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4):CAT0 X :=
  MetMid.priorityGroup hD h
end CAT0
end APF
end
end

/- P.M17783 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.CAT0.MetConvex
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 用和控制f -/
def IccDist (f:X → ℝ):Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (geodesicPt x y t) ≤ (1-t)*f x+t*f y-t*(1-t)*dist x y^2
/-- 化简得a+D≤b -/
private theorem addLeB3 {a b D:ℝ} (h: ∀ t ∈ Set.Ioc (0:ℝ) 1, a+(1-t)*D ≤ b):a+D ≤ b := by
  have hc:Continuous fun t:ℝ => a+(1-t)*D := by fun_prop
  have ht:Tendsto (fun t:ℝ => a+(1-t)*D) (𝓝[>] 0) (𝓝 (a+(1-0)*D)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)
  simpa using this
/-- 线性组合得f p+dist p y^2≤f y -/
theorem IccDist.distBd184 {K:Set X} (hK:IsGeodesicallyConvex K) {f:X → ℝ} (hf:IccDist f) {p:X} (hp:p ∈ K)
    (hminAux: ∀ y ∈ K, f p ≤ f y) {y:X} (hy:y ∈ K):f p+dist p y^2 ≤ f y := by
  refine addLeB3 fun t ht => ?_
  have ht':t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h := (hminAux _ (hK p hp y hy t ht')).trans (hf p y t ht')
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith
/-- 线性组合得dist y z≤2*ε -/
theorem IccDist.filterLeDist {K:Set X} (hK:IsGeodesicallyConvex K) {f:X → ℝ} (hf:IccDist f) {m ε:ℝ} (hε:0 ≤ ε)
    (hm: ∀ y ∈ K, m ≤ f y) {y z:X} (hy:y ∈ K) (hz:z ∈ K) (hfy:f y ≤ m+ε^2) (hfz:f z ≤ m+ε^2) :
    dist y z ≤ 2*ε := by
  have ht:(1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := (hm _ (hK y hy z hz _ ht)).trans (hf y z _ ht)
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linarith
/-- 选取p使f p≤f y -/
theorem IccDist.exBddInf {K:Set X} (hK:ClNonemp K) {f:X → ℝ} (hf:IccDist f)
    (hl: ∀ c, IsClosed {y | f y ≤ c}) (h0: ∀ y, 0 ≤ f y): ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  have hb:BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  set m := sInf (f '' K) with hMEqAdd
  have hm: ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hb ⟨y, hy, rfl⟩
  set ε:ℕ → ℝ := fun n => 1/((n:ℝ)+1) with univErase_21
  have hε0: ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hOneLeMul_9:Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hABd6: ∀ {N n:ℕ}, N ≤ n → ε n^2 ≤ ε N^2 := fun h =>
    pow_le_pow_left₀ (hε0 _).le (Nat.one_div_le_one_div h) 2
  have hex: ∀ n, ∃ y ∈ K, f y ≤ m+ε n^2 := fun n => by
    have hlt:sInf (f '' K) < m+ε n^2 := lt_add_of_pos_right m (pow_pos (hε0 n) 2)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hK.ne.image f) hlt
    exact ⟨y, hy, hlt.le⟩
  choose u hKMem3 hu using hex
  have isUnitSF: ∀ {N n:ℕ}, N ≤ n → f (u n) ≤ m+ε N^2 := fun h => (hu _).trans (by linarith [hABd6 h])
  have hCauchySeqEqBy:CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2*ε N) (fun n k N hn hk => ?_) (by simpa using hOneLeMul_9.const_mul 2)
    exact hf.filterLeDist hK.convex (hε0 N).le hm (hKMem3 n) (hKMem3 k) (isUnitSF hn) (isUnitSF hk)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchySeqEqBy
  refine ⟨p, hK.closed.mem_of_tendsto hp (.of_forall hKMem3), fun y hy => le_trans ?_ (hm y hy)⟩
  have hN: ∀ N, f p ≤ m+ε N^2 := fun N =>
    (hl _).mem_of_tendsto hp (eventually_atTop.2 ⟨N, fun n hn => isUnitSF hn⟩)
  have ht:Tendsto (fun N => m+ε N^2) atTop (𝓝 (m+0^2)) := (hOneLeMul_9.pow 2).const_add m
  simpa using ge_of_tendsto' ht hN
/-- 选取p控制f p+dist p y^2 -/
theorem IccDist.exMatIsUnit {K:Set X} (hK:ClNonemp K) {f:X → ℝ} (hf:IccDist f)
    (hl: ∀ c, IsClosed {y | f y ≤ c}) (h0: ∀ y, 0 ≤ f y): ∃ p ∈ K, ∀ y ∈ K, f p+dist p y^2 ≤ f y := by
  obtain ⟨p, hp, hminAux⟩ := hf.exBddInf hK hl h0
  exact ⟨p, hp, fun y hy => hf.distBd184 hK.convex hp hminAux hy⟩
/-- 选取p控制和 -/
theorem tEqPoly (K:Set X) (x:X): ∃ p:X, ClNonemp K →
    p ∈ K ∧ ∀ y ∈ K, dist x p^2+dist p y^2 ≤ dist x y^2 := by
  by_cases hK:ClNonemp K
  · have hf:IccDist fun y => dist x y^2 := fun y z t ht => distle y z x ht
    obtain ⟨p, hp, h⟩ := hf.exMatIsUnit hK (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩
/-- 用hle推出IccDist -/
theorem distGt4 {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
    (h1: ∑ i ∈ s, w i = 1):IccDist fun z => ∑ i ∈ s, w i*dist z (x i)^2 := by
  intro y z t ht
  have hle: ∑ i ∈ s, w i*dist (geodesicPt y z t) (x i)^2 ≤ ∑ i ∈ s, ((1-t)*(w i*dist y (x i)^2) +
      t*(w i*dist z (x i)^2)-t*(1-t)*dist y z^2*w i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (distle y z (x i) ht) (h0 i hi)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at h
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, mul_one] at hle
  exact hle
/-- 选取b满足dist -/
theorem distBd50 {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) [Nonempty X]: ∃ b:X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b^2 + ∑ i ∈ s, w i*dist b (x i)^2 ≤ ∑ i ∈ s, w i*dist z (x i)^2 := by
  by_cases h:(∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (distGt4 s w x h.1 h.2).exMatIsUnit ClNonemp.evalE23
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (h.1 i hi) (sq_nonneg _)
    refine ⟨b, fun _ _ z => ?_⟩
    have := hb z trivial
    rw [dist_comm z b]
    linarith
  · exact ⟨Classical.arbitrary X, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
end APF.CAT0.MetConvex
end
end

/- P.M53316 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 选取p控制和 -/
theorem tEqPoly (K:Set X) (x:X): ∃ p:X, ClNonemp K →
    p ∈ K ∧ ∀ y ∈ K, dist x p^2+dist p y^2 ≤ dist x y^2 := MetConvex.tEqPoly K x
/-- 取值为(tEqPoly K x).choose -/
def proj (K:Set X) (x:X):X := (tEqPoly K x).choose
/-- 选取b满足dist -/
theorem distBd50 {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) [Nonempty X]: ∃ b:X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b^2 + ∑ i ∈ s, w i*dist b (x i)^2 ≤ ∑ i ∈ s, w i*dist z (x i)^2 := MetConvex.distBd50 s w x
/-- 选取满足条件的distInter -/
def distInter {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) [Nonempty X]:X :=
  (distBd50 s w x).choose
/-- 要求CommuteMvP含cc及inter -/
structure CommuteMvP {r:Type} [DecidableEq r] (K:Finset r → Set X):Prop where
  cc: ∀ S, ClNonemp (K S)
  inter: ∀ S T, K S ∩ K T = K (S ∩ T)
  projMem: ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end CAT0
end APF
end
end

/- P.M89110 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.CAT0.MetConvex
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 验证和满足proj -/
theorem projLeDist {K:Set X} (h:ClNonemp K) (x:X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x)^2+dist (proj K x) y^2 ≤ dist x y^2 :=
  (tEqPoly K x).choose_spec h
/-- 子模系中有proj K x∈K -/
theorem projMem {K:Set X} (h:ClNonemp K) (x:X):proj K x ∈ K := (projLeDist h x).1
/-- 推出dist x (proj K x)≤dist x y -/
theorem distBd14 {K:Set X} (h:ClNonemp K) (x:X) {y:X} (hy:y ∈ K):dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(projLeDist h x).2 y hy, sq_nonneg (dist (proj K x) y)]
omit [CAT0 X] in
/-- 双向比较得x=y -/
theorem xEqY18 {x y:X} (h:dist x y^2 ≤ 0):x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
/-- 线性组合得p=proj K x -/
theorem pEqProj {K:Set X} (h:ClNonemp K) {x p:X} (hp:p ∈ K) (hd:dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (xEqY18 ?_).symm
  linarith [(projLeDist h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]
/-- 改写得proj K x=x -/
theorem projEqX {K:Set X} (h:ClNonemp K) {x:X} (hx:x ∈ K):proj K x = x :=
  (pEqProj h hx (by rw [dist_self]; exact dist_nonneg)).symm
/-- K换成K'不改变投影 -/
theorem proj4 {K K':Set X} (h:ClNonemp K) (h':ClNonemp K') (hs:K ⊆ K') {x:X}
    (hx:proj K' x ∈ K):proj K x = proj K' x :=
  (pEqProj h hx (distBd14 h' x (hs (projMem h x)))).symm
/-- 按定义得ClNonemp (f '' K) -/
theorem clMap {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:Isometry f) {K:Set X}
    (h:ClNonemp K):ClNonemp (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨geodesicPt x y t, h.convex x hx y hy t ht, lipschitzEqEq hf x y ht⟩
/-- 按定义证f与投影换序 -/
theorem proj5 {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:Isometry f) {K:Set X}
    (h:ClNonemp K) (x:X):f (proj K x) = proj (f '' K) (f x) := by
  have h' := clMap hf h
  refine pEqProj h' ⟨_, projMem h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := projMem h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact distBd14 h x hy
/-- 反证得d≤r -/
theorem dLeR {d r:ℝ} (hr:0 ≤ r) (h:2*d^2 ≤ 2*d*r):d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith
/-- 改写得LipschitzWith 1 (proj K) -/
theorem lipschitzProj {K:Set X} (h:ClNonemp K):LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => dLeR dist_nonneg ?_
  have h₁ := (projLeDist h x).2 _ (projMem h y)
  have h₂ := (projLeDist h y).2 _ (projMem h x)
  have h₃ := distBd4 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith
section Limits
variable {ι:Type*} [SemilatticeSup ι] [Nonempty ι]
/-- 推出∃q,Tendsto p atTop (𝓝 q) -/
theorem exTendstoTop3 {p:ι → X} {a:ι → ℝ} {l:ℝ} (ha:Tendsto a atTop (𝓝 l))
    (h: ∀ N n, N ≤ n → dist (p n) (p N)^2 ≤ |a n-a N|): ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε^2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)
/-- 选取q给出r的下界 -/
theorem distLeTendsto2 {K:ι → Set X} (h: ∀ n, ClNonemp (K n)) (hK:Antitone K) {x:X} {r:ℝ}
    (hr: ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec: ∀ N n, N ≤ n → dist x (proj (K N) x)^2+dist (proj (K N) x) (proj (K n) x)^2 ≤
      dist x (proj (K n) x)^2 := fun N n hn => (projLeDist (h N) x).2 _ (hK hn (projMem (h n) x))
  have hmono:Monotone fun n => dist x (proj (K n) x)^2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd:BddAbove (Set.range fun n => dist x (proj (K n) x)^2) :=
    ⟨r^2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := exTendstoTop3 (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (projMem (h n) x)⟩)
/-- 改写证明tendstoGtProj -/
theorem tendstoGtProj {K:ι → Set X} (h: ∀ n, ClNonemp (K n)) (hK:Antitone K)
    (ne:(⋂ n, K n).Nonempty) (x:X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := ClNonemp.memInter h ne
  obtain ⟨q, hq, hd, ht⟩ := distLeTendsto2 h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => distBd14 (h n) x (Set.mem_iInter.1 (projMem hc x) n)
  rwa [← pEqProj hc hq hd]
/-- 推出ClNonemp (closure (⋃ n,K n)) -/
theorem clAux {K:ι → Set X} (h: ∀ n, ClNonemp (K n)) (hK:Monotone K) :
    ClNonemp (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, IsGeodesicallyConvex.exCharZeroIsCl2 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)
/-- 由le_of_tendsto推得clGtProj -/
theorem clGtProj {K:ι → Set X} (h: ∀ n, ClNonemp (K n)) (hK:Monotone K) (x:X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := clAux h hK
  have hspec: ∀ N n, N ≤ n → dist x (proj (K n) x)^2+dist (proj (K n) x) (proj (K N) x)^2 ≤
      dist x (proj (K N) x)^2 := fun N n hn => (projLeDist (h n) x).2 _ (hK hn (projMem (h N) x))
  have hanti:Antitone fun n => dist x (proj (K n) x)^2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd:BddBelow (Set.range fun n => dist x (proj (K n) x)^2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := exTendstoTop3 (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have hIrrE:q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, projMem (h n) x⟩)
  have valuationAlgebraMap_5:(⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => distBd14 (h n) x (hK hn hN)⟩)
  have hclAux:IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← pEqProj hc hIrrE (closure_minimal valuationAlgebraMap_5 hclAux (projMem hc x))]
end Limits
end APF.CAT0.MetConvex
end
end

/- P.M09709 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.CAT0.MetConvex
variable {X:Type*} [MetricSpace X] [CAT0 X]
section dist18
variable [Nonempty X] {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
  (h1: ∑ i ∈ s, w i = 1)
include h0 h1
/-- 验证和满足dist -/
theorem distBd36 (z:X):dist z (distInter s w x)^2 + ∑ i ∈ s, w i*dist (distInter s w x) (x i)^2 ≤
    ∑ i ∈ s, w i*dist z (x i)^2 := (distBd50 s w x).choose_spec h0 h1 z
/-- 验证distBd107 -/
theorem distBd107 (z:X): ∑ i ∈ s, w i*dist (distInter s w x) (x i)^2 ≤ ∑ i ∈ s, w i*dist z (x i)^2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (distBd36 s w x h0 h1 z)
/-- 线性组合得b=distInter s w x -/
theorem bE20 {b:X}
    (h: ∑ i ∈ s, w i*dist b (x i)^2 ≤ ∑ i ∈ s, w i*dist (distInter s w x) (x i)^2):b = distInter s w x :=
  xEqY18 (by linarith [distBd36 s w x h0 h1 b])
/-- 逐项比较得distInter s w x∈K -/
theorem kMem3 {K:Set X} (hK:ClNonemp K) (hx: ∀ i ∈ s, x i ∈ K):distInter s w x ∈ K := by
  have h:proj K (distInter s w x) = distInter s w x := by
    refine bE20 s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((projLeDist hK (distInter s w x)).2 _ (hx i hi))
  rw [← h]
  exact projMem hK _
/-- 化简证f与distInter换序 -/
theorem kRangeGt {Y:Type*} [MetricSpace Y] [CAT0 Y] [Nonempty Y] {f:X → Y} (hf:Isometry f) :
    f (distInter s w x) = distInter s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := kMem3 s w (fun i => f (x i)) h0 h1 (range23 hf) fun i _ => ⟨x i, rfl⟩
  refine bE20 s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact distBd107 s w x h0 h1 b
/-- 逐项相加控制距离 -/
theorem distBd58 (y:ι → X):dist (distInter s w x) (distInter s w y) ≤ ∑ i ∈ s, w i*dist (x i) (y i) := by
  set b := distInter s w x with hb
  set c := distInter s w y with hc
  refine dLeR (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := distBd36 s w x h0 h1 c
  have h₂ := distBd36 s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃: ∑ i ∈ s, (w i*dist b (y i)^2+w i*dist c (x i)^2-w i*dist b (x i)^2 -
      w i*dist c (y i)^2) ≤ ∑ i ∈ s, 2*dist b c*(w i*dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (distBd4 b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith
/-- 改写核对distInter的等式 -/
theorem sumBGt {κ:Type*} (t:Finset κ) (e:κ ≃ ι) (he: ∀ k, k ∈ t ↔ e k ∈ s) :
    distInter t (fun k => w (e k)) (fun k => x (e k)) = distInter s w x := by
  have hsum: ∀ F:ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine bE20 s w x h0 h1 ?_
  have h := distBd107 t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (distInter s w x)
  rwa [hsum fun i => w i*dist (distInter s w x) (x i)^2,
    hsum fun i => w i*dist (distInter t (fun k => w (e k)) fun k => x (e k)) (x i)^2] at h
end dist18
end APF.CAT0.MetConvex
end
end

/- P.M96164 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.CAT0.MetConvex
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 选取c控制dist s c -/
theorem cMemK {S:Set X} (ne:S.Nonempty) {x:X} {r:ℝ} (h: ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e:X ≃ᵢ X, e '' S = S → e c = c) ∧ ∀ K, ClNonemp K → S ⊆ K → c ∈ K := by
  have:Nonempty X := ⟨x⟩
  have:Nonempty S := ne.to_subtype
  let f:X → ℝ := fun y => ⨆ s:S, dist (s:X) y^2
  have hbdd: ∀ y, BddAbove (Set.range fun s:S => dist (s:X) y^2) := fun y => ⟨(r+dist x y)^2, by
    rintro _ ⟨s, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ x y).trans (by linarith [h s s.2])) 2⟩
  have hle: ∀ y c, f y ≤ c ↔ ∀ s ∈ S, dist s y^2 ≤ c := fun y c =>
    (ciSup_le_iff (hbdd y)).trans Subtype.forall
  have hgeAux: ∀ y, ∀ s ∈ S, dist s y^2 ≤ f y := fun y => (hle y _).1 le_rfl
  have hconv:IccDist f := fun y z t ht => (hle _ _).2 fun s hs => (distle y z s ht).trans (by
    linarith [mul_le_mul_of_nonneg_left (hgeAux y s hs) (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (hgeAux z s hs) ht.1])
  have hl: ∀ c, IsClosed {y | f y ≤ c} := fun c => by
    simp only [hle, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨s₀, hs₀⟩ := ne
  obtain ⟨c, -, hc⟩ := hconv.exMatIsUnit ClNonemp.evalE23 hl fun y => (sq_nonneg _).trans (hgeAux y s₀ hs₀)
  have huniq: ∀ y, f y ≤ f c → y = c := fun y hy =>
    (xEqY18 (by linarith [hc y trivial])).symm
  refine ⟨c, fun s hs => ?_, fun e he => huniq _ ((hle _ _).2 fun s hs => ?_), fun K hK hSK => ?_⟩
  · have hx:f x ≤ r^2 := (hle _ _).2 fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    refine (pow_le_pow_iff_left₀ dist_nonneg (dist_nonneg.trans (h s hs)) two_ne_zero).1 ?_
    linarith [hgeAux c s hs, hc x trivial, sq_nonneg (dist c x)]
  · rw [← he] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [e.dist_eq]
    exact hgeAux c s' hs'
  · have hp:proj K c = c := huniq _ ((hle _ _).2 fun s hs => by
      have := (projLeDist hK c).2 s (hSK hs)
      rw [dist_comm c s, dist_comm (proj K c) s] at this
      linarith [hgeAux c s hs, sq_nonneg (dist c (proj K c))])
    rw [← hp]
    exact projMem hK c
variable {G:Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
/-- 选取p控制dist p x -/
theorem distLeR2 {K:Set X} (hK:ClNonemp K) (x:X) (r:ℝ) (hx: ∀ g:G, g • x ∈ K)
    (h: ∀ g:G, dist (g • x) x ≤ r): ∃ p ∈ K, (∀ g:G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hr, hfix, hmem⟩ := cMemK (S := MulAction.orbit G x) (MulAction.nonempty_orbit x) (x := x)
    (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hmem K hK (by rintro _ ⟨g, rfl⟩; exact hx g), fun g => ?_, ?_⟩
  · exact hfix (IsometryEquiv.constSMul g) (MulAction.smul_orbit g x)
  · rw [dist_comm]
    exact hr x (MulAction.mem_orbit_self x)
/-- 选取p控制dist p x -/
theorem distLeR (x:X) (r:ℝ) (h: ∀ g:G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g:G, g • p = p) ∧ dist p x ≤ r := by
  have:Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp⟩ := distLeR2 ClNonemp.evalE23 x r (fun _ => trivial) h
  exact ⟨p, hp⟩
/-- 构造ClNonemp所需见证 -/
theorem mulFixPoints (h:(MulAction.fixedPoints G X).Nonempty):ClNonemp (MulAction.fixedPoints G X) := by
  refine ⟨?_, fun x hx y hy t ht g => memEqSpaceEq (isometry_smul X g) isometry_id x (hx g) y (hy g) t ht, h⟩
  have:MulAction.fixedPoints G X = ⋂ g:G, {x | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (isometry_smul X g).continuous continuous_id
/-- 把基数化为投影 -/
theorem univEqProj [Nonempty X] [Fintype G] (y:X) :
    distInter Finset.univ (fun _:G => (1/Fintype.card G:ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hcard:(Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0: ∀ g ∈ (Finset.univ:Finset G), (0:ℝ) ≤ 1/Fintype.card G := fun _ _ => by positivity
  have h1: ∑ _g:G, (1/Fintype.card G:ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  set b := distInter Finset.univ (fun _:G => (1/Fintype.card G:ℝ)) (fun g => g • y) with hb
  have hfix:b ∈ MulAction.fixedPoints G X := fun g => by
    have hm := kRangeGt Finset.univ _ (fun k:G => k • y) h0 h1 (isometry_smul X g)
    have he := sumBGt Finset.univ _ (fun k:G => k • y) h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact hm.trans he
  have hF:ClNonemp (MulAction.fixedPoints G X) := mulFixPoints ⟨b, hfix⟩
  have hsum: ∀ z ∈ MulAction.fixedPoints G X,
      ∑ g:G, (1/Fintype.card G:ℝ)*dist z (g • y)^2 = dist y z^2 := fun z hz => by
    have hd: ∀ g:G, dist z (g • y) = dist y z := fun g => by
      conv_lhs => rw [← hz g]
      rw [dist_smul, dist_comm]
    simp only [hd]
    rw [← Finset.sum_mul, h1, one_mul]
  refine pEqProj hF hfix ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_)
  rw [← hsum b hfix, ← hsum _ (projMem hF y)]
  exact distBd107 Finset.univ _ (fun g:G => g • y) h0 h1 _
end APF.CAT0.MetConvex
end
end

/- P.M98918 -/
section
open Filter Topology Set
open scoped NNReal
noncomputable section
namespace APF
namespace CAT0
variable {X:Type*} [MetricSpace X] {γ γ':ℝ≥0 → X} {c c':ℝ}
/-- 用商定义distA2 -/
def distA2 (γ:ℝ≥0 → X) (n:X) (t:ℝ≥0):ℝ := (dist (γ 0) (γ t)^2-dist n (γ t)^2)/(2*t)
/-- 子模系中有limTop γ n=b -/
theorem bId6 {n:X} {b:ℝ} (h:Tendsto (distA2 γ n) atTop (𝓝 b)):limTop γ n = b := h.limUnder_eq
/-- 将limTop值化为limTop γ n -/
theorem distEqGt {Y:Type*} [MetricSpace Y] {g:X → Y} (hg:Isometry g) (γ:ℝ≥0 → X) (n:X) :
    limTop (fun t => g (γ t)) (g n) = limTop γ n := by
  simp only [limTop, hg.dist_eq]
/-- 子模系中极限为零 -/
theorem tendstoGeTop2 (a:ℝ):Tendsto (fun t:ℝ≥0 => a/(2*(t:ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)
/-- 由同余性得limTop γ (γ 0)=0 -/
theorem lamEqZero (γ:ℝ≥0 → X):limTop γ (γ 0) = 0 :=
  bId6 (tendsto_const_nhds.congr fun t => by rw [distA2, sub_self, zero_div])
/-- 改写验证DistUnder -/
theorem distZeroMulGt (p:X):DistUnder (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]
/-- 由同余性证limTop为零 -/
theorem valEqZero333 (p n:X):limTop (fun _ => p) n = 0 :=
  bId6 ((tendstoGeTop2 (-dist n p^2)).congr fun t => by simp [distA2])
/-- 改写得dist (γ 0) (γ t)=c*t -/
theorem DistUnder.dist46 (h:DistUnder γ c) (t:ℝ≥0):dist (γ 0) (γ t) = c*t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]
variable [CAT0 X]
/-- 清分母，把γ s化为geodesicPt -/
theorem DistUnder.plusLeEq (h:DistUnder γ c) {s t:ℝ≥0} (hst:s ≤ t) (ht:0 < t) :
    γ s = geodesicPt (γ 0) (γ t) (s/t) := by
  have ht':(0:ℝ) < t := ht
  have hst':(s:ℝ) ≤ t := hst
  have cn := distle (γ 0) (γ t) (γ s) (t := s/t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist46, h.dist46, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero:(1-(s:ℝ)/t)*(c*s)^2+s/t*(c*(t-s))^2-s/t*(1-s/t)*(c*t)^2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))
/-- 清分母证distA2反单调 -/
theorem DistUnder.antitoneOnGeDist (h:DistUnder γ c) (n:X) :
    AntitoneOn (fun t:ℝ≥0 => distA2 γ n t+dist n (γ 0)^2/(2*t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs':(0:ℝ) < s := hs
  have ht':(0:ℝ) < t := ht
  have hst':(s:ℝ) ≤ t := hst
  have cn := distle (γ 0) (γ t) n (t := s/t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.plusLeEq hst ht, h.dist46] at cn
  simp only [distA2, h.dist46, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key:(t:ℝ)*dist n (γ s)^2 ≤
      (t-s)*dist n (γ 0)^2+s*dist n (γ t)^2-s*(t-s)*t*c^2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith
omit [CAT0 X] in
/-- 用和控制相反数 -/
theorem DistUnder.distBd219 (h:DistUnder γ c) (n:X) {t:ℝ≥0} (ht:0 < t) :
    -(c*dist n (γ 0)) ≤ distA2 γ n t+dist n (γ 0)^2/(2*t) := by
  have ht':(0:ℝ) < t := ht
  have triA := dist_triangle n (γ 0) (γ t)
  rw [h.dist46] at triA
  have sq := pow_le_pow_left₀ dist_nonneg triA 2
  rw [distA2, h.dist46, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith
/-- 用和控制limTop γ n -/
theorem DistUnder.distBd217 (h:DistUnder γ c) (n:X):Tendsto (distA2 γ n) atTop (𝓝 (limTop γ n)) ∧
    ∀ t, 0 < t → limTop γ n ≤ distA2 γ n t+dist n (γ 0)^2/(2*t) := by
  set g := fun t:ℝ≥0 => distA2 γ n t+dist n (γ 0)^2/(2*t) with hg
  have anti:Antitone fun t:ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitoneOnGeDist n (show (0:ℝ≥0) < max s 1 from lt_max_of_lt_right one_pos) (show (0:ℝ≥0) < max t 1 from lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd:BddBelow (range fun t:ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.distBd219 n (lt_max_of_lt_right one_pos)⟩
  have lim:Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim':Tendsto (distA2 γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendstoGeTop2 (dist n (γ 0)^2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [bId6 lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitoneOnGeDist n ht (ht.trans_le hs) hs
/-- 子模系中(distA2的收敛性 -/
theorem DistUnder.tendstoDist (h:DistUnder γ c) (n:X):Tendsto (distA2 γ n) atTop (𝓝 (limTop γ n)) :=
  (h.distBd217 n).1
/-- 用和控制幂 -/
theorem DistUnder.distBd127 (h:DistUnder γ c) (n:X) :
    dist n (γ 1)^2 ≤ dist n (γ 0)^2+c^2-2*limTop γ n := by
  have := (h.distBd217 n).2 1 one_pos
  rw [distA2, h.dist46, NNReal.coe_one] at this
  linarith
/-- 用D*dist n n'控制差 -/
theorem DistUnder.subLeDist30 (h:DistUnder γ c) (h':DistUnder γ' c') {D:ℝ} (hD: ∀ t, dist (γ t) (γ' t) ≤ D*t)
    (n n':X):(limTop γ n-limTop γ' n)-(limTop γ n'-limTop γ' n') ≤ D*dist n n' := by
  refine le_of_tendsto (((h.tendstoDist n).sub (h'.tendstoDist n)).sub
    ((h.tendstoDist n').sub (h'.tendstoDist n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht':(0:ℝ) < t := ht
  have q := distBd4 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [distA2, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith
/-- 用D*dist n n'控制两项之差 -/
theorem DistUnder.subLeDist24 (h:DistUnder γ c) (h':DistUnder γ' c') {D:ℝ} (hD: ∀ t, dist (γ t) (γ' t) ≤ D*t)
    (n n':X): |(limTop γ n-limTop γ' n)-(limTop γ n'-limTop γ' n')| ≤ D*dist n n' := by
  have h₁ := h.subLeDist30 h' hD n n'
  have h₂ := h.subLeDist30 h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩
/-- 用c*dist n n'控制两项之差 -/
theorem DistUnder.subLeDist11 (h:DistUnder γ c) (n n':X): |limTop γ n-limTop γ n'| ≤ c*dist n n' := by
  simpa only [valEqZero333, sub_zero] using h.subLeDist24 (distZeroMulGt (γ 0))
    (fun t => by rw [dist_comm, h.dist46]) n n'
/-- 子模系中limTop γ连续 -/
theorem DistUnder.contGt3 (h:DistUnder γ c):Continuous (limTop γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.subLeDist11 n n').continuous
/-- 将limTop值化为ξ*limTop γ n -/
theorem DistUnder.mul315 (h:DistUnder γ c) (ξ:ℝ≥0) (n:X):limTop (fun t => γ (t*ξ)) n = ξ*limTop γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, valEqZero333, NNReal.coe_zero, zero_mul]
  have hAevalIffEval:(0:ℝ) < ξ := hξ
  have lim:Tendsto (fun t:ℝ≥0 => t*ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hAevalIffEval
  refine bId6 ((((h.tendstoDist n).comp lim).const_mul (ξ:ℝ)).congr fun t => ?_)
  simp only [distA2, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp
end CAT0
end APF
end
end

/- P.M64211 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 验证和满足proj -/
theorem projLeDist {K:Set X} (h:ClNonemp K) (x:X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x)^2+dist (proj K x) y^2 ≤ dist x y^2 :=
  (tEqPoly K x).choose_spec h
/-- 子模系中有proj K x∈K -/
theorem projMem {K:Set X} (h:ClNonemp K) (x:X):proj K x ∈ K := (projLeDist h x).1
/-- 验证和满足dist -/
theorem distBd36 [Nonempty X] {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
    (h1: ∑ i ∈ s, w i = 1) (z:X):dist z (distInter s w x)^2 + ∑ i ∈ s, w i*dist (distInter s w x) (x i)^2 ≤
      ∑ i ∈ s, w i*dist z (x i)^2 := (distBd50 s w x).choose_spec h0 h1 z
/-- 推出dist x (proj K x)≤dist x y -/
theorem distBd14 {K:Set X} (h:ClNonemp K) (x:X) {y:X} (hy:y ∈ K):dist x (proj K x) ≤ dist x y :=
  MetConvex.distBd14 h x hy
/-- 子模系中有p=proj K x -/
theorem pEqProj {K:Set X} (h:ClNonemp K) {x p:X} (hp:p ∈ K) (hd:dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  MetConvex.pEqProj h hp hd
/-- 子模系中有proj K x=x -/
theorem projEqX {K:Set X} (h:ClNonemp K) {x:X} (hx:x ∈ K):proj K x = x :=
  MetConvex.projEqX h hx
/-- K换成K'不改变投影 -/
theorem proj4 {K K':Set X} (h:ClNonemp K) (h':ClNonemp K') (hs:K ⊆ K') {x:X}
    (hx:proj K' x ∈ K):proj K x = proj K' x :=
  MetConvex.proj4 h h' hs hx
/-- f与投影换序 -/
theorem proj5 {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:Isometry f) {K:Set X}
    (h:ClNonemp K) (x:X):f (proj K x) = proj (f '' K) (f x) :=
  MetConvex.proj5 hf h x
/-- 推出LipschitzWith 1 (proj K) -/
theorem lipschitzProj {K:Set X} (h:ClNonemp K):LipschitzWith 1 (proj K) :=
  MetConvex.lipschitzProj h
/-- 选取p控制dist p x -/
theorem distLeR {G:Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x:X) (r:ℝ)
    (h: ∀ g:G, dist (g • x) x ≤ r): ∃ p, (∀ g:G, g • p = p) ∧ dist p x ≤ r :=
  MetConvex.distLeR x r h
/-- 验证子模系的ClNonemp -/
theorem mulFixPoints {G:Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h:(MulAction.fixedPoints G X).Nonempty):ClNonemp (MulAction.fixedPoints G X) :=
  MetConvex.mulFixPoints h
/-- 验证tendstoGtProj -/
theorem tendstoGtProj {ι:Type*} [SemilatticeSup ι] [Nonempty ι] {K:ι → Set X} (h: ∀ n, ClNonemp (K n))
    (hK:Antitone K) (ne:(⋂ n, K n).Nonempty) (x:X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  MetConvex.tendstoGtProj h hK ne x
/-- 构造ClNonemp所需见证 -/
theorem clGtProj {ι:Type*} [SemilatticeSup ι] [Nonempty ι] {K:ι → Set X} (h: ∀ n, ClNonemp (K n))
    (hK:Monotone K) (x:X):ClNonemp (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨MetConvex.clAux h hK, MetConvex.clGtProj h hK x⟩
section dist18
variable [Nonempty X] {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
  (h1: ∑ i ∈ s, w i = 1)
include h0 h1
/-- 推出distInter s w x∈K -/
theorem kMem3 {K:Set X} (hK:ClNonemp K) (hx: ∀ i ∈ s, x i ∈ K):distInter s w x ∈ K :=
  MetConvex.kMem3 s w x h0 h1 hK hx
/-- f与distInter换序 -/
theorem kRangeGt {Y:Type*} [MetricSpace Y] [CAT0 Y] [Nonempty Y] {f:X → Y} (hf:Isometry f) :
    f (distInter s w x) = distInter s w fun i => f (x i) :=
  MetConvex.kRangeGt s w x h0 h1 hf
/-- 逐项相加控制距离 -/
theorem distBd58 (y:ι → X):dist (distInter s w x) (distInter s w y) ≤ ∑ i ∈ s, w i*dist (x i) (y i) :=
  MetConvex.distBd58 s w x h0 h1 y
/-- 核对distInter的等式 -/
theorem sumBGt {κ:Type*} (t:Finset κ) (e:κ ≃ ι) (he: ∀ k, k ∈ t ↔ e k ∈ s) :
    distInter t (fun k => w (e k)) (fun k => x (e k)) = distInter s w x :=
  MetConvex.sumBGt s w x h0 h1 t e he
end dist18
/-- 把基数化为投影 -/
theorem univEqProj [Nonempty X] {G:Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y:X) :
    distInter Finset.univ (fun _:G => (1/Fintype.card G:ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  MetConvex.univEqProj y
end CAT0
end APF
end
end

/- P.M86073 -/
section
noncomputable section
namespace APF
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 1/(n+2):ℝ属于Set.Icc -/
theorem addIcc2 (n:ℕ):(1/(n+2):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
/-- 把distUnder化为geodesicPt -/
theorem add234 (x:ℕ → X) (n:ℕ) :
    distUnder x (n+1) = geodesicPt (distUnder x n) (x (n+1)) (1/(n+2)) := rfl
/-- 归纳证x换成y不改变distUnder -/
theorem leSuccEq {x y:ℕ → X} (n:ℕ) (h: ∀ i ≤ n, x i = y i):distUnder x n = distUnder y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [add234, add234, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]
/-- 清分母时用商控制D' -/
theorem addBd140 (n:ℕ) {D D' R:ℝ} (hD:D ≤ R/(n+1))
    (h:D' ≤ (1-1/(n+2))^2*D+(1/(n+2))^2*R):D' ≤ R/((n+1:ℕ)+1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring
/-- 控制测地插值之间的距离 -/
theorem distBd153 {s u p:X} {α:ℝ} (hα:α ∈ Set.Icc (0:ℝ) 1)
    (h:dist s p^2+dist p u^2 ≤ dist s u^2) :
    dist (geodesicPt s u α) p^2 ≤ (1-α)^2*dist s p^2+α^2*dist u p^2 := by
  have cn := distle s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith
section Orbit
variable {G:Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]
/-- 用mulFixPoints推出ClNonemp -/
theorem mulFixPoints3 (y:X):ClNonemp (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := distLeR (G := G) y (∑ g:G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g:G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact mulFixPoints ⟨p, hp⟩
/-- 改写证g•y换成y不改变距离 -/
theorem dist134 (y:X) (g:G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← projMem (mulFixPoints3 (G := G) y) y g, dist_smul]
/-- 用和式控制基数 -/
theorem cardLeDist (y s:X) :
    Fintype.card G*(dist s (proj (MulAction.fixedPoints G X) y)^2 +
      dist y (proj (MulAction.fixedPoints G X) y)^2) ≤ ∑ g:G, dist s (g • y)^2 := by
  have:Nonempty X := ⟨y⟩
  have card:(0:ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := distBd36 Finset.univ (fun _:G => (1/Fintype.card G:ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [univEqProj, dist_comm (proj _ y), dist134, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith
/-- 用基数控制和式 -/
theorem distLeCard35 (y s:X) {α:ℝ} (hα:α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g:G, dist (geodesicPt s (g • y) α) (proj (MulAction.fixedPoints G X) y)^2 ≤
      Fintype.card G*((1-α)^2*dist s (proj (MulAction.fixedPoints G X) y)^2 +
        α^2*dist y (proj (MulAction.fixedPoints G X) y)^2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g:G):dist (geodesicPt s (g • y) α) p^2 ≤
      (1-α)*dist s p^2+α*dist y p^2-α*(1-α)*dist s (g • y)^2 := by
    have := distle s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist134] at this
  have total := Finset.sum_le_sum fun g (_:g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (cardLeDist (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith
/-- 由distUnder构造fixPoints -/
def fixPoints (y:X) {n:ℕ} (g:Fin (n+1) → G):X :=
  distUnder (fun k => if h:k < n+1 then g ⟨k, h⟩ • y else y) n
omit [Fintype G] [IsIsometricSMul G X] in
/-- 把fixPoints化为geodesicPt -/
theorem add441 (y:X) {n:ℕ} (g:Fin (n+1) → G) (a:G) :
    fixPoints y (Fin.snoc g a:Fin (n+2) → G) = geodesicPt (fixPoints y g) (a • y) (1/(n+2)) := by
  rw [fixPoints, add234, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine leSuccEq n fun i hi => ?_
    have lt:i < n+1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)
/-- 归纳时用商控制基数 -/
theorem distBd154 (y:X) (n:ℕ) :
    (∑ g:Fin (n+1) → G, dist (fixPoints y g) (proj (MulAction.fixedPoints G X) y)^2) /
      (Fintype.card G:ℝ)^(n+1) ≤ dist y (proj (MulAction.fixedPoints G X) y)^2/(n+1) := by
  have card:(0:ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g:Fin 1 → G):fixPoints y g = g 0 • y := rfl
    simp [first, dist134, card.ne']
  | succ n ih =>
    refine addBd140 n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g:Fin (n+1) → G) :=
      distLeCard35 (G := G) y (fixPoints y g) (addIcc2 n)
    simp only [← add441] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring
end Orbit
end CAT0
end APF
end
end

/- P.M58648 -/
section
noncomputable section
namespace APF
namespace CAT0
variable {X:Type*} [MetricSpace X]
/-- 用求和定义distA8 -/
def distA8 {q:ℕ} (x:(Fin q → Bool) → X):ℝ := ∑ s, dist (x s) (x fun i => !s i)^2
/-- 用二重和定义distUpdate -/
def distUpdate {q:ℕ} (x:(Fin q → Bool) → X):ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i)))^2
/-- 取cons10为x (Fin.cons b s) -/
def cons10 {q:ℕ} (x:(Fin (q+1) → Bool) → X) (b:Bool) (s:Fin q → Bool):X := x (Fin.cons b s)
variable {q:ℕ}
/-- 按定义证明cons11 -/
theorem cons11 (f:(Fin (q+1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s:Fin q → Bool, (f (Fin.cons true s)+f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl
/-- 将布尔值展开为求和 -/
theorem sum383 (f:(Fin q → Bool) → ℝ): ∑ s:Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _:Fin q => Equiv.boolNot).sum_comp f
/-- 分情形证fun与cons换序 -/
theorem cons2 (b:Bool) (s:Fin q → Bool) :
    (fun i => !(Fin.cons b s:Fin (q+1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i
/-- 由distA8推得distGt6 -/
theorem distGt6 (x:(Fin (q+1) → Bool) → X):distA8 x = ∑ s:Fin q → Bool,
    (dist (cons10 x true s) (cons10 x false fun i => !s i)^2 +
      dist (cons10 x false s) (cons10 x true fun i => !s i)^2) := by
  simp only [distA8, cons11, cons2, cons10, Bool.not_true, Bool.not_false]
/-- 逐项，将distUpdate化为和 -/
theorem distUpdateE (x:(Fin (q+1) → Bool) → X):distUpdate x = distUpdate (cons10 x true) +
    distUpdate (cons10 x false)+2 * ∑ s, dist (cons10 x true s) (cons10 x false s)^2 := by
  simp only [distUpdate, cons11, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, cons10, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring
variable [CAT0 X]
/-- 用和式控制distA8 x -/
theorem distBd228 (x:(Fin (q+1) → Bool) → X):distA8 x ≤ distA8 (cons10 x true) +
    distA8 (cons10 x false)+2 * ∑ s, dist (cons10 x true s) (cons10 x false s)^2 := by
  have flip := sum383 fun s => dist (cons10 x true s) (cons10 x false s)^2
  rw [distGt6, two_mul]
  nth_rewrite 1 [← flip]
  simp only [distA8, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := distBd43 (cons10 x true s) (cons10 x false s) (cons10 x false fun i => !s i)
    (cons10 x true fun i => !s i)
  rw [dist_comm (cons10 x false fun i => !s i), dist_comm (cons10 x true fun i => !s i) (cons10 x true s)]
    at four
  linarith
/-- 对q归纳得distA8 x≤distUpdate x -/
theorem distLeUpdate (x:(Fin q → Bool) → X):distA8 x ≤ distUpdate x := by
  induction q with
  | zero =>
    have statement_eq_proof_type (s:Fin 0 → Bool):(fun i => !s i) = s := Subsingleton.elim _ _
    simp [distA8, distUpdate, statement_eq_proof_type]
  | succ q ih =>
    have step := distBd228 x
    rw [distUpdateE]
    linarith [ih (cons10 x true), ih (cons10 x false)]
end CAT0
end APF
end
end

/- P.M70436 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 规定RMA的结构 -/
class RMA (X:Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul': ∀ x:X, (0:ℝ≥0) • x = 0
  dist_smul_eq_mul: ∀ (a:ℝ≥0) (x y:X), dist (a • x) (a • y) = a*dist x y
  dist_smul_smul_eq_abs_sub: ∀ (a b:ℝ≥0) (x:X), dist (a • x) (b • x) = |(a:ℝ)-b| * dist x 0
namespace RMA
variable {X:Type*} [MetricSpace X] [RMA X]
/-- 取radius为dist x 0 -/
def radius (x:X):ℝ := dist x 0
/-- 用商定义cPair -/
def cPair (x y:X):ℝ := (radius x^2+radius y^2-dist x y^2)/2
variable [CAT0 X]
/-- 用数乘定义box -/
def box (x y:X):X := (2:ℝ≥0) • CAT0.mid x y
/-- 要求SmulInfixl含zero及smul -/
structure SmulInfixl (K:Set X):Prop where
  zero:(0:X) ∈ K
  smul: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box: ∀ x ∈ K, ∀ y ∈ K, (APF.RMA.box x y) ∈ K
  add: ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, cPair z (APF.RMA.box x y) = cPair z x+cPair z y
/-- 要求cPair z n+cPair z n'=0 -/
def BindD (n n' z:X):Prop := cPair z n+cPair z n' = 0
/-- 逐分支定义succBoxMem -/
def succBoxMem (x:ℕ → X):ℕ → X
  | 0 => 0
  | n+1 => (APF.RMA.box (succBoxMem x n) (x n))
end RMA
end APF
end
end

/- P.M50574 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.RMA.ZeroSpace
open CAT0
section Metric
variable {X:Type*} [MetricSpace X] [RMA X]
/-- 改写证a•(0:X)为零 -/
theorem valEqZero10 (a:ℝ≥0):a • (0:X) = 0 := by
  rw [← zero_smul' (0:X), ← mul_smul, mul_zero]
/-- 子模系中有0≤radius x -/
theorem valNN (x:X):0 ≤ radius x := dist_nonneg
/-- 子模系中radius (0:X)为零 -/
theorem valEqZero8:radius (0:X) = 0 := dist_self _
/-- 改写得radius (a•x)=a*radius x -/
theorem val3 (a:ℝ≥0) (x:X):radius (a • x) = a*radius x := by
  rw [radius, radius, ← dist_smul_eq_mul, valEqZero10]
/-- 改写证cPair的对称性 -/
theorem matE (x y:X):cPair x y = cPair y x := by rw [cPair, cPair, dist_comm, add_comm]
/-- 化简得cPair x x=radius x^2 -/
theorem matEqPow (x:X):cPair x x = radius x^2 := by simp [cPair]
/-- 化简得cPair x 0=0 -/
theorem matEqZero (x:X):cPair x 0 = 0 := by simp [cPair, radius]
/-- 改写得cPair 0 x=0 -/
theorem matEqZero2 (x:X):cPair 0 x = 0 := by rw [matE, matEqZero]
/-- 用配对展开距离平方 -/
theorem intIoi (x y:X):dist x y^2 = radius x^2+radius y^2-2*cPair x y := by rw [cPair]; ring
/-- 线性组合证双向比较得x=y -/
theorem xEqY {x y:X} (h:radius x^2+radius y^2 ≤ 2*cPair x y):x = y := by
  have h₁:dist x y^2 ≤ 0 := by rw [intIoi]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))
/-- 化简证函数连续 -/
theorem contGe:Continuous fun p:ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle: ∀ q:ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1*dist q.2 p.2 + |(q.1:ℝ)-p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul_eq_mul, ← dist_smul_smul_eq_abs_sub]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc:Continuous fun q:ℝ≥0 × X => q.1*dist q.2 p.2 + |(q.1:ℝ)-p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p
/-- 从配对中提出数乘因子 -/
theorem mat758 (a:ℝ≥0) (x y:X):cPair (a • x) (a • y) = a^2*cPair x y := by
  rw [cPair, cPair, val3, val3, dist_smul_eq_mul]; ring
end Metric
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 将数乘写作geodesicPt值 -/
theorem isoClEq (a:ℝ≥0) (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    a • geodesicPt x y t = geodesicPt (a • x) (a • y) t := by
  refine pId ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, dist13 x y ht]; ring
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, dist16 x y ht]; ring
/-- 将geodesicPt值化为c•x -/
theorem pLeEqEq (x:X) {a b c:ℝ≥0} {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) (hc:(c:ℝ) = (1-t)*a+t*b) :
    geodesicPt (a • x) (b • x) t = c • x := by
  refine (pId ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have:(a:ℝ)-c = t*(a-b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have:(c:ℝ)-b = (1-t)*(a-b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]
/-- 化简得geodesicPt 0 x t=t•x -/
theorem zeroOneSmulEq (x:X) {t:ℝ≥0} (ht:t ≤ 1):geodesicPt 0 x t = t • x := by
  have := pLeEqEq x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this
/-- 推出a*cPair x y≤cPair (a•x) y -/
theorem matBd219 {a:ℝ≥0} (ha:a ≤ 1) (x y:X):a*cPair x y ≤ cPair (a • x) y := by
  have h := distle 0 x y (t := a) ⟨a.2, ha⟩
  rw [zeroOneSmulEq x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [cPair, cPair, val3]
  simp only [radius]
  linarith
/-- 从配对中提出数乘因子 -/
theorem mat784 {a:ℝ≥0} (ha:a ≤ 1) (x y:X):cPair (a • x) y = a*cPair x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', matEqZero2]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (matBd219 ha x y)
  have h := matBd219 ha y (a • x)
  rw [mat758, matE y, matE y] at h
  linarith
/-- 从配对中提出数乘因子 -/
theorem mat4 (a:ℝ≥0) (x y:X):cPair (a • x) y = a*cPair x y := by
  rcases le_total a 1 with ha | ha
  · exact mat784 ha x y
  have h0:a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := mat784 (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]
/-- 从配对中提出数乘因子 -/
theorem matE2 (a:ℝ≥0) (x y:X):cPair x (a • y) = a*cPair x y := by
  rw [matE, mat4, matE]
/-- 从配对中提出数乘因子 -/
theorem mat9 (a b:ℝ≥0) (x y:X):cPair (a • x) (b • y) = a*b*cPair x y := by
  rw [mat4, matE2, mul_assoc]
/-- 反证得d≤0 -/
theorem aNonpos2 {d C:ℝ} (h: ∀ T:ℝ≥0, T*d ≤ C):d ≤ 0 := by
  by_contra hd
  have hd:0 < d := not_le.1 hd
  have h0:0 ≤ C := by simpa using h 0
  have h₁:(C+1)/d*d ≤ C := h ⟨(C+1)/d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith
/-- 推出IsGeodesicallyConcave (cPair z) -/
theorem mat147 (z:X):IsGeodesicallyConcave (cPair z) := fun x y t ht => by
  refine sub_nonpos.1 (aNonpos2 (C := ((1-t)*radius x^2+t*radius y^2-t*(1-t)*dist x y^2
    - radius (geodesicPt x y t)^2)/2) fun T => ?_)
  have h := distle x y (T • z) ht
  simp only [intIoi (T • z), mat4] at h
  linarith
/-- 展开测地线上的半径平方 -/
theorem powEqMat5 (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    radius (geodesicPt x y t)^2 = (1-t)^2*radius x^2+t^2*radius y^2+2*t*(1-t)*cPair x y := by
  have hxy := intIoi x y
  apply le_antisymm
  · have h := distle x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [radius] at h ⊢
    linarith
  · have h₁ := mat147 x x y t ht
    have h₂ := intIoi x (geodesicPt x y t)
    rw [dist13 x y ht, mul_pow, hxy] at h₂
    rw [matEqPow] at h₁
    linarith
end APF.RMA.ZeroSpace
end
end

/- P.M14695 -/
section
open Filter Topology Set
open scoped NNReal
noncomputable section
namespace APF
namespace CAT0
variable {X:Type*} [MetricSpace X] {γ:ℝ≥0 → X} {c:ℝ}
variable [CAT0 X]
/-- 由distA2推得distDropGt -/
theorem distDropGt (γ:ℝ≥0 → X) (s:ℝ≥0):IsGeodesicallyConcave fun n => distA2 γ n s := by
  intro x y t ht
  have cn := distle x y (γ s) ht
  have drop:0 ≤ t*(1-t)*dist x y^2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [distA2, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith
/-- 验证leConstMul2 -/
theorem DistUnder.leConstMul2 (h:DistUnder γ c):IsGeodesicallyConcave (limTop γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendstoDist x).const_mul _).add ((h.tendstoDist y).const_mul _))
    (h.tendstoDist _) fun s => distDropGt γ s x y t ht
end CAT0
end APF
end
end

/- P.M29940 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X:Type*} [MetricSpace X] [CAT0 X]
/-- 把距离界分成两段 -/
private theorem distBd287 {K:Set X} (h:ClNonemp K) (u y:X) :
    dist u (proj K y)^2 ≤ dist u (proj K u)^2+dist u y^2 := by
  have four := distBd43 u (proj K u) (proj K y) y
  have angle := (projLeDist h y).2 _ (projMem h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith
/-- 验证distBd119 -/
theorem distBd119 (q:ℕ) (x:(Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i)^2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i)))^2 := distLeUpdate x
/-- 用商控制基数 -/
theorem distBd76 {G:Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y:X) (n:ℕ) :
    (∑ g:Fin (n+1) → G, dist (distUnder (fun k => if h:k < n+1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y)^2)/(Fintype.card G:ℝ)^(n+1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y)^2/(n+1) := distBd154 y n
/-- 把距离界分成两段 -/
theorem distBd178 {r:Type} [DecidableEq r] {K:Finset r → Set X} (h:CommuteMvP K) (y:X) (S T:Finset r) :
    dist y (proj (K (S ∩ T)) y)^2 ≤ dist y (proj (K S) y)^2+dist y (proj (K T) y)^2 := by
  have mem := h.projMem S T _ (projMem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (distBd14 (h.cc _) y mem) 2).trans (distBd287 (h.cc S) y _)
/-- 核验子模系中的limTop -/
theorem distProj {γ:ℝ≥0 → X} {c:ℝ} (h:DistUnder γ c):IsGeodesicallyConcave (limTop γ) := h.leConstMul2
/-- 把距离界分成两段 -/
theorem distBd101 {K:Set X} (h:ClNonemp K) (u y:X) :
    dist u (proj K y)^2 ≤ dist u (proj K u)^2+dist u y^2 := distBd287 h u y
/-- 归纳时用r控制距离 -/
theorem distLeR3 {x y:ℕ → X} {r:ℝ} (n:ℕ) (h: ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (distUnder x n) (distUnder y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := addIcc2 n
    have toLexE := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (distgeodesicle _ _ _ _ hα).trans ?_
    linarith
/-- 对n归纳得distUnder x n∈K -/
theorem kMem4 {K:Set X} (hK:IsGeodesicallyConvex K) {x:ℕ → X} (n:ℕ) (h: ∀ i ≤ n, x i ∈ K) :
    distUnder x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (addIcc2 n)
/-- 对n归纳证f与distUnder换序 -/
theorem succDistGt {Y:Type*} [MetricSpace Y] [CAT0 Y] {f:X → Y} (hf:Isometry f) (x:ℕ → X) (n:ℕ) :
    f (distUnder x n) = distUnder (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add234, add234, lipschitzEqEq hf _ _ (addIcc2 n), ih]
/-- 归纳时用r^2/(n+1)控制幂 -/
theorem distLePow9 {x:ℕ → X} {p:X} {r:ℝ} (n:ℕ) (hr: ∀ i ≤ n, dist (x i) p ≤ r)
    (h: ∀ i < n, dist (distUnder x i) p^2+dist p (x (i+1))^2 ≤ dist (distUnder x i) (x (i+1))^2) :
    dist (distUnder x n) p^2 ≤ r^2/(n+1) := by
  induction n with
  | zero => simpa [distUnder] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine addBd140 n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (distBd153 (addIcc2 n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end CAT0
end APF
end
end

/- P.M19347 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.RMA.ZeroSpace
open CAT0
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 1/2:ℝ属于Set.Icc -/
theorem latIffDen:(1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
/-- 改写证交换box的两个输入 -/
theorem boxMidEqL (x y:X):(APF.RMA.box x y) = (APF.RMA.box y x) := by rw [box, box, mid2]
/-- 用cPair控制和 -/
theorem matBd (z x y:X):cPair z x+cPair z y ≤ cPair z (APF.RMA.box x y) := by
  have h := mat147 z x y _ latIffDen
  rw [box, matE2, mid, NNReal.coe_ofNat]
  linarith
/-- 用配对展开半径平方 -/
theorem powEqMat (x y:X):radius (APF.RMA.box x y)^2 = radius x^2+radius y^2+2*cPair x y := by
  rw [box, val3, mul_pow, mid, powEqMat5 x y latIffDen, NNReal.coe_ofNat]; ring
/-- 把距离界分成两段 -/
theorem distBd (x y x' y':X):dist (APF.RMA.box x y) (APF.RMA.box x' y') ≤ dist x x'+dist y y' := by
  have h := distgeodesicle x y x' y' latIffDen
  rw [box, box, dist_smul_eq_mul, mid, mid, NNReal.coe_ofNat]
  linarith
/-- 拆配对并提取半径平方 -/
theorem mat31 (x y:X):cPair x (APF.RMA.box x y) = radius x^2+cPair x y := by
  have h := intIoi x (geodesicPt x y (1/2))
  rw [dist13 x y latIffDen, mul_pow, intIoi x y, powEqMat5 x y latIffDen] at h
  rw [box, matE2, mid, NNReal.coe_ofNat]
  linarith
/-- 环化简，将dist值化为radius y -/
theorem dist4 (x y:X):dist x (APF.RMA.box x y) = radius y := by
  rw [← pow_left_inj₀ dist_nonneg (valNN y) two_ne_zero, intIoi, mat31, powEqMat]; ring
/-- 用积控制和 -/
theorem matLeDist3 (x x' y y':X):cPair x y-cPair x' y-cPair x y'+cPair x' y' ≤ dist x x'*dist y y' := by
  have h := distBd4 x x' y y'
  simp only [intIoi] at h
  linarith
/-- 改写证线性组合证函数连续 -/
theorem contGt:Continuous fun p:X × X => (APF.RMA.box p.1 p.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (distBd _ _ _ _).trans ?_).continuous
  have h₁:dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂:dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith
/-- 线性组合得w=(APF.RMA.box x y) -/
theorem wId {w x y:X} (h:radius w ≤ radius (APF.RMA.box x y)) (h':radius (APF.RMA.box x y)^2 ≤ cPair w x+cPair w y):w = (APF.RMA.box x y) := by
  have h₁ := pow_le_pow_left₀ (valNN w) h 2
  have h₂ := matBd w x y
  exact xEqY (by linarith)
/-- 推出w=(APF.RMA.box x y) -/
theorem wE19 {w x y:X} (h:radius w^2 ≤ radius (APF.RMA.box x y)^2) (h':radius (APF.RMA.box x y)^2 ≤ cPair w x+cPair w y) :
    w = (APF.RMA.box x y) := wId (le_of_sq_le_sq h (valNN _)) h'
/-- 将数乘写作APF.RMA.box值 -/
theorem boxE (a:ℝ≥0) (x y:X):a • (APF.RMA.box x y) = (APF.RMA.box (a • x) (a • y)) := by
  rw [box, box, mid, mid, ← isoClEq a x y latIffDen, ← mul_smul, ← mul_smul, mul_comm]
/-- 环化简，将box值化为(a+b)•x -/
theorem add5 (a b:ℝ≥0) (x:X):(APF.RMA.box (a • x) (b • x)) = (a+b) • x := by
  rw [box, mid, pLeEqEq x (c := (a+b)/2) latIffDen (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]
/-- 化简得(APF.RMA.box x 0)=x -/
theorem boxEqTop (x:X):(APF.RMA.box x 0) = x := by
  simpa only [one_smul, zero_smul', add_zero] using add5 1 0 x
/-- 把geodesicPt化为APF.RMA.box -/
theorem toNNRealId2 (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    geodesicPt x y t = (APF.RMA.box ((1-t).toNNReal • x) (t.toNNReal • y)) := by
  have h₁:((1-t).toNNReal:ℝ) = 1-t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂:(t.toNNReal:ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn:radius (APF.RMA.box ((1-t).toNNReal • x) (t.toNNReal • y))^2 =
      (1-t)^2*radius x^2+t^2*radius y^2+2*t*(1-t)*cPair x y := by
    rw [powEqMat, val3, val3, mat9, h₁, h₂]; ring
  refine wE19 (by rw [hn, powEqMat5 x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (mat147 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (mat147 y x y t ht) ht.1
  rw [matEqPow] at hx hy
  rw [matE y x] at hy
  rw [hn, matE2, matE2, h₁, h₂, matE (geodesicPt x y t) x, matE (geodesicPt x y t) y]
  linarith
/-- 拆配对并提取半径平方 -/
theorem mat306 (V x:X) (s:ℝ≥0):cPair V (APF.RMA.box x (s • V)) = cPair V x+s*radius V^2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', boxEqTop]
  have h := mat31 (s • V) x
  rw [boxMidEqL, mat4, mat4, val3] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring
/-- 环化简证合并两次box运算 -/
theorem add100 (V x:X) (s r:ℝ≥0):(APF.RMA.box (APF.RMA.box x (s • V)) (r • V)) = (APF.RMA.box x ((s+r) • V)) := by
  have hn:radius (APF.RMA.box x ((s+r) • V))^2 = radius x^2+(s+r)^2*radius V^2+2*(s+r)*cPair V x := by
    rw [powEqMat, val3, matE2, matE x, NNReal.coe_add]; ring
  refine wE19 (le_of_eq ?_) ?_
  · rw [hn, powEqMat, powEqMat, val3, val3, matE2, matE2, matE _ V, matE _ V,
      mat306]
    ring
  · have hx := matBd x (APF.RMA.box x (s • V)) (r • V)
    rw [mat31, matE2, matE2, matE x V] at hx
    rw [hn, matE2, matE (APF.RMA.box _ _) x, matE (APF.RMA.box _ _) V, mat306, mat306, NNReal.coe_add]
    linarith
/-- 化简证函数反单调 -/
theorem antitoneGeDist (V x y:X):Antitone fun t:ℝ≥0 => dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [add100, dist_self, add_zero] using distBd (APF.RMA.box x (s • V)) (r • V) (APF.RMA.box y (s • V)) (r • V)
/-- 归纳时用cPair控制和式 -/
theorem rangeLeMat (z:X) (x:ℕ → X) (n:ℕ): ∑ i ∈ Finset.range n, cPair z (x i) ≤ cPair z (succBoxMem x n) := by
  induction n with
  | zero => simp [succBoxMem, matEqZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, succBoxMem]
    exact (add_le_add_left ih _).trans (matBd _ _ _)
/-- 归纳，将distUnder化为数乘 -/
theorem add52 (x:ℕ → X) (n:ℕ):distUnder x n = ((n:ℝ≥0)+1)⁻¹ • succBoxMem x (n+1) := by
  induction n with
  | zero => simp [distUnder, succBoxMem, boxMidEqL (0:X), boxEqTop]
  | succ n ih =>
    have hn:(0:ℝ) < n+2 := by positivity
    have ht:(1/(n+2):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁:(1-1/(n+2):ℝ).toNNReal*((n:ℝ≥0)+1)⁻¹ = (((n+1:ℕ):ℝ≥0)+1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂:(1/(n+2):ℝ).toNNReal = (((n+1:ℕ):ℝ≥0)+1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [distUnder, toNNRealId2 _ _ ht, ih, ← mul_smul, h₁, h₂, ← boxE, succBoxMem.eq_2 x (n+1)]
section Flat
variable {K:Set X} {x y z:X}
/-- 把box嵌套改为右结合 -/
theorem boxMatIdEq (h:SmulInfixl K) (hx:x ∈ K) (hy:y ∈ K) (hz:z ∈ K):(APF.RMA.box (APF.RMA.box x y) z) = (APF.RMA.box x (APF.RMA.box y z)) := by
  have hxy := h.box x hx y hy
  have hn:radius (APF.RMA.box (APF.RMA.box x y) z)^2 = radius (APF.RMA.box x (APF.RMA.box y z))^2 := by
    rw [powEqMat, powEqMat, powEqMat, powEqMat, matE _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      matE z x, matE z y]
    ring
  refine wE19 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, matEqPow]
end Flat
end APF.RMA.ZeroSpace
end
end

/- P.M07101 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.RMA.ZeroSpace
open CAT0
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 验证幂满足cPair -/
theorem proj6 {K:Set X} (h:ClNonemp K) (hs: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z:X) :
    cPair z (proj K z) = radius (proj K z)^2 ∧ ∀ u ∈ K, cPair z u ≤ cPair (proj K z) u := by
  have key: ∀ u ∈ K, radius (proj K z)^2+cPair z u ≤ cPair z (proj K z)+cPair (proj K z) u := fun u hu => by
    have := (projLeDist h z).2 u hu
    simp only [intIoi] at this
    linarith
  have h₀ := key _ (hs 0 _ (projMem h z))
  have h₂ := key _ (hs 2 _ (projMem h z))
  simp only [matE2, matEqPow, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩
omit [CAT0 X] in
/-- 逐项，把有限和化为和 -/
theorem distEqSum2 {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h1: ∑ i ∈ s, w i = 1) (u:X) :
    ∑ i ∈ s, w i*dist u (x i)^2 =
      radius u^2 + ∑ i ∈ s, w i*radius (x i)^2-2 * ∑ i ∈ s, w i*cPair (x i) u := by
  rw [← one_mul (radius u^2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [intIoi, matE]; ring
/-- 由distEqSum2推得sumEqPow -/
theorem sumEqPow [Nonempty X] {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
    (h1: ∑ i ∈ s, w i = 1):(∀ u, ∑ i ∈ s, w i*cPair (x i) u ≤ cPair (distInter s w x) u) ∧
      ∑ i ∈ s, w i*cPair (x i) (distInter s w x) = radius (distInter s w x)^2 := by
  have key: ∀ u, radius (distInter s w x)^2 + ∑ i ∈ s, w i*cPair (x i) u ≤
      ∑ i ∈ s, w i*cPair (x i) (distInter s w x)+cPair (distInter s w x) u := fun u => by
    have := distBd36 s w x h0 h1 u
    rw [distEqSum2 s w x h1, distEqSum2 s w x h1, intIoi, matE u] at this
    linarith
  have hsum: ∀ a:ℝ≥0, ∑ i ∈ s, w i*cPair (x i) (a • distInter s w x) = a * ∑ i ∈ s, w i*cPair (x i) (distInter s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [matE2]; ring
  have h₀ := key ((0:ℝ≥0) • distInter s w x)
  have h₂ := key ((2:ℝ≥0) • distInter s w x)
  rw [hsum, matE2, matEqPow] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩
/-- 将limTop值化为cPair x n -/
theorem tendstoEqGe (x n:X):limTop (fun t:ℝ≥0 => t • x) n = cPair x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁:Tendsto (fun t:ℝ≥0 => cPair x n-radius n^2/2/(t:ℝ)) atTop (𝓝 (cPair x n-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht':(t:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [intIoi, zero_smul', valEqZero8, matEqZero2, matE2, matE n x]
  field_simp
  ring
end APF.RMA.ZeroSpace
end
end

/- P.M10674 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace RMA
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
section Metric
omit [CAT0 X]
/-- 推出dist (a•x) (a•y)=a*dist x y -/
theorem distE (a:ℝ≥0) (x y:X):dist (a • x) (a • y) = a*dist x y := dist_smul_eq_mul a x y
/-- 子模系中数乘为零 -/
@[simp] theorem valEqZero3 (x:X):(0:ℝ≥0) • x = 0 := zero_smul' x
/-- 改写证a•(0:X)为零 -/
@[simp] theorem valEqZero10 (a:ℝ≥0):a • (0:X) = 0 := by
  rw [← valEqZero3 (0:X), ← mul_smul, mul_zero]
/-- 子模系中有0≤radius x -/
theorem valNN (x:X):0 ≤ radius x := dist_nonneg
/-- 子模系中radius (0:X)为零 -/
@[simp] theorem valEqZero8:radius (0:X) = 0 := dist_self _
/-- radius x为零的判据 -/
theorem iffEqZeroDist {x:X}:radius x = 0 ↔ x = 0 := dist_eq_zero
/-- 改写得radius (a•x)=a*radius x -/
theorem val3 (a:ℝ≥0) (x:X):radius (a • x) = a*radius x := by
  rw [radius, radius, ← distE, valEqZero10]
/-- 改写证cPair的对称性 -/
theorem matE (x y:X):cPair x y = cPair y x := by rw [cPair, cPair, dist_comm, add_comm]
/-- 化简得cPair x x=radius x^2 -/
theorem matEqPow (x:X):cPair x x = radius x^2 := by simp [cPair]
/-- 化简得cPair x 0=0 -/
@[simp] theorem matEqZero (x:X):cPair x 0 = 0 := by simp [cPair, radius]
/-- 改写得cPair 0 x=0 -/
@[simp] theorem matEqZero2 (x:X):cPair 0 x = 0 := by rw [matE, matEqZero]
/-- 用配对展开距离平方 -/
theorem intIoi (x y:X):dist x y^2 = radius x^2+radius y^2-2*cPair x y := by rw [cPair]; ring
/-- 推出|cPair x y|≤radius x*radius y -/
theorem matLeMul (x y:X): |cPair x y| ≤ radius x*radius y := by
  have h₁:dist x y ≤ radius x+radius y := dist_triangle_right x y 0
  have h₂: |radius x-radius y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), valNN x, valNN y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (radius x-radius y)]) h₂
  rw [sq_abs] at h₄
  rw [cPair, abs_le]
  constructor <;> nlinarith
/-- 展开证函数连续 -/
theorem contGtMat:Continuous fun p:X × X => cPair p.1 p.2 := by unfold cPair radius; fun_prop
/-- 子模系中函数连续 -/
theorem contGe:Continuous fun p:ℝ≥0 × X => p.1 • p.2 := ZeroSpace.contGe
/-- 化简得cPair (f x) (f y)=cPair x y -/
theorem mat120 {Y:Type*} [MetricSpace Y] [RMA Y] {f:X → Y} (hf:Isometry f) (h0:f 0 = 0) (x y:X) :
    cPair (f x) (f y) = cPair x y := by simp only [cPair, radius, ← h0, hf.dist_eq]
end Metric
/-- 从配对中提出数乘因子 -/
theorem mat9 (a b:ℝ≥0) (x y:X):cPair (a • x) (b • y) = a*b*cPair x y := ZeroSpace.mat9 a b x y
/-- 用cPair控制和 -/
theorem matBd (z x y:X):cPair z x+cPair z y ≤ cPair z (APF.RMA.box x y) := ZeroSpace.matBd z x y
/-- 用配对展开半径平方 -/
theorem powEqMat (x y:X):radius (APF.RMA.box x y)^2 = radius x^2+radius y^2+2*cPair x y := ZeroSpace.powEqMat x y
/-- 把距离界分成两段 -/
theorem distBd (x y x' y':X):dist (APF.RMA.box x y) (APF.RMA.box x' y') ≤ dist x x'+dist y y' := ZeroSpace.distBd x y x' y'
/-- 将dist值化为radius y -/
theorem dist4 (x y:X):dist x (APF.RMA.box x y) = radius y := ZeroSpace.dist4 x y
/-- 用积控制和 -/
theorem matLeDist3 (x x' y y':X):cPair x y-cPair x' y-cPair x y'+cPair x' y' ≤ dist x x'*dist y y' := ZeroSpace.matLeDist3 x x' y y'
/-- 把box嵌套改为右结合 -/
theorem SmulInfixl.elimA {K:Set X} (h:SmulInfixl K) {x y z:X} (hx:x ∈ K) (hy:y ∈ K) (hz:z ∈ K) :
    (APF.RMA.box (APF.RMA.box x y) z) = (APF.RMA.box x (APF.RMA.box y z)) := ZeroSpace.boxMatIdEq h hx hy hz
/-- 改写证交换box的两个输入 -/
theorem boxMidEqL (x y:X):(APF.RMA.box x y) = (APF.RMA.box y x) := by rw [box, box, CAT0.mid2]
/-- 推出(APF.RMA.box x 0)=x -/
@[simp] theorem boxEqTop (x:X):(APF.RMA.box x 0) = x := ZeroSpace.boxEqTop x
/-- 改写得(APF.RMA.box 0 x)=x -/
@[simp] theorem xIdL (x:X):(APF.RMA.box 0 x) = x := by rw [boxMidEqL, boxEqTop]
/-- 将数乘写作APF.RMA.box值 -/
theorem boxE (a:ℝ≥0) (x y:X):a • (APF.RMA.box x y) = (APF.RMA.box (a • x) (a • y)) := ZeroSpace.boxE a x y
/-- 将box值化为(a+b)•x -/
theorem add5 (a b:ℝ≥0) (x:X):(APF.RMA.box (a • x) (b • x)) = (a+b) • x := ZeroSpace.add5 a b x
/-- 将数乘写作CAT0.geodesicPt值 -/
theorem isoClEq (a:ℝ≥0) (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    a • CAT0.geodesicPt x y t = CAT0.geodesicPt (a • x) (a • y) t := ZeroSpace.isoClEq a x y ht
/-- 核对CAT0.geodesicPt与box相等 -/
theorem toNNRealId2 (x y:X) {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1) :
    CAT0.geodesicPt x y t = (APF.RMA.box ((1-t).toNNReal • x) (t.toNNReal • y)) := ZeroSpace.toNNRealId2 x y ht
/-- 将CAT0.mid化为数乘 -/
theorem midId (x y:X):CAT0.mid x y = (1/2:ℝ≥0) • (APF.RMA.box x y) := by
  rw [box, ← mul_smul]; norm_num
/-- 用积控制差 -/
theorem matLeDist (x y y':X):cPair x y-cPair x y' ≤ radius x*dist y y' := by
  have := matLeDist3 x 0 y y'
  rwa [matEqZero2, matEqZero2, sub_zero, add_zero] at this
/-- 用积控制两项之差 -/
theorem matLeDist2 (x y y':X): |cPair x y-cPair x y'| ≤ radius x*dist y y' :=
  abs_sub_le_iff.2 ⟨matLeDist x y y', dist_comm y y' ▸ matLeDist x y' y⟩
/-- 从配对中提出数乘因子 -/
theorem mat4 (a:ℝ≥0) (x y:X):cPair (a • x) y = a*cPair x y := by
  simpa using mat9 a 1 x y
/-- 从配对中提出数乘因子 -/
theorem matE2 (a:ℝ≥0) (x y:X):cPair x (a • y) = a*cPair x y := by
  simpa using mat9 1 a x y
/-- 核验子模系中的cPair -/
theorem mat147 (z:X):CAT0.IsGeodesicallyConcave (cPair z) := ZeroSpace.mat147 z
/-- 子模系中函数连续 -/
theorem contGt:Continuous fun p:X × X => (APF.RMA.box p.1 p.2) := ZeroSpace.contGt
/-- 推出w=(APF.RMA.box x y) -/
theorem wId {w x y:X} (h:radius w ≤ radius (APF.RMA.box x y)) (h':radius (APF.RMA.box x y)^2 ≤ cPair w x+cPair w y) :
    w = (APF.RMA.box x y) := ZeroSpace.wId h h'
/-- 按定义证f与box换序 -/
theorem boxMidEq {Y:Type*} [MetricSpace Y] [RMA Y] [CAT0 Y] {f:X → Y} (hf:LipschitzWith 1 f)
    (hs: ∀ (a:ℝ≥0) x, f (a • x) = a • f x) {x y:X} (h:dist (f x) (f y) = dist x y) :
    f (APF.RMA.box x y) = (APF.RMA.box (f x) (f y)) := by
  rw [box, hs, CAT0.mid, CAT0.iccDistEq hf h (by norm_num)]; rfl
/-- 改写得CAT0.IsGeodesicallyConvex K -/
theorem proj7 {K:Set X} (hs: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb: ∀ x ∈ K, ∀ y ∈ K, (APF.RMA.box x y) ∈ K) :
    CAT0.IsGeodesicallyConvex K := fun x hx y hy t ht => by
  rw [toNNRealId2 x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
/-- 推出(APF.RMA.box x y)∈K -/
theorem kMem10 {K:Set X} (h:CAT0.IsGeodesicallyConvex K) (hs: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y:X}
    (hx:x ∈ K) (hy:y ∈ K):(APF.RMA.box x y) ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
/-- 验证幂满足cPair -/
theorem proj6 {K:Set X} (h:CAT0.ClNonemp K) (hs: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z:X) :
    cPair z (CAT0.proj K z) = radius (CAT0.proj K z)^2 ∧ ∀ u ∈ K, cPair z u ≤ cPair (CAT0.proj K z) u :=
  ZeroSpace.proj6 h hs z
/-- 验证sumEqPow -/
theorem sumEqPow [Nonempty X] {ι:Type*} (s:Finset ι) (w:ι → ℝ) (x:ι → X) (h0: ∀ i ∈ s, 0 ≤ w i)
    (h1: ∑ i ∈ s, w i = 1):(∀ u, ∑ i ∈ s, w i*cPair (x i) u ≤ cPair (CAT0.distInter s w x) u) ∧
      ∑ i ∈ s, w i*cPair (x i) (CAT0.distInter s w x) = radius (CAT0.distInter s w x)^2 := ZeroSpace.sumEqPow s w x h0 h1
/-- 将CAT0.distUnder化为数乘 -/
theorem add52 (x:ℕ → X) (n:ℕ):CAT0.distUnder x n = ((n:ℝ≥0)+1)⁻¹ • succBoxMem x (n+1) :=
  ZeroSpace.add52 x n
/-- 用cPair控制和式 -/
theorem rangeLeMat (z:X) (x:ℕ → X) (n:ℕ): ∑ i ∈ Finset.range n, cPair z (x i) ≤ cPair z (succBoxMem x n) :=
  ZeroSpace.rangeLeMat z x n
/-- 子模系中函数反单调 -/
theorem antitoneGeDist (V x y:X):Antitone fun t:ℝ≥0 => dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) :=
  ZeroSpace.antitoneGeDist V x y
omit [CAT0 X] in
/-- 按定义验证CAT0.DistUnder -/
theorem mulMatGe (x:X):CAT0.DistUnder (fun t:ℝ≥0 => t • x) (radius x) := fun s t => by
  rw [dist_smul_smul_eq_abs_sub, mul_comm]; rfl
/-- 将limTop值化为cPair x n -/
theorem tendstoEqGe (x n:X):CAT0.limTop (fun t:ℝ≥0 => t • x) n = cPair x n := ZeroSpace.tendstoEqGe x n
end RMA
end APF
end
end

/- P.M19375 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace RMA
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {n n' x y z:X}
/-- 环化简合并半径与差的条件 -/
theorem mat21 (h:(APF.RMA.box n n') = 0):radius n' = radius n ∧ cPair n n' = -radius n^2 ∧ dist n n' = 2*radius n := by
  have h₁:radius n' = radius n := by rw [← dist4 n n', h, radius]
  have h₂:cPair n n' = -radius n^2 := by
    have := powEqMat n n'
    rw [h, h₁, valEqZero8] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (valNN n)) two_ne_zero, intIoi, h₁, h₂]
  ring
/-- 双向比较得(APF.RMA.box n n')=0 -/
theorem valEqZero68 (h:radius n' = radius n) (h':cPair n n' ≤ -radius n^2):(APF.RMA.box n n') = 0 := by
  have h₁:radius (APF.RMA.box n n')^2 ≤ 0 := by rw [powEqMat, h]; linarith
  exact iffEqZeroDist.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
/-- 改写证APF.RMA.box为零 -/
theorem valEqZero12 (h:(APF.RMA.box n n') = 0) (a:ℝ≥0):(APF.RMA.box (a • n) (a • n')) = 0 := by rw [← boxE, h, valEqZero10]
/-- 化简得cPair z n+cPair z n'≤0 -/
theorem matNonpos2 (h:(APF.RMA.box n n') = 0) (z:X):cPair z n+cPair z n' ≤ 0 := by simpa [h] using matBd z n n'
omit [CAT0 X] in
/-- 子模系中有BindD n' n z -/
theorem BindD.symm (h:BindD n n' z):BindD n' n z := (add_comm _ _).trans h
omit [CAT0 X] in
/-- 化简得BindD n n' 0 -/
theorem evalIff_2 (n n':X):BindD n n' 0 := by simp [BindD]
/-- 化简得BindD n n' n -/
theorem matSmul (h:(APF.RMA.box n n') = 0):BindD n n' n := by simp [BindD, matEqPow, (mat21 h).2.1]
/-- 改写得BindD n n' (a•z) -/
theorem BindD.smul (hz:BindD n n' z) (a:ℝ≥0):BindD n n' (a • z) := by
  rw [BindD, mat4, mat4, ← mul_add, hz, mul_zero]
/-- 改写得BindD (a•n) (a•n') z -/
theorem BindD.stepH (hz:BindD n n' z) (a:ℝ≥0):BindD (a • n) (a • n') z := by
  rw [BindD, matE2, matE2, ← mul_add, hz, mul_zero]
/-- 改写得BindD n n' (APF.RMA.box x y) -/
theorem BindD.box (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hy:BindD n n' y):BindD n n' (APF.RMA.box x y) := by
  have h₁ := matBd n x y
  have h₂ := matBd n' x y
  rw [matE n, matE n, matE n] at h₁
  rw [matE n', matE n', matE n'] at h₂
  exact le_antisymm (matNonpos2 h _) (by linarith [hx.ge, hy.ge])
omit [CAT0 X] in
/-- 展开证条件集闭 -/
theorem cl6 (n n':X):IsClosed {z | BindD n n' z} := by
  have hc (w:X) : Continuous (fun z:X => cPair z w) := by
    unfold cPair radius
    fun_prop
  exact isClosed_eq ((hc n).add (hc n')) (continuous_const (y := (0:ℝ)))
/-- 验证条件集满足CAT0.ClNonemp -/
theorem clProj (h:(APF.RMA.box n n') = 0):CAT0.ClNonemp {z | BindD n n' z} :=
  ⟨cl6 n n', proj7 (fun a _ hx => BindD.smul hx a) fun _ hx _ hy => BindD.box h hx hy, 0, evalIff_2 n n'⟩
/-- 配对将box分解为和 -/
theorem BindD.matE15 (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hy:BindD n n' y) :
    cPair n (APF.RMA.box x y) = cPair n x+cPair n y := by
  have h₁ := matBd n' x y
  have h₂ := matNonpos2 h (APF.RMA.box x y)
  rw [matE n', matE n', matE n'] at h₁
  refine le_antisymm ?_ (matBd n x y)
  rw [matE n, matE n, matE n]
  linarith [hx.ge, hy.ge]
/-- 双向比较，将box值化为x -/
theorem BindD.equivEqZero (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x):(APF.RMA.box (APF.RMA.box x n) n') = x := by
  obtain ⟨hn, hi, -⟩ := mat21 h
  have h₁:radius (APF.RMA.box (APF.RMA.box x n) n')^2 = radius x^2 := by
    rw [powEqMat, powEqMat, matE _ n', BindD.matE15 ((boxMidEqL n' n).trans h) hx.symm (matSmul h).symm,
      matE n', matE n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := matBd x (APF.RMA.box x n) n'
  have h₃ := matBd x x n
  have h₄:dist x (APF.RMA.box (APF.RMA.box x n) n')^2 ≤ 0 := by
    rw [matEqPow] at h₃
    rw [intIoi, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
/-- 配对将box分解为和 -/
theorem BindD.matBd (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hz:BindD n n' z) :
    cPair z (APF.RMA.box x n) = cPair z x+cPair z n := by
  have h₁ := RMA.matBd z (APF.RMA.box x n) n'
  rw [hx.equivEqZero h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (RMA.matBd z x n)
/-- 将dist值化为dist x y -/
theorem BindD.distBd (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hy:BindD n n' y) :
    dist (APF.RMA.box x n) (APF.RMA.box y n) = dist x y := by
  have h₁ := RMA.distBd x n y n
  have h₂ := RMA.distBd (APF.RMA.box x n) n' (APF.RMA.box y n) n'
  rw [hx.equivEqZero h, hy.equivEqZero h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
/-- 把box嵌套改为右结合 -/
theorem BindD.elimA (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hy:BindD n n' y):(APF.RMA.box (APF.RMA.box x y) n) = (APF.RMA.box x (APF.RMA.box y n)) := by
  have hn:radius (APF.RMA.box (APF.RMA.box x y) n)^2 = radius (APF.RMA.box x (APF.RMA.box y n))^2 := by
    rw [powEqMat, powEqMat, powEqMat, powEqMat, matE _ n, hx.matE15 h hy, hy.matBd h hx,
      matE n, matE n]
    ring
  refine wId (le_of_sq_le_sq hn.le (valNN _)) ?_
  have h₁ := RMA.matBd (APF.RMA.box (APF.RMA.box x y) n) y n
  have h₂: ∀ z, cPair z x+cPair z y+cPair z n ≤ cPair (APF.RMA.box (APF.RMA.box x y) n) z := fun z => by
    rw [matE _ z]
    linarith [RMA.matBd z (APF.RMA.box x y) n, RMA.matBd z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [matEqPow] at hx' hy' hn'
  rw [matE y x] at hy'
  rw [matE n x, matE n y] at hn'
  rw [powEqMat, powEqMat, hy.matBd h hx]
  linarith
/-- 由h₁推得add25 -/
theorem BindD.add25 (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (a b:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box x (a • n)) (b • n)) = (APF.RMA.box x ((a+b) • n)) ∧ (APF.RMA.box (APF.RMA.box x ((a+b) • n)) (b • n')) = (APF.RMA.box x (a • n)) := by
  have ha := (matSmul h).smul a
  have h₁:(APF.RMA.box (APF.RMA.box x (a • n)) (b • n)) = (APF.RMA.box x ((a+b) • n)) := by
    rw [(hx.stepH b).elimA (valEqZero12 h b) (ha.stepH b), add5]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).stepH b).equivEqZero (valEqZero12 h b)]⟩
/-- 线性组合传递BindD条件 -/
theorem matHnEq {m m':X} (h:(APF.RMA.box n n') = 0) (hm:(APF.RMA.box m m') = 0) (h₁:BindD n n' m) (h₂:BindD n n' m') :
    (APF.RMA.box (APF.RMA.box m n) (APF.RMA.box m' n')) = 0 ∧ ∀ z, BindD n n' z → BindD m m' z → BindD (APF.RMA.box m n) (APF.RMA.box m' n') z := by
  have h':(APF.RMA.box n' n) = 0 := (boxMidEqL n' n).trans h
  obtain ⟨hn, hi, -⟩ := mat21 h
  obtain ⟨hn', hi', -⟩ := mat21 hm
  have h₃:cPair m n+cPair m' n = 0 := by
    rw [matE m, matE m', ← h₁.matE15 h h₂, hm, matEqZero]
  have e₁:cPair m n+cPair m n' = 0 := h₁
  have e₂:cPair m' n+cPair m' n' = 0 := h₂
  have hsq:radius (APF.RMA.box m' n')^2 = radius (APF.RMA.box m n)^2 := by
    rw [powEqMat, powEqMat, hn, hn']
    linarith
  refine ⟨valEqZero68 ((pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.matBd h' (h₁.box h (matSmul h)).symm, matE _ m', matE _ n', h₁.matBd h h₂,
      h₁.symm.matE15 h' (matSmul h).symm, powEqMat, matE m' m, matE n' m, matE n' n, hi, hi']
    linarith
  · rw [BindD, h₁.matBd h hz, h₂.symm.matBd h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end RMA
end APF
end
end

/- P.M75145 -/
section
open Filter Topology MeasureTheory Set
namespace APF
variable {g:ℝ → ℝ}
/-- 子模系中g (Ioi a)可积 -/
theorem intOnIoi6 (anti:Antitone g) (int:IntegrableOn g (Ioi 0)) (a:ℝ) :
    IntegrableOn g (Ioi a) := by
  have opTgt:IntegrableOn g (Icc a 0) := (anti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine (opTgt.union int).mono_set fun x hx => ?_
  exact (le_or_gt x 0).imp (fun h => ⟨le_of_lt hx, h⟩) id
/-- 改写证Ioi可积 -/
theorem intOnGtIoi3 (anti:Antitone g) (int:IntegrableOn g (Ioi 0)) (s:ℝ) :
    IntegrableOn (fun r => g (r+s)) (Ioi 0) := by
  have := ((measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s)).2 (intOnIoi6 anti int s)
  rwa [preimage_add_const_Ioi, sub_self] at this
/-- 子模系中极限为零 -/
theorem tendstoTop10 (anti:Antitone g) (pos: ∀ r, 0 ≤ g r) (int:IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have lim := tendsto_atTop_ciInf anti ⟨0, forall_mem_range.2 pos⟩
  have hIntegrableAtFilterEqIoiMemAtTop:IntegrableAtFilter g atTop := ⟨_, Ioi_mem_atTop 0, int⟩
  refine hIntegrableAtFilterEqIoiMemAtTop.eq_zero_of_tendsto (fun s hs => ?_) lim ▸ lim
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact measure_mono_top (s₁ := Ici a) ha Real.volume_Ici
end APF
end

/- P.M61121 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.LatLeft
/-- 由单调性证g可积 -/
theorem intgLeC {μ:Measure ℝ} {f:ℕ → ℝ → ℝ} {g:ℝ → ℝ} {c:ℝ} (hf: ∀ n, Integrable (f n) μ)
    (h₀: ∀ n x, 0 ≤ f n x) (lim: ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc: ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ c):Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have g₀: ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (lim x) fun n => h₀ n x
  have c₀:0 ≤ c := by
    obtain ⟨n, hn⟩ := hc.exists
    exact (integral_nonneg (h₀ n)).trans hn
  have bound:liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal c := by
    refine liminf_le_of_frequently_le (hc.mono fun n hn => ?_).frequently
    simp only [Real.eNorm_eq_ofReal (h₀ n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (h₀ n))]
    exact ENNReal.ofReal_le_ofReal hn
  have int:Integrable g μ := integrable_of_tendsto (ae_of_all _ lim) (fun n => (hf n).aestronglyMeasurable)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound)
  refine ⟨int, (ENNReal.ofReal_le_ofReal_iff c₀).1 ?_⟩
  have eNNRealLeB := lintegral_eNorm_le_liminf_of_tendsto (ae_of_all μ lim) fun n => (hf n).aestronglyMeasurable.eNorm
  simp only [Real.eNorm_eq_ofReal (g₀ _)] at eNNRealLeB
  rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ g₀)]
  exact eNNRealLeB.trans bound
/-- 由单调性证极限为零 -/
theorem tendstoGtTop64 {e:ℝ → ℝ} (anti:Antitone e) (h₀: ∀ x, 0 ≤ e x) (int:IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => b*e b) atTop (𝓝 0) := by
  have tail:Tendsto (fun b:ℝ => 2 * ∫ x in Ioi (b/2), e x) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (f := e) (μ := volume) (tendsto_id.atTop_div_const two_pos)).const_mul 2
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun b hb => mul_nonneg hb (h₀ b))
    ((eventually_ge_atTop 0).mono fun b hb => ?_) tail
  have isIntIff:IntegrableOn e (Ioi (b/2)) := int.mono_set (Ioi_subset_Ioi (by linarith))
  have h₁: ∫ _ in Ioc (b/2) b, e b ≤ ∫ x in Ioc (b/2) b, e x :=
    setIntegral_mono_on (integrableOn_const (by simp)) (isIntIff.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun x hx => anti hx.2
  have h₂: ∫ x in Ioc (b/2) b, e x ≤ ∫ x in Ioi (b/2), e x :=
    setIntegral_mono_set isIntIff (ae_of_all _ h₀) (ae_of_all _ fun _ hx => hx.1)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h₁
  linarith
/-- 证明积分的收敛性 -/
theorem tendstoGtTop34 {e:ℝ → ℝ} (anti:Antitone e) (h₀: ∀ x, 0 ≤ e x)
    (int:IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => (∫ x in (0:ℝ)..b, e x)-b*e b) atTop (𝓝 (∫ x in Ioi 0, e x)) := by
  simpa using (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).sub (tendstoGtTop64 anti h₀ int)
section TendstoSum
variable {G g:ℝ → ℝ}
/-- 选取ξ使G x-G (x-t)=t*g ξ -/
private theorem valNeZero24 (hG: ∀ x, HasDerivAt G (g x) x) (x:ℝ) {t:ℝ} (ht:0 ≤ t) :
    ∃ ξ ∈ Icc (x-t) x, G x-G (x-t) = t*g ξ := by
  rcases ht.eq_or_lt with rfl | pos
  · exact ⟨x, by simp, by simp⟩
  obtain ⟨ξ, mem, hξ⟩ := exists_hasDerivAt_eq_slope G g (show x-t < x by linarith)
    (fun y _ => (hG y).continuousAt.continuousWithinAt) fun y _ => hG y
  refine ⟨ξ, Ioo_subset_Icc_self mem, ?_⟩
  rw [hξ, sub_sub_cancel, mul_div_cancel₀ _ pos.ne']
/-- 选取θ实现有限和等式 -/
private theorem iccEqMul (hG: ∀ x, HasDerivAt G (g x) x) (a:ℝ) {δ τ:ℝ} (hδ:0 < δ) (hτ:τ ∈ Icc (0:ℝ) 1)
    (k:ℕ): ∃ θ ∈ Icc 0 δ, ∃ ξ ∈ Icc a (a+δ), ∃ ζ ∈ Icc (a+k*δ) (a+k*δ+δ),
      ∑ j ∈ Finset.range k, (g (a+θ+(j+1)*δ)-g (a+θ+(j+1)*δ-τ*δ)) = τ*(g ζ-g ξ) := by
  have t₀:0 ≤ τ*δ := mul_nonneg hτ.1 hδ.le
  have t₁:τ*δ ≤ δ := mul_le_of_le_one_left hδ.le hτ.2
  let D:ℝ → ℝ := fun x => G x-G (x-τ*δ)
  have hD: ∀ x, HasDerivAt D (g x-g (x-τ*δ)) x := fun x => (hG x).sub ((hG _).comp_sub_const x _)
  have hΦ: ∀ θ, HasDerivAt (fun θ => ∑ j ∈ Finset.range k, D (a+θ+(j+1)*δ))
      (∑ j ∈ Finset.range k, (g (a+θ+(j+1)*δ)-g (a+θ+(j+1)*δ-τ*δ))) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((hD _).comp_add_const _ _).comp_const_add a θ
  obtain ⟨θ, mem, hθ⟩ := valNeZero24 hΦ δ hδ.le
  obtain ⟨ξ, hHgate, hξ⟩ := valNeZero24 hG (a+δ) t₀
  obtain ⟨ζ, hKpos3, hζ⟩ := valNeZero24 hG (a+k*δ+δ) t₀
  refine ⟨θ, by simpa using mem, ξ, ⟨by linarith [hHgate.1], hHgate.2⟩, ζ, ⟨by linarith [hKpos3.1], hKpos3.2⟩, ?_⟩
  have addLeMultiplicative := Finset.sum_range_sub (fun j:ℕ => D (a+j*δ+δ)) k
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (g := fun j:ℕ => D (a+(j+1:ℕ)*δ+δ)-D (a+j*δ+δ))
    fun j _ => by congr 2 <;> push_cast <;> ring, addLeMultiplicative] at hθ
  simp only [D, Nat.cast_zero, zero_mul, add_zero, hξ, hζ] at hθ
  exact mul_left_cancel₀ hδ.ne' (by linarith)
/-- 选取a控制0 -/
theorem addLeReal {f:ℝ → ℝ} (hf:Continuous f) (hg:Continuous g) {a b τ ε:ℝ} (hab:a < b)
    (hτ:τ ∈ Icc (0:ℝ) 1) (hε:0 < ε): ∃ (a' δ:ℝ) (k:ℕ), 0 < δ ∧ δ ≤ ε ∧ a' ≤ a+ε ∧ b ≤ a'+k*δ ∧
      f a' + ∑ j ∈ Finset.range k, (g (a'+(j+1)*δ)-g (a'+(j+1)*δ-τ*δ)) ≤
        f a+τ*(g b-g a)+ε := by
  have analyticAtEqEval:0 < ε/3 := by positivity
  obtain ⟨η₁, pos₁, h₁⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := a)) _ analyticAtEqEval
  obtain ⟨η₂, pos₂, h₂⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := a)) _ analyticAtEqEval
  obtain ⟨η₃, hMetAtIff2, h₃⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := b)) _ analyticAtEqEval
  have lim:Tendsto (fun k:ℕ => (b-a)/k) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨k, k₀, k₁, k₂, k₃, k₄⟩ := ((eventually_gt_atTop 0).and ((lim.eventually_lt_const pos₁).and
    ((lim.eventually_lt_const pos₂).and ((lim.eventually_lt_const hMetAtIff2).and (lim.eventually_lt_const hε))))).exists
  have kpos:(0:ℝ) < k := Nat.cast_pos.2 k₀
  set δ := (b-a)/k with hδ
  have δpos:0 < δ := div_pos (sub_pos.2 hab) kpos
  have topE:a+k*δ = b := by rw [hδ, mul_div_cancel₀ _ kpos.ne']; ring
  obtain ⟨θ, mem, ξ, hHgate, ζ, hKpos3, sum⟩ :=
    iccEqMul (fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt) a δpos hτ k
  rw [topE] at hKpos3
  have opTgt: ∀ {x y η:ℝ}, x ∈ Icc y (y+δ) → δ < η → dist x y < η := fun h h' => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]
  have e₁ := abs_lt.1 (h₁ (opTgt (x := a+θ) ⟨by linarith [mem.1], by linarith [mem.2]⟩ k₁))
  have e₂ := abs_lt.1 (h₂ (opTgt hHgate k₂))
  have e₃ := abs_lt.1 (h₃ (opTgt hKpos3 k₃))
  refine ⟨a+θ, δ, k, δpos, k₄.le, by linarith [mem.2], by linarith [mem.1], ?_⟩
  rw [sum]
  nlinarith [mul_le_mul_of_nonneg_left (show g ζ-g ξ ≤ g b-g a+2*ε/3 by linarith [e₂.1, e₃.2]) hτ.1,
    mul_le_of_le_one_left hε.le hτ.2, e₁.2]
end TendstoSum
/-- 改写得∃j≤k,|t-(a+j*δ)|≤δ -/
theorem addBd134 {a δ t:ℝ} {k:ℕ} (hδ:0 < δ) (h₁:a ≤ t) (h₂:t ≤ a+k*δ) :
    ∃ j ≤ k, |t-(a+j*δ)| ≤ δ := by
  have nonneg:0 ≤ (t-a)/δ := div_nonneg (sub_nonneg.2 h₁) hδ.le
  refine ⟨⌊(t-a)/δ⌋₊, Nat.floor_le_of_le ((div_le_iff₀ hδ).2 (by linarith)), ?_⟩
  have l := (le_div_iff₀ hδ).1 (Nat.floor_le nonneg)
  have u := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((t-a)/δ))
  rw [abs_le]; constructor <;> linarith
end APF.LatLeft
end
end

/- P.M31031 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- L2Pt含pt及chain -/
structure L2Pt (L:Type*) [Lattice L] [ShiftLat L] where
  pt:L
  chain: ∀ s, 0 ≤ s → pt ≤ ShiftLat.shift s pt
  integrableOn_rel_pt_shift_base:IntegrableOn (fun r => RLat.rel pt (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0)
  integrableOn_rel_base_shift_pt:IntegrableOn (fun r => RLat.rel ShiftLat.base (ShiftLat.shift r pt)) (Set.Ioi 0)
/-- 分情形得x=y -/
theorem L2Pt.ext {L:Type*} [Lattice L] [ShiftLat L]
    {x y:L2Pt L} (h:x.pt = y.pt):x = y := by
  cases x; cases y; cases h; rfl
namespace L2Pt
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 由RLat.rel构造shiftedRank -/
def shiftedRank (F G:L2Pt L) (r:ℝ):ℝ := RLat.rel F.pt (ShiftLat.shift r G.pt)
/-- 定义l2Dist -/
def l2Dist (F G:L2Pt L):ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRank F G r+shiftedRank G F r))
/-- 子模系中RLat.rel可积 -/
theorem intOnGtRel7:IntegrableOn
    (fun r => RLat.rel (ShiftLat.base:L) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (RLat.relEqZero (ShiftLat.base_le_shift r (le_of_lt hr))).symm)
    measurableSet_Ioi
/-- 组合L2Pt数据得到o -/
def o:L2Pt L := ⟨ShiftLat.base, ShiftLat.base_le_shift, intOnGtRel7, intOnGtRel7⟩
/-- 取intE为val F.pt -/
def intE (F:L2Pt L):ℝ := val F.pt
end L2Pt
namespace ShiftLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 改写得shift 0 a=a -/
theorem shiftEqA (a:L):shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
/-- 改写得shift (-s) (shift s a)=a -/
theorem shiftEqA2 (s:ℝ) (a:L):shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shiftEqA]
/-- 将shift化为平移 -/
theorem shift5 (s t:ℝ) (a:L):shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
/-- 环化简证平移保持RLat.rel -/
theorem rel14 (s:ℝ) (a b:L):RLat.rel (shift s a) (shift s b) = RLat.rel a b := by
  simp only [RLat.rel, ← OrderIso.map_inf, val_shift]; ring
/-- 改写证线性组合得0≤rank L -/
theorem rankNonneg:0 ≤ rank L := by
  have := RLat.strictMonotoneLe (base_le_shift (L := L) 1 zero_le_one)
  rw [val_shift] at this; linarith
end ShiftLat
namespace L2Pt
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 改写证函数单调 -/
theorem monotoneGtShift (F:L2Pt L):Monotone fun s => ShiftLat.shift s F.pt := fun s t h => by
  have := (ShiftLat.shift s).monotone (F.chain (t-s) (sub_nonneg.2 h))
  rwa [← ShiftLat.shift_add, add_sub_cancel] at this
/-- 子模系中函数反单调 -/
private theorem antitoneGtRel (a:L) (G:L2Pt L):Antitone fun r => RLat.rel a (ShiftLat.shift r G.pt) :=
  fun _ _ h => RLat.relBd a (G.monotoneGtShift h)
/-- 化简证RLat.rel可积 -/
theorem intOnGtRel4 (s:ℝ) (F:L2Pt L) :
    IntegrableOn (fun r => RLat.rel (ShiftLat.shift s F.pt) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RLat.rel ShiftLat.base (ShiftLat.shift r (ShiftLat.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (intOnGtIoi3 (antitoneGtRel F.pt o) F.integrableOn_rel_pt_shift_base (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftLat.rel14 s _ _).symm.trans ?_
    rw [← ShiftLat.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftLat.shift_add] using intOnGtIoi3 (antitoneGtRel _ F) F.integrableOn_rel_base_shift_pt s
/-- 由pt和ht构造shift -/
def shift (s:ℝ) (F:L2Pt L):L2Pt L where
  pt := ShiftLat.shift s F.pt
  chain t ht := by rw [ShiftLat.shift5]; exact (ShiftLat.shift s).monotone (F.chain t ht)
  integrableOn_rel_pt_shift_base := (intOnGtRel4 s F).1
  integrableOn_rel_base_shift_pt := (intOnGtRel4 s F).2
/-- 按定义，把pt化为平移 -/
@[simp] theorem shiftE2 (s:ℝ) (F:L2Pt L):(F.shift s).pt = ShiftLat.shift s F.pt := rfl
/-- 按定义，把pt化为ShiftLat.base -/
@[simp] theorem base4:(o:L2Pt L).pt = ShiftLat.base := rfl
/-- 把intE化为和 -/
theorem int9 (s:ℝ) (F:L2Pt L):(F.shift s).intE = F.intE+s*ShiftLat.rank L := ShiftLat.val_shift s F.pt
/-- 化简证RLat.rel可积 -/
theorem intOnGtRel3 {F G:L2Pt L} {a:L} (h₁:F.pt ≤ a) (h₂:a ≤ G.pt) :
    IntegrableOn (fun r => RLat.rel a (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RLat.rel ShiftLat.base (ShiftLat.shift r a)) (Set.Ioi 0) := by
  have back: ∀ r, RLat.rel ShiftLat.base (ShiftLat.shift r a) = RLat.rel (ShiftLat.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftLat.rel14 (-r), ShiftLat.shiftEqA2, base4]
  have anti:Antitone fun r => RLat.rel ShiftLat.base (ShiftLat.shift r a) := fun r r' h => by
    simpa only [back] using RLat.relBd3 (o.monotoneGtShift (neg_le_neg h)) a
  exact ⟨G.integrableOn_rel_pt_shift_base.mono_nonneg (antitoneGtRel a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => RLat.relNonneg _ _) (.of_forall fun _ => RLat.relBd3 h₂ _),
    F.integrableOn_rel_base_shift_pt.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => RLat.relNonneg _ _)
      (.of_forall fun r => RLat.relBd _ ((ShiftLat.shift r).monotone h₁))⟩
variable {L':Type*} [Lattice L'] [ShiftLat L']
/-- 由pt和h构造chainInfEqLeft -/
def chainInfEqLeft (f:L → L') (hi: ∀ a b, f (a ⊓ b) = f a ⊓ f b) (hvAux: ∀ a, val (f a) = val a)
    (hs: ∀ s a, f (ShiftLat.shift s a) = ShiftLat.shift s (f a)) (hb:f ShiftLat.base = ShiftLat.base)
    (F:L2Pt L):L2Pt L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  integrableOn_rel_pt_shift_base := by simpa only [← hb, ← hs, RLat.rel, ← hi, hvAux] using F.integrableOn_rel_pt_shift_base
  integrableOn_rel_base_shift_pt := by simpa only [← hb, ← hs, RLat.rel, ← hi, hvAux] using F.integrableOn_rel_base_shift_pt
end L2Pt
end APF
end
end

/- P.M64343 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
/-- 用差定义evRange -/
def evRange (s a:ℝ):ℝ := (if a ≤ s then 1 else 0)-if a ≤ 0 then 1 else 0
/-- 逐点，把evRange s化为差 -/
private theorem iocE (s:ℝ):evRange s = fun a => (Ioc 0 s).indicator 1 a-(Ioc s 0).indicator 1 a := by
  funext a
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 分类，把绝对值化为和 -/
private theorem ioc6 (s a:ℝ): |evRange s a| = (Ioc 0 s).indicator 1 a+(Ioc s 0).indicator 1 a := by
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 子模系中indicator可积 -/
private theorem intgIoc (a b:ℝ):Integrable ((Ioc a b).indicator (1:ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
/-- 将积分化为max (b-a) 0 -/
private theorem ioiEqLog (a b:ℝ): ∫ t, (Ioc a b).indicator (1:ℝ → ℝ) t = max (b-a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]
/-- 改写证evRange s可积 -/
theorem intgGtVolume (s:ℝ):Integrable (evRange s) := by
  rw [iocE]; exact (intgIoc _ _).sub (intgIoc _ _)
/-- 改写得∫ a,evRange s a=s -/
theorem ioiEqPow (s:ℝ): ∫ a, evRange s a = s := by
  rw [iocE, integral_sub (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]
/-- 化简得∫ a,|evRange s a|=|s| -/
private theorem int6 (s:ℝ): ∫ a, |evRange s a| = |s| := by
  simp only [ioc6]
  rw [integral_add (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
section Weighted
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [SFinite μ] {f g:Ω → ℝ}
omit [SFinite μ] in
/-- 化简证q.1可积 -/
private theorem intgGtProd2 (hf:Measurable f) (hg:Measurable g) (int:Integrable (fun ω => g ω*f ω) μ) :
    Integrable (fun q:Ω × ℝ => g q.1*evRange (f q.1) q.2) (μ.prod volume) := by
  have measGt:Measurable fun q:Ω × ℝ => g q.1*evRange (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measGt.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (intgGtVolume (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, int6]
  simpa only [abs_mul] using int.abs
omit [SFinite μ] in
/-- 分类，将差展开为积分 -/
private theorem stepEqInt (hf:Measurable f) (hg:Integrable g μ) (a:ℝ) :
    (∫ ω, g ω*(if a ≤ f ω then 1 else 0) ∂μ)-(if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω*evRange (f ω) a ∂μ := by
  have int:Integrable (fun ω => g ω*(if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h])
/-- 化简证函数可积 -/
theorem intgGtStep2 (hf:Measurable f) (hg:Measurable g) (hg':Integrable g μ)
    (int:Integrable (fun ω => g ω*f ω) μ) :
    Integrable fun a => (∫ ω, g ω*(if a ≤ f ω then 1 else 0) ∂μ)-if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [stepEqInt hf hg']
  exact (intgGtProd2 hf hg int).integral_prod_right
/-- 由stepEqInt推得int16 -/
theorem int16 (hf:Measurable f) (hg:Measurable g) (hg':Integrable g μ)
    (int:Integrable (fun ω => g ω*f ω) μ) :
    ∫ a, ((∫ ω, g ω*(if a ≤ f ω then 1 else 0) ∂μ)-if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω*f ω ∂μ := by
  simp only [stepEqInt hf hg']
  rw [← integral_integral_swap (intgGtProd2 hf hg int)]
  simp only [integral_const_mul, ioiEqPow]
end Weighted
/-- 将和展开为积分 -/
theorem ioiEqInt {u:ℝ → ℝ} {t:ℝ} (int:Integrable fun a => u a-if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0:ℝ), u a) + ∫ a in Iic (0:ℝ), (u a-t) = ∫ a, (u a-if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]
end APF.L2F.IsUpperSnd
end
end

/- P.M67763 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
namespace RMA
variable {X Y:Type*} [MetricSpace X] [RMA X] [CAT0 X] [MetricSpace Y] [RMA Y] [CAT0 Y]
open CAT0
/-- 环化简，将cPair化为商 -/
theorem mat620 (z x y:X):cPair z (mid x y) = cPair z (APF.RMA.box x y)/2 := by
  rw [midId, matE2]; push_cast; ring
/-- 计算中点的半径平方 -/
theorem midEqDist (x y:X):radius (mid x y)^2 = (radius x^2+radius y^2)/2-dist x y^2/4 := by
  rw [midId, val3, mul_pow, powEqMat, intIoi]; push_cast; ring
/-- 环化简，将dist值化为dist x y -/
theorem dist54 {z x y:X} (e:cPair z (APF.RMA.box x y) = cPair z x+cPair z y):dist (APF.RMA.box x z) (APF.RMA.box y z) = dist x y := by
  have mulReal:(1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have cn:dist z (geodesicPt x y (1/2))^2 =
      (1-1/2)*dist z x^2+1/2*dist z y^2-1/2*(1-1/2)*dist x y^2 := by
    rw [← mid, intIoi z, mat620, midEqDist, e, intIoi z x, intIoi z y]; ring
  have flat := dist60 (by norm_num) cn mulReal mulReal
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [boxMidEqL x, boxMidEqL y, box, box, distE, mul_pow, mid, mid, flat]
  push_cast; ring
end RMA
end APF
end
end

/- P.M71087 -/
section
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
/-- 用连乘定义naturalRadical -/
def naturalRadical (m:ℕ):ℕ := ∏ p ∈ m.primeFactors, p
/-- 用积控制c:ℝ -/
def NaturalInequalityAt (ε K:ℝ):Prop :=
  ∀ a b c:ℕ, 0 < a → 0 < b → a.Coprime b → a+b = c → (c:ℝ) ≤ K*(naturalRadical (a*b*c):ℝ)^(1+ε)
variable {F:Type} [Field F] [NumberField F]
end AbcStatement
end
end
