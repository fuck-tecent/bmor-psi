import Conjectures.Goldbach.AlreadRationalRadical.WeightedMeasureComparison
import Conjectures.Goldbach.AlreadRationalRadical.PolynomialHeightEstimates

/-! 在平面标记变换下构造正齐次取值，研究有限坐标分组对估计的影响。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType72 {T:Sort*} (_:T) := T

/- P.M85615 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
variable {V V':Type} [Fintype V] [Fintype V']
/-- 化简得Vleft y=sinA (Set.range y) -/
theorem vleftEqRange (y:V → EuPl):Vleft y = sinA (Set.range y) := by
  simp only [Vleft, sinA, SinCosTh.rangeEqCos]
/-- 改写得range19 y+range18 y=Vleft y -/
theorem rangeEqVleft (y:V → EuPl):range19 y+range18 y = Vleft y := by
  have hc := SinCosTh.contRange y
  rw [vleftEqRange, range19, range18, sinA, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
section sets
variable {K K':Set EuPl}
/-- 素数泛函中valEqZero7 K连续 -/
theorem cont3 (hK:Bornology.IsBounded K):Continuous (valEqZero7 K) := SinCosTh.cont3 hK
/-- 化简证sinA为零 -/
theorem valEqZero55 (p:EuPl):sinA {p} = 0 := by
  simp only [sinA, SinCosTh.cosSin5, SinCosTh.cosEqZero2, zero_div]
/-- 化简得sinA ∅=0 -/
private theorem sinEqZero:sinA ∅ = 0 := by simp [sinA, SinCosTh.empty4]
/-- 化简得sinA K≤sinA K' -/
private theorem addBdHKLe (h:K ⊆ K') (hNeA:K.Nonempty) (hK':Bornology.IsBounded K') :
    sinA K ≤ sinA K' := by
  simpa using SinCosTh.addBd65 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [SinCosTh.cosEqZero] using SinCosTh.cBdHKLe h hNeA hK' θ
/-- 按定义得0≤sinA K -/
theorem valNonneg37 (hK:Bornology.IsBounded K):0 ≤ sinA K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact sinEqZero.ge
  · exact valEqZero55 p ▸ addBdHKLe (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK
/-- 按定义得sinA K≤sinA K' -/
theorem eqEmptyNonnegLe (h:K ⊆ K') (hK':Bornology.IsBounded K'):sinA K ≤ sinA K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNeA
  · exact sinEqZero ▸ valNonneg37 hK'
  · exact addBdHKLe h hNeA hK'
/-- 推出sinA (convexHull ℝ K)=sinA K -/
theorem convexHullE (hK:Bornology.IsBounded K):sinA (convexHull ℝ K) = sinA K := by
  rw [sinA, sinA, SinCosTh.convexHull2 hK]
/-- 环化简，将sinA值化为dist p q -/
private theorem rangeEqDist (p q:EuPl):sinA (Set.range ![p, q]) = dist p q := by
  simp only [sinA, SinCosTh.rangeEqMax, SinCosTh.maxEqDist]
  ring
/-- 分类得dist p q≤sinA K -/
theorem distBd47 (hK:Bornology.IsBounded K) {p q:EuPl} (hp:p ∈ K) (hq:q ∈ K):dist p q ≤ sinA K := by
  rw [← rangeEqDist]
  refine eqEmptyNonnegLe ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]
open Pointwise in
/-- 证明sinA保持加法 -/
theorem add94 (hK:Bornology.IsBounded K) (hK':Bornology.IsBounded K') (h:K.Nonempty) (h':K'.Nonempty) :
    sinA (K+K') = sinA K+sinA K' := by
  simp only [sinA, SinCosTh.hasSuppGt hK hK' h h']
  rw [intervalIntegral.integral_add ((cont3 hK).intervalIntegrable _ _)
    ((cont3 hK').intervalIntegrable _ _), add_div]
open Pointwise in
/-- 化简得sinA (t•K)=t*sinA K -/
theorem mul326 (hK:Bornology.IsBounded K) {t:ℝ} (ht:0 ≤ t):sinA (t • K) = t*sinA K := by
  have _ := hK
  simp only [sinA, SinCosTh.mul294 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]
/-- 改写得sinA K≤sinA K'+Real.pi*δ -/
theorem addBd43 (hK':Bornology.IsBounded K') {δ:ℝ} (hδ:0 ≤ δ) (h: ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    sinA K ≤ sinA K'+Real.pi*δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNeA
  · exact sinEqZero ▸ add_nonneg (valNonneg37 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK:Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine SinCosTh.addBd65 hK hK' 0 δ fun θ => SinCosTh.cBd4 hNeA fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [SinCosTh.cosEqZero]
  linarith [SinCosTh.cosBd3 θ p q, SinCosTh.cosBd hK' hq θ]
/-- 选取有限集满足有界条件 -/
theorem subBd15 (hK:Bornology.IsBounded K) (hNeA:K.Nonempty) {ε:ℝ} (hε:0 < ε) :
    ∃ S:Finset EuPl, S.Nonempty ∧ (S:Set EuPl) ⊆ K ∧ sinA K-ε ≤ sinA S := by
  have htbAux:TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ:0 < ε/Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htbAux _ hδ
  have valuationAlgebraMap_5: ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε/Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset EuPl using hfin
  obtain ⟨p, hp⟩ := hNeA
  obtain ⟨q, hq, -⟩ := valuationAlgebraMap_5 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := addBd43 S.finite_toSet.isBounded hδ.le valuationAlgebraMap_5
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith
end sets
/-- 素数泛函中有0≤Vleft y -/
theorem vleftNonneg (y:V → EuPl):0 ≤ Vleft y := vleftEqRange y ▸ valNonneg37 (SinCosTh.isBddRange y)
/-- 改写得Vleft y≤Vleft y' -/
theorem vleftBd (y:V → EuPl) (y':V' → EuPl) (h: ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    Vleft y ≤ Vleft y' := by
  rw [vleftEqRange, vleftEqRange, ← convexHullE (SinCosTh.isBddRange y')]
  exact eqEmptyNonnegLe (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (SinCosTh.isBddRange y'))
/-- 改写得Vleft y=Vleft y' -/
theorem vleft2 (y:V → EuPl) (y':V' → EuPl) (h:Set.range y = Set.range y'):Vleft y = Vleft y' := by
  rw [vleftEqRange, vleftEqRange, h]
/-- 将Vleft值化为t*Vleft y -/
theorem vleft4 (y:V → EuPl) {t:ℝ} (ht:0 ≤ t):Vleft (fun v => t • y v) = t*Vleft y := by
  rw [vleftEqRange, vleftEqRange, ← mul326 (SinCosTh.isBddRange y) ht, Set.smul_set_range]
/-- 将Vleft值化为Vleft y -/
theorem vleft3 (y:V → EuPl) (c:EuPl):Vleft (fun v => y v+c) = Vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact vleft2 _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [vleftEqRange, sinA, SinCosTh.range62]
  rw [intervalIntegral.integral_add ((SinCosTh.contRange y).intervalIntegrable _ _)
    ((SinCosTh.contGtSin c).intervalIntegrable _ _), SinCosTh.cosEqZero2, add_zero]
/-- 改写证双向比较证Vleft为零 -/
theorem vleftEqZero (p:EuPl):Vleft (fun _:V => p) = 0 := by
  refine le_antisymm ?_ (vleftNonneg _)
  rw [vleftEqRange, ← valEqZero55 p]
  exact eqEmptyNonnegLe Set.range_const_subset Bornology.isBounded_singleton
/-- 推出Vleft y≤Vleft y'+Real.pi*δ -/
theorem vleftBd2 (y y':V → EuPl) {δ:ℝ} (hδ:0 ≤ δ) (h: ∀ v, dist (y v) (y' v) ≤ δ) :
    Vleft y ≤ Vleft y'+Real.pi*δ := by
  rw [vleftEqRange, vleftEqRange]
  refine addBd43 (SinCosTh.isBddRange y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩
/-- 改写得Vleft ![p,q]=dist p q -/
theorem vleftEqDist (p q:EuPl):Vleft ![p, q] = dist p q := by rw [vleftEqRange, rangeEqDist]
/-- 线性组合，将Vleft化为商 -/
theorem vleftEqDist2 (p q r:EuPl):Vleft ![p, q, r] = (dist p q+dist q r+dist r p)/2 := by
  have hint: ∀ d:EuPl, IntervalIntegrable (fun θ => |cosSin θ d|) MeasureTheory.volume 0 (0+Real.pi) :=
    fun d => (SinCosTh.contGtSin d).abs.intervalIntegrable _ _
  have h := SinCosTh.mulEqInt (SinCosTh.isBddRange ![p, q, r])
  simp only [SinCosTh.rangeEqSin] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), SinCosTh.cosEqNorm, SinCosTh.cosEqNorm,
    SinCosTh.cosEqNorm] at h
  rw [vleftEqRange, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith
/-- 由同余性求dist的值 -/
private theorem dist35 (a b c d:ℝ):dist (!₂[a, b]:EuPl) !₂[c, d] = √((d-b)^2+(a-c)^2) := by
  rw [dist_eq_norm, SinCosTh.normEqPow]
  congr 1
  simp; ring
/-- 线性组合，将Vleft化为商 -/
theorem vleftEqPow {a a' c c' L:ℝ} (ha:a ≤ a') (hc:c ≤ c') (hL:0 ≤ L) :
    Vleft ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a'-a)+(c'-c) + √(L^2+(a-c)^2) + √(L^2+(a'-c')^2))/2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := SinCosTh.mulEqInt2 (SinCosTh.isBddRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi/2))
  rw [SinCosTh.int10 (by linarith) fun θ hθ => SinCosTh.rangeEqMax6 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    SinCosTh.int10 (by linarith) fun θ hθ => SinCosTh.rangeEqMax2 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    SinCosTh.maxEqSin, SinCosTh.maxEqSin, dist35, dist35, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [vleftEqRange]
  linarith
/-- 清分母证√(L^2+x^2)的上下界 -/
theorem powBd105 {L x:ℝ} (hL:0 < L) :
    L+x^2/(2*L)-x^4/(8*L^3) ≤ √(L^2+x^2) ∧ √(L^2+x^2) ≤ L+x^2/(2*L) := by
  obtain ⟨s, hs⟩: ∃ s, √(L^2+x^2) = L+s := ⟨√(L^2+x^2)-L, by ring⟩
  have hs0:0 ≤ s := by
    have:L ≤ √(L^2+x^2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx:x^2 = 2*L*s+s^2 := by
    have := Real.sq_sqrt (by positivity:0 ≤ L^2+x^2)
    rw [hs] at this
    linarith
  have hdivAux:x^2/(2*L) = s+s^2/(2*L) := by rw [hx]; field_simp
  have hrestA:0 ≤ s^2/(2*L) := by positivity
  have cardBaseChange:x^4/(8*L^3) = (x^2/(2*L))^2/(2*L) := by field_simp; ring
  have hsq:s^2/(2*L) ≤ (x^2/(2*L))^2/(2*L) := by
    gcongr
    linarith
  rw [hs, cardBaseChange]
  constructor <;> linarith
/-- 线性组合得k i 1≤range19 k -/
theorem rangeBd15 (k:V → EuPl) (i:V):k i 1 ≤ range19 k := by
  have h := SinCosTh.intgBd4 Real.pi_pos.le (SinCosTh.contGtSin (k i)) (SinCosTh.contRange k)
    fun θ _ => SinCosTh.cosLeRange k i θ
  rw [SinCosTh.cosEqMul] at h
  unfold range19
  linarith
/-- 线性组合得-k i 1≤range18 k -/
theorem rangeBd21 (k:V → EuPl) (i:V): -k i 1 ≤ range18 k := by
  have h := SinCosTh.intgBd4 (a := Real.pi) (b := 2*Real.pi) (by linarith [Real.pi_pos])
    (SinCosTh.contGtSin (k i)) (SinCosTh.contRange k) fun θ _ => SinCosTh.cosLeRange k i θ
  rw [SinCosTh.cosEqMul2] at h
  unfold range18
  linarith
/-- 将range19值化为range19 k+c 1 -/
theorem range64 [Nonempty V] (k:V → EuPl) (c:EuPl):range19 (fun v => k v+c) = range19 k+c 1 := by
  simp only [range19, SinCosTh.range62]
  rw [intervalIntegral.integral_add ((SinCosTh.contRange k).intervalIntegrable _ _)
    ((SinCosTh.contGtSin c).intervalIntegrable _ _), SinCosTh.cosEqMul]
  ring
/-- 线性组合，将Vleft化为和 -/
theorem vleftEqRange2 (k:V → EuPl) {a a' d:ℝ} (h: ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha: ∃ i, k i 0 = a)
    (ha': ∃ i, k i 0 = a') :
    Vleft (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = range19 k+d+(a'-a)/2 := by
  have hπ := Real.pi_pos
  have haaAux:a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have hupAux:range19 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = range19 k := by
    rw [range19, range19, SinCosTh.int10 hπ.le fun θ hθ => SinCosTh.range68 k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have hlowAux:range18 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d+(a'-a)/2 := by
    have sin5: ∀ θ ∈ Set.Icc Real.pi (Real.pi+Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ-Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [range18, two_mul Real.pi, SinCosTh.int10 (by linarith) fun θ hθ => SinCosTh.rangeEqMax3 k h (sin5 θ hθ),
      SinCosTh.maxEqSin, dist35, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 haaAux)]
    simp; ring
  rw [← rangeEqVleft, hupAux, hlowAux, add_assoc]
/-- 用Vleft控制和 -/
theorem vleftBd4 (base:V → EuPl) (k:V' → EuPl) {ϖ Y H δ:ℝ} (hH:0 < H) (hϖ:0 ≤ ϖ) (hY:0 ≤ Y)
    (hb: ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0: ∃ i, k i = 0)
    (hk: ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    Vleft (fun o:Option V => o.elim !₂[0, H] base)+range19 k-δ*(Y/H)^2-δ*(ϖ/H) ≤
      Vleft (Sum.elim base fun i => !₂[0, H]+k i) := by
  have hNeA:Nonempty V' := ⟨h0.choose⟩
  have hδ:0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := SinCosTh.rangeBd19 base k !₂[0, H] h0
  set A:Option V → EuPl := fun o => o.elim !₂[0, H] base with hA
  set B:V ⊕ V' → EuPl := Sum.elim base fun i => !₂[0, H]+k i with hB
  set f:ℝ → ℝ := fun θ => valEqZero7 (Set.range B) θ-valEqZero7 (Set.range A) θ-valEqZero7 (Set.range k) θ with hf
  have hCNotMemAdjoin := SinCosTh.contRange A
  have hCBd2 := SinCosTh.contRange B
  have hTotalLePow := SinCosTh.contRange k
  have hcf:Continuous f := (hCBd2.fun_sub hCNotMemAdjoin).fun_sub hTotalLePow
  set φ := min (Y/H) (Real.pi/2) with hφ
  set ψ := min (ϖ/H) (Real.pi/2) with hψ
  have hConstEqZero:0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have finsuppSingle_54:0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1:φ ≤ Y/H := min_le_left _ _
  have hCoeffEqU:ψ ≤ ϖ/H := min_le_left _ _
  have hφ2:φ ≤ Real.pi/2 := min_le_right _ _
  have hContAt2:ψ ≤ Real.pi/2 := min_le_right _ _
  have hMul388 := SinCosTh.mulLeInt (c := -(δ*(Y/H))) hConstEqZero hcf fun θ hθ => by
    linarith [hmono θ, SinCosTh.rangeLeMul5 hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have existsBall_2 := SinCosTh.mulLeInt (a := φ) (b := Real.pi-ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [SinCosTh.rangeBd20 base k !₂[0, H] fun v => SinCosTh.cosBd4 hH hϖ hY (hb v) hθ.1 hθ.2]
  have hSub62 := SinCosTh.mulLeInt (a := Real.pi-ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, SinCosTh.rangeBd9 (fun i => (hk i).2) θ]
  have hsum: ∫ θ in (0:ℝ)..Real.pi, f θ = 2*(range19 B-range19 A-range19 k) := by
    rw [intervalIntegral.integral_sub ((hCBd2.fun_sub hCNotMemAdjoin).intervalIntegrable _ _) (hTotalLePow.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hCBd2.intervalIntegrable _ _) (hCNotMemAdjoin.intervalIntegrable _ _), range19, range19, range19]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi-ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have hlowAux:range18 A ≤ range18 B :=
    div_le_div_of_nonneg_right (SinCosTh.intgBd4 (by linarith) hCNotMemAdjoin hCBd2 fun θ _ => hmono θ) zero_le_two
  have e1:φ*(δ*(Y/H)) ≤ Y/H*(δ*(Y/H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (hConstEqZero.trans hφ1))
  have e2:ψ*δ ≤ ϖ/H*δ := mul_le_mul_of_nonneg_right hCoeffEqU hδ
  have e3A:0 ≤ φ*(δ*(Y/H)) := mul_nonneg hConstEqZero (mul_nonneg hδ (hConstEqZero.trans hφ1))
  have e4:0 ≤ ψ*δ := mul_nonneg finsuppSingle_54 hδ
  rw [← rangeEqVleft, ← rangeEqVleft]
  linarith
/-- 由vleftEqDist推得vleft5 -/
theorem vleft5 (y:V → EuPl) {u v:V} {H:ℝ} (hu:y u = 0) (hvAux:y v = !₂[0, H])
    (hy: ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b:EuPl) (hb:b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    Vleft (fun o:Option V => o.elim b y)-Vleft y = Vleft ![0, !₂[0, H], b]-H := by
  have edge7:Vleft ![0, !₂[0, H]] = H := by
    rw [vleftEqDist, dist_zero_left, SinCosTh.normEqPow]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := SinCosTh.range51 y hu hvAux hy b hb
  conv_rhs => enter [2]; rw [← edge7]
  simp only [vleftEqRange]
  exact le_antisymm
    (SinCosTh.subBd13 (SinCosTh.isBddRange _) (SinCosTh.isBddRange _) (SinCosTh.isBddRange _)
      (SinCosTh.isBddRange _) fun θ => (h θ).le)
    (SinCosTh.subBd13 (SinCosTh.isBddRange _) (SinCosTh.isBddRange _) (SinCosTh.isBddRange _)
      (SinCosTh.isBddRange _) fun θ => (h θ).ge)
/-- 分类证使G.val x与F.val相等 -/
theorem exFlat3 (F:Flat) (h:F.IsPoslyHomog): ∃ G:Flat, G.IsPoslyHomog ∧
    ∀ x:LabTens EuPl, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ:EuPl → EuPl := fun p => !₂[p 0, -p 1]
  have hdist: ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist35, dist_eq_norm, SinCosTh.normEqPow, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have hsmulA: ∀ (t:ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toTensVal.comapSm σ, fun p q => by rw [TensVal.comapSm4, F.d_eq_dist, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← hsmulA] at hx
  exact hx
end APF.FlatR
end
end

/- P.M20074 -/
section
open Finset Bornology MeasureTheory
noncomputable section
namespace APF.FlatR.TwoPosIsBdd
variable {A B C:Type}
/-- 要求PosMaxNode含mem及最大值 -/
structure PosMaxNode (pos:A → EuPl) (T:Set A) (s:ℝ → A):Prop where
  mem: ∀ θ, s θ ∈ T
  max: ∀ θ, ∀ a ∈ T, cosSin θ (pos a) ≤ cosSin θ (pos (s θ))
  measGt: ∀ a, MeasurableSet {θ | s θ = a}
/-- 选取s使PosMaxNode pos T s -/
theorem exPosL (pos:A → EuPl) {T:Set A} (hT:T.Finite) (hNeA:T.Nonempty) :
    ∃ s, PosMaxNode pos T s := by
  classical
  let _:MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h: ∃ s:ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, cosSin θ (pos a) ≤ cosSin θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne':T.Nonempty := hNeA
  clear hNeA
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have hsetAux:MeasurableSet {θ | ∀ a' ∈ T, cosSin θ (pos a') ≤ cosSin θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (SinCosTh.contGtSin _) (SinCosTh.contGtSin _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, cosSin θ (pos a') ≤ cosSin θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite hsetAux measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')
/-- 按定义，把valEqZero7化为cosSin -/
theorem PosMaxNode.posEqSin {pos:A → EuPl} {T:Set A} {s:ℝ → A} (h:PosMaxNode pos T s) (hT:T.Finite) (θ:ℝ) :
    valEqZero7 (pos '' T) θ = cosSin θ (pos (s θ)) :=
  le_antisymm (SinCosTh.cBd4 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (SinCosTh.cosBd (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)
variable (node:A → B) (pos:A → EuPl) (optionA:A → Option C) (hMap_27:C → B)
/-- 用条件集定义htOneVal9 -/
def htOneVal9 (i:C):Set A := {a | node a = hMap_27 i ∧ optionA a ≠ some i}
/-- 按条件筛出Pair -/
def Pair:Type := {j:C × A × A // optionA j.2.1 = some j.1 ∧ j.2.2 ∈ htOneVal9 node optionA hMap_27 j.1}
variable {node optionA hMap_27}
namespace Pair
variable (j:Pair node optionA hMap_27)
/-- 取liA为j.1.1 -/
def liA:C := j.1.1
/-- 取submatEqMul为j.1.2.1 -/
def submatEqMul:A := j.1.2.1
/-- 取nodeA为j.1.2.2 -/
def nodeA:A := j.1.2.2
/-- 将optionA值化为some j.liA -/
theorem li2:optionA j.submatEqMul = some j.liA := j.2.1
/-- j.nodeA属于htOneVal9 -/
theorem nodeMem:j.nodeA ∈ htOneVal9 node optionA hMap_27 j.liA := j.2.2
/-- 用外延性得j=j' -/
theorem ext' {j j':Pair node optionA hMap_27} (hk:j.submatEqMul = j'.submatEqMul) (hx:j.liA = j'.liA → j.nodeA = j'.nodeA):j = j' := by
  have hc:j.liA = j'.liA := Option.some.inj (j.li2.symm.trans (hk ▸ j'.li2))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))
/-- 素数泛函中Pair有限 -/
theorem adjCl [Finite A] [Finite C]:Finite (Pair node optionA hMap_27) := Subtype.finite
variable (k:B → ℝ → A) (x:C → ℝ → A)
/-- 用条件集定义nodeLI -/
def nodeLI:Set ℝ := {θ | k (node j.submatEqMul) θ = j.submatEqMul ∧ x j.liA θ = j.nodeA}
/-- 用差定义charpolyE -/
def charpolyE:ℝ → ℝ := (j.nodeLI k x).indicator fun θ => cosSin θ (pos j.submatEqMul)-cosSin θ (pos j.nodeA)
/-- 用商定义expBd -/
def expBd:ℝ := (∫ θ in (0:ℝ)..2*Real.pi, j.charpolyE pos k x θ)/2
end Pair
variable {pos} {k:B → ℝ → A} {x:C → ℝ → A}
/-- 要求NodePosTopNode含hNodeE及top -/
structure NodePosTopNode (node:A → B) (pos:A → EuPl) (optionA:A → Option C) (hMap_27:C → B) (k:B → ℝ → A)
    (x:C → ℝ → A):Prop where
  hNodeE: ∀ a i, optionA a = some i → node a = hMap_27 i
  top: ∀ b, PosMaxNode pos {a | node a = b} (k b)
  out: ∀ i, PosMaxNode pos (htOneVal9 node optionA hMap_27 i) (x i)
namespace NodePosTopNode
variable (h:NodePosTopNode node pos optionA hMap_27 k x)
include h
/-- 把node化为hMap_27 -/
theorem nodeEqLI (j:Pair node optionA hMap_27):node j.submatEqMul = hMap_27 j.liA := h.hNodeE _ _ j.li2
/-- 改写得0≤j.charpolyE pos k x θ -/
theorem charpolyNonneg (j:Pair node optionA hMap_27) (θ:ℝ):0 ≤ j.charpolyE pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.submatEqMul)).max θ j.nodeA (j.nodeMem.1.trans (h.nodeEqLI j).symm)
  rwa [hθ.1] at this
/-- 核验素数泛函中的charpolyE -/
theorem intervalCharpoly (j:Pair node optionA hMap_27) :
    IntervalIntegrable (j.charpolyE pos k x) volume 0 (2*Real.pi) := by
  have hm:MeasurableSet (j.nodeLI k x) := ((h.top _).measGt _).inter ((h.out _).measGt _)
  have hi:IntervalIntegrable (fun θ => cosSin θ (pos j.submatEqMul)-cosSin θ (pos j.nodeA)) volume 0 (2*Real.pi) :=
    ((SinCosTh.contGtSin _).fun_sub (SinCosTh.contGtSin _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩
/-- 推出0≤j.expBd pos k x -/
theorem logNonneg5 (j:Pair node optionA hMap_27):0 ≤ j.expBd pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.charpolyNonneg j θ) zero_le_two
/-- 以(i为首项构造pairNode -/
def pairNode {b:B} {θ:ℝ} {i:C} (hi:optionA (k b θ) = some i):Pair node optionA hMap_27 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩
/-- 按定义，把charpolyE化为差 -/
theorem pairEqSin {b:B} {θ:ℝ} {i:C} (hi:optionA (k b θ) = some i) :
    (h.pairNode hi).charpolyE pos k x θ = cosSin θ (pos (k b θ))-cosSin θ (pos (x i θ)) := by
  have hb:node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.pairNode hi).nodeLI k x) ⟨congrArg (k · θ) hb, rfl⟩ _
/-- 用外延性证j.charpolyE为零 -/
theorem charpolyEqZero {b:B} {θ:ℝ} {j:Pair node optionA hMap_27} (hb:node j.submatEqMul = b)
    (hj: ∀ hi:optionA (k b θ) = some j.liA, j ≠ h.pairNode hi):j.charpolyE pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk:k b θ = j.submatEqMul := hb ▸ hθ.1
  exact hj (hk ▸ j.li2) (Pair.ext' hk.symm fun _ => hθ.2.symm)
variable [Finite A] [Fintype (Pair node optionA hMap_27)]
/-- 反证，把求和化为差 -/
private theorem pairEqCharpoly [DecidableEq C] (i:C) (θ:ℝ) :
    ∑ j:Pair node optionA hMap_27 with j.liA = i, j.charpolyE pos k x θ =
      valEqZero7 (pos '' {a | node a = hMap_27 i}) θ-valEqZero7 (pos '' htOneVal9 node optionA hMap_27 i) θ := by
  rw [(h.top _).posEqSin (Set.toFinite _), (h.out _).posEqSin (Set.toFinite _)]
  by_cases hi:optionA (k (hMap_27 i) θ) = some i
  · have hcap:(h.pairNode hi).liA = i := rfl
    rw [sum_eq_single_of_mem (h.pairNode hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.pairEqSin]
    intro j hj hNeA
    obtain rfl := (mem_filter.1 hj).2
    exact h.charpolyEqZero (h.nodeEqLI j) fun _ => hNeA
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.charpolyEqZero (h.nodeEqLI j) fun hi' => absurd hi' hi
/-- 把求和化为差 -/
theorem pairEqBd [DecidableEq C] (i:C) :
    ∑ j:Pair node optionA hMap_27 with j.liA = i, j.expBd pos k x =
    sinA (pos '' {a | node a = hMap_27 i})-sinA (pos '' htOneVal9 node optionA hMap_27 i) := by
  have hc: ∀ T:Set A, IntervalIntegrable (valEqZero7 (pos '' T)) volume 0 (2*Real.pi) := fun T =>
    (cont3 ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.expBd, sinA]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.intervalCharpoly j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.pairEqCharpoly]
/-- 用并定义posNode -/
abbrev posNode (pos:A → EuPl) (t:Pair node optionA hMap_27 → ℝ) (b:B):Set EuPl :=
  pos '' {a | node a = b ∧ optionA a = none} ∪
    (fun j => AffineMap.lineMap (pos j.submatEqMul) (pos j.nodeA) (t j)) '' {j:Pair node optionA hMap_27 | node j.submatEqMul = b}
/-- 环化简，把差化为积 -/
private theorem posEqPair [DecidableEq B] (t:Pair node optionA hMap_27 → ℝ) (b:B) (θ:ℝ) :
    valEqZero7 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.submatEqMul j) = b, t j*Pair.charpolyE pos j k x θ ≤
      valEqZero7 (posNode pos t b) θ := by
  have hbdAux:IsBounded (posNode pos t b) := (Set.toFinite _).isBounded
  have hb:node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).posEqSin (Set.toFinite _)]
  rcases hi:optionA (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact SinCosTh.cosBd hbdAux (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.charpolyEqZero (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.pairNode hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.pairEqSin]
    · refine le_trans (le_of_eq ?_) (SinCosTh.cosBd hbdAux (Or.inr ⟨h.pairNode hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, SinCosTh.cosSin3, SinCosTh.cosSin4, SinCosTh.cosSinE]
      change _ = _*(cosSin θ (pos (x i θ))-cosSin θ (pos (k b θ)))+cosSin θ (pos (k b θ))
      ring
    · intro j hj hNeA
      rw [h.charpolyEqZero (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl:i = j.liA := Option.some.inj (hi.symm.trans hi')
      exact hNeA
/-- 线性组合，把差化为积 -/
theorem degNeEval [DecidableEq B] (t:Pair node optionA hMap_27 → ℝ) (b:B) :
    sinA (pos '' {a | node a = b}) - ∑ j with node (Pair.submatEqMul j) = b, t j*Pair.expBd pos j k x ≤
      sinA (posNode pos t b) := by
  have hvAux:IntervalIntegrable (valEqZero7 (pos '' {a | node a = b})) volume 0 (2*Real.pi) :=
    (cont3 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs:IntervalIntegrable (valEqZero7 (posNode pos t b)) volume 0 (2*Real.pi) :=
    (cont3 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd: ∀ j ∈ univ.filter fun j => node (Pair.submatEqMul j) = b,
      IntervalIntegrable (fun θ => t j*Pair.charpolyE pos j k x θ) volume 0 (2*Real.pi) :=
    fun j _ => (h.intervalCharpoly j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hvAux.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.posEqPair t b θ
  rw [intervalIntegral.integral_sub hvAux hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.expBd, sinA, ← mul_div_assoc, ← sum_div]
  linarith
end NodePosTopNode
end APF.FlatR.TwoPosIsBdd
end
end

/- P.M10131 -/
section
open Finset Filter Topology Bornology
noncomputable section
namespace APF.FlatR.TwoPosIsBdd
variable {K K':Set EuPl} {p:EuPl}
/-- 线性组合得sinA K'<sinA K -/
theorem periodicIcoLt (h:K' ⊆ K) (hNeA:K'.Nonempty) (hK:IsBounded K) {θ:ℝ}
    (hθ:valEqZero7 K' θ < valEqZero7 K θ):sinA K' < sinA K := by
  have hper:Function.Periodic (fun θ => valEqZero7 K θ-valEqZero7 K' θ) (2*Real.pi) :=
    (SinCosTh.periodicA K).sub (SinCosTh.periodicA K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (cont3 (hK.subset h)).continuousOn (cont3 hK).continuousOn
    (fun θ _ => SinCosTh.cBdHKLe h hNeA hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold sinA
  linarith
/-- 素数泛函中p对和的封闭性 -/
def CosDist (K:Set EuPl) (p:EuPl):Prop :=
  p ∈ K ∧ ∃ ρ θ η:ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ*cosSin θ q+η*dist q p^2 ≤ ρ*cosSin θ p
/-- 比较sinA第1参数的影响 -/
theorem CosDist.metBd2 (hp:CosDist K p) (hK:IsBounded K) {r:ℝ} (hr:0 < r)
    (hNeA:(K \ Metric.ball p r).Nonempty):sinA (K \ Metric.ball p r) < sinA K := by
  obtain ⟨mulRingNorm, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have hfarAux: ∀ q ∈ K \ Metric.ball p r, ρ*cosSin θ q+η*r^2 ≤ ρ*cosSin θ p := fun q hq => by
    have hd:r ≤ dist q p := not_lt.1 hq.2
    have:η*r^2 ≤ η*dist q p^2 := by gcongr
    linarith [hmax q hq.1]
  have hMatBd:0 < η*r^2 := by positivity
  have hLamBd4:0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := hNeA
    linarith [hfarAux q hq]
  refine periodicIcoLt Set.sdiff_subset hNeA hK (θ := θ) ?_
  have hle:valEqZero7 (K \ Metric.ball p r) θ ≤ cosSin θ p-η*r^2/ρ := SinCosTh.cBd4 hNeA fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hLamBd4]
    linarith [hfarAux q hq]
  linarith [SinCosTh.cosBd hK mulRingNorm θ, div_pos hMatBd hLamBd4]
/-- 选取ρ控制0 -/
private theorem cosEqAdd (a b:ℝ): ∃ ρ θ:ℝ, 0 ≤ ρ ∧ ∀ q:EuPl, ρ*cosSin θ q = a*q 0+b*q 1 := by
  let z:ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1: ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2: ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [cosSin]
  linear_combination q 0*h1+q 1*h2
/-- 改写证线性组合得CosDist K p -/
private theorem cosSin_3 (hp:p ∈ K) {θ η:ℝ} (hη:0 < η)
    (h: ∀ q ∈ K, cosSin θ q+η * ‖q‖ ^ 2 ≤ cosSin θ p+η * ‖p‖ ^ 2):CosDist K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := cosEqAdd (Real.cos θ+2*η*p 0) (Real.sin θ+2*η*p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [SinCosTh.normEqPow2, SinCosTh.normEqPow2, cosSin, cosSin] at hq'
  rw [hφ, hφ, dist_eq_norm, SinCosTh.normEqPow2, PiLp.sub_apply, PiLp.sub_apply]
  linarith
/-- 选取有限集满足有界条件 -/
theorem subBd45 (hK:IsCompact K) (hNeA:K.Nonempty) {ε:ℝ} (hε:0 < ε) :
    ∃ P:Finset EuPl, P.Nonempty ∧ (∀ p ∈ P, CosDist K p) ∧ sinA K-ε ≤ sinA P := by
  obtain ⟨R, hR0Aux, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε/2/Real.pi with hδ
  have hValueNonneg:0 < δ := by positivity
  have hη:0 < δ/R^2 := by positivity
  have hmax: ∀ θ, ∃ p, CosDist K p ∧ valEqZero7 K θ ≤ cosSin θ p+δ := fun θ => by
    have hc:Continuous fun q:EuPl => cosSin θ q+δ/R^2 * ‖q‖ ^ 2 :=
      (SinCosTh.contSin θ).fun_add (by fun_prop)
    obtain ⟨p, hp, hIsMaxEqIdeal⟩ := hK.exists_isMaxOn hNeA hc.continuousOn
    refine ⟨p, cosSin_3 hp hη hIsMaxEqIdeal, SinCosTh.cBd4 hNeA fun q hq => ?_⟩
    have h1:cosSin θ q+δ/R^2 * ‖q‖ ^ 2 ≤ cosSin θ p+δ/R^2 * ‖p‖ ^ 2 := hIsMaxEqIdeal hq
    have h2:δ/R^2 * ‖p‖ ^ 2 ≤ δ/R^2*R^2 := by gcongr; exact hR p hp
    have h3:0 ≤ δ/R^2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE:IsBounded {p | CosDist K p} := hK.isBounded.subset fun p hp => hp.1
  have hadmissible:sinA K ≤ sinA {p | CosDist K p}+Real.pi*δ := SinCosTh.addBd65 hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [SinCosTh.cosEqZero]
    linarith [SinCosTh.cosBd hE hp θ]
  obtain ⟨P, hPNeBot, hP, hSubBdPos⟩ := subBd15 hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at hadmissible
  exact ⟨P, hPNeBot, fun p hp => hP hp, by linarith⟩
variable {B:Type} [Fintype B]
/-- 要求RPosIsBdd含r_pos及mem -/
structure RPosIsBdd (K:B → Set EuPl) (ε:ℝ) (P:B → Finset EuPl) (r γ₀:ℝ):Prop where
  r_pos:0 < r
  hValuePos_13:0 < γ₀
  mem: ∀ b, (P b:Set EuPl) ⊆ K b
  point: ∀ b, (K b).Subsingleton → P b = ∅
  full: ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ sinA (K b)-ε ≤ sinA (P b)
  mat15: ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2*r ≤ dist p q
  out: ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  completionE: ∀ b, ∀ p ∈ P b, 2*γ₀ ≤ sinA (K b)-sinA (K b \ Metric.ball p r)
  small:(∑ b, ((P b).card:ℝ))*(Real.pi*r) ≤ ε
/-- 化简证最终有c*r≤d -/
private theorem mulLe (c:ℝ) {d:ℝ} (hd:0 < d): ∀ᶠ r in 𝓝[>] (0:ℝ), c*r ≤ d := by
  have hc:Continuous fun r:ℝ => c*r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))
/-- 选取P满足RPosIsBdd -/
theorem exHadmissibleBd (K:B → Set EuPl) (hK: ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε:ℝ} (hε:0 < ε) :
    ∃ P r γ₀, RPosIsBdd K ε P r γ₀ := by
  classical
  choose P₀ hNeA himageA hadmissible using fun b => subBd45 (hK b).2 (hK b).1 hε
  let P:B → Finset EuPl := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP: ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ CosDist (K b) p := fun b p hp => by
    by_cases hb:(K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, himageA b p (by simpa [P, hb] using hp)⟩
  have hDistEqBy_12: ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2*r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => mulLe 2 (dist_pos.2 hpq)
  have hout: ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [mulLe 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, hr2Aux, hr3Aux⟩, hr⟩ := ((hDistEqBy_12.and (hout.and
    (mulLe ((∑ b, ((P b).card:ℝ))*Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hMatBd: ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ b, ∀ p ∈ P b, 2*γ ≤ sinA (K b)-sinA (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      mulLe 2 (sub_pos.2 ((hP b p hp).2.metBd2 (hK b).2.isBounded hr (hr2Aux b p hp)))
  obtain ⟨γ₀, hγ, hValueNonneg_24⟩ := (hMatBd.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, hValueNonneg_24, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, hr2Aux, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨hNeA b, hadmissible b⟩
/-- 选取有限集满足S -/
theorem RPosIsBdd.subLeMet {K:B → Set EuPl} {ε r γ₀:ℝ} {P:B → Finset EuPl} (h:RPosIsBdd K ε P r γ₀)
    (hK: ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S:B → Finset EuPl) (hS: ∀ b, (S b:Set EuPl) ⊆ K b) (b:B) :
    ∃ V:Finset EuPl, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V:Set EuPl) ⊆ K b ∧ sinA (K b)-γ₀ ≤ sinA V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, hFractionalIdealNe, hN, hSubIsBdd⟩ := subBd15 (hK b).2.isBounded (hK b).1 h.hValuePos_13
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, hFractionalIdealNe.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, hSubIsBdd.trans (eqEmptyNonnegLe (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)
end APF.FlatR.TwoPosIsBdd
end
end

/- P.M44885 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
open Classical in
/-- 按条件分段定义adjTop -/
def adjTop (p:Prop):ℚ := if p then 1 else 0
section ind
variable {p q:Prop}
/-- 素数泛函中有adjTop p=1 -/
theorem one2 (h:p):adjTop p = 1 := ite_eq_left h
/-- 素数泛函中有adjTop p=0 -/
theorem valEqZero9 (h: ¬p):adjTop p = 0 := ite_eq_right h
/-- 素数泛函中有adjTop True=1 -/
@[simp] theorem one4:adjTop True = 1 := one2 trivial
/-- 素数泛函中有adjTop False=0 -/
@[simp] theorem valEqZero75:adjTop False = 0 := valEqZero9 id
/-- 改写得adjTop p=adjTop q -/
theorem propextExactsEq (h:p ↔ q):adjTop p = adjTop q := by rw [propext h]
/-- 分类求adjTop的值 -/
theorem exactsOneEq [Decidable p]:adjTop p = if p then 1 else 0 := by
  split_ifs with h
  exacts [one2 h, valEqZero9 h]
/-- 反证传递p条件 -/
theorem equivA (h:adjTop p ≠ 0):p := by_contra fun hp => h (valEqZero9 hp)
/-- 分类，将adjTop化为积 -/
theorem smEqMul:adjTop (p ∧ q) = adjTop p*adjTop q := by
  by_cases hp:p <;> by_cases hq:q <;> simp [hp, hq]
/-- 分类，把连乘化为adjTop -/
theorem prodId {ι:Type} [Fintype ι] (r:ι → Prop): ∏ i, adjTop (r i) = adjTop (∀ i, r i) := by
  by_cases h: ∀ i, r i
  · rw [one2 h, prod_eq_one fun i _ => one2 (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [valEqZero9 h, prod_eq_zero (mem_univ i) (valEqZero9 hi)]
/-- 改写得∑i,adjTop (i=a)*g i=g a -/
theorem sum95 {ι:Type} [Fintype ι] (a:ι) (g:ι → ℚ): ∑ i, adjTop (i = a)*g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [valEqZero9 hi, zero_mul], one2 rfl, one_mul]
/-- 化简得∑i,adjTop (a=i)*g i=g a -/
theorem sum97 {ι:Type} [Fintype ι] (a:ι) (g:ι → ℚ): ∑ i, adjTop (a = i)*g i = g a := by
  simp only [eq_comm (a := a), sum95]
end ind
variable {P H H' Y Y' Y'':Type} {X X':P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']
/-- 用求和定义mvDvdDiagonal -/
def mvDvdDiagonal (c:H → ℚ) (f: ∀ p, H → X p → ℚ) (x: ∀ p, X p):ℚ := ∑ h, c h * ∏ p, f p h (x p)
omit [Fintype H] in
/-- 要求存在L满足所列等式 -/
def Loc [Fintype Y] (S:H → Prop) (f':H → Y' → ℚ) (f:H → Y → ℚ):Prop :=
  ∃ L:Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y*f h y
section loc
omit [Fintype H]
variable [Fintype Y] {S:H → Prop} {f':H → Y' → ℚ} {f:H → Y → ℚ}
/-- 逐项得Loc S f' f -/
theorem Loc.mprA {τ:Type} [Fintype τ] (a:Y' → τ → ℚ) (r:Y' → τ → Y)
    (h: ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i*f h (r y' i)):Loc S f' f := by
  refine ⟨fun y' y => ∑ i, adjTop (y = r y' i)*a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum95 (r y' i) fun y => a y' i*f k y).symm
/-- 化简得Loc S f' f -/
theorem Loc.subst (a:Y' → ℚ) (r:Y' → Y) (h: ∀ h, S h → ∀ y', f' h y' = a y'*f h (r y')):Loc S f' f :=
  Loc.mprA (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]
/-- 改写得Loc S f' f -/
theorem Loc.loc11 (r:Y' → Y) (h: ∀ h, S h → ∀ y', f' h y' = f h (r y')):Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]
/-- 化简得Loc S f' f -/
theorem Loc.loc2 {Φ:Type} [Fintype Φ] (φ:H → Φ) (σ:Φ → Y) (G:Y' → Φ → ℚ)
    (hf: ∀ h, S h → ∀ k, f h (σ k) = adjTop (k = φ h)) (hf': ∀ h, S h → ∀ y', f' h y' = G y' (φ h)):Loc S f' f :=
  Loc.mprA G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum95]
/-- 逐项得Loc S f' f -/
theorem Loc.loc19 {R:Y → Y → Prop} (hR:Equivalence R) (φ:H → Y) (G:Y → Y' → ℚ)
    (hG: ∀ a b, R a b → G a = G b) (hf: ∀ h, S h → ∀ y, f h y = adjTop (R y (φ h)))
    (hf': ∀ h, S h → ∀ y', f' h y' = G (φ h) y'):Loc S f' f := by
  let rep:Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep: ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have hcongrA: ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y'*adjTop (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum95 (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← smEqMul, mul_comm]
  congr 1
  refine propextExactsEq ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (hcongrA _ _ r)⟩
  rw [e]
  exact ⟨(hcongrA _ _ (hrep _)).symm, hrep _⟩
end loc
/-- 用sum_congr推出RatTens -/
theorem mulSumComm [∀ p, Fintype (X p)] {c':H' → ℚ} {f': ∀ p, H' → X' p → ℚ} {c:H → ℚ} {f: ∀ p, H → X p → ℚ}
    (e:H' ≃ H) (hc: ∀ h, c' h = c (e h)) (hf: ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    RatTens (mvDvdDiagonal c' f') (mvDvdDiagonal c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [applyMaps, mvDvdDiagonal, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0:c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring
omit [DecidableEq P] in
/-- 逐项，将tensKron化为积 -/
theorem mul84 (c:H → ℚ) (f: ∀ p, H → X p → ℚ) (c':H' → ℚ) (f': ∀ p, H' → X' p → ℚ) :
    tensKron (mvDvdDiagonal c f) (mvDvdDiagonal c' f') =
      mvDvdDiagonal (fun h:H × H' => c h.1*c' h.2) fun p h x => f p h.1 x.1*f' p h.2 x.2 := by
  funext x
  simp only [tensKron, mvDvdDiagonal, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit [DecidableEq P] in
/-- 逐项，把intA化为连乘 -/
theorem intEqProd {ι:Type} [Fintype ι] [DecidableEq ι] {H:ι → Type} [∀ i, Fintype (H i)] {X:ι → P → Type}
    (f: ∀ i p, H i → X i p → ℚ) :
    intA (fun i => mvDvdDiagonal (fun _ => 1) (f i)) =
      mvDvdDiagonal (fun _: ∀ i, H i => 1) fun p h (x: ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [intA, mvDvdDiagonal, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm
omit [Fintype P] in
/-- 反证，将g值化为sinA (y '' S) -/
theorem range20 (F:Flat) (y:P → EuPl) (S:Finset P):F.g (fun v:S => y v) = sinA (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0:sinA ∅ = 0 := le_antisymm (valEqZero55 0 ▸ eqEmptyNonnegLe (Set.empty_subset _) Bornology.isBounded_singleton)
      (valNonneg37 Bornology.isBounded_empty)
    rw [TensVal.g, F.const _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.vleftE, vleftEqRange, Set.image_eq_range]
    rfl
/-- 由mvDvdDiagonal构造famBox2 -/
def famBox2 (A:Type) [Fintype A] (S:Finset P):(P → A) → ℚ :=
  mvDvdDiagonal (fun _:A => 1) fun p l x => adjTop (p ∈ S → x = l)
omit [DecidableEq P] in
/-- 使famBox2 A S与数乘相等 -/
theorem matEqBox {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] (S:Finset P) :
    ∃ c:ℚ, c ≠ 0 ∧ famBox2 A S = c • eqTens S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [famBox2, mvDvdDiagonal, eqTens]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [famBox2, mvDvdDiagonal, one_mul, prodId, one_smul, eqTens, ← exactsOneEq]
  rw [Fintype.sum_eq_single (x u) fun l hl => valEqZero9 fun h => hl (h u hu).symm]
  exact propextExactsEq ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩
omit [DecidableEq P] in
/-- 改写证famBox2 A S非零 -/
theorem famBoxNeZero {A:Type} [Fintype A] [Nonempty A] (S:Finset P):famBox2 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := matEqBox (A := A) S
  rw [h]
  exact smul_ne_zero hc (neIffArbitrary S)
/-- 将F.val化为积 -/
theorem polyEqLog3 (F:Flat) {A:Type} [Fintype A] [Nonempty A] (S:Finset P) (y:P → EuPl) :
    F.val (labT (famBox2 A S) y) = sinA (y '' S)*Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := matEqBox (A := A) S
  rw [h, F.smul hc, F.logCard2, range20]
omit [Fintype P] [DecidableEq P] in
/-- 要求x n=l n -/
def Dist5 {N:Type} {L:N → Type} (S:N → Finset P) (p:P) (x l: ∀ n, L n):Prop := ∀ n, p ∈ S n → x n = l n
omit [Fintype P] [DecidableEq P] in
/-- 构造Equivalence所需映射 -/
theorem equivDist {N:Type} {L:N → Type} (S:N → Finset P) (p:P) :
    Equivalence (Dist5 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩
/-- 构造Equivalence所需见证 -/
theorem equivGtL {R:Y → Y → Prop} {R':Y' → Y' → Prop} (h:Equivalence R) (h':Equivalence R') :
    Equivalence fun a b:Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩
section inlGt
variable {N:Type} [Fintype N] [DecidableEq N] (L:N → Type) [∀ n, Fintype (L n)] (S:N → Finset P)
/-- 由mvDvdDiagonal构造inlGt -/
def inlGt:(P → ∀ n, L n) → ℚ := mvDvdDiagonal (fun _: ∀ n, L n => 1) fun p l x => adjTop (Dist5 S p x l)
omit [DecidableEq P] in
/-- 把inlGt L S化为intA -/
theorem inlGtEqInt:inlGt L S = intA (X := fun n (_:P) => L n) fun n => famBox2 (L n) (S n) := by
  simp only [famBox2, intEqProd, prodId, inlGt, Dist5]
variable [∀ n, Nonempty (L n)]
omit [DecidableEq P] in
/-- 素数泛函中inlGt L S非零 -/
theorem inlGtNeZero:inlGt L S ≠ 0 := inlGtEqInt L S ▸ intNeZero fun n => famBoxNeZero (S n)
/-- 将val写成对数平均值 -/
theorem polyEqLog (F:Flat) (y:P → EuPl) :
    F.val (labT (inlGt L S) y) = ∑ n, sinA (y '' S n)*Real.log (Fintype.card (L n)) := by
  rw [inlGtEqInt, F.intA _ fun n => famBoxNeZero (S n)]
  simp only [polyEqLog3]
end inlGt
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M12743 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {P H M B:Type} {X:P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]
omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
/-- 要求c u (x u)=c v (x v) -/
def InsertUnion (S:Finset P) (c: ∀ p, X p → M) (x: ∀ p, X p):Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)
/-- 分类时用基数控制F.val -/
theorem polyBd32 (F:Flat) (y:P → EuPl) (T:(∀ p, X p) → ℚ) (c: ∀ p, X p → M) {S:Finset P} (hS:S.Nonempty)
    (hT: ∀ x, T x ≠ 0 → InsertUnion S c x) (q:P) :
    F.val (labT (fun x => adjTop (InsertUnion (insert q S) c x)*T x) y) ≤
      F.val (labT T y)+(sinA (y '' (insert q S:Finset P))-sinA (y '' S))*Real.log (Fintype.card M) := by
  classical
  rw [← range20 F, ← range20 F]
  refine le_trans (F.rkBd (RatTens.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.polyBd T y S hS c hT q)
  by_cases h0:T x = 0
  · simp [h0]
  have h:InsertUnion (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v hvAux => ?_⟩
    have key: ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v hvAux]
  simp only [propextExactsEq h, exactsOneEq, ite_mul, one_mul, zero_mul]
/-- 用基数控制F.val -/
theorem polyBd44 (F:Flat) (y:P → EuPl) (T:(∀ p, X p) → ℚ) (c: ∀ p, X p → M) {S:Finset P}
    (hS:S.Nonempty) (hT: ∀ x, T x ≠ 0 → InsertUnion S c x) (R:Finset P) :
    F.val (labT (fun x => adjTop (InsertUnion (R ∪ S) c x)*T x) y) ≤
      F.val (labT T y)+(sinA (y '' (R ∪ S:Finset P))-sinA (y '' S))*Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e:(fun x => adjTop (InsertUnion (∅ ∪ S) c x)*T x) = T := funext fun x => by
      by_cases h0:T x = 0
      · simp [h0]
      · rw [empty_union, one2 (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := polyBd32 F y (fun x => adjTop (InsertUnion (R ∪ S) c x)*T x) c (hS.mono subset_union_right)
      (fun x hx => equivA (left_ne_zero_of_mul hx)) q
    have e:(fun x => adjTop (InsertUnion (insert q R ∪ S) c x)*T x) =
        fun x => adjTop (InsertUnion (insert q (R ∪ S)) c x)*(adjTop (InsertUnion (R ∪ S) c x)*T x) := funext fun x => by
      rw [← mul_assoc, ← smEqMul, insert_union]
      congr 1
      exact propextExactsEq ⟨fun h => ⟨h, fun u hu v hvAux => h u (mem_insert_of_mem hu) v (mem_insert_of_mem hvAux)⟩, And.left⟩
    rw [e, insert_union]
    linarith
/-- 用基数控制F.val -/
theorem polyBd52 (F:Flat) (y:P → EuPl) (T:(∀ p, X p) → ℚ) (c:B → ∀ p, X p → M) {S S':B → Finset P}
    (hS: ∀ b, (S b).Nonempty) (ext4: ∀ b, S b ⊆ S' b) (hT: ∀ x, T x ≠ 0 → ∀ b, InsertUnion (S b) (c b) x)
    (β:Finset B) :
    F.val (labT (fun x => adjTop (∀ b ∈ β, InsertUnion (S' b) (c b) x)*T x) y) ≤
      F.val (labT T y)+(∑ b ∈ β, (sinA (y '' S' b)-sinA (y '' S b)))*Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := polyBd44 F y (fun x => adjTop (∀ b ∈ β, InsertUnion (S' b) (c b) x)*T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (ext4 b)] at h
    simp only [forall_mem_insert, smEqMul, mul_assoc, sum_insert hb]
    linarith
omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
/-- 推出InsertUnion S c x -/
theorem exNeZeroNeZeroKey [Fintype H] {w:H → ℚ} {f: ∀ p, H → X p → ℚ} {c: ∀ p, X p → M} {S:Finset P} {ζ:H → M}
    (hf: ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x: ∀ p, X p) (hx:mvDvdDiagonal w f x ≠ 0):InsertUnion S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key: ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v hvAux => (key u hu).trans (key v hvAux).symm
omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
/-- 逐项，将mvDvdDiagonal化为积 -/
theorem mul521 [Fintype H] (w:H → ℚ) {f: ∀ p, H → X p → ℚ} {c:B → ∀ p, X p → M} {S S':B → Finset P}
    {ζ:B → H → M} (hS: ∀ b, (S b).Nonempty) (ext4: ∀ b, S b ⊆ S' b)
    (hf: ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x: ∀ p, X p) :
    mvDvdDiagonal w (fun p h x => f p h x*adjTop (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      adjTop (∀ b, InsertUnion (S' b) (c b) x)*mvDvdDiagonal w f x := by
  simp only [mvDvdDiagonal, mul_sum, prod_mul_distrib, prodId]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0: ∏ p, f p h (x p) = 0
  · simp [h0]
  have key:(∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, InsertUnion (S' b) (c b) x := by
    refine ⟨fun k b u hu v hvAux => (k u b hu).trans (k v b hvAux).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (ext4 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [propextExactsEq key]
  ring
/-- 用基数控制F.val -/
theorem poly21 [Fintype H] [Fintype B] (F:Flat) (y:P → EuPl) (w:H → ℚ) {f: ∀ p, H → X p → ℚ}
    (c:B → ∀ p, X p → M) {S S':B → Finset P} (ζ:B → H → M) (hS: ∀ b, (S b).Nonempty)
    (ext4: ∀ b, S b ⊆ S' b) (hf: ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (labT (mvDvdDiagonal w fun p h x => f p h x*adjTop (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (labT (mvDvdDiagonal w f) y)+(∑ b, (sinA (y '' S' b)-sinA (y '' S b)))*Real.log (Fintype.card M) := by
  have h := polyBd52 F y (mvDvdDiagonal w f) c hS ext4 (fun x hx b => exNeZeroNeZeroKey (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (mul521 w hS ext4 hf)]
omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
/-- 逐点证mvDvdDiagonal非零 -/
theorem valNeZero84 [Fintype H] {w:H → ℚ} {f: ∀ p, H → X p → ℚ} {c:B → ∀ p, X p → M}
    {S S':B → Finset P} {ζ:B → H → M} (hS: ∀ b, (S b).Nonempty) (ext4: ∀ b, S b ⊆ S' b)
    (hf: ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0:(mvDvdDiagonal w fun p h x => f p h x*adjTop (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0):mvDvdDiagonal w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [mul521 w hS ext4 hf, h]; simp)
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M41162 -/
section
open Finset Filter Topology TopologicalSpace
noncomputable section
namespace APF.FlatR.PosIsBdd
/-- 要求存在q使dist p q≤δ -/
def SuccH (δ:ℝ) (K K':Set EuPl):Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ
/-- 由单调性得Convex ℝ K -/
private theorem convex5 {K:Set EuPl} (hK:IsClosed K)
    (h: ∀ δ > 0, ∃ K':Set EuPl, Convex ℝ K' ∧ SuccH δ K K' ∧ SuccH δ K' K):Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε/3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hqqAux⟩ := h1 q hq
  obtain ⟨r, hr, hrrAux⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p'+b • q') _).trans_lt ?_⟩
  have h3:dist (a • p+b • q) (a • p'+b • q') ≤ a*(ε/3)+b*(ε/3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith
/-- 选取K满足K.Nonempty -/
theorem isCptGtFilter {ι:Type} (𝒰:Ultrafilter ι) {L:Set EuPl} (hL:IsCompact L) (sr43:ι → Set EuPl)
    (h: ∀ i, (sr43 i).Nonempty ∧ IsCompact (sr43 i) ∧ Convex ℝ (sr43 i) ∧ sr43 i ⊆ L) :
    ∃ K:Set EuPl, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰:Filter ι), SuccH δ K (sr43 i) ∧ SuccH δ (sr43 i) K := by
  let C:ι → NonemptyCompacts EuPl := fun i => ⟨⟨sr43 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have valuationAlgebraMap_5: ∀ δ > 0, ∀ᶠ i in (𝒰:Filter ι), SuccH δ K (sr43 i) ∧ SuccH δ (sr43 i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i:Set EuPl)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex5 K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, valuationAlgebraMap_5⟩
  obtain ⟨i, hi⟩ := (valuationAlgebraMap_5 δ hδ).exists
  exact ⟨sr43 i, (h i).2.2.1, hi⟩
/-- 取restrict2为(1-τ)•p+τ•c -/
def restrict2 (c:EuPl) (τ:ℝ) (p:EuPl):EuPl := (1-τ) • p+τ • c
open Pointwise in
/-- 将sinA值化为(1-τ)*sinA K -/
theorem restrictEqMul {K:Set EuPl} (hK:Bornology.IsBounded K) (hNeA:K.Nonempty) (c:EuPl) {τ:ℝ} (hτ:τ ≤ 1) :
    sinA (restrict2 c τ '' K) = (1-τ)*sinA K := by
  have e:restrict2 c τ '' K = (1-τ) • K+{τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, add94 (hK.smul₀ _) Bornology.isBounded_singleton hNeA.smul_set (Set.singleton_nonempty _),
    mul326 hK (sub_nonneg.2 hτ), valEqZero55, add_zero]
/-- 选取S满足各项条件 -/
private theorem addHull {K:Set EuPl} (hNeA:K.Nonempty): ∃ (S:Set EuPl) (c:EuPl) (r:ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t:ℝ, ‖t • (p-q)‖ < r → t • (p-q)+c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hspanA, hind⟩ := exists_affineIndependent ℝ EuPl K
  have hfin:S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS:S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspanA, affineSpan_nonempty]
    exact hNeA
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK:K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hspanA]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
/-- 选取c满足有界条件 -/
theorem restrictInc {K:Set EuPl} (hNeA:K.Nonempty) (hK:IsCompact K) (hc:Convex ℝ K) :
    ∃ c ∈ K, ∀ τ:ℝ, 0 < τ → τ ≤ 1 → ∃ S:Finset EuPl, S.Nonempty ∧ (S:Set EuPl) ⊆ K ∧
      restrict2 c τ '' K ⊆ convexHull ℝ (S:Set EuPl) := by
  obtain ⟨S₀, c, r, hHball_26, hCard4, hc₀, hr, hball⟩ := addHull hNeA
  refine ⟨c, convexHull_min hCard4 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, ext15, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ*r) (by positivity)
  have hDistEqHcover: ∀ p ∈ K, ∃ q ∈ N, dist p q < τ*r := fun p hp => by simpa using hcover hp
  refine ⟨(hHball_26.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := hDistEqHcover _ hNeA.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨hCard4, ext15⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hDistEqHcover p hp
    rw [Set.Finite.coe_toFinset]
    have finsuppSingle_53: ‖((1-τ)/τ) • (p-q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (ext15 hq) _ finsuppSingle_53)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [restrict2, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module
end APF.FlatR.PosIsBdd
end
end

/- P.M05191 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V Z' W' V' A M P:Type} {X X':V → Type}
namespace FamA
/-- 选取u满足θ' -/
theorem mulEqEquiv [Fintype B] [DecidableEq B] [Fintype Z] (T:FamA B Z W V X) (m ν:ℕ)
    (u:Fin m → B → (Fin ν → Z) → Fin ν → W) (θ:Fin m → B → (Fin ν → Z) → ℚ)
    (hθ: ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x: ∀ v, Fin (m*ν) → X v,
      (T.rkEqSm (m*ν)).fderivEqMul u' θ' x =
        ∏ s, (T.rkEqSm ν).fderivEqMul (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  TensFamVal.mulEqEquiv T m ν u θ hθ
end FamA
/-- 由pos构造reduceOrder -/
def reduceOrder (node:A → B) (pos:A → EuPl) (b:B):Set EuPl := pos '' {a | node a = b}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G:ℝ}
namespace FamNode
variable (ψ:FamNode P B G)
/-- 素数泛函中有0≤ψ.val T y -/
theorem valNonneg3 (T:FamA B Z W V X) (y:V → P):0 ≤ ψ.val T y :=
  TensFamVal.valNonneg3 ψ T y
/-- 将val值化为n*ψ.val T y -/
theorem pow (T:FamA B Z W V X) (y:V → P) (n:ℕ):ψ.val (T.rkEqSm n) y = n*ψ.val T y :=
  TensFamVal.pow ψ T y n
/-- 比较val第1参数的影响 -/
theorem famBd (T:FamA B Z W V X) (y:V → P) (u:B → Z → W) (θ:B → Z → ℚ) :
    ψ.val (FamA.fam6 B (T.fderivEqMul u θ)) y ≤ ψ.val T y :=
  TensFamVal.famBd ψ T y u θ
/-- 选取F满足ψ.StrictDer -/
theorem logE14 (hG:0 < G): ∃ F:TensVal P, ψ.StrictDer F id id :=
  TensFamVal.logE14 ψ hG
/-- 将ψ.val化为和 -/
theorem nodeE (_hG:0 < G) {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P) (node:A → B)
    (pos:A → P) (DenAct:B → Finset M) (hM: ∀ b, (DenAct b).Nonempty) :
    ψ.val (T.famSetoidMem node DenAct) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a:{a // node a = b} => pos a)*Real.log (DenAct b).card :=
  TensFamVal.nodeE ψ h0 y node pos DenAct hM
/-- 比较I在pos∘f和pos处 -/
theorem posBd4 {A':Type} [Fintype A'] [DecidableEq A'] (b:B) (pos:A → P) (f:A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  TensFamVal.posBd4 ψ b pos f
/-- 推出F.g pos≤ψ.I b pos -/
theorem posBd3 {F:TensVal P} (hF:ψ.StrictDer F id id) (b:B) (pos:A → P):F.g pos ≤ ψ.I b pos :=
  TensFamVal.posBd3 ψ hF b pos
/-- 用和控制ψ.I -/
theorem elimLePos (hG:0 < G) {F:TensVal P} (hF:ψ.StrictDer F id id) [Nonempty A] (b:B) (pos:A → P) (q:P) :
    ψ.I b (fun o:Option A => o.elim q pos) ≤
      ψ.I b pos+(F.g (fun o:Option A => o.elim q pos)-F.g pos) :=
  TensFamVal.elimLePos ψ hG hF b pos q
/-- 用和式控制ψ.I b pos' -/
theorem posBd2 (_hG:0 < G) {F:TensVal P} (hF:ψ.StrictDer F id id) (b:B) (pos pos':A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  TensFamVal.posBd2 ψ hF b pos pos'
/-- 选取函数ψ满足Tendsto -/
theorem exLimSig {ι:Type} (hG:0 < G) (𝒰:Ultrafilter ι) (Ψ:ι → FamNode P B G): ∃ ψ:FamNode P B G,
    ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T:FamA B Z W V X)
      (y:V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  TensFamVal.exLimSig hG 𝒰 Ψ
end FamNode
section ext
variable {Q P₀:Type} (F:TensVal Q) (ι:P₀ → Q) (hG0Aux:0 < G)
  (hG: ∀ (V:Type) [Fintype V] [DecidableEq V] (y:V → P₀), F.g (ι ∘ y) ≤ G)
include hG0Aux hG
/-- 选取ψ满足ψ.StrictDer -/
theorem nodeBd [Nonempty V] {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P₀) (node:A → B) (pos:A → P₀)
    (s:ℝ) (r:B → ℝ) (h: ∀ n:ℕ, NodePoly F (T.rkEqSm n) (ι ∘ y) node (ι ∘ pos) (n*s) r) :
    ∃ ψ:FamNode P₀ B G, ψ.StrictDer F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a:{a // node a = b} => pos a) ≤ r b :=
  TensFamVal.nodeBd (F := F.comapSm ι) hG0Aux hG h0 y node pos s r fun n M _ DenAct u θ hNeA =>
    (congrArg (fun y => F.val (labT _ y)) (Sum.comp_elim ..)).trans_le (h n M DenAct u θ hNeA)
/-- 选取ψ控制ψ.val T y -/
theorem inlLeS {J:Type} [Fintype J] (p₀:P₀) {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P₀ ⊕ J) (s:ℝ)
    (h: ∀ (n:ℕ) u θ φ, 0 < n → InrH y φ → isLeft2 y φ ((T.rkEqSm n).fderivEqMul u θ) ≠ 0 →
      F.val (labT (isLeft2 y φ ((T.rkEqSm n).fderivEqMul u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n*s) :
    ∃ ψ:FamNode (P₀ ⊕ J) B G, ψ.StrictDer F ι Sum.inl ∧ ψ.val T y ≤ s :=
  TensFamVal.inlLeS (F := F.comapSm ι) hG0Aux hG p₀ h0 y s h
end ext
end APF.FlatR
end
end

/- P.M86514 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B:Type} [Fintype B] [DecidableEq B]
/-- NodePosSigma含A及C -/
structure NodePosSigma (B:Type):Type 1 where
  A:Type
  C:Type
  J:Type
  [hSubset2:Fintype A]
  [sigma10:DecidableEq A]
  [sigma14:Fintype C]
  [sigma9:DecidableEq C]
  [sigma13:Fintype J]
  [sigma11:DecidableEq J]
  node:A → B
  pos:A → EuPl
  optionA:A → Option C
  hMap_27:C → B
  submatEqMul:J → A
  hMap_45:J → C
  normEqCastGt:J → EuPl
  γ:J → ℝ
  pt:B → Bool
/-- 实现projectionType72实例 -/
instance gi810x33x0:projectionType72 @NodePosSigma.hSubset2 := @NodePosSigma.hSubset2
/-- 实现projectionType72实例 -/
instance gi810x33x1:projectionType72 @NodePosSigma.sigma10 := @NodePosSigma.sigma10
/-- 实现projectionType72实例 -/
instance gi810x33x2:projectionType72 @NodePosSigma.sigma14 := @NodePosSigma.sigma14
/-- 实现projectionType72实例 -/
instance gi810x33x3:projectionType72 @NodePosSigma.sigma9 := @NodePosSigma.sigma9
/-- 实现projectionType72实例 -/
instance gi810x33x4:projectionType72 @NodePosSigma.sigma13 := @NodePosSigma.sigma13
/-- 实现projectionType72实例 -/
instance gi810x33x5:projectionType72 @NodePosSigma.sigma11 := @NodePosSigma.sigma11
namespace NodePosSigma
variable (D:NodePosSigma B)
/-- 由reduceOrder构造val11 -/
def val11 (b:B):Set EuPl := reduceOrder D.node D.pos b
/-- 由D.node构造nodeDist -/
def nodeDist (j:D.J):B := D.node (D.submatEqMul j)
/-- 用距离定义lengthA -/
def lengthA (j:D.J):ℝ := dist (D.pos (D.submatEqMul j)) (D.normEqCastGt j)
/-- 用求和定义filterAffMap -/
def filterAffMap (i:D.C):ℝ := ∑ j with D.hMap_45 j = i, D.γ j
/-- 通过lineMap构造filter3 -/
def filter3 (j:D.J) (t:ℝ):EuPl := AffineMap.lineMap (D.pos (D.submatEqMul j)) (D.normEqCastGt j) t
/-- 用并定义posNode -/
def posNode (t:D.J → ℝ) (b:B):Set EuPl :=
  D.pos '' {a | D.node a = b ∧ D.optionA a = none} ∪ (fun j => D.filter3 j (t j)) '' {j | D.nodeDist j = b}
/-- 用并定义sumSm2 -/
def sumSm2 (i:D.C):Set EuPl :=
  D.pos '' {a | D.node a = D.hMap_27 i ∧ D.optionA a ≠ some i} ∪ D.normEqCastGt '' {j | D.hMap_45 j = i}
/-- 验证素数泛函的D.optionA -/
def NodeH (a:D.A):Prop := D.optionA a ≠ none ∨ D.pt (D.node a) = true
/-- 要求ValH含gEqInl及hNodeE -/
structure ValH (ε γ₀:ℝ):Prop where
  gEqInl:Function.Surjective D.node
  hNodeE: ∀ a i, D.optionA a = some i → D.node a = D.hMap_27 i
  hOptionE: ∀ j, D.optionA (D.submatEqMul j) = some (D.hMap_45 j)
  hFalseE: ∀ i, D.pt (D.hMap_27 i) = false
  onePtE7: ∀ b, D.pt b = true → sinA (D.val11 b) = 0
  rMem: ∀ j, D.normEqCastGt j ∈ convexHull ℝ (D.val11 (D.nodeDist j))
  valuePos_39: ∀ j, 0 < D.lengthA j
  hValueNonneg_12: ∀ j, 0 ≤ D.γ j
  hLe_35: ∀ i, γ₀ ≤ D.filterAffMap i
  lin: ∀ t:D.J → ℝ, (∀ j, t j ∈ Set.Icc (0:ℝ) 1) → ∀ b,
    sinA (D.val11 b) - ∑ j with D.nodeDist j = b, t j*D.γ j ≤ sinA (D.posNode t b)
  rem: ∀ i, sinA (D.sumSm2 i) ≤ sinA (D.val11 (D.hMap_27 i))-D.filterAffMap i
  small: ∑ i, sinA (D.pos '' {a | D.optionA a = some i}) ≤ ε
  sa35: ∀ b, (∃ a, D.node a = b ∧ D.NodeH a) ∧ sinA (D.val11 b)-ε ≤ sinA (D.pos '' {a | D.node a = b ∧ D.NodeH a})
end NodePosSigma
section sigma12
open TwoPosIsBdd
variable {K:B → Set EuPl} {ε r γ₀:ℝ} {P:B → Finset EuPl}
/-- 选取optionA满足等价条件 -/
private theorem metIff (hC:RPosIsBdd K ε P r γ₀) (V:B → Finset EuPl) :
    ∃ optionA:(Σ b, V b) → Option (Σ b, P b),
      ∀ a i, optionA a = some i ↔ a.1 = i.1 ∧ (a.2:EuPl) ∈ Metric.ball (i.2:EuPl) r := by
  classical
  refine ⟨fun a => if h: ∃ i:Σ b, P b, a.1 = i.1 ∧ (a.2:EuPl) ∈ Metric.ball (i.2:EuPl) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h: ∃ i:Σ b, P b, a.1 = i.1 ∧ (a.2:EuPl) ∈ Metric.ball (i.2:EuPl) r := ⟨i, hi⟩
    have huniq: ∀ i':Σ b, P b, a.1 = i'.1 ∧ (a.2:EuPl) ∈ Metric.ball (i'.2:EuPl) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl:b = b' := hi.1.symm.trans hb'
      by_contra hNeA
      have hfarAux := hC.mat15 b p' hp' p hp fun hpp => hNeA (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2:EuPl), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]
/-- 选取D满足D.ValH -/
private theorem jLeRk (hC:RPosIsBdd K ε P r γ₀) (hε:0 < ε) (hK: ∀ b, Bornology.IsBounded (K b))
    (V:B → Finset EuPl) (hNeA: ∀ b, (V b).Nonempty) (hMidE: ∀ b, P b ⊆ V b) (hVK: ∀ b, (V b:Set EuPl) ⊆ K b)
    (sin4: ∀ b, sinA (K b)-γ₀ ≤ sinA (V b)) (hout: ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D:NodePosSigma B, D.ValH ε γ₀ ∧ ∀ b, D.val11 b = V b := by
  classical
  obtain ⟨optionA, hcap⟩ := metIff hC V
  let pos:(Σ b, V b) → EuPl := fun a => a.2
  have hPos13: ∀ a:Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have isLeft7: ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have carrier18:Function.Surjective (Sigma.fst:(Σ b, V b) → B) := fun b => ⟨⟨b, _, (hNeA b).choose_spec⟩, rfl⟩
  have hSigmaIff: ∀ (i:Σ b, P b) a, a ∈ htOneVal9 Sigma.fst optionA Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2:EuPl) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exPosL pos (Set.toFinite {a:Σ b, V b | a.1 = b}) (carrier18 b)
  choose x hx using fun i:Σ b, P b => exPosL pos (Set.toFinite (htOneVal9 Sigma.fst optionA Sigma.fst i)) <|
    let ⟨q, hq, hQMem3⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (hSigmaIff _ _).2 ⟨rfl, hQMem3⟩⟩
  have hM:NodePosTopNode Sigma.fst pos optionA Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.adjCl (node := Sigma.fst) (optionA := optionA) (hMap_27 := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst optionA Sigma.fst)
  let D:NodePosSigma B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst optionA Sigma.fst, node := Sigma.fst, pos := pos,
      optionA := optionA, hMap_27 := Sigma.fst, submatEqMul := Pair.submatEqMul, hMap_45 := Pair.liA, normEqCastGt := fun j => pos j.nodeA,
      γ := fun j => j.expBd pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ: ∀ i, D.filterAffMap i = sinA (D.val11 i.1)-sinA (pos '' htOneVal9 Sigma.fst optionA Sigma.fst i) := hM.pairEqBd
  have hptAux: ∀ b, (K b).Subsingleton → sinA (D.val11 b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := hNeA b
    have hsub:(V b:Set EuPl).Subsingleton := hb.anti (hVK b)
    exact (congrArg sinA ((isLeft7 b).trans (hsub.eq_singleton_of_mem hq))).trans (valEqZero55 q)
  have hRangeInclusion: ∀ b p (hp:p ∈ P b), D.NodeH ⟨b, p, hMidE b hp⟩ := fun b p hp => Or.inl <| by
    have:optionA ⟨b, p, hMidE b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨carrier18, hM.hNodeE, Pair.li2, fun i => ?_, fun b hb => hptAux b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.logNonneg5, fun i => ?_, fun t _ b => hM.degNeEval t b, fun i => ?_, ?_,
    fun b => ?_⟩, isLeft7⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.nodeA, j.nodeMem.1.trans (hM.nodeEqLI j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((hSigmaIff _ _).1 j.nodeMem).2 ?_
    exact (show pos j.submatEqMul = pos j.nodeA from heq) ▸ ((hcap _ _).1 j.li2).2
  ·
    have hrestA:sinA (pos '' htOneVal9 Sigma.fst optionA Sigma.fst i) ≤ sinA (K i.1 \ Metric.ball i.2 r) := by
      refine eqEmptyNonnegLe ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((hSigmaIff _ _).1 ha).1 ▸ hPos13 a, ((hSigmaIff _ _).1 ha).2⟩
    have hV:sinA (D.val11 i.1) = sinA (V i.1) := congrArg sinA (isLeft7 i.1)
    linarith [hγ i, hC.completionE i.1 i.2 i.2.2, sin4 i.1]
  ·
    have hrestA:D.sumSm2 i = pos '' htOneVal9 Sigma.fst optionA Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.nodeA, j.nodeMem, rfl⟩
    rw [hrestA, hγ, sub_sub_cancel]
  ·
    have hPos15: ∀ i:Σ b, P b, sinA (pos '' {a | optionA a = some i}) ≤ Real.pi*r := fun i => by
      have h := addBd43 (K := pos '' {a | optionA a = some i}) (K' := {(i.2:EuPl)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [valEqZero55, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => hPos15 i).trans ?_
    simpa using hC.small
  ·
    have hbdAux:Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.NodeH a}) := (Set.toFinite _).isBounded
    by_cases hb:(K b).Subsingleton
    · obtain ⟨a, rfl⟩ := carrier18 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [hptAux _ hb, valNonneg37 hbdAux]⟩
    · obtain ⟨⟨p, hp⟩, hfull⟩ := hC.full b hb
      have h1:sinA (D.val11 b) ≤ sinA (K b) := eqEmptyNonnegLe ((isLeft7 b).subset.trans (hVK b)) (hK b)
      have h2:sinA (P b) ≤ sinA (pos '' {a | a.1 = b ∧ D.NodeH a}) :=
        eqEmptyNonnegLe (fun q hq => ⟨⟨b, q, hMidE b hq⟩, ⟨rfl, hRangeInclusion b q hq⟩, rfl⟩) hbdAux
      exact ⟨⟨_, rfl, hRangeInclusion b p hp⟩, by linarith⟩
end sigma12
/-- 选取γ₀满足D.ValH -/
theorem valVal (K:B → Set EuPl) (hK: ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε:ℝ}
    (hε:0 < ε): ∃ γ₀ > 0, ∀ S:B → Finset EuPl, (∀ b, (S b:Set EuPl) ⊆ K b) →
      ∃ D:NodePosSigma B, D.ValH ε γ₀ ∧ ∀ b, (S b:Set EuPl) ⊆ D.val11 b ∧ D.val11 b ⊆ K b := by
  have hK': ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := TwoPosIsBdd.exHadmissibleBd K hK' hε
  refine ⟨γ₀, hC.hValuePos_13, fun S hS => ?_⟩
  choose V hNeA hSV hMidE hVK sin4 hout using hC.subLeMet hK' S hS
  obtain ⟨D, hD, isLeft7⟩ := jLeRk hC hε (fun b => (hK b).2.1.isBounded) V hNeA hMidE hVK sin4 hout
  exact ⟨D, hD, fun b => isLeft7 b ▸ ⟨coe_subset.2 (hSV b), hVK b⟩⟩
end APF.FlatR
end
end

/- P.M95927 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]
/-- SignVal含FrameH及Dc -/
structure SignVal (D:NodePosSigma B) (Z W:Type):Type 1 where
  FrameH:Type
  TrdegOverCondition:Type
  Dc:D.J → Type
  [frame8:Fintype FrameH]
  [frame6:DecidableEq FrameH]
  [frameH7:Nonempty FrameH]
  [reducible4:Fintype TrdegOverCondition]
  [reducibleA:DecidableEq TrdegOverCondition]
  [reducible5:Nonempty TrdegOverCondition]
  [reducible3: ∀ j, Fintype (Dc j)]
  [reducible2: ∀ j, Nonempty (Dc j)]
  u:B → FrameH → Z → W
  θ:B → FrameH → Z → ℚ
  η: ∀ j, FrameH → Dc j → TrdegOverCondition → ℚ
/-- 实现projectionType72实例 -/
instance gi799x28x0:projectionType72 @SignVal.frame8 := @SignVal.frame8
/-- 实现projectionType72实例 -/
instance gi799x28x1:projectionType72 @SignVal.frame6 := @SignVal.frame6
/-- 实现projectionType72实例 -/
instance gi799x28x2:projectionType72 @SignVal.frameH7 := @SignVal.frameH7
/-- 实现projectionType72实例 -/
instance gi799x28x3:projectionType72 @SignVal.reducible4 := @SignVal.reducible4
/-- 实现projectionType72实例 -/
instance gi799x28x4:projectionType72 @SignVal.reducibleA := @SignVal.reducibleA
/-- 实现projectionType72实例 -/
instance gi799x28x5:projectionType72 @SignVal.reducible5 := @SignVal.reducible5
/-- 实现projectionType72实例 -/
instance gi799x28x6:projectionType72 @SignVal.reducible3 := @SignVal.reducible3
/-- 实现projectionType72实例 -/
instance gi799x29x0:projectionType72 @SignVal.reducible2 := @SignVal.reducible2
namespace SignVal
variable {D:NodePosSigma B} (t:SignVal D Z W)
/-- 对各项的对数加权求和 -/
def sumSmallGt (b:B):ℝ := Real.log (Fintype.card t.FrameH)*sinA (D.val11 b) +
  Real.log (Fintype.card t.TrdegOverCondition) * ∑ j with D.nodeDist j = b, D.lengthA j
/-- 由setoidMem构造setoidMem3 -/
abbrev setoidMem3:D.A ⊕ D.J ⊕ D.J → Type := setoidMem (fun _ => t.FrameH) (setoidMem t.Dc fun _ => t.TrdegOverCondition)
/-- 用求和定义recA -/
def recA (T:FamA B Z W V X) (x: ∀ p, setoidMem X t.setoidMem3 p):ℚ :=
  ∑ l:B → t.FrameH, if ∀ a, D.optionA a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.nodeDist j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.fderivEqMul (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0
/-- 对各项的对数加权求和 -/
def evalNeTop (i:D.C):ℝ := Real.log (Fintype.card t.FrameH)*D.filterAffMap i +
  ∑ j with D.hMap_45 j = i, D.lengthA j*(Real.log (Fintype.card t.TrdegOverCondition)-Real.log (Fintype.card (t.Dc j)))
end SignVal
/-- 分支取y和elim -/
def NodePosSigma.elimPos2 (D:NodePosSigma B) (y:V → EuPl):V ⊕ D.A ⊕ D.J ⊕ D.J → EuPl :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatEqMul j)) D.normEqCastGt))
end APF.FlatR
end
end

/- P.M25584 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type}
/-- 取Q为D.A ⊕ D.J ⊕ D.J -/
abbrev Q (D:NodePosSigma B):Type := D.A ⊕ D.J ⊕ D.J
/-- 分支取node和elim -/
def mulEqZero (D:NodePosSigma B):Q D → B := Sum.elim D.node (Sum.elim D.nodeDist D.nodeDist)
/-- 分支取optionA和elim -/
def elim24 (D:NodePosSigma B):Q D → Option D.C := Sum.elim D.optionA (Sum.elim (fun j => some (D.hMap_45 j)) fun _ => none)
variable {D:NodePosSigma B}
/-- 要求存在i使elim24 D q=some i -/
def Elim4 (H:Finset D.C) (q:Q D):Prop := ∃ i ∈ H, elim24 D q = some i
/-- 验证素数泛函的Elim4 -/
def ValConj (H:Finset D.C) (q:Q D):Prop := Elim4 H q ∨ (q.isLeft ∧ D.pt (mulEqZero D q) = true)
/-- 素数泛函中有¬Elim4 ∅ q -/
theorem notElim (q:Q D): ¬Elim4 ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h
/-- 化简证Elim4的等价判据 -/
theorem elimIffElim2 {H:Finset D.C} {i:D.C} {q:Q D} :
    Elim4 (insert i H) q ↔ elim24 D q = some i ∨ Elim4 H q := by simp [Elim4]
/-- 用elim24 D q=some i刻画Elim4 -/
theorem elimIffElim {i:D.C} {q:Q D}:Elim4 {i} q ↔ elim24 D q = some i := by simp [Elim4]
/-- 素数泛函中有¬Elim4 H q -/
theorem notElim2 {H:Finset D.C} {i:D.C} (hi:i ∉ H) {q:Q D} (hq:elim24 D q = some i) :
    ¬Elim4 H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)
section good
variable [Fintype B] [DecidableEq B] {ε γ₀:ℝ} (hD:D.ValH ε γ₀)
include hD
omit [Fintype B] in
/-- 把D.nodeDist化为D.hMap_27 -/
theorem nodeDistE (j:D.J):D.nodeDist j = D.hMap_27 (D.hMap_45 j) := hD.hNodeE _ _ (hD.hOptionE j)
omit [Fintype B] in
/-- 把mulEqZero化为D.hMap_27 -/
theorem elim59 {i:D.C}: ∀ {q:Q D}, elim24 D q = some i → mulEqZero D q = D.hMap_27 i
  | .inl a, h => hD.hNodeE a i h
  | .inr (.inl j), h => (nodeDistE hD j).trans (congrArg D.hMap_27 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h
omit [Fintype B] in
/-- 改写得¬ValConj H q -/
theorem notFalseNeTrue {H:Finset D.C} {i:D.C} (hi:i ∉ H) {q:Q D} (hq:elim24 D q = some i) :
    ¬ValConj H q := by
  rintro (h | ⟨-, h⟩)
  · exact notElim2 hi hq h
  · rw [elim59 hD hq, hD.hFalseE] at h
    exact Bool.false_ne_true h
end good
variable (t:SignVal D Z W)
/-- 给出素数泛函条件 -/
abbrev ContDifferentiable:Type := (B → t.FrameH) × (D.J → t.TrdegOverCondition)
/-- 给出素数泛函条件 -/
abbrev PriorityLeEqTrueClass:Type := t.FrameH × t.TrdegOverCondition
/-- 定义PostCarrier -/
abbrev PostCarrier:Type := ∀ j, t.Dc j
/-- 逐分支定义loc2 -/
def loc2:Q D → ContDifferentiable t → PriorityLeEqTrueClass t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.nodeDist j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)
/-- 逐分支定义post -/
def post:Q D → PriorityLeEqTrueClass t → PostCarrier t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1
open Classical in
/-- 按条件分段定义evalEqUniv -/
def evalEqUniv (a:Prop) (q:Q D) (k x:PriorityLeEqTrueClass t) (o:PostCarrier t):ℚ := if a then post t q k o else adjTop (x = k)
/-- 将evalEqUniv值化为post t q k o -/
theorem postE {a:Prop} (h:a) (q:Q D) (k x:PriorityLeEqTrueClass t) (o:PostCarrier t):evalEqUniv t a q k x o = post t q k o :=
  ite_eq_left h
/-- 将evalEqUniv值化为adjTop (x=k) -/
theorem iteEqRightEq {a:Prop} (h: ¬a) (q:Q D) (k x:PriorityLeEqTrueClass t) (o:PostCarrier t):evalEqUniv t a q k x o = adjTop (x = k) :=
  ite_eq_right h
/-- 用积定义cardLeN -/
def cardLeN (a:Prop) (q:Q D) (ι₀:Z₀) (k x:Z₀ → PriorityLeEqTrueClass t) (o:PostCarrier t):ℚ :=
  evalEqUniv t a q (k ι₀) (x ι₀) o*adjTop (∀ ι, ι ≠ ι₀ → x ι = k ι)
/-- 将cardLeN值化为adjTop (x=k) -/
theorem exactsEq {a:Prop} (h: ¬a) (q:Q D) (ι₀:Z₀) (k x:Z₀ → PriorityLeEqTrueClass t) (o:PostCarrier t) :
    cardLeN t a q ι₀ k x o = adjTop (x = k) := by
  rw [cardLeN, iteEqRightEq t h, ← smEqMul]
  refine propextExactsEq ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι:ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]
/-- 按左右分支定义elimElim -/
def elimElim (V:Type) (H:Finset D.C):V ⊕ Q D → ContDifferentiable t → PriorityLeEqTrueClass t × PostCarrier t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => evalEqUniv t (Elim4 H q) q (loc2 t q e) x.1 x.2
/-- 由mvDvdDiagonal构造evalE2 -/
def evalE2 [Fintype B] [DecidableEq B] (V:Type) [Fintype V] (H:Finset D.C):(V ⊕ Q D → PriorityLeEqTrueClass t × PostCarrier t) → ℚ :=
  mvDvdDiagonal (fun _ => 1) (elimElim t V H)
section swap
variable [DecidableEq Z₀] (c:B → Option Z₀)
/-- 给出finsuppCongr的取值规则 -/
def finsuppCongr (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)):ContDifferentiable t × (Z₀ → ContDifferentiable t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.nodeDist j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.nodeDist j) = some ι then e.1.2 j else (e.2 ι).2 j))
/-- 逐点，将finsuppCongr值化为e -/
theorem eE17 (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)):finsuppCongr t c (finsuppCongr t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h:c b <;> simp [finsuppCongr, h]
  · cases h:c (D.nodeDist j) <;> simp [finsuppCongr, h]
  · by_cases h:c b = some ι <;> simp [finsuppCongr, h]
  · by_cases h:c (D.nodeDist j) = some ι <;> simp [finsuppCongr, h]
/-- 分情形，把loc2化为elim -/
theorem locEqElim (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)) (q:Q D) :
    loc2 t q (finsuppCongr t c e).1 = (c (mulEqZero D q)).elim (loc2 t q e.1) fun ι => loc2 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h:c (D.node a) <;> simp [loc2, finsuppCongr, mulEqZero, h]
  · cases h:c (D.nodeDist j) <;> simp [loc2, finsuppCongr, mulEqZero, h]
  · cases h:c (D.nodeDist j) <;> simp [loc2, finsuppCongr, mulEqZero, h]
/-- 分情形求loc2的值 -/
theorem loc25 (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)) (q:Q D) (ι:Z₀) :
    loc2 t q ((finsuppCongr t c e).2 ι) = if c (mulEqZero D q) = some ι then loc2 t q e.1 else loc2 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h:c (D.node a) = some ι <;> simp [loc2, finsuppCongr, mulEqZero, h]
  · by_cases h:c (D.nodeDist j) = some ι <;> simp [loc2, finsuppCongr, mulEqZero, h]
  · by_cases h:c (D.nodeDist j) = some ι <;> simp [loc2, finsuppCongr, mulEqZero, h]
/-- 核对ι'与Function.update相等 -/
theorem locEqUpdate (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)) (q:Q D) {ι:Z₀} (h:c (mulEqZero D q) = some ι) :
    (fun ι' => loc2 t q ((finsuppCongr t c e).2 ι')) =
      Function.update (fun ι' => loc2 t q (e.2 ι')) ι (loc2 t q e.1) := by
  funext ι'
  rw [loc25, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]
/-- 逐点证核对函数与ι'相等 -/
theorem loc16 (e:ContDifferentiable t × (Z₀ → ContDifferentiable t)) (q:Q D) (h:c (mulEqZero D q) = none) :
    (fun ι' => loc2 t q ((finsuppCongr t c e).2 ι')) = fun ι' => loc2 t q (e.2 ι') := by
  funext ι'
  rw [loc25, h, ite_eq_right (by simp)]
/-- 由h和h构造toFunInvFun5 -/
def toFunInvFun5 {G:Type} (c:G → B → Option Z₀) :
    (G × (Z₀ → ContDifferentiable t)) × ContDifferentiable t ≃ ContDifferentiable t × G × (Z₀ → ContDifferentiable t) where
  toFun h := ((finsuppCongr t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (finsuppCongr t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (finsuppCongr t (c h.2.1) (h.1, h.2.2)).2), (finsuppCongr t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, eE17]
  right_inv h := by simp only [Prod.mk.eta, eE17]
/-- 将adjTop化为积 -/
theorem update3 (x k:Z₀ → PriorityLeEqTrueClass t) (ι:Z₀) (y:PriorityLeEqTrueClass t) :
    adjTop (Function.update x ι y = k) = adjTop (y = k ι)*adjTop (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← smEqMul, Function.update_eq_iff]
/-- 比较adjTop第1个输入 -/
theorem updateA5 (x k:Z₀ → PriorityLeEqTrueClass t) (ι:Z₀) (y l:PriorityLeEqTrueClass t) :
    adjTop (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      adjTop (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  propextExactsEq (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])
/-- 将adjTop化为积 -/
theorem update7 (x k:Z₀ → PriorityLeEqTrueClass t) (ι:Z₀) (y l:PriorityLeEqTrueClass t) :
    adjTop (Function.update x ι y = Function.update k ι l) = adjTop (y = l)*adjTop (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [update3, Function.update_self]
  exact congrArg _ (propextExactsEq (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))
/-- 由cardLeN推得updateEqMul -/
theorem updateEqMul (a:Prop) (q:Q D) {ι₀ ι:Z₀} (h:ι₀ ≠ ι) (k x:Z₀ → PriorityLeEqTrueClass t) (y l:PriorityLeEqTrueClass t) (o:PostCarrier t) :
    adjTop (x ι = k ι)*cardLeN t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      cardLeN t a q ι₀ k x o*adjTop (y = l) := by
  rw [cardLeN, cardLeN, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← smEqMul,
    ← smEqMul]
  congr 1
  refine propextExactsEq ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e:ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e:ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']
end swap
variable (X X₀ Z₀ W₀) in
/-- 定义PostCarrier2 -/
abbrev PostCarrier2:Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → ContDifferentiable t)
variable (Z₀ W₀) in
/-- 定义smAux -/
abbrev smAux:Type := (Z₀ × W₀) × (Z₀ → PriorityLeEqTrueClass t) × PostCarrier t
/-- 用积定义gen -/
def gen (hz a:Prop) (q:Q D) (ι₀:Z₀) (w:W₀) (k:Z₀ → PriorityLeEqTrueClass t) (x:smAux Z₀ W₀ t):ℚ :=
  adjTop (q.isLeft → x.1.2 = w)*adjTop (hz → x.1.1 = ι₀)*cardLeN t a q ι₀ k x.2.1 x.2.2
/-- 逐分支定义sm167 -/
def sm167 (hz a:Q D → Prop) (ι₀:Q D → (B → Z₀) → Z₀) :
    ∀ p, PostCarrier2 Z₀ W₀ X X₀ t → setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjTop (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (mulEqZero D q)) (fun ι => loc2 t q (h.2 ι)) x
variable [Fintype B] [DecidableEq B] [Fintype Z]
/-- 由T.fderivEqMul构造postA -/
def postA (T:FamA B Z W V X) (l:B → t.FrameH):(∀ v, X v) → ℚ :=
  T.fderivEqMul (fun b => t.u b (l b)) fun b => t.θ b (l b)
variable (T:FamA B Z W V X) (T₀:FamA B Z₀ W₀ V X₀)
/-- 用积定义wt -/
def wt (s:B → Finset Z₀) (h:PostCarrier2 Z₀ W₀ X X₀ t):ℚ :=
  adjTop (∀ b, h.1.2.1 b ∈ s b)*(T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postA t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]
/-- 由mvDvdDiagonal构造sm149 -/
def sm149 (s:B → Finset Z₀) (H:Finset D.C) :
    (∀ p, setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p) → ℚ :=
  mvDvdDiagonal (wt t T T₀ s) (sm167 t (ValConj H) (Elim4 H) fun q z => z (mulEqZero D q))
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M40673 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B V:Type} {D:NodePosSigma B}
/-- 分支取pos和elim -/
def xE24 (D:NodePosSigma B):Q D → EuPl := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatEqMul j)) D.normEqCastGt)
open Classical in
/-- 用条件集定义inr4 -/
def inr4 (V:Type) [Fintype V] (r:Q D → Prop):Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}
variable [Fintype V] {r r':Q D → Prop}
/-- 化简证Sum.inl不属于inr4 V r -/
@[simp] theorem inlNotInr (v:V):(Sum.inl v:V ⊕ Q D) ∉ inr4 V r := by simp [inr4]
/-- 化简证属于inr4 V r的判据 -/
@[simp] theorem inrIff {q:Q D}:(Sum.inr q:V ⊕ Q D) ∈ inr4 V r ↔ r q := by simp [inr4]
/-- 反证得inr4 V r⊆inr4 V r' -/
theorem inrInc (h: ∀ q, r q → r' q):inr4 V r ⊆ inr4 V r' := by
  rintro (v | q) hp
  · exact absurd hp (inlNotInr v)
  · exact inrIff.2 (h q (inrIff.1 hp))
/-- 反证，把D.elimPos2化为xE24 -/
theorem inrEqX (y:V → EuPl):D.elimPos2 y '' (inr4 V r:Finset _) = xE24 D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inlNotInr v)
    · exact ⟨q, inrIff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inrIff.2 hq, rfl⟩
/-- 素数泛函中Bornology有界 -/
theorem bornologyIsBdd (r:Q D → Prop):Bornology.IsBounded (xE24 D '' {q | r q}) := (Set.toFinite _).isBounded
/-- 素数泛函中Bornology有界 -/
theorem bornologyIsBdd2 (b:B):Bornology.IsBounded (D.val11 b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded
/-- 将xE24值化为D.val11 b -/
theorem xIdP (b:B):xE24 D '' {q | q.isLeft ∧ mulEqZero D q = b} = D.val11 b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩
/-- 将sinA值化为D.lengthA j -/
theorem xId2 (j:D.J):sinA (xE24 D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.lengthA j := by
  rw [NodePosSigma.lengthA, ← vleftEqDist, vleftEqRange]
  congr 1
  rw [show {q:Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl
/-- 改写证sinA为零 -/
theorem xIdEqZero (q₀:Q D):sinA (xE24 D '' {q | q = q₀}) = 0 := by
  rw [show {q:Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, valEqZero55]
/-- 比较sinA第1参数的影响 -/
theorem xLePos [Fintype B] [DecidableEq B] {ε γ₀:ℝ} (hD:D.ValH ε γ₀) (i:D.C) :
    sinA (xE24 D '' {q | elim24 D q = some i}) ≤ sinA (D.pos '' {a | D.optionA a = some i}) := by
  refine eqEmptyNonnegLe ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.submatEqMul j, (hD.hOptionE j).trans hq, rfl⟩
  · exact nomatch hq
/-- 比较sinA第1参数的影响 -/
theorem xBd [Fintype B] [DecidableEq B] {ε γ₀:ℝ} (hD:D.ValH ε γ₀) {b:B} (h: ∀ q, r q → mulEqZero D q = b) :
    sinA (xE24 D '' {q | r q}) ≤ sinA (D.val11 b) := by
  rw [← convexHullE (bornologyIsBdd2 b)]
  refine eqEmptyNonnegLe ?_ (isBounded_convexHull.2 (bornologyIsBdd2 b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.submatEqMul j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.rMem j
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M38355 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V:Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D:NodePosSigma B}
  (t:SignVal D Z W)
/-- 环化简，把和式化为对数和 -/
theorem sumEqLog3: ∑ b, t.sumSmallGt b = ∑ b, sinA (D.val11 b)*Real.log (Fintype.card t.FrameH) +
    ∑ j, D.lengthA j*Real.log (Fintype.card t.TrdegOverCondition) := by
  simp only [SignVal.sumSmallGt, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring
/-- 用loc11推出RatTens -/
theorem inlGtE :
    RatTens (tensKron (inlGt (fun _:B => t.FrameH) fun b => inr4 V fun q:Q D => q.isLeft ∧ mulEqZero D q = b)
      (inlGt (fun _:D.J => t.TrdegOverCondition) fun j => inr4 V fun q:Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (evalE2 t V ∅) := by
  rw [inlGt, inlGt, mul84]
  refine mulSumComm (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.loc11 (fun _ => Classical.arbitrary _) fun h _ x => by simp [elimElim, Dist5]
  have hf: ∀ (h:ContDifferentiable t) (k:PriorityLeEqTrueClass t), elimElim t V ∅ (.inr q) h (k, Classical.arbitrary _) = adjTop (k = loc2 t q h) :=
    fun h k => iteEqRightEq t (notElim q) ..
  rcases q with a | j | j
  · exact Loc.loc2 (loc2 t (.inl a)) _ (fun x k => adjTop (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [loc2, mulEqZero, Dist5]
  · exact Loc.loc2 (loc2 t (.inr (.inl j))) _ (fun x k => adjTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [loc2, Dist5]
  · exact Loc.loc2 (loc2 t (.inr (.inr j))) _ (fun x k => adjTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [loc2, Dist5]
/-- 素数泛函中evalE2非零 -/
theorem evalIdNeZero2:evalE2 t V ∅ ≠ 0 :=
  (inlGtE t).lamNeZero (valNeZero9 (inlGtNeZero _ _) (inlGtNeZero _ _))
/-- 用F.val控制和式 -/
theorem sumLePoly (F:Flat) (y:V → EuPl) :
    ∑ b, t.sumSmallGt b ≤ F.val (labT (evalE2 t V ∅) (D.elimPos2 y)) := by
  have h := F.rkBd (inlGtE t) (D.elimPos2 y)
  rw [F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polyEqLog, polyEqLog] at h
  simpa only [inrEqX, xIdP, xId2, sumEqLog3] using h
/-- 给出素数泛函条件 -/
def DifferentiableIcc (H:Finset D.C):Q D → Prop
  | .inr (.inr j) => D.hMap_45 j ∈ H
  | q => ¬Elim4 H q
/-- 逐分支定义inlInr76 -/
def inlInr76 (H:Finset D.C):V ⊕ Q D → ContDifferentiable t × PostCarrier t → PriorityLeEqTrueClass t × PostCarrier t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => evalEqUniv t (Elim4 H (.inl a)) (.inl a) (loc2 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    adjTop (x.2 j = h.2 j)*if D.hMap_45 j ∈ H then 1 else adjTop (x.1 = loc2 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => adjTop (x.1 = loc2 t (.inr (.inr j)) h.1) *
    if D.hMap_45 j ∈ H then t.η j (h.1.1 (D.nodeDist j)) (h.2 j) (h.1.2 j) else 1
omit [Fintype B] [DecidableEq B] in
/-- 用D.hMap_45刻画Elim4 -/
theorem elimIff {H:Finset D.C} {j:D.J}:Elim4 H (.inr (.inl j)) ↔ D.hMap_45 j ∈ H := by simp [Elim4, elim24]
omit [Fintype B] [DecidableEq B] in
/-- 化简得¬Elim4 H (.inr (.inr j)) -/
theorem notInr {H:Finset D.C} {j:D.J}: ¬Elim4 H (.inr (.inr j)) := by simp [Elim4, elim24]
omit [DecidableEq V] in
/-- 逐项，把evalE2化为mvDvdDiagonal -/
theorem matEqAdd12 (H:Finset D.C):evalE2 t V H = mvDvdDiagonal (fun _ => 1) (inlInr76 t H) := by
  funext x
  simp only [evalE2, mvDvdDiagonal, one_mul, Fintype.sum_prod_type (α₁ := ContDifferentiable t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, elimElim, inlInr76, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [iteEqRightEq t notInr]
    by_cases hj:D.hMap_45 j ∈ H
    · simp [postE t (elimIff.2 hj), hj, post, loc2, mul_comm]
    · simp [iteEqRightEq t (mt elimIff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [inlInr76, valEqZero9 hj.symm])
/-- 构造RatTens所需见证 -/
theorem evalIdEqInr (H:Finset D.C) :
    RatTens (evalE2 t V H) (tensKron (tensKron (inlGt (fun _:B => t.FrameH) fun b => inr4 V fun q:Q D => DifferentiableIcc H q ∧ mulEqZero D q = b)
      (inlGt (fun _:D.J => t.TrdegOverCondition) fun j => inr4 V fun q:Q D =>
        q = .inr (.inr j) ∨ (D.hMap_45 j ∉ H ∧ q = .inr (.inl j))))
      (inlGt t.Dc fun j => inr4 V fun q:Q D => q = .inr (.inl j) ∨ (D.hMap_45 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [matEqAdd12, inlGt, inlGt, inlGt, mul84, mul84]
  refine mulSumComm (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.loc19 (equivGtL (equivGtL (equivDist _ p) (equivDist _ p))
    (equivDist _ p)) id (inlInr76 t H p) ?_ (fun h _ y => by rw [smEqMul, smEqMul]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha:Elim4 H (.inl a)
    · simp [inlInr76, postE t ha, post]
    · simp [inlInr76, loc2, hl (D.node a) (inrIff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj:D.hMap_45 j ∈ H
    · simp [inlInr76, hj, hcj]
    · simp [inlInr76, loc2, hj, hcj, hm j (by simp [hj]), hl (D.nodeDist j) (inrIff.2 ⟨mt elimIff.1 hj, rfl⟩)]
  · have hmjAux := hm j (by simp)
    by_cases hj:D.hMap_45 j ∈ H
    · simp [inlInr76, loc2, hj, hmjAux, hc j (by simp [hj]), hl (D.nodeDist j) (inrIff.2 ⟨hj, rfl⟩)]
    · simp [inlInr76, loc2, hj, hmjAux]
/-- 分类时用对数和控制F.val -/
theorem polyLeLog8 (F:Flat) (y:V → EuPl) (H:Finset D.C) :
    F.val (labT (evalE2 t V H) (D.elimPos2 y)) ≤
      ∑ b, sinA (xE24 D '' {q | DifferentiableIcc H q ∧ mulEqZero D q = b})*Real.log (Fintype.card t.FrameH) +
        ∑ j, D.lengthA j*Real.log (Fintype.card t.TrdegOverCondition) - ∑ j with D.hMap_45 j ∈ H,
          D.lengthA j*(Real.log (Fintype.card t.TrdegOverCondition)-Real.log (Fintype.card (t.Dc j))) := by
  refine (F.rkBd (evalIdEqInr t H) _).trans ?_
  rw [F.mul _ _ _ (valNeZero9 (inlGtNeZero _ _) (inlGtNeZero _ _)) (inlGtNeZero _ _),
    F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polyEqLog, polyEqLog, polyEqLog, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [inrEqX]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj:D.hMap_45 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, xIdEqZero, xId2, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, xIdEqZero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      xId2, ite_false]
    ring
variable {ε γ₀:ℝ} (hD:D.ValH ε γ₀)
include hD
/-- 用和式控制F.val -/
theorem polyLeSum (F:Flat) (y:V → EuPl) :
    F.val (labT (evalE2 t V ∅) (D.elimPos2 y)) ≤ ∑ b, t.sumSmallGt b := by
  refine (polyLeLog8 t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sumEqLog3]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (xBd hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl
omit [Fintype B] in
/-- 用差控制sinA -/
theorem subBd44 (i:D.C) :
    sinA (xE24 D '' {q | DifferentiableIcc {i} q ∧ mulEqZero D q = D.hMap_27 i}) ≤ sinA (D.val11 (D.hMap_27 i))-D.filterAffMap i := by
  refine le_trans (eqEmptyNonnegLe ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (elimIffElim.2 h)⟩, rfl⟩
  · exact .inl ⟨D.submatEqMul j, ⟨hq.2, fun h => hq.1 (elimIffElim.2 ((hD.hOptionE j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩
/-- 用和式控制F.val -/
theorem polyLeSum2 (F:Flat) (y:V → EuPl) (i:D.C) :
    F.val (labT (evalE2 t V {i}) (D.elimPos2 y)) ≤ ∑ b, t.sumSmallGt b-t.evalNeTop i := by
  refine (polyLeLog8 t F y {i}).trans ?_
  have h: ∑ b, sinA (xE24 D '' {q | DifferentiableIcc {i} q ∧ mulEqZero D q = b}) ≤ ∑ b, sinA (D.val11 b)-D.filterAffMap i := by
    rw [← add_sum_erase _ _ (mem_univ (D.hMap_27 i)), ← add_sum_erase _ _ (mem_univ (D.hMap_27 i))]
    have := sum_le_sum (s := univ.erase (D.hMap_27 i)) fun b _ =>
      xBd (r := fun q => DifferentiableIcc {i} q ∧ mulEqZero D q = b) hD fun _ h => h.2
    linarith [subBd44 hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.FrameH))
  simp only [mem_singleton, sumEqLog3, SignVal.evalNeTop, ← sum_mul]
  linarith
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M03916 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D:NodePosSigma B} (t:SignVal D Z W) (T:FamA B Z W V X) (T₀:FamA B Z₀ W₀ V X₀) (s:B → Finset Z₀)
variable (Z₀ W₀) in
/-- 由W₀构造Lst -/
abbrev Lst:Type := W₀ × (Z₀ → t.FrameH) × Option Z₀
/-- 按条件分段定义isLeft3 -/
def isLeft3 (D:NodePosSigma B) (b:B) (ι:Z₀):Option Z₀ := if D.pt b = true then some ι else none
variable (Z₀ W₀) in
/-- 由univ构造sumLePow3 -/
def sumLePow3 (b:B):Finset (Lst Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}
/-- 用积定义polyMvP10 -/
def polyMvP10:(∀ p, setoidMem (fun v => X v × X₀ v) (fun _:D.A => Lst Z₀ W₀ t) p) → ℚ :=
  ((T.kronMapEqTr T₀).famSetoidMem D.node (sumLePow3 Z₀ W₀ t)).fderivEqMul (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1*adjTop (z.1.2 ∈ s b)*adjTop (z.2.2.2 = isLeft3 D b z.1.2)
variable (X X₀ Z₀ W₀) in
/-- 定义IsLeftCarrier -/
abbrev IsLeftCarrier:Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameH)
/-- 由h.1.2.2构造szZMod -/
def szZMod (h:IsLeftCarrier Z₀ W₀ X X₀ t) (b:B):Lst Z₀ W₀ t := (h.1.2.2 b, h.2 b, isLeft3 D b (h.1.2.1 b))
/-- 用积定义isLeft4 -/
def isLeft4 (h:IsLeftCarrier Z₀ W₀ X X₀ t):ℚ :=
  adjTop (∀ b, h.1.2.1 b ∈ s b)*(T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postA t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)
/-- 逐分支定义lst3 -/
def lst3: ∀ p, IsLeftCarrier Z₀ W₀ X X₀ t → setoidMem (fun v => X v × X₀ v) (fun _:Q D => Lst Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjTop (x = h.1.1 v)
  | .inr q, h, x => adjTop (q.isLeft → x = szZMod t h (mulEqZero D q))
/-- 逐分支定义inl41 -/
def inl41 {Y:V → Type} {M:Type}: ∀ p:V ⊕ D.A,
    setoidMem Y (fun _:Q D => M) (Sum.map id Sum.inl p) → setoidMem Y (fun _:D.A => M) p
  | .inl _, x => x
  | .inr _, x => x
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- 将T.famSetoidMem化为积 -/
theorem nodeEqInr {A M:Type} (node:A → B) (DenAct:B → Finset M) (z:B → Z × M) (w:B → W)
    (x: ∀ p, setoidMem X (fun _:A => M) p):T.famSetoidMem node DenAct z w x =
      adjTop ((∀ b, (z b).2 ∈ DenAct b) ∧ ∀ a, x (.inr a) = (z (node a)).2)*T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [FamA.famSetoidMem, adjTop, ite_mul, one_mul, zero_mul]
  congr
/-- 把mvDvdDiagonal化为polyMvP10 -/
theorem lstEqInl (x: ∀ p, setoidMem (fun v => X v × X₀ v) (fun _:Q D => Lst Z₀ W₀ t) p) :
    mvDvdDiagonal (isLeft4 t T T₀ s) (lst3 t) x = polyMvP10 t T T₀ s fun p => inl41 p (x (Sum.map id Sum.inl p)) := by
  let e:((B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameH) × (B → Z) → B → (Z × Z₀) × Lst Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, isLeft3 D b (k.1.1 b))
  have he:Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [polyMvP10, FamA.fderivEqMul, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [mvDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun inrEqPow _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem: ∀ b, (inrEqPow.2 b, l b, isLeft3 D b (inrEqPow.1 b)) ∈ sumLePow3 Z₀ W₀ t b := fun b => by
        by_cases hb:D.pt b = true <;> simp [sumLePow3, isLeft3, hb]
      simp only [isLeft4, postA, FamA.fderivEqMul, Fintype.prod_sum_type, lst3, prodId, e, nodeEqInr, FamA.kronMapEqTr, tensKron,
        inl41, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key:(∀ q:Q D, q.isLeft → x (.inr q) = szZMod t ((fun v => x (.inl v), inrEqPow), l) (mulEqZero D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [propextExactsEq key]
      simp only [szZMod, mulEqZero, Sum.elim_inl, implies_true, one4]
      ring
    · obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (valEqZero9 hvAux.symm))
  · have: ∃ b, (z b).2.2.2 ≠ isLeft3 D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [valEqZero9 hb, mul_zero])) _
omit [Fintype B] [DecidableEq B] [Fintype Z] in
/-- 用基数控制对数 -/
theorem logBd401 {b:B} (hb: ¬D.pt b = true):Real.log (sumLePow3 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀)+Fintype.card Z₀*Real.log (Fintype.card t.FrameH) := by
  have hl:0 ≤ Fintype.card Z₀*Real.log (Fintype.card t.FrameH) := by
    have := Real.log_natCast_nonneg (Fintype.card t.FrameH)
    positivity
  simp only [sumLePow3, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
/-- 逐分支定义inlInr78 -/
def inlInr78 {Y:V → Type} {M:Type}: ∀ p:V ⊕ Q D, setoidMem Y (fun _:Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x
/-- 用积定义lstInlInr -/
def lstInlInr (p:V ⊕ Q D) (h:IsLeftCarrier Z₀ W₀ X X₀ t)
    (x:setoidMem (fun v => X v × X₀ v) (fun _:Q D => Lst Z₀ W₀ t) p):ℚ :=
  lst3 t p h x*adjTop (∀ b, p ∈ inr4 V (fun q => mulEqZero D q = b) → inlInr78 p x = some (szZMod t h b))
/-- 由inlGt构造mvPLeCard -/
def mvPLeCard (Z₀ V:Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V]:(V ⊕ Q D → D.J → Z₀ → t.TrdegOverCondition) → ℚ :=
  inlGt (fun _:D.J => Z₀ → t.TrdegOverCondition) fun j => inr4 V fun q:Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)
/-- 由h和h构造valGt -/
def valGt:PostCarrier2 Z₀ W₀ X X₀ t ≃ IsLeftCarrier Z₀ W₀ X X₀ t × (D.J → Z₀ → t.TrdegOverCondition) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl
/-- 用loc11推出RatTens -/
theorem inlGtOne:RatTens (sm149 t T T₀ s ∅) (tensKron (mvDvdDiagonal (isLeft4 t T T₀ s) (lstInlInr t)) (mvPLeCard t Z₀ V)) := by
  rw [sm149, mvPLeCard, inlGt, mul84]
  refine mulSumComm (valGt t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [sm167, lstInlInr, lst3, Dist5, valGt]
  refine Loc.loc19 (equivGtL eq_equivalence (equivDist
      (fun j => inr4 V fun q:Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (szZMod t (valGt t h).1 (mulEqZero D q), (valGt t h).2))
    (fun (y:Lst Z₀ W₀ t × (D.J → Z₀ → t.TrdegOverCondition)) (x:smAux Z₀ W₀ t) => adjTop (q.isLeft → x.1.2 = y.1.1) *
      adjTop (ValConj ∅ q → some x.1.1 = y.1.2.2) *
        adjTop (x.2.1 = fun ι => loc2 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [loc2, show m j = m' j from hm j (by simp)]
    · simp only [loc2, show m j = m' j from hm j (by simp)]
  · rw [smEqMul, lstInlInr, lst3, ← smEqMul]
    congr 1
    refine propextExactsEq ⟨fun k => Option.some.inj (k.2 _ (inrIff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inrIff.1 hb ▸ congrArg some k
  · simp only [sm167, gen, exactsEq t (notElim q)]
    congr 2
    · refine propextExactsEq (forall_congr' fun hq => ?_)
      have hptAux:D.pt (mulEqZero D q) = true := (hq.resolve_left (notElim q)).2
      simp [szZMod, isLeft3, valGt, hptAux]
    · rcases q with a | j | j <;> rfl
variable {ε γ₀ Φ:ℝ} (hD:D.ValH ε γ₀) (F:Flat) (y:V → EuPl)
include hD
omit [Fintype B] [DecidableEq V] in
/-- 按定义证明isLeftE -/
theorem isLeftE (b:B):(inr4 V fun q:Q D => q.isLeft ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.gEqInl b
  ⟨.inr (.inl a), inrIff.2 ⟨rfl, ha⟩⟩
/-- 反证时用基数控制F.val -/
theorem emptyLeLog [Fintype W] (hΦ:NodePoly F.toTensVal (T.kronMapEqTr T₀) y D.node D.pos Φ fun b => sinA (D.val11 b))
    (h0:sm149 t T T₀ s ∅ ≠ 0):F.val (labT (sm149 t T T₀ s ∅) (D.elimPos2 y)) ≤
      Φ+(∑ b, sinA (D.val11 b))*Real.log (Fintype.card W₀)+Fintype.card Z₀ * ∑ b, t.sumSmallGt b := by
  have hsub: ∀ b, (inr4 V fun q:Q D => q.isLeft ∧ mulEqZero D q = b) ⊆ inr4 V fun q => mulEqZero D q = b :=
    fun b => inrInc fun _ h => h.2
  have flagA: ∀ b, ∀ u ∈ inr4 V fun q:Q D => q.isLeft ∧ mulEqZero D q = b, ∀ (h:IsLeftCarrier Z₀ W₀ X X₀ t) x,
      lst3 t u h x ≠ 0 → inlInr78 u x = some (szZMod t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotInr v)
    · obtain ⟨hq, rfl⟩ := inrIff.1 hu
      exact congrArg some (equivA hx hq)
  have hres := inlGtOne t T T₀ s
  have h1:mvDvdDiagonal (isLeft4 t T T₀ s) (lstInlInr t) ≠ 0 := fun h =>
    hres.lamNeZero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2:polyMvP10 t T T₀ s ≠ 0 := fun h => valNeZero84 (isLeftE hD) hsub flagA h1
    (funext fun x => by rw [lstEqInl, h]; rfl)
  have v1:F.val (labT (polyMvP10 t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.valNonnegNeIffLe (Sum.map id Sum.inl) (mvDvdDiagonal (isLeft4 t T T₀ s) (lst3 t)) (polyMvP10 t T T₀ s) (fun _ _ => 1)
    inl41 (fun x => by rw [lstEqInl, prod_const_one, one_mul]) (D.elimPos2 y)
  rw [show D.elimPos2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3: ∑ b, sinA (D.val11 b)*Real.log (sumLePow3 Z₀ W₀ t b).card ≤ ∑ b, sinA (D.val11 b) *
      (Real.log (Fintype.card W₀)+Fintype.card Z₀*Real.log (Fintype.card t.FrameH)) := sum_le_sum fun b _ => by
    by_cases hb:D.pt b = true
    · rw [hD.onePtE7 b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (logBd401 t hb) (valNonneg37 (bornologyIsBdd2 b))
  have gLePow := poly21 F (D.elimPos2 y) (isLeft4 t T T₀ s) (fun _ => inlInr78) (fun b h => some (szZMod t h b))
    (isLeftE hD) hsub flagA
  simp only [inrEqX, xIdP] at gLePow
  have isDedekindOneSpec := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (xBd (r := fun q => mulEqZero D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (Lst Z₀ W₀ t))))
  have v6:F.val (labT (mvPLeCard t Z₀ V) (D.elimPos2 y)) =
      Fintype.card Z₀ * ∑ j, D.lengthA j*Real.log (Fintype.card t.TrdegOverCondition) := by
    simp only [mvPLeCard, polyEqLog, inrEqX, xId2, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have hCardEqCardFin:F.val (labT (sm149 t T T₀ s ∅) (D.elimPos2 y)) ≤ _ := (F.rkBd hres _).trans (F.mulLeMax ..)
  change F.val (labT (mvDvdDiagonal (isLeft4 t T T₀ s) (lstInlInr t)) _) ≤ _ at gLePow
  simp only [← sum_mul] at v3
  simp only [sumEqLog3, ← sum_mul] at v6 ⊢
  linarith
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M32957 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D:NodePosSigma B} (t:SignVal D Z W) (T:FamA B Z W V X) (T₀:FamA B Z₀ W₀ V X₀) (s:B → Finset Z₀)
  (H:Finset D.C) (i:D.C)
/-- 由sm167构造distGt -/
def distGt (ι:Z₀) :
    ∀ p, PostCarrier2 Z₀ W₀ X X₀ t → setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p → ℚ :=
  sm167 t (ValConj (insert i H)) (Elim4 (insert i H)) fun q z => if elim24 D q = some i then ι else z (mulEqZero D q)
/-- 由mvDvdDiagonal构造rangeIm -/
def rangeIm:(∀ p, setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p) → ℚ :=
  mvDvdDiagonal (fun h:PostCarrier2 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => distGt t H i h.2 p h.1
/-- 通过update构造drop -/
def drop (b:B) (ι:Z₀):B → Finset Z₀ := Function.update s b ((s b).erase ι)
/-- 给出素数泛函条件 -/
def only (b:B) (ι:Z₀) (b':B):Option Z₀ := if b' = b then some ι else none
/-- 由mvDvdDiagonal构造sm360 -/
def sm360 (ι:Z₀):(∀ p, setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p) → ℚ :=
  mvDvdDiagonal (wt t T T₀ (drop s (D.hMap_27 i) ι)) (distGt t H i ι)
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
/-- 分类，将wt化为积 -/
theorem dropEqMul (b:B) (ι:Z₀) (h:PostCarrier2 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = adjTop (h.1.2.1 b ≠ ι)*wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (adjTop (_ ≠ ι)), ← smEqMul]
  congr 1
  refine propextExactsEq ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e:b' = b
  exacts [e ▸ k.1, k.2 b' e]
omit [Fintype B] [DecidableEq B] in
/-- 改写证ValConj的等价判据 -/
theorem insertIffElim {H:Finset D.C} {i:D.C} {q:Q D} :
    ValConj (insert i H) q ↔ elim24 D q = some i ∨ ValConj H q := by
  rw [ValConj, ValConj, elimIffElim2, or_assoc]
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
/-- 把distGt化为sm167 -/
theorem distGtEqSm (ι:Z₀) {q:Q D} (hq:elim24 D q ≠ some i) (h:PostCarrier2 Z₀ W₀ X X₀ t) (x:smAux Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = sm167 t (ValConj H) (Elim4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x := by
  simp only [distGt, sm167, insertIffElim, elimIffElim2, hq, false_or, ite_false]
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
/-- 将distGt化为积 -/
theorem loc26 (ι:Z₀) {q:Q D} (hq:elim24 D q = some i) (h:PostCarrier2 Z₀ W₀ X X₀ t) (x:smAux Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = adjTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q))*adjTop (x.1.1 = ι) *
      (post t q (loc2 t q (h.2 ι)) x.2.2*adjTop (∀ ι', ι' ≠ ι → x.2.1 ι' = loc2 t q (h.2 ι'))) := by
  simp only [distGt, sm167, gen, cardLeN, insertIffElim, elimIffElim2, hq, true_or, ite_true, postE t trivial,
    forall_true_left]
variable {ε γ₀:ℝ} (hD:D.ValH ε γ₀)
include hD
/-- 逐项，将rangeIm化为和 -/
theorem sm103:rangeIm t T T₀ s H i = sm149 t T T₀ s (insert i H) + ∑ ι, sm360 t T T₀ s H i ι := by
  funext x
  simp only [rangeIm, sm149, sm360, mvDvdDiagonal, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, dropEqMul]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right: ∀ p, sm167 t (ValConj (insert i H)) (Elim4 (insert i H)) (fun q z => z (mulEqZero D q)) p h (x p) =
      distGt t H i (h.1.2.1 (D.hMap_27 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq:elim24 D q = some i <;> simp only [distGt, sm167, hq, ite_true, ite_false]
      rw [elim59 hD hq]
  simp only [right]
  rw [← sum97 (h.1.2.1 (D.hMap_27 i)) fun ι => wt t T T₀ s h * ∏ p, distGt t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e:h.1.2.1 (D.hMap_27 i) = ι <;> simp [e]
variable {H i} (hi:i ∉ H)
include hi
omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
/-- 将sm167化为积 -/
theorem loc22 {q:Q D} (hq:elim24 D q = some i) (h:PostCarrier2 Z₀ W₀ X X₀ t) (x:smAux Z₀ W₀ t) :
    sm167 t (ValConj H) (Elim4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x =
      adjTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q))*adjTop (x.2.1 = fun ι => loc2 t q (h.2 ι)) := by
  simp only [sm167, gen, exactsEq t (notElim2 hi hq), notFalseNeTrue hD hi hq, IsEmpty.forall_iff,
    one4, mul_one]
/-- 用loc11推出RatTens -/
theorem sm191 [Nonempty Z₀] :
    RatTens (rangeIm t T T₀ s H i) (tensKron (sm149 t T T₀ s H) (famBox2 Z₀ (inr4 V fun q => elim24 D q = some i))) := by
  rw [sm149, famBox2, mul84]
  refine mulSumComm (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [distGt, sm167]
  by_cases hq:elim24 D q = some i
  · refine Loc.mprA (fun (x:smAux Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [loc26 t H i _ hq, loc22 t hD hi hq, Equiv.refl_apply, inrIff, hq,
      forall_true_left, update3]
    by_cases e:x.1.1 = h.2
    · rw [← e, ← sum95 (loc2 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.loc11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [distGtEqSm t H i _ hq, hq]
/-- 分类证环化简验证RatTens -/
theorem smEval2 (ι:Z₀):RatTens (tensKron (sm360 t T T₀ s H i ι) (evalE2 t V ∅))
    (tensKron (evalE2 t V {i}) (sm149 t T T₀ (drop s (D.hMap_27 i) ι) H)) := by
  rw [sm360, evalE2, evalE2, sm149, mul84, mul84]
  refine mulSumComm (toFunInvFun5 t fun _ => only (D.hMap_27 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, dropEqMul, dropEqMul]
    by_cases e:h.1.1.2.1 (D.hMap_27 i) = ι
    · simp [toFunInvFun5, e]
    have key: ∀ b, ¬only (D.hMap_27 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, toFunInvFun5, finsuppCongr, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.loc11 (fun x => (x.2, x.1)) fun h _ x => by simp [distGt, sm167, elimElim, toFunInvFun5]
  by_cases hb:mulEqZero D q = D.hMap_27 i
  · refine Loc.subst (fun x:smAux Z₀ W₀ t × PriorityLeEqTrueClass t × PostCarrier t => adjTop (elim24 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc:only (D.hMap_27 i) ι (mulEqZero D q) = some ι := ite_eq_left hb
    have hz:h.1.1.2.1 (mulEqZero D q) ≠ ι := by
      rw [mul_one, dropEqMul] at hh
      exact hb ▸ equivA (left_ne_zero_of_mul hh)
    by_cases hq:elim24 D q = some i
    · simp only [loc26 t H i _ hq, loc22 t hD hi hq, elimElim, Sum.elim_inr, toFunInvFun5, Equiv.coe_fn_mk,
        locEqElim, locEqUpdate t _ _ q hc, hc, iteEqRightEq t (notElim q),
        postE t (elimIffElim.2 hq), update7, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [distGtEqSm t H i _ hq, sm167, gen, elimElim, Sum.elim_inr, toFunInvFun5, Equiv.coe_fn_mk,
        locEqElim, locEqUpdate t _ _ q hc, hc, iteEqRightEq t (notElim q),
        iteEqRightEq t (mt elimIffElim.1 hq), hq, IsEmpty.forall_iff, one4, one_mul, Option.elim_some]
      rw [mul_left_comm, updateEqMul t _ q hz fun ι => loc2 t q (h.1.2 ι), mul_assoc]
  · have hq:elim24 D q ≠ some i := mt (elim59 hD) hb
    have hc:only (D.hMap_27 i) ι (mulEqZero D q) = none := ite_eq_right hb
    refine Loc.loc11 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [distGtEqSm t H i _ hq, sm167, elimElim, Sum.elim_inr, toFunInvFun5, Equiv.coe_fn_mk,
      locEqElim, loc16 t _ _ q hc, hc, iteEqRightEq t (notElim q),
      iteEqRightEq t (mt elimIffElim.1 hq), Option.elim_none, mul_comm]
variable (F:Flat) (y:V → EuPl) {U:ℝ}
  (hU: ∀ s, sm149 t T T₀ s H ≠ 0 → F.val (labT (sm149 t T T₀ s H) (D.elimPos2 y)) ≤ U)
include hU
/-- 用基数控制F.val -/
theorem polyLePos2 [Nonempty Z₀] (h0:rangeIm t T T₀ s H i ≠ 0) :
    F.val (labT (rangeIm t T T₀ s H i) (D.elimPos2 y)) ≤
      U+sinA (D.pos '' {a | D.optionA a = some i})*Real.log (Fintype.card Z₀) := by
  have hres := sm191 t T T₀ s hD hi
  have hN:sm149 t T T₀ s H ≠ 0 := fun h => hres.lamNeZero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.rkBd hres _).trans ((F.mulLeMax ..).trans (add_le_add (hU s hN) ?_))
  rw [polyEqLog3, inrEqX]
  exact mul_le_mul_of_nonneg_right (xLePos hD i) (Real.log_natCast_nonneg _)
/-- 用差控制F.val -/
theorem polyLeSub (ι:Z₀) (h0:sm360 t T T₀ s H i ι ≠ 0) :
    F.val (labT (sm360 t T T₀ s H i ι) (D.elimPos2 y)) ≤ U-t.evalNeTop i := by
  have hres := smEval2 t T T₀ s hD hi ι
  have hN:sm149 t T T₀ (drop s (D.hMap_27 i) ι) H ≠ 0 := fun h =>
    hres.lamNeZero (valNeZero9 h0 (evalIdNeZero2 t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.rkBd hres (D.elimPos2 y)).trans (F.mulLeMax ..)
  rw [F.mul _ _ _ h0 (evalIdNeZero2 t)] at h
  linarith [hU _ hN, sumLePoly t F y, polyLeSum2 t hD F y i]
/-- 分类时用基数控制F.val -/
theorem polyLePos [Nonempty V] [Nonempty Z₀] {G:ℝ} (hG:Flat.Vleft (D.elimPos2 y) ≤ G)
    (hs:G*Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) (h0:sm149 t T T₀ s (insert i H) ≠ 0) :
    F.val (labT (sm149 t T T₀ s (insert i H)) (D.elimPos2 y)) ≤
      U+sinA (D.pos '' {a | D.optionA a = some i})*Real.log (Fintype.card Z₀)+G*Real.log 2 := by
  have hg:F.g (D.elimPos2 y) ≤ G := (F.vleftBd3 _).trans hG
  have diffExp := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hLog3:0 < Real.log 2 := Real.log_pos one_lt_two
  have hG2Aux:0 ≤ G*Real.log 2 := mul_nonneg ((F.valNonneg17 _).trans hg) hLog3.le
  have hV:0 ≤ sinA (D.pos '' {a | D.optionA a = some i})*Real.log (Fintype.card Z₀) :=
    mul_nonneg (valNonneg37 (Set.toFinite _).isBounded) diffExp
  set R := (-1:ℚ) • ∑ ι, sm360 t T T₀ s H i ι with hR
  have hsum:sm149 t T T₀ s (insert i H) = rangeIm t T T₀ s H i+R := by
    rw [sm103 t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have hCoeToNNRealId3:R ≠ 0 → F.val (labT R (D.elimPos2 y)) ≤ U := fun h => by
    have := F.infLeHt _ (D.elimPos2 y) (polyLeSub t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg diffExp]
  rw [hsum] at h0 ⊢
  by_cases hI:rangeIm t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [hCoeToNNRealId3 h0]
  have hPost := polyLePos2 t T T₀ s hD hi F y hU hI
  by_cases hR0Aux:R = 0
  · rw [hR0Aux, add_zero]
    linarith
  have hunit:F.val (labT (eqTens (A := Bool) univ) (D.elimPos2 y)) ≤ G*Real.log 2 := (div_le_iff₀ hLog3).1 hg
  exact (F.add _ _ _ hI hR0Aux h0).trans (add_le_add (max_le hPost (by linarith [hCoeToNNRealId3 hR0Aux])) hunit)
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M89801 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
section Fixed
variable {Ω L:Type} [MeasurableSpace Ω] [CRL L] {C:MsSpaceCell Ω L} {g:L ≃o L}
variable (C g) in
/-- 验证秩和维数的MeasurableSet -/
def ArHeights2 (E:Set Ω):Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
/-- 改写得ArHeights2 C g (E ∩ F) -/
theorem ArHeights2.eval24 {E F:Set Ω} (hE:ArHeights2 C g E) (hF:ArHeights2 C g F):ArHeights2 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.hCellE E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
/-- 改写得ArHeights2 C g (E ∪ F) -/
theorem ArHeights2.mvPNeEval2 {E F:Set Ω} (hE:ArHeights2 C g E) (hF:ArHeights2 C g F):ArHeights2 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.hCell2 E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
/-- 改写得ArHeights2 C g (⋂ β,E β) -/
theorem ArHeights2.memInter {B:Type} [Fintype B] {E:B → Set Ω} (h: ∀ β, ArHeights2 C g (E β)):ArHeights2 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.hCellEqTop, g.map_top]⟩ (fun _ a _ b => a.eval24 b)
    fun β _ => h β
/-- 改写得ArHeights2 C g (⋃ β,E β) -/
theorem ArHeights2.indicatorA2 {B:Type} [Fintype B] {E:B → Set Ω} (h: ∀ β, ArHeights2 C g (E β)):ArHeights2 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cellEqBot, g.map_bot]⟩ (fun _ a _ b => a.mvPNeEval2 b)
    fun β _ => h β
end Fixed
section mEA
variable {B:Type} [Fintype B] [DecidableEq B]
/-- 将degNeEval值化为morGt ω β -/
theorem singleEqMorGt (β:B) (ω:srA B):degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  rw [degNeEval, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [morGt]
/-- 将degNeEval值化为(ω β).2 -/
theorem single52 (β:B) (ω:srA B):degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [degNeEval, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
/-- 将degNeEval s 0 ω展开为求和 -/
theorem sum175 (s:B → ℝ≥0) (ω:srA B):degNeEval s 0 ω = ∑ β, s β*(ω β).1 := by simp [degNeEval]
variable {p:ℕ} [Fact p.Prime] {j:B → ℕ} {Ω:FMS.{0} (midCl p)} {κ:ℝ} (X:MatZeroLocus p Ω j κ) (P:BindD)
/-- 把秩化为real -/
theorem cellEqFIff {E:Set (srA B)} (hE:MeasurableSet E):rank (X.C.cell E) = (exCastSubmat j κ).real E := by
  rw [← X.law]
  exact X.C.hCellEqReal E hE
end mEA
end APF.PPM.WittGeo.ProbabilityMono
end
end
