import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M37072 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.BddDeg
/-- 由定义得所需的S'存在。 -/
theorem resLim {R : UFTopUnif} (S : IndepH R) (mvPolynomialIff naturalAux_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalAux_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (S.lam p.1))
    (opTgt : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepH R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResGeo.ResGG p.2, BotCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalAux_20 := naturalAux_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lam3 := zeta
      rangeAux_3 := fun _ _ _ k _ hNeA ha hε => SideWindows.filterPrimesLam lim opTgt k hNeA ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindows.distEqFilterPrimes opTgt hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩
/-- 由多项式不等式推出所需的S存在。 -/
theorem filterPrimesEq_2 {A : AGG} (d : ArakDeg A) {C} (hA : d.NumMap C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UFTopUnif) : ∃ S : IndepH R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValMvP (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindows.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeAux := R.hJA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepH R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lePrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJA)
    powBd15 := largeAux.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBd17
    lamLeExp := by
      filter_upwards [largeAux, R.hJA.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberHeights (R.J i) (Λ (R.J i))
    naturalAux_20 := fun i => srMem3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lam3 := filterPrimesSubringMembership hT
    rangeAux_3 := fun _ _ _ k _ hNeA ha hε => filterPrimes_5 hT hκ k hNeA ha hε
    lift := fun _ hz j => exliftA hA hb hT hκ hz j }
  have lim := SideWindows.tendstoGtAtTop_36 (g := fun J => zetaA (srMem J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindows.sumBd18 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindows.tendstoGtAtTop_36 (g := fun J => zeta2 (srMem J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindows.sumBound_56 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have comapSm3 : ∀ᶠ p in R.filterPrimes, SideWindows.PrNeZeroSide (srMem (R.J p.1)) (Λ (R.J p.1)) (lePrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 both)] with p window h using h.2 p.2 window.1 window.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaA (srMem (R.J i)) (Λ (R.J i)))
    (fun i => zeta2 (srMem (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSm3.mono fun _ h => h.lam3) fun ε hε => by
      filter_upwards [comapSm3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.opTgt E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValMvP ξ (zetaA (srMem (R.J p.1)) (Λ (R.J p.1)))) (comapSm3.mono fun _ h => h.exact)
end APF.PPM
end
end

/- P.M24989 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module
namespace NumberFieldMvPolyCond_26
variable {F : Type} [Field F]
/-- 化简后证明和式的上界。 -/
private theorem addBound_88 (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b
/-- 改写后证明差的上界。 -/
private theorem subLeMax (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_450 (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]
/-- 改写后证明乘积的上界。 -/
private theorem addBound_314 (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (addBound_88 w x _).trans_eq (by rw [mulEq_450])
/-- 以求和定义polynomialAux_47。 -/
def polynomialAux_47 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)
/-- 化简后证明求值恒等式。 -/
theorem polynomialEqRangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (polynomialAux_47 G).eval c = rangeCoeff G c 1 := by
  simp [polynomialAux_47, rangeCoeff, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]
/-- 改写后证明Finsupp.degree恒等式。 -/
theorem finsuppEqAdd_5 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
/-- 用反证法证明和式恒等式。 -/
theorem addEqQ_4 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← finsuppEqAdd_5]
  by_contra h
  exact hm (hG.coeff_eq_zero h)
/-- 由整数约束推出polynomialAux_47的上界。 -/
theorem polynomialLeQ {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (polynomialAux_47 G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
  omega
/-- 化简后证明系数恒等式。 -/
theorem polynomialEqSupport_3 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (polynomialAux_47 G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [polynomialAux_47]
/-- 用外延性验证polynomialAux_47非零。 -/
theorem polynomialNeZero_6 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : polynomialAux_47 G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => AddMonoidAlgebra.coeff P (m₀ 0)) hP
  simp only [polynomialEqSupport_3, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm hNeA
    rw [ite_eq_right_iff]
    intro heq
    have h1 := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := addEqQ_4 hG hm₀
    refine absurd ?_ hNeA
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm
open Classical in
/-- 逐步推得基数的上界。 -/
theorem sumEqCard_5 [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := polynomialNeZero_6 hG h0
  calc _ ≤ (polynomialAux_47 G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, polynomialEqRangeCoeff, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (polynomialAux_47 G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (polynomialAux_47 G).natDegree := Polynomial.card_roots' _
    _ ≤ q := polynomialLeQ hG
/-- 改写后证明基数的上界。 -/
theorem cardLeFinrank_5 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
/-- 由多项式不等式推出该结论。 -/
theorem castSubMulEq (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := subLeMax w (x + j' * y) (x + j * y)
    rw [← e, mulEq_450] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := subLeMax w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, mulEq_450] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith
/-- 用反证法证明基数至多为一。 -/
theorem rangeLeOne_2 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra hNeA
  rcases lt_or_gt_of_ne hNeA with hab | hab
  · exact castSubMulEq w x y hb.1 hab ha.2 hb.2
  · exact castSubMulEq w x y ha.1 hab hb.2 ha.2
/-- 用反证法证明对数的上界。 -/
theorem logBound_277 {H M A c : ℝ} (hM0Aux : 0 ≤ M) (hA : M = 0 → A = 0) (hMc : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le hM0Aux with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have hToRealEqENNReal : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos hMc
    rw [Real.log_mul (by positivity) hToRealEqENNReal.ne'] at this
    linarith
end NumberFieldMvPolyCond_26
open NumberFieldMvPolyCond_26 in
/-- 由线性关系推出该结论。 -/
theorem finrankSmall : NumberFieldMvPolyCond_26 := by
  intro F _ _ q G hG0Aux hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => rangeLeOne_2 w _ _ n).trans
        (by simpa using cardLeFinrank_5 (F := F)))
    have h2 : zeros.card ≤ q := sumEqCard_5 hG hG0Aux _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, hExistsMemNotMemOfCardLtCardHcard⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hExistsMemNotMemOfCardLtCardHcard
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => hExistsMemNotMemOfCardLtCardHcard.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => hExistsMemNotMemOfCardLtCardHcard.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine logBound_277 (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := addBound_314 w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明共轭绝对值为零。 -/
private theorem houseEqZero_2 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h
/-- 以求和定义supportHouse。 -/
private def supportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)
/-- 由sum_nonneg推出supportHouse非负。 -/
private theorem supportHouseNonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ supportHouse P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _
/-- 改写后证明supportHouse恒等式。 -/
private theorem supportHouseEqHouse_4 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : supportHouse P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact houseEqZero_2
/-- 分情形证明共轭绝对值的上界。 -/
private theorem houseLeSupportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ supportHouse P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, houseEqZero_2]
    exact supportHouseNonneg P
/-- 改写后证明和式的上界。 -/
private theorem supportHouseBound_2 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P + Q) ≤ supportHouse P + supportHouse Q := by
  classical
  rw [supportHouseEqHouse_4 (P + Q) (support_add (p := P) (q := Q)),
    supportHouseEqHouse_4 P Finset.subset_union_left,
        supportHouseEqHouse_4 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _
/-- 化简后证明和式的上界。 -/
private theorem supportHouseBound_3 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportHouse (P i) :=
  Finset.le_sum_of_subadditive supportHouse (by simp [supportHouse]) supportHouseBound_2 s P
/-- 改写后证明supportHouse的上界。 -/
private theorem supportHouseLeHouse_4 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    supportHouse (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [supportHouseEqHouse_4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 改写后证明乘积的上界。 -/
private theorem supportHouseBound (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P * Q) ≤ supportHouse P * supportHouse Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportHouse P * supportHouse Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold supportHouse
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportHouseLeHouse_4 _ _).trans ?_
  push_cast
  exact house_mul_le _ _
/-- 改写后证明supportHouse至多为一。 -/
private theorem supportHouseLeOne : supportHouse (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp
/-- 用归纳法证明幂的上界。 -/
private theorem supportHouseLeMax (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    supportHouse (P ^ n) ≤ supportHouse P ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg P))
/-- 改写后证明共轭绝对值恒等式。 -/
private theorem houseEq_5 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl
/-- 化简后证明supportHouse至多为一。 -/
private theorem supportHouseLeOne_5 : supportHouse (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 _ 1).trans ?_
  have := houseEq_5 (F := F) 1
  push_cast at this
  simp [this]
/-- 改写后证明乘积的上界。 -/
private theorem supportHouseLeAdd_5 (j : ℕ) :
    supportHouse (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (supportHouseBound_2 _ _).trans ?_
  refine (add_le_add (supportHouseLeHouse_4 _ _) (supportHouseLeHouse_4 _ _)).trans ?_
  rw [houseEq_5, houseEq_5]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]
omit [NumberField F] in
/-- 改写后证明mvPDvdEval恒等式。 -/
private theorem rangeEq_40 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    mvPDvdEval j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [mvPDvdEval, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]
omit [NumberField F] in
/-- 化简后证明和式恒等式。 -/
private theorem addEqQ {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)
omit [NumberField F] in
/-- 用外延性验证基数的上界。 -/
private theorem supportLeTotalDegree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := addEqQ hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := addEqQ hG hd
          have h2 := addEqQ hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _
/-- 逐步推得共轭绝对值的上界。 -/
private theorem houseLeExp_2 (c : 𝓞 F) {B : ℝ} (h : localHeight c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (localHeight c) := by
    unfold localHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (localHeight c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h
/-- 由线性关系推出supportHouse的上界。 -/
private theorem houseLeSupportHouse_3 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, localHeight (G.coeff i) ≤ B) :
    supportHouse (mvPDvdEval (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [rangeEq_40]
  refine (supportHouseBound_3 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have htermA : ∀ d ∈ G.support, supportHouse
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := addEqQ hG hd; omega
    calc _ ≤ supportHouse (C (G.coeff d)) * supportHouse ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          supportHouseBound _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (supportHouseNonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (supportHouseLeHouse_4 0 _).trans (houseLeExp_2 _ (hc d))
          · refine (supportHouseBound _ _).trans
                (mul_le_mul ?_ ?_ (supportHouseNonneg _) (by positivity))
            · exact (supportHouseLeMax _ _).trans
                  (pow_le_pow_left₀ (supportHouseNonneg _) (supportHouseLeAdd_5 j) _)
            · exact (supportHouseLeMax _ _).trans (pow_le_one₀ (supportHouseNonneg _) supportHouseLeOne_5)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, supportHouse (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum htermA
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeTotalDegree hG) (by positivity)
/-- 由线性关系推出该结论。 -/
theorem castNonnegCoefficientNorm : NumberFieldMvPolyCond_27 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have coefficientNormAux : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have logMax_18 : house ((((mvPDvdEval (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (houseLeSupportHouse _ _).trans (houseLeSupportHouse_3 j hG hc)
  have diffExp : localHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold localHeight
    exact Real.log_le_log (by positivity) (max_le coefficientNormAux logMax_18)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M46294 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M46731 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 汇集c₀、hA等数据。 -/
structure PrimesPmin {A : AGG} (d : ArakDeg A) (n : ℕ) where
  c₀ : ℝ
  hA : d.NumMap c₀
  W : Finset Nat.Primes
  pmin : ℕ
  memOfValuationLeOne : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ memOfValuationLeOne
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  eXA : ℝ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  lam3 : ∀ P ∈ W, SmOnePt (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), LocU (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, PPM.ValMvP (ζ' P) κ'
  opTgt : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eXA * ∑ q, (a q : ℝ)
  hLamNonneg : ℕ → ℝ → ℝ
  cbA : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        Ar5 (ζ P) κ α γ a k (hLamNonneg k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  naturalAux_4 : ℕ
  hL : ℝ
  reprAux : ℝ
  eL : ℝ
  realAux_14 : ℝ
  lift : ℝ → Fin n → A.M.F
  sizesLift : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFinGenerated (lift z j) ∧ BinFm.IntStep (lift z j) naturalAux_4 ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + reprAux ∧
    ∀ P ∈ W, ∃ E, ZModCond ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E realAux_14 ∧
      dist (A.reduceFil P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η
namespace PrimesPmin
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SmH (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y S.ratFuncSubmodule ∧ d.D y ≤ S.TrdegOverCondition
/-- 用幂运算定义lamBinEntropy_2。 -/
def lamBinEntropy_2 : ℝ := 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η
/-- 由S.ratFuncSubmodule构造algIndepEqZero。 -/
def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
/-- 由S.lam构造binBd。 -/
def binBd (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.memOfValuationLeOne))
/-- 要求所需的B存在。 -/
def EvalGtNcard (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end PrimesPmin
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 汇集card、subA等数据。 -/
structure PowSqLe (S : PrimesPmin d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  subA : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  memOfValuationLeOne : S.memOfValuationLeOne = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  zilberHeights : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  eXA : 0 ≤ S.eXA ∧ S.eXA ≤ √(2 * n) * S.lam / t ^ 2
  hLamNonneg : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.hLamNonneg k s ∧ S.hLamNonneg k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  naturalAux_4 : (S.naturalAux_4 : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  reprAux : 0 ≤ S.reprAux ∧ S.reprAux ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  realAux_14 : 0 ≤ S.realAux_14 ∧ S.realAux_14 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ratFuncSubmodule : S.ratFuncSubmodule = ⌊J ^ (1 / 4 : ℝ)⌋₊
  TrdegOverCondition : S.TrdegOverCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic.E
end
end

/- P.M70776 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求Bd。 -/
def MaxCond_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
/-- 要求Bd。 -/
def MaxCond_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x * y) (w + w')
/-- 要求Bd。 -/
def MaxCond_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x + y) (max w w' + 1)
/-- 要求Bd。 -/
def CardCondCond_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
/-- 要求Bd。 -/
def CardCond_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
/-- 要求Bd。 -/
def CardCond_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
/-- 要求Bd。 -/
def CardCond_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)
/-- 要求S.EvalGtNcard。 -/
def PrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
/-- 要求S.EvalGtNcard等条件同时成立。 -/
def PrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
/-- 要求属于给定集合。 -/
def PrimesCardCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) → S.EvalGtNcard (s.card * m) fun P =>
      ∀ i ∈ s, r i P
/-- 要求所需的P存在。 -/
def PrimesCardCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.EvalGtNcard m q → m < S.W.card → ∃ P ∈ S.W, q P
/-- 要求S.EvalGtNcard。 -/
def PrimesLogCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
/-- 要求乘积的上界。 -/
def PrimesLogCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.EvalGtNcard (2 * T / ε) fun P => f P ≤ ε
/-- 要求S.EvalGtNcard等条件同时成立。 -/
def ExpIsUnitCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcard (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))
/-- 取ExpBd为max (max n 10) M。 -/
def ExpBd (M n : ℕ) : ℕ := max (max n 10) M
/-- 取rootsAux_2为17 * 1755 ^ n + ExpBd M n + 5。 -/
def rootsAux_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + ExpBd M n + 5
/-- 取cW为1729 * 2 ^ n。 -/
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
/-- 由max构造maxAux_13。 -/
def maxAux_13 (M n : ℕ) : ℕ := max (rootsAux_2 M n * cW n) (10 * ((n + 4) * 10 + 21))
/-- 由maxAux_13构造maxSubm。 -/
def maxSubm (M n : ℕ) : ℕ := maxAux_13 M n + 10 * (rootsAux_2 M n + 30) + rootsAux_2 M n * cW n
/-- 要求Ar5。 -/
def PrimeNeZeroCond_40 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
  𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)
/-- 要求幂的上界。 -/
def PrimesCond_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)
/-- 用幂运算定义ExpBd。 -/
def primeIntervalSet (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n)
/-- 取srMem7为⌊W.t ^ (W.b + 5)⌋₊。 -/
def srMem7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
/-- 由比值定义srMem2。 -/
def srMem2 : ℝ := 3 / √W.t
/-- 用幂运算定义srCard2。 -/
def srCard2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
/-- 用幂运算定义srCard。 -/
def srCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
/-- 由srMem构造srCard3。 -/
def srCard3 : ℝ := √(2 * n) * srMem W.J * (lePrimes W.b W.J : ℝ)
/-- 用幂运算定义srCard4。 -/
def srCard4 (k : ℕ) (s : ℝ) : ℝ := srMem W.J * (n * zilberHeights W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lePrimes W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairUpper
/-- 要求幂的上界。 -/
def PrimesCardCond_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (idealNeZero J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeIntervalSet J) \ B).card ∧
    ∀ P ∈ primeIntervalSet J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
/-- 要求PrimesCardCond_4。 -/
def PrimesCondCond_3 : Prop := PrimesCond_4 → PrimesCardCond_4
/-- 要求S.lamBinEntropy_2的上界。 -/
def ContainsSpecialLinearLamCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ),
    PowSqLe S b J t →
  ContainsSpecialLinearCore n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algIndepEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binBd p ≤ S.lam / t ^ 6
/-- 要求MaxCond_10等条件同时成立。 -/
def MaxCondCardCondCond : Prop :=
  MaxCond_10 ∧ MaxCond_15 ∧ MaxCond_14 ∧ CardCondCond_17 ∧ CardCond_41 ∧ CardCond_34 ∧ CardCond_32 ∧
  PrimesCond ∧ PrimesCond_2 ∧ PrimesCardCond_5 ∧ PrimesCardCond_6 ∧ PrimesLogCond_6 ∧ PrimesLogCond_7 ∧ ExpIsUnitCond ∧
  ContainsSpecialLinearLamCond
end Arithmetic.E
end
end

/- P.M00409 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_135 {J : ℝ} (hJA : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeIntervalSet J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
/-- 用外延性验证基数恒等式。 -/
theorem cardEq_44 (J : ℝ) : (primeIntervalSet J).card = idealNeZero J := by
  unfold primeIntervalSet
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [idealNeZero, Finset.filter_filter, and_self])
    | (simp [idealNeZero, Finset.filter_filter])
    | (congr 1; ext; simp)
end Arithmetic.E.PairUpper
namespace Arithmetic.E.PairUpper.WinWt
open Arithmetic.E APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 由线性关系推出PrimesCond_4。 -/
theorem leTransOneLePow : PrimesCond_4 := by
  intro J hJA
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : APF.ResGeo.UFRep.iocFilter m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hTendstoEqBy : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (APF.ResGeo.UFRep.powLeFilter hJA hTendstoEqBy).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))
/-- 由线性关系推出PrimesCondCond_3。 -/
theorem leTransLtOfLtOfLe : PrimesCondCond_3 := by
  intro hW J hJA B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hJ0Aux : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hValueNeZero_34 : (0 : ℝ) < J ^ 10 := pow_pos hJ0Aux 10
  refine ⟨?_, ?_⟩
  · have hn : (primeIntervalSet J).card ≤ ((primeIntervalSet J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primeIntervalSet J).card : ℝ) ≤ (((primeIntervalSet J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [cardEq_44] at hr
    have h9Aux := hW J hJA
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0Aux 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := powBoundAux_135 hJ0Aux.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hValueNeZero_34 hA
    have hl2Aux : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hValueNeZero_34.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith
end Arithmetic.E.PairUpper.WinWt
end
end

/- P.M29501 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 由多项式不等式推出PrimeNeZeroCond_40。 -/
theorem partsDep : PrimeNeZeroCond_40 := by
  intro n σ _ _ α γ hNeA a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep,
      CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
end Arithmetic.E.PairUpper
end
end

/- P.M52416 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 要求所需的E存在。 -/
def GradedFam (S : PrimesPmin d n) (Z : σ → sm16) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E, ZModCond ((P : ℕ) ^ n) Z E p
/-- 用幂运算定义MvPolyIsAlgebraicCond。 -/
abbrev MvPolyIsAlgebraicCond (A : AGG) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F
/-- 要求moveVar恒等式。 -/
def SubApp2 (S : PrimesPmin d n) (w : MvPolyIsAlgebraicCond A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : sgEquiv), LocU (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)
/-- 要求距离的上界。 -/
def ZModCondDistCond (S : PrimesPmin d n) (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E, ZModCond ((P : ℕ) ^ n) Z E p → dist (A.reduceFil P y) (w P E) ≤ e
/-- 要求ZModCondDistCond。 -/
def SmBd (S : PrimesPmin d n) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ZModCondDistCond S Z (fun P E => S.ζ P E a) y e p m
/-- 以求和定义singleLe。 -/
def singleLe (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
/-- 逐点定义valLtOne。 -/
def valLtOne (S : PrimesPmin d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)
/-- 以求和定义htKCore。 -/
def htKCore (S : PrimesPmin d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.reprAux) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
end Arithmetic.E.InlH
end
end

/- P.M91498 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 要求所需的K存在。 -/
def DisjointRenamingCond (I : Finset MAI) (g : APF.Ultralimits.sgEquiv) : Prop := ∃ K : Finset MAI, Disjoint I K ∧ Renaming g.1 K
/-- 要求所需的Γ存在。 -/
def SmBd2 (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 要求所需的w存在。 -/
def NatDegreeBoundedDegreeCond_2 (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZModCond ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : APF.Ultralimits.sgEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 要求所需的E存在。 -/
def LeadInlCarrier (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16)
    (g : APF.Ultralimits.sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZModCond ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResGeo.smSz I)
/-- 汇集box、inv等数据。 -/
structure SubgroupEquivBoxPminData (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ ((APF.RMA.box (y) (z)))
  inv : ∀ (g : APF.Ultralimits.sgEquiv) (y : A.M.F), DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.SmH y → Φ y ≤ a * radius y.negShift
end Arithmetic.E.UnivFilterH
end
end

/- P.M89267 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
/-- 逐点定义eNNRealId。 -/
def eNNRealId {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) : τ → sm16 :=
  fun β ω => φ (fun α => Z α ω) β
/-- 按条件分段定义topBot。 -/
def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
/-- 要求Function.Injective等条件同时成立。 -/
def SmLiftH {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
end Arithmetic.E.UFRep
end
end

/- P.M39727 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 按条件分段定义dep3。 -/
def dep3 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0
/-- 要求两项条件等条件同时成立。 -/
def DepCond_2 {dep : ι → ℕ} (s t : InrD dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β
end Arithmetic.E.UFRep
end
end

/- P.M79558 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
/-- 要求FamA。 -/
def SubmFamCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π → GradedFam S Z (π + ∑ α, 2 * Real.exp (n * S.memOfValuationLeOne - z α)) 0
/-- 要求FamA。 -/
def SubmFamCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    GradedFam S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → GradedFam S (sm42 Z α γ β χ) p (m + 2 * T)
/-- 要求FamA。 -/
def SubmMatrixCond_8 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    GradedFam S Z p m → S.EvalGtNcard m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    GradedFam S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')
/-- 要求S.EvalGtNcard的上界。 -/
def HtTransferA : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (y y' : A.M.F), S.SmH y → S.SmH y' →
    S.EvalGtNcard S.lamBinEntropy_2 fun P => A.scalarIm P y y' ≤ S.η ∧
      dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ≤ S.algIndepEqZero ∧
      dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧
      cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y' + S.algIndepEqZero ^ 2 / 2
/-- 要求距离的上界。 -/
def SubmPrimesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      sm16) (P : Nat.Primes) (E E' : σ → MSS → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → ZModCond ((P : ℕ) ^ n) Z E p → ZModCond ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.binBd (p + p')
/-- 要求距离恒等式。 -/
def PrimesSubmCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → LocU (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = valLtOne S a b ∧ radius (S.ζ P E a) = valLtOne S a 0 ∧
      cPair (S.ζ P E a) (S.ζ P E b) = singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
/-- 要求幂的上界。 -/
def ArithInlCondCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2
/-- 要求所需的y存在。 -/
def SubmSizesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → SizedCore (Z α) (z α) π → S.realAux_14 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(ξ : ℝ) * S.naturalAux_4⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.reprAux) ∧
      ∀ P ∈ S.W, ∀ E, ZModCond ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.binBd (S.realAux_14 + π + p)) + 2
/-- 要求所需的y存在。 -/
def SubmSizesCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ SizedCore (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.naturalAux_4⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.ratFuncSubmodule → S.realAux_14 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ htKCore S z a ∧
      SmBd S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.realAux_14 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.algIndepEqZero)) p
        (2 * htKCore S z a / S.η)
/-- 要求SubApp2等条件同时成立。 -/
def ArithInlCondCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), SubApp2 S (fun P E => S.ζ P E a) ∧ SubApp2 S fun P E => S.ζ' P E a
/-- 要求ZModCondDistCond。 -/
def SubmCond_23 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), ZModCondDistCond S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → ZModCondDistCond S Z w y e' p' m'
/-- 要求ZModCondDistCond。 -/
def SubmCond_37 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m →
          ZModCondDistCond S Z (fun P E => (w P E).negShift) y.negShift e p m
/-- 要求距离的上界。 -/
def SubmLocCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m → SubApp2 S w →
          (∀ α, Loc (Z α)) →
    S.EvalGtNcard m fun P => ∀ (g : APF.Ultralimits.sgEquiv) E, ZModCond ((P : ℕ) ^ n) (submAux_21 g Z) E p →
        dist (A.reduceFil P (g • y)) (w P E) ≤ e
/-- 要求ZModCondDistCond。 -/
def SubmSubgroupEquivCond_6 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (g : APF.Ultralimits.sgEquiv), ZModCondDistCond S Z w y e p m →
          SubApp2 S w → (∀ α, Loc (Z α)) → ZModCondDistCond S (submAux_21 g Z) w (g • y) e p m
/-- 要求ZModCondDistCond。 -/
def SubmCond_33 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → sm16) (π : ℝ),
          ZModCondDistCond S Z w y e p m → saMvP Z Z' π → ZModCondDistCond S Z' w y e (p - π) m
/-- 要求ZModCondDistCond。 -/
def SubmDistCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          ZModCondDistCond S Z w y e p m → dist y' y ≤ e' → ZModCondDistCond S Z w y' (e + e') p m
/-- 要求ZModCondDistCond。 -/
def SubmDistCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgebraicCond A n σ) (e' : ℝ), ZModCondDistCond S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, LocU (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        ZModCondDistCond S Z w' y (e + e') p m
/-- 要求ZModCondDistCond。 -/
def SubmPrimesCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (Y : τ → sm16) (v : MvPolyIsAlgebraicCond A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModCondDistCond S Y v y e p m →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    ZModCondDistCond S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')
/-- 要求ZModCondDistCond。 -/
def SubmCond_34 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgebraicCond A n σ) (y' : A.M.F) (e' m' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' →
    ZModCondDistCond S Z (fun P E => (APF.RMA.box (w P E) (w' P E))) ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 要求所需的P存在。 -/
def SubmMCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgebraicCond A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' → GradedFam S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    ∃ P ∈ S.W, ∃ E, LocU (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.algIndepEqZero
/-- 要求SmBd。 -/
def SubmCond_44 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → SmBd S Z a y.negShift e p m
/-- 要求SmBd。 -/
def SubmRangeCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    SmBd S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        SmBd S Z a y e p m
/-- 要求SmBd等条件同时成立。 -/
def SubmExpCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    (SmBd S Z a y e p m → SmBd S (sm42 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (SmBd S (sm42 Z α γ β χ) a y e p m → SmBd S Z a y e p (m + 2 * T))
/-- 要求SmBd。 -/
def SubmExpCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    SmBd S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    SmBd S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)
/-- 要求SmBd。 -/
def SubmCond_45 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' →
    SmBd S Z (a + b) ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 要求SmBd。 -/
def SubmCond_31 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    SmBd S Z a y e p m → SmBd S Z (ξ • a) (ξ • y) (ξ * e) p m
/-- 要求距离的上界。 -/
def SubmMCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → GradedFam S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧
      |cPair y y' - singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2
/-- 要求ZModCondDistCond。 -/
def SubmPrimesCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (w : MvPolyIsAlgebraicCond A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (mvPolynomialPowerSeries : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.W, ∀ x, A.reduceFil P (f x) = mvPolynomialPowerSeries P (A.reduceFil P x)) →
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m
/-- 要求差的上界。 -/
def SubmMCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → GradedFam S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |cPair y.negShift y'.negShift - singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2 + e * e'
/-- 要求差的上界。 -/
def SubmMCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    SmBd S Z a y e p m → GradedFam S Z p m'' → m + m'' < S.W.card →
    |radius y - valLtOne S a 0| ≤ e ∧ |radius y.negShift - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
/-- 要求ZModCondDistCond。 -/
def SubmCond_43 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → ZModCondDistCond S Z (fun P E => S.ζ' P E a) y (e + S.eXA * ∑ x, (a x : ℝ)) p m
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SubgroupEquivSupportMonomial : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R : ℕ) (g : APF.Ultralimits.sgEquiv), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) R ∧ d.D (g • y) = d.D y
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SupportMonomialCond_4 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R k : ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated ((k : ℝ≥0) • y) ∧ BinFm.IntStep ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y
/-- 要求SubmFamCond_4等条件同时成立。 -/
def HeightTransferSubmCond : Prop :=
  SubmFamCond_4 ∧ SubmFamCond_3 ∧ SubmMatrixCond_8 ∧ HtTransferA ∧ SubmPrimesCond_2 ∧ PrimesSubmCond ∧ ArithInlCondCond ∧ SubmSizesCond_2 ∧ SubmSizesCond ∧ ArithInlCondCond_3 ∧
  SubmCond_23 ∧ SubmCond_37 ∧ SubmLocCond_7 ∧ SubmSubgroupEquivCond_6 ∧ SubmCond_33 ∧ SubmDistCond_2 ∧ SubmDistCond_3 ∧ SubmPrimesCond_3 ∧ SubmCond_34 ∧
      SubmMCond_2 ∧
  SubmCond_44 ∧ SubmRangeCond ∧ SubmExpCond_2 ∧ SubmExpCond_4 ∧ SubmCond_45 ∧ SubmCond_31 ∧ SubmMCond_3 ∧ SubmMCond_4 ∧ SubmCond_43 ∧
      SubmPrimesCond_4 ∧ SubmMCond ∧ SubgroupEquivSupportMonomial ∧ SupportMonomialCond_4
/-- 要求FamA。 -/
def SubmContainsSpecialLinear_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    PowSqLe S b J t → ContainsSpecialLinearCore n b C S.c₀ J t → LocMes Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    GradedFam S Z (π + J⁻¹) 0
/-- 要求所需的y存在。 -/
def SubmContainsSpecialLinear_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PowSqLe S b J t → ContainsSpecialLinearCore n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ SizedCore (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y ⌊t ^ (b + 16)⌋₊ ∧ S.SmH y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      SmBd S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)
/-- 要求两项条件等条件同时成立。 -/
def ArithInlCondCond_2 : Prop := SubmContainsSpecialLinear_4 ∧ SubmContainsSpecialLinear_3
end Arithmetic.E.InlH
end
end

/- P.M85672 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
/-- 要求Indep等条件同时成立。 -/
def SubmSubgroupEquivCond_4 : Prop :=
  ∀ {Γ : Type} (E : MSS → Γ) (I K K' : Finset MAI) (g : APF.Ultralimits.sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MAI) : Set MAI) → ResGeo.EquivPermH g K K' →
        Indep E (ResGeo.smSz I) →
    Indep (moveVar g E) E ∧ Indep (ResGeo.pairV (moveVar g E) E) (ResGeo.smSz I)
/-- 要求距离恒等式。 -/
def MetricSpaceMulActionCond : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {Γ : Type} (E : MSS → Γ)
      (w : X) (g g' : sgEquiv),
    (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E → Indep (moveVar g' E) E → dist w (g • w) =
        dist w (g' • w)
/-- 要求所需的g存在。 -/
def SubgroupEquivDisjointCond : Prop :=
  ∀ {A : AGG} (y : A.M.F), A.IsFinGenerated y → ∀ N : Finset MAI, ∃ (g : APF.Ultralimits.sgEquiv) (N' : Finset MAI),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * radius y.negShift ^ 2 ∧
    ∀ {Γ : Type} (E : MSS → Γ), DependsOn E (N : Set MAI) → DependsOn (moveVar g E) (N' : Set MAI)
/-- 要求所需的g存在。 -/
def SubgroupEquivCardCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ),
    S.SmH y → SmBd2 S I y e m → 0 ≤ e → m + 2 * S.lamBinEntropy_2 < S.W.card →
    ∃ g : APF.Ultralimits.sgEquiv, DisjointRenamingCond I g ∧ radius ((APF.RMA.box (y) (g • y))).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) ∧
      SmBd2 S I ((APF.RMA.box (y) (g • y))) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
/-- 要求幂的上界。 -/
def SubgroupEquivCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    SubgroupEquivBoxPminData S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lamBinEntropy_2 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.IsFinGenerated y → BinFm.IntStep y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.ratFuncSubmodule →
      2 ^ j * (D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition → SmBd2 S I y e m → 0 ≤ e →
          m + 2 * j * S.lamBinEntropy_2 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.negShift + 4 * j * (a + 2 * a') * (e + S.algIndepEqZero) + μ
/-- 要求SmBd2。 -/
def ArithCond_81 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m e' m' : ℝ),
    SmBd2 S I y e m → e ≤ e' → m ≤ m' → SmBd2 S I y e' m'
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → sm16) (I I' : Finset MAI)
      (E₀ : σ → MSS → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MAI)) → Disjoint I I' → ZModCond q V E₀ p →
    ∃ E : σ → MSS → ZMod q, ZModCond q V E p ∧ Indep (fun ω α => E α ω) (ResGeo.smSz I)
/-- 要求SmBd2。 -/
def SubmSubgroupEquivCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset MAI) (F : σ → sm16)
    (g : APF.Ultralimits.sgEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBoundedDegreeCond_2 S F y e p m → LeadInlCarrier S I F g p m' →
        SmBd2 S I (g⁻¹ • y) e (m + m')
/-- 要求m'。 -/
def SubmPrimesCond_5 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → sm16) (Z : τ → sm16) (w : MvPolyIsAlgebraicCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModCondDistCond S Z w y e p m → SubApp2 S w →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBoundedDegreeCond_2 S F y e p (m + m')
/-- 要求APF.RMA.box。 -/
def SubmCond_42 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y y' : A.M.F)
    (e e' p m m' : ℝ), NatDegreeBoundedDegreeCond_2 S F y e p m → NatDegreeBoundedDegreeCond_2 S F y' e' p m' → S.SmH y → S.SmH y' →
    NatDegreeBoundedDegreeCond_2 S F ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 要求该结论。 -/
def SubmCond_26 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBoundedDegreeCond_2 S F y e p m → NatDegreeBoundedDegreeCond_2 S F (ξ • y) (ξ * e) p m
/-- 要求y'。 -/
def SubmDistCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y y' : A.M.F)
    (e e' p m : ℝ), NatDegreeBoundedDegreeCond_2 S F y e p m → dist y' y ≤ e' → NatDegreeBoundedDegreeCond_2 S F y' (e + e') p m
/-- 要求e'。 -/
def SubmCond_24 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m e' p' m' : ℝ), NatDegreeBoundedDegreeCond_2 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → NatDegreeBoundedDegreeCond_2 S F y e' p' m'
/-- 要求APF.L2F.comp。 -/
def SubmLipschitzWithCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : APF.L2F.PrimesPmin φ), LipschitzWith 1 φ →
    NatDegreeBoundedDegreeCond_2 S F y e p m → NatDegreeBoundedDegreeCond_2 S F (APF.L2F.comp φ hφ y) e p m
/-- 要求两项条件等条件同时成立。 -/
def SubmCondCond_2 : Prop :=
  SubmSubgroupEquivCond_4 ∧ MetricSpaceMulActionCond ∧ SubgroupEquivDisjointCond ∧ SubgroupEquivCardCond ∧ SubgroupEquivCond ∧ ArithCond_81 ∧
  NeZeroSubmCond_3 ∧ SubmSubgroupEquivCond_7 ∧ SubmPrimesCond_5 ∧ SubmCond_42 ∧ SubmCond_26 ∧ SubmDistCond ∧ SubmCond_24 ∧
      SubmLipschitzWithCond
end Arithmetic.E.UnivFilterH
end
end

/- P.M62582 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
/-- 清分母后证明该结论。 -/
theorem powBoundCastNonneg : ContainsSpecialLinearLamCond := by
  intro A d n S b C J t hN hB
  have hByEq_5 := hB.powBd9
  have hJ0Aux : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  obtain ⟨_, subIff_4, _⟩ := hB.hLe_6
  have hn0Aux : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20:ℝ) ≤ t := by linarith
  have ht1Aux : (1:ℝ) ≤ t := by linarith
  have ht0Aux : (0:ℝ) < t := by linarith
  have hPowEqBy_109 : t ^ 500 ≤ J := by
    have hb := hB.hBBd2
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hB.hPowLeJ_3
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hIdealEqBy _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have vAdd_7 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hMapDivEq_4 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hPowEqU : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have isLtAux_6 : (S.ratFuncSubmodule : ℝ) ≤ w ^ 6 := by
    rw [hN.ratFuncSubmodule, ← vAdd_7]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  have ht2Aux : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ ht1Aux (by norm_num)) hPowEqBy_109
  have hByEq_2 : S.lamBinEntropy_2 ≤ 5 * J ^ 5 := by
    have hR2Core : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
      calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) isLtAux_6 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hX : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (S.ratFuncSubmodule : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul ht2Aux hR2Core (by positivity) hJ0Aux
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJne : J ≠ 0 := hIdealEqBy.ne'
    show 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.TrdegOverCondition, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have htrAux : S.algIndepEqZero ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hMapDivEq_4]
    show Real.sqrt (8 * S.ratFuncSubmodule * S.η) ≤ _
    rw [hN.η, ← hwJ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hwne : w ≠ 0 := hw0.ne'
    calc 8 * (S.ratFuncSubmodule : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨hByEq_2, htrAux, ?_⟩
  intro p hp0 hp
  rw [hPowEqU] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have idealMembershipAddBound : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at idealMembershipAddBound; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ J := hPowEqBy_109
        _ = w ^ 24 := hwJ.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hPowEq_347 : 0 < w ^ 8 := by positivity
  have hPowEqOneLePow_32 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ ht1Aux
  have hPowEq_381 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hCastPos : 0 < q := by positivity
  have hByEq_278 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hq1Aux : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hByEq_278⟩ ⟨hCastPos.le, hByEq_278⟩ hp
  have mvPolyEval_43 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hInvLtOneOfOneLtEq : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwJ]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hCastPos) hInvLtOneOfOneLtEq
        _ ≤ t := hB.logBd7
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq1Aux
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 hq1Aux.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hq1Aux.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hCastPos.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.memOfValuationLeOne) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.memOfValuationLeOne]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have httAux : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left subIff_4 ht0Aux.le
    have hkeyAux : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hkeyAux hCastPos.le
    have hq2Aux : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hq2Aux]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hPowEq_347 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne)) ≤ S.lam / t ^ 6
  have hlam : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring
end Arithmetic.E.PairUpper
end
end

/- P.M59175 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 由m'推出PrimesCond。 -/
theorem primesCond_2 : PrimesCond := by
  intro A d n S m m' q q' h hm hqqCore
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 => hqqCore P hP (hq P hP logHt8)⟩
/-- 由线性关系推出PrimesCond_2。 -/
theorem hBHq : PrimesCond_2 := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
      exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHt8
    exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
/-- 逐步推得PrimesCardCond_5。 -/
theorem primesCard : PrimesCardCond_5 := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi => hr i hi P hP fun hPi =>
      logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
/-- 用反证法证明PrimesCardCond_6。 -/
theorem cardTransLt : PrimesCardCond_6 := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW logHt8⟩
/-- 化简后证明PrimesLogCond_6。 -/
theorem arithAux_110 : PrimesLogCond_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩
/-- 逐步推得基数的上界。 -/
theorem filterLeT_2 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (APF.Ultralimits.PrimesCard2.logBd26 P.2)
              (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h
/-- 用反证法证明PrimesLogCond_7。 -/
theorem filterLeDivIff : PrimesLogCond_7 := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHt8 => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [filterLeT_2 S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact logHt8 (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)
/-- 用外延性验证ExpIsUnitCond。 -/
theorem filterPrimes_3 : ExpIsUnitCond := by
  classical
  intro A d n S u T hu0 logNumberField_3
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHt8 => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (APF.Ultralimits.PrimesCard2.prBd hu0 logNumberField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left
end Arithmetic.E.PairUpper
end
end

/- P.M38895 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA
open APF.PPM (SubEqCases SmModules SuccH sgSub)
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 用幂运算定义SubmZModCarrier。 -/
def SubmZModCarrier (W : ResGeo.ResGG p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → MSS → ZMod (p ^ n)) → Matrix σ A (WittField p) →
      (σ × Fin n → ℝ≥0) → W.M.F
/-- 要求LinearIndependent。 -/
def OrthonormalCond {A σ : Type} (w : Matrix σ A (WittField p)) : Prop :=
  LinearIndependent (ResGeo.PFC p) fun α l => (w α l).coeff 0
/-- 按条件分段定义matrixAux_83。 -/
def matrixAux_83 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittField p)
    (w : Matrix σ A (WittField p)) :
    Matrix σ A (WittField p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0
/-- 按条件分段定义arithAllDegreesForm_4。 -/
def arithAllDegreesForm_4 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0
/-- 取onePointSubfield_2为(s.coeff 0 : ResGeo.PFC p)。 -/
def onePointSubfield_2 (s : WittField p) : OnePoint (ResGeo.PFC p) := (s.coeff 0 : ResGeo.PFC p)
variable {W : ResGeo.ResGG p} {n : ℕ}
/-- 汇集base、pull等数据。 -/
structure BaseSubmZModBotData (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a,
      LocU (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittField p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → OrthonormalCond w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittField p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → OrthonormalCond w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a b,
    LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) a b, LocU (fun ω α => Z α ω) → OrthonormalCond w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → OrthonormalCond w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a,
    LocU (fun ω α => Z α ω) → OrthonormalCond w → SubEqCases (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a
    (u : σ → WittField p), LocU (fun ω α => Z α ω) → OrthonormalCond w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  mvPDvdEval : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) a (α γ : σ) (i : ℕ) (χ : WittField p), α ≠ γ → LocU (fun ω α => Z α ω) →
        OrthonormalCond w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittField p) ^ i * χ) • w γ)) a = ξ Z w a
/-- 要求距离的上界。 -/
def SubmZModCond_21 (ξ : SubmZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a,
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → OrthonormalCond w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResGeo.H fun ω => Z α ω - Z' α ω)
/-- 要求和式的上界。 -/
def SubmZModCond_15 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : WittField p), LocU (fun ω α => Z α ω) → OrthonormalCond w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittField p))) →
    ∑ v, radius (ξ Z w a) * (radius (ξ Z w a) - dist (u v) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a)) -
        ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j)) ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (ξ Z (matrixAux_83 top bot s w) a)
/-- 要求和式的上界。 -/
def SubmZModCond_25 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix Bool A (WittField p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : WittField p), LocU (fun ω α => Z α ω) →
        OrthonormalCond w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittField p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p))
        (fun v => c v • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) (N v : WittField p) w)
            (arithAllDegreesForm_4 j))
        (onePointSubfield_2 s))
      ((∑ v, c v) • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) s w) (arithAllDegreesForm_4 j)) ≤
          √(2 * κ)
/-- 要求所需的E存在。 -/
def SubmZModCond_4 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (L : ∀ i, Matrix (τ i) σ (WittField p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → (∀ i, OrthonormalCond (L i)) →
    ∃ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ),
        (∀ y, PPM.isHomA hΦ (PPM.isHomA hΨ y) = y) ∧
        ∀ i, SuccH (PPM.isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε
/-- 按条件分段定义matrixAux_177。 -/
def matrixAux_177 {σ : Type} [DecidableEq σ] (β : σ) (z : WittField p) : Matrix Unit (σ × Bool) (WittField p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0
/-- 要求所需的b存在。 -/
def SubmZModCond_8 (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → MSS → ZMod (p ^ n)),
    LocU (fun ω α => E α ω) → ∃ b : SmModules ζ κ j E, ∀ β (z : WittField p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : WittField p,
      (WittVector.frobenius)^[D + j β] x = z →
        SuccH (sgSub (PPM.ofFnUnits (n := j β + 1) (fun y => ((b.X β).finsuppEqAdd y).map (b.logAbs β)) D x) •
            (((b.X β).finsuppEqAdd 0).map (b.logAbs β)).up)
          (ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)
/-- 汇集exact、matNeZero等数据。 -/
structure FibreTransport (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : PPM.ValMvP ζ κ
  matNeZero : BaseSubmZModBotData ζ ξ κ
  mod : SubmZModCond_21 ξ l
  evalEqMap : SubmZModCond_15 ξ κ
  fibre : SubmZModCond_25 ξ κ
  transport : SubmZModCond_4 ξ
  action : SubmZModCond_8 ζ ξ κ
/-- 要求所需的ζ存在。 -/
def LamCond_5 {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResGeo.ExpSr W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) →
    ∃ (ζ : BotCases W n) (ξ : SubmZModCarrier W n), SmOnePt ζ (PPM.zetaA η Λ) (PPM.zeta2 η Λ) lam ∧
      FibreTransport ζ ξ (PPM.zetaA η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        LocU (fun ω α => E α ω) →
        dist (ζ E a) (limNe 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * ResGeo.winMass η))
end Arithmetic.AllDegreesForm
end
end

/- P.M60383 -/
/- 估计高斯几何中各素数处的像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SmMask
variable (A : SmMask)
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def FamInter (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y R ∧ A.D y ≤ D
/-- 要求两项条件等条件同时成立。 -/
def BelowA (f : A.prodMes → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
/-- 汇集E、exIsFac等数据。 -/
structure SaturatedFil (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.SuppDeg k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
/-- 取fiber为C.E.rHBd ((s : A.F), 1)。 -/
def SaturatedFil.fiber {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (s : A.psIdl) :
    A.M.F :=
  C.E.rHBd ((s : A.F), 1)
end SmMask
/-- 要求两项条件等条件同时成立。 -/
def PrimePadicValNatCond (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
/-- 取对数定义logAux_6。 -/
def logAux_6 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))
variable (A : SmMask) (c : ℝ)
/-- 汇集box、sup等数据。 -/
structure BoxSupportMonomialScalarColumnData : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D ((APF.RMA.box (y) (z))) + c * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.StepGen U → A.StepGen U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)
/-- 汇集inv、evalBd等数据。 -/
structure PrimesSubgroupEquivPolyData : Prop where
  inv : ∀ (q : Nat.Primes) (g : APF.Ultralimits.sgEquiv) (n : A.X q),
      (∀ T, A.StepGen T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y
  evalBd : ∀ (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 →
    A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R →
      A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R → A.logAux_2 q n ((APF.RMA.box (y) (z))) ≤
        A.logAux_2 q n y + A.logAux_2 q n z + c * R * Real.log (2 * R)
  fromColsBound : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.StepGen S → A.StepGen T → 0 ≤
      A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4
  logPos : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 →
      A.IsFinGenerated y → BinFm.IntStep y R →
    0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)
  mvPEqLam : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonomial q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((APF.RMA.box (x) (Θ))))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ →
      BinFm.IntStep w R → BinFm.IntStep Θ R →
    0 < N → A.B.matrixSupportMonomial q (m • Θ) (m • w) ≤
        m * (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
/-- 汇集le、triA等数据。 -/
structure PrimesRk : Prop where
  le : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ normFinrank a * RLat.rel U U'
  triA : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10
  index : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.StepGen U → A.StepGen U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'
/-- 汇集cardAux_4、height等数据。 -/
structure CardInjectiveSupportMonomialPrimes : Prop where
  cardAux_4 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.SaturatedFil k R H N z)
  height : ∀ {k R H N z} (C : A.SaturatedFil k R H N z) (s : A.psIdl), (∀ v, s ≠ N v) → A.FamInter (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * localHeight s + 2 *
        (k * R) * logFinrank_2 A.F + logAux_6 c k R H) (C.fiber s)
  red : ∀ {k R H N z} (C : A.SaturatedFil k R H N z), ∃ (f : A.prodMes → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧ ∀ (P : A.prodMes) (s : A.psIdl),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittField P.1))) → dist (A.reduceFil P (C.fiber s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  mvP4 : ∀ {k R H N z} (C : A.SaturatedFil k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.fiber u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (radius (C.fiber u).negShift * (∑ v, radius (z v).negShift - radius (C.fiber u).negShift)) +
        (k + 1) * log7 c k R H
  step : ∀ {k R H N z} (C : A.SaturatedFil k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fiber 0))
          ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fiber ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.SaturatedFil k R H N z) (q : Nat.Primes) (s u : A.psIdl) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.fiber 0).step a) ((C.fiber s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.fiber 0) + logAux_6 c k R H
/-- 汇集nonneg、box等数据。 -/
structure ColumnAxioms : Prop where
  nonneg : 0 ≤ c
  box : BoxSupportMonomialScalarColumnData A c
  twist : PrimesSubgroupEquivPolyData A c
  len : PrimesRk A
  evalEqMap : CardInjectiveSupportMonomialPrimes A c
/-- 要求ColumnAxioms。 -/
def ModelCondCond_3 : Prop := ∀ A : SmMask, ColumnAxioms A 2000
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M45369 -/
/- 估计高斯几何中各素数处的像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 汇集c₀、bGt等数据。 -/
structure SubRead (A : SmMask) (n : ℕ) where
  c₀ : ℝ
  bGt : ColumnAxioms A c₀
  W : Finset A.prodMes
  pmin : ℕ
  memOfValuationLeOne : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ memOfValuationLeOne
  lam : ℝ≥0
  κ : ℝ
  hValueNonneg_3 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, FibreTransport (ζ P.1) (ξ P.1) κ lam
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η
/-- 取natDeg为∑ l, w α l * (v l : R)。 -/
def natDeg {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
/-- 要求v'等条件同时成立。 -/
def ValFinty {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
/-- 要求ValFinty等条件同时成立。 -/
def TopBotCond {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := ValFinty φ ∧ ∀ α v, natDeg w' α v = natDeg w α (φ v)
/-- 按条件分段定义matrixAux_31。 -/
def matrixAux_31 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
/-- 用幂运算定义FilterPrimesPrimes。 -/
abbrev FilterPrimesPrimes (A : SmMask) (n : ℕ) (P : A.prodMes) (𝒜 : Type) : Type := 𝒜 → MSS → ZMod ((P.1 : ℕ) ^ n)
/-- 要求OrthonormalCond。 -/
def MatrixCond_2 {A : SmMask} {𝒜 σ : Type} (P : A.prodMes) (w : σ → 𝒜 → A.psIdl) : Prop :=
  OrthonormalCond (Matrix.of fun α l => P.2 (w α l))
namespace SubRead
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 由比值定义card。 -/
def card : ℝ := S.W.card / A.dim
/-- 要求A.FamInter。 -/
def SmH (y : A.M.F) : Prop := A.FamInter S.ratFuncSubmodule S.TrdegOverCondition y
/-- 用幂运算定义lamBinEnt。 -/
def lamBinEnt : ℝ := 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2
/-- 由比值定义lamBinEntropy_2。 -/
def lamBinEntropy_2 : ℝ := 12 * (S.TrdegOverCondition + S.lamBinEnt) / S.η
/-- 由S.ratFuncSubmodule构造algIndepEqZero。 -/
def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
/-- 由S.lam构造binBd。 -/
def binBd (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.memOfValuationLeOne))
/-- 要求所需的B存在。 -/
def EvalGtNcard (m : ℝ) (q : A.prodMes → Prop) : Prop :=
  ∃ B : Finset A.prodMes, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 逐点定义mvPEqEval。 -/
def mvPEqEval (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (P : A.prodMes) (E : FilterPrimesPrimes A n P 𝒜) : (A.rkBd P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
/-- 要求所需的E存在。 -/
def GradedFam (Z : 𝒜 → sm16) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) Z E p
/-- 要求MatrixCond_2等条件同时成立。 -/
def MatrixCondZModCond (P : A.prodMes) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  MatrixCond_2 P w ∧ ∀ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) Z E p →
      dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e
/-- 要求S.EvalGtNcard。 -/
def SmBd (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => S.MatrixCondZModCond P Z w a y e p
/-- 要求所需的Γ存在。 -/
def SmBd2 (I : Finset MAI) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (x : (A.rkBd P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • x = x) ∧ (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.reduceFil P y) x ≤ e
/-- 要求所需的x存在。 -/
def NatDegreeBoundedDegreeCond_2 (F : 𝒜 → sm16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.rkBd P).M.F, (∀ h : APF.Ultralimits.sgEquiv, (∀ α, moveVar h (E α) = E α) → h • x = x) ∧ dist (A.reduceFil P y) x ≤ e
/-- 要求所需的E存在。 -/
def LeadInlCarrier (I : Finset MAI) (F : 𝒜 → sm16) (g : APF.Ultralimits.sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => moveVar g (E α) ω) (ResGeo.smSz I)
/-- 汇集box、inv等数据。 -/
structure SubgroupEquivBoxPminData (I : Finset MAI) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → APF.Ultralimits.sgEquiv) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ ((APF.RMA.box (y) (z)))
  inv : ∀ (g : APF.Ultralimits.sgEquiv) (y : A.M.F), E.UnivFilterH.DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.SmH y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * radius y.negShift + a₁ * ε
end SubRead
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 以求和定义sections。 -/
def sections (S : SubRead A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
/-- 逐点定义valLtOne。 -/
def valLtOne (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M43251 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 汇集mono、and等数据。 -/
structure MonoAndAllPData {A : SmMask} {n : ℕ} (S : SubRead A n) : Prop where
  mono : ∀ {m m' q q'}, S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
  and : ∀ {m m' q q'}, S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.prodMes → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) →
    S.EvalGtNcard (s.card * m) fun P => ∀ i ∈ s, r i P
  cardAux_4 : ∀ {m q}, S.EvalGtNcard m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
  hMulGt : ∀ {f g} {X ε : ℝ}, A.BelowA f g → PrimePadicValNatCond g X → 0 < ε →
      S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, PrimePadicValNatCond g X → 0 < ε → S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.psIdl) (X : ℝ), u ≠ 0 → normFinrank u ≤ X → S.EvalGtNcard (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.EvalGtNcard 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.psIdl) (X : ℝ), M ≠ 0 → normFinrank M ≤ X → S.EvalGtNcard (2 * X) fun P =>
    ∀ (u : A.psIdl) (G : ℕ), u ∣ M → normFinrank (u ^ G) = G * normFinrank u ∧ G * (normFinrank u - S.memOfValuationLeOne) ≤
        normFinrankPadicValInt P.1 (u ^ G)
/-- 要求MonoAndAllPData。 -/
def NumberFieldCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n), MonoAndAllPData S
/-- 要求对数非负。 -/
def NumberFieldExpCond_2 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ normFinrank x ∧
    normFinrank x ≤ localHeight x ∧
  localHeight (x * y) ≤ localHeight x + localHeight y ∧ localHeight (x + y) ≤ localHeight x + localHeight y + 1 ∧ localHeight (-x) = localHeight x ∧
           (y ≠ 0 → x ∣ y → normFinrank x ≤ normFinrank y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → localHeight (N : 𝓞 F) ≤ X) ∧ 0 ≤ logFinrank_2 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, localHeight (f i) ≤ X) →
    localHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ localHeight (∏ i, f i) ≤ Fintype.card ι * X
/-- 要求A.D的上界。 -/
def HtTransferA : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (y y' : A.M.F), S.SmH y → S.SmH y' →
  A.D ((APF.RMA.box (y) (y'))) ≤ A.D y + A.D y' + S.lamBinEnt ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.EvalGtNcard S.lamBinEntropy_2 fun P =>
      A.B.scalarIm P.1 y y' ≤ S.η ∧
    dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ≤ S.algIndepEqZero ∧
    dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧ cPair (A.reduceFil P y) (A.reduceFil P y') ≤
        cPair y y' + S.algIndepEqZero ^ 2 / 2
/-- 要求幂的上界。 -/
def ArithAllDegreesFormCond_12 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ valLtOne S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ valLtOne S a a = 0
/-- 汇集metric、fix等数据。 -/
structure MetricDistPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = valLtOne S a b ∧ radius (S.mvPEqEval w a P E) = valLtOne S a 0 ∧
      (S.mvPEqEval w a P E).mom1 = 0 ∧
    cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = sections S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : sgEquiv), (∀ α, moveVar h (E α) = E α) → h • S.mvPEqEval w a P E = S.mvPEqEval w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → MatrixCond_2 P (w ∘ f) ∧ S.mvPEqEval w a P E = S.mvPEqEval (w ∘ f) b P E
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl), SmLiftH top bot →
      MatrixCond_2 P (matrixAux_31 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤
        subMemL (fun j => a (bot β, j)) l) →
      S.mvPEqEval (matrixAux_31 top bot c w) a P E = S.mvPEqEval w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.mvPEqEval w a P E).truncate x) (S.mvPEqEval w a P E) ≤ 2 * valLtOne S a 0 ^ 2 / x
/-- 要求MetricDistPData。 -/
def TypCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜), P ∈ S.W → MatrixCond_2 P w → LocU (fun ω α => E α ω) →
      MetricDistPData S P w E
/-- 汇集opTgt、smul等数据。 -/
structure SubmDistSmulPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  opTgt : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.MatrixCondZModCond P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.MatrixCondZModCond P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.MatrixCondZModCond P Z w b y' e' p →
      dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ≤ t →
    S.MatrixCondZModCond P Z w (a + b) ((APF.RMA.box (y) (y'))) (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.psIdl) (g : APF.Ultralimits.sgEquiv)
    (p' : ℝ), (∀ α, Loc (Z α)) → saMvP (submAux_21 g Z) (eNNRealId φ Z') p' → TopBotCond φ w w' →
        S.MatrixCondZModCond P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.psIdl) (g : APF.Ultralimits.sgEquiv)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) Z E p) →
        saMvP (submAux_21 g (eNNRealId φ Z)) Z' p' →
    TopBotCond φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.MatrixCondZModCond P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.binBd (p + p' + p'')) p''
/-- 要求SubmDistSmulPData。 -/
def SubmDecCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.MatrixCondZModCond P Z w a y e p →
  SubmDistSmulPData S P Z w a y e p
/-- 要求SmMask等条件同时成立。 -/
def SubmFamCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (x : ℝ),
    LocMes Z z 0 →
  (∀ {A : SmMask} {n : ℕ} (S : SubRead A n), (∀ α, x ≤ z α) →
      S.GradedFam Z (2 * Fintype.card 𝒜 * Real.exp (n * S.memOfValuationLeOne - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
/-- 要求LocMes。 -/
def SubmElimCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → sm16) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → LocMes Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  LocMes (eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
/-- 要求距离的上界。 -/
def SubmFamCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.GradedFam Z p → S.SmH y → S.SmH y' →
  S.SmBd Z w a y e p m → S.SmBd Z w b y' e' p m' → m + m' + S.lamBinEntropy_2 < S.card →
  |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧ |cPair y.negShift y'.negShift - sections S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * valLtOne S b 0 + e' * (valLtOne S a 0 + 2 * e) + S.algIndepEqZero ^ 2 / 2 ∧ |radius y.negShift - valLtOne S a 0| ≤
        e ∧ |radius y - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
/-- 要求所需的x存在。 -/
def SubmCardCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.FamInter R (D i) (y i)) → Fintype.card ι * R ≤ S.ratFuncSubmodule → ∑ i, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) →
  ∃ x, A.FamInter (Fintype.card ι * R) (∑ i, (D i + S.lamBinEnt)) x ∧
    S.SmBd Z w (∑ i, a i) x (∑ i, (e i + S.algIndepEqZero)) p (m + Fintype.card ι * S.lamBinEntropy_2)
/-- 要求S.EvalGtNcard等条件同时成立。 -/
def PminInjectiveCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
  (s : A.psIdl) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤
      X → localHeight s + H + 1 ≤ T →
  S.EvalGtNcard (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : WittField P.1))) ∧ dist (A.reduceFil P (C.fiber s))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
/-- 要求S.SmBd。 -/
def SubmTopCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.SaturatedFil k R H N z) (s : A.psIdl) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (eNNRealLeMetric n S.κ (fun j => a (top β, j)) - eNNRealLeMetric n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤ X → localHeight s + H + 1 ≤ T →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ v, S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N v) w) a (z v) e p) →
  S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.fiber s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))
/-- 汇集rep、mono等数据。 -/
structure SubmRepMonoPData {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → sm16) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) a y e p m,
      S.SmBd F w a y e p m → S.NatDegreeBoundedDegreeCond_2 F y e p m
  mono : ∀ y e p m e' p' m', S.NatDegreeBoundedDegreeCond_2 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.NatDegreeBoundedDegreeCond_2 F y e' p' m'
  box : ∀ y y' e e' p m m', S.NatDegreeBoundedDegreeCond_2 F y e p m → S.NatDegreeBoundedDegreeCond_2 F y' e' p m' → S.SmH y → S.SmH y' →
    S.NatDegreeBoundedDegreeCond_2 F ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : L2F.PrimesPmin φ), LipschitzWith 1 φ → S.NatDegreeBoundedDegreeCond_2 F y e p m →
      S.NatDegreeBoundedDegreeCond_2 F (L2F.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : APF.Ultralimits.sgEquiv) y e p p' m, (∀ α, Loc (F α)) →
      saMvP (submAux_21 g F) (eNNRealId φ F) p' → ValFinty ψ →
    (∀ v, ψ (φ v) = v) → S.NatDegreeBoundedDegreeCond_2 F y e (p + p') m → S.NatDegreeBoundedDegreeCond_2 F (g⁻¹ • y) e p m
  sym : ∀ I (g : APF.Ultralimits.sgEquiv) y e p m m', S.NatDegreeBoundedDegreeCond_2 F y e p m → S.LeadInlCarrier I F g p m' →
      S.SmBd2 I (g • y) (2 * (radius y.negShift + e)) e (m + m')
/-- 要求SubmRepMonoPData。 -/
def SubmLocCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → sm16), SubmRepMonoPData S F
/-- 要求renamingGroup等条件同时成立。 -/
def SubmLocCond_4 : Prop := ∀ {K : Type} [Field K] (W : GsGeo K) {Γ : Type} (E : MSS → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • x = x) → (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) →
  (∀ h : APF.Ultralimits.sgEquiv, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : sgEquiv, Indep (moveVar g E) E →
    Indep (moveVar g' (ResGeo.pairV (moveVar g E) E)) (ResGeo.pairV (moveVar g E) E) →
        dist ((APF.RMA.box (x) (g • x))) (g' • ((APF.RMA.box (x) (g • x)))) ≤ √2 * δ
/-- 要求renamingGroup等条件同时成立。 -/
def SubgroupEquivCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (y : A.M.F)
    (δ e m : ℝ), S.SmH y → S.SmBd2 I y δ e m →
  (∃ g : APF.Ultralimits.sgEquiv, E.UnivFilterH.DisjointRenamingCond I g ∧ S.SmBd2 I ((APF.RMA.box (y) (g • y))) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : APF.Ultralimits.sgEquiv, dist y (h • y) ≤ 2 * δ + 2 * e + S.algIndepEqZero)
/-- 要求幂的上界。 -/
def SubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → APF.Ultralimits.sgEquiv) (a₀ a₁ a' μ : ℝ),
  S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamInter ρ D y →
  2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEnt) ≤ S.TrdegOverCondition → S.SmBd2 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.negShift + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algIndepEqZero)) + μ
/-- 要求乘积的上界。 -/
def PlaceMatrixCond : Prop := ∀ {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) (x x' T : L2F 𝔏) (c : ℝ),
  v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c → v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c →
  (v.b T (v.isUnitIffEval x) + v.b T (v.isUnitIffEval x')) / 2 - radius T.negShift * √(2 * c + radius x.negShift * √c) ≤
      v.b T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x')))))
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
