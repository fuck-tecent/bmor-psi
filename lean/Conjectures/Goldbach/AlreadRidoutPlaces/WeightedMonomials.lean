import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 按单项式的支集计算像，控制加权齐次子模。 -/

/- P.M49439 → P.AbcPolynomialMethod.WeightedBinaryForms.RangeImage
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
/-- 将两个权的线性组合写成指数对的次数公式。 原名 w439130.v447140.w851393.w461738。-/
theorem degreePair (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 枚举两变量的指数对，取加权次数等于给定值的有限集。 原名 w439130.v447140.w851393.w072106。-/
def weightIndices (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (Arithmetic.Roth.wt a b) d = u
/-- 在正权下，属于枚举集合恰好等于满足次数方程。 原名 w439130.v447140.w851393.w077032。-/
theorem memWeightIndices {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ weightIndices a b u ↔ Finsupp.weight (Arithmetic.Roth.wt a b) d = u := by
  unfold weightIndices
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [degreePair] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp
/-- 把齐次子空间表示为支撑限制在指定指数集的子空间。 原名 w439130.v447140.w851393.w338069。-/
theorem homogeneousSupport (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (Arithmetic.Roth.wt a b) u =
      restrictSupport K (↑(weightIndices a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, memWeightIndices ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (memWeightIndices ha hb d).1 (hs (mem_support_iff.2 hd))
/-- 指数集有限，因而每个齐次子空间有限维。 原名 w439130.v447140.w851393.w534817。-/
theorem homogeneousFinite (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (Arithmetic.Roth.wt a b) u) := by
  rw [homogeneousSupport K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)
/-- 齐次子空间的维数等于可用指数对的个数。 原名 w439130.v447140.w851393.w947041。-/
theorem homogeneousRank (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (Arithmetic.Roth.wt a b) u) = (weightIndices a b u).card := by
  rw [homogeneousSupport K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp
/-- 利用互素性限制第一指数低于给定界的解数。 原名 w439130.v447140.w851393.w013898。-/
theorem smallExponentCount {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((weightIndices a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (weightIndices a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [memWeightIndices ha hb, degreePair] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have hmodImpl : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, hmodImpl]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key
/-- 将大指数项平移到较低次数，其余项由小指数计数控制。 原名 w439130.v447140.w851393.w508892。-/
theorem shiftIndexCount {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (weightIndices a b w).card ≤ (weightIndices a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := weightIndices a b w) fun d => d 0 < n * b
  have hlt := smallExponentCount (w := w) (n := n) ha hb hab
  have hgeImpl : ((weightIndices a b w).filter fun d => ¬ d 0 < n * b).card ≤ (weightIndices a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [memWeightIndices ha hb, degreePair] at e
      rw [Finset.mem_coe, memWeightIndices ha hb, degreePair]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have l2A : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le l2A, heq]
  omega
/-- 在总权较低时直接用第一指数限制解的个数。 原名 w439130.v447140.w851393.w134591。-/
theorem lowDegreeCount {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (weightIndices a b w).card ≤ n := by
  have hallImpl : ((weightIndices a b w).filter fun d => d 0 < n * b) = weightIndices a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [memWeightIndices ha hb, degreePair] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← hallImpl]
  exact smallExponentCount ha hb hab
/-- 比较齐次空间的维数，构造检测因子幂整除性的线性映射。 原名 w439130.v447140.w851393.w805656。-/
theorem constructPowerTest : PowerTestMap := by
  intro p _ a b δ m w h ha hb hab hdivImpl listHeightLog hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' hdivImpl).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (PrimeClosure p) (Arithmetic.Roth.wt a b) w
  let I : Submodule (PrimeClosure p) (BinaryRing p) := (Ideal.span {h ^ m}).restrictScalars (PrimeClosure p)
  let matSm : Submodule (PrimeClosure p) V := I.comap V.subtype
  haveI : FiniteDimensional (PrimeClosure p) V := homogeneousFinite (PrimeClosure p) ha hb w
  have hV : Module.finrank (PrimeClosure p) V = (weightIndices a b w).card := homogeneousRank (PrimeClosure p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank matSm
  have hq : Module.finrank (PrimeClosure p) (V ⧸ matSm) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (PrimeClosure p) (Arithmetic.Roth.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (PrimeClosure p) V' := homogeneousFinite (PrimeClosure p) ha hb (w - n * b * a)
      have hmemV : ∀ g : V', h ^ m * (g : BinaryRing p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[PrimeClosure p] matSm :=
        LinearMap.codRestrict matSm
          (LinearMap.codRestrict V ((LinearMap.mulLeft (PrimeClosure p) (h ^ m)).comp V'.subtype) hmemV)
          (fun g => by
            simp only [matSm, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : BinaryRing p) = h ^ m * (g' : BinaryRing p) := congrArg (fun x : matSm => ((x : V) : BinaryRing p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m listHeightLog) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (PrimeClosure p) V' = (weightIndices a b (w - n * b * a)).card := homogeneousRank (PrimeClosure p) ha hb (w - n * b * a)
      have h3 := shiftIndexCount ha hb hab hw
      omega
    · have h3 := lowDegreeCount (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ matSm) →ₗ[PrimeClosure p] (Fin n → PrimeClosure p), Function.Injective j := by
    let e := (Module.finBasis (PrimeClosure p) (V ⧸ matSm)).equivFun
    let ext : (Fin (Module.finrank (PrimeClosure p) (V ⧸ matSm)) → PrimeClosure p) →ₗ[PrimeClosure p] (Fin n → PrimeClosure p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (PrimeClosure p) (V ⧸ matSm) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : BinaryRing p →ₗ[PrimeClosure p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (Arithmetic.Roth.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ matSm.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (matSm.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : matSm.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ matSm := by
    rw [← Submodule.ker_mkQ matSm, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : BinaryRing p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : BinaryRing p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M53451 → P.AbcPolynomialMethod.WeightedBinaryForms.Range
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 将递减等差数列之和的两倍写成项数乘首尾和。 原名 w439130.v447140.w851393.w580432。-/
theorem doubledProgression (c E T : ℕ) (h : c * T ≤ E) :
    2 * ((∑ j ∈ Finset.range (T + 1), (E - c * j) : ℕ) : ℤ) = (T + 1) * (2 * E - c * T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h' : c * T ≤ E := le_trans (Nat.mul_le_mul_left c (Nat.le_succ T)) h
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih h', Nat.cast_sub h]
    push_cast
    ring
/-- 合并行列式非零、整除和权上界，得到各因子的总阶估计。 原名 w439130.v447140.w851393.w076253。-/
theorem combineOrderBounds (divTwoMulTwoOfEven : JetNonzero) (divTwoMulTwoOfEven_4 : JetDivisible) (divTwoMulTwoOfEven_2 : JetWeight) (divTwoMulTwoOfEven_3 : CoprimeWeightSum) : OrderSumBound := by
  intro p _ a b E T r h om δ i Q ha hb hbpImpl hQ hdegImpl hPowEqPolynomial hiso hs pairInProof_27
  have hD := divTwoMulTwoOfEven p b T Q hb hbpImpl hQ hdegImpl hPowEqPolynomial
  obtain ⟨w, hDivTwoMulTwoOfEven, hValuationEqBy_2⟩ := divTwoMulTwoOfEven_2 p a b E T Q hiso
  let S : Fin r → ℕ := fun s => ∑ j ∈ Finset.range (T + 1), (i s - p * j)
  let m : Fin r → ℕ := fun s => S s - T * (T + 1) / 2
  have hdvd : ∀ s, h s ^ m s ∣ (jetMatrix p b T Q).det := by
    intro s
    by_cases hc : T * (T + 1) / 2 ≤ S s
    · exact divTwoMulTwoOfEven_4 p a b T (i s) (m s) (h s) (om s) Q (hs s).2.1 hdegImpl.le (hs s).2.2 (Nat.sub_add_cancel hc).le
    · have h0 : m s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hc)
      rw [h0, pow_zero]
      exact one_dvd _
  have hwt := divTwoMulTwoOfEven_3 p a b w r (jetMatrix p b T Q).det h δ m ha hb hD hDivTwoMulTwoOfEven (fun s => ⟨(hs s).1, hdvd s⟩) pairInProof_27
  have hE : p * (a + b) * T ≤ E := by
    by_contra hlt
    have h0 := (hiso T).2 (not_le.mp hlt)
    rw [← hdegImpl] at h0
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hper : ∀ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
      2 * ((δ s * m s : ℕ) : ℤ) := by
    intro s
    have logHeightLeFinrank : T * (T + 1) / 2 * 2 = T * (T + 1) := Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self T)
    have h1 : 2 * S s ≤ 2 * m s + T * (T + 1) := by
      show 2 * S s ≤ 2 * (S s - T * (T + 1) / 2) + T * (T + 1)
      generalize T * (T + 1) = K at logHeightLeFinrank ⊢
      omega
    have h2 : 2 * (S s : ℤ) ≤ 2 * (m s : ℤ) + T * (T + 1) := by exact_mod_cast h1
    have hS : ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) = ((S s : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    rw [hS]
    push_cast
    have hδ : (0 : ℤ) ≤ δ s := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (S s : ℤ) - T * (T + 1) ≤ 2 * (m s : ℤ) by linarith) hδ]
  calc ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1))
      ≤ ∑ s, 2 * ((δ s * m s : ℕ) : ℤ) := Finset.sum_le_sum fun s _ => hper s
    _ = 2 * ((∑ s, δ s * m s : ℕ) : ℤ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 2 * (w : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hwt
    _ ≤ 2 * ((∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hValuationEqBy_2
    _ = (T + 1) * (2 * E - p * (a + b) * T) := by
      rw [doubledProgression _ _ _ hE]
      push_cast
      ring
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M54191 → P.AbcPolynomialMethod.WeightedBinaryForms.InductionOnEmpty
   直接导入 P.M53251、Q.M94296。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
/-- 与每个因子互素即与其有限乘积互素。 原名 w439130.v447140.w851393.w528136。-/
private theorem coprimeProduct {α ι : Type*} [CommMonoid α] [DecompositionMonoid α] (x : α)
    (y : ι → α) (S : Finset ι) (hy : ∀ s ∈ S, IsRelPrime x (y s)) : IsRelPrime x (∏ s ∈ S, y s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isRelPrime_one_right
  | @insert t S htS ih =>
    rw [Finset.prod_insert htS]
    exact (hy t (Finset.mem_insert_self t S)).mul_right (ih fun s hs => hy s (Finset.mem_insert_of_mem hs))
/-- 非零齐次乘积的次数不小于其齐次因子的次数。 原名 w439130.v447140.w851393.w133005。-/
private theorem factorWeightBound {σ K : Type*} [Field K] {w : σ → ℕ} {P g : MvPolynomial σ K} {D n : ℕ}
    (hP : P.IsWeightedHomogeneous w D) (hf : (P * g).IsWeightedHomogeneous w n) (h0 : P * g ≠ 0) :
    D ≤ n := by
  classical
  have hP0 : P ≠ 0 := left_ne_zero_of_mul h0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨v, hvAux⟩ := MvPolynomial.ne_zero_iff.1 hg0
  have hc0 : weightedHomogeneousComponent w (Finsupp.weight w v) g ≠ 0 := by
    intro e
    have e' := WVD.coeff35 v e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, WVD.hahnEqPS] at e'
    exact hvAux e'
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 (mul_ne_zero hP0 hc0)
  have key : (P * weightedHomogeneousComponent w (Finsupp.weight w v) g).coeff d =
      if Finsupp.weight w d = D + Finsupp.weight w v then (P * g).coeff d else 0 := by
    rw [coeff_mul, coeff_mul]
    split_ifs with hDistBound_9
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · rfl
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul, zero_mul]
        · exfalso
          apply hk
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
    · refine Finset.sum_eq_zero (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul]
        · exfalso
          apply hDistBound_9
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
      · rw [mul_zero]
  rw [key] at hd
  split_ifs at hd with hDistBound_9
  · have := hf hd
    omega
  · exact absurd rfl hd
/-- 合并互素因子的幂，再比较它们的总权与原式的权。 原名 w439130.v447140.w851393.w224443。-/
theorem sumOfFactorWeights : CoprimeWeightSum := by
  intro p _ a b w r f h δ m _ _ rEqZero hf hh hrel
  classical
  have hdivImpl : ∀ S : Finset (Fin r), ∏ s ∈ S, h s ^ m s ∣ f := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact one_dvd f
    | @insert t S htS ih =>
      rw [Finset.prod_insert htS]
      refine IsRelPrime.mul_dvd ?_ (hh t).2 ih
      refine coprimeProduct _ _ _ (fun s hs => ?_)
      have htsImpl : t ≠ s := fun e => htS (e ▸ hs)
      exact (hrel htsImpl).pow_left.pow_right
  obtain ⟨g, hg⟩ := hdivImpl Finset.univ
  have hP : (∏ s, h s ^ m s).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (∑ s, δ s * m s) :=
    IsWeightedHomogeneous.prod Finset.univ (fun s => h s ^ m s) (fun s => δ s * m s) (fun s _ => by
      have := ((hh s).1).pow (m s)
      rwa [smul_eq_mul, mul_comm] at this)
  rw [hg] at hf rEqZero
  exact factorWeightBound hP hf rEqZero
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M65731 → P.AbcPolynomialMethod.WeightedBinaryForms.HgoodPos
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime]
/-- 以素数约化整数点处使用的齐次式并保持其权。 原名 w439130.v447140.w851393.w470107。-/
theorem reduceAtPoint {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ d) :
    (reduceForm p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [reduceForm, coeff_map, h0, map_zero]
/-- 点二项式按两权之积齐次。 原名 w439130.v447140.w851393.w452749。-/
theorem pointFormWeight (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (pointBinomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic.Roth.wt]
  rw [pointBinomial, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2
/-- 以齐次常系数相乘时，总权增加该系数的权。 原名 w439130.v447140.w851393.w493172。-/
theorem multiplyWeighted {a b E w : ℕ} {g : BinaryRing p} {f : AuxPoly p}
    (hg : g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) (hf : WeightedCoeffs p a b E f) :
    WeightedCoeffs p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega
/-- 总权低于第一变量权时，扭曲导数恒为零。 原名 w439130.v447140.w851393.w802563。-/
theorem twistVanishes {a b E : ℕ} (ha : 0 < a) {f : AuxPoly p} (hf : WeightedCoeffs p a b E f) (hE : E < a) :
    twistedDeriv p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : BinaryRing p, pderiv 0 q = 0 → twistedDeriv p b (Polynomial.C q) = 0 := by
    intro q hq0Impl
    rw [twistedDeriv, Polynomial.sum_C_index (by simp), hq0Impl, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd
/-- 计算迭代扭曲求导后的系数总权。 原名 w439130.v447140.w851393.w517074。-/
private theorem twistWeightAfter (hN : DerivationRules) {a b E : ℕ} {f : AuxPoly p} (hf : WeightedCoeffs p a b E f) (k : ℕ) :
    WeightedCoeffs p a b (E - k * a) ((twistedDeriv p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih
/-- 迭代扭曲求导后的一元次数不超过原次数。 原名 w439130.v447140.w851393.w122335。-/
theorem twistDegreeAfter (hN : DerivationRules) (b : ℕ) (f : AuxPoly p) (k : ℕ) :
    ((twistedDeriv p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih
/-- 每迭代一次扭曲导数，阶的下界最多减少一。 原名 w439130.v447140.w851393.w749205。-/
theorem orderAfterTwist (hI : OrderDerivative) {a b r : ℕ} {h : BinaryRing p} {om Q : AuxPoly p} (hom : AdaptedLinear p a b h om)
    (hQ : OrderAtLeast p a b h om r Q) (k : ℕ) : OrderAtLeast p a b h om (r - k) ((twistedDeriv p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih
/-- 约化二元式后按整数点的像求值，得到原点值的像。 原名 w439130.v447140.w851393.w851926。-/
theorem reducedPointEval (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : PrimeClosure p)) (reduceForm p Φ) = ((eval x Φ : ℤ) : PrimeClosure p) := by
  rw [reduceForm, eval_map]
  have := eval₂_comp_left (Int.castRingHom (PrimeClosure p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm
end
/-- 在次数和阶的约束下，取得满足总权界且点值非零的辅助多项式。 原名 w439130.v447140.w851393.w058636。-/
theorem nonvanishingAuxiliary (dvdMulOfDvdRight : WeightProductDvd) (isWeightedHomogeneous_44 : ParameterEstimate) (isWeightedHomogeneous_51 : AuxiliaryExistence) (isWeightedHomogeneous_49 : OrderSumBound)
    (primeCondition_30 : OrderZero) (primeCondition_29 : OrderDerivative) (isWeightedHomogeneous_48 : OrderFactor) (isWeightedHomogeneous_52 : ExactOrderNonzero) (isWeightedHomogeneous_35 : DerivationRules)
    (isWeightedHomogeneous_47 : DirectionAdapted) (isWeightedHomogeneous_53 : PointAdapted) (isWeightedHomogeneous_54 : PointCoprime) (isWeightedHomogeneous_42 : EvalConstantLaw) (isWeightedHomogeneous_37 : BaseCoordinateLaw) : AuxiliaryNonzero := by
  intro p _ a b δ ν l m Φ x hΦ hgood hν hPBound hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := dvdMulOfDvdRight a b δ Φ hΦ
  have integerInProof_21 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hbpImpl : b < p := by have := hΦ.factorialBound; omega
  have hMulEqLtOfLeOfLt : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.factorialBound; omega) hdvd) integerInProof_21
  have hMulNeZeroIffIdentity : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have mvPowerSeriesConstantCoeff_4 : reduceForm p Φ ≠ 0 := hgood.1.ne_zero
  obtain ⟨T, E, hPowEqFieldSimp_2, hcountImpl, hHcell_2⟩ := isWeightedHomogeneous_44 a b δ ν p ha hΦ.le hΦ.isRelPrimeBind hΦ.factorialBound hdvd hν hPBound
  obtain ⟨Q₁, hQ₁, hCells_13, hNatDegreeIdentity_5, hPullEqIndep⟩ :=
    isWeightedHomogeneous_51 p a b δ E T ν l m Φ ha hb hΦ.isRelPrimeBind hdvd integerInProof_21 hΦ.iso mvPowerSeriesConstantCoeff_4 hrel hdir hcountImpl
  have hIsoIdentity := isWeightedHomogeneous_47 p a b δ Φ l m hΦ.iso hrel hdir
  have hIsWeightedHomogeneous_2 := isWeightedHomogeneous_53 p a b x ha hb hΦ.isRelPrimeBind hMulEqLtOfLeOfLt hMulNeZeroIffIdentity
  have hHgoodIdentity_2 := isWeightedHomogeneous_54 p a b δ Φ x hΦ hgood integerInProof_21 hx
  obtain ⟨i, lamBound_5, hHomogeneousIdentity, hLamBound_15⟩ : ∃ i, i ≤ p - 1 ∧
      OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (primeCondition_30 p a b _ _ Q₁ hIsWeightedHomogeneous_2),
      fun k hk hknImpl => Nat.findGreatest_is_greatest (P := P) hk hknImpl⟩
  have hTleImpl : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.factorialBound; omega)
    omega
  have hPowEqPolynomial : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hDy := isWeightedHomogeneous_49 p a b E Q₁.natDegree 2 ![reduceForm p Φ, reduceForm p (pointBinomial a b x)]
    ![directionalLinear p a b l m Φ, firstLinear p b (pointBinomial a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb hbpImpl hQ₁ rfl hPowEqPolynomial hCells_13
    (Fin.forall_fin_two.mpr ⟨⟨reduceAtPoint hΦ.iso, hIsoIdentity, hPullEqIndep⟩,
      ⟨reduceAtPoint (pointFormWeight a b x), hIsWeightedHomogeneous_2, hHomogeneousIdentity⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact hHgoodIdentity_2.symm
      · exact hHgoodIdentity_2
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hDy
  obtain ⟨hi1, hEb⟩ := hHcell_2 Q₁.natDegree i hNatDegreeIdentity_5 hDy
  have hnot : ¬ OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) (i + 1) Q₁ :=
    hLamBound_15 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := isWeightedHomogeneous_52 p a b E i x Q₁ ha hb hΦ.isRelPrimeBind hMulEqLtOfLeOfLt hMulNeZeroIffIdentity hCells_13 hi1 hHomogeneousIdentity hnot
  have hzeroImpl : ∀ f : AuxPoly p, f = 0 → evalAux p a b x f = 0 := by
    intro f hf
    have := isWeightedHomogeneous_42 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have hMulEqBy_141 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have hmodImpl : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (twistedDeriv p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact twistVanishes ha (twistWeightAfter isWeightedHomogeneous_35 hCells_13 (E / a)) hmodImpl
    have hSumPolynomialIdentity : twistedDeriv p b 0 = 0 := by
      have h := (isWeightedHomogeneous_35 p a b 0 0 0).2.2.2
      simpa using h
    have : (twistedDeriv p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed hSumPolynomialIdentity _
    exact hz (hzeroImpl _ this)
  refine ⟨Polynomial.C (reduceForm p Φ ^ i) * (twistedDeriv p b)^[i] Q₁, E - i * a + i * δ, T, ?_, hPowEqFieldSimp_2, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (twistDegreeAfter isWeightedHomogeneous_35 b Q₁ i) hNatDegreeIdentity_5)
  · have hw := (reduceAtPoint (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact multiplyWeighted hw (twistWeightAfter isWeightedHomogeneous_35 hCells_13 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.factorialBound; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact hEb
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := orderAfterTwist primeCondition_29 hIsoIdentity hPullEqIndep i
    have h2 := isWeightedHomogeneous_48 p a b (p * ν - i) i (reduceForm p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : evalAux p a b x (Polynomial.C (reduceForm p Φ ^ i)) ≠ 0 := by
      rw [isWeightedHomogeneous_42, map_pow, reducedPointEval]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (PrimeClosure p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : evalAux p a b x (Polynomial.C (reduceForm p Φ ^ i) * (twistedDeriv p b)^[i] Q₁) =
        evalAux p a b x (Polynomial.C (reduceForm p Φ ^ i)) * evalAux p a b x ((twistedDeriv p b)^[i] Q₁) := by
      simp only [evalAux, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M70931 → P.AbcPolynomialMethod.WeightedBinaryForms.OfCoords
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}
/-- 利用自然数等式调整齐次次数。 原名 w439130.v447140.w851393.w370928。-/
theorem adjustDegree {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h
/-- 零式可以视为任意指定次数的齐次式。 原名 w439130.v447140.w851393.w138917。-/
theorem zeroAtDegree {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd
/-- 同一齐次分量对有限求和封闭。 原名 w439130.v447140.w851393.w706588。-/
theorem addAtDegree {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
/-- 同一齐次分量对减法封闭。 原名 w439130.v447140.w851393.w860570。-/
theorem subtractAtDegree {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
/-- 加权齐次性在取负后保持。 原名 w439130.v447140.w851393.w726848。-/
theorem negateAtDegree {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
/-- 齐次式乘常数仍在同一分量内。 原名 w439130.v447140.w851393.w925668。-/
theorem scaleAtDegree {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
/-- 改变系数环时保留给定齐次分量。 原名 w439130.v447140.w851393.w696572。-/
theorem componentMap {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
/-- 偏导属于次数扣除相应变量权的分量。 原名 w439130.v447140.w851393.w468011。-/
theorem componentPartial {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 同时扩大各变量的指数使齐次次数同比例增加。 原名 w439130.v447140.w851393.w814171。-/
theorem componentExpand (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine addAtDegree _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]
end Weights
/-- 按两个坐标计算指数的总权。 原名 w439130.v447140.w851393.w173535。-/
theorem coordinateWeight (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 坐标构造中误差项的权是原权的 p 倍。 原名 w439130.v447140.w851393.w734164。-/
theorem coordinateErrorWeight (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobeniusError p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    subtractAtDegree (componentExpand p h) (by simpa using h.pow p)
  unfold frobeniusError
  exact addAtDegree _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
section Expansion
variable {R : Type*} [CommRing R]
/-- 用二项式系数计算清除分母后按一次式展开的第 j 项。 原名 w439130.v447140.w851393.w390608。-/
def shiftCoeff (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)
/-- 超过截断次数的移位系数为零。 原名 w439130.v447140.w851393.w768646。-/
theorem shiftCoeffAbove {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : shiftCoeff T u v Q j = 0 := by
  unfold shiftCoeff
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp
/-- 乘入斜率的幂后，按给定一次式的各次幂展开原式。 原名 w439130.v447140.w851393.w886368。-/
theorem shiftExpansion {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (shiftCoeff T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have hiTImpl : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hiTImpl]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftCoeff, map_sum, Finset.sum_mul]
/-- 把取移位系数写成关于原多项式的线性映射。 原名 w439130.v447140.w851393.w771718。-/
def shiftCoeffMap (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := shiftCoeff T u v Q j
  map_add' Q₁ Q₂ := by simp only [shiftCoeff, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [shiftCoeff, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
end Expansion
section isWeightedHomogeneous_56
variable (p : ℕ) [Fact p.Prime]
/-- 将方向偏导的 p 次幂展开为两个偏导幂的线性组合。 原名 w439130.v447140.w851393.w876217。-/
theorem coordinateDirectionPower (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    directional p l m Ψ ^ p = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Ψ) ^ p +
      C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Ψ) ^ p := by
  have : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (PrimeClosure p) t) : BinaryRing p) ^ p = C (algebraMap (ZMod p) (PrimeClosure p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [directional, add_pow_char, mul_pow, mul_pow, hc, hc]
/-- 展开方向辅助式的一次项和常数项。 原名 w439130.v447140.w851393.w230363。-/
theorem directionCoefficients (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    directionalLinear p a b l m Ψ = Polynomial.C (directional p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Ψ) -
        C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Ψ)) := by
  rw [coordinateDirectionPower]
  simp only [directionalLinear, firstLinear, secondLinear, map_add, map_sub, map_mul]
  ring
/-- 为方向辅助式的两系数选取相应的齐次次数。 原名 w439130.v447140.w851393.w011614。-/
theorem coefficientWeights {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (hcaseImpl : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (directional p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) g ∧
      (C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
        C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ)).IsWeightedHomogeneous
          (Arithmetic.Roth.wt a b) (p * g + p * (a + b)) := by
  have hP : (reduceForm p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := componentMap _ hΦ
  have hX : (pderiv 0 (reduceForm p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ - a) := by
    simpa [Arithmetic.Roth.wt] using componentPartial hP 0
  have hY : (pderiv 1 (reduceForm p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ - b) := by
    simpa [Arithmetic.Roth.wt] using componentPartial hP 1
  have hc : (reduceError p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * δ) :=
    componentMap _ (coordinateErrorWeight p hΦ)
  have hA : (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * b + p * δ) :=
    adjustDegree
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 1).pow p)).mul hc)
      (by simp [Arithmetic.Roth.wt])
  have hB : (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * a + p * δ) :=
    adjustDegree
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 0).pow p)).mul hc)
      (by simp [Arithmetic.Roth.wt])
  rcases hcaseImpl with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [directional]
      exact (scaleAtDegree hX _).add
        (scaleAtDegree (adjustDegree hY (by rw [hab])) _)
    · refine subtractAtDegree
        (scaleAtDegree (adjustDegree hA ?_) _)
        (scaleAtDegree (adjustDegree hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [directional]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact scaleAtDegree hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact negateAtDegree (scaleAtDegree
          (adjustDegree hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [directional]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact scaleAtDegree hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact scaleAtDegree (adjustDegree hA (by zify [ha]; ring)) _
/-- 两权均正时，零权非零多项式为单位。 原名 w439130.v447140.w851393.w316241。-/
theorem weightZeroUnit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : BinaryRing p}
    (hh : h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) 0) (hNeInProof : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [coordinateWeight] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => hNeInProof (by rw [hC, h0, map_zero])).map C
/-- 将两个自然数组合成二元单项式的指数。 原名 w439130.v447140.w851393.w986759。-/
def exponentPair (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2
/-- 从二元指数可分别读回两个自然数。 原名 w439130.v447140.w851393.w264020。-/
theorem exponentPairInjective : Function.Injective exponentPair := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [exponentPair] at h0 h1
  exact Prod.ext h0 h1
/-- 枚举总权预算下可用于第 j 个系数的指数对。 原名 w439130.v447140.w851393.w005356。-/
def coefficientIndices (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅
/-- 按一元次数和允许的指数对排列辅助多项式的标量坐标。 原名 w439130.v447140.w851393.w067722。-/
abbrev AuxCoordinates (a b E T : ℕ) : Type := (j : Fin (T + 1)) → coefficientIndices p a b E j → PrimeClosure p
/-- 将第 j 组坐标按指数对求和得到相应二元式。 原名 w439130.v447140.w851393.w346163。-/
def formFromCoords (a b E T : ℕ) (f : AuxCoordinates p a b E T) (j : Fin (T + 1)) : BinaryRing p :=
  ∑ q : coefficientIndices p a b E j, monomial (exponentPair q.1) (f j q)
/-- 用各组坐标装配辅助多项式并给出线性映射。 原名 w439130.v447140.w851393.w430494。-/
def ofCoords (a b E T : ℕ) : AuxCoordinates p a b E T →ₗ[PrimeClosure p] AuxPoly p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (formFromCoords p a b E T f j)
  map_add' f g := by simp [formFromCoords, Finset.sum_add_distrib]
  map_smul' c f := by simp [formFromCoords, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]
variable {p}
/-- 取装配后的第 j 个系数得到第 j 组所表示的二元式。 原名 w439130.v447140.w851393.w831960。-/
theorem ofCoordsCoeff {a b E T : ℕ} (f : AuxCoordinates p a b E T) (j : Fin (T + 1)) :
    (ofCoords p a b E T f).coeff j = formFromCoords p a b E T f j := by
  simp only [ofCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h
/-- 超过给定次数上界的系数一律为零。 原名 w439130.v447140.w851393.w510826。-/
theorem ofCoordsAbove {a b E T : ℕ} (f : AuxCoordinates p a b E T) {j : ℕ} (hj : T < j) :
    (ofCoords p a b E T f).coeff j = 0 := by
  simp only [ofCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
/-- 坐标所允许的指数保证逐系数的齐次约束。 原名 w439130.v447140.w851393.w342050。-/
theorem ofCoordsWeights {a b E T : ℕ} (f : AuxCoordinates p a b E T) : WeightedCoeffs p a b E (ofCoords p a b E T f) := by
  intro j
  by_cases hjT : j < T + 1
  · have hc : (ofCoords p a b E T f).coeff j = formFromCoords p a b E T f ⟨j, hjT⟩ := ofCoordsCoeff f ⟨j, hjT⟩
    rw [hc]
    constructor
    · refine addAtDegree _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold coefficientIndices at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [coordinateWeight, ← hq.2]
        simp [exponentPair, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold coefficientIndices at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [ofCoordsAbove f (by omega)]
    exact ⟨zeroAtDegree rfl _, fun _ => rfl⟩
/-- 利用高次系数消失控制装配后的一元次数。 原名 w439130.v447140.w851393.w793953。-/
theorem ofCoordsDegree {a b E T : ℕ} (f : AuxCoordinates p a b E T) : (ofCoords p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => ofCoordsAbove f (by exact_mod_cast hj)
/-- 指数对的单射性保证非零坐标给出非零辅助式。 原名 w439130.v447140.w851393.w621943。-/
theorem ofCoordsNonzero {a b E T : ℕ} {f : AuxCoordinates p a b E T} (hf : f ≠ 0) : ofCoords p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : AuxPoly p => (P.coeff j).coeff (exponentPair q.1)) h0
  simp only [ofCoordsCoeff, Polynomial.coeff_zero, MvPolynomial.coeff_zero, formFromCoords, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (exponentPairInjective he))]
  · intro h
    exact absurd (Finset.mem_univ q) h
/-- 将坐标空间的维数写为各次数的指数对个数之和。 原名 w439130.v447140.w851393.w589988。-/
theorem coordinateRank (a b E T : ℕ) : Module.finrank (PrimeClosure p) (AuxCoordinates p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then weightCount a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (coefficientIndices p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coefficientIndices weightCount
  split_ifs <;> simp
/-- 计算清除分母后各移位系数的加权次数。 原名 w439130.v447140.w851393.w039758。-/
theorem shiftCoeffWeight {a b E T isUnitInProof j : ℕ} {u v : BinaryRing p} {Q : AuxPoly p} (hQ : WeightedCoeffs p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof)
    (hvAux : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b))) (hj : j ≤ T) :
    (shiftCoeff T u v Q j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E + T * isUnitInProof - j * (isUnitInProof + p * (a + b))) := by
  unfold shiftCoeff
  refine addAtDegree _ _ fun i hi => ?_
  have hiTImpl : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact zeroAtDegree (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact zeroAtDegree (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : BinaryRing p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) 0 := by
    rw [← map_natCast (C : PrimeClosure p →+* BinaryRing p)]
    exact isWeightedHomogeneous_C _ _
  refine adjustDegree ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((negateAtDegree hvAux).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * isUnitInProof ≤ T * isUnitInProof := Nat.mul_le_mul_right isUnitInProof hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (isUnitInProof + p * (a + b)) ≤ E + T * isUnitInProof := by nlinarith
  zify [hE, hiTImpl, hji, h3]
  ring
end isWeightedHomogeneous_56
/-- 当目标空间维数较小时，线性映射的核含非零向量。 原名 w439130.v447140.w851393.w107306。-/
theorem kernelWitness {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩
/-- 比较可选坐标和整除约束的维数，构造非零辅助多项式。 原名 w439130.v447140.w851393.w703753。-/
theorem auxiliaryByDimension (isWeightedHomogeneous_50 : PowerTestMap) (isWeightedHomogeneous_45 : ShiftedCoeffWeights) (isWeightedHomogeneous_46 : ShiftedCoeffFactors) : AuxiliaryExistence := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ hNeInProof hrel hcaseImpl hcountImpl
  have hh : (reduceForm p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := componentMap _ hΦ
  have hlt : Module.finrank (PrimeClosure p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → PrimeClosure p) <
      Module.finrank (PrimeClosure p) (AuxCoordinates p a b E T) := by
    rw [coordinateRank, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact hcountImpl
  by_cases hu : IsUnit (reduceForm p Φ)
  · obtain ⟨f, hf, -⟩ := kernelWitness
      (0 : AuxCoordinates p a b E T →ₗ[PrimeClosure p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → PrimeClosure p)) hlt
    exact ⟨ofCoords p a b E T f, ofCoordsNonzero hf, ofCoordsWeights f, ofCoordsDegree f,
      0, 0, 0, fun _ => 0, zeroAtDegree rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (weightZeroUnit p ha hb (h0 ▸ hh) hNeInProof)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have hAddStrictBound_2 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have hLeTransIdentity_47 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, hvAux⟩ := coefficientWeights p l m hΦ hAddStrictBound_2 hLeTransIdentity_47 hcaseImpl
  rw [directionCoefficients]
  have hugImpl : (directional p l m Φ ^ p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * g) := by
    simpa using hg.pow p
  have hEvalIdentity_2 : IsRelPrime (directional p l m Φ ^ p) (reduceForm p Φ) := hrel.pow_left
  generalize directional p l m Φ ^ p = u at hugImpl hEvalIdentity_2 ⊢
  generalize (C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
    C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ)) = v at hvAux ⊢
  choose L hL using fun j : Fin (T + 1) => isWeightedHomogeneous_50 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (reduceForm p Φ) ha hb hab hdvd hNeInProof hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((shiftCoeffMap T u v j).restrictScalars (PrimeClosure p)).comp (ofCoords p a b E T))
  obtain ⟨f, hf, hF⟩ := kernelWitness F hlt
  refine ⟨ofCoords p a b E T f, ofCoordsNonzero hf, ofCoordsWeights f, ofCoordsDegree f,
    u ^ T, T * (p * g), T, fun j => shiftCoeff T u v (ofCoords p a b E T f) j,
    by simpa using hugImpl.pow T, hEvalIdentity_2.pow_left, fun j => ?_,
    shiftExpansion u v (ofCoordsDegree f)⟩
  beta_reduce
  by_cases hjT : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (shiftCoeffWeight (ofCoordsWeights f) hugImpl hvAux hjT) hz
    rw [← mul_tsub]
    exact this
  · rw [shiftCoeffAbove (by omega)]
    exact dvd_zero _
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M74201 → P.AbcPolynomialMethod.WeightedBinaryForms.HabHw
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
variable {p : ℕ} [Fact p.Prime]
/-- 整数的像被素数次幂映射固定。 原名 w439130.v447140.w851393.w839749。-/
private theorem intFixedByPower {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]
/-- 自然数的像被素数次幂映射固定。 原名 w439130.v447140.w851393.w419542。-/
private theorem natFixedByPower {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := intFixedByPower (p := p) (R := R) (n : ℤ)
  simpa using h
/-- 换方向时，约化保留原多项式的权。 原名 w439130.v447140.w851393.w324784。-/
private theorem changeDirectionReduce {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (reduceForm p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [reduceForm, coeff_map, h0]
/-- 求偏导后按对应变量的权调整次数。 原名 w439130.v447140.w851393.w460279。-/
private theorem changeDirectionPartial {w : Fin 2 → ℕ} {φ : BinaryRing p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 乘以方向系数保持加权次数。 原名 w439130.v447140.w851393.w877764。-/
private theorem changeDirectionScale {w : Fin 2 → ℕ} {φ : BinaryRing p} {δ : ℕ} (c : PrimeClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)
/-- 合适的方向组合仍为加权齐次式。 原名 w439130.v447140.w851393.w224781。-/
private theorem homogeneousDirection {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (directional p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w := by
  have h0 := changeDirectionPartial (changeDirectionReduce (p := p) hΦ) 0
  have h1 := changeDirectionPartial (changeDirectionReduce (p := p) hΦ) 1
  have e0 : Arithmetic.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (changeDirectionScale _ h0).add (changeDirectionScale _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : directional p 0 m Φ = C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Φ) := by simp [directional]
      rw [this]
      exact changeDirectionScale _ h1
    · refine ⟨δ - a, ?_⟩
      have : directional p l 0 Φ = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Φ) := by simp [directional]
      rw [this]
      exact changeDirectionScale _ h0
/-- 在特征 p 下把方向偏导的幂分配到两项偏导上。 原名 w439130.v447140.w851393.w995517。-/
private theorem directionalPower (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    directional p l m Φ ^ p = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Φ) ^ p +
      C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Φ) ^ p := by
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (algebraMap (PrimeClosure p) (BinaryRing p)).injective p
  rw [directional, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (PrimeClosure p)),
    ← map_pow (algebraMap (ZMod p) (PrimeClosure p)), ZMod.pow_card, ZMod.pow_card]
/-- 将欧拉恒等式的素数次幂写为两项之和。 原名 w439130.v447140.w851393.w403090。-/
private theorem weightedEulerPower {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (a : BinaryRing p) * X 0 ^ p * pderiv 0 (reduceForm p Φ) ^ p + (b : BinaryRing p) * X 1 ^ p * pderiv 1 (reduceForm p Φ) ^ p =
      (δ : BinaryRing p) * reduceForm p Φ ^ p := by
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (algebraMap (PrimeClosure p) (BinaryRing p)).injective p
  have h := (changeDirectionReduce (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, natFixedByPower] at h2
  linear_combination h2
/-- 用斜率项和误差项表示方向辅助式。 原名 w439130.v447140.w851393.w230363。-/
private theorem directionalExpansion (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    directionalLinear p a b l m Φ = Polynomial.C (directional p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
        C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ)) := by
  rw [directionalPower, directionalLinear, firstLinear, secondLinear]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring
/-- 用欧拉恒等式比较两个方向辅助式消去一次项后的差。 原名 w439130.v447140.w851393.w526183。-/
private theorem compareDirections {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (directional p l m Φ ^ p) * directionalLinear p a b l' m' Φ = Polynomial.C (directional p l' m' Φ ^ p) * directionalLinear p a b l m Φ +
      Polynomial.C (reduceForm p Φ ^ p * (reduceError p Φ * (C (algebraMap (ZMod p) (PrimeClosure p) l') * C (algebraMap (ZMod p) (PrimeClosure p) m) -
        C (algebraMap (ZMod p) (PrimeClosure p) l) * C (algebraMap (ZMod p) (PrimeClosure p) m')) * (δ : BinaryRing p))) := by
  have E := weightedEulerPower (p := p) hΦ
  have hR : directional p l m Φ ^ p * (C (algebraMap (ZMod p) (PrimeClosure p) l') * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
        C (algebraMap (ZMod p) (PrimeClosure p) m') * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ)) =
      directional p l' m' Φ ^ p * (C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
        C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ)) +
      reduceForm p Φ ^ p * (reduceError p Φ * (C (algebraMap (ZMod p) (PrimeClosure p) l') * C (algebraMap (ZMod p) (PrimeClosure p) m) -
        C (algebraMap (ZMod p) (PrimeClosure p) l) * C (algebraMap (ZMod p) (PrimeClosure p) m')) * (δ : BinaryRing p)) := by
    rw [directionalPower, directionalPower]
    simp only [map_natCast]
    linear_combination (reduceError p Φ * (C (algebraMap (ZMod p) (PrimeClosure p) l') * C (algebraMap (ZMod p) (PrimeClosure p) m) -
        C (algebraMap (ZMod p) (PrimeClosure p) l) * C (algebraMap (ZMod p) (PrimeClosure p) m'))) * E
  rw [directionalExpansion a b l m, directionalExpansion a b l' m']
  have hC := congrArg (Polynomial.C : BinaryRing p → AuxPoly p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC
/-- 对满足给定线性关系的两个一次式传递阶的下界。 原名 w439130.v447140.w851393.w225681。-/
private theorem transferOrder {a b r w' : ℕ} {h u u' t : BinaryRing p} {om vMembership_5 Q : AuxPoly p}
    (hu' : u'.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * vMembership_5 = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : OrderAtLeast p a b h om r Q) : OrderAtLeast p a b h vMembership_5 r Q := by
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, hsh, hdvd, hSMemQ⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : BinaryRing p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → BinaryRing p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : BinaryRing p) :=
    ⟨_, fun _ _ => rfl⟩
  have hexpImpl : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * vMembership_5 ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * vMembership_5 + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * vMembership_5 + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * vMembership_5) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : AuxPoly p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * vMembership_5) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : AuxPoly p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * vMembership_5 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left hsh, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : BinaryRing p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have e3Impl : (j.choose i : BinaryRing p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, e3Impl, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [hSMemQ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have e4 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [e4]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * vMembership_5 ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hexpImpl j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * vMembership_5 ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]
/-- 在允许的两个方向之间变换，保留辅助式的阶条件。 原名 w439130.v447140.w851393.w047187。-/
theorem changeDirection : OrderChangeDirection := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ hEvalIdentity_2 hab' hQ
  obtain ⟨w', hw'⟩ := homogeneousDirection (p := p) hD.iso hab'
  exact transferOrder (hw'.pow p) hEvalIdentity_2.pow_left (compareDirections hD.iso l m l' m') hQ
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M80893 → P.AbcPolynomialMethod.WeightedBinaryForms.AddMonoidHomMk
   直接导入 P.M53251、P.M19226。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF.PPM.WCP.PolynomialDerivations
section general
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}
/-- 将整倍数个 p 次迭代化为系数幂乘普通高阶导数。 原名 w439130.v447140.w851393.w507040。-/
theorem iterateByCycles {p : ℕ} {c : A}
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hPowEqPolynomial, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]
variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
/-- 由周期公式及次数小于特征推出各阶迭代线性无关。 原名 w439130.v447140.w851393.w552459。-/
theorem independentIterates (h : PolynomialDerivationRules T) {c : A} (hc : c ≠ 0)
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := dependentTermInSaturation (fun i => T^[i] f) hDepPos_3
  refine absurd (boundIndependentSize (v := fun i : Fin m => T^[i] f) (independentDerivatives hf hp) fun i => ?_)
    (not_le.2 hm)
  refine cancelSaturationScalar (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← iterateByCycles hPowEqPolynomial]
  exact iterateInSaturation T h.smul hvAux _
/-- 用线性无关性证明迭代导数的系数矩阵行列式非零。 原名 w439130.v447140.w851393.w891754。-/
theorem iterateDetNonzero (h : PolynomialDerivationRules T) {c : A} (hc : c ≠ 0)
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (independentIterates h hc hPowEqPolynomial hf hp) g ?_))
  rw [sumAsMonomials fun i => h.degreeIterate f i, hGLeM]
  simp
end general
section matrixMulVec
variable (p : ℕ) [Fact p.Prime]
/-- 对常系数辅助式施加扭曲算子就是取第一偏导。 原名 w439130.v447140.w851393.w581453。-/
theorem onBaseCoeff (b : ℕ) (q : BinaryRing p) : twistedDeriv p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [twistedDeriv, Polynomial.sum_C_index]
/-- 给出扭曲算子在一元自变量上的常数值。 原名 w439130.v447140.w851393.w382094。-/
theorem onAuxVariable (b : ℕ) :
    twistedDeriv p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : PrimeClosure p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [twistedDeriv, Polynomial.sum_X_index]
/-- 将扭曲导数封装为辅助多项式环上的加法同态。 原名 w439130.v447140.w851393.w167095。-/
def twistAddHom (isWeightedHomogeneous_35 : DerivationRules) (b : ℕ) : AuxPoly p →+ AuxPoly p :=
  AddMonoidHom.mk' (twistedDeriv p b) fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2
/-- 核对扭曲导数的乘积规则和对常系数、自变量的作用。 原名 w439130.v447140.w851393.w217225。-/
theorem twistSaturation (isWeightedHomogeneous_35 : DerivationRules) (b : ℕ) : PolynomialDerivationRules (twistAddHom p isWeightedHomogeneous_35 b) where
  mul f g := by
    change twistedDeriv p b (f * g) = f * twistedDeriv p b g + g * twistedDeriv p b f
    rw [(isWeightedHomogeneous_35 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, onBaseCoeff p b q⟩
  var := ⟨_, onAuxVariable p b⟩
end matrixMulVec
/-- 由周期公式和迭代线性无关性证明导数矩阵行列式非零。 原名 w439130.v447140.w851393.w835523。-/
theorem jetNonzero (iterateDerivativeCMul : DerivationCycle) (isWeightedHomogeneous_35 : DerivationRules) : JetNonzero := by
  intro p _ b T Q hb0Impl hbpImpl hQ hT hPowEqPolynomial
  subst hT
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (algebraMap (PrimeClosure p) (BinaryRing p)).injective p
  have hb : (b : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (PrimeClosure p) p]
    exact fun h => absurd (Nat.le_of_dvd hb0Impl h) (not_le.2 hbpImpl)
  have hc : (MvPolynomial.C (b : PrimeClosure p) * MvPolynomial.X 1 ^ p : BinaryRing p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact iterateDetNonzero (twistSaturation p isWeightedHomogeneous_35 b) hc (iterateDerivativeCMul p b) hQ hPowEqPolynomial
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M91808 → P.AbcPolynomialMethod.WeightedBinaryForms.WittVectorCoeff
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 在整数点求辅助常多项式的值，归结为底层坐标的普通求值。 原名 w439130.v447140.w851393.w285320。-/
theorem evaluateConstant : EvalConstantLaw := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (wittVec2 p (PrimeClosure p) x i).coeff 0 = (x i : PrimeClosure p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := PrimeClosure p)) (x i)
  simp only [evalAux, liftAux, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : PrimeClosure p)) = fun i => (wittVec2 p (PrimeClosure p) x (coordIndex i 0).1.1).coeff (coordIndex i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M97224 → P.AbcPolynomialMethod.WeightedBinaryForms.MulMemRightIdeal
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 将总次数足够大的混合幂归入指定次数的混合幂生成的理想。 原名 w439130.v447140.w851393.w682341。-/
private theorem mixedPowerInIdeal {R : Type} [CommRing R] (A B : R) (ν m i : ℕ) (h : ν ≤ m + i) :
    A ^ m * B ^ i ∈ Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) := by
  rcases le_or_gt i ν with hi | hi
  · have hmem : A ^ (ν - i) * B ^ i ∈
        Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) :=
      Ideal.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, m = (ν - i) + d := ⟨m - (ν - i), by omega⟩
    have heq : A ^ m * B ^ i = A ^ (ν - i) * B ^ i * A ^ d := by rw [hd, pow_add]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem
  · have hmem : A ^ (ν - ν) * B ^ ν ∈
        Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) :=
      Ideal.subset_span ⟨⟨ν, Nat.lt_succ_self ν⟩, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, i = ν + d := ⟨i - ν, by omega⟩
    have heq : A ^ m * B ^ i = A ^ (ν - ν) * B ^ ν * (A ^ m * B ^ d) := by
      rw [hd, Nat.sub_self, pow_add]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem
/-- 用理想生成元重新组织二项式幂的线性组合。 原名 w439130.v447140.w851393.w154686。-/
theorem collectPowerExpansion : CollectPowers := by
  intro R _ A B β γ ν T e
  have hmem : ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j ∈
      Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) := by
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [add_pow, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have key := mixedPowerInIdeal A B ν ((ν - j) + (j - i)) i (by omega)
    have key2Impl := Ideal.mul_mem_right (e j * β ^ i * γ ^ (j - i) * (j.choose i : R)) _ key
    convert key2Impl using 1
    rw [pow_add]
    ring
  obtain ⟨c, hc⟩ : ∃ c : Fin (ν + 1) → R,
      ∑ k, c k * (A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) =
        ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j := by
    first
      | exact Ideal.mem_span_range_iff_exists_fun.mp hmem
      | simpa [smul_eq_mul] using (Submodule.mem_span_range_iff_exists_fun (R := R)).mp hmem
  refine ⟨fun j => if h : j < ν + 1 then c ⟨j, h⟩ else 0, ?_⟩
  rw [← hc, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dif_pos k.isLt, Fin.eta]
  ring
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M99400 → P.AbcPolynomialMethod.WeightedBinaryForms.SubmoduleDepIsWeightedHomogeneous
   直接导入 P.M53251、P.M28137。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 计算齐次因子乘上投影分量后的系数。 原名 w439130.v447140.w851393.w151540。-/
theorem projectProductCoeff {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases hG0Impl : G.coeff x.1 = 0
      · rw [hG0Impl, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hG0Impl] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases hG0Impl : G.coeff x.1 = 0
      · rw [hG0Impl, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hG0Impl, h2]
    · rw [mul_zero]
/-- 按权分量截断展开式中的乘子，保留给定的有界权结果。 原名 w439130.v447140.w851393.w195471。-/
theorem restrictMultiplierWeights : BoundedExpansion := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : psIdl (PrimeClosure p) twoDepths} {γ : ℝ}, Q ∈ smDep2 p twoDepths (PrimeClosure p) ω γ →
      Q.IsWeightedHomogeneous (fun v : inrE twoDepths => ω v.1.1 * natBd p v) γ :=
    fun h _ hd => depIffSupp2.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : inrE twoDepths => ω v.1.1 * natBd p v) (w - g j) (A j),
    fun j => depIffSupp.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => projectProductCoeff (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : inrE twoDepths => ω v.1.1 * natBd p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : inrE twoDepths => ω v.1.1 * natBd p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : inrE twoDepths => ω v.1.1 * natBd p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra hNeInProof
    exact h (hom hF hNeInProof)
end Arithmetic.Roth.WittDerivationOperator
end
end
