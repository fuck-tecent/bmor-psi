import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.WittMonomialDegrees
import Conjectures.Goldbach.AlreadRidoutPlaces.FilteredWitt
import Conjectures.Goldbach.AlreadRidoutPlaces.SubmoduleFiltrations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 将有理函数和 Witt 坐标的计算传给多项式环同态。 -/

/- P.M90144 → P.AbcPolynomialMethod.WittCoordinatePolynomials.RatFuncWittVector
   直接导入 P.M44118、Q.M63779。-/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}
omit [Fact p.Prime] [CharP K p] in
/-- 把截断坐标嵌入全部坐标，不改变向量代入的结果。 原名 w357961.w560388.w846893.w295993.w394340。-/
theorem renameEval {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : psIdl K (fun _ : Fin d => m + 1)) :
    WVD.ev K z (rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WVD.ev, aeval_rename]
  rfl
/-- 支撑仅涉及前几层的多项式可写成截断多项式的重命名。 原名 w357961.w560388.w846893.w295993.w017704。-/
theorem liftFromSupport {d : ℕ} {P : MvPolynomial (WVD.V d) K} (hP : P ∈ supported K {v : WVD.V d | v.2 ≤ m}) :
    ∃ Q : psIdl K (fun _ : Fin d => m + 1), rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvAux => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvAux
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩
variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}
/-- 控制扰动各坐标的消失阶，推出代入值被指定幂整除。 原名 w357961.w560388.w846893.w295993.w445766。-/
theorem perturbedDivisibility {P : MvPolynomial (WVD.V 2) K} (hP : WVD.AuxiliaryHypotheses B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WVD.ev K (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WVD.vanishingOrderDivides (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnInProof_14 : ∀ a, WVD.AnalyticAtH Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptImpl : (fun i => W ((WVD.arActA (B' b) ![u ^ e * u', l] + ε) i)) = WVD.arActA (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WVD.arActA B (fun i => W (ε i)) i) := by
    rw [WVD.arAct5, WVD.arAct4, hB, WVD.arEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WVD.wittEqAct]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WVD.MemSupportedPoleTheory.centerInvariant (Z := W u) (S := ![W u', W l]) (η := WVD.arActA B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnInProof_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnInProof_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WVD.AnalyticAtH.arActA hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptImpl] at key
    have := WVD.sfE φ (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring
/-- 用算子权估计先求导再代入时仍保留的消失阶。 原名 w357961.w560388.w846893.w295993.w410239。-/
theorem derivativeDivisibility [Infinite k] {Q : psIdl K (fun _ : Fin 2 => m + 1)}
    (hP : WVD.AuxiliaryHypotheses B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjH (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WVD.arActA (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WVD.arActA (B' b) ![u ^ e * u', l] with hx
  set w : inrE (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelBind p _ K Q)).coeff I := by
    rw [coeff_map, pderiv2]; rfl
  rw [hG]
  refine WVD.weightDividesCoefficient w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValuationEqValuationUnit : ∀ v : inrE (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := perturbedDivisibility hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [renameEval, eval10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValuationEqValuationUnit]
end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M01690 → P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
   直接导入 P.M28137、P.M57832。-/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
omit [Fact p.Prime] in
/-- 把滤过子模的隶属条件写成支集上末位权重的下界。 原名 w357961.w560388.w846893.w046215。-/
private theorem lastWeightCriterion {Q : psIdl K (depA 3 (m + 1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl
omit [Fact p.Prime] in
/-- 逐指数放宽下界得到较大子模的隶属关系。 原名 w357961.w560388.w846893.w124525。-/
private theorem weakenLastWeight {Q : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (hs : s' ≤ s) :
    Q ∈ sm101 p K m s' :=
  lastWeightCriterion.2 fun a ha => hs.trans (lastWeightCriterion.1 h a ha)
/-- 放宽权上界保留原子模中的所有元素。 原名 w357961.w560388.w846893.w579604。-/
private theorem weightBoundMono {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 常权一时各单项式的加权次数非负。 原名 w357961.w560388.w846893.w166256。-/
private theorem unitWeightNonneg {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 降低所要求的消失阶后，原来的多项式仍满足条件。 原名 w357961.w560388.w846893.w730097。-/
private theorem orderAntitone {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (hg : g' ≤ g) :
    P ∈ sm122 p K m v e g' :=
  smIffSig.2 fun I => weakenLastWeight (smIffSig.1 h I) (by linarith)
/-- 对有界权算子求导一次，所得多项式进入下一层子模。 原名 w357961.w560388.w846893.w307208。-/
theorem derivativeStep (h : P ∈ sm14 p K m r l T s) {I : ProjH (depA 2 (m + 1))} (hI : 2 * (m + 1) * idlEqP p 1 I ≤ T) :
    D p K I P ∈ sm14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  have hI0 : 0 ≤ idlEqP p 1 I := unitWeightNonneg I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSm.2 ⟨fun i => weightBoundMono (depMem I (hd i)) ?_, fun v e he torsionPoints_2 => orderAntitone (smMem31 (hvAux v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ idlEqP p (valLtOne2 {i}) I := degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    linarith
  · have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith
/-- 用初始层数与迭代步数之和给出当前子模的权上界。 原名 w357961.w560388.w846893.w440543。-/
theorem degreeAtStep : sm14 p K m r l T s ≤ smDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSm.1 h
  refine depIffSupp.2 fun a ha => ?_
  have hsum : idlEqP p 1 a = idlEqP p (valLtOne2 {0}) a + idlEqP p (valLtOne2 {1}) a := by
    simp [depE, valLtOne2, Fin.sum_univ_two]
  have h0 := depIffSupp.1 (hd 0) a ha
  have h1 := depIffSupp.1 (hd 1) a ha
  linarith
variable (p m) in
/-- 中间列赋零权，其余两列按坐标层数赋素数幂权。 原名 w357961.w560388.w846893.w462715。-/
private def outerWeight (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
/-- 通用坐标的权随列而定，中间列为零。 原名 w357961.w560388.w846893.w753978。-/
private theorem universalWeights (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * outerWeight p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * outerWeight p m w := by
    by_cases ht : t = 1 <;> simp [outerWeight, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * outerWeight p m v) w
/-- 指定代入的两个向量具有同一缩放权。 原名 w357961.w560388.w846893.w301357。-/
private theorem substitutionWeights (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * outerWeight p m v) σ m (sigA p K m v e i) := by
  have h0 := universalWeights (p := p) (K := K) (m := m) σ 0
  have h1 := universalWeights (p := p) (K := K) (m := m) σ 1
  have h2 := universalWeights (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  have hsub := hl.add h0.exAlgClos
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]
/-- 单项式代入后每一项的外列权都是原多重次数之和。 原名 w357961.w560388.w846893.w068557。-/
private theorem substitutedWeight {v : Fin 3} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (sigA p K m v e) (monomial a c)).support) :
    Finsupp.weight (outerWeight p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (outerWeight p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have logHeightLeFinrank : ev K _ (sigA p K m v e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * outerWeight p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * outerWeight p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := sigA p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact substitutionWeights σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 logHeightLeFinrank b hb
    have hσ : Finsupp.weight (fun v => σ * outerWeight p m v) b = σ * Finsupp.weight (outerWeight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith
/-- 由代入项的外列权和算子权恢复原支撑上某一项的权。 原名 w357961.w560388.w846893.w009319。-/
private theorem recoverWeight {v : Fin 3} {e : ℕ} {I : ProjH (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigA p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, idlEqP p 1 a = (Finsupp.weight (outerWeight p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwImpl⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [substitutedWeight hb']
  simp only [depE, htwImpl, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring
/-- 按权分离支撑，提取满足同一消失条件的齐次分量。 原名 w357961.w560388.w846893.w372095。-/
private theorem extractComponent {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ sm122 p K m v e g)
    (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ sm122 p K m v e g := by
  refine smIffSig.2 fun I => lastWeightCriterion.2 fun b hb => lastWeightCriterion.1 (smIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigA p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := recoverWeight hb
    obtain ⟨a', ha', hd'⟩ := recoverWeight hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
/-- 在给定子模中从非零多项式选取非零齐次分量。 原名 w357961.w560388.w846893.w165295。-/
theorem nonzeroComponent (h : P ∈ sm14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ sm14 p K m r l T s ∧ P₁ ∈ smDep2 p _ K 1 γ := by
  classical
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestImpl : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegImpl => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegImpl, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩,
    depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupp.2 fun a ha => depIffSupp.1 (hd i) a (hsupp a ha).2
  · refine extractComponent (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestImpl
    rw [add_sub_cancel]
    exact hvAux v e he torsionPoints_2
end APF.PPM.WCP
end
end

/- P.M34780 → P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom
   直接导入 P.M01690、P.M90144。-/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (K m) in
/-- 把指定坐标换成一元自变量，其余坐标作为系数。 原名 w357961.w560388.w846893.w295993.v709014。-/
def isolateCoord : psIdl K (depA 3 (m + 1)) →ₐ[K] (psIdl K (depA 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)
/-- 代回指定坐标得到原多项式。 原名 w357961.w560388.w846893.w295993.w575107。-/
theorem isolateEval (Q : psIdl K (depA 3 (m + 1))) : (isolateCoord K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [isolateCoord]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, isolateCoord, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]
/-- 自变量幂的整除性给出支撑中指定指数的下界。 原名 w357961.w560388.w846893.w295993.w830528。-/
theorem powerToExponent {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ isolateCoord K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (succPos m) ^ M * R.eval (X (succPos m)) := by
    rw [← isolateEval Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (succPos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle
variable (K m) in
/-- 三列截断坐标的多项式环的分式域。 原名 w357961.w560388.w846893.w295993.w478944。-/
abbrev CoordFrac : Type := FractionRing (psIdl K (depA 3 (m + 1)))
variable (K m) in
/-- 提出一个变量后将各系数嵌入分式域。 原名 w357961.w560388.w846893.w295993.w338200。-/
def isolateFrac : psIdl K (depA 3 (m + 1)) →ₐ[K] (CoordFrac K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K (depA 3 (m + 1))) (CoordFrac K m))).comp (isolateCoord K m)
/-- 写出分式域上一元化映射的逐系数表达式。 原名 w357961.w560388.w846893.w295993.w405403。-/
theorem isolateFracApply (Q : psIdl K (depA 3 (m + 1))) : isolateFrac K m Q = (isolateCoord K m Q).map (algebraMap _ (CoordFrac K m)) := rfl
/-- 在分式域上检验整除性，仍能控制原支撑的指数。 原名 w357961.w560388.w846893.w295993.w178593。-/
theorem fracPowerToExponent {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ isolateFrac K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine powerToExponent ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (CoordFrac K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h
/-- 通用向量经环同态作用后的首坐标就是底层变量的像。 原名 w357961.w560388.w846893.w295993.w349697。-/
theorem mappedCoeffZero {S : Type} [CommRing S] (φ : psIdl K (depA 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalId p (depA 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
/-- 指定变量在分式域上一元化后成为自变量。 原名 w357961.w560388.w846893.w295993.w048987。-/
theorem isolatedVariable : isolateFrac K m (X (succPos m)) = Polynomial.X := by
  rw [isolateFracApply, isolateCoord, aeval_X, ite_eq_left rfl, Polynomial.map_X]
/-- 其余变量在一元自变量取零时仍非零。 原名 w357961.w560388.w846893.w295993.w495383。-/
theorem otherAtZero {v : inrE (depA 3 (m + 1))} (hvAux : v ≠ succPos m) : (isolateFrac K m (X v)).eval 0 ≠ 0 := by
  rw [isolateFracApply, isolateCoord, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)
/-- 把求导及代入后的消失阶界转化为支撑指数下界。 原名 w357961.w560388.w846893.w295993.w053200。-/
theorem supportOrderBound [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : psIdl K (depA 2 (m + 1))}
    (hP : WVD.AuxiliaryHypotheses (mat227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjH (depA 2 (m + 1))) {a : ProjH (depA 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigA p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (CoordFrac K m) := Infinite.of_injective _ (algebraMap K (CoordFrac K m)).injective
  refine fracPowerToExponent ?_ ha
  have hNeInProof : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, sigEqAct]
  refine derivativeDivisibility hP v (matEqOne39 _ v) he ?_ ?_ ?_ I
  · rw [mappedCoeffZero]; exact isolatedVariable
  · rw [mappedCoeffZero]; exact otherAtZero (hNeInProof 2 (by decide))
  · rw [mappedCoeffZero]; exact otherAtZero (hNeInProof 0 (by decide))
/-- 单列的归一化权等于重命名后的整数权除以相应素数幂。 原名 w357961.w560388.w846893.w295993.w821036。-/
theorem normalizedColumnWeight {d : ℕ} (i : Fin d) (a : ProjH (depA d (m + 1))) :
    idlEqP p (valLtOne2 {i}) a =
      (Finsupp.weight (WVD.coordinateWeight p i) (a.mapDomain fun v : inrE (depA d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valLtOne2, WVD.coordinateWeight, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [valLtOne2, WVD.coordinateWeight, h]
end APF.PPM.WCP.XNeZeroWt
end
end
