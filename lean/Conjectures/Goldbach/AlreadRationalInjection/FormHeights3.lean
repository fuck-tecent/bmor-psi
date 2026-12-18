import Conjectures.Goldbach.AlreadRationalInjection.FormHeights
import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
研究维特坐标多项式的求值及平移。对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M53157 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
namespace Arithmetic.Roth.Subspace
open MvPolynomial WVD WVD.EmbDomainInjectiveTsumSumTheory in
/-- 逐步推得所需的P存在。 -/
private theorem existsElimArithAction {n q c m l : ℕ} (h : Arithmetic.Roth.WittVectorCond_10 n (q + 1) c m l) (p : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, elim2 B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, SuppFinsupp (wittVector_8 p i) (l * T) (WVD.ev k (arActA (B' b) (WVD.aevalId p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := WVD.ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, ⟨valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩, fun b i => insertGtMul (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
end Arithmetic.Roth.Subspace
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]
/-- 改写后证明aeval。 -/
private theorem polynomialAeval {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _
/-- 改写后证明求值恒等式。 -/
private theorem aevalEqWeightedHomog {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := polynomialAeval hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]
/-- 改写后证明support的包含关系。 -/
private theorem weightedHomogComponentSubset (w : σ → M) (n : M) (R : MvPolynomial σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _
variable (K) in
/-- 由toAddSubgroup构造mvPolyAux_400。 -/
private def mvPolyAux_400 (w : σ → ℤ) : WVD.MulSubgroups (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb
/-- 由定义得属于mvPolyAux_400。 -/
private theorem mvPolyIffIsWeighted {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvPolyAux_400 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading
section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 逐点定义elimInrDep_3。 -/
private def elimInrDep_3 (p : ℕ) {ι : Type} {dep : ι → ℕ} : inrE dep → ℤ := fun v => (p : ℤ) ^ v.1.2
/-- 按条件分段定义elimInrDep_12。 -/
private def elimInrDep_12 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : inrE dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2
/-- 逐点验证wittVectorAevalEq恒等式。 -/
private theorem arithmeticActionEq_76 (m N : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittVectorAevalEq p K m N srMvP2 = WVD.arActA srMvP2 (aevalId p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittVectorAevalEq, WVD.arActA, Matrix.mulVec, dotProduct, Matrix.map_apply, WVD.coeffEqSupp, algebraMap_eq]
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem mvPolyDep_2 (m N : ℕ) (l : Fin N) :
    WVD.AnalyticAtH (mvPolyAux_400 K (elimInrDep_3 p (dep := fun _ : Fin N => m + 1))) 1 m (aevalId p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolyIffIsWeighted, one_mul]
  exact isWeightedHomogeneous_X K _ _
/-- 改写后证明wittVectorAevalEq。 -/
private theorem coeffIsWeightedHomog (m N : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : inrE fun _ : Fin N => m + 1) :
    ((wittVectorAevalEq p K m N srMvP2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (elimInrDep_3 p) (elimInrDep_3 p v) := by
  have h := WVD.AnalyticAtH.arActA (Φ := mvPolyAux_400 K (elimInrDep_3 p)) (k := K) (fun c => isWeightedHomogeneous_C _ c) srMvP2
    (fun l => mvPolyDep_2 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mvPolyIffIsWeighted, one_mul] at h
  rw [arithmeticActionEq_76]
  exact h
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem mvPolyDep_4 (m N : ℕ) :
    WVD.AnalyticAtH (mvPolyAux_400 K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (aevalId p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolyIffIsWeighted, zero_mul]
  have h := isWeightedHomogeneous_X K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [elimInrDep_12] using h
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem mvPolyDep_5 (m N : ℕ) (i : Fin N) :
    WVD.AnalyticAtH (mvPolyAux_400 K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (aevalId p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolyIffIsWeighted, one_mul]
  have h := isWeightedHomogeneous_X K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [elimInrDep_12, Fin.succ_ne_zero] using h
/-- 改写后证明aevalEqSucc。 -/
private theorem coeffIsWeightedHomog_2 (m N : ℕ) (e : Fin N → ℕ) (v : inrE fun _ : Fin N => m + 1) :
    ((aevalEqSucc p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (elimInrDep_12 p) (elimInrDep_3 p v) := by
  have h := ((mvPolyDep_4 (K := K) (p := p) m N).pow (e v.1.1)).mul (mvPolyDep_5 m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mvPolyIffIsWeighted, mul_zero, zero_add, one_mul] at h
  exact h
/-- 由srMvP2推出ev恒等式。 -/
private theorem weightedHomogComponentAux_5 (m N : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) (n : ℤ)
    (R : psIdl K fun _ : Fin N => m + 1) :
    ev K _ (wittVectorAevalEq p K m N srMvP2) (weightedHomogeneousComponent (elimInrDep_3 p) n R) =
      weightedHomogeneousComponent (elimInrDep_3 p) n (ev K _ (wittVectorAevalEq p K m N srMvP2) R) :=
  aevalEqWeightedHomog (coeffIsWeightedHomog m N srMvP2) n R
/-- 验证ev恒等式。 -/
private theorem weightedHomogComponentAux_3 (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : psIdl K fun _ : Fin N => m + 1) :
    ev K _ (aevalEqSucc p K m N e) (weightedHomogeneousComponent (elimInrDep_3 p) n R) =
      weightedHomogeneousComponent (elimInrDep_12 p) n (ev K _ (aevalEqSucc p K m N e) R) :=
  aevalEqWeightedHomog (coeffIsWeightedHomog_2 m N e) n R
end Frames
section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}
/-- 改写后证明ev恒等式。 -/
private theorem arithmeticActionEq_118 {S : Type} [CommRing S] [Algebra K S] (φ : (psIdl K fun _ : Fin N => m + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : psIdl K fun _ : Fin N => m + 1) :
    φ (ev K _ (wittVectorAevalEq p K m N srMvP2) Q) =
      WVD.ev K (WVD.arActA srMvP2 z) (rename (fun v : inrE (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [sfE, XNeZeroWt.mvPolyEq_32]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  rw [arithmeticActionEq_76]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (psIdl K fun _ : Fin N => m + 1) →+* S)
    (WVD.arActA srMvP2 (aevalId p (fun _ : Fin N => m + 1) K) l)) = _
  rw [WVD.wittEqAct φ srMvP2 (aevalId p (fun _ : Fin N => m + 1) K) l]
  refine WVD.wittVecE7 srMvP2 (fun i => DepVec.wittIffCoeff.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj
/-- 分情形证明Polynomial.X。 -/
private theorem polynomialDvdArithAction_3 [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (WVD.V N) K}
    (hP : WVD.elim2 B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      WVD.ev K (WVD.arActA (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WVD.algebraMapMemPoly (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnAux_14 : ∀ a, WVD.AnalyticAtH Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := WVD.MemSupportedPoleTheory.centerInv (Z := W u) (S := fun i => W (y i)) (η := fun _ => 0) hΦ hk hP b he hE (dependsOnAux_14 u)
    (by rw [hWcImpl, hu]) (fun i => dependsOnAux_14 _) (fun i => hunit _ (hy i)) (fun _ => WVD.AnalyticAtH.aevalIff) hM
  have hptAux : (fun i => W (WVD.arActA (B' b) (fun i => u ^ e i * y i) i)) =
      WVD.arActA (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k))) i) := by
    funext i
    rw [hW, WVD.wittEqAct]
    congr 2
    funext i
    simp
  rw [← hptAux, ← WVD.sfE φ] at key
  exact key
variable (m N) in
/-- 取elimInr_12为⟨(0, 0), Nat.succ_pos m⟩。 -/
private def elimInr_12 : inrE fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
variable (K m N) in
/-- 按条件分段定义aevalElimInr。 -/
private def aevalElimInr : (psIdl K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (psIdl K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = elimInr_12 m N then Polynomial.X else Polynomial.C (X v)
/-- 用归纳法证明求值恒等式。 -/
private theorem evalEqQ_2 (Q : psIdl K fun _ : Fin (N + 1) => m + 1) : (aevalElimInr K m N Q).eval (X (elimInr_12 m N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [aevalElimInr]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, aevalElimInr, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]
/-- 用反证法证明elimInr_12的上界。 -/
private theorem mLeElimInr {Q : psIdl K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h : Polynomial.X ^ M ∣ aevalElimInr K m N Q)
    {a : ProjH fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (elimInr_12 m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (elimInr_12 m N) ^ M * R.eval (X (elimInr_12 m N)) := by
    rw [← evalEqQ_2 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (elimInr_12 m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle
variable (K m N) in
/-- 逐点定义FractionRingCarrier_3。 -/
private abbrev FractionRingCarrier_3 : Type := FractionRing (psIdl K fun _ : Fin (N + 1) => m + 1)
variable (K m N) in
/-- 逐点定义polynomialMapAlgHom_2。 -/
private def polynomialMapAlgHom_2 : (psIdl K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (FractionRingCarrier_3 K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K fun _ : Fin (N + 1) => m + 1) (FractionRingCarrier_3 K m N))).comp
    (aevalElimInr K m N)
/-- 由定义得aevalElimInr恒等式。 -/
private theorem algebraMapEq_217 (Q : psIdl K fun _ : Fin (N + 1) => m + 1) :
    polynomialMapAlgHom_2 K m N Q = (aevalElimInr K m N Q).map (algebraMap _ (FractionRingCarrier_3 K m N)) := rfl
/-- 改写后证明elimInr_12的上界。 -/
private theorem mLeElimInr_2 {Q : psIdl K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ polynomialMapAlgHom_2 K m N Q) {a : ProjH fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) :
    M ≤ a (elimInr_12 m N) := by
  refine mLeElimInr ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (FractionRingCarrier_3 K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h
/-- 改写后证明elimInr_12恒等式。 -/
private theorem elimInrEqPoly : polynomialMapAlgHom_2 K m N (X (elimInr_12 m N)) = Polynomial.X := by
  rw [algebraMapEq_217, aevalElimInr, aeval_X, ite_eq_left rfl, Polynomial.map_X]
/-- 改写后证明求值非零。 -/
private theorem evalNeZero_28 {v : inrE fun _ : Fin (N + 1) => m + 1} (hvAux : v ≠ elimInr_12 m N) :
    (polynomialMapAlgHom_2 K m N (X v)).eval 0 ≠ 0 := by
  rw [algebraMapEq_217, aevalElimInr, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)
/-- 改写后证明系数恒等式。 -/
private theorem wittVectorEqSuccPos {S : Type} [CommRing S] (φ : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (aevalId p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
/-- 逐点验证和式的上界。 -/
private theorem sumLeElimInr [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)}
    {Q : psIdl K fun _ : Fin N => m + 1}
    (hP : WVD.elim2 B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : ProjH fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (elimInr_12 m N) := by
  refine mLeElimInr_2 ?_ ha
  have h1 := arithmeticActionEq_118 ((polynomialMapAlgHom_2 K m N).comp (ev K _ (aevalEqSucc p K m N e)))
    (fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m N)[X]) (aevalEqSucc p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, depEqCoeff]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m N)[X]) (aevalEqSucc p K m N e i)) =
      fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m N)[X]) (aevalId p _ K 0) ^ e i *
        WittVector.map (polynomialMapAlgHom_2 K m N : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m N)[X]) (aevalId p _ K i.succ) := by
    funext i
    simp only [aevalEqSucc, map_mul, map_pow]
  rw [h1, h2]
  refine polynomialDvdArithAction_3 hP b he ?_ fun i => ?_
  · rw [wittVectorEqSuccPos]; exact elimInrEqPoly
  · rw [wittVectorEqSuccPos]
    exact evalNeZero_28 fun h => Fin.succ_ne_zero i (congrArg (fun w : inrE (fun _ : Fin (N + 1) => m + 1) => w.1.1) h)
end Points
section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}
/-- 化简后证明Finsupp.weight恒等式。 -/
private theorem finsuppEqDep_2 (a : ProjH fun _ : Fin N => m + 1) :
    Finsupp.weight (elimInrDep_3 p) a = (XNeZeroWt.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, elimInrDep_3, XNeZeroWt.wt, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]
/-- 改写后证明idlEqP恒等式。 -/
private theorem finsuppEq_85 (a : ProjH fun _ : Fin N => m + 1) :
    idlEqP p 1 a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  rw [XNeZeroWt.sum14, finsuppEqDep_2, Int.cast_natCast]
/-- 改写后证明Finsupp.weight恒等式。 -/
private theorem finsuppEq_67 (a : ProjH fun _ : Fin N => m + 1) :
    Finsupp.weight (WVD.dep15 p) (a.mapDomain fun v => v.1) = XNeZeroWt.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [XNeZeroWt.wt, Finsupp.weight_apply, WVD.dep15]
/-- 改写后证明属于rename。 -/
private theorem mapDomainMemRename {K : Type} [Field K] {R : psIdl K fun _ : Fin N => m + 1}
    {a : ProjH fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : inrE (fun _ : Fin N => m + 1) => v.1) R).support := by
  have hinj : Function.Injective fun v : inrE (fun _ : Fin N => m + 1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main
/-- 由线性关系推出PrimeCharPCond_124。 -/
theorem hcArith : PrimeCharPCond_124 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T srMvP2 _ hr hb hc' hm hT
  have hA := Arithmetic.Roth.unfoldOneLePow N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := existsElimArithAction hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K srMvP2
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (elimInrDep_3 p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (elimInrDep_3 p) n₀ Q, idlEqP p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (elimInrDep_3 p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine depIffSupp2.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [finsuppEq_85, finsuppEq_85, ha.2]
  · have h := hP.deg _ (mapDomainMemRename ha₀)
    rw [finsuppEq_67] at h
    rw [XNeZeroWt.sum14, div_le_iff₀ hq]
    calc (XNeZeroWt.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) : ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [weightedHomogComponentAux_5]
    refine depIffSupp3.2 fun a ha => ?_
    have hmem := mapDomainMemRename (weightedHomogComponentSubset _ _ _ ha)
    rw [arithmeticActionEq_118 (rename fun v : inrE (fun _ : Fin N => m + 1) => v.1) (WVD.aevalId p K)
      (fun i j hj => by simp only [WVD.aevalId, WittVector.coeff_mk]; exact rename_X _ _) (srMvP2 f) Q] at hmem
    have h := hlo f i _ hmem
    rw [XNeZeroWt.finsuppEq_14, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he torsionPoints_2
    rw [weightedHomogComponentAux_5, weightedHomogComponentAux_3, submodAux_130, mem_restrictSupport_iff]
    intro a ha
    have ha' := weightedHomogComponentSubset _ _ _ ha
    obtain ⟨i0, hi0Aux⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0Aux) ((torsionPoints_2 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (sumLeElimInr hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (elimInr_12 m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M43861 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 逐点定义consAux_6。 -/
def consAux_6 (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i
/-- 要求NoVanishingSubsum等条件同时成立。 -/
def NumFieldFinitePlaceCond_21 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, FinitePlaceCond T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      NoVanishingSubsum (consAux_6 a x) ∧
      logRadical (consAux_6 a x) ≤ Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a ∧
      formHeight x ≤ affHt (consAux_6 a x) + n * formHeight a
/-- 要求formHeight的上界。 -/
def NumFieldFormHeightCond_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → formHeight x ≤ formHeight a
/-- 本原整数向量的对数高度等于最大绝对值的对数，对数根基由坐标乘积的素因子控制。 -/
def UnivGcdCond_7 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    affHt (fun i => (a i : ℚ)) = Real.log (arithmeticRoth_4 a) ∧
    logRadical (fun i => (a i : ℚ)) ≤ Real.log (primeFactorsAux (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ primeFactorsAux (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ arithmeticRoth_4 a
/-- 本原二项零和只含单位，同时有理数域的判别式对数为零。 -/
def UnivGcdCond_6 : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0
/-- 由n.choose构造arithmeticRoth_46。 -/
def arithmeticRoth_46 (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1
/-- 取arithmeticRoth_49为2 * A n 1 0 + n.choose 2 + 1。 -/
def arithmeticRoth_49 (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1
end Arithmetic.Roth.Subspace
end
end

/- P.M22364 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求UnivGcdCond_3。 -/
def CorollariesCond_264 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ Corollaries.UnivGcdCond_3 4 κ C
/-- 对本原且无消失真子和的整数零和，取数域次数为一，再对对数高度界两边取指数。原编号 w658676。 -/
theorem corollariesExp {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hZImpl : UnivGcdCond_7)
    (h2 : UnivGcdCond_6) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.UnivGcdCond_3 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd hValLeOne i
  -- 每个单点集都是非空真子集，所以不会出现零坐标。
  have hNeA : ∀ j, a j ≠ 0 := by
    intro j hj
    have := hValLeOne {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this; omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := hZImpl n a hgcd hNeA
  have hNatDegreeEqBy_3 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have hUnivCondEqBy : NoVanishingSubsum (fun j => (a j : ℚ)) := by
    intro I hI hSupportMonomEq h
    apply hValLeOne I hI hSupportMonomEq
    simp only at h
    exact_mod_cast h
  -- 把等式及子和条件嵌入有理数域，判别式误差随即消失。
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hNatDegreeEqBy_3 hUnivCondEqBy
  rw [hH, h2.2] at key
  have hradAux : AbcStatement.naturalRadical ((∏ j, a j).natAbs) = primeFactorsAux (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [hradAux]
  have hr0 : (0 : ℝ) < primeFactorsAux (∏ j, (a j).natAbs) := by linarith
  have hk0Aux : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNeA i)
  have hsup : 0 < arithmeticRoth_4 a := lt_of_lt_of_le (by linarith) (hle i)
  -- 根基指数非负，可将对数根基换成上界，再用指数函数的单调性。
  have hU' := mul_le_mul_of_nonneg_left hU hk0Aux
  calc |(a i : ℝ)| ≤ arithmeticRoth_4 a := hle i
    _ = Real.exp (Real.log (arithmeticRoth_4 a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (primeFactorsAux (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (primeFactorsAux (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]
end Arithmetic.Roth.Subspace
end
end

/- P.M83627 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open AbcStatement Corollaries Filter
/-- 由Finset.prod_pos推出naturalRadical为正。 -/
private lemma naturalRadicalPos_3 (a : ℕ) : 0 < naturalRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
/-- 由Nat.le_of_dvd推出naturalRadical的上界。 -/
private lemma naturalRadicalLeA_3 {a : ℕ} (ha : 0 < a) : naturalRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
/-- 改写后证明乘积的上界。 -/
private lemma naturalRadicalBound_11 (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (naturalRadicalPos_3 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (naturalRadicalPos_3 a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)
/-- 改写后证明幂的上界。 -/
private lemma naturalRadicalLeA_2 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical (a ^ k) ≤ a := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow a hk]
  exact naturalRadicalLeA_3 ha
/-- 用幂运算定义arithmeticRoth_102。 -/
private def arithmeticRoth_102 (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]
/-- 由定义得arithmeticRoth_102为一。 -/
private lemma arithmeticRothEqOne (m : ℕ) : arithmeticRoth_102 m 0 = 1 := rfl
/-- 由定义得arithmeticRoth_102恒等式。 -/
private lemma arithmeticRothEqPow_2 (m : ℕ) : arithmeticRoth_102 m 1 = (m : ℤ) ^ 3 := rfl
/-- 由定义得arithmeticRoth_102恒等式。 -/
private lemma arithmeticRothEqAdd (m : ℕ) : arithmeticRoth_102 m 2 = 3 * m * (m + 1) := rfl
/-- 由定义得arithmeticRoth_102恒等式。 -/
private lemma arithmeticRothEqPow (m : ℕ) : arithmeticRoth_102 m 3 = -((m : ℤ) + 1) ^ 3 := rfl
/-- 整理多项式得和式为零。 -/
private lemma sumEqZero_53 (m : ℕ) : ∑ i, arithmeticRoth_102 m i = 0 := by
  rw [Fin.sum_univ_four, arithmeticRothEqOne, arithmeticRothEqPow_2, arithmeticRothEqAdd, arithmeticRothEqPow]
  ring
/-- 改写后证明Finset.univ.gcd为一。 -/
private lemma univEqOne_7 (m : ℕ) : Finset.univ.gcd (arithmeticRoth_102 m) = 1 := by
  have h : Finset.univ.gcd (arithmeticRoth_102 m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := arithmeticRoth_102 m) (Finset.mem_univ 0)
    rwa [arithmeticRothEqOne] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h
/-- 改写后证明arithmeticRoth_102为正。 -/
private lemma valuePos_232 {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < arithmeticRoth_102 m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, arithmeticRothEqOne]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, arithmeticRothEqPow_2]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, arithmeticRothEqAdd]; positivity
  · exact absurd rfl hi
/-- 由Finset.sum_pos推出和式为正。 -/
private lemma sumPos_6 {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, arithmeticRoth_102 m i :=
  Finset.sum_pos (fun i hi => valuePos_232 hm i (fun h => h3 (h ▸ hi))) ht
/-- 分情形证明NoVanishingSubsum。 -/
private lemma corollariesUnivCond {m : ℕ} (hm : 1 ≤ m) :
    Corollaries.NoVanishingSubsum (arithmeticRoth_102 m) := by
  intro s hs hsuAux
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hsuAux ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := sumPos_6 hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have haddAux := Finset.sum_compl_add_sum s (arithmeticRoth_102 m)
    rw [sumEqZero_53] at haddAux
    intro h0
    rw [h0] at haddAux
    linarith
  · exact (sumPos_6 hm s hs h3).ne'
/-- 整理多项式得乘积恒等式。 -/
private lemma natAbsEqPow (m : ℕ) :
    (∏ j, arithmeticRoth_102 m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, arithmeticRoth_102 m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, arithmeticRothEqOne, arithmeticRothEqPow_2, arithmeticRothEqAdd, arithmeticRothEqPow]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]
/-- 由整数约束推出乘积的上界。 -/
private lemma naturalRadicalLePow_5 {k : ℕ} (hk : 1 ≤ k) :
    naturalRadical (∏ j, arithmeticRoth_102 (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : naturalRadical ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact naturalRadicalLeA_2 (by norm_num) (by positivity)
  rw [natAbsEqPow]
  calc naturalRadical (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ naturalRadical (3 * (4 ^ k - 1) ^ 4) * naturalRadical ((4 ^ k - 1 + 1) ^ 4) := naturalRadicalBound_11 _ _
    _ ≤ (naturalRadical 3 * naturalRadical ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (naturalRadicalBound_11 _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (naturalRadicalLeA_3 (by norm_num))
          (naturalRadicalLeA_2 hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring
/-- 由线性关系推出CorollariesCond_264。 -/
theorem maxMaxLt : CorollariesCond_264 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have hTendstoEqBy : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, hk1Aux, hbig⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp hTendstoEqBy).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at hbig
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have hradAux := naturalRadicalLePow_5 hk1Aux
  have h := hN (arithmeticRoth_102 (4 ^ k - 1)) (sumEqZero_53 _) (univEqOne_7 _)
    (corollariesUnivCond hm1) 1
  rw [arithmeticRothEqPow_2] at h
  set m := 4 ^ k - 1
  set R : ℝ := (naturalRadical (∏ j, arithmeticRoth_102 m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (naturalRadicalPos_3 _)
  have hDimEqAdd : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast hradAux
  have hcomapA : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) hDimEqAdd (le_max_right _ _)
  have e3A : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have e4 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have e5 : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := e5.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := e4
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [e3A]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M21029 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由多项式不等式推出ComputableCond_23。 -/
theorem inlInrLog_3 {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hU : NumFieldFinitePlaceCond_21)
    (h1 : NumFieldFormHeightCond_4) (hB : NumFieldFormHeightCond) (hunitAux_7 : NumFieldFinitePlaceCond_8) : ComputableCond_23 (arithmeticRoth_46 A) := by
  intro n d K _ _ hd T a x hx hsum hValLeOne
  obtain ⟨hA0Aux, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, inlInr, _⟩ := hunitAux_7 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hd1Aux : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (arithmeticRoth_46 A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [arithmeticRoth_46]; push_cast; ring
  rw [hcast]
  have hCastNonnegEq_46 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have hb0Aux : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, hValLeOne, hA0Aux, hAD, hcast, hCastNonnegEq_46, hb0Aux, hn0Aux with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, hA0Aux, _, _, hCastNonnegEq_46, hb0Aux, hn0Aux =>
    have honeA := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := by positivity
    have hcoefA : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right hcoefA (by positivity : (0 : ℝ) ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))
    nlinarith
  | m + 2, a, x, hx, hsum, hValLeOne, hA0Aux, _, _, hCastNonnegEq_46, hb0Aux, hn0Aux =>
    obtain ⟨hHcast_5, hN1, hLamEq_2⟩ := hU K (m + 2) T a x hx hsum hValLeOne
    have hs : ∑ i, consAux_6 a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [consAux_6, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (consAux_6 a x) hs hHcast_5
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have hLogEqDivLeSelf : Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (idealAbsNorm T) := div_le_self inlInr hd1Aux
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have hM0Aux : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : logRadical (consAux_6 a x) ≤ Real.log (idealAbsNorm T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have hCsubN : Real.log (idealAbsNorm T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) := by
      nlinarith [mul_nonneg hM0Aux hD0, mul_nonneg hM0Aux inlInr]
    have i1A := mul_le_mul_of_nonneg_left hCsubN hc0
    have i2A : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCastNonnegEq_46
    have i3A : ((m + 2 : ℕ) : ℝ) * formHeight a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0Aux
    have hS0 : 0 ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := by linarith
    linarith
/-- 由多项式不等式推出ComputableCond_20。 -/
theorem oneLePowExfalso {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hZImpl : UnivGcdCond_7)
    (h2 : UnivGcdCond_6) : ComputableCond_20 (arithmeticRoth_49 A) := by
  intro n a hsum hgcd hValLeOne i
  have hIdealMembershipEqDiscr : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (primeFactorsAux m : ℝ) → (1 : ℝ) ≤ (2 * (primeFactorsAux m : ℝ)) ^ arithmeticRoth_49 A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, hValLeOne, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, hValLeOne, i =>
    have hNeA : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hValLeOne {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := hZImpl 1 a hgcd hNeA
    have h01Aux : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a h01Aux hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact hIdealMembershipEqDiscr _ (by linarith)
  | m + 2, a, hsum, hgcd, hValLeOne, i =>
    have hNeA : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hValLeOne {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := hZImpl (m + 2) a hgcd hNeA
    have hNatDegreeEqBy_3 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have hUnivCondEqBy : NoVanishingSubsum (fun j => (a j : ℚ)) := by
      intro I hI hSupportMonomEq h
      apply hValLeOne I hI hSupportMonomEq
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hNatDegreeEqBy_3 hUnivCondEqBy
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNeA i)
    have hLog3 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hNatAbsEq_3 : (0 : ℝ) < primeFactorsAux (∏ j, (a j).natAbs) := by linarith
    have hLogEqLogNonneg_89 : 0 ≤ Real.log (primeFactorsAux (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have hLogEqLogLeLog_28 : Real.log |(a i : ℝ)| ≤ Real.log (arithmeticRoth_4 a) := Real.log_le_log (by linarith) (hle i)
    have hA0Aux : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((arithmeticRoth_49 A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [arithmeticRoth_49]; push_cast; ring
    rw [hcast]
    have hb0Aux : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hb0Aux ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg hA0Aux hLogEqLogNonneg_89, mul_nonneg hb0Aux hLogEqLogNonneg_89, mul_le_mul_of_nonneg_left hLog3 hA0Aux]
end Arithmetic.Roth.Subspace
end
end

/- P.M11434 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求乘积非负。 -/
def NumFieldAffineHeightCond_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ affHt a ∧ affHt x ≤ affHt (fun i => a i * x i) + n * affHt a
/-- 取arithmeticRoth_68为A n d t + n。 -/
def arithmeticRoth_68 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n
/-- 由线性关系推出ComputableCond_45。 -/
theorem keyLog {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hC : NumFieldAffineHeightCond_8) (hB : NumFieldFormHeightCond) :
    ComputableCond_45 (arithmeticRoth_68 A) := by
  intro n d t hn K _ _ hd a x ha hsum hValLeOne
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum hValLeOne
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hcast : (arithmeticRoth_68 A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [arithmeticRoth_68]; push_cast; ring
  rw [hcast]
  have hA0Aux : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affHt a) := mul_le_mul_of_nonneg_left (by linarith) hA0Aux
  have h2 : (n : ℝ) * affHt a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affHt a) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0Aux
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + affHt a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + affHt a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + affHt a) := by
    ring
  rw [e1]
  linarith
/-- 由hA推出该结论。 -/
theorem primrecNatAdd_3 (h : ManyTermAbcComputable) (hC : NumFieldAffineHeightCond_8) (hB : NumFieldFormHeightCond) : ComputableComputableCond_8 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    keyLog hW hC hB⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M75957 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明affHt恒等式。 -/
private theorem affineHeightEqHeight_5 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    affHt x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  have h : relativeLogHeight x = Height.mulHeight x := by
    rw [NumberField.mulHeight_eq hx]
    rfl
  rw [affHt, h, Height.logHeight_eq_log_mulHeight]
/-- 用归纳法证明对数高度的上界。 -/
private theorem heightBound_22 {m : ℕ} {ι : Type} (s : Finset ι) (y : ι → Fin m → K) :
    Height.logHeight (∏ k ∈ s, y k) ≤ ∑ k ∈ s, Height.logHeight (y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Height.logHeight_one]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (Height.logHeight_mul_le _ _).trans (by linarith)
/-- 逐点验证对数高度的上界。 -/
private theorem heightBound_27 {n : ℕ} (a : Fin (n + 1) → K) :
    Height.logHeight (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) ≤
      n * Height.logHeight a := by
  have e : (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) =
      ∏ k : Fin n, a ∘ fun i : Fin (n + 1) => i.succAbove k := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [e]
  refine (heightBound_22 _ _).trans ?_
  calc ∑ k : Fin n, Height.logHeight (a ∘ fun i : Fin (n + 1) => i.succAbove k)
      ≤ ∑ _k : Fin n, Height.logHeight a :=
        Finset.sum_le_sum fun k _ => Height.logHeight_comp_le _ _
    _ = n * Height.logHeight a := by simp
/-- 分情形证明该结论。 -/
theorem finrankFinrankPos_16 : NumFieldAffineHeightCond_8 := by
  intro K _ _ n a x ha
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have ha0 : a ≠ 0 := fun h => ha 0 (congrFun h 0)
  have hA : 0 ≤ affHt a := by
    rw [affineHeightEqHeight_5 ha0]
    exact div_nonneg (Height.logHeight_nonneg a) hd.le
  refine ⟨hA, ?_⟩
  by_cases hx : x = 0
  · have e : (fun i => a i * x i) = x := by
      funext i
      simp [hx]
    rw [e]
    have : (0 : ℝ) ≤ n * affHt a := mul_nonneg (Nat.cast_nonneg n) hA
    linarith
  have hax : (fun i => a i * x i) ≠ 0 := by
    intro h
    apply hx
    funext i
    have h' := congrFun h i
    simp only [Pi.zero_apply, mul_eq_zero] at h' ⊢
    exact h'.resolve_left (ha i)
  rw [affineHeightEqHeight_5 hx, affineHeightEqHeight_5 hax, affineHeightEqHeight_5 ha0]
  have hP : (∏ j, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have hxe : x = ((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) *
      fun i => a i * x i := by
    funext i
    have hi : (∏ j, a j) = a i * ∏ k : Fin n, a (i.succAbove k) := Fin.prod_univ_succAbove a i
    have hci : (∏ k : Fin n, a (i.succAbove k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => ha _
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hi, mul_inv]
    calc x i = ((a i)⁻¹ * a i) * ((∏ k : Fin n, a (i.succAbove k))⁻¹ * ∏ k : Fin n, a (i.succAbove k)) *
          x i := by rw [inv_mul_cancel₀ (ha i), inv_mul_cancel₀ hci]; ring
      _ = _ := by ring
  have key : Height.logHeight x ≤
      Height.logHeight (fun i => a i * x i) + n * Height.logHeight a := by
    calc Height.logHeight x
        = Height.logHeight (((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) *
            fun i => a i * x i) := congrArg _ hxe
      _ ≤ Height.logHeight ((∏ j, a j)⁻¹ • fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) +
            Height.logHeight (fun i => a i * x i) := Height.logHeight_mul_le _ _
      _ = Height.logHeight (fun i : Fin (n + 1) => ∏ k : Fin n, a (i.succAbove k)) +
            Height.logHeight (fun i => a i * x i) := by
          rw [Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hP)]
      _ ≤ n * Height.logHeight a + Height.logHeight (fun i => a i * x i) := by
          have := heightBound_27 a
          linarith
      _ = Height.logHeight (fun i => a i * x i) + n * Height.logHeight a := by ring
  have e2 : Height.logHeight (fun i => a i * x i) / (Module.finrank ℚ K : ℝ) +
      n * (Height.logHeight a / (Module.finrank ℚ K : ℝ)) =
      (Height.logHeight (fun i => a i * x i) + n * Height.logHeight a) / (Module.finrank ℚ K : ℝ) := by
    ring
  rw [e2]
  exact div_le_div_of_nonneg_right key hd.le
end Arithmetic.Roth.Subspace
end
end

/- P.M45926 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由线性关系推出NumFieldMaxCond_2。 -/
theorem consFinrank : NumFieldMaxCond_2 := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ relativeLogHeight x := relativeLogHeightCons_2 x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α]) = relativeLogHeight x := by
    unfold formHeight affHt
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infiniteNorm w x := by
    unfold infiniteNorm
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have hpowA : infiniteNorm w x ≤ infiniteNorm w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have hrestA : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infiniteNorm w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have hprodA : infiniteNorm w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans hpowA)) hrestA
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v x := one_le_finprod hF
  unfold relativeLogHeight
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := hw.trans (hpowA.trans hprodA)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin
end Arithmetic.Roth.Subspace
end
end

/- P.M38509 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}
/-- 化简后证明和式恒等式。 -/
theorem sumEq_692 {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]
/-- 用外延性验证该结论。 -/
theorem sumUnivOne (hL : NumFieldExpCond_8) (hB : NumFieldFormHeightCond) (d t : ℕ) : NumFieldWeierstrassCurveCond_17 1 d t d := by
  intro F _ _ hd σ α x hNeA
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at hNeA ⊢
  have hα : α 0 ≠ 0 := by intro h; apply hNeA; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply hNeA; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ arithmeticRoth_4 x := hB.2 1 x hx
  obtain ⟨_, logHeightAux_15⟩ := hB.1 F 1 α
  have basisAux_18 := hL F σ (α 0) hα
  rw [hd] at basisAux_18
  have periodPair : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [periodPair] at basisAux_18
  have hNormEqBy_24 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hpowA : arithmeticRoth_4 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ formHeight α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * formHeight α ≤ (d : ℝ) * formHeightLog α :=
    mul_le_mul_of_nonneg_left (show formHeight α ≤ formHeightLog α by linarith) (Nat.cast_nonneg d)
  have hexpAux : Real.exp (-((d : ℝ) * formHeightLog α)) ≤ Real.exp (-((d : ℝ) * formHeight α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * formHeightLog α)) * arithmeticRoth_4 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * formHeightLog α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * formHeight α)) := by rw [mul_one]; exact hexpAux
    _ ≤ ‖σ (α 0)‖ := basisAux_18
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) hNormEqBy_24
/-- 用反证法证明maxAux_31。 -/
theorem maxHa (hQ : ArithRothCond_4 A) (hL : NumFieldExpCond_8) (hC : NumFieldFormHeightCond_8) (hE : NumFieldFormHeightCond_9)
    (hF : NumFieldLinearIndependent_6) (hB : NumFieldFormHeightCond) (m d t : ℕ) (ih : NumFieldWeierstrassCurveCond_17 (m + 1) d t (maxAux_31 A (m + 1) d t)) :
    NumFieldWeierstrassCurveCond_17 (m + 2) d t (maxAux_31 A (m + 2) d t) := by
  intro F _ _ hd σ α x hNeA
  have hMaxEq_60 : maxAux_31 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (maxAux_31 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with hQEqAdd
  set a' : ℕ := maxAux_31 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at hNeA
  have hs1 : 1 ≤ arithmeticRoth_4 x := hB.2 _ x hx
  obtain ⟨hα0, logHeightAux_15⟩ := hB.1 F _ α
  set hh := formHeightLog α with permAux_12
  have hh1Impl : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push Not at h; apply hNeA; simp [h]
  obtain ⟨hind, hHprod_3, hprodA⟩ := hF F (m + 2) α i₀ hi₀
  set Lx := ‖∑ i, σ (α i) * (x i : ℂ)‖ with hOneLeLog
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE0 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hMaxEq_54 : (0 : ℝ) ≤ (maxAux_31 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases finsuppSingle_53 : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ Lx
  · have hWithZeroEq : Real.exp (-((maxAux_31 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((maxAux_31 A (m + 2) d t : ℝ) * hh)) * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ Lx := by rw [one_mul]; exact finsuppSingle_53
  push Not at finsuppSingle_53
  have hprodle : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (consSingle_2 α (succAux_6 i₀ i) j) * (x j : ℂ)‖ ≤
      arithmeticRoth_4 x ^ (-e) := by
    calc _ ≤ Lx * arithmeticRoth_4 x ^ (m + 2 - 1) := hprodA σ x
      _ ≤ arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * arithmeticRoth_4 x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right finsuppSingle_53.le (by positivity)
      _ = arithmeticRoth_4 x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases hbig : (Q : ℝ) * listHeightLog_2 (consSingle_2 α) < Real.log (arithmeticRoth_4 x)
  · obtain ⟨y, hy0, hyx, hHhh⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (consSingle_2 α) (succAux_6 i₀) hind x hx hprodle hbig
    rw [hHprod_3] at hHhh
    obtain ⟨α', x', hsum', hIteEqLeftEq, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have hvalAux : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← sumEq_692, ← sumEq_692, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := hvalAux ▸ hNeA
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have hs1' : 1 ≤ arithmeticRoth_4 x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [hvalAux] at key
    refine le_trans ?_ key
    obtain ⟨_, hHhh_2⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ arithmeticRoth_4 y := hB.2 _ y hy0
    have hLog3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have isUnitAux_124 : Real.log (2 * arithmeticRoth_4 y) = Real.log 2 + Real.log (arithmeticRoth_4 y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : formHeightLog α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : formHeightLog α' = hh + (formHeight α' - formHeight α) := by simp only [permAux_12, formHeightLog]; ring
      rw [hdiff]
      have multinomialAux_2 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ maxAux_31 A (m + 2) d t := by
      rw [hMaxEq_60]; exact_mod_cast le_max_right _ _
    have hexpAux : Real.exp (-((maxAux_31 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * formHeightLog α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * formHeightLog α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (maxAux_31 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have hpowA : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ arithmeticRoth_4 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ arithmeticRoth_4 x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ arithmeticRoth_4 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hIteEqLeftEq (by push_cast; linarith)
    exact mul_le_mul hexpAux hpowA (by positivity) (by positivity)
  · push Not at hbig
    rw [hHprod_3] at hbig
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply hNeA; rw [← sumEq_692, h, map_zero]
    have basisAux_18 := hL F σ _ hβ
    rw [sumEq_692, hd] at basisAux_18
    have hcoverAdm := hC F (m + 2) α x hx
    have hLogLeAdd_2 : Real.log (((m + 2 : ℕ) : ℝ) * arithmeticRoth_4 x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (arithmeticRoth_4 x) := Real.log_mul (by positivity) (by linarith)
    rw [hLogLeAdd_2] at hcoverAdm
    have log153 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have house8 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) hh1Impl
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ maxAux_31 A (m + 2) d t := by
      rw [hMaxEq_60]; exact_mod_cast le_max_left _ _
    push_cast at hmax log153 house8 hcoverAdm
    have h1 : formHeight ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ (maxAux_31 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (maxAux_31 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((maxAux_31 A (m + 2) d t : ℝ) * hh)) * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((maxAux_31 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * formHeight ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ Lx := basisAux_18
/-- 用归纳法证明ComputableCond_24。 -/
theorem succMaxHa (hQ : ArithRothCond_4 A) (hL : NumFieldExpCond_8) (hC : NumFieldFormHeightCond_8) (hE : NumFieldFormHeightCond_9)
    (hF : NumFieldLinearIndependent_6) (hB : NumFieldFormHeightCond) : ComputableCond_24 (maxAux_31 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x hNeA; simp at hNeA
  | succ m =>
    induction m with
    | zero => exact sumUnivOne hL hB d t
    | succ m ih => exact maxHa hQ hL hC hE hF hB m d t ih
end Arithmetic.Roth.Subspace
end
end

/- P.M88576 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 分情形证明ComputableCond_35。 -/
theorem computableCond_26 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) (hF : NumFieldLinearIndependent_3)
    (shift6 : NumFieldConsRoundCond) (isInt182 : NumFieldLinearIndependent_5) (hR : NumFieldLinearIndependent_4) (hB : NumFieldFormHeightCond) : ComputableCond_35 (arithmeticRoth_47 A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, logHeightAux_15⟩ := hB.1 F n α
  have hh1Impl : 1 ≤ formHeightLog α := by linarith
  have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hCastPos : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hRoundEqAbsNonneg : ∀ i, 0 ≤ roundAux ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have hGenNeMulNeZero : 0 ≤ ∏ i, roundAux ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => hRoundEqAbsNonneg i
  have hPowEqPowLeOfLeOne_3 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow hq1Aux (by positivity)
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAevalGtElim : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (arithmeticRoth_47 A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [arithmeticRoth_47]; push_cast; ring
  rw [hcast]
  set supportFilter_10 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with negYAux
  set Bc : ℝ := ((n : ℝ) + 1) + supportFilter_10 + d * (n + 2 + supportFilter_10) with hBc
  have hValueNonneg_82 : 0 ≤ Bc := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + Bc) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * formHeightLog α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * formHeightLog α := by positivity
    linarith
  push Not at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * formHeightLog α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * formHeightLog α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨hlinAux, hHprod_2, hprodA⟩ := hF F n α σ q
  have prodMulDistribHprod := shift6 F n α σ q hq
  rw [hd] at prodMulDistribHprod
  set x := consRound σ α q with hxdef
  have hx0 : x 0 = q := by simp [hxdef, consRound]
  have hxneImpl : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have hArithRothEq_4 : 1 ≤ arithmeticRoth_4 x := hB.2 _ x hxneImpl
  have evalDerivative_2 : |(q : ℝ)| ≤ arithmeticRoth_4 x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [arithmeticRoth_4, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * formHeight α) with hE
  have hE1 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * formHeight α) := Real.one_le_exp (by positivity)
    linarith
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLog20 : Real.log E ≤ (1 + d) * formHeightLog α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * formHeight α ≤ d * formHeightLog α := mul_le_mul_of_nonneg_left (by linarith) hd0Aux
    linarith
  have hLogEqLogNatCastNonneg_9 : 0 ≤ Real.log E := Real.log_nonneg hE1
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with he2Impl
  have hExpEqBy : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [he2Impl]; push_cast; field_simp; ring
  have hE2Nonneg : 0 ≤ e2 := by positivity
  have hpreimageSub : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [hExpEqBy]; linarith
      exact mul_le_of_le_one_right hLogEqLogNatCastNonneg_9 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have hOfRealHom : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
      (x j : ℂ)‖ ≤ arithmeticRoth_4 x ^ (-e2) := by
    rw [hprodA]
    have hsplit : |(q : ℝ)| * ∏ i, roundAux ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add hCastPos]; simp
    rw [hsplit]
    have hMLeR_2 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ hpreimageSub (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hq1Aux (by rw [hExpEqBy]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [hMLeR_2]; ring
      _ ≤ arithmeticRoth_4 x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) prodMulDistribHprod (by linarith)
  have logAux_150 : Real.log |(q : ℝ)| ≤ Bc * formHeightLog α := by
    have hLogEqLogLeLog_36 : Real.log |(q : ℝ)| ≤ Real.log (arithmeticRoth_4 x) := Real.log_le_log hCastPos evalDerivative_2
    have multinomialAux_2 : supportFilter_10 * listHeightLog_2 (consSingle α) ≤ supportFilter_10 * formHeightLog α := mul_le_mul_of_nonneg_left hHprod_2 hAevalGtElim
    by_cases hbig : supportFilter_10 * listHeightLog_2 (consSingle α) < Real.log (arithmeticRoth_4 x)
    · obtain ⟨y, hy0, hyx, hHhh⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (consSingle α) id
          hlinAux x hxneImpl hOfRealHom hbig
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ arithmeticRoth_4 y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hLogEq_312 : Real.log (((n : ℝ) + 1) * arithmeticRoth_4 y) = Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [hLogEq_312] at hrel
      have hAddEqLeMulOfOneLeRight : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * formHeightLog α := le_mul_of_one_le_right (by positivity) hh1Impl
      have hyh : Real.log (arithmeticRoth_4 y) ≤ supportFilter_10 * formHeightLog α := hHhh.trans multinomialAux_2
      have hinner : formHeight α + (Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y)) ≤
          (n + 2 + supportFilter_10) * formHeightLog α := by linarith
      have := mul_le_mul_of_nonneg_left hinner hd0Aux
      rw [hBc]; linarith
    · push Not at hbig
      have hDLtQ : 0 ≤ (d : ℝ) * (n + 2 + supportFilter_10) := by positivity
      have hQLeB : supportFilter_10 ≤ Bc := by rw [hBc]; linarith
      have : supportFilter_10 * formHeightLog α ≤ Bc * formHeightLog α := mul_le_mul_of_nonneg_right hQLeB (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * formHeightLog α)) ≤ roundAux ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := isInt182 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have hMulMemLattice : Real.log (2 * arithmeticRoth_4 x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hinAux : formHeight α + Real.log (2 * arithmeticRoth_4 x) ≤ (3 + d + Bc) * formHeightLog α := by linarith
    have := mul_le_mul_of_nonneg_left hinAux hd0Aux
    rw [hc]; linarith
  have hPolyEqBy_2 : Real.exp (-((n : ℝ) * c * formHeightLog α)) ≤ ∏ i, roundAux ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * formHeightLog α)) = ∏ _i : Fin n, Real.exp (-(c * formHeightLog α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, roundAux ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have hfinalImpl : Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightLog α)) ≤ Real.exp (-((n : ℝ) * c * formHeightLog α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * formHeightLog α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + Bc)) * formHeightLog α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightLog α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, roundAux ((q : ℝ) * σ (α i)) := hfinalImpl.trans hPolyEqBy_2
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left hGenNeMulNeZero hPowEqPowLeOfLeOne_3
end Arithmetic.Roth.Subspace
end
end

/- P.M38398 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 分情形证明ComputableCond_37。 -/
theorem hcoefCastRingHom {A : ℕ → ℕ → ℕ → ℕ} (hL : ComputableCond_24 A) (hP : NumFieldFormHeightCond_11) (hS : PolyNatDegreeCond_11)
    (hM : PolyNatDegreeCond_13) (hR : PolyNatDegreeCond_17) (hH : NumFieldMaxCond_2) (iSupConstZero : PolyNatDegreeCond_9) (hB : NumFieldFormHeightCond) :
    ComputableCond_37 (arithmeticRoth_48 A) := by
  intro k d t F _ _ hd σ α P hP0 hdegAux β hβ hNeA
  obtain ⟨hM1, hcoefA⟩ := hM k P hP0 hdegAux
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with hMdefA
  have hMPos : 0 < M := by linarith
  obtain ⟨hα0, logHeightAux_15⟩ := hB.1 F 1 ![α]
  set hh := formHeightLog ![α] with isLocalAux
  have hh1Impl : 1 ≤ hh := by linarith
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hA0Aux : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (arithmeticRoth_48 A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [arithmeticRoth_48]; push_cast; ring
  rw [hcast]
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogEqLogNonneg_28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLamBound_6 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := iSupConstZero k P hP0 hdegAux (σ α) β hPa hβ (Ne.symm hNeA)
    refine le_trans ?_ hsep
    apply mul_le_mul _ hLamBound_6 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P hdegAux
  have hne0 : ∑ j, σ (arithmeticRoth_66 k α j) * (formCoeffs k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have hlinAux := hL (k + 1) d t F hd σ (arithmeticRoth_66 k α) (formCoeffs k P) hne0
  rw [← hsum] at hlinAux
  have oneLeExpExp := hR k P hdegAux (σ α) β hβ
  have hcvImpl : formCoeffs k P ≠ 0 := by
    intro h; apply hne0; simp [h]
  have hs1 : 1 ≤ arithmeticRoth_4 (formCoeffs k P) := hB.2 _ _ hcvImpl
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (arithmeticRoth_66 k α)
  have hpowA := hP F k α
  have hEvalDistinct : formHeightLog (arithmeticRoth_66 k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : formHeightLog (arithmeticRoth_66 k α) = hh + (formHeight (arithmeticRoth_66 k α) - formHeight ![α]) := by
      simp only [isLocalAux, formHeightLog]; ring
    rw [e1]
    have : (k : ℝ) * formHeight ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) hk0Aux
    nlinarith
  have logMax_18 := hH F σ α
  rw [hd] at logMax_18
  set HsA := max 1 ‖σ α‖ with hHs
  have hLeMaxLeftEq_40 : 1 ≤ HsA := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have naturalAux_42 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have hE0 : 0 ≤ E := by rw [naturalAux_42]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ arithmeticRoth_4 (formCoeffs k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hcoefA (by linarith)
  have hAddLePmin : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow hAddLePmin.le hMPos.le, Real.rpow_def_of_pos hAddLePmin, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * HsA ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * HsA ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * arithmeticRoth_4 (formCoeffs k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := hlinAux
      _ ≤ ‖σ α - β‖ * 2 ^ k * HsA ^ k * M := oneLeExpExp
      _ = ‖σ α - β‖ * (2 ^ k * HsA ^ k * M) := by ring
  have hMulEqOne_2 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [naturalAux_42]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hMPos]; ring_nf
  have hLinearMapEqInfEqRight : HsA ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) logMax_18 k
  have hPowEqExp_2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log hAddLePmin, Real.log_pow]
  have hexpAux : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * HsA ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight ![α]))) := by
          rw [hPowEqExp_2]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left hEvalDistinct hA0Aux
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [naturalAux_42]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hLog3 hk0Aux
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) hd0Aux
            have := mul_le_mul_of_nonneg_left hc hk0Aux
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hk0Aux hLog3
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) hh1Impl
          have h6Aux : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, h6Aux]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * HsA ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * HsA ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * HsA ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [hMulEqOne_2]; exact mul_le_mul_of_nonneg_right hexpAux (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * HsA ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY
end Arithmetic.Roth.Subspace
end
end

/- P.M45540 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由hi推出infiniteNorm为正。 -/
private theorem infiniteNormPos_3 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)
/-- 由hi推出finiteNorm为正。 -/
private theorem finiteNormPos_2 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)
/-- 分情形证明乘积为正。 -/
private theorem prodPos_3 {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos
/-- 由mul_pos推出relativeLogHeight为正。 -/
private theorem relativeLogHeightPos_2 {y : Fin n → K} (hy : y ≠ 0) : 0 < relativeLogHeight y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNormPos_3 w hy) _)
    (prodPos_3 fun v => finiteNormPos_2 v hy)
/-- 改写后证明和式的上界。 -/
private theorem sumLeM (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
/-- 改写后证明Fin非零。 -/
private theorem succNeZero_2 (hn : 1 ≤ n) {x : Fin (n + 1) → K} (hx : NoVanishingSubsum x) :
    (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have hNeA : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) hNeA
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)
/-- 用归纳法证明该结论。 -/
theorem haveISucc : NumFieldUnivCondCond_2 := by
  intro K _ _ n hn x hs hx
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := succNeZero_2 hn hx
  have hValueNonneg_37 : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ≤ infiniteNorm w x := by
    intro w
    simp only [infiniteNorm]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [infiniteNorm]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, finiteNorm v x = finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [finiteNorm]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact sumLeM v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormPos_3 w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (infiniteNormPos_3 w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * infiniteNorm w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormPos_3 w hValueNonneg_37).le _)
            (fun w _ => pow_le_pow_left₀ (infiniteNormPos_3 w hValueNonneg_37).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hMvPolyEqZero_3 : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) :=
    prodPos_3 fun v => finiteNormPos_2 v hy0
  have hR : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) := by
    unfold relativeLogHeight
    rw [finprod_congr hF]
  have natAddAux_5 : relativeLogHeight (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) := rfl
  have hBddAboveRange := relativeLogHeightPos_2 hy0
  have le1Impl : relativeLogHeight (fun j : Fin n => x j.succ) ≤ relativeLogHeight x := by
    rw [hR, natAddAux_5]
    exact mul_le_mul_of_nonneg_right hP1 hMvPolyEqZero_3.le
  have le2Impl : relativeLogHeight x ≤ (n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight (fun j : Fin n => x j.succ) := by
    rw [hR, natAddAux_5, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 hMvPolyEqZero_3.le
  constructor
  · unfold affHt
    exact div_le_div_of_nonneg_right (Real.log_le_log hBddAboveRange le1Impl) hd.le
  · unfold affHt
    have diffExp : Real.log (relativeLogHeight x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (relativeLogHeight (fun j : Fin n => x j.succ)) := by
      calc Real.log (relativeLogHeight x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (hBddAboveRange.trans_le le1Impl) le2Impl
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' hBddAboveRange.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
end Arithmetic.Roth.Subspace
end
end
