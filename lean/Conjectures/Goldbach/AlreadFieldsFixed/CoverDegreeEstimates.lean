import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.SquareZeroLifts
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationCoefficients
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在覆盖的构造中比较次数的幂和对数误差。 -/

/- P.M86077 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
omit [Fact p.Prime] in
/-- 化简后证明和式恒等式。 -/
private theorem addEq_99 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b
    := by
  simp [idlEqP, map_add]
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem qMemDep_3 {ω : ι → ℝ} {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x
    ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 改写后证明属于smDep。 -/
private theorem mulMemDep_12 {ω : ι → ℝ} {x y : ℝ} {P Q : psIdl K dep} (hP : P ∈ smDep p dep K ω x)
    (hQ : Q ∈ smDep p dep K ω y) : P * Q ∈ smDep p dep K ω (x + y) := by
  classical
  rw [depIffSupp] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [addEq_99]
  exact add_le_add (hP b hb) (hQ c hc)
/-- 改写后证明属于smDep。 -/
private theorem depMembership_2 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  rw [depIffSupp]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [idlEqP]
/-- 用归纳法证明属于smDep。 -/
private theorem powMemDep_6 {ω : ι → ℝ} {x : ℝ} {P : psIdl K dep} (hP : P ∈ smDep p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ smDep p dep K ω (k * x) := by
  induction k with
  | zero => simpa using depMembership_2 ω
  | succ k ih =>
    rw [pow_succ]
    have h := mulMemDep_12 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h
/-- 改写后证明属于smDep。 -/
private theorem depMembership_21 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 *
    natBd p v) := by
  rw [depIffSupp]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
omit [Fact p.Prime] in
/-- 改写后证明idlEqP非负。 -/
private theorem unfoldFinsuppLe_2 (a : ProjH dep) : 0 ≤ idlEqP p (1 : ι → ℝ) a := by
  unfold idlEqP
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, natBd]; positivity) _
end Degrees
section Growth
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_177 (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticAux a x := rfl
    _ ≤ G x := hG.2 x
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_247 (hG : MonotoneCond a G) {u v z : ℕ} (hu : u ≤ z) (hvAux : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := powBoundAux_177 hG z
  nlinarith [Nat.mul_le_mul hu hvAux]
/-- 用归纳法证明幂的上界。 -/
private theorem powBoundAux_6 (hG : MonotoneCond a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hstepA : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := powBoundAux_177 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hstepA _ _)
/-- 改写后证明幂的上界。 -/
private theorem powBoundAux_386 (hG : MonotoneCond a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h
end Growth
section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}
/-- 改写后证明AevalCond_2。 -/
private theorem wittVectorGt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (PFC p)} (hc :
    AevalCond_2 I c)
    (S : Type) [CommRing S] [Algebra (PFC p) S] :
    AevalCond_2 I fun g => WittVector.map (algebraMap (PFC p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (PFC p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
end Points
section sectionsAux_3
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_396 (hG : MonotoneCond a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticAux a x := rfl
    _ ≤ G x := hG.2 x
/-- 由h.trans推出幂的上界。 -/
private theorem xLePow_4 (hG : MonotoneCond a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (powBoundAux_6 hG hij le_rfl)
/-- 由整数约束推出和式的上界。 -/
private theorem addLeMax (hG : MonotoneCond a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvAux : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvAux
  rw [Function.iterate_succ_apply']
  omega
/-- 由整数约束推出乘积的上界。 -/
private theorem mulLeMax_2 (hG : MonotoneCond a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvAux : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvAux
  rw [Function.iterate_succ_apply']
  omega
/-- 由powBoundAux_6推出幂的上界。 -/
private theorem xLePow_23 (hG : MonotoneCond a G) (i x : ℕ) : x ≤ G^[i] x :=
  powBoundAux_6 hG (Nat.zero_le i) le_rfl
end sectionsAux_3
section ForAllDataFrameCond_3
variable {γ Φ : Type} {s : ℕ}
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree_53 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 由hq.1.trans推出g'。 -/
private theorem boundedDegree_57 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : NatDegreeBddDegreeCond g q) : NatDegreeBddDegreeCond g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_53 h (hq.2 k)⟩
/-- 由hV.1推出IsAdmissible。 -/
private theorem isAdmissibleAux_4 [Fintype γ] [Fintype Φ] {𝓜 : BinGauss γ s Φ Unit} {I : Ideal (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : IsAdmissible g 𝓜 I) (h : g ≤ g') : IsAdmissible g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, boundedDegree_53 h hV.2.2.2.1, boundedDegree_57 h hV.2.2.2.2.1,
    fun f => boundedDegree_57 h (hV.2.2.2.2.2.1 f), fun β => boundedDegree_53 h (hV.2.2.2.2.2.2
        β)⟩
/-- 由多项式不等式推出eval₂的上界。 -/
private theorem evalLeTotalDegree {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd
end ForAllDataFrameCond_3
section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PFC p)}
/-- 取elimInrDep_8为⟨(l, 0), hn⟩。 -/
private def elimInrDep_8 {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
/-- 改写后证明属于smDep。 -/
private theorem subfieldMembership_3 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (elimInrDep_8 hn l) : MatCoeffCarrier (PFC p) n ι) ∈ smDep p (fun _ : ι => n) (PFC p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := depMembership_21 (p := p) (K := PFC p) (1 : ι → ℝ) (elimInrDep_8 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, natBd, elimInrDep_8, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]
/-- 由map_pow推出系数恒等式。 -/
private theorem coeffEq_4 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k
/-- 由hR推出WittVectorMvPolyCond。 -/
private theorem arithmeticAux_152 {b D k k' : ℕ} {P : MatCoeffCarrier (PFC p) n Φ} (hP : WittVectorMvPolyCond 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : WittVectorMvPolyCond 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, hvAux⟩ := hP f
  ⟨R, qMemDep_3 hR (by exact_mod_cast hk), hvAux⟩
/-- 改写后证明幂恒等式。 -/
private theorem powEq_157 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key
/-- 清分母后证明WittVectorMvPolyCond。 -/
private theorem oneLePowOut_2 (hn : 0 < n) (hH : AevalCondIsUnitCond 𝓜 I) (hc : AevalCond_2 I c) {b D
    k : ℕ}
    {P : MatCoeffCarrier (PFC p) n Φ} (hP : WittVectorMvPolyCond 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ} (hir : i ≤ r) :
    WittVectorMvPolyCond 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, hValueEqZero_16⟩ := hP f
  have hq1Aux : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hPowEqLeMulOfPosRight : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r hq1Aux)
  let Z : Option Φ → MatCoeffCarrier (PFC p) n (ζ ⊕ Option Φ) := fun o => X (elimInrDep_8 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => subfieldMembership_3 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mulMemDep_12 hR (mulMemDep_12 (powMemDep_6 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (powMemDep_6 (hw none) (r * p ^ (n - 1) - i)))
    refine qMemDep_3 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub hPowEqLeMulOfPosRight]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u hptAux
    have hinv := (hH _ _ T Θ v (wittVectorGt hc S) hptAux.1 hptAux.2.1 hptAux.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' hPowEqLeMulOfPosRight).symm⟩
    rw [map_mul, map_pow, map_sub, hValueEqZero_16 S T Θ v u hptAux, hN, Nat.add_sub_cancel_left]
    simp only [mvPolyIteratedPreimage, WittVectorData.mvPolyAux_81, WittVectorData.elimEvalEq, WittVector.mul_coeff_zero,
        coeffEq_4, Z,
      map_mul, map_pow, map_sub, depEqCoeff]
    simp only [elimInrDep_8, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact powEq_157 _ _ _ _ _ _ _ _ _ _ _ hN hYW
end Sections
section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}
/-- 逐点定义mvPolySubfield_7。 -/
private def mvPolySubfield_7 (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) (q : ℕ) : MvPolynomial (Fin
    s) (PFC p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl
/-- 化简后证明mvPolySubfield_7的上界。 -/
private theorem totalDegreeBound_16 (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) (q : ℕ) :
    (mvPolySubfield_7 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  evalLeTotalDegree _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEqAeval (hn : 0 < n) {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (PFC p)) :
    ev (PFC p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PFC p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (PFC p) (fun _ : Fin s => n) T).comp (grpOver p (fun _ : Fin s => n) (PFC p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (aevalId p (fun _ : Fin s => n) (PFC p) l).coeff 0 = X (elimInrDep_8 hn l) := by
      simp [aevalId, hn, elimInrDep_8]
    rw [hu, depEqCoeff]
    rfl
  exact DFunLike.congr_fun this h
/-- 改写后证明幂恒等式。 -/
private theorem subfieldEqDerivation_2 (hn : 0 < n) (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) {S
    : Type}
    [CommRing S] [Algebra (PFC p) S] [CharP S p] (T : Pt p (Fin s) S) :
    ev (PFC p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PFC p) (mvPolySubfield_7 𝓜 c (p ^ (n - 1))))
        =
      (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [subfieldEqAeval hn, mvPolySubfield_7]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [derivationAux_2, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [derivationAux_2, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this
end Discriminant
section MvPowerSeriesCond
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
  {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PFC p)}
omit [Fact p.Prime] in
/-- 改写后证明idlEqP的上界。 -/
private theorem hasAntidiagonalMemAntidiagonalLe {J : ProjH fun _ : Fin s => n}
    {q : (ProjH fun _ : Fin s => n) × (ProjH fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : idlEqP p 1 q.1 ≤ idlEqP p 1 J ∧ idlEqP p 1 q.2 ≤ idlEqP p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, addEq_99]
  exact ⟨le_add_of_nonneg_right (unfoldFinsuppLe_2 _), le_add_of_nonneg_left (unfoldFinsuppLe_2 _)⟩
/-- 改写后证明该结论。 -/
private theorem mvPolyEquivFin {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y → MatCoeffCarrier (PFC p) n (Fin
    s))
    (P : Y → MatCoeffCarrier (PFC p) n Φ) (h : MvPolynomial (Fin s) (PFC p)) (h0 : h ≠ 0) (hdegAux : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ smDep p _ _ 1 e) (hP : ∀ y, WittVectorMvPolyCond 𝓜 𝒞 p n c b D e (P y))
    (hvalAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v
        →
      ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ y, ev (PFC p) _ T (A y) * ev (PFC p) _ v (P
          y)) :
    MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D e := by
  let mvP12 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (mvP12.symm i), fun i => P (mvP12.symm i), h, h0, hdegAux,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v hptAux
  rw [hvalAux S T Θ v hptAux]
  exact (Equiv.sum_comp mvP12.symm fun y => ev (PFC p) _ T (A y) * ev (PFC p) _ v (P y)).symm
end MvPowerSeriesCond
/-- 分情形证明WittVectorCond_6。 -/
theorem hDPowBound : WittVectorCond_6 := by
  intro hOne a G G' stepsA hJC hJEqVolume hST numAux_6 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := stepsA.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', wittVector_119⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := powBoundAux_396 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have h6Aux : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h8Aux : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have hPowEqHD : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := powBoundAux_177 hG g
    have := xLePow_4 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := addLeMax hG hg2 hPowEqHD
    have h9Aux := xLePow_4 hG h (by norm_num : 2 + 1 ≤ 9)
    have := stepsA.2 g
    omega
  intro b p _ hp c hc hBallMem3
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have hb0Aux : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := addBound_247 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have hPowEqIterateSuccApply : G (b * g + 2 * g) ≤ G^[2] (g + b) := powBoundAux_386 hG hg₁
  have hPowEqPowBound_5 : D' ≤ G^[2] (g + b) := hPowEqHD.trans (powBoundAux_6 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := addLeMax hG hPowEqIterateSuccApply hPowEqPowBound_5
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (xLePow_23 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (stepsA.2 _)
  obtain ⟨P, hPdeg, hPdegAux_2, hCoord⟩ := hOne γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hBallMem3
  have hLeTransEq_15 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, hTotalDegreeLeD, P', hNatDegreeEq_10, inlInr, wittVector_115⟩ :=
    hJEqVolume γ Φ s 𝓜 I n (b * g + 2 * g) (isAdmissibleAux_4 hV hLeTransEq_15) hn (by omega) p c hc P hPdeg hPdegAux_2
  obtain ⟨e₁, he₁, naturalAux_54⟩ := numAux_6 s n (G (b * g + 2 * g)) (by omega) hn
  have hPowEqPowBound_16 : e₁ ≤ G^[3] (g + b) := he₁.trans (powBoundAux_386 hG hPowEqIterateSuccApply)
  have hpe : e₁ < p := (hfin _ (xLePow_4 hG hPowEqPowBound_16 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, listHeightLog, hTotalDegreeEq, hEq34, hJA⟩ := naturalAux_54 p hpe (PFC p) N inlInr hTotalDegreeLeD
  obtain ⟨Δ, hΔ⟩ := wittVector_119 p c hc
  have hAddEqBy_12 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := powBoundAux_177 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, hPBound_6⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (isAdmissibleAux_4 hV hAddEqBy_12) hn (by
      omega)
  choose! B hAevalEqMulLeMulRight_2 hMvPolyEqIsomorphic using hPBound_6 p c hc
  have hEx : E ≤ G^[4] (g + b) := hE.trans (powBoundAux_386 hG hg₂)
  have hTotalDegreeLeG : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let SplitTorusWeights : MatCoeffCarrier (PFC p) n Φ := X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)
  by_cases hδ : mvPolySubfield_7 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    exfalso
    have hu : IsUnit ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hptAux.1.map WittVector.constantCoeff).pow _
    rw [← subfieldEqDerivation_2 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine mvPolyEquivFin (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * SplitTorusWeights
          ^ (y.2.2 : ℕ))
    (h * mvPolySubfield_7 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero listHeightLog (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add hTotalDegreeEq ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegreeBound_16 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mulLeMax_2 hG hEx (hgx 4)
    have h6Aux := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 5)) h5
    exact xLePow_4 hG h6Aux (by norm_num)
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hJA y.1).1)).1 _ P' hNatDegreeEq_10
    refine qMemDep_3 (mulMemDep_12 (hJA y.1).2 (hAevalEqMulLeMulRight_2 _ hmem y.2.2)) ?_
    have h4 := powBoundAux_386 hG hg₂
    have h5 := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (xLePow_4 hG h5 (by norm_num))
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hJA y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P hCoord
    have h2 := oneLePowOut_2 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans hTotalDegreeLeG)
    refine arithmeticAux_152 h2 (hfin _ ?_)
    have h3 := addLeMax hG (xLePow_4 hG hg₁ (by norm_num : 1 ≤ 2)) hPowEqPowBound_5
    have h4 := addLeMax hG h3 (hgx 3)
    exact xLePow_4 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hCarrierBd : Θ.coeff 0 = ev (PFC p) _ v SplitTorusWeights := by
      have hd := (hΘ (WittVector p S) _ T Θ v (wittVectorGt hc S) hptAux.1 hptAux.2.1 hptAux.2.2).1
      rw [← hd, map_sub, depEqCoeff, depEqCoeff]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, subfieldEqDerivation_2 hn 𝓜 c T, hEq34, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hJA i).1).2.2 N P P' wittVector_115 S T Θ v hptAux, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) q.2
    have hOneBound_30 := hMvPolyEqIsomorphic _ ((hΔ _ (hq.2.trans (hJA i).1)).1 _ P' hNatDegreeEq_10) S T Θ v hptAux
    calc _ = ev (PFC p) _ T (A i) * ev (PFC p) _ v (Δ q.1.1 P) *
          ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (PFC p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hOneBound_30, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hCarrierBd]
          ring
end Arithmetic.V.SubIffFam
end
end
end

/- P.M97570 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V Arithmetic.V.UniformlyEncardCond
open APF.ResGeo (PFC)
/-- 组合各分量定义inlAux_32。 -/
private def inlAux_32 {σ ι ψ : Type} (n : ℕ) (v : inrE fun _ : σ => n) : inrE fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩
/-- 组合各分量定义inrInl_15。 -/
private def inrInl_15 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : inrE fun _ : ζ => n) :
    inrE fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩
/-- 组合各分量定义mvPolyAux_55。 -/
private def mvPolyAux_55 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) : psIdl (PFC p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (inrInl_15 n f) R
/-- 由aeval_rename推出ev恒等式。 -/
private theorem mvPolyEq_32 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (z : Pt p κ S) (g : inrE (fun _ : ι => n) → inrE fun _ : κ => n)
    (Q : psIdl (PFC p) fun _ : ι => n) :
    ev (PFC p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _
/-- 改写后证明ev恒等式。 -/
private theorem arithmeticEq_2 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (mvPolyAux_55 p hn f R) = mvPolyIteratedPreimage (β f) R (Z f) := by
  rw [mvPolyAux_55, map_mul, map_pow, mvPolyEq_32]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl
/-- 由mvPolyEq_32推出ev恒等式。 -/
private theorem arithmeticEqInl {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (x : Pt p (σ ⊕ ι) S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S)
    (Q : psIdl (PFC p) fun _ : σ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (MvPolynomial.rename (inlAux_32 n) Q) =
      ev (PFC p) _ (fun l => x (.inl l)) Q :=
  mvPolyEq_32 _ _ _
/-- 用反证法证明所需的q存在。 -/
private theorem wittVectorAlgebraMap_3 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submodAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {m : ℕ}
    (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ smDep p _ _ 1 k) (hh : MvPolynomial σ (PFC p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
      (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
      (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PFC p) Ω] (x : Pt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PFC p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) (β : WittVector p Ω),
      (∀ w, derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * subringAux_16 w =
        evalDerivation (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.z f w)) →
      derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * β =
        evalDerivation (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ smDep p (fun _ : Base 𝒜.W.natDegree M ζ => n) (PFC p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = mvPolyIteratedPreimage β P subringAux_16) ∧
      ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) with hc'
  have hunit : IsUnit (derivationAux_2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := derivationAux_2 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = derivationAux_2 (cc ∘ c') (cc ∘ x') := derivationEq_2 cc c' x'
  have hc0 : AevalCond_2 I (cc ∘ c') :=
    mvPolyAeval_2 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hRatFuncEq_2 : derivationAux_2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncEq_2 h.1 h.2
  obtain ⟨carrierAux_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierAux_13 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefA, hexpAux⟩ := minpolyNe (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  have hDx : (derivationAux_2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Dv := hValEqOne.unit with hDv
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have oneLeExpExp : ∀ i, evalDerivation c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalDerivation, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgIndependentGt : ∀ j f w,
      χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalDerivation c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hTrueEq : ∀ j f, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalDerivation c' x' (Θ j) (𝒜.β f) :=
    fun j f => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDx (oneLeExpExp j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hAlgIndependentGt j f w) (fun f => hTrueEq j f)
  choose qjImpl hqjAux hSumMemRange_4 using H2
  have hSubringEq_10 : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, derivationAux_2 c' x ℬ.D * subringAux_16 w =
      evalDerivation c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringAux_16 (.inl j) := by
    intro subringAux_16 f insertOnePoint j
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, -, -, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5
    exact (hcoefA j j.2).trans (hSubring_5 j).symm
  have hTU : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, derivationAux_2 c' x ℬ.D * subringAux_16 w =
      evalDerivation c' x 0 (ℬ.z f w)) → cc (∑ i, expBd ε i ^ E) * cc (subringAux_16 (.inr (.inr ()))) = 1 := by
    intro subringAux_16 f insertOnePoint
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨-, -, -, hArithActionEq⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hSubringEq_10 subringAux_16 f insertOnePoint), hArithActionEq, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨AddSubgroupCond, hIsUnitEq⟩ := hunit
  have hWittVectorEq_12 : ∀ w, derivationAux_2 c' x ℬ.D * ((↑AddSubgroupCond⁻¹ : WittVector p Ω) * evalDerivation c' x 0 (ℬ.z f₀ w)) =
      evalDerivation c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hIsUnitEq, Units.mul_inv_cancel_left]
  have hsWImpl : cc (∑ i, expBd ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittVectorEq_12
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hExpBoundEq_2 : cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i, ?_, ?_⟩
  · intro i f subringAux_16 β insertOnePoint hβ
    obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, hSubring_3, hSubring_4, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5 hSubring_3 hSubring_4
    set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
    have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with evalAux_36
    have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
      have := hWittVector_20 β hβ
      rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hEvalEq_9 : ∀ j, (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', evalAux_36, Option.elim]
        calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : psIdl (PFC p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (elimInr_17 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
      with hR'
    have hSubmodDepEqBy_2 : R' ∈ smDep p _ (PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mulDep (mvPolyMembership_13 p _ (hR i f)) (mvPolyMembership_6 p _ hn none)
    have hy : ∀ j, qjImpl j i = β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PFC p) (fun _ : ζ => n) (fun w => (↑Dv⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hqjAux j i f, mvPolyIteratedPreimage, hEvalEq_9 j, e1, mul_pow]
      ring
    have hPowEqSubring : ∀ j w, ε j ^ M * Z' j w = ∑ l, subringAux_16 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact powEqSum_2 wittVector_121 (ε j) _ _ _
          (hexpAux M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
      | some w =>
        exact powEqSum_2 Dv (ε j) _ _ _
          (hexpAux M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
    have key := tr p (PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringAux_16 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hSubringEq_10 subringAux_16 f insertOnePoint ⟨j, hj⟩⟩) hPowEqSubring hSubmodDepEqBy_2
    obtain ⟨P₁, hP₁, hFamEq⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mulDep (mvPolyMembership_6 p (PFC p) hn (.inr (.inr ()) : Base 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PFC p) (fun _ : Base 𝒜.W.natDegree M ζ => n) subringAux_16
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (subringAux_16 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (subringAux_16 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU subringAux_16 f insertOnePoint)]
        rfl
      rw [mvPolyIteratedPreimage, map_mul, map_pow, hX, ht]
      erw [hFamEq]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := hSumMemRange_4
    symm
    calc ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i)
        = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hExpBoundEq_2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsWImpl), one_mul]
/-- 改写后证明SubfieldMvPolyCond。 -/
private theorem impCastLe_2 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n) (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submodAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c)
    (imp : SubfieldMvPolyCond 𝒜 p n k e c) : SubfieldMvPolyCond ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, supportCoeff_37, H⟩ := imp
  have hA : ∀ i, A i ∈ smDep p _ (PFC p) 1 ((kt : ℕ) : ℝ) := fun i =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (supportCoeff_37 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases Arithmetic.LeadInlCarrier.wittVectorNeDerivation ℬ hℬ.trivial p n hn c with
    hzeroA | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hFacE, dependsOnAux_13, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hzeroA S x) hD
  obtain ⟨q₀, hq₀, hInfinitePlaceEqLog⟩ :=
    wittVectorAlgebraMap_3 hn hM etaleLam hτ hℬ tr hc A R (fun i f => (supportCoeff_37 i).2 f) hh H Ω x₀ hinj hFacE
  choose P hP realAux_31 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (dependsOnAux_13 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZImpl hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZImpl hβ
  refine ⟨fun i => mvPolyIteratedPreimage (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (mvPolyAux_55 p hn f₀ (P i f₀) - mvPolyAux_55 p hn f (P i f))
      (by rw [map_sub, arithmeticEq_2, arithmeticEq_2, ← realAux_31, ← realAux_31, sub_self])
    rwa [map_sub, arithmeticEq_2, arithmeticEq_2, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlAux_32 n) (grpOver p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlAux_32 n) (A i) * mvPolyAux_55 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticEq_2, ← realAux_31]; rw [hInfinitePlaceEqLog, sub_self])
    simpa only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticEq_2, sub_eq_zero] using this
/-- 用归纳法证明系数恒等式。 -/
private theorem constantCoeffPowByInduction {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 由整数约束推出和式的上界。 -/
private theorem MonotoneCond.addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold arithmeticAux at h2
  omega
/-- 由多项式不等式推出乘积的上界。 -/
private theorem MonotoneCond.addBound_125 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))
/-- 改写后证明Monotone。 -/
private theorem MonotoneCond.monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.addBound_4 _)
/-- 由整数约束推出和式的上界。 -/
private theorem MatIsSymmCases.logBd15 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have e3A : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotoneGtPow b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.addBound_4 b))
  have hy : G b + 2 ≤ G (G b) := hG.addBound_4 _
  have hb : b + 2 ≤ G b := hG.addBound_4 b
  have hd := hG.addBound_125 (G (G b))
  have := h.2 b
  omega
/-- 由整数约束推出ArithCond_29。 -/
theorem hstepLogBound : ArithCond_29 := by
  intro a G G' hstepA htrAux N M n k hna hn
  obtain ⟨E, k₀, naturalAux_42, hE, tr⟩ := htrAux N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hstepA.logBd15 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at naturalAux_42
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c e hc imp
  subst hN
  refine impCastLe_2 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM etaleLam hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hcoefA hexpAux hR
  have key := tr p K η ζ' Ω x ε Z b R hw hcoefA hexpAux hR
  convert key using 2 with i
  rw [constantCoeffPowByInduction, pow_mul]
end Arithmetic.V.SubIffFam
end
end

/- P.M69665 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V.UniformlyEncardCond
section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem gcongrAux (hL : PrimeCharPCond_2) {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem gcongrAux_2 (hL : PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a :=
  gcongrAux hL h (Nat.cast_le.2 hc)
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVector_12 (c : ℝ) : OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
/-- 改写后证明OfEquivEquivCond。 -/
private theorem castOne (hL : PrimeCharPCond_2) (l : η) : OfEquivEquivCond p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem wittVector_27 (hL : PrimeCharPCond_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithmeticFixedDegree (hL : PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c b) : OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2
/-- 由hL推出OfEquivEquivCond。 -/
private theorem lenAux (hL : PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c' b) : OfEquivEquivCond p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb
/-- 由sum_induction推出OfEquivEquivCond。 -/
private theorem sumMembership_4 (hL : PrimeCharPCond_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCond p K n x c (f i)) : OfEquivEquivCond p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCond p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (m : ℕ) :
    OfEquivEquivCond p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 整理多项式得OfEquivEquivCond。 -/
private theorem evalAux_3 (hL : PrimeCharPCond_2) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, OfEquivEquivCond p K n x c (q.coeff m)) (hθ : OfEquivEquivCond p K n x c θ) (hD : q.natDegree ≤ D) :
    OfEquivEquivCond p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm => gcongrAux_2 hL
      (lenAux hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _
end Laws
section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}
/-- 由定义得constantCoeff恒等式。 -/
private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl
/-- 改写后证明系数恒等式。 -/
private theorem coeffEq_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]
/-- 逐点定义proj。 -/
private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)
/-- 由WittVector.map构造wittVec3。 -/
private abbrev wittVec3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]
/-- 逐点验证两项恒等式。 -/
private theorem wEq_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]
/-- 用外延性验证proj恒等式。 -/
private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVec3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 用外延性验证系数恒等式。 -/
private theorem projEq_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 用外延性验证求值恒等式。 -/
private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVec3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVec3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]
/-- 改写后证明系数恒等式。 -/
private theorem evalEq_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), wittVec3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9,
      WittVector.map_coeff]
  rfl
end Roots
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring
section Bounds
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_440 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
/-- 由Nat.le_self_pow推出和式的上界。 -/
private theorem addBound_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_440 hG x)
/-- 用归纳法证明幂的上界。 -/
private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (addBound_231 hG _))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_158 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := powBoundAux_440 hG
  have hx := addBound_231 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have toIntegerAux := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have toIntegerAux := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h9Aux : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (xLePow_11 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h9Aux.trans (hG' b))
end Bounds
/-- 逐点验证ArithCond_31。 -/
theorem addBoundSuccPos : ArithCond_31 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hWittVector_22, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hWittVector_24, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), addBound_158 hS hWittVector_22 hWittVector_24,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpAux η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z b R hw hx hZImpl aevalCoeff_5
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : Fin N → Ω, v = fun i => (expBd ε i).coeff 0 := ⟨_, rfl⟩
  have hMulEq_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvAux, hd, he, expBd, ← hg, WittVector.mul_coeff_zero]
  have hv0Aux : ∀ i, v i ≠ 0 := fun i => by rw [hvAux]; exact hw i
  have hd0Aux : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodA⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]; exact mul_inv_cancel₀ (hv0Aux i)
  have hcoefA : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) ((g.map wittVec3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) monotoneWittVector 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVec3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : OfEquivEquivCond p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_27 (K := K) (n := n) (x := F) monotoneWittVector 0 (m + 1)
    simpa using lenAux monotoneWittVector (hcoefA F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVec3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVec3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
          OfEquivEquivCond p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)) :=
    fun F heAux hF => evalAux_3 monotoneWittVector _ _ (hWittVector_3 F hF) heAux hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeffEqProj, projEqEval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact evalEq_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulEq_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVec3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne monotoneWittVector none
  have hGenEq_2 : ∀ l, OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (wittVec3 (x l)) :=
      fun l => castOne monotoneWittVector (some l)
  have hWittVectorEqGen_2 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := castOne monotoneWittVector none
  have hWittVectorEqGen_3 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      castOne monotoneWittVector (some none)
  have hWittVectorEqCastOne : ∀ l, OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (wittVec3 (x l)) :=
      fun l => castOne monotoneWittVector (some (some l))
  have hv₁ : OfEquivEquivCond p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenAux monotoneWittVector (hWittVector F₁ hWittVectorEqGen hGenEq_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrAux_2 monotoneWittVector h (by omega)
  set submonoidAux_6 := ((derivative g).map wittVec3).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with poly118
  have hI : OfEquivEquivCond p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidAux_6 :=
    gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne) hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidAux_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [poly118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodA]
    rw [hMulEq_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Aux i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixEq_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixEq_4, WittVector.coeff_mk, he]
  have hDerivativeEq_5 : (((derivative g).map wittVec3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixEq_4, projEq_9, hd]
  have hInfinitePlace : OfEquivEquivCond p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVec3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrAux_2 monotoneWittVector (hcoefA F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wEq_3 fun i => ?_
      rw [projEqEval, hMatrixEq_4, projEq_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeEq_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]
      rw [hMulEq_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Aux i)]
    · rw [hε0]; exact gcongrAux_2 monotoneWittVector hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 :=
      fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, OfEquivEquivCond p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : OfEquivEquivCond p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc monotoneWittVector hInfinitePlace M
    have hB : OfEquivEquivCond p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithmeticFixedDegree_4 monotoneWittVector (sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hInfinitePlace (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : OfEquivEquivCond p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)) :=
      sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (wittVectorCoeff_6 ^ M) * X + C
        (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidAux_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithmeticFixedDegree monotoneWittVector ?_ ?_
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wEq_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixEq_4, hZModEqSubgroup, projEq_9,
          projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffEq_31, coeffEq_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 (wittVectorSucc monotoneWittVector hI M))
          (Nat.le_add_left _ _)
  have hSubringZModEq_2 : ev K (fun _ : ζ => n) subringZMod R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ submodAux_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (monotoneWittVector p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModEq_2] at h
    exact (monotoneWittVector p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclAux := submodMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffEq_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := submodMemMap_2 p K n N η Ω x e _ hn hCoeffEq_4 _ hclAux
  have key : ∑ i, (expBd ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeffEq_31, hvAux]
  rw [key]
  exact hfin
end Arithmetic.V.SubIffFam
end
end
end

/- P.M33903 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
namespace ArithVariantsCond_12
open Polynomial Arithmetic.One
variable {L : Type} [Field L] [CharZero L]
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_25 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)
/-- 由整数约束推出derivativeAux等条件同时成立。 -/
theorem monicEqN {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    unfold derivativeAux
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (derivativeAux n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [derivativeAux, Polynomial.coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem monicEqN_2 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 由整数约束推出rangeCoeff_2等条件同时成立。 -/
theorem sMemRangeCoeff {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ rangeCoeff_2 n (derivativeAux n g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ rangeCoeff_2 n (aevalDerivative n k g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ rangeCoeff_2 (n + 1) g) := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩
omit [CharZero L] in
/-- 由整数约束推出和式为一。 -/
theorem hasseDerivEqOne {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]
omit [CharZero L] in
/-- 改写后证明求值恒等式。 -/
theorem hasseDerivEqCoeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
omit [CharZero L] in
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_hom]
omit [CharZero L] in
/-- 由整数约束推出求值恒等式。 -/
theorem derivativeEqRange {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
omit [CharZero L] in
/-- 清分母后证明系数恒等式。 -/
theorem powerSeriesEq_13 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * powerSeriesCoeff s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [powerSeriesCoeff]
  · rw [powerSeriesCoeff]
    field_simp
/-- 由多项式不等式推出幂的上界。 -/
theorem logBd5 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hToListEqSublist : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hd1Aux : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCardEqBy_9 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd1Aux) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]
end ArithVariantsCond_12
open Polynomial Arithmetic.One ArithVariantsCond_12 in
/-- 分情形证明ArithVariantsCond_12。 -/
theorem maxFactorial_4 : ArithVariantsCond_12 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 hFLeM_2 L _ _ _ w d n hnd ih g hg hdegAux hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMdefA
  set c := 4 * (d : ℝ) * 4 ^ d * M with hCEqAdd
  set B := c ^ n with hBdefA
  have hM : 1 ≤ M := le_max_left _ _
  have hd1Aux : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Aux
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hDerivativeEqBy_2 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) := by
    intro s hs
    exact hsym s (sMemRangeCoeff.1 hs)
  have hAevalDerivativeEqBy : ∀ k ≤ n, PowerSeriesCoeffCond_2 w n (aevalDerivative n k g) := by
    intro k hk s hs
    exact hsym s (sMemRangeCoeff.2.1 k hk hs)
  have hCoeffEq_23 : ∀ k ≤ n, w (powerSeriesCoeff (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (sMemRangeCoeff.2.2 k hk rfl)).2
  obtain ⟨hMaxBound_2, hDd⟩ := monicEqN hg hdegAux
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (coeffEqZero_25 hg hdegAux fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcvImpl⟩ := scaleAux_5 L w n g x hg hdegAux (fun s hs => (hsym s hs).1) hx
  have hLogNonneg : powerSeriesCoeff (0 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have logAux_152 : powerSeriesCoeff (1 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have hALeB : w (powerSeriesCoeff a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hLogNonneg, map_zero]
      linarith
    · exact ih _ hMaxBound_2 hDd hDerivativeEqBy_2 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hUInclusion L _ a hMaxBound_2 (coeffEqZero_25 hMaxBound_2 hDd fun s hs => (hDerivativeEqBy_2 s hs).1)
        (ha.resolve_left ha0) ha0)
  have hTotalLePow : ∀ k < n + 1 + 1, w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hLogNonneg, map_zero]
      linarith
    by_cases hknAux : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDerivEqCoeff]
        exact (hCoeffEq_23 k hknAux).trans hB
      · obtain ⟨hCm, carrierAux_16⟩ := monicEqN_2 n k g
        exact ih _ hCm carrierAux_16 (hAevalDerivativeEqBy k hknAux) _ (hcvImpl ha0 k hknAux) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDerivEqOne hg hdegAux, eval_one, logAux_152, map_zero]
      linarith
  rcases hy with hy0 | hyuAux
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (powerSeriesCoeff x) ≤ B := hALeB
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hNeA : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hyuAux
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← powerSeriesEq, hx, map_zero]
  have valuationAlgebraMap_5 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hG1Aux, differentiableAt33, hgd, hCoeffMemSubring, hEBd2⟩ := hNCImpl L w _ _ _ hg0 hNeA valuationAlgebraMap_5
  have hRenameEq : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hdegAux.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hG1Aux differentiableAt33 hCoeffMemSubring hEBd2 hRenameEq
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [hEBd2 k, powerSeriesEq, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hT2Impl⟩ := hIdealEq L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hyuAux hc0
  rw [hdegAux] at hT2Impl
  simp only [hz] at hT2Impl
  rw [← derivativeEqRange hRenameEq] at hT2Impl
  have hDne : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAt33]
    exact mul_ne_zero (sub_ne_zero.2 hNeA.symm) hgd
  have hBaseMembership : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hRenameEq hG1Aux hCoeffMemSubring).1.trans ?_
    gcongr
    exact hFLeM_2 L w (n + 1) d hnd
  have hjy : w (powerSeriesCoeff (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hDerivativeEqPos : 0 < w ((derivative G).eval 1) := w.pos hDne
    have h1 : w ((derivative G).eval 1) * w (powerSeriesCoeff (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hT2Impl, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hBaseMembership k) (hTotalLePow k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hDerivativeEqPos
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * powerSeriesCoeff x =
      PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 (x - a) * powerSeriesCoeff (x - a) := by
    rw [powerSeriesEq_13 (Or.inr hxu), powerSeriesEq_13 hau,
        powerSeriesEq_13 (Or.inr hyuAux),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (powerSeriesCoeff x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 hALeB (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hjy (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (powerSeriesCoeff x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (logBd5 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
/-- 化简后证明至多为一。 -/
private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 用反证法证明该量至少为一。 -/
private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsAux_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsAux_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsAux_8
    push_cast at h
    exact h
  have hInvLtOneOfOneLtEq : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hInvLtOneOfOneLtEq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)
/-- 由线性关系推出至多为一。 -/
private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
/-- 化简后证明den。 -/
private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'
/-- 由hb推出和式的上界。 -/
private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)
/-- 用反证法证明CharZeroAbsValCond_2。 -/
theorem rangeHGdef : CharZeroAbsValCond_2 := by
  intro L _ _ w q N ρ j z padicAlgCl_2 e f hq hw hwq hρ hf hz0Aux hG hPowerSeriesBound hzkImpl heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with hGdef
  have hNeA : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) hNeA
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hNatDegreeEqLtSuccIff : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkImpl k₀ hNatDegreeEqLtSuccIff hGcdB
  have hMatrixEq_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Aux, mul_zero, sub_zero] at hsum
  have hkeyAux : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyAux, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixEq_2
    obtain ⟨heiImpl, hviImpl, hAlgOfSizeEq_3⟩ := hzkImpl i hiN hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeEq_3) (hPowerSeriesBound i hiN)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvAux : e i + i * f = μ
      · simpa [hvAux] using hMatrixEq_2
      have hOneLtEq_3 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqImpl => hvAux ?_
        rw [hviImpl, hv₀] at hweqImpl
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqImpl.le)
          ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqImpl.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiImpl hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hNatDegreeEqLtSuccIff
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixEq_2).mp hlt
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M54747 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond Arithmetic.V.UniformlyEncardCond.HasseDerivOneHasseDerivMapTheory
open Fintype (card)
section Size
variable {ι : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff_5 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_5 support_add,
    supportCoeffEqCoeff_5 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    supportCoeffEqCoeff_5 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
private theorem supportCoeffBound_4 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (by omega)
/-- 改写后证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeNatAbs_2 (a : ι →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_5 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 改写后证明乘积的上界。 -/
private theorem supportCoeffBound_8 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
    (Finset.sum_le_sum fun b _ => (supportCoeffLeNatAbs_2 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (h : a ≤ b) :
    BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_3 (a : ℕ) : BddDegA a (0 : MvPolynomial ι ℤ) := by
  simp [BddDegA]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_4 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    BddDegA a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (supportCoeffLeNatAbs_2 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_2 : BddDegA 0 (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPoly_4 (ι := ι) (a := 0) (n := 1) (by norm_num)
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeMvPoly (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := supportCoeffLeNatAbs_2 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)
/-- 化简后证明BddDegA。 -/
private theorem boundedDegree_5 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) : BddDegA a (-P) := by
  simpa [BddDegA, support_neg, totalDegree_neg] using hP
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA a P)
    (hQ : BddDegA b Q) : BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_8 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩
/-- 用归纳法证明BddDegA。 -/
private theorem boundedDegree_4 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (k : ℕ) :
    BddDegA (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using boundedDegreeMvPoly_2
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP
/-- 用归纳法证明BddDegA。 -/
private theorem boundedDegreeMembership_3 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA (b i) (f i)) : BddDegA (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPoly_2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeMembership_2 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA a (f i)) (hs : s.card ≤ 2 ^ c) : BddDegA (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := supportCoeffBound_4 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeRename {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : BddDegA a P) : BddDegA a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
/-- 化简后证明基数的上界。 -/
private theorem coverSupportCardBound {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)
/-- 由single_le_sum推出系数的上界。 -/
private theorem coverCoeffBoundOfMem {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2
end Size
section cardinalAux_3
variable {ι : Type}
/-- 由hq.1.trans推出该结论。 -/
private theorem boundedDegree_7 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBddDegreeCond a q) (h : a ≤ b) : NatDegreeBddDegreeCond b q :=
  ⟨hq.1.trans h, fun k => boundedDegree (hq.2 k) h⟩
/-- 改写后证明Polynomial.C。 -/
private theorem polynomialAux_9 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    NatDegreeBddDegreeCond a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, boundedDegreeMvPoly_3 _]
/-- 改写后证明Polynomial.X。 -/
private theorem effectiveFormPoly {a : ℕ} (h : 1 ≤ a) :
    NatDegreeBddDegreeCond a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [boundedDegree boundedDegreeMvPoly_2 (Nat.zero_le _), boundedDegreeMvPoly_3 _]
/-- 分情形证明hasseDeriv。 -/
private theorem polynomialHasseDeriv_2 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBddDegreeCond a q) (j : ℕ) : NatDegreeBddDegreeCond (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine boundedDegree_3 (boundedDegreeMvPoly_4 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact boundedDegreeMvPoly_3 _
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEqProd {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]
/-- 改写后证明和式的上界。 -/
private theorem sumLeTotalDegree {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs
/-- 由整数约束推出求值的上界。 -/
private theorem aevalLeTotalDegree_4 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [mvPolyEqProd]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sumLeTotalDegree hs.1
  omega
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeMemRange {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : BddDegA g τ)
    (hc : ∀ j, BddDegA b (c j)) (hw : BddDegA e w) :
    BddDegA (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (aevalLeTotalDegree_4 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact mvPolyEqProd τ c k
  refine boundedDegreeMembership_2 _ (fun k _ => boundedDegree_3 ?_ (boundedDegree (boundedDegree_4 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine boundedDegreeMembership_2 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (coverSupportCardBound hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine boundedDegree_3 (boundedDegreeMvPoly_4 (coverCoeffBoundOfMem hτ hs')) (boundedDegree
    (boundedDegreeMembership_3 _ fun j _ => boundedDegree_4 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sumLeTotalDegree hs').trans hτ.1)
end cardinalAux_3
section Cover
variable {γ σ ν ζ φ : Type}
/-- 由sumMap推出Function.Injective。 -/
private theorem injectiveAux_61 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))
/-- 由injectiveAux_61推出BddDegA。 -/
private theorem boundedDegree_32 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : BddDegA a P) :
    BddDegA a (mvPId12 γ σ ν P) :=
  boundedDegreeRename injectiveAux_61 hP
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeMvPoly_18 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : NatDegreeBddDegreeCond a q) : BddDegA (3 * a) (mvPolyAux_212 q) := by
  rw [mvPolyAux_212, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine boundedDegree (boundedDegreeMembership_2 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact boundedDegree (boundedDegree_3 (boundedDegree_32 (hq.2 k)) (boundedDegree_4 (boundedDegreeMvPoly _) k)) (by omega)
variable [Fintype φ]
/-- 由多项式不等式推出BddDegreeCond_2。 -/
private theorem natDegreeZeroLe (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : BddDegreeCond_2 g 𝒜) (hτ : BddDegA g τ) : BddDegreeCond_2 (40 * (g + 1) ^ 3) (algMap 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), NatDegreeBddDegreeCond g q →
      ∀ j, BddDegA (6 * g) (mvPolyAux_212 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => boundedDegree (boundedDegreeMvPoly_18 (polynomialHasseDeriv_2 hq j)) (by omega)
  have hd : BddDegA (6 * g) (mvPolyAux_106 𝒜) := by
    rw [mvPolyAux_106, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hAlgebraMapCoeff : BddDegA (6 * g) (mvPolyAux_212 𝒜.W) := boundedDegree (boundedDegreeMvPoly_18 hW) (by omega)
  have hpowA : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, BddDegA (6 * g) P → k ≤ g →
      BddDegA (6 * g * g) (P ^ k) := fun hP hk =>
    boundedDegree (boundedDegree_4 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, BddDegA (6 * g + 6 * g * g) (mvPolyAux_218 𝒜 j) := fun j => by
    have h1 : BddDegA 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      boundedDegree (boundedDegree_4 (boundedDegree_5 boundedDegreeMvPoly_2) _) (by simp)
    unfold mvPolyAux_218
    exact boundedDegree (boundedDegree_3 (boundedDegree_3 h1 (hH _ hW _)) (hpowA hAlgebraMapCoeff (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      BddDegA (12 * g * (g + 1)) (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) := fun j =>
    boundedDegree (boundedDegree_3 (hnum j) (hpowA hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : BddDegA (6 * g * g) (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) := hpowA hd hN
  have hUnfoldE : BddDegA (18 * (g + 1) ^ 3) (mvPolyAux_213 𝒜 τ) := by
    rw [mvPolyAux_213]
    exact boundedDegree (boundedDegreeMemRange rfl hτ hc hw) (by nlinarith)
  have hm : (mvPolyAux_226 𝒜 τ).natDegree ≤ g :=
    (aevalLeTotalDegree_4 τ fun j => mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)).trans hτ.1
  have hprodA : ∀ s : Finset φ, BddDegA (6 * g * g) (∏ f ∈ s, mvPolyAux_212 (𝒜.β f)) := fun s => by
    refine boundedDegree (boundedDegreeMembership_3 s fun f _ => boundedDegreeMvPoly_18 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have hbeta : BddDegA (6 * g * g) (mvPolyAux_285 𝒜) := hprodA _
  have hK : eeA 𝒜 M ≤ 2 * g + 1 := by unfold eeA; omega
  have hFinrankLeFactorial : ∀ k ≤ eeA 𝒜 M, BddDegA (6 * g * (2 * g + 1)) (mvPolyAux_106 𝒜 ^ k) := fun k hk =>
    boundedDegree (boundedDegree_4 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have hDi : BddDegA g (mvPId12 γ σ ν 𝒜.D) := boundedDegree_32 hD
  refine ⟨?_, effectiveFormPoly (by nlinarith), fun f w => polynomialAux_9 ?_, fun f => polynomialAux_9 ?_⟩
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta) hUnfoldE)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [ackBd]
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) hbeta) hUnfoldE) (hnum j)) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) (hprodA _)) hUnfoldE) (hH _ (hβ f) j))
        (hpowA (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
        (hFinrankLeFactorial _ (Nat.sub_le _ _)) hbeta) hUnfoldE) (hH _ (hz f i) j))
        (hpowA (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta)
        (boundedDegree_4 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hFinrankLeFactorial _ le_rfl) hbeta) hUnfoldE)
      (boundedDegreeMvPoly_18 (hβ f))) (by nlinarith)
end Cover
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_367 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have hidAux : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h9Aux : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidAux 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h9Aux
    _ ≤ G' g := h.2 g
/-- 由整数约束推出MvPolyNatDegreeCond。 -/
theorem HeightResidueShortCoversData.baseAux_3 : IntermediateFieldSubmodMatrixData MvPolyNatDegreeCond := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := natDegreeZeroLe 𝒜 M τ (by omega) h𝒜 hτ
  have hE := powBoundAux_367 hG g
  exact ⟨HasseDerivOneHasseDerivMapTheory.algMap 𝒜 M τ, ⟨boundedDegree hD hE, boundedDegree_7 hW hE,
    fun f i => boundedDegree_7 (hz f i) hE, fun f => boundedDegree_7 (hβ f) hE⟩,
    HasseDerivOneHasseDerivMapTheory.valuesDsimp 𝒜 M τ⟩
end Arithmetic.V.SubIffFam
end
end
end

/- P.M92161 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory
open NumberField Module Height
open scoped nonZeroDivisors
namespace NumFieldAbcStatementCond
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义elimAux_116。 -/
def elimAux_116 {ι : Type} (s : Finset ι) (x : ι → F) : Option s → F :=
  fun o => o.elim 1 fun i => x i
/-- 逐点验证mulHeight的上界。 -/
theorem mulHeightBoundAux_4 {ι : Type} (s : Finset ι) (x : ι → F) :
    mulHeight (elimAux_116 s x) ≤ ∏ i ∈ s, mulHeight₁ (x i) := by
  classical
  let T : (s → Fin 2) → F := fun f => ∏ i : s, ![x i, 1] (f i)
  let g : Option s → (s → Fin 2) := fun o => o.elim (fun _ => 1) fun i j => if j = i then 0 else 1
  have hT : mulHeight T = ∏ i : s, mulHeight ![x i, 1] := by
    refine mulHeight_fun_prod_eq (x := fun i : s => ![x i, 1]) fun i h => ?_
    simpa using congrFun h 1
  have hg : elimAux_116 s x = T ∘ g := by
    funext o
    rcases o with _ | i
    · simp [elimAux_116, T, g]
    · simp only [elimAux_116, Option.elim_some, Function.comp_apply, T, g]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  rw [hg, ← Finset.prod_coe_sort s]
  calc mulHeight (T ∘ g) ≤ mulHeight T := mulHeight_comp_le g T
    _ = ∏ i : s, mulHeight₁ (x i) := by rw [hT]; simp [mulHeight₁_eq_mulHeight]
/-- 用归纳法证明所需的n存在。 -/
theorem isIntegralPos {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, IsIntegral ℤ ((n : F) * x i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, -, charZeroSubEqZero⟩ := NumberField.exists_nat_le_mulHeight₁ (x a)
    have hnatImpl : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F k))
    refine ⟨m * n, mul_ne_zero hm hn, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e : ((m * n : ℕ) : F) * x i = (n : F) * ((m : F) * x i) := by push_cast; ring
      rw [e]
      exact (hnatImpl n).mul charZeroSubEqZero
    · have e : ((m * n : ℕ) : F) * x i = (m : F) * ((n : F) * x i) := by push_cast; ring
      rw [e]
      exact (hnatImpl m).mul (h i hi)
/-- 由house推出共轭绝对值的上界。 -/
theorem houseLeB {a : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w a ≤ B) :
    house a ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this
/-- 由线性关系推出varLocalHeight的上界。 -/
theorem logBound_74 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (a : F) ≤ B) :
    modularCard.varLocalHeight a ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB (houseLeB (by linarith) h))
/-- 由logRootDiscr推出logRootDiscr非负。 -/
theorem valueNonneg_11 : 0 ≤ AllDegreesForm.logRootDiscr F := by
  unfold AllDegreesForm.logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  exact_mod_cast this
/-- 由多项式不等式推出维数至少为一。 -/
theorem oneBound_102 : 1 ≤ AllDegreesForm.finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (AllDegreesForm.logRootDiscr F) := Real.one_le_exp valueNonneg_11
  unfold AllDegreesForm.finrankExp
  nlinarith [mul_le_mul hd hd zero_le_one (by linarith)]
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_8 : Real.log (3 * AllDegreesForm.finrankExp F) ≤
    2 * AllDegreesForm.cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ AllDegreesForm.logRootDiscr F := valueNonneg_11
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h6Aux : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have e : Real.log (3 * AllDegreesForm.finrankExp F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + AllDegreesForm.logRootDiscr F := by
    unfold AllDegreesForm.finrankExp
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm.logRootDiscr F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm.logRootDiscr F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  rw [e]
  unfold AllDegreesForm.cfAux_2
  nlinarith [mul_nonneg hl hL]
/-- 逐点验证乘积恒等式。 -/
theorem finrankEqMulHeight {ι : Type} (s : Finset ι) (x : ι → F) {n : ℕ} (hn : n ≠ 0)
    (y : Option s → 𝓞 F)
    (hy : ∀ o, (y o : F) = n * elimAux_116 s x o) :
    (n : ℝ) ^ finrank ℚ F * ∏ w : InfinitePlace F, (⨆ o, w (elimAux_116 s x o)) ^ w.mult =
      mulHeight (elimAux_116 s x) * (Ideal.span (Set.range y)).absNorm := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  have hy0 : y ≠ 0 := fun h => by
    have := hy none
    rw [h] at this
    simp [elimAux_116] at this
    exact hn' this.symm
  have key := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy0
  have hyz : (fun o => (y o : F)) = (n : F) • elimAux_116 s x := by funext o; simp [hy]
  have hNeA : (fun o => (y o : F)) ≠ 0 := fun h => hy0 (by funext o; simpa using congrFun h o)
  have hm := NumberField.mulHeight_eq hNeA
  rw [hyz, mulHeight_smul_eq_mulHeight _ hn'] at hm
  have hw : ∀ w : InfinitePlace F, (⨆ o, w (y o : F)) = n * ⨆ o, w (elimAux_116 s x o) := by
    intro w
    simp_rw [hy, map_mul, InfinitePlace.map_natCast]
    exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  rw [hm, mul_assoc, mul_comm (∏ᶠ v : FinitePlace F, _), key, mul_one]
  simp_rw [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqFinrank (n : ℕ) (A : Ideal (𝓞 F)) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F))⁻¹ : ℚ) : ℝ) = (n : ℝ) ^ finrank ℚ F / A.absNorm := by
  rw [map_inv₀, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    show ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) by simp, Algebra.norm_algebraMap,
    abs_of_nonneg (by positivity)]
  push_cast
  rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
end NumFieldAbcStatementCond
open NumFieldAbcStatementCond in
/-- 清分母后证明AllDegreesFormCond。 -/
theorem hnElim : AllDegreesFormCond := by
  intro hE F _ _ ι s x
  classical
  obtain ⟨n, hn, hint⟩ := isIntegralPos s x
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  set z := elimAux_116 s x
  have hzint : ∀ o, IsIntegral ℤ ((n : F) * z o) := by
    rintro (_ | i)
    · simpa [z, elimAux_116] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F n))
    · exact hint i i.2
  let y : Option s → 𝓞 F := fun o => ⟨(n : F) * z o, hzint o⟩
  have hy : ∀ o, (y o : F) = n * z o := fun o => rfl
  set A := Ideal.span (Set.range y)
  have hA0Aux : A ≠ ⊥ := by
    intro h
    have hmem : y none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    have := hy none
    rw [hmem] at this
    simp [z, elimAux_116] at this
    exact hn' this.symm
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F) with hJA
  have hJ0Aux : J ≠ 0 := by
    rw [hJA]
    refine mul_ne_zero (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact
                             inv_ne_zero hn') ?_
    exact (FractionalIdeal.coeIdeal_ne_zero).2 hA0Aux
  have hzJ : ∀ o, z o ∈ J := fun o => by
    refine FractionalIdeal.mem_singleton_mul.2
        ⟨(y o : F), (FractionalIdeal.mem_coeIdeal _).2 ⟨y o, Ideal.subset_span ⟨o, rfl⟩, rfl⟩, ?_⟩
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  set M : InfinitePlace F → ℝ := fun w => ⨆ o, w (z o) with hM
  have hMle : ∀ w o, w (z o) ≤ M w := fun w o =>
      le_ciSup (f := fun o => w (z o)) (Set.finite_range _).bddAbove o
  have hM1 : ∀ w, 1 ≤ M w := fun w => by simpa [z, elimAux_116] using hMle w none
  set H := ∑ i ∈ s, AbcStatement.ht (x i) with hH
  set N : InfinitePlace F → ℝ := fun w => Real.exp H / M w with hN
  have hNpos : ∀ w, 0 < N w := fun w => div_pos (Real.exp_pos H) (by linarith [hM1 w])
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hexpAux : Real.exp H ^ finrank ℚ F = ∏ i ∈ s, mulHeight₁ (x i) := by
    rw [← Real.exp_nat_mul, hH, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AbcStatement.ht, mul_div_cancel₀ _ (by positivity), logHeight₁, Real.exp_log (mulHeight₁_pos _)]
  have hnorm : ((FractionalIdeal.absNorm J⁻¹ : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [hJA, fractionalIdealEqFinrank]
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hM1 w]) _
    have hNoetherian : (0 : ℝ) < A.absNorm := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => hA0Aux (Ideal.absNorm_eq_zero_iff.1 h)
    have hprodA : ∏ w, N w ^ w.mult = Real.exp H ^ finrank ℚ F / ∏ w : InfinitePlace F,
        M w ^ w.mult := by
      simp_rw [hN, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
          InfinitePlace.sum_mult_eq]
    rw [hprodA, div_le_div_iff₀ hNoetherian hP, finrankEqMulHeight s x hn y hy, hexpAux]
    exact mul_le_mul_of_nonneg_right (mulHeightBoundAux_4 s x) hNoetherian.le
  obtain ⟨u, hu, hbdAux⟩ := hE F J⁻¹ N (inv_ne_zero hJ0Aux) hNpos hnorm
  have hIntegrableEq_2 : ∀ o, ∃ b : 𝓞 F, (b : F) = u * z o := fun o => by
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1
        (((FractionalIdeal.mem_inv_iff hJ0Aux).1 hu) (z o) (hzJ o))
    exact ⟨b, hb⟩
  choose b hb using hIntegrableEq_2
  have hμ : 1 ≤ AllDegreesForm.finrankExp F := oneBound_102
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
      div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hwu : ∀ w : InfinitePlace F, w u * M w ≤ 3 * AllDegreesForm.finrankExp F * Real.exp H :=
      fun w => by
    have hM0Aux : 0 < M w := by linarith [hM1 w]
    calc w u * M w ≤ 3 * AllDegreesForm.finrankExp F * N w * M w :=
          mul_le_mul_of_nonneg_right (hbdAux w).2 hM0Aux.le
      _ = 3 * AllDegreesForm.finrankExp F * Real.exp H := by rw [hN]; field_simp
  have hB1 : 1 ≤ 3 * AllDegreesForm.finrankExp F * Real.exp H := by
    nlinarith [Real.one_le_exp hH]
  have diffExp : Real.log (3 * AllDegreesForm.finrankExp F * Real.exp H) ≤
      H + 2 * AllDegreesForm.cfAux_2 F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [logLeMul_8 (F := F)]
  have hb0Aux : (b none : F) = u := by rw [hb]; simp [z, elimAux_116]
  refine ⟨b none, fun i => if h : i ∈ s then b (some ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by rw [← hb0Aux, h0]; simp
    let w : InfinitePlace F := Classical.arbitrary _
    have := (hbdAux w).1
    rw [hu0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos (by linarith) (hNpos w)))
  · refine (logBound_74 hB1 fun w => ?_).trans diffExp
    rw [hb0Aux]
    exact (le_mul_of_one_le_right (by positivity) (hM1 w)).trans (hwu w)
  · intro i hi
    simp only [hi, dite_true]
    have hxi : (b (some ⟨i, hi⟩) : F) = u * x i := by rw [hb]; simp [z, elimAux_116]
    refine ⟨by rw [hxi, hb0Aux], (logBound_74 hB1 fun w => ?_).trans diffExp⟩
    rw [hxi, map_mul]
    have := hMle w (some ⟨i, hi⟩)
    simp only [z, elimAux_116, Option.elim_some] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (hwu w)
end Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory
end
end
