import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 以显式误差比较子模格的秩与维特多项式空间的相对维数。 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 平移二元型的变量，控制分子、分母和维特展开中候选的消失阶。 -/

section -- P.M81492
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial WVD
section isAsymptoticFil
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} {a a' b b' : WittVector p S}
/-- 将 base、diff组织成一组数据。 -/ structure SuccH (Φ : WVD.MulSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtH Φ 0 m b
  diff : AnalyticAtH Φ (-1) m (a - b)
/-- 化简后得到 AnalyticAtH Φ 0 m a。 -/ theorem SuccH.left (hm : Monotone Φ.F) (h : SuccH Φ m a b) : AnalyticAtH Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base
/-- 改写后证明 SuccH Φ m (a - a') (b - b')。 -/ theorem SuccH.midFldGt (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exAlgClos, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exAlgClos
/-- 改写后证明 SuccH Φ m (a * a') (b * b')。 -/ theorem SuccH.mul (hm : Monotone Φ.F) (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ofeqA (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ofeqA (by simp)).add ((h.base.mul h'.diff).ofeqA (by simp))
/-- 用归纳法证明 SuccH Φ m (a ^ e) (b ^ e)。 -/ theorem SuccH.pow (hm : Monotone Φ.F) (h : SuccH Φ m a b) (e : ℕ) : SuccH Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtH.ackMem, by simpa using AnalyticAtH.aevalIff⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end isAsymptoticFil
/-- 以 ![![1, 0, 1] v, 4, 5] 定义此量。 -/ def evalIffEval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]
/-- 以 ![0, 1] 定义此量。 -/ def differentiableOnE : Fin 2 → Fin 7 := ![0, 1]
/-- 证明 evalIffEval v k ≠ 6。 -/ theorem parNeZero (v k : Fin 3) : evalIffEval v k ≠ 6 := by revert v k; decide
/-- 证明 differentiableOnE k ≠ 6。 -/ theorem revertAckMembershipNe (k : Fin 2) : differentiableOnE k ≠ 6 := by revert k; decide
/-- 证明 evalIffEval v k ∈ ackMem。 -/ theorem ackMembershipMembership (v k : Fin 3) : evalIffEval v k ∈ ackMem := by revert v k; decide
/-- 证明 differentiableOnE k ∈ ackMem。 -/ theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnE k ∈ ackMem := by revert k; decide
/-- 证明 depAux_17 n l = n。 -/ theorem nEq_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depAux_17 n l = n := ite_eq_right h
/-- 分情况证明 depAux_17 (m + 1) l ≤ m + 1。 -/ theorem addBound_93 (m : ℕ) (l : Fin 7) : depAux_17 (m + 1) l ≤ m + 1 := by unfold depAux_17; split_ifs <;> omega
/-- 证明 depA 3 n k = depAux_17 n (evalIffEval v k)。 -/
theorem nEqEq_2 (n : ℕ) (v k : Fin 3) : depA 3 n k = depAux_17 n (evalIffEval v k) := (nEq_31 (parNeZero v k)).symm
/-- 求出 depA 2 n k 的等价表达式。 -/ theorem nEqEq (n : ℕ) (k : Fin 2) : depA 2 n k = depAux_17 n (differentiableOnE k) := (nEq_31 (revertAckMembershipNe k)).symm
section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)
/-- 给出 singleAux 的逐点定义。 -/ def singleAux (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffEval v i)) (differentiableOnE k)
/-- 求出 f (sig v e z (differentiableOnE k)) 的等价表达式。 -/ theorem sigE (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnE k)) = sig v e (fun i => f (z i)) (differentiableOnE k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnE]
/-- 求出 f (singleAux v e w k) 的等价表达式。 -/
theorem singleEq_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (singleAux v e w k) = singleAux v e (fun l => f (w l)) k := sigE v e f _ k
/-- 求出 singleAux v e (sig v e z) k 的等价表达式。 -/
theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleAux v e (sig v e z) k = sig v e z (differentiableOnE k) := by
  have : (fun i => sig v e z (evalIffEval v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [singleAux, this]
end ring
section lmIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (v : Fin 3) (e : ℕ)
/-- 借助整数运算证明关于和的断言。 -/ theorem sigAux_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtH Φ 1 m (z i)) (k : Fin 2) :
    AnalyticAtH Φ (e + 1 : ℕ) m (sig v e z (differentiableOnE k)) := by
  have h0 : AnalyticAtH Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ofeqA (by simp)
  have h2 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exAlgClos
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]
/-- 证明关于SuccH的断言。 -/ theorem sigAux_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SuccH Φ m (z i) (z' i)) (k : Fin 2) :
    SuccH Φ m (sig v e z (differentiableOnE k)) (sig v e z' (differentiableOnE k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.midFldGt h0
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]
end lmIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (p K m) in
/-- 给出 srMem 的逐点定义。 -/ def srMem : Pt p (Fin 2) (psIdl K (depAux_17 (m + 1))) :=
  fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k) - singleAux v e (aevalId p (depAux_17 (m + 1)) K) k
variable (K m) in
/-- 用和定义 fIff。 -/ def fIff : psIdl K (depA 3 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) := rename (elimInrDep2 (evalIffEval v) (nEqEq_2 (m + 1) v))
/-- 求出 fIff K m v (ev K _ (sigA p K m v e) Q) 的等价表达式。 -/ theorem fIffEqSingle (Q : psIdl K (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) Q) = ev K _ (singleAux v e (aevalId p (depAux_17 (m + 1)) K)) Q := by
  rw [sfE]
  congr 2
  funext k
  have hx : sigA p K m v e k = sig v e (aevalId p (depA 3 (m + 1)) K) (differentiableOnE k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, sigE, singleAux]
  congr 1
  funext i
  exact wittEqEval (nEqEq_2 (m + 1) v) i
/-- 化简后得到关于和的断言。 -/ theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalId p (depAux_17 (m + 1)) K l) := by
  simpa [nEq_31 hl] using depMem3 (p := p) (dep := depAux_17 (m + 1)) (K := K) (n := m + 1) Finset.univ l m
/-- 证明关于和的断言。 -/ theorem depUniv_3 (k : Fin 2) : AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleAux v e (aevalId p (depAux_17 (m + 1)) K) k) := sigAux_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k
/-- 借助整数运算证明关于和的断言。 -/ theorem depUniv_2 (k : Fin 2) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (srMem p K m v e k) := by
  rw [srMem, sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).exAlgClos
/-- 借助整数运算证明关于和的断言。 -/ theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMem) :
    SuccH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem y) m (aevalId p (depAux_17 (m + 1)) K l)
      (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y l) := by
  refine ⟨AnalyticAtH.coeffEqSupp (algebraMapMemDep_2 y) (y l), ?_⟩
  simpa [nEq_31 hl, hl'] using depMem9 (dep := depAux_17 (m + 1)) (n := m + 1) ackMem y l (m := m)
    (by rw [nEq_31 hl]; omega)
/-- 改写后证明关于和的断言。 -/ theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem (wittVec2 p K (sig v e z))) (-1) m (srMem p K m v e k) := by
  set y := wittVec2 p K (sig v e z) with hy
  have h1 := depAckMembership_2 (m := m) y (revertAckMembershipNe k) (ackMembershipMembership_2 k)
  have h2 := sigAux_4 v e (monotoneDep_2 y) (fun i => depAckMembership_2 (m := m) y (parNeZero v i) (ackMembershipMembership v i)) k
  have h3 := (h1.midFldGt h2).diff
  have h4 : singleAux v e (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y) k = Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y (differentiableOnE k) := by
    rw [hy, Pt.wittVecE4]
    have := singleEq_83 v e (Int.castRingHom (WittVector p (psIdl K (depAux_17 (m + 1))))) (sig v e z) k
    rw [singleEqSig] at this
    exact this.symm
  rw [singleAux] at h4
  rwa [h4, sub_self, sub_zero] at h3
/-- 逐点验证和式的归属条件。 -/ theorem aevalEqEqSupport (P : psIdl K (depA 2 (m + 1))) :
    ev K _ (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) P = ∑ I ∈ (isRelBind p _ K P).support,
      fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) := by
  have : (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) = singleAux v e (aevalId p (depAux_17 (m + 1)) K) + srMem p K m v e := by
    funext k; simp [srMem]
  rw [this, eval10 _ _ P subset_rfl]
  simp only [fIffEqSingle]
/-- 改写后证明和的归属条件。 -/ theorem fIffMemSubmodDep {P : psIdl K (depA 2 (m + 1))} {δ : ℝ} (hδ : P ∈ smDep p _ K 1 δ) (I : ProjH (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep p (depAux_17 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := depMemDep (addBound_93 m) (depUniv_3 v e) (depMem I hδ)
  have hI : (monomial I 1 : psIdl K (depA 2 (m + 1))) ∈ smDep p _ K 1 (idlEqP p 1 I) :=
    depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := depMemDep (addBound_93 m) (depUniv_2 v e) hI
  rw [fIffEqSingle]
  convert mulDep h1 h2 using 2
  push_cast; ring
/-- 证明ev的归属条件。 -/ theorem subringMembershipMemSubmodDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjH (depA 2 (m + 1))} (hI : θ < idlEqP p 1 I) :
    ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ :=
  qDep2 (depMemSubmodDep_5 (addBound_93 m) (depAckMembership v e z) I) hI
end APF.PPM.WCP.SigDep
end
end

section -- P.M87969
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (m) in
/-- 以 ⟨(4, 0), Nat.succ_pos m⟩ 定义此量。 -/ def elimInr_9 : inrE (depAux_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩
variable (p K m) in
/-- 用乘方定义 matZMod。 -/ def matZMod : psIdl K (depAux_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))
/-- 清除分母后证明乘方的等式。 -/ theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natBd p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring
/-- 改写后证明 natBd p (elimInr_5 (m + 1)) = 1。 -/ theorem elimInrEqOne : natBd p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]
/-- 改写后证明 matZMod p K m ∈ smDep2 p _ K ω 1。 -/
theorem matrixZModMemSubmodDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Aux : ω 6 = 1) : matZMod p K m ∈ smDep2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this
/-- 改写后证明左端元素属于 smDep2 p _ K ω k。 -/ theorem elimInrMemSubmodDep_2 {ω : Fin 7 → ℝ} (h6Aux : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : psIdl K (depAux_17 (m + 1))) ∈ smDep2 p _ K ω k := by
  have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, mul_one, mul_one] at this
/-- 求出 algIndepEqZero dep K (wittVec2 p K y) (X w) 的等价表达式。 -/ theorem depEq_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : inrE dep) (h : w.1.2 = 0) :
    algIndepEqZero dep K (wittVec2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalId p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algIndepEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVecE8]
/-- 改写后证明左端表达式等于 matZMod p K m。 -/
theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m) = matZMod p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depEq_35 (sig v e z) _ rfl
  have h6Aux : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) := depEq_35 (sig v e z) _ rfl
  rw [matZMod, map_sub, map_pow, h4, h6Aux, add_pow_char_pow, ← map_pow, hz]
  ring
/-- 改写后证明乘方的归属条件。 -/ theorem matrixZModMemSubmodDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matZMod p K m ^ i ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ := by
  show algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m ^ i) ∈ smDep7 p _ K (valLtOne2 ackMem) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := valLtOne2 ackMem) (by simp [valLtOne2, ackMem]) (by simp [valLtOne2, ackMem])
  exact qDep2 (qDep5 (powDep2 h i)) (by simpa using hi)
/-- 分情况证明下确界的归属条件。 -/ theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : psIdl K (depAux_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ smDep5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ) ⊓ smDep5 p _ K N) ⊔
      (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  have hB' : B ∈ smDep6 p _ K 1 (N - k) := by
    have := qMemSubmodDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : psIdl K (depAux_17 (m + 1))) = matZMod p K m + X (elimInr_5 (m + 1)) := by rw [matZMod, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : matZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ smDep5 p _ K N := by
    have h := mulDep3 (powDep2 (matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmodDep_2 rfl (k - i))
    convert smDep_mul_smDepLt (qDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulDep5 (valNonneg21 _) (matrixZModMemSubmodDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (matZMod p K m ^ i), mul_assoc]
    refine mulSmDep (valNonneg21 _) (qDep2 (qDep5 (elimInrMemSubmodDep_2 (by simp [valLtOne2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]
omit [Fact p.Prime] in
/-- 证明 fIff K m v (X (succPos m)) = X (elimInr_9 m)。 -/ theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _
/-- 逐步推得关于乘方的断言。 -/ theorem elimInrDvdFIff {A : psIdl K (depA 3 (m + 1))} {s : ℝ} (hA : A ∈ sm101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2
end APF.PPM.WCP.SigDep
end
end

section -- P.M96923
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 用和定义 supId。 -/ def supId : psIdl K (depA 2 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) :=
  ev K _ ![aevalId p (depAux_17 (m + 1)) K 0, aevalId p (depAux_17 (m + 1)) K 1]
/-- 用下确界定义 submodAux_314。 -/ def submodAux_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ
/-- 用下确界定义 submodAux_210。 -/ def submodAux_210 (v : Fin 3) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, smDep4 _ K (wittVec2 p K (univToList_2 v z)) (valLtOne2 Finset.univ) θ
variable {p K m}
omit [Fact p.Prime] in
/-- 逐点验证和的等式。 -/ private theorem supEqEqAevalEq : supId p K m = ev K _ fun k => aevalId p (depAux_17 (m + 1)) K (SigDep.differentiableOnE k) := by
  rw [supId]
  congr 1
  funext k
  fin_cases k <;> rfl
/-- 逐点验证 supId p K m P ∈ smDep p _ K ω γ。 -/ theorem supEq_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : psIdl K (depA 2 (m + 1))} (h : P ∈ smDep p _ K ![ω 0, ω 1] γ) :
    supId p K m P ∈ smDep p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SigDep.differentiableOnE k) := by funext k; fin_cases k <;> rfl
  rw [supEqEqAevalEq, SigDep.evalEqRename (SigDep.nEqEq (m + 1))]
  exact SigDep.renameSmDep _ (hω ▸ h)
/-- 分情况证明下确界的归属条件。 -/ theorem supEqMemSubmod [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : psIdl K (depA 2 (m + 1))}
    {R : psIdl K (depAux_17 (m + 1))} (hP : P ∈ sm122 p K m v e g₀) (hδ : P ∈ smDep p _ K 1 δ) (hR : R ∈ smDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supId p K m P * R ∈ (submodAux_314 p K m v e θ ⊓ smDep5 p _ K N) ⊔ (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  rw [supEqEqAevalEq, SigDep.aevalEqEqSupport v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdegAux := SigDep.qDep3 (mulDep (SigDep.fIffMemSubmodDep v e hδ I) hR) hN
  by_cases hI : θ < idlEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdegAux⟩
    rw [mul_comm (SigDep.fIff K m v _), mul_assoc]
    exact mulDep5 (SigDep.valNonneg21 _) (SigDep.subringMembershipMemSubmodDep v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SigDep.elimInrDvdFIff v (smIffSig.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * idlEqP p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * idlEqP p 1 I ≤ (e + m + 1) * θ := mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * idlEqP p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdegAux ⊢
    exact SigDep.split v e hk hdegAux
end APF.PPM.WCP
end
end

section -- P.M67784
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 证明 Q ∈ smDep6 p dep K ω γ'。 -/ theorem smallerWeights (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ smDep6 p dep K ω' γ) : Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => ((suppLeSumLe hω a).trans_lt (depIffSupp4.1 h a ha)).trans_le hγ
/-- 证明 Q ∈ smDep3 p dep K ω γ。 -/ theorem qDep5 (h : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 h a ha).ge
/-- 证明 Q ∈ smDep3 p dep K ω 0。 -/ theorem qMemSubmodDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : psIdl K dep) : Q ∈ smDep3 p dep K ω 0 :=
  depIffSupp3.2 fun a _ => degNonneg hω a
/-- 化简后得到左端元素属于 smDep2 p dep K ω (ω v.1.1 * natBd p v)。 -/
theorem depMembership_12 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) := depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]
variable [DecidableEq ι]
/-- 分情况证明 valLtOne2 T l ≤ (1 : ι → ℝ) l。 -/ theorem unfoldLe_3 (T : Finset ι) (l : ι) : valLtOne2 T l ≤ (1 : ι → ℝ) l := by
  unfold valLtOne2; split_ifs <;> norm_num
section point
variable {d m : ℕ}
/-- 改写后证明左端元素属于 Φ.F (g * ∑ l, (domDeg p I l : ℤ))。 -/ theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (depA d (m + 1))) (c : K) : ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 改写后证明左端表达式等于 g * idlEqP p 1 I。 -/ private theorem sumEqMul_5 (g : ℤ) (I : ProjH (depA d (m + 1))) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写后证明积的归属条件。 -/ theorem depMemSubmodDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qDep4 hn (depMemFinsupp (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 改写后证明左端元素属于 smDep p dep K (valLtOne2 T) (g * γ)。 -/
theorem depMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (depA d (m + 1))}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (depMemSubmodDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写后证明左端元素属于 smDep4 dep K y (valLtOne2 T) γ。 -/
theorem monomialMemSubmodDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (depA d (m + 1))} (hI : γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end point
end APF.PPM.WCP.SuppWt
end
end

section -- P.M66040
open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard IsDedekindDomain
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
section Target
variable {F : Type} [Field F] [NumberField F]
/-- 以 eval ![a, b] G 定义此量。 -/ def rangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G
/-- 用绝对范数定义 heightOneSpectrumIntVal。 -/ def heightOneSpectrumIntVal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q), Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
end Target
/-- 要求以 heightOneSpectrumIntVal q G a b 为上界。 -/ def NumFieldFinrankCond_23 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, varLocalHeight (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → rangeCoeff G a b ≠ 0 → A * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntVal q G a b
/-- 以 Fin 9 ⊕ Fin (r ^ 2 + 1) 定义此量。 -/ abbrev IhCases (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)
namespace IhCases
variable {r : ℕ}
/-- 以 .inl 0 定义此量。 -/ abbrev polynomialMvPoly_4 : IhCases r := .inl 0
/-- 以 .inl 1 定义此量。 -/ abbrev valuationEqSubring : IhCases r := .inl 1
/-- 以 .inl 2 定义此量。 -/ abbrev beta : IhCases r := .inl 2
/-- 以 .inl 3 定义此量。 -/ abbrev sEval : IhCases r := .inl 3
/-- 以 .inl 4 定义此量。 -/ abbrev zeta : IhCases r := .inl 4
/-- 以 .inl 5 定义此量。 -/ abbrev sumSm2 : IhCases r := .inl 5
/-- 以 .inl 6 定义此量。 -/ abbrev lead : IhCases r := .inl 6
/-- 以 .inl 7 定义此量。 -/ abbrev inlInr_9 : IhCases r := .inl 7
/-- 以 .inl 8 定义此量。 -/ abbrev inlInr_12 : IhCases r := .inl 8
/-- 以 .inr j 定义此量。 -/ abbrev zRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases
section Relations
variable (R : Type) [CommRing R] (r : ℕ)
/-- 用赋值定义 mvPolyIteratedPreimage。 -/
def mvPolyIteratedPreimage (G : MvPolynomial (Fin 2) R) : MvPolynomial (IhCases r) R := aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] G
/-- 以 ∏ j, X (IhCases.zRange j) ^ ex r j 定义此量。 -/ def mvPolyAux_227 : MvPolynomial (IhCases r) R := ∏ j, X (IhCases.zRange j) ^ ex r j
/-- 用连乘积定义 mvPolyAux_93。 -/ def mvPolyAux_93 : MvPolynomial (IhCases r) R := ∏ j, X (IhCases.zRange j) ^ (ex r j - 1)
/-- 用赋值定义 factorizationRelation。 -/ def factorizationRelation (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (IhCases r) R :=
  ![C s₀ ^ r * mvPolyIteratedPreimage R r G - X IhCases.beta ^ r * X IhCases.sEval, C n₀ * mvPolyIteratedPreimage R r G - mvPolyAux_227 R r * X IhCases.sumSm2,
    X IhCases.zeta * X IhCases.beta - C s₀, X IhCases.lead - X IhCases.polynomialMvPoly_4 ^ K' * mvPolyAux_93 R r,
    X IhCases.inlInr_9 * X IhCases.polynomialMvPoly_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C M]
end Relations
/-- 用ℕ定义 surjIffVal。 -/ def surjIffVal (r : ℕ) : ℕ → IhCases r
  | 0 => IhCases.lead
  | _ + 1 => IhCases.polynomialMvPoly_4
/-- 以 2 * sm26 m * (l + s) 定义此量。 -/ def totalDegreeNatDegree (s l m : ℕ) : ℕ := 2 * sm26 m * (l + s)
/-- 以 sm26 m * (l - (2 * s + 1)) 定义此量。 -/ def submodAux_77 (s l m : ℕ) : ℕ := sm26 m * (l - (2 * s + 1))
/-- 以 sm26 m * ((r - 1) * l - (s + 1) * r) 定义此量。 -/ def submodAux_99 (r s l m : ℕ) : ℕ := sm26 m * ((r - 1) * l - (s + 1) * r)
/-- 以 (m + 1) * totalDegreeNatDegree s l m 定义此量。 -/ def submodMaxBeta_4 (s l m : ℕ) : ℕ := (m + 1) * totalDegreeNatDegree s l m
/-- 以 4 * q * (m + 1) 定义此量。 -/ def submodMaxBeta_2 (q m : ℕ) : ℕ := 4 * q * (m + 1)
/-- 用积定义 submodMaxBeta。 -/ def submodMaxBeta (q s l m : ℕ) : ℕ := submodMaxBeta_2 q m * submodAux_77 s l m
/-- 以 submodMaxBeta q s l m + κ + 1 定义此量。 -/ def submodMaxBeta_5 (q s l m κ : ℕ) : ℕ := submodMaxBeta q s l m + κ + 1
/-- 用ℕ定义 submodMaxBeta_3。 -/ def submodMaxBeta_3 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submodAux_77 s l m
  | j + 1 => (8 * d) ^ (j + 1) * submodMaxBeta_5 q s l m κ
/-- 用赋值定义 maxBeta。 -/ def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))
/-- 用ℕ定义 stageDegreeBound。 -/ def stageDegreeBound (d q r s l m κ : ℕ) (τ : IhCases r → ℝ) : ℕ → ℝ
  | 0 => d * ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)
  | j + 1 => (d * (submodMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (submodMaxBeta_3 d q s l m κ (i + 1) : ℝ)) *
      maxBeta q r τ
/-- 用乘方定义 cardAux。 -/ def cardAux (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ (d + 1))
section SpacePts
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 用维特向量定义 finrankEqDep。 -/ def finrankEqDep (θ : WittVector p K) (e : ℕ) : Pt p (Fin 2) (psIdl K (depA 3 (m + 1))) :=
  ![aevalId p (depA 3 (m + 1)) K 0, WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ * aevalId p (depA 3 (m + 1)) K 0 +
      aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2]
/-- 用维数定义 submodAux_85。 -/ def submodAux_85 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (psIdl K (depA 2 (m + 1))) :=
  ⨅ I : ProjH (depA 2 (m + 1)), (sm101 p K m (g - (e + m + 1) * idlEqP p 1 I)).comap
    ((ev K _ (finrankEqDep p K m θ e)).toLinearMap ∘ₗ D p K I)
/-- 用下确界定义 submodAux_78。 -/ def submodAux_78 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (psIdl K (depA 2 (m + 1))) :=
  smDep p _ K 1 (2 * (T * (l + s))) ⊓ ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submodAux_85 p K m (θ v) e (T * ((e - 1) * l - s * e))
/-- 用子模定义 submodAux_143。 -/ def submodAux_143 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (psIdl K (depA 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submodAux_78 p K m θ r l T s, ∃ A ∈ smDep p _ K 1 δ, x = P * A}
end SpacePts
/-- 要求存在 h 使 h ≠ 0。 -/ def PrimeInfiniteCond_2 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submodAux_143 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ
/-- 规定l所需满足的全称条件。 -/ def IhCasesCond (q s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, PrimeInfiniteCond_2 q s l (memSupportIffCoeffSum l) (kf l)
section BirationalData
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)
/-- 以 fun _ => m + 1 定义此量。 -/ abbrev arithmeticAux_34 : IhCases r × Fin d → ℕ := fun _ => m + 1
/-- 给出 evalWittVector_4 的逐点定义。 -/ def evalWittVector_4 (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5 × Fin d) (psIdl K (arithmeticAux_34 d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_34 d r m))) (fun y => aevalId p (arithmeticAux_34 d r m) K (y, x.2)) (ρ x.2 x.1)
/-- 给出 submodAux_225 的逐点定义。 -/ def submodAux_225 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (τ : IhCases r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (psIdl K (arithmeticAux_34 d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (evalWittVector_4 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p (arithmeticAux_34 d r m) K (X (surjIffVal r j, i))) ^ g j
end BirationalData
/-- 将 lead、root 等组织成一组数据。 -/ structure LocalResolutionData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  wittVector_61 : Fin d → Fin 3 → WittVector p K
  isUnitLead_2 : ∀ i, IsUnit (lead i)
  hInjectiveGtRoot : ∀ i, Function.Injective fun v => (root i v).coeff 0
  valuationEqOne_40 : ∀ i c, IsUnit (wittVector_61 i c)
/-- 用连乘积定义 natDeg。 -/ def LocalResolutionData.natDeg {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : LocalResolutionData p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) := C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)
/-- 用维特向量定义 evalEqZero_4。 -/
def LocalResolutionData.evalEqZero_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : LocalResolutionData p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  factorizationRelation (WittVector p K) r K' (L.natDeg i) (L.wittVector_61 i 0) (L.wittVector_61 i 1) (L.wittVector_61 i 2)
end Arithmetic.BinaryForms
end
end

section -- P.M69152
open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard
/-- 用存在条件刻画与连乘积有关的性质。 -/ def CardPrimeCond : Prop :=
  ∀ q s l m κ d r k : ℕ, PrimeInfiniteCond_2 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : LocalResolutionData p (ResGeo.PFC p) d q, ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, grpOver p _ (ResGeo.PFC p) (∏ i, X (IhCases.polynomialMvPoly_4, i) ^ e i) ∈
        submodAux_225 p (ResGeo.PFC p) d r m k (L.evalEqZero_4 r (submodMaxBeta_2 q m)) τ (stageDegreeBound d q r s l m κ τ)
          (submodMaxBeta_3 d q s l m κ) (d + 1)
/-- 以 aeval ![1, Polynomial.X] G 定义此量。 -/ def polynomialAux_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G
/-- 用存在条件刻画与维特向量有关的性质。 -/ def PrimeMvPolyCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (ResGeo.PFC p))), 1 ≤ q → G.IsHomogeneous q → IsUnit (rangeCoeff G 0 1) →
    ∀ (wittVectorSubfield_16 : WittVector p (ResGeo.PFC p)) (u w : Polynomial (WittVector p (ResGeo.PFC p))), IsUnit wittVectorSubfield_16 →
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
      ∃ θ : Fin q → WittVector p (ResGeo.PFC p), Function.Injective (fun v => (θ v).coeff 0) ∧ G = C (rangeCoeff G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 将 rel、evalNe2 等组织成一组数据。 -/ structure NumFieldMvPolyRelInlData (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : IhCases r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (factorizationRelation (𝓞 F) r K' G s₀ n₀ M i) = 0
  evalNe2 : G.IsHomogeneous q
  coeff : ∀ i, varLocalHeight (G.coeff i) ≤ o
  metricStrictBound : ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = rangeCoeff G 0 1 * wittVectorSubfield_16 ∧
    u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z IhCases.polynomialMvPoly_4 ≠ 0
  const : r * intHt s₀ ≤ o ∧ intHt n₀ ≤ o ∧ intHt M ≤ o ∧ varLocalHeight Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : varLocalHeight (z IhCases.polynomialMvPoly_4) ≤ h + o ∧ varLocalHeight (z IhCases.valuationEqSubring) ≤ h + o
  norm_a : d * (h - o) ≤ intHt (Algebra.norm ℤ (z IhCases.polynomialMvPoly_4))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : varLocalHeight (z IhCases.beta) ≤ (q * h - A + o) / r
  core : varLocalHeight (z IhCases.sEval) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ intHt (Algebra.norm ℤ (z IhCases.lead))
  all : ∀ x, varLocalHeight (z x) ≤ (2 * K' + 9 * d * q) * h
end Field
/-- 要求存在 h 使 AbcStatement.ht ((a : F) / b) ≤ h。 -/ def NumFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → rangeCoeff G a b ≠ 0 →
      cF d q r * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : IhCases r → 𝓞 F), AbcStatement.ht ((a : F) / b) ≤ h ∧
        NumFieldMvPolyRelInlData d q r K' G' s₀ n₀ M Δ h (cF d q r * (logDiscr F + B)) A (heightOneSpectrumIntVal q G a b) z
end Arithmetic.BinaryForms
end
end

section -- P.M70210
open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard
/-- 以 6 * q * (t + 1) 定义此量。 -/ def maxCandidateOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
/-- 以 6 * (t + 1) * (q + 1) * (s + 1) 定义此量。 -/ def cardMaxCandidateOrder (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
/-- 用cardAux定义 arithmeticAbelianHeights_8。 -/
def arithmeticAbelianHeights_8 (s m κ d q t : ℕ) : ℕ := cardAux d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
/-- 用和定义 sizeMvPoly。 -/ def sizeMvPoly (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * submodMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1) * cF d q (maxCandidateOrder q t) + J₀ + Q + 1
/-- 根据条件分段定义 betaAux。 -/ def betaAux (q r : ℕ) (h o A J : ℝ) (w : IhCases r → ℝ) (x : IhCases r) : ℝ :=
  if x = IhCases.polynomialMvPoly_4 ∨ x = IhCases.valuationEqSubring then (h + o) / J
  else if x = IhCases.beta then (q * h - A + o) / (r * J)
  else if x = IhCases.sEval then (A + o) / J else w x
/-- 用和定义 arithmeticAux_25。 -/ def arithmeticAux_25 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * submodMaxBeta_2 q m + 9 * d * q) * h
/-- 规定商所需满足的全称条件。 -/ def MaxCandidateOrderInlCond : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * submodMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) 0 ∧
    stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) 0 +
        1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤ submodAux_77 s (cardMaxCandidateOrder s q t) m *
        (d * (submodMaxBeta_2 q m * (h - o) + (1 - 2 / (maxCandidateOrder q t : ℝ)) * A - N - o) / arithmeticAux_25 d q m h)
/-- 规定商所需满足的全称条件。 -/ def MaxCandidateOrderInlCond_2 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) j ∧
      stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) j +
          1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤ submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j * (d * (h - o) / arithmeticAux_25 d q m h)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMaxCandidateOrderCond : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q → (∀ j ≤ d, submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithmeticAbelianHeights_8 s m κ d q t) ∧
    Fintype.card (IhCases (maxCandidateOrder q t)) ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ 5 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ d + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ q + (maxCandidateOrder q t) ^ 4 + submodMaxBeta_2 q m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    2 ≤ maxCandidateOrder q t ∧ 5 * s + 2 ≤ cardMaxCandidateOrder s q t ∧ 10 * d * (2 * submodMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t
/-- 要求以 q + r ^ 4 + K' + 1 为上界。 -/ def PrimeCharPCond_16 : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (factorizationRelation R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1
/-- 要求以 2 * o 为上界。 -/ def NumFieldMvPolyCond_56 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, varLocalHeight (G.coeff c) ≤ o) → r * intHt s₀ ≤ o → intHt n₀ ≤ o → intHt M ≤ o →
    ∀ i c, varLocalHeight ((factorizationRelation (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o
/-- 规定维特向量所需满足的全称条件。 -/ def NumFieldPrimeCond_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : LocalResolutionData p K d q),
    (∀ i, L.natDeg i = map (σ i) G) → (∀ i, L.wittVector_61 i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* psIdl K (arithmeticAux_34 d r m))).comp (σ x.2))
        (fun y => aevalId p (arithmeticAux_34 d r m) K (y, x.2)) (factorizationRelation (𝓞 F) r K' G s₀ n₀ M x.1)) =
      evalWittVector_4 p K d r m (L.evalEqZero_4 r K')
/-- 要求存在 L 使 (∀ i, L.natDeg i = map (σ i) G)。 -/ def NumFieldPrimeCond_26 : Prop :=
  PrimeMvPolyCond_16 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = rangeCoeff G 0 1 * wittVectorSubfield_16 →
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 → ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : LocalResolutionData p (ResGeo.PFC p) d q, (∀ i, L.natDeg i = map (σ i) G) ∧ ∀ i, L.wittVector_61 i = ![(s₀ : WittVector p (ResGeo.PFC p)), n₀, M]
/-- 规定维特向量所需满足的全称条件。 -/ def NumFieldPrimeCond_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))) (z : IhCases r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ (z IhCases.polynomialMvPoly_4) →
    ev (ResGeo.PFC p) (arithmeticAux_34 d r m) (fun x => σ x.2 (z x.1))
      (grpOver p (arithmeticAux_34 d r m) (ResGeo.PFC p) (∏ i, X (IhCases.polynomialMvPoly_4, i) ^ e i)) ≠ 0
/-- 规定商所需满足的全称条件。 -/ def MaxCandidateOrderCond : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, NumFieldLmulCharpolyCond cF → CardPrimeCond → PrimeMvPolyCond_16 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    PrimeInfiniteCond_2 q s (cardMaxCandidateOrder s q t) m κ →
    NumFieldFinrankCond_11 d (IhCases (maxCandidateOrder q t)) (Fin 5) (m + 1) (d + 1) (arithmeticAbelianHeights_8 s m κ d q t) J₀ Q →
    NumFieldFinrankCond_23 d q (1 / (t + 1)) (sizeMvPoly cF s m d q t J₀ Q)
/-- 要求满足 MaxCandidateOrderCond。 -/ def ArithCond_37 : Prop :=
  MaxCandidateOrderInlCond → MaxCandidateOrderInlCond_2 → CardMaxCandidateOrderCond → PrimeCharPCond_16 → NumFieldMvPolyCond_56 → NumFieldPrimeCond_27 → NumFieldPrimeCond_26 → NumFieldPrimeCond_32 → MaxCandidateOrderCond
end Arithmetic.BinaryForms
end
end

section -- P.M62012
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 以 Fintype.card (WCP.inrE dep) 定义此量。 -/ abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)
/-- 要求满足 Q S C。 -/ def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVImpl (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + cVImpl (Fintype.card B) * (s / N) * volume.real (coeffCond B N)
/-- 用存在条件刻画与ℕ有关的性质。 -/ def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C
/-- 规定乘方所需满足的全称条件。 -/ def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicIdeal2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))
/-- 要求存在满足有限类型的基数条件的 V'。 -/ def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧ V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'
/-- 规定有限类型的基数所需满足的全称条件。 -/ def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ → ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤ ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P
/-- 规定秩所需满足的全称条件。 -/ def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 规定ℕ所需满足的全称条件。 -/ def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 规定维数所需满足的全称条件。 -/ def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 规定ℕ所需满足的全称条件。 -/ def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1
/-- 要求 0 < maxSqrt (Fintype.card B) n ε 等条件。 -/ def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) → 0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)
/-- 引入条件 VolumeRealCond。 -/ def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
/-- 引入条件 DepDepCondCond_6。 -/ def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
/-- 要求满足 DepVolumeCond。 -/ def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
/-- 要求满足 DepPtsCond。 -/ def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
/-- 要求满足 DepElimInrCond。 -/ def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
/-- 要求满足 DepGeneralPositionCond。 -/ def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
/-- 要求满足 DepDepCondCond_4。 -/ def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
/-- 要求满足 DepDepCondCond_7。 -/ def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
/-- 要求满足 DepMaxCond_2。 -/ def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
/-- 要求满足 DepDepCondCond_2。 -/ def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
/-- 要求满足 DepDepCondCond_3。 -/ def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
/-- 要求满足 DepMaxCond。 -/
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond
end Arithmetic.E.ConstantFamily
end
end

section -- P.M95917
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
namespace ManyCoeEquivFunOnFiniteSymmTheory
open APF.PPM.WittGeo.RPosPiUnivIccTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : SrCan dep)
/-- 以 rank (S.oneLeVal t') 为上界。 -/ theorem subBound_75 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submodAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submodAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
/-- 化简后得到左端表达式等于 rank (S.m.a.G.midFldGt (elimInrDep_7 S a))。 -/ theorem framePreEq_14 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
/-- 用线性估计证明秩的比较关系。 -/ theorem framePreLeCard_2 : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _]
/-- 给出 (framePre (cellA S) a S.P.Δ).card 的上界。 -/ theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
/-- 以 (framePre (cellA S) a S.P.Δ).card 为上界。 -/ theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤ (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
/-- 清除分母后证明与秩有关的存在性结论。 -/ theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymmTheory
/-- 用线性估计证明条件 ArithConstantFamilyCond_11。 -/ theorem depGeneralPosition : ArithConstantFamilyCond_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionA t (5 * (13 * (Fintype.card (WCP.inrE dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymmTheory.subLeMul_11 S rfl
  rw [RPosPiUnivIccTheory.frameIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐步推得 C₀ 非负。 -/ theorem valueNonneg_361 {S : SrCan dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 逐步推得秩的比较关系。 -/ theorem submodMatrixLeLift (S : SrCan dep) {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 求出 S.X.analyticAtA S.P 的等价表达式。 -/ theorem analyticAtEqSub_2 (S : SrCan dep) : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries
/-- 用多项式估计证明条件 ArithConstantFamilyCond_13。 -/ theorem depCount_2 : ArithConstantFamilyCond_13 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ isAdicIdeal2 (Fintype.card (WCP.inrE dep)) := by unfold isAdicIdeal2 cVImpl; positivity
  show |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤
    2 * (isAdicIdeal2 (Fintype.card (WCP.inrE dep)) + (1 + isAdicIdeal2 (Fintype.card (WCP.inrE dep))) * |C₀| +
      10 * Fintype.card (WCP.inrE dep)) * S.P.ε * S.X.analyticAtA S.P
  -- 用 C 代表上式，随后只需处理这个新变量。
  generalize isAdicIdeal2 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 利用单调性证明条件 ArithConstantFamilyCond_8。 -/ theorem depCount : ArithConstantFamilyCond_8 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ maxAux_40 (Fintype.card (WCP.inrE dep)) := by unfold maxAux_40 cVImpl; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxAux_40 (Fintype.card (WCP.inrE dep)) + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2) * S.P.ε * S.X.analyticAtA S.P
  -- 用 C 代表上式，随后只需处理这个新变量。
  generalize maxAux_40 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))).2
  have bottomA := (submodMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomA
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]
/-- 用线性估计证明条件 ArithConstantFamilyCond。 -/ theorem totDep : ArithConstantFamilyCond := by
  intro tot basAux ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxAux_45 (sgEval dep) C₀ := by unfold maxAux_45 maxAux_40 cVImpl; positivity
  show |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ (maxAux_30 (sgEval dep) C₀ + maxAux_45 (sgEval dep) C₀ + 2) * S.P.ε * S.X.analyticAtA S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionE := basAux dep C₀ S hS t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := submodMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ maxAux_45 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SrCan.existsAlgIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]
end Arithmetic.E.ConstantFamily
end
end

section -- P.M39891
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 改写后证明有限类型的基数的比较关系。 -/ theorem realVolume (P : BindD) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ := ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
/-- 清除分母后证明特征多项式的等式。 -/ theorem charpolyEqEq_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring
/-- 清除分母后证明 1 ≤ maxSqrt b n ε 等条件。 -/ theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧ Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Aux : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClBallMem : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extAux_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClBallMem
      nlinarith [Real.sqrt_nonneg X]
    have hexpAux : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalAux : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalAux
/-- 利用单调性证明特征多项式的比较关系。 -/ theorem expLeCharpolyEq {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntgGeLe.charpolyE j 1 fun _ => (A, 0) := by
  unfold IntgGeLe.charpolyE
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntgGeLe.expEq_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBd2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)
/-- 选取 P 使 P.A = A * σ。 -/ theorem charpolyEqEq_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailAux_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValGt
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) := div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
/-- 清除分母后证明条件 CardMaxSqrtCond。 -/ theorem cardMulNonneg : CardMaxSqrtCond := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBd2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimA := expLeCharpolyEq j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPos3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtEq : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclAux : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimA (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPos3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBd2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPos3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Aux : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kAux : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Aux
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 := div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtEq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclAux (by positivity)) (by positivity)
  have htailAux_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtEq]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvAux : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvAux, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Aux⟩ := charpolyEqEq_3 j hε hε' hn0Aux hJBd2 hA₁ hAn finsuppSingle_53 kAux htailAux_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Aux⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtEq]
  exact mul_le_mul_of_nonneg_right hclAux hvAux.le
end Arithmetic.E.ConstantFamily
end
end

section -- P.M51700
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 逐步推得条件 ArithConstantFamilyCond_2。 -/ theorem depWide : ArithConstantFamilyCond_2 := by
  intro depAux_140 encardBoundDep encardBd2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmodLe S t (ProbabilityMono.distSubmodLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ')) (S.subDep t (S.submodDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submodDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
/-- 用线性估计证明条件 ArithConstantFamilyCond_3。 -/ theorem depSubmod_3 : ArithConstantFamilyCond_3 := by
  intro depAux_140 encardBound_21 encardBd2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulReal
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) := ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  show _ ≤ maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := encardBd2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_30 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := by
    simp only [maxAux_37, sgEval]; ring
  rw [split]
  linarith
section depAux_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 证明左端表达式等于 Fintype.card (toLexA S.p dep S.P.N)。 -/ theorem finrankEqCard_14 (S : SrCan dep) :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) := Module.finrank_eq_card_basis S.h.bas
/-- 化简后得到 Fintype.card (toLexA S.p dep S.P.N) 为正。 -/ theorem cardPos_13 (S : SrCan dep) : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
/-- 用线性估计证明 0 ≤ relativeFinrank b b' 等条件。 -/ theorem cardNonneg_11 (S : SrCan dep) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') := Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
/-- 以 e 为上界。 -/ theorem analyticAtFinrank_2 (S : SrCan dep) (t : WCP.inrE dep → ℕ)
    (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) * (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
/-- 给出 C * S.P.ε * S.X.analyticAtA S.P 的上界。 -/ theorem analyticAtBound_2 (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
/-- 逐步推得最大值的比较关系。 -/ theorem subDepLeMax_2 (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) (hS : S.P.ε ≤ 1)
    (t : WCP.inrE dep → ℕ) (ht : S.GeneralPositionA t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (pair : S.Pair Z b) : (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depAux_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depAux_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depAux_167
/-- 逐步推得条件 ArithConstantFamilyCond_7。 -/ theorem depMax : ArithConstantFamilyCond_7 := by
  intro depAux_141 depAux_144 depAux_143 depAux_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) with hC
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, S.Pair (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have hp := subDepLeMax_2 depAux_144 depAux_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' h₁ h₂ =>
    (depAux_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.E.ConstantFamily
end
end

section -- P.M73257
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
section depAux_174
variable {B : Type} [Fintype B]
/-- 给出 volume.real (CoeffEvalH τ c' N') 的上界。 -/ theorem volumeBound_6 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) : volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ := measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
/-- 给出 2 * s * (N + s) ^ (Fintype.card B - 1) 的上界。 -/ theorem cardBound_305 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤ (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr
end depAux_174
/-- 证明 cVImpl b 非负。 -/ theorem valueNonneg_315 (b : ℕ) : 0 ≤ cVImpl b := by unfold cVImpl; positivity
/-- 逐步推得条件 ArithConstantFamilyCond_5。 -/ theorem unfoldAddMul : ArithConstantFamilyCond_5 := by
  intro B _ N s hN hs hsN
  unfold cVImpl
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_6 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_6 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
/-- 利用单调性证明条件 ArithConstantFamilyCond_4。 -/ theorem evalBoundDep : ArithConstantFamilyCond_4 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : (Fintype.card (WCP.inrE dep) : ℝ) / S.P.N ≤ (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : (Fintype.card (WCP.inrE dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (ProbabilityMin.cardBound_79 S))
    linarith
  refine (ptsLeVolume (ProbabilityMin.oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ProbabilityMin.coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((evalBd (WCP.inrE dep) _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  unfold isAdicIdeal2
  rw [mul_assoc]
  gcongr
/-- 利用单调性证明条件 ArithConstantFamilyCond_9。 -/ theorem evalBoundDep_2 : ArithConstantFamilyCond_9 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ) with hBEqMat
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ProbabilityMin.cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) := volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)), volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (evalBd (WCP.inrE dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cVImpl (sgEval dep) * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      cVImpl (sgEval dep) * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  have e : maxAux_40 (sgEval dep) = cVImpl (sgEval dep) * (8 * b) := rfl
  rw [e]
  linarith
/-- 用线性估计证明条件 ArithConstantFamilyCond_10。 -/ theorem evalBoundDep_3 : ArithConstantFamilyCond_10 := by
  intro evalBd ι _ _ dep S τ c hτ
  have hC := valueNonneg_315 (sgEval dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd (WCP.inrE dep) S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7
    (by positivity) (by linarith [ProbabilityMono.cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (ProbabilityMono.volumeLeAnalyticAt_2 S)
    (show 0 ≤ cVImpl (sgEval dep) * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  have e : maxAux_26 (sgEval dep) = 8 * (Fintype.card (WCP.inrE dep) : ℝ) * cVImpl (sgEval dep) := rfl
  rw [e]
  unfold ProbabilityMono.zMod7
  linarith
/-- 利用单调性证明条件 ArithConstantFamilyCond_6。 -/ theorem cardBoundDep : ArithConstantFamilyCond_6 := by
  intro cardBd2 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ maxAux_26 (sgEval dep) := by
    unfold maxAux_26; have := valueNonneg_315 (sgEval dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ProbabilityMin.oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ProbabilityMono.mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalH τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (ProbabilityMono.zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans
    (cardBd2 dep S τ c' hτ)
  have small : maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P ≤ maxAux_26 (sgEval dep) * 1 * S.X.analyticAtA S.P := by
    gcongr; exact ProbabilityMono.oneBound_44 S
  have bound : ProbabilityMono.zMod7 S τ (c + Fintype.card (WCP.inrE dep))
      (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + maxAux_26 (sgEval dep)) * S.X.analyticAtA S.P := by
    linarith [ProbabilityMono.zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold maxAux_35
  unfold ProbabilityMono.zMod7 ProbabilityMono.logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
end Arithmetic.E.ConstantFamily
end
end

section -- P.M54017
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumField
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}
/-- 给出 (S ⊔ S') ^ (a + b) 的上界。 -/ theorem powBoundAux_246 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))
/-- 用归纳法证明 ∏ a, P a ∈ S ^ m。 -/ theorem prodMemPow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)
/-- 用归纳法证明 S ^ m ≤ Z。 -/ theorem powLeZ {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow
section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk
/-- 证明 mvPolyGt k 为正。 -/ theorem valuePos_40 : 0 < mvPolyGt k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvPolyGt; positivity
/-- 用多项式估计证明 0 < eCImpl k / (k : ℝ) ^ 2 等条件。 -/ theorem mat3 : 0 < eCImpl k / (k : ℝ) ^ 2 ∧ eCImpl k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eCImpl
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
/-- 改写后证明 mvPolyBound k s (j + 1) 为正。 -/ theorem valuePos_24 (j : ℕ) : 0 < mvPolyBound k s (j + 1) := by
  have := valuePos_40 hk
  have := (mat3 hk).1
  rw [mvPolyBound, if_neg (Nat.succ_ne_zero j)]
  positivity
/-- 给出 12 * mvPolyBound k s j 的上界。 -/ theorem mulLeAdd_8 {j : ℕ} (hj : j < s) : 12 * mvPolyBound k s j ≤ mvPolyBound k s (j + 1) := by
  cases j with
  | zero => rw [mvPolyBound, if_pos rfl, mul_zero]; exact (valuePos_24 hk 0).le
  | succ j =>
    have e : mvPolyBound k s (j + 1) = mvPolyBound k s (j + 1 + 1) * (eCImpl k / (k : ℝ) ^ 2) := by
      rw [mvPolyBound, mvPolyBound, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk (j + 1)).le
    linarith
/-- 以 2 * mvPolyBound k s j 为上界。 -/ theorem rangeLeMul {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvPolyBound k s (i + 1) ≤ 2 * mvPolyBound k s j := by
  induction j with
  | zero => simp [mvPolyBound]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk (show j < s by omega)
    have h3 := valuePos_24 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith
/-- 分情况证明 mvPolyGt k * mvPolyBound k s j ≤ 1 / 4。 -/ theorem mulBoundAux_25 (j : ℕ) : mvPolyGt k * mvPolyBound k s j ≤ 1 / 4 := by
  have hq := valuePos_40 hk
  rw [mvPolyBound]
  split_ifs
  · norm_num
  · have h1 : (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (mat3 hk).1.le (by linarith [(mat3 hk).2])
    have e : mvPolyGt k * (1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith
/-- 求出 intermediateFieldAux_2 k s 的等价表达式。 -/ theorem inrEq_2 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (eCImpl k / (k : ℝ) ^ 2) / 20 := by
  rw [intermediateFieldAux_2]; ring
/-- 改写后证明 intermediateFieldAux_2 k s 为正。 -/ theorem intermediateFieldPos : 0 < intermediateFieldAux_2 k s := by
  have := valuePos_24 (s := s) hk 0
  have := (mat3 hk).1
  rw [inrEq_2 hk]; positivity
/-- 给出 240 * intermediateFieldAux_2 k s 的上界。 -/ theorem lamBound_18 {j : ℕ} (hj : j < s) : 240 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk 0).le
    rw [inrEq_2 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk hj
    have h3 := valuePos_24 (s := s) hk j
    linarith
omit hk in
/-- 求出 intermediateFieldIoc_2 k s j 的等价表达式。 -/
theorem addEq_93 {j : ℕ} (hj : j < s) : intermediateFieldIoc_2 k s j = intermediateFieldIoc_2 k s (j + 1) + mvPolyGt k * mvPolyBound k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [intermediateFieldIoc_2, intermediateFieldIoc_2, e, Finset.sum_insert (by simp)]
  ring
/-- 给出 intermediateFieldIoc_2 k s j 的上界。 -/
theorem leInductionBaseLe {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ intermediateFieldIoc_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := addEq_93 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_40 hk) (valuePos_24 (s := s) hk j)
    linarith [ih (by omega)]
/-- 逐步推得 intermediateFieldIoc_2 k s j ≤ 2 / 3。 -/ theorem sqrtBound_5 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ 2 / 3 := by
  refine (leInductionBaseLe hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i = ∑ i ∈ Finset.range s, mvPolyBound k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvPolyBound k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul hk (le_refl s)) (valuePos_40 hk).le
  have h2 := mulBoundAux_25 (s := s) hk s
  have h3 := lamBound_18 hk hs
  have h4 := mulBoundAux_25 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvPolyGt k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvPolyGt; nlinarith
  have h6Aux := le_mul_of_one_le_left (valuePos_24 (s := s) hk 0).le h5
  rw [intermediateFieldIoc_2, e]
  linarith
/-- 以 intermediateFieldIoc k s i 为上界。 -/
theorem intermediateFieldBound_4 {i j : ℕ} (h : i < j) (hj : j ≤ s) : intermediateFieldIoc k s j + 2 * intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (intermediateFieldPos (s := s) hk).le
  unfold intermediateFieldIoc
  linarith
/-- 以 intermediateFieldAux_2 k s * constantSizeC k 为上界。 -/ theorem intermediateFieldBound_6 (hs : s ≤ k) : 3 ≤ intermediateFieldAux_2 k s * constantSizeC k := by
  have hk0Aux : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : intermediateFieldAux_2 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [eCImpl]; field_simp
    rw [inrEq_2 hk, mvPolyBound, if_neg one_ne_zero, e1, mvPolyGt, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have h6Aux : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine h6Aux.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h8Aux : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h8Aux
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num
end Arithmetic.ConstTuple.ContainsSpecialLinearNumField
end
end

section -- P.M09399
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 要求存在 θ 使 NumFieldPolyRankNullData F d θ f Δ co。 -/ def NumFieldFinrankCond_95 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), NumFieldPolyRankNullData F d θ f Δ co
/-- 要求存在 Nf 使 Nf.totalDegree ≤ d。 -/ def NumFieldPolyCond_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧ (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldPolyCond_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧ (∀ q a, intHt ((ρ' q).coeff a) ≤ B + kappa1 d k * logDiscr_7 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))
/-- 用存在条件刻画与维特向量有关的性质。 -/ def NumFieldPolyCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ → ∃ σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))
/-- 要求存在 p 使 ¬ (p : ℤ) ∣ M * Δ。 -/ def NumFieldPolyCond_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    NumFieldPolyRankNullData F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) → (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, intHt ((ρ' q).coeff a) ≤ J / (((Q + 1) * blockSize k : ℕ) : ℝ) + kappa1 d k * logDiscr_7 F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * blockSize k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, (((Q + 1) * blockSize k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J → ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ blockSize k < p ∧
      NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2)
/-- 要求满足 NullSubfieldCond_5 p n s k σ z ρ u g τ γ。 -/ def NumFieldPolyCond_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), NumFieldPolyRankNullData F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2) → NullSubfieldCond_5 p n s k σ z ρ u g τ γ
end Arithmetic
end
end

section -- P.M12133
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
/-- 要求存在 θ 使 (minpoly ℚ (θ : F)).natDegree = d。 -/ def NumFieldFinrankCond_201 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F
/-- 要求存在 f 使 f.Monic。 -/ def NumFieldFinrankCond_205 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
/-- 要求存在 Δ 使 Δ ≠ 0。 -/ def NumFieldPolyCond_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)
/-- 限制 intHt (v a) 的上界。 -/ def NumFieldPolyCond_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F → Δ ≠ 0 → intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, intHt (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
/-- 要求满足 NumFieldFinrankCond_95。 -/
def ArithCond_298 : Prop := NumFieldFinrankCond_201 → NumFieldFinrankCond_205 → NumFieldPolyCond_10 → NumFieldPolyCond_12 → NumFieldFinrankCond_95
end Arithmetic
end
end

section -- P.M54439
noncomputable section
namespace Arithmetic
open NumberField Module
/-- 改写后证明 house x ≤ X。 -/ lemma houseLeX_2 {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
/-- 给出 mixedEmbedding.minkowskiBound F 1 的上界。 -/ lemma mixedEmbeddingLeNNReal_2 (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤ ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _
/-- 构造满足判别式条件的 θ。 -/ lemma intermediateFieldEqHouse_2 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧ house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have integerAux_17 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) := lt_of_le_of_lt (mixedEmbeddingLeNNReal_2 F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧ ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := houseLeX_2 (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [integerAux_17] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)
/-- 给出 Real.log (max 1 h) 的上界。 -/ lemma logBound_408 (d : ℕ) (A h : ℝ) (hA : 1 ≤ A) (hh : h ≤ Real.sqrt A * 2 ^ d + 2) :
    Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2Aux_3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS : Real.sqrt A ≤ A := by
    calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  have hM : max 1 h ≤ 2 ^ (d + 2) * A := by
    have e : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
    rw [e]
    refine max_le (by nlinarith) ?_
    nlinarith
  have diffExp : Real.log (max 1 h) ≤ Real.log (2 ^ (d + 2) * A) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at diffExp
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at diffExp
  nlinarith [mul_nonneg hd0Aux hL, mul_le_mul_of_nonneg_left hl2Aux (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)]
/-- 改写后证明条件 NumFieldFinrankCond_201。 -/ theorem finrankEqSum : NumFieldFinrankCond_201 := by
  intro F _ _ d hd
  obtain ⟨θ, h1, h2⟩ := intermediateFieldEqHouse_2 F
  rw [hd] at h2
  refine ⟨θ, ?_, ?_⟩
  · rw [← hd]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 h1
  · have hA : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold logDiscr_7
    exact logBound_408 d _ _ hA h2
end Arithmetic
end
end
