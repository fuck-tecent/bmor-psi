import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits4
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M89925 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 用下确界定义submSubfield_8。 -/
def submSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
        Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U j) * smDep p _ _ 1 k
end
end Arithmetic.ConstTuple
end
end

/- P.M72764 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)
variable (n) in
/-- 组合各分量定义elimInrSubgroup_2。 -/
def elimInrSubgroup_2 (i : Fin s) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
/-- 由rename构造subfieldSubgroup。 -/
def subfieldSubgroup (i : Fin s) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p)
    (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
/-- 由aevalId构造subgroupSubfield。 -/
def subgroupSubfield : Pt p (sgA ι κ φ s) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
/-- 逐点定义totalDegreeLeAeval。 -/
def totalDegreeLeAeval (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end
end Arithmetic.ConstTuple
end
end

/- P.M11191 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
namespace RenameXSupportMonomialSubset
open APF.PPM.WCP.SuppWt
  (qMemDep2 qDep4 depDep7 qDep2 univEqOne valNonneg21)
section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem subEqAddNeg_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WVD.AnalyticAtH Φ g m a) (hb : WVD.AnalyticAtH Φ g m b) : WVD.AnalyticAtH Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exAlgClos
/-- 改写后证明属于Φ.F。 -/
theorem monomialMemSum {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 整理多项式得和式恒等式。 -/
theorem sumEqMul_10 (g : ℤ) (I : ProjH (fun _ : σ => m + 1)) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写后证明属于smDep。 -/
theorem monomialMemDep_2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_10]
  exact qDep4 hn (monomialMemSum (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 改写后证明属于smDep。 -/
theorem depMembership_18 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (fun _ : σ => m + 1)}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (monomialMemDep_2 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写后证明属于smDep4。 -/
theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K}
    {z : Pt p σ (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (fun _ : σ => m + 1)}
    (hI : γ < idlEqP p 1 I) : ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := monomialMemSum (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_10, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end gen
section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]
variable (p) in
/-- 逐点定义ptSm。 -/
def ptSm (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))
variable (p) in
/-- 逐点定义inlAux。 -/
def inlAux : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)
/-- 逐点验证求值恒等式。 -/
theorem pointSubm_3 (i : Fin s) : ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ)
    (n := m + 1) p i =
    inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, ptSm, inlAux, totalDegreeLeAeval]
  abel
/-- 改写后证明和式恒等式。 -/
theorem inlGt_2 (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1)
      (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, supId, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]
/-- 改写后证明和式恒等式。 -/
theorem pointSubmGt (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      subfieldSubgroup (κ := κ) (φ := φ) p i C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      subfieldSubgroup (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, subfieldSubgroup, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem univGt (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])
/-- 由univGt推出WVD.AnalyticAtH。 -/
theorem depAux_88 (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s)
    (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (univGt T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)
/-- 由定义得WVD.AnalyticAtH。 -/
theorem depAux_42 (T : Finset (sgA ι κ φ s)) (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  subEqAddNeg_2 (depAux_88 T _ rfl) (depAux_88 T _ rfl)
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem depUniv (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (univGt Finset.univ _ rfl).ofeqA (by simp)
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem depPointSubm {i i' : Fin s} (hi : i' < i) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i')) 0 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∉ subgroupAux_10 κ i' := by
    simp [subgroupAux_10, not_le.2 hi]
  exact (univGt (subgroupAux_10 κ i') _ rfl).ofeqA (by simp [h])
/-- 化简后证明属于subgroupAux_10。 -/
theorem inlMembership_3 (i : Fin s) (l : ι) : (.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 化简后证明属于subgroupAux_10。 -/
theorem inrMembership_4 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
end pts
end RenameXSupportMonomialSubset
end Arithmetic.ConstTuple
end
end

/- P.M31552 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section depAux_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 由定义得supId恒等式。 -/
theorem supEq_16 :
    supId (κ := κ) (φ := φ) (s := s) p n =
      rename (SigDep.elimInrDep2 (natural37 := fun _ : ι => n) (dep := subgroupAux_11 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl
/-- 改写后证明属于smDep。 -/
theorem supEq_7 {γ : ℝ} {Q : psIdl (ResGeo.PFC p) (fun _ : ι => n)} (hQ : Q ∈ smDep p _ _ 1 γ) :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 γ := by
  rw [supEq_16]
  exact SigDep.renameSmDep _ hQ
/-- 改写后证明属于smDep。 -/
theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResGeo.PFC p))
    (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 h a ha]
  have hcomapAux_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapAux_2
end depAux_159
end Arithmetic.ConstTuple
end
end

/- P.M31250 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
namespace ContainsSpecialLinearNumberField
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (psIdl K dep)}
/-- 由hQ推出smDep的上界。 -/
theorem depBound_3 (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由2推出乘积的上界。 -/
theorem depBound_13 : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
/-- 用归纳法证明幂的上界。 -/
theorem powLeDep (h : S ≤ smDep p dep K ω x) (b : ℕ) : S ^ b ≤ smDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans depBound_13
/-- 用归纳法证明幂的上界。 -/
theorem powLeDep_2 (h : S ≤ smDep3 p dep K ω x) (b : ℕ) : S ^ b ≤ smDep3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')
/-- 改写后证明幂的上界。 -/
theorem iteratedPreimage (e f : ℕ) : (S * smDep p dep K ω x) ^ e * smDep p dep K ω y ^ f ≤
    S ^ e * smDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl e) (powLeDep le_rfl f)).trans depBound_13)
/-- 改写后证明并的上界。 -/
theorem pSExpand {E b c : ℕ} (h : S ≤ smDep p dep K ω y) (h' : S' ≤ smDep p dep K ω y)
    (h'' : S'' ≤ smDep p dep K ω y)
    (z₁ : S ^ E * smDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * smDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * smDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * smDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y → T * smDep p dep K ω x ≤
      smDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans depBound_13
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundAux_246 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((iteratedPreimage _ _).trans z₃))
  refine (mul_le_mul' (powBoundAux_246 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((iteratedPreimage _ _).trans z₁) ((iteratedPreimage _ _).trans z₂)
end TotalTop
section CompletionCond
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n}
/-- 由定义得和式恒等式。 -/
theorem nullEq (j : ℕ) : null p _ n k r τ γ U (j + 1) =
    null p _ n k r τ γ U j ⊔ submSubfield_8 p n k r τ γ U j := rfl
/-- 由trans推出submSubfield_8的上界。 -/
theorem infLeLeftNullLe (j : ℕ) : submSubfield_8 p n k r τ γ U j ≤ smDep p _ _ 1 k := inf_le_left.trans inf_le_left
/-- 用归纳法证明null的上界。 -/
theorem nullBound_3 (j : ℕ) : null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullEq]; exact sup_le ih (infLeLeftNullLe j)
/-- 用归纳法证明和式的上界。 -/
theorem nullLeZ (m : ℕ → ℕ) {Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)}
    (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submSubfield_8 p n k r τ γ U j ^ m j *
      smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullEq]
    refine (mul_le_mul' (powBoundAux_246 (nullBound_3 i) (infLeLeftNullLe i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13)).trans
          (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (depBound_3 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl
          (((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13).trans
        (depBound_3 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCond
section depAux_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 用外延性验证属于smDep。 -/
theorem supEq_3 {Q : psIdl (ResGeo.PFC p) fun _ : ι => n} {x : ℝ} :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupAux_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : sgA ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 =
        (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supId, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
/-- 化简后证明valLtOne2的上界。 -/
theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) : valLtOne2 (subgroupAux_10 κ j) l ≤
    valLtOne2 (subgroupAux_10 κ i) l := by
  have sub : l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
end depAux_151
end ContainsSpecialLinearNumberField
end Arithmetic.ConstTuple
end
end

/- P.M79082 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open ContainsSpecialLinearNumberField
namespace GeoPlace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}
/-- 取bottomCore为⟨(l, 0), h⟩。 -/
def bottomCore (l : L) (h : 0 < dep l) : inrE dep := ⟨(l, 0), h⟩
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqBottom (l : L) (h : 0 < dep l) : (aevalId p dep K l).coeff 0 = X (bottomCore l h) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos h
/-- 清分母后证明属于smDep2。 -/
theorem depMembership_13 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomCore l h) ^ p ^ m) ^ j : psIdl K dep) ∈ smDep2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDep.depDep2 (p := p) (K := K) (ω := ω) (bottomCore l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natBd p (bottomCore l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ h1) j
/-- 改写后证明属于smDep4。 -/
theorem powMemSubmDep [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : psIdl K dep}
    (h : algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : psIdl K dep) : R * Q ^ a * R' ∈ smDep4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}
end GeoPlace
open GeoPlace
end Arithmetic.ConstTuple
end
end

/- P.M05968 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
open ContainsSpecialLinearNumberField
/-- 改写后证明属于给定集合。 -/
theorem ContainsSpecialLinearNumberField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
end Arithmetic.ConstTuple
end
end

/- P.M34170 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
/-- 清分母后证明幂恒等式。 -/
theorem intermediateFieldEqPow (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eCCore k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCCore; field_simp
  unfold intermediateFieldAux_2 mvPolyBound mvPolyGt
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold eCCore
  push_cast
  field_simp
  ring
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
/-- 改写后证明幂恒等式。 -/
theorem powEq_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldAux_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 分情形证明小于一。 -/
theorem oneStrictBound_12 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : intermediateFieldIoc_2 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) < k := by linarith
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have hreCore : eCCore k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCCore; field_simp
  have hr0 : 0 ≤ eCCore k / (k : ℝ) ^ 2 := by rw [hreCore]; positivity
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eCCore k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hreCore, div_le_one (by positivity)]; linarith
  have hMulNonneg : (k : ℝ) * (eCCore k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hreCore, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htermA : ∀ i ∈ Finset.Ioc 0 s,
      mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (eCCore k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvPolyBound
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (k * (eCCore k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum htermA).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s ≤ 1 / 2 := by
    rw [intermediateFieldEqPow k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast powBoundAux_163 k s hk
  have hqs : mvPolyGt k * ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ (k * (eCCore k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvPolyGt k * (1 / (4 * mvPolyGt k) * (k * (eCCore k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold intermediateFieldIoc_2
  linarith
/-- 由整数约束推出该量为正。 -/
theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldAux_2 k s := by
  have hX2 := powBoundAux_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos
end Arithmetic.ConstTuple
end
end

/- P.M06141 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
section depAux_152
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittField p)
/-- 定义submDep_16的取值规则。 -/
def submDep_16 : IhCases ι V → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .t z T θ => (smDep4 dep _ (y z) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  | .c ω γ => (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
/-- 定义submDep_8的取值规则。 -/
def submDep_8 : sm6 (IhCases ι V) → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .atom a => submDep_16 p dep N y a
  | .sup x x' => submDep_8 x ⊓ submDep_8 x'
  | .inf x x' => submDep_8 x ⊔ submDep_8 x'
/-- 由比值定义finrankSubmDep。 -/
def finrankSubmDep (x x' : sm6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResGeo.PFC p) (submDep_8 p dep N y x') : ℝ) -
    Module.finrank (ResGeo.PFC p) (submDep_8 p dep N y x ⊓ submDep_8 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
/-- 要求所需的h存在。 -/
def DepSubmDepCond (w : sm6 (IhCases ι V)) (Q : psIdl (ResGeo.PFC p) dep) : Prop :=
  ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submDep_8 p dep N y w
end depAux_152
/-- 逐点定义evalWittVector。 -/
def evalWittVector (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittField p)) :
    Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)
section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]
open Classical in
/-- 定义elimTraceEnd_2的取值规则。 -/
def elimTraceEnd_2 (n : ℕ) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittField p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittField p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittField p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittField p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittField p) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 逐点定义valuesAux。 -/
def valuesAux (n : ℕ) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) : sgA ι κ Unit s → WittField p :=
  Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) (elimTraceEnd_2 (s := s) (k := k) n z ρ pl v)
end values
section othersAux
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}
open Classical in
/-- 定义elimTraceEnd的取值规则。 -/
def elimTraceEnd (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0
open Classical in
/-- 定义elimTraceEnd_3的取值规则。 -/
def elimTraceEnd_3 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end othersAux
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
/-- 要求求值恒等式。 -/
def PrimeDepCond_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittField p) (x x' x'' : sm6 (IhCases ι V)),
  x.eval (submSubfield_13 p dep N y) = (submDep_8 p dep N y x).dualAnnihilator ∧
  evalSubmSubfield p dep N y x x' = finrankSubmDep p dep N y x x' ∧
  0 ≤ evalSubmSubfield p dep N y x x' ∧ evalSubmSubfield p dep N y x x' ≤ 1 ∧
  (submDep_8 p dep N y x' ≤ submDep_8 p dep N y x → evalSubmSubfield p dep N y x x' = 0) ∧
  evalSubmSubfield p dep N y x x'' ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x' x'' ∧
  evalSubmSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x x'' ∧
  evalSubmSubfield p dep N y (x ⊔ x') x'' ≤ evalSubmSubfield p dep N y x x'' + evalSubmSubfield p dep N y x' x''
/-- 要求维数的上界。 -/
def PrimeDepCond_12 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittField p) (v : V) (θ : ℝ) (x' : sm6 (IhCases ι V)) (F : psIdl (ResGeo.PFC p) dep),
  ev (ResGeo.PFC p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), ∃ h : F * G ∈ smDep5 p dep (ResGeo.PFC p) N,
      (⟨F * G, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submDep_8 p dep N y x') →
  (Module.finrank (ResGeo.PFC p) (smDep6 p dep (ResGeo.PFC p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) ≤
    evalSubmSubfield p dep N y (.atom (.t v Finset.univ θ)) x'
/-- 要求smDep4的上界。 -/
def PrimeDepCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → WittField p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) y (valLtOne2 T) θ ≤ smDep4 dep (ResGeo.PFC p) y' (valLtOne2 T') θ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
/-- 要求supId等条件同时成立。 -/
def PrimeMvPolyCond_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl j))) ∈
      smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B : ProjH (fun _ : κ => n), supId (κ := κ) (φ := Unit) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) ∈
    smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
/-- 要求属于smDep4。 -/
def PrimeDepCond_8 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittField p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl (ResGeo.PFC p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ smDep p dep (ResGeo.PFC p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ smDep4 dep (ResGeo.PFC p)
          (Pt.valBd3 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittField p)) (Ξ l))
              (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → WittField p,
        Q ∈ smDep4 dep (ResGeo.PFC p) (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l))
            (valLtOne2 T) θ'
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
open modularCard
/-- 要求求值的上界。 -/
def NumberFieldMvPolyCond_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        TotalDegreeCoeffCond k Q J ρ →
  localHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))
/-- 要求WittField等条件同时成立。 -/
def NumberFieldPrimeCond_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittField p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittField p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittField p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : WittField p) ^ elimTraceEnd_3 (s := s) (k := k) n e pl v l *
      valuesAux (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[n - subgroupAux_11 ι κ Unit n s l]
        (σ (elimTraceEnd (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
namespace PrimeDepCond_7
section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- 由U'推出维数恒等式。 -/
theorem finrankEq_37 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'
/-- 由finrank_mono推出维数的上界。 -/
theorem finrankBound_78 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h
/-- 由线性关系推出维数非负。 -/
theorem valueNonneg_219 (A B : Submodule K W) : 0 ≤ finrankAux A B := by
  have := finrankBound_78 (le_sup_right : B ≤ A ⊔ B)
  unfold APF.PPM.finrankAux; linarith
/-- 由线性关系推出维数的上界。 -/
theorem finrankBound_84 (A B : Submodule K W) : finrankAux A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold APF.PPM.finrankAux; linarith
omit [FiniteDimensional K W] in
/-- 改写后证明维数为零。 -/
theorem valueEqZero_276 {A B : Submodule K W} (h : A ≤ B) : finrankAux A B = 0 := by
  unfold APF.PPM.finrankAux; rw [sup_eq_right.2 h, sub_self]
/-- 由线性关系推出维数的上界。 -/
theorem addBound_333 (A B C : Submodule K W) : finrankAux A C ≤ finrankAux A B + finrankAux B C := by
  have h1 := finrankEq_37 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_left)
  unfold APF.PPM.finrankAux; linarith
/-- 由线性关系推出维数的上界。 -/
theorem addBound_271 (A B C : Submodule K W) : finrankAux A (B ⊓ C) ≤ finrankAux A B + finrankAux A C := by
  have h1 := finrankEq_37 (A ⊔ B) (A ⊔ C)
  have h2 := finrankEq_37 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold APF.PPM.finrankAux; linarith
/-- 由线性关系推出维数的上界。 -/
theorem addBound_399 (A A' C : Submodule K W) : finrankAux (A ⊔ A') C ≤ finrankAux A C + finrankAux A' C := by
  have h1 := finrankEq_37 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrankBound_78 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_right)
  unfold APF.PPM.finrankAux; linarith
/-- 由线性关系推出维数恒等式。 -/
theorem dualAnnihilatorEqFinrank (A A' : Submodule K W) :
    finrankAux A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold APF.PPM.finrankAux
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith
/-- 借助单调性证明商的上界。 -/
theorem addBound_434 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr
/-- 改写后证明商至多为一。 -/
theorem oneBound_174 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqSubmDep {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittField p) (x : sm6 (IhCases ι V)) :
    x.eval (submSubfield_13 p dep N y) = (submDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submSubfield_13 p dep N y) ⊔ x'.eval (submSubfield_13 p dep N y) =
      (submDep_8 p dep N y x ⊓ submDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submSubfield_13 p dep N y) ⊓ x'.eval (submSubfield_13 p dep N y) =
      (submDep_8 p dep N y x ⊔ submDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]
end PrimeDepCond_7
open PrimeDepCond_7 in
/-- 改写后证明PrimeDepCond_7。 -/
theorem depX : PrimeDepCond_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : sm6 (IhCases ι V), w.eval (submSubfield_13 p dep N y) =
      (submDep_8 p dep N y w).dualAnnihilator :=
    evalEqSubmDep p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalSubmSubfield finrankSubmDep; rw [he, he, dualAnnihilatorEqFinrank]
  · exact div_nonneg (valueNonneg_219 _ _) hd
  · exact oneBound_174 (finrankBound_84 _ _) hd
  · intro h
    unfold evalSubmSubfield
    rw [he, he, valueEqZero_276 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold evalSubmSubfield; exact addBound_434 (addBound_333 _ _ _) hd
  · unfold evalSubmSubfield
    exact addBound_434 (by
      show finrankAux _ (x'.eval (submSubfield_13 p dep N y) ⊓ x''.eval (submSubfield_13 p dep N y)) ≤ _
      exact addBound_271 _ _ _) hd
  · unfold evalSubmSubfield
    exact addBound_434 (by
      show finrankAux (x.eval (submSubfield_13 p dep N y) ⊔ x'.eval (submSubfield_13 p dep N y)) _ ≤ _
      exact addBound_399 _ _ _) hd
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 finrankAux)
namespace PrimeDepCond_12
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittField p}
omit [Fintype ι] in
/-- 用归纳法证明求值的上界。 -/
theorem evalLeSubmDep (x : sm6 (IhCases ι V)) :
    x.eval (submSubfield_13 p dep N y) ≤ (submDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submSubfield_13 p dep N y) ⊔ x'.eval (submSubfield_13 p dep N y) ≤
      (submDep_8 p dep N y x ⊓ submDep_8 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submSubfield_13 p dep N y) ⊓ x'.eval (submSubfield_13 p dep N y) ≤
      (submDep_8 p dep N y x ⊔ submDep_8 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'
/-- 改写后证明submDep_8的上界。 -/
theorem submDepLeDep (x : sm6 (IhCases ι V)) :
    (submDep_8 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
      mvPolyIffAeval p dep (ResGeo.PFC p) N (x.eval (submSubfield_13 p dep N y)) := by
  have h := depIff.1 (evalLeSubmDep (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submDep_8 p dep N y x).dualAnnihilator =
      natEqPoly p dep (ResGeo.PFC p) N ((submDep_8 p dep N y x).map
              (smDep5 p dep (ResGeo.PFC p) N).subtype) := by
    rw [natEqPoly, Submodule.comap_map_eq_of_injective (smDep5 p dep (ResGeo.PFC p) N).injective_subtype]
  rw [e, depEq_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
/-- 由定义得求值恒等式。 -/
theorem submEqDep_2 (v : V) (θ : ℝ) :
    (sm6.atom (IhCases.t v Finset.univ θ) : sm6 (IhCases ι V)).eval (submSubfield_13 p dep N y) =
      natEqPoly p dep (ResGeo.PFC p) N (smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 Finset.univ) (θ * N)) :=
  rfl
end PrimeDepCond_12
open PrimeDepCond_12 in
/-- 改写后证明PrimeDepCond_12。 -/
theorem depSubfield_2 : PrimeDepCond_12 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N),
      F * Q ∈ mvPolyIffAeval p dep (ResGeo.PFC p) N (x'.eval (submSubfield_13 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (smDep5 p dep (ResGeo.PFC p) N).subtype) hA
    exact submDepLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submSubfield_13 p dep N y)) (θ := θ * N) hF hb
  rw [← submEqDep_2 (N := N) (y := y) v θ] at key
  rw [evalSubmSubfield]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
end

/- P.M37100 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6)
namespace CardPrimeCond_8
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 用归纳法证明和式恒等式。 -/
theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
/-- 清分母后证明idlEqP恒等式。 -/
theorem finsuppEq_12 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp
omit [Fact p.Prime] in
/-- 改写后证明属于Φ.F。 -/
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
/-- 化简后证明属于WVD.mvP14。 -/
theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen
section weights
variable {σ : Type}
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsupp16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 改写后证明乘积恒等式。 -/
theorem finsuppEq_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights
section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem mvPolyEval_10 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
        WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ t : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((hf _).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem mvPolySubm (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WVD.AnalyticAtH Φ 0 m (c i))
    (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WVD.AnalyticAtH Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WVD.AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) =
        (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hcP : WVD.AnalyticAtH Φ 0 m (eval₂ f c P) := by
      simpa using mvPolyEval_10 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add ((hcP.mul (hu i)).ofeqA (zero_add γ))
end subst
section pointsFin
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 逐点定义depAux_58。 -/
def depAux_58 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n
omit [Fintype ι] [Fintype κ] in
variable {p} in
/-- 由整数约束推出subgroupAux_11的上界。 -/
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ Unit s) : subgroupAux_11 ι κ Unit n s l ≤ n := by
  unfold subgroupAux_11; split <;> omega
variable (s) in
/-- 按条件分段定义subfieldSubgroup_2。 -/
def subfieldSubgroup_2 (ρ : κ → MvPolynomial ι (WittField p)) :
    Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) :=
  fun toAffPt =>
  if toAffPt.1 then eval₂ (WittVector.map C) (fun m =>
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n)
    (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depSubfield_6 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : WittField p) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 0 m
      (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 整理多项式得WVD.AnalyticAtH。 -/
theorem depSubgroup {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittField p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m
        (subfieldSubgroup_2 s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ).F :=
      WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p
      (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_2
  split_ifs
  · have hr := mvPolyEval_10 hm _ (depSubfield_6 p m) zero_le_one
      (fun l => depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p (.inl l) rfl m)
          (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end pointsFin
section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ) in
/-- 逐点定义univFilter_23。 -/
def univFilter_23 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
/-- 逐点定义univFilter_24。 -/
def univFilter_24 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_left hj
/-- 化简后证明系数为零。 -/
theorem aevalEqEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_right hj
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n)
    (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalEqEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [aevalEqEqZero_8 p l hj]; exact zero_mem _
/-- 改写后证明属于WVD.mvP14。 -/
theorem subfieldSubgroupMemSubfield (ρ : κ → MvPolynomial ι (WittField p)) (v : inrE (depAux_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
        -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F
            (-(dep3 p n (univFilter_23 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupAux_11 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_2 s p ρ (false, c)).coeff j =
        X (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) :=
      aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_23 κ := by simp [univFilter_23]
    have h2 : (.inr (.inl c) : sgA ι κ Unit s) ∈ subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ := by
      simp [subgroupAux_29]
    have hw : (dep3 p n (univFilter_23 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) =
        dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)
                (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) := by
      simp only [dep3]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (univFilter_23 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_23]
    rw [hw]; exact pMembership_6 _ _
/-- 由hP推出Monotone。 -/
theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
/-- 由2推出属于dep10。 -/
theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) :
        P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMembership_6 _ _)
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depSubfield_10 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (m : ℕ) (w : WittVector p (psIdl (ResGeo.PFC p) dep)) :
    WVD.AnalyticAtH (dep10 dep (ResGeo.PFC p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact pMemDep_5 p T y _
omit [Fintype κ] [DecidableEq κ] in
variable {p} in
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesAux_4 {k : ℕ} (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) (l : sgA ι κ Unit s) (hl : subgroupAux_11 ι κ Unit n s l = n) :
    valuesAux (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l := by
  simp only [valuesAux, Pt.valBd3, hl, Nat.sub_self, Function.iterate_zero, id]
variable {p} in
/-- 由整数约束推出属于dep10。 -/
theorem subfieldSubgroupMemDep {k : ℕ} (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (v : inrE (depAux_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
        (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(dep3 p n (univFilter_24 κ) v : ℤ)) := by
  set y := valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupAux_11 ι κ Unit n s) (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (univFilter_24 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_24]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : sgA ι κ Unit s, l ∈ subgroupAux_10 (ι := ι) (φ := Unit) κ i → subgroupAux_11 ι κ Unit n s l = n →
        WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y)
            (-1) (n - 1)
          (aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y l) :=
                fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := subgroupAux_11 ι κ Unit n s) (n := n)
        (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
            (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
            (.inr (.inl c)) := by
      simp only [Pt.map, hy, valuesAux_4 z ρ pl _ (.inl _) rfl,
        valuesAux_4 z ρ pl _ (.inr (.inl c)) rfl, elimTraceEnd_2, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := mvPolySubm hmI (WittVector.map C) (fun _ => depSubfield_10 p _ y _ _)
        (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
          (.inl m))
      (u := fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m))
      (fun m => depSubfield_10 p _ y _ _)
      (fun m => hU (.inl m) (by simp [subgroupAux_10]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n
        (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_2 s p ρ (true, c)) := by
      have e : subfieldSubgroup_2 s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m =>
              aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
                  (.inl m)) (ρ c)) +
          -(aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
                (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m =>
            aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupAux_10]) rfl).exAlgClos
    have hw : (-(dep3 p n (univFilter_24 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ)) =
        -1 * (p : ℤ) ^ j := by
      simp [dep3, univFilter_24, depAux_58]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split
section depAux_154
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ n) in
/-- 逐点定义subfieldAux_53。 -/
def subfieldAux_53 : Pt p κ (psIdl (ResGeo.PFC p) (depAux_58 κ n)) := fun c =>
  aevalId p (depAux_58 κ n) (ResGeo.PFC p) (false, c) + aevalId p (depAux_58 κ n) (ResGeo.PFC p) (true, c)
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_37 (B : ProjH (fun _ : κ => n)) (a : ProjH (depAux_58 κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (depAux_58 κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (depAux_58 κ n)) c ∈
          (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) 1 m
        (subfieldAux_53 κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) =>
        -(dep3 p n Finset.univ v : ℤ)) (-1) m (subfieldAux_53 κ n p c) :=
      fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) =>
        -(dep3 p n Finset.univ v : ℤ))
      (hK _) (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p)
          (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- 分情形证明ev恒等式。 -/
theorem subfieldEqSupEq (ρ : κ → MvPolynomial ι (WittField p)) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 s p ρ)
        (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)) =
      supId (κ := κ) (φ := Unit) (s := s) p n
              (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) :=
    (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) :
      psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) :=
    (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n
      (WittVector.map σ (aevalId p (depAux_58 κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_2 s p ρ (b, c)) := fun b =>
    wittVecE2 (p := p) (K := ResGeo.PFC p) (dep := depAux_58 κ n)
        (subfieldSubgroup_2 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) =
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalEqEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m)
            (show j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalEqEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqZero_8 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m)
            (show ¬ j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have htrAux : WittVector.truncate n (WittVector.map σ (subfieldAux_53 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (evalWittVector p n ρ c)) := by
    rw [evalWittVector, hom_eval₂, hC, funext hε, subfieldAux_53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m =>
          aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      WittVector.map_coeff] at h
  exact h
end depAux_154
section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 逐点验证属于smDep。 -/
theorem subfieldSubfieldSubgroup (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittField p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (depAux_58 κ n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1
              (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ)
        (fun v => by
      have h1 := (depSubgroup (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by
        simp [dep3, depAux_58]
      rw [e]; exact h1) a
  rw [finsuppEq_36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : sgA ι κ Unit s → ℝ) b =
      idlEqP p (valLtOne2 (Finset.univ : Finset (sgA ι κ Unit s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) Finset.univ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) *
            ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) *
        ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring
/-- 整理多项式得属于smDep3。 -/
theorem subfieldSubfieldSubgroup_2 (hn : 0 < n) (ρ : κ → MvPolynomial ι (WittField p))
    (a : ProjH (depAux_58 κ n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ))
        (idlEqP p (valLtOne2 (univFilter_23 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
      -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_23 κ) v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ)
        (subfieldSubgroupMemSubfield p ρ) a
  rw [finsupp16] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
variable {p} in
/-- 整理多项式得属于smDep3。 -/
theorem subgroupSubfield_2 (hn : 0 < n) {k : ℕ} (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (a : ProjH (depAux_58 κ n)) :
    algIndepEqZero (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
             (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1)) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i))
        (idlEqP p (valLtOne2 (univFilter_24 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => pMemDep_5 p _ _ _) (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_24 κ) v : ℤ))
    (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemDep z ρ pl i g) a
  rw [finsupp16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono
section main
/-- 用归纳法证明属于submDep_8。 -/
theorem qMemSubmDep_7 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime]
    (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → WittField p) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ submDep_8 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ submDep_8 p dep N y x) :
    q ∈ submDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submDep_8 p dep N y x ⊓ submDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' =>
        h x' (List.mem_cons_of_mem _ hx')⟩
/-- 改写后证明乘积恒等式。 -/
theorem mulEqSupp2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main
end CardPrimeCond_8
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

/- P.M37811 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_4
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
/-- 由valLtOne2推出valLtOne2的上界。 -/
theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [DecidableEq ι] in
/-- 由hQ推出smDep4的上界。 -/
theorem submDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ :=
  fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)
/-- 用反证法证明smDep4恒等式。 -/
theorem submDepEq [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    smDep4 dep K y (valLtOne2 T) θ = smDep4 dep K y' (valLtOne2 T) θ := by
  refine depE11 fun l hl => DepVec.wittIffCoeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [valLtOne2, h'])
end PrimeDepCond_4
open PrimeDepCond_4 in
/-- 改写后证明PrimeDepCond_4。 -/
theorem depAux_46 : PrimeDepCond_4 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submDepEq h]
  exact submDepBound_6 (unfoldExactsLe hT)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
namespace PrimeMvPolyCond_14
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] in
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem mvPolyEval_10 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH
        (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) γ m (u i))
    {P : MvPolynomial σ (WittField p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WVD.mvPMem _ _
  refine (hc.mul (hprodA a.support)).mono (SigDep.monotoneDep (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
/-- 由整数约束推出属于smDep。 -/
theorem subfieldMemSubmDep_16 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittField p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1) ∈
      smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p)
      (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (evalWittVector p (m + 1) ρ c) := fun c => by
    have h := mvPolyEval_10 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1
      (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA
end PrimeMvPolyCond_14
/-- 改写后证明PrimeMvPolyCond_14。 -/
theorem mvPolySubfield_4 : PrimeMvPolyCond_14 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (ResGeo.PFC p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact supEq_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supEq_7 (PrimeMvPolyCond_14.subfieldMemSubmDep_16 ρ hρ hn B)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6 finrankAux)
namespace CardPrimeCond_7
/-- 用归纳法证明属于submDep_8。 -/
theorem qMemSubmDep_7 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittField p} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V))
    (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ submDep_8 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submDep_8 p dep N y w) :
        q ∈ submDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submDep_8 p dep N y a ⊓ submDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩
variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 由整数约束推出和式的上界。 -/
theorem addBound_177 : ∀ t : sgA ι κ Unit s, subgroupAux_11 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depInl [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (sgA ι κ Unit s) (ResGeo.PFC p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) y) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1)
      (subgroupAux_10 κ i)
    y (.inl l : sgA ι κ Unit s) (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1)
      (subgroupAux_10 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ Unit s)
    (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [RenameXSupportMonomialSubset.inlMembership_3, RenameXSupportMonomialSubset.inrMembership_4, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inl l) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield, Pt.map, hy]
    abel
  rw [key]
  exact RenameXSupportMonomialSubset.subEqAddNeg_2 hm hc
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesAux_2 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : ι) :
    valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, subgroupAux_11]
end CardPrimeCond_7
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open MvPolynomial NumberField modularCard
namespace NumberFieldMvPolyCond_24
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出共轭绝对值的上界。 -/
theorem houseLeExp_2 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * localHeight c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : localHeight c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (localHeight c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (localHeight c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1
/-- 改写后证明共轭绝对值恒等式。 -/
theorem houseEqN_2 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp
/-- 由整数约束推出基数的上界。 -/
theorem supportLeTotalDegree {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι
end NumberFieldMvPolyCond_24
open NumberFieldMvPolyCond_24 in
/-- 由多项式不等式推出该结论。 -/
theorem leTransMulNonneg_2 : NumberFieldMvPolyCond_24 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨hdegAux, hc⟩ := hS
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (modularCard.valueNonneg_7 _)) (hc 0)
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLeTotalDegree ρ hι hsum
  have hvAux : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [houseEqN_2]
          exact mul_le_mul (houseLeExp_2 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJA (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diffExp : localHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold localHeight
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2A : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNeAux_7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2A
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNeAux_7 toNNRealSubm, Real.log_mul n1 n2A, Real.log_pow, Real.log_pow, Real.log_exp] at diffExp
  have powBdA3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBdA3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Aux (sub_nonneg.2 lc), la, lb, lc]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
namespace NumberFieldPrimeCond_12
/-- 改写后证明乘积恒等式。 -/
theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_11 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : WittField p) := by
  have : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : WittField p).coeff 0 = (q : ResGeo.PFC p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (ResGeo.PFC p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorFrobenius_4 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : WittField p) :
    (q : WittField p) ^ a * (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] ((q : WittField p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]
/-- 改写后证明求值为零。 -/
theorem evalIff_16 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* WittField p) (q : ℕ) (hq : IsUnit (q : WittField p)) (hq0Aux : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → WittField p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : WittField p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with denAux_12
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXEq_2
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), prodEqSum_4 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : WittField p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : WittField p) ^ D), prodEqSum_4 (q : WittField p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ
/-- 改写后证明求值恒等式。 -/
theorem evalEq_240 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm
end NumberFieldPrimeCond_12
open NumberFieldPrimeCond_12 in
/-- 改写后证明该结论。 -/
theorem castNeZeroNeZero : NumberFieldPrimeCond_12 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => evalIff_16 σ q (isUnitAux_11 hq hpq) hq0Aux y e z (ρ c)
      (hρ c) hz⟩
  rw [valuesAux, Pt.valBd3, wittVectorFrobenius_4]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
    · exact hz _
    · simp only [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · simp only [elimTraceEnd_3, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [elimTraceEnd_2, elimTraceEnd, apply_ite σ, -eval_map, evalEq_240]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
end

/- P.M44801 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section initAux_5
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
omit hp in
/-- 化简后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_7 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_16 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]
/-- 逐点定义wittVector_37。 -/
private def wittVector_37 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)
/-- 用外延性验证幂恒等式。 -/
private theorem xEqWittVector (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittVector_37 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [wittVectorEqCoeff_7]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittVector_37, WittVector.coeff_mk]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 改写后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_19 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [xEqWittVector x n]
  rw [add_assoc, ← wittVectorEq_16, WittVector.coeff_add_of_disjoint]
  · simp only [wittVectorEqCoeff_7, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (wittVector_37 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, wittVector_37, WittVector.coeff_mk, zero_add]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 整理多项式得系数恒等式。 -/
private theorem coeffEq_112 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := wittVectorEq_16 (wittVector_37 n a) (wittVector_37 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (wittVector_37 n a + wittVector_37 n b) := by
    conv_lhs => rw [xEqWittVector a n, xEqWittVector b n]
    rw [hV]; ring
  rw [e, wittVectorEqCoeff_19, WittVector.add_coeff_zero]
  simp only [wittVector_37, WittVector.coeff_mk, zero_add]
  ring
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqWittVector (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqWittVector_2 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
variable [CharP R p]
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqCoeff_12 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := xEqWittVector g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [wittVectorEqCoeff_7]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittVector_37 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittVector_37 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittVector_37,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))
end initAux_5
section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 由Nat.zero_le推出HermiteH。 -/
private theorem zeroLe_4 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 由ha推出HermiteH。 -/
private theorem HermiteH.mono {e e' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : HermiteH p m e P) : HermiteH p m e' P :=
  fun a ha => h.trans (hP a ha)
/-- 化简后证明HermiteH。 -/
private theorem zeroHermiteSeries (e : ℕ) : HermiteH p m e (0 : psIdl S fun _ : ι => m + 1) := by
  simp [HermiteH]
/-- 由ha推出HermiteH。 -/
private theorem HermiteH.add {e : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e Q) : HermiteH p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h
/-- 改写后证明HermiteH。 -/
private theorem HermiteH.mul {e e' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e' Q) : HermiteH p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 用归纳法证明HermiteH。 -/
private theorem HermiteH.pow {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P) (n : ℕ) :
    HermiteH p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using zeroLe_4 (p := p) (1 : psIdl S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP
/-- 化简后证明HermiteH。 -/
private theorem HermiteH.pivotA {e : ℕ} (Q : psIdl S fun _ : ι => m + 1) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m e P) : HermiteH p m e (Q * P) := by
  simpa using (zeroLe_4 (p := p) Q).mul hP
/-- 化简后证明HermiteH。 -/
private theorem HermiteH.zXH {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (Q : psIdl S fun _ : ι => m + 1) : HermiteH p m e (P * Q) := by
  simpa using hP.mul (zeroLe_4 (p := p) Q)
/-- 用归纳法证明HermiteH。 -/
private theorem sumHermiteSeries {α : Type} {e : ℕ} (s : Finset α) (f : α → psIdl S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, HermiteH p m e (f i)) : HermiteH p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroHermiteSeries (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明HermiteH。 -/
private theorem variableHermiteSeries (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]
variable (p m) in
/-- 逐点定义evalIff。 -/
private def evalIff : (psIdl S fun _ : ι => m + 1) →ₐ[S] Polynomial (psIdl S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ depAux_2 p m v.1.2
/-- 改写后证明evalIff恒等式。 -/
private theorem evalIffEqPoly (u : inrE (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    evalIff p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => depAux_2 p m v.1.2) u := by
  rw [evalIff, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEqHomogeneousComponent (P : psIdl S fun _ : ι => m + 1) (d : ℕ) :
    (evalIff p m P).coeff d = weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [evalIffEqPoly, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]
/-- 用反证法证明HermiteH的等价刻画。 -/
private theorem polynomialIff_3 (e : ℕ) (P : psIdl S fun _ : ι => m + 1) :
    HermiteH p m e P ↔ (Polynomial.X : Polynomial (psIdl S fun _ : ι => m + 1)) ^ e ∣ evalIff p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [aevalEqHomogeneousComponent]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra hNeA
      exact absurd (h a (mem_support_iff.2 (by simpa using hNeA))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : psIdl S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)
end Weights
section Taylor
/-- 用归纳法证明属于给定集合。 -/
private theorem evalMemMul_2 {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs
end Taylor
section Main
variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]
/-- 要求HermiteH。 -/
private def SubgroupEquivBoxPminData (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ i, HermiteH p m (c * p ^ i) (h.coeff i)
/-- 用外延性验证幂的等价刻画。 -/
private theorem wittVectorIff_2 (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) :
    SubgroupEquivBoxPminData c h ↔ ∃ g, WittVector.map (evalIff p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (polynomialIff_3 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, wittVectorEqCoeff_12, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [polynomialIff_3]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, wittVectorEqCoeff_12, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _
/-- 改写后证明该结论。 -/
private theorem SubgroupEquivBoxPminData.add {c : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData c b) : SubgroupEquivBoxPminData c (a + b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 c b).1 hb
  exact (wittVectorIff_2 c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩
/-- 整理多项式得该结论。 -/
private theorem SubgroupEquivBoxPminData.pivotA {c : ℕ} {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (y : WittVector p (psIdl S fun _ : κ => m + 1)) : SubgroupEquivBoxPminData c (y * a) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  exact (wittVectorIff_2 c _).2 ⟨WittVector.map (evalIff p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩
/-- 整理多项式得该结论。 -/
private theorem SubgroupEquivBoxPminData.mul {c d : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData d b) : SubgroupEquivBoxPminData (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 d b).1 hb
  refine (wittVectorIff_2 _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring
omit [CharP S p] hp in
/-- 改写后证明WittVector.init。 -/
private theorem wittVectorInit {c n : ℕ} {x : WittVector p (psIdl S fun _ : κ => m + 1)}
    (h : ∀ i < n, HermiteH p m (c * p ^ i) (x.coeff i)) : SubgroupEquivBoxPminData c (WittVector.init n x) := by
  intro i
  rw [wittVectorEqCoeff_7]
  split_ifs with hi
  · exact h i hi
  · exact zeroHermiteSeries _
omit [CharP S p] hp in
/-- 由整数约束推出幂的上界。 -/
private theorem powLeDep_3 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ depAux_2 p m i := by
  rw [depAux_2, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
omit [CharP S p] hp in
/-- 改写后证明depAux_2恒等式。 -/
private theorem depEqPow_3 (n : ℕ) : depAux_2 p m n = (m + 1 - n) * p ^ n := by
  rw [depAux_2, mul_comm]
omit [CharP S p] hp in
/-- 由整数约束推出幂的上界。 -/
private theorem powLeDep_4 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ depAux_2 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (powLeDep_3 (n := j - 1) (by omega))
omit [CharP S p] in
/-- 由整数约束推出和式的上界。 -/
private theorem depLePow_8 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, depAux_2, mul_comm]
  omega
omit [CharP S p] in
/-- 由整数约束推出和式的上界。 -/
private theorem depLePow_7 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (depLePow_8 hj).trans (Nat.mul_le_mul_right _ (by omega))
variable (p m S κ) in
/-- 逐点定义powerSeriesDualNumber。 -/
private def powerSeriesDualNumber : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) := {
  carrier := {h | ∀ i, HermiteH p m (depAux_2 p m i) (h.coeff i)}, add_mem' {a b} ha hb n := by
    rw [coeffEqWittVector]
    have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).add
      (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (powLeDep_3 (n := n) (by omega)))
    exact (hs n).mono (depEqPow_3 n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact zeroHermiteSeries _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, coeffEqWittVector_2]
    have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).pivotA
        (WittVector.init (n + 1) y)
    exact (hs n).mono (depEqPow_3 n).le }
/-- 分情形证明属于给定集合。 -/
private theorem aMembership_25 {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (a.coeff j)) : a ∈ powerSeriesDualNumber p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [depEqPow_3, show m + 1 - i = 0 by omega, zero_mul]; exact zeroLe_4 _
/-- 由hl推出HermiteH。 -/
private theorem depWittVector_2 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
  have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (wittVectorInit fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (depLePow_8 hj)
/-- 改写后证明HermiteH。 -/
private theorem depCoeff {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeffEq_112, add_sub_cancel_left]
  exact depWittVector_2 ha hb hj
variable (p m S κ) in
/-- 逐点定义idealWittVector。 -/
private def idealWittVector : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) := {
  carrier := {h | ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (h.coeff j)}, add_mem' {a b} ha hb j hj := by
    rw [coeffEq_112]
    exact ((ha j hj).add (hb j hj)).add (depWittVector_2 (aMembership_25 ha) (aMembership_25 hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact zeroHermiteSeries _
  smul_mem' y a ha j hj := by
    have ha' := aMembership_25 ha
    rw [smul_eq_mul, xEqWittVector a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, wittVectorEqCoeff_19, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
    have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).pivotA y
    refine ((hs j).mono (depLePow_8 hj)).add (HermiteH.zXH ?_ _)
    simpa [wittVector_37] using ha j hj }
/-- 用外延性验证HermiteH。 -/
private theorem depCoeff_2 (A : WittVector p (psIdl S fun _ : κ => m + 1))
    {δ : WittVector p (psIdl S fun _ : κ => m + 1)} (hδ : δ ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (wittVector_37 1 A) * δ := by
    rw [← add_mul, ← xEqWittVector]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [wittVectorEqCoeff_7]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := depCoeff ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.verschiebung^[1] (wittVector_37 1 A)) hδ) hj
  rw [← hA, hT, wittVectorEqCoeff_12] at h1
  have h2 : HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.verschiebung^[1] (wittVector_37 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact zeroHermiteSeries _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, coeffEqWittVector_2]
      have hF : SubgroupEquivBoxPminData (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine wittVectorInit fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [depEqPow_3, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.pivotA (WittVector.init (j' + 1) (wittVector_37 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [depEqPow_3, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        (add_mul), one_mul]
      omega
  convert h1.add h2 using 1
  ring
/-- 由整数约束推出属于idealWittVector。 -/
private theorem mulMembership_21 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) : a * b ∈ idealWittVector p m S κ := by
  intro j hj
  rw [coeffEqWittVector_2]
  have hs := (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := j) (by omega))).mul
    (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (powLeDep_3 (n := j) (by omega)))
  exact (hs j).mono (depLePow_7 hj)
/-- 用归纳法证明HermiteH。 -/
private theorem depMemCoeff {α : Type} (s : Finset α)
    (u : α → WittVector p (psIdl S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroHermiteSeries (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := depCoeff (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring
end Main
/-- 分情形证明PrimeCharPCond_4。 -/
theorem aevalX : PrimeCharPCond_4 := by
  intro p _ m S ι κ _ _ _ _ x J
  have hAddStrictBound_4 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      degNeEval p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k ∈
        powerSeriesDualNumber p m S κ := by
      intro k i
      rw [wittVectorEqCoeff_12]
      simp only [aevalId, WittVector.coeff_mk]
      split_ifs with hi
      · exact HermiteH.pivotA _ (variableHermiteSeries (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact zeroHermiteSeries _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [wittVectorEqCoeff_12]; simp [aevalId, WittVector.coeff_mk, hjm, map_pow]
    rw [hAddStrictBound_4, ← Finset.sum_congr rfl fun k _ => hc k]
    exact depMemCoeff _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (psIdl S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ powerSeriesDualNumber p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : HermiteH p m (depAux_2 p m i') (degNeEval p m J (X ⟨(l, i'), hi⟩)) := by
          rw [hAddStrictBound_4]
          exact sumHermiteSeries _ _ fun k _ => HermiteH.pivotA _ (variableHermiteSeries (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [depEqPow_3, show m + 1 - i' = 0 by omega, zero_mul]; exact zeroLe_4 _
    have hWittVectorEq_4 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have htRank : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := evalMemMul_2 (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (powerSeriesDualNumber p m S κ) hδ (f i)
    rw [← hWittVectorEq_4] at hT
    simp only [htRank] at hT
    have hT2Core := Ideal.mul_le.2 (fun a ha b hb => mulMembership_21 ha hb) hT
    set A : ι → WittVector p (psIdl S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with hAEqAdd
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with hBallEq_2
    have hclosedAux : ∑ l, A l * δ l ∈ powerSeriesDualNumber p m S κ :=
      Ideal.sum_mem _ fun l _ => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)
    have n1 := depCoeff hclosedAux (aMembership_25 hT2Core) hjm
    have n2A := hT2Core j hjm
    have toNNRealSubm := depMemCoeff Finset.univ (fun l => A l * δ l)
      (fun l => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)) hjm
    have powBdA3 := fun l => depCoeff_2 (A l) (hδ l) hjm
    have addLePow := fun l => HermiteH.pivotA ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * degNeEval p m J (X ⟨(l, j), hj⟩) := by
      rw [hAddStrictBound_4]
      simp only [hAddStrictBound_4, hAEqAdd, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [hBallEq_2]; ring
    rw [hD, hfin]
    convert (((n1.add n2A).add toNNRealSubm).add (sumHermiteSeries Finset.univ _ fun l _ => powBdA3 l)).add
      (sumHermiteSeries Finset.univ _ fun l _ => addLePow l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring
end Arithmetic.V.SubIffFam
end
end
end
