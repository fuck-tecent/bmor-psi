import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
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

/- P.M67765 -/
/- 处理正特征下消元的系数界。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 取elimInr_11为⟨(e v.1.1, v.1.2), v.2⟩。 -/
def elimInr_11 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : inrE fun _ : σ => n) : inrE fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
theorem injectiveElimInr_2 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : inrE fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : inrE fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)
/-- 改写后证明idlEqP恒等式。 -/
theorem finsuppEq_23 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : ProjH fun _ : σ => n) :
    idlEqP p ω (Finsupp.mapDomain (elimInr_11 n e) a) = idlEqP p (ω ∘ e) a := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : inrE fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * natBd p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl
/-- 改写后证明所需的a存在。 -/
theorem bEqFinsupp {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (inrE fun _ : σ => n) R} {b : ProjH fun _ : ι => n}
    (hb : b ∈ (rename (elimInr_11 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (elimInr_11 n e) a := by
  classical
  rw [support_rename_of_injective (injectiveElimInr_2 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}
/-- 改写后证明属于smDep。 -/
theorem renameMembership {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ smDep p _ K ω γ := by
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppEq_23]
  exact depIffSupp.1 hA a ha
/-- 改写后证明属于smDep3。 -/
theorem renameMemDep {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep3 p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ smDep3 p _ K ω γ := by
  refine depIffSupp3.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppEq_23]
  exact depIffSupp3.1 hA a ha
omit [Fact p.Prime] in
/-- 分情形证明系数恒等式。 -/
theorem renameEqAevalEq {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (elimInr_11 n e) ((aevalId p (fun _ : σ => n) R s).coeff j) =
        (aevalId p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]
omit [Fact p.Prime] in
/-- 分情形证明系数恒等式。 -/
theorem mvPolyEqAevalEq_2 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aevalId p (fun _ : σ => n) R s).coeff j) =
        (aevalId p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]
omit [Fact p.Prime] in
/-- 化简后证明pull恒等式。 -/
theorem pullEqRename (e : σ → ι) : pull p K n e = rename (elimInr_11 n e) := by
  refine algHom_ext fun v => ?_
  have hvAux : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [aevalId, WittVector.coeff_mk, hvAux, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 化简后证明ev恒等式。 -/
theorem mvPolyEq_32 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : Pt p ι S) (A : MatCoeffCarrier K n σ) :
    ev K _ x (rename (elimInr_11 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl
/-- 化简后证明pull恒等式。 -/
theorem pullEqWittVector {κ : Type} (e : σ → ι) (r : Pt p κ (MatCoeffCarrier K n σ)) (F : MatCoeffCarrier K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F
/-- 由rename构造renameElimInr_3。 -/
def renameElimInr_3 (e : σ → ι) : psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n) →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n) :=
  (rename (R := MatCoeffCarrier K n ι) (elimInr_11 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (elimInr_11 n e)).toRingHom)
/-- 用外延性验证isRelBind恒等式。 -/
theorem renameEq_11 (e : σ → ι) (A : MatCoeffCarrier K n σ) :
    isRelBind p _ K (rename (elimInr_11 n e) A) = renameElimInr_3 K e (isRelBind p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameElimInr_3 K e)
      (Pt.map (C : MatCoeffCarrier K n σ →+* psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n))
      (aevalId p (fun _ : σ => n) K) s) = Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n))
      (aevalId p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, renameEqAevalEq]
  have h₂ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (aevalId p (fun _ : σ => n) (MatCoeffCarrier K n σ) s) =
      aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [mvPolyEqAevalEq_2, renameEqAevalEq]
  have key : (isRelBind p (fun _ : ι => n) K).toRingHom.comp (rename (elimInr_11 n e)).toRingHom =
      (renameElimInr_3 K e).comp (isRelBind p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameElimInr_3, isRelBind, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, isRelBind, ev,
          aeval_X]
      rw [← WittVector.map_coeff (renameElimInr_3 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A
/-- 改写后证明pull恒等式。 -/
theorem pullEqFinsupp {e : σ → ι} (he : Function.Injective e) (I : ProjH fun _ : σ => n) (A : MatCoeffCarrier K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (elimInr_11 n e) I) (pull p K n e A) := by
  rw [pullEqRename]
  show rename (elimInr_11 n e) ((isRelBind p _ K A).coeff I) = (isRelBind p _ K (rename (elimInr_11 n e) A)).coeff _
  rw [renameEq_11]
  simp only [renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injectiveElimInr_2 he), coeff_map]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明pull恒等式。 -/
theorem pullEqGrpOver [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h) := by
  rw [pullEqRename]
  have key : (rename (elimInr_11 n e)).comp (grpOver p (fun _ : σ => n) K) =
      (grpOver p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, grpOver, aeval_X, rename_X, map_pow, renameEqAevalEq]
  exact DFunLike.congr_fun key h
/-- 逐点验证Arithmetic.sm15的上界。 -/
theorem arithBound_7 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ))
    (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ) (heAux : Function.Injective e')
    (hr : ∀ i, Arithmetic.submoduleMatrix.Core.rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (Arithmetic.sm15 p K n k r).map (pull p K n e).toLinearMap ≤ Arithmetic.sm15 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (elimInr_11 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact renameMemDep p K heAux 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact renameMembership p K heAux 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvPolyEq_32, pullEqWittVector]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)
end
end Arithmetic.submoduleMatrix.ConstSaturation
/-- 改写后证明InjectiveSubmDepCond。 -/
theorem Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.InjectiveSubmDepCond p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (elimInr_11 n e) I, ?_, fun A =>
      pullEqFinsupp p K he I A⟩,
    fun S _ _ x A => by rw [pullEqRename]; exact mvPolyEq_32 p K e x A, fun h => pullEqGrpOver p K e h,
    fun e' r r' k heAux hr => arithBound_7 p K e e' r r' k heAux hr⟩
  · rw [pullEqRename]
    exact renameMembership p K he τ γ hA
  · rw [finsuppEq_23, Pi.one_comp]
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 逐点定义depAux_2。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) I
/-- 由depBd4构造depAux_30。 -/
def depAux_30 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjH dep) :=
  (depBd4 (p := p) (dep := dep) b).toFinset
/-- 逐点定义depAux_20。 -/
def depAux_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjH dep) :=
  (depAux_30 p dep t).filter fun I => idlEqP p 1 I < t
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
/-- 以求和定义supportCoeff_11。 -/
def supportCoeff_11 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) : MatCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalId p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - depAux_2 p a)) *
    ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n
        (aevalId p (fun _ : Option ζ => n) K none))
      (monomial a 1))
end
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))
end
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
/-- 逐点定义submAux_57。 -/
def submAux_57 {ι κ : Type} (w : ℝ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 逐点定义wittVector_30。 -/
def wittVector_30 : WittVector p (MatCoeffCarrier K n (α ⊕ β)) := mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den
/-- 逐点定义mvPolyAux_89。 -/
def mvPolyAux_89 : Pt p (α ⊕ β) (MatCoeffCarrier K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)
/-- 以求和定义posBd。 -/
def posBd [Finite α] [Finite β] (t : ℕ) : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β) :=
  ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depAux_2 p I)) *
      ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) ∘ₗ D p K I
end
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 要求rowAux。 -/
def PrimeCharPCond_48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  rowAux n (D * wittVector_15 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)
/-- 要求属于smDep。 -/
def PrimeCharPCond_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatCoeffCarrier K n ι)),
  (∀ j < n, D.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittVector_15 n D).coeff j ∈ smDep p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittVector_15 n D).coeff j ∈ smDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 要求属于smDep。 -/
def PrimeCharPCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (wittVector_30 p K n (β := β) den).coeff j ∈ smDep p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ smDep p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 要求属于submAux_57。 -/
def PrimeCharPCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : Pt p κ (MatCoeffCarrier K n ι)) (i : κ)
  (Z : WittVector p (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submAux_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * smDep p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 要求属于submAux_57。 -/
def PrimeCharPCond_196 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (mvPolyAux_89 p K n den num (.inr l)).coeff j ∈
      submAux_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * smDep p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 要求PrimeCharPCond_196。 -/
def ArithSubmMatrixCond_20 : Prop := PrimeCharPCond_51 → PrimeCharPCond_16 → PrimeCharPCond_77 → PrimeCharPCond_196
/-- 要求属于depAux_30。 -/
def PrimeCharPCond_191 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : MatCoeffCarrier K n (α ⊕ β)),
  0 < n → aevalEqInl p K n (β := β) den ≠ 0 → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
  ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num)
        (monomial I 1)) = 0
/-- 要求PrimeCharPCond_191。 -/
def ArithSubmMatrixCond_10 : Prop := PrimeCharPCond_48 → PrimeCharPCond_191
/-- 要求乘积恒等式。 -/
def PrimeCharPCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : MatCoeffCarrier K n α) (A : MatCoeffCarrier K n (α ⊕ β)),
  posBd p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * posBd p K n den num t A
/-- 要求posBd恒等式。 -/
def PrimeCharPCond_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  posBd p K n den num t 1 = aevalEqInl p K n (β := β) den ^ (n * t)
/-- 要求属于smDep。 -/
def PrimeCharPCond_129 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatCoeffCarrier K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ smDep p _ K τ γ →
    posBd p K n den num t A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))
/-- 要求PrimeCharPCond_129。 -/
def ArithSubmMatrixCond_6 : Prop := PrimeCharPCond_51 → PrimeCharPCond_16 → PrimeCharPCond_129
/-- 要求属于maxIdealId。 -/
def PrimeCharPCond_166 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aevalEqInl p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)), t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
    aevalEqInl p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A ∈
      maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
/-- 要求PrimeCharPCond_166。 -/
def ArithSubmMatrixCond_13 : Prop := PrimeCharPCond_191 → PrimeCharPCond_196 → PrimeCharPCond_16 → PrimeCharPCond_166
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 由den推出den。 -/
theorem primeCharP_10 (hE : PrimeCharPCond_48) (hD : PrimeCharPCond_51) (hR : PrimeCharPCond_16)
    (hW : PrimeCharPCond_77)
    (hC : ArithSubmMatrixCond_20) (hT : ArithSubmMatrixCond_10) (hP : PrimeCharPCond_79) (h1 : PrimeCharPCond_84)
    (hRD : ArithSubmMatrixCond_6) (hRT : ArithSubmMatrixCond_13) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCond_16 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34
  exact ⟨posBd p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hEq34 b A
        hb hA hV⟩
/-- 由den推出该结论。 -/
theorem denNum
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCond_16 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolyWittVectorCond p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolyWittVectorCond_2 p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjectiveSubmDepCond p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), AvoidsCenters p K n) : BallEtaleSizedIteratesData :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 由hInv推出该结论。 -/
theorem denNum_5 : ArithSubmMatrixCond_20 := by
  intro hInv arithAllDegreesForm hIso p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittVector_30 p K n (β := β) den).coeff j ∈
      smDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (arithAllDegreesForm p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZImpl := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittVector_30 p K n (β := β) den) hD j hj).2
  exact hIso p K n (α ⊕ β) β (rel p K n den num) l (-wittVector_15 n (wittVector_30 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZImpl j hj
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M60250 -/
/- 处理正特征下消元的系数界。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section zifyAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}
/-- 改写后证明属于smDep。 -/
theorem depMembership_8 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 :=
  depIffSupp.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]
/-- 改写后证明属于smDep2。 -/
theorem depMembership_19 (ω : ι → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 :=
  depIffSupp2.2 fun a ha => by
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]
/-- 改写后证明属于smDep2。 -/
theorem depMembership_12 [Nontrivial K] (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K 1 (natBd p v) :=
  depIffSupp2.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [idlEqP, Finsupp.weight_single]
/-- 改写后证明属于smDep。 -/
theorem mvPolyMemDep {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (psIdl K dep)).coeff a ∈ smDep p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact depMembership_8 ω
  · exact zero_mem _
variable (p K dep) in
/-- 由P.coeff构造addSubgroupMvPoly_5。 -/
def addSubgroupMvPoly_5 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (psIdl K dep)) := {
  carrier := {P | ∀ a, P.coeff a ∈ smDep p dep K ω t}, add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (psIdl K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a) }
omit [Fact p.Prime] in
/-- 由定义得属于addSubgroupMvPoly_5。 -/
theorem depIffCoeff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (psIdl K dep)} :
    P ∈ addSubgroupMvPoly_5 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ smDep p dep K ω t := Iff.rfl
variable (p K dep) in
/-- 逐点定义mvPolyDep。 -/
def mvPolyDep (σ : Type) (ω : ι → ℝ) (c : ℝ) : WVD.MulSubgroups (MvPolynomial σ (psIdl K dep)) where
  F k := addSubgroupMvPoly_5 p K dep σ ω (c * k)
  one := depIffCoeff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using depMembership_8 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine depIffCoeff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mulDep (depIffCoeff.1 hP b.1) (depIffCoeff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h
variable (p) in
/-- 由smDep2构造depAux_82。 -/
def depAux_82 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WVD.MulSubgroups (psIdl R dep) where
  F k := (smDep2 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact depMembership_19 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mulDep3 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h
/-- 验证属于depAux_82。 -/
theorem depIff_3 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : psIdl R dep} :
    P ∈ (depAux_82 p R dep c).F k ↔ P ∈ smDep2 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _
end zifyAux
section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depGtAevalEq (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WVD.AnalyticAtH (mvPolyDep p K dep (inrE fun _ : κ => N) ω c) 0 m
        (aevalId p (fun _ : κ => N) (psIdl K dep) i) := by
  intro k _
  refine depIffCoeff.2 fun a => ?_
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolyMemDep (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (inrE fun _ : κ => N) (psIdl K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
/-- 整理多项式得WVD.AnalyticAtH。 -/
theorem depGtAevalEq_2 [Nontrivial K] (N m : ℕ) (i : κ) :
    WVD.AnalyticAtH (depAux_82 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (aevalId p (fun _ : κ => N) K i) := by
  intro k _
  rw [depIff_3]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have e : natBd (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [natBd]; push_cast; ring
    rw [← e]
    exact depMembership_12 _
  · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depWittVector {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WVD.AnalyticAtH (depAux_82 p R dep c) 0 m (WittVector.map (C : R →+* psIdl R dep) Z) := by
  intro k _
  rw [depIff_3, WittVector.map_coeff]
  simpa using depMembership_19 (p := p) (dep := dep) 1 (Z.coeff k)
end Universal
section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVectorGt_5 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    (hZImpl : ∀ k < m + 1, Z.coeff k ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WVD.AnalyticAtH (mvPolyDep p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* MvPolynomial σ (MatCoeffCarrier K (m + 1) ι)) Z) := by
  intro k hk
  refine depIffCoeff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hZImpl k (by omega)
  · exact zero_mem _
/-- 改写后证明属于submAux_57。 -/
theorem mvPolyMemSubm_3 {n : ℕ} (r : Pt p κ (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : psIdl (MatCoeffCarrier K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ smDep p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ smDep2 p (fun _ : κ => n) (MatCoeffCarrier K n ι) 1 w) :
    MvPolynomial.eval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submAux_57 p K n w r * smDep p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, depIffSupp2.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupp2.1 h2 a ha
  · show MvPolynomial.aeval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
/-- 用外延性验证系数恒等式。 -/
theorem coeffEqMvPoly_4 {m : ℕ} (r : Pt p κ (MatCoeffCarrier K (m + 1) ι)) (i : κ)
    (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i *
        WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : inrE fun _ : κ => m + 1) : psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : inrE fun _ : κ => m + 1)).symm
  rw [hZImpl]
  refine WVD.wittIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WVD.wittIffCoeff.2 hY]
end Evaluation
/-- 由整数约束推出PrimeCharPCond_77。 -/
theorem hjDep : PrimeCharPCond_77 := by
  intro p _ K _ _ n ι κ r i Z ω γ hZImpl j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (depGtAevalEq (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (wittVectorGt_5 m (inrE fun _ : κ => m + 1) ω γ Z hZImpl) j hj'
  have h2 := (depGtAevalEq_2 (p := p) (K := MatCoeffCarrier K (m + 1) ι) (m + 1) m i).mul
    (depWittVector (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeffEqMvPoly_4 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [depIff_3, e2] at h2
  have h1Core := depIffCoeff.1 h1
  rw [e1] at h1Core
  exact mvPolyMemSubm_3 r ω _ _ _ h1Core h2
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 整理多项式得idlEqP恒等式。 -/
private theorem depEq_67 {n : ℕ} {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring
/-- 清分母后证明depAux_2的上界。 -/
private theorem depLePow_2 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : ProjH fun _ : ι => n} {b : ℕ}
    (h : idlEqP p 1 a ≤ b) : depAux_2 p a ≤ p ^ (n - 1) * b := by
  rw [depEq_67] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (depAux_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depAux_2 p a : ℝ) ≤ (p : ℝ) ^ m * b)
/-- 改写后证明乘积恒等式。 -/
private theorem depEq_60 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depAux_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]
/-- 用外延性验证mvPolyWittVector恒等式。 -/
private theorem wittVectorEq_76 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    mvPolyWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (mvPolyWittVector p K z P) := by
  have h : mvPolyWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (mvPolyWittVector p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, mvPolyWittVector, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [mvPolyWittVector]
  exact RingHom.congr_fun h P
/-- 化简后证明WittVector.map恒等式。 -/
private theorem mapWittLift {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittVector_15 m D) = wittVector_15 m (WittVector.map f D) := by
  simp [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_212 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : rowAux m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3
end
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 整理多项式得系数恒等式。 -/
private theorem denWittVector (hE : PrimeCharPCond_48) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) * y =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((mvPolyAux_89 p K n den num (.inr l)).coeff j) =
      (φ ((wittVector_30 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))) *
        (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) *
          wittVector_15 n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S)
              (wittVector_30 p K n (β := β) den))) := by
    simp only [mvPolyAux_89, Sum.elim_inr, rel, map_mul, map_neg, map_sub, mapWittLift]
    rw [← hy]
    simp only [wittVector_30]
    ring
  have hEImpl := hE p S n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den))
  have hc : φ ((mvPolyAux_89 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeffEq_212 hEImpl _ hj, ← map_pow, mul_comm, WVD.wittEqCoeff,
      WittVector.map_coeff]
  all_goals rfl
end
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 用反证法证明isRelBind的包含关系。 -/
private theorem supportSubsetDep {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)} (hA : A ∈ smDep p _ K 1 b) :
    (isRelBind p _ K A).support ⊆ depAux_30 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold depAux_30
  rw [Set.Finite.mem_toFinset]
  show idlEqP p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNeA
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNeA
  have h1 := (depIffSupp.1 (depMem I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ idlEqP p (1 : α ⊕ β → ℝ) a := degNonneg (fun _ => by simp) a
  linarith
/-- 逐点验证属于depAux_30。 -/
private theorem denSubmDep_3 (hE : PrimeCharPCond_48) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : aevalEqInl p K n (β := β) den ≠ 0) (hA : A ∈ smDep p _ K 1 b)
    (hV : EvalCond p K n den num A) :
    ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (wittVector_30 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittVector_30 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hd0Aux⟩ : ∃ d0, φ ((wittVector_30 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hD0NeMapZero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hd0Aux, h, map_zero]))
  let X : Pt p (α ⊕ β) S := Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K)
  let TrdegOverCondition : WittVector p S := WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den)
  have hCoeffEq_19 : TrdegOverCondition.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hd0Aux
  have hU : IsUnit TrdegOverCondition := WittVector.isUnit_of_coeff_zero_ne_zero TrdegOverCondition (by rw [hCoeffEq_19]; exact hD0NeMapZero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S)
        (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, TrdegOverCondition * y l =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    show TrdegOverCondition * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hProdEqDerivation : mvPolyWittVector p K ((X + η) ∘ Sum.inl) den = TrdegOverCondition := by
    rw [hxl, wittVectorEq_76]
    all_goals rfl
  have hDerivationEqAeval : ∀ l, mvPolyWittVector p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, wittVectorEq_76]
  have hvan : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hProdEqDerivation, hCoeffEq_19]; exact hD0NeMapZero) fun l => by
    rw [hProdEqDerivation, hDerivationEqAeval, ← hy l]
    simp [η]
  have hWittVector_11 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := sfE (p := p) φ (aevalId p (fun _ : α ⊕ β => n) K) Q
    rwa [depEqQ] at h
  have hDenEq_5 : ∀ I : ProjH fun _ : α ⊕ β => n, φ (ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ depAux_2 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [sfE, ← depEq_60 (d0 ^ n) η I]
    congr 1
    refine evalId5L fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [mvPolyAux_89, Pt.map, η]
    · rw [show (Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((mvPolyAux_89 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        denWittVector den num hE φ l (y l) (hy l) i.2, WVD.wittEqCoeff, hd0Aux]
      all_goals rfl
  have hP : ∀ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, depAux_2 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold depAux_30 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact depLePow_2 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hDenEq_5 I, hWittVector_11 (D p K I A), hd0Aux]
        have e : n * (p ^ (n - 1) * b - depAux_2 p I) + n * depAux_2 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (depAux_2 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, eval10 X η A (supportSubsetDep hA)]
    _ = 0 := by rw [hvan, mul_zero]
end
end Arithmetic.submoduleMatrix.ConstSaturation
/-- 由hE推出该结论。 -/
theorem Arithmetic.submoduleMatrix.ConstSaturation.arithSubmMatrix_12 : Arithmetic.submoduleMatrix.ConstSaturation.ArithSubmMatrixCond_10 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β)))).injective p
  exact Arithmetic.submoduleMatrix.ConstSaturation.denSubmDep_3 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β))
        (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
end
end
end

/- P.M37712 -/
/- 处理正特征下消元的系数界。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}
omit [Fact p.Prime] in
/-- 整理多项式得idlEqP恒等式。 -/
theorem powEq_39 {ι : Type} (I : ProjH fun _ : ι => n) :
    idlEqP p 1 I = depAux_2 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.sum, natBd, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring
/-- 改写后证明ev为零。 -/
theorem denEqZero (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : ProjH fun _ : α ⊕ β => n}
    {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (mvPolyAux_89 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hvAux ?_
  rw [ha]
  simp [mvPolyAux_89, Finsupp.mem_support_iff.1 hvAux]
omit [Fact p.Prime] in
/-- 改写后证明pull恒等式。 -/
theorem renameEq_18 (N : MatCoeffCarrier K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : inrE fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : MatCoeffCarrier K n α →ₐ[K] MatCoeffCarrier K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, depEqCoeff]
  erw [rename_X]
  simp [aevalId, v.2]
  rfl
/-- 用反证法证明pull为零。 -/
theorem pullEqZero [Fintype α] [Fintype β] (N : MatCoeffCarrier K n α) {J : ProjH fun _ : α ⊕ β => n}
    {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ smDep p _ K ω 0 := by
    rw [renameEq_18]
    refine depIffSupp.2 fun b hb => ?_
    have transcendentalAlgebraMap_9 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [transcendentalAlgebraMap_9 u hu, zero_mul, smul_zero]).le
  have h1 := depMem J h0
  have hpos : 0 < idlEqP p ω J := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (valPos16 u).le))
      ⟨v, hvAux, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux)) (by simpa [ω] using valPos16 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hNeA
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hNeA
  have := (depIffSupp.1 h1) a ha
  have := degNonneg (p := p) hω a
  linarith
/-- 改写后证明两项为零。 -/
theorem valueEqZero_619 {ι : Type} {dep : ι → ℕ} {I : ProjH dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [pderiv2, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)
/-- 化简后证明posBd恒等式。 -/
theorem denEq_4 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)) :
    posBd p K n den num t A = ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depAux_2 p I)) *
        ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) := by
  simp [posBd, LinearMap.sum_apply, mul_assoc]
/-- 化简后证明属于depAux_20。 -/
theorem iffMemFilterMemToFinset {ι : Type} [Finite ι] {t : ℝ} {I : ProjH fun _ : ι => n} :
    I ∈ depAux_20 p (fun _ : ι => n) t ↔ idlEqP p 1 I < t := by
  simp only [depAux_20, depAux_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
end
/-- 分情形证明PrimeCharPCond_79。 -/
theorem denNum_6 : PrimeCharPCond_79 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [denEq_4, denEq_4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hvAux, a, ha⟩ := hI
    rw [denEqZero den num hvAux ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [mulEqHasAntidiagonal, Finset.sum_eq_single (0, I)]
    · rw [depEqOne]
      rfl
    · intro q hq hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hq1Aux : q.1 ≠ 0 := by
        intro h
        apply hNeA
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hvAux⟩ := Finsupp.support_nonempty_iff.2 hq1Aux
      have hSupportEqBy_2 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hvAux ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hSupportEqBy_2 a)
      · rw [pullEqZero N hvAux h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring
/-- 整理多项式得PrimeCharPCond_84。 -/
theorem denNum_3 : PrimeCharPCond_84 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [denEq_4, Finset.sum_eq_single 0]
  · rw [depEqOne]
    simp only [Module.End.one_apply, depAux_2, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, aevalEqInl, wittVector_30]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [valueEqZero_619 hI, zero_mul]
  · intro h
    exact absurd (iffMemFilterMemToFinset.2 (by simp [idlEqP]; exact_mod_cast ht)) h
section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep_9 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : MatCoeffCarrier K n ι}
    (h : Q ∈ smDep p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p _ K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 用反证法证明属于smDep。 -/
theorem depMembership_15 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [idlEqP] using hγ
/-- 逐点定义toAddSubgroupCastZero。 -/
def toAddSubgroupCastZero {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact depMembership_15 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 用归纳法证明属于smDep。 -/
theorem monomialMemDep_4 {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ smDep p _ K τ (a * natBd p v))
    (I : ProjH fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ smDep p _ K τ (a * idlEqP p 1 I) := by
  classical
  have key : ∀ s : Finset (inrE fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      smDep p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * natBd p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_15 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep (powDep (hz v) _) ih
  have e : a * idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _
/-- 由整数约束推出属于smDep。 -/
theorem denMemAdd [CharP K p] {α β : Type} (hID : PrimeCharPCond_51)
    (hRD : PrimeCharPCond_16)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : inrE fun _ : α ⊕ β => n) :
    (mvPolyAux_89 p K n den num v.1.1).coeff v.1.2 ∈ smDep p _ K τ (t₀ * (n * c + 1) * natBd p v) := by
  have hvAux : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [mvPolyAux_89]
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WVD.AnalyticAtH (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WVD.AnalyticAtH (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittVector_15 n (wittVector_30 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (wittVector_30 p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ smDep p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WVD.AnalyticAtH.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * natBd p v := by
    simp only [u, natBd]
    push_cast
    ring
  change (rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb
end degree
/-- 由多项式不等式推出该结论。 -/
theorem denNum_4 : ArithSubmMatrixCond_6 := by
  intro hID hRD p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [denEq_4]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := iffMemFilterMemToFinset.1 hI
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := depAux_2 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hq0Aux : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have hLamEq_4 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [powEq_39, hq, mul_div_assoc]
  have hBlockTriangularEqBy : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [hLamEq_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hq0Aux.le).le
  have hden0Core := powDep (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have hDenEq_5 := monomialMemDep_4 (mvPolyAux_89 p K n den num) (t₀ * (n * c + 1))
    (denMemAdd hID hRD den num hden hnum h0 hτ) I
  refine qMemDep_9 (mulDep (depMem I hA) (mulDep hden0Core hDenEq_5)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hBlockTriangularEqBy, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * realAux_31 - (n * t₀ * c) * hLamEq_4
  rw [he]
  have h1 : t₀ * idlEqP p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degNonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith
section maxIdealId
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 用反证法证明属于smDep2。 -/
theorem depMembership_22 {ι : Type} {ω : ι → ℝ} : (1 : MatCoeffCarrier K n ι) ∈ smDep2 p _ K ω 0 := by
  classical
  refine depIffSupp2.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [idlEqP]
/-- 由2推出乘积的上界。 -/
theorem depBound_7 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    smDep p (fun _ : ι => n) K ω a * smDep p _ K ω a' ≤ smDep p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mulDep hx hy
/-- 化简后证明乘积的上界。 -/
theorem mulLeAdd_10 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (w w' : ℝ) :
    submAux_57 p K n w r * submAux_57 p K n w' r ≤ submAux_57 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mulDep3 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩
/-- 改写后证明属于submAux_57。 -/
theorem mulMemAdd_19 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ submAux_57 p K n w r * smDep p _ K 1 (a * w))
    (hy : y ∈ submAux_57 p K n w' r * smDep p _ K 1 (a * w')) :
    x * y ∈ submAux_57 p K n (w + w') r * smDep p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (mulLeAdd_10 r w w') (depBound_7 _ _) h
/-- 改写后证明属于submAux_57。 -/
theorem mulMembership_40 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) :
    (1 : MatCoeffCarrier K n ι) ∈ submAux_57 p K n 0 r * smDep p _ K 1 (a * 0) := by
  rw [← mul_one (1 : MatCoeffCarrier K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, depMembership_22, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (depMembership_15 le_rfl)
/-- 用归纳法证明属于submAux_57。 -/
theorem monomialMemMul {ι κ σ : Type} (r : Pt p κ (MatCoeffCarrier K n ι))
    (z : Pt p σ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ submAux_57 p K n (natBd p v) r * smDep p _ K 1
        (a * natBd p v))
    (I : ProjH fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submAux_57 p K n (idlEqP p 1 I) r * smDep p _ K 1 (a * idlEqP p 1 I) := by
  classical
  have hpowA : ∀ (v : inrE fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      submAux_57 p K n (k * natBd p v) r * smDep p _ K 1 (a * (k * natBd p v)) := by
    intro v k
    induction k with
    | zero => simpa using mulMembership_40 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mulMemAdd_19 r a ih (hz v)
  have key : ∀ s : Finset (inrE fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submAux_57 p K n (∑ v ∈ s, (I v : ℝ) * natBd p v) r * smDep p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * natBd p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mulMembership_40 r a
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulMemAdd_19 r a (hpowA v (I v)) ih
  have e : idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * natBd p v := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _
/-- 改写后证明depAux_2的上界。 -/
theorem powBoundAux_511 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : MatCoeffCarrier K n ι} (hn : 0 < n)
    {I : ProjH fun _ : κ => n} {x : ℕ} (hI : idlEqP p 1 I ≤ x)
    (hQ : Q ∈ smDep p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    depAux_2 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - depAux_2 p I)) ∈ smDep p _ K τ (n * a * (x - idlEqP p 1 I)) := by
  set L := depAux_2 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0Aux : 0 < q := by positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have hLamEq_4 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [powEq_39, hq, mul_div_assoc]
  have hOneLeLog : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [hLamEq_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hq0Aux
  refine ⟨hOneLeLog, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hOneLeLog, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * realAux_31 - (n * a) * hLamEq_4
  have h := powDep hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h
end maxIdealId
/-- 用外延性验证该结论。 -/
theorem denNum_7 : ArithSubmMatrixCond_13 := by
  intro evalEval14 subfieldInvFun hRD p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34 b A htbAux hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htbAux
  have hR1 := hRD p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have hden0Core := (hR1 0 hn).1
  set f : ProjH (fun _ : α ⊕ β => n) → MatCoeffCarrier K n (α ⊕ β) := fun I => D p K I A *
    ((wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depAux_2 p I)) *
      ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) with hf
  have hlowAux : aevalEqInl p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A =
      ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t, f I := by
    rw [denEq_4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (powBoundAux_511 hn (iffMemFilterMemToFinset.1 hI).le hden0Core).1
    have hLbCore : depAux_2 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ htbAux)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - depAux_2 p I) =
        n * (p ^ (n - 1) * b - depAux_2 p I) := by
      zify [htbAux, hL, hLbCore]
      ring
    simp only [hf, aevalEqInl, wittVector_30]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (depAux_30 p (fun _ : α ⊕ β => n) b)
    (fun I => idlEqP p 1 I < t) f
  have hRangeEq_5 : (depAux_30 p (fun _ : α ⊕ β => n) b).filter (fun I => idlEqP p 1 I < t) =
      depAux_20 p _ t := by
    ext I
    simp only [depAux_20, depAux_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have hSumEqDen : ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, f I = 0 :=
      evalEval14 p K n α β den num b A hn hEq34 hA hV
  rw [hRangeEq_5, hSumEqDen] at hsplit
  rw [hlowAux, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have hIntegrableGt_2 : idlEqP p 1 I ≤ b := by
    have := hI.1
    simp only [depAux_30, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hCardBound_14 : (t : ℝ) ≤ idlEqP p 1 I := not_lt.1 hI.2
  have hd0Aux : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hm := monomialMemMul (rel p K n den num) (mvPolyAux_89 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [mvPolyAux_89]
      · have := subfieldInvFun p K n α β den num c hden hnum l v.1.2 v.2
        simpa [natBd, mul_assoc] using this) I
  have hRelEq_5 : submAux_57 p K n (idlEqP p 1 I) (rel p K n den num) ≤
      maxIdealId p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨depIffSupp3.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ hCardBound_14,
      depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ hIntegrableGt_2⟩
  have hpowA := (powBoundAux_511 hn hIntegrableGt_2 hden0Core).2
  have hy := mulDep (depMem I hA) hpowA
  have hx := Submodule.mul_mem_mul (mul_le_mul' hRelEq_5 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * idlEqP p 1 I + ((b : ℝ) - idlEqP p 1 I + n * (1 * c) * (b - idlEqP p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * idlEqP p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (mvPolyAux_89 p K n den num) (monomial I 1) * (D p K I A *
      (wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depAux_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((depBound_7 _ _).trans fun Q hQ => qMemDep_9 hQ hle) hx
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M46103 -/
/- 处理正特征下消元的系数界。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section Inverse
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_43 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (D : WittVector p S) :
    WittVector.map f (wittVector_15 n D) = wittVector_15 n (WittVector.map f D) := by
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
      WittVector.map_teichmuller,
    WittVector.map_coeff]
/-- 化简后证明WittVector.truncate恒等式。 -/
theorem wittVectorEq_105 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ)
    {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittVector_15 n D) = WittVector.truncate m (wittVector_15 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := DepVec.wittIffCoeff.1 h 0 hm
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]
end Inverse
section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 取elimInrDep_3为(p : ℤ) ^ v.1.2。 -/
def elimInrDep_3 {ι : Type} (dep : ι → ℕ) (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2
/-- 逐点定义depAux_74。 -/
def depAux_74 {ι : Type} (dep : ι → ℕ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (elimInrDep_3 p dep)
      (1 : psIdl K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb
/-- 由定义得属于depAux_74。 -/
theorem depIffIsWeightedHomogeneous {ι : Type} (dep : ι → ℕ) {P : psIdl K dep} {γ : ℤ} :
    P ∈ (depAux_74 p K dep).F γ ↔ IsWeightedHomogeneous (elimInrDep_3 p dep) P γ := Iff.rfl
/-- 由smul_mem推出属于depAux_74。 -/
theorem depMembership_32 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : psIdl K dep}
    (h : P ∈ (depAux_74 p K dep).F γ) : c • P ∈ (depAux_74 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ) c h
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqDep_2 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (elimInrDep_3 p dep) a = (depAux_2 p a : ℤ) := by
  rw [depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [elimInrDep_3]
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem depAevalEq {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WVD.AnalyticAtH (depAux_74 p K dep) 1 m (aevalId p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepVec.aevalIdL h, one_mul]
    exact (depIffIsWeightedHomogeneous p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aevalId p dep K l).coeff j = 0 := by simp [aevalId, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _
end Grading
section ConeClosedBallCond
variable {S : Type} [CommRing S]
/-- 用归纳法证明属于Φ.F。 -/
theorem powMemMul_2 (Φ : WVD.MulSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h
/-- 用归纳法证明属于Φ.F。 -/
theorem prodMemSum (Φ : WVD.MulSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (powMemMul_2 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
end ConeClosedBallCond
section MvPolyAlgebraicIndependent
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 整理多项式得属于Φ.F。 -/
theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : WVD.MulSubgroups S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * depAux_2 p a) := by
  have hprodA := prodMemSum Φ a.support (fun v : inrE dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (depAux_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : inrE dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprodA
/-- 改写后证明乘积恒等式。 -/
theorem depEq_32 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depAux_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]
variable {n : ℕ}
/-- 整理多项式得idlEqP恒等式。 -/
theorem sum14 {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring
/-- 清分母后证明depAux_2的上界。 -/
theorem depLePow_9 {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {k : ℕ}
    (h : idlEqP p 1 a ≤ k) :
    depAux_2 p a ≤ p ^ (n - 1) * k := by
  rw [sum14] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (depAux_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depAux_2 p a : ℝ) ≤ (p : ℝ) ^ m * k)
/-- 改写后证明属于smDep2。 -/
theorem pMemSubmDep_7 {ι : Type} {P : MatCoeffCarrier K n ι} {W : ℕ}
    (hP : P ∈ (depAux_74 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ smDep2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (elimInrDep_3 p _) a = (W : ℤ) :=
      (depIffIsWeightedHomogeneous p K _).1 hP (mem_support_iff.1 ha)
  rw [finsuppEqDep_2] at hw
  have hW : depAux_2 p a = W := by exact_mod_cast hw
  show idlEqP p 1 a = _
  rw [sum14, hW]
/-- 清分母后证明幂恒等式。 -/
theorem powEqMul_30 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring
end MvPolyAlgebraicIndependent
section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
/-- 整理多项式得属于depAux_74。 -/
theorem supportCoeffMemDep {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n)
    (hR : R ∈ smDep p _ K 1 k) :
    supportCoeff_11 p K n k R ∈ (depAux_74 p K (fun _ : Option ζ => n)).F
        ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aevalId p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)).coeff j ∈
        (depAux_74 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((depAevalEq p K (fun _ : Option ζ => n) (some w) j).mul
      (wittVector_55 n (depAevalEq p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aevalId p (fun _ : Option ζ => n) K none).coeff 0 ∈
      (depAux_74 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using depAevalEq p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => depMembership_32 p K _ _ ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have hm := depMemFinsupp p K (depAux_74 p K (fun _ : Option ζ => n))
    (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n
        (aevalId p (fun _ : Option ζ => n) K none)) hz a
  have h := (depAux_74 p K (fun _ : Option ζ => n)).mul
      (powMemMul_2 _ h0 (n * (p ^ (n - 1) * k - depAux_2 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - depAux_2 p a) : ℕ) : ℤ) * 1 + (n : ℤ) *
      (depAux_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h
/-- 整理多项式得ev恒等式。 -/
theorem supportCoeffEqCoeff_6 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (supportCoeff_11 p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map
      (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (aevalId p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    wittVecE2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Aux : ev K _ x ((aevalId p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := DepVec.wittIffCoeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n
      (Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n
          (aevalId p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, wittVectorEq_43, map_mul, hu, wittVectorEq_105 hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittVector_15 n (x none) = y w * (x none * wittVector_15 n (x none)) by
        ring, map_mul,
      wittVectorEq_33, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : ProjH fun _ : ζ => n,
      ev K _ x (ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * depAux_2 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [sfE, evalId5L (z := Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
        (fun w => aevalId p (fun _ : Option ζ => n) K
      (some w) * wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      depEq_32, ← pow_mul]
  rw [supportCoeff_11, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - depAux_2 p a) + n * depAux_2 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0Aux, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]
/-- 改写后证明supportCoeff_11非零。 -/
theorem supportCoeffNeZero {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k)
    (h0 : R ≠ 0) :
    supportCoeff_11 p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatCoeffCarrier K n ζ)) :=
    ((algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ))).comp (algebraMap K (MatCoeffCarrier K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatCoeffCarrier K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatCoeffCarrier K n ζ))).injective p
  let φ : MatCoeffCarrier K n ζ →ₐ[K] FractionRing (MatCoeffCarrier K n ζ) :=
    { algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) with commutes' := fun _ => rfl }
  have h := supportCoeffEqCoeff_6 p K n k R hn hR (FractionRing (MatCoeffCarrier K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)))
    (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← sfE, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) R =
      algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')
end Clear
/-- 由AvoidsCenters推出AvoidsCenters。 -/
theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters p K n := by
  intro p _ K _ _ n
  unfold Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters
  intro ζ _ k R hn hR
  refine ⟨supportCoeff_11 p K n k R, ?_, supportCoeffNeZero p K n k R hn hR, ?_⟩
  · have h := pMemSubmDep_7 p K (supportCoeffMemDep p K n k R hn hR)
    rwa [powEqMul_30 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact supportCoeffEqCoeff_6 p K n k R hn hR S x y hxy
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M59981 -/
/- 处理正特征下消元的系数界。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open WVD Arithmetic.submoduleMatrix.Core
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 用外延性验证系数恒等式。 -/
theorem coeffEq_145 {n : ℕ} (a x : WittVector p S) (hx : ToSum.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this
/-- 用归纳法证明ToSum.Z。 -/
theorem absurdNotLtZero_4 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    ToSum.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact ToSum.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE
/-- 整理多项式得乘积恒等式。 -/
private theorem inverseGeometricSeries (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittVector_15 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittVector_15
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE
end Arithmetic.submoduleMatrix.ConstSaturation
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 改写后证明PrimeCharPCond_48。 -/
theorem Arithmetic.submoduleMatrix.ConstSaturation.arithSubmMatrix_11 : Arithmetic.submoduleMatrix.ConstSaturation.PrimeCharPCond_48 := by
  intro p _ S _ _ n D j hj
  rw [inverseGeometricSeries, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeffEq_145 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WVD.ToSum.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (absurdNotLtZero_4 hE n)
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 逐点定义submDepToAddSubgroup_2。 -/
def submDepToAddSubgroup_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVector_93 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)
/-- 由整数约束推出PrimeCharPCond_51。 -/
theorem castPosOut_2 : PrimeCharPCond_51 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have valRingAux_116 : WVD.AnalyticAtH (submDepToAddSubgroup_2 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ smDep p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := wittVector_93 n valRingAux_116
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittVector_15 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.exAlgClos j (by omega)
    change (-wittVector_15 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)
/-- 由hP推出smDep的上界。 -/
theorem depBound_5 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K ω γ ≤ smDep p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact depIffSupp.2 fun a ha => (depIffSupp.1 hP a ha).trans h
/-- 用反证法证明属于smDep。 -/
theorem depMemSubmDep_3 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [idlEqP]
/-- 逐点定义submDepToAddSubgroup。 -/
def submDepToAddSubgroup {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact depMemSubmDep_3 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 由hxy推出Monotone。 -/
theorem monotoneAux_22 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (submDepToAddSubgroup p K n τ u).F := by
  intro x y hxy P hP
  exact depBound_5 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP
/-- 改写后证明属于submDepToAddSubgroup。 -/
theorem algebraMapMembership_13 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (MatCoeffCarrier K n ι) r ∈ (submDepToAddSubgroup p K n τ u).F 0 := by
  show algebraMap K (MatCoeffCarrier K n ι) r ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact depMemSubmDep_3 p K τ r
/-- 整理多项式得WVD.AnalyticAtH。 -/
theorem aevalEqGt_2 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WVD.AnalyticAtH (submDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (aevalId p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (aevalId p (fun _ : ι => n) K l).coeff j ∈
    smDep p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (aevalId p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) by simp [aevalId, hjn]; rfl]
  refine depIffSupp.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : inrE fun _ : ι => n => τ v.1.1 * natBd p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem evalWittVector_7 {σ S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WVD.AnalyticAtH Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((WVD.AnalyticAtH.coeffEqSupp hK (P.coeff a)).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
end
/-- 由整数约束推出PrimeCharPCond_16。 -/
theorem systemAux : PrimeCharPCond_16 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := monotoneAux_22 p K n (ι := α ⊕ β) τ hu
  have hK := algebraMapMembership_13 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WVD.AnalyticAtH (submDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aevalId p (fun _ : α ⊕ β => n) K l) :=
    fun l => aevalEqGt_2 p K n (fun l => (hτ l).2) l hj
  have hD : WVD.AnalyticAtH (submDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittVector_30 p K n (β := β) den) :=
    evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WVD.AnalyticAtH (submDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (wittVector_30 p K n (β := β) den).coeff j ∈
        smDep p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WVD.AnalyticAtH (submDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WVD.AnalyticAtH _ _ j (mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) den *
        aevalId p (fun _ : α ⊕ β => n) K (.inr l) -
        mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WVD.AnalyticAtH.add ((hD.mul (huni (.inr l))).ofeqA (by ring)) ((hW l).exAlgClos.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M08586 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module
/-- 要求对数非负。 -/
def NumberFieldLogCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧
  (∀ B B' : ℕ, B ≤ B' → sizeMvPoly B F ≤ sizeMvPoly B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ sizeMvPoly B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤ sizeMvPoly B F) ∧
  ∀ B c : ℕ, c * sizeMvPoly B F ≤ sizeMvPoly (c * B) F
end Arithmetic.AllDegreesForm
end
end

/- P.M16670 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明logRootDiscriminant非负。 -/
theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith
/-- 由线性关系推出NumberFieldLogCond。 -/
theorem valueNonnegUnfold_2 : NumberFieldLogCond := by
  intro F _ _
  have h1 := oneLeLog_9 F
  have h0 := valueNonneg_11 F
  unfold sizeMvPoly
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr
end Arithmetic.AllDegreesForm
end

/- P.M15677 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} {m : ℕ}
section HermiteH
/-- 化简后证明HermiteH。 -/
private lemma hermiteCondGtAdd {ι S : Type} [CommRing S] (w : ℕ) :
    HermiteH p m w (0 : psIdl S fun _ : ι => m + 1) := by
  intro a ha; simp at ha
/-- 由ha推出HermiteH。 -/
private lemma hermiteCond {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) : HermiteH p m w' P :=
  fun a ha => h.trans (hP a ha)
/-- 由ha推出HermiteH。 -/
private lemma memUnionSupportAdd {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 改写后证明HermiteH。 -/
private lemma supportNeg {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : HermiteH p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha
/-- 改写后证明HermiteH。 -/
private lemma subEqAddNegSupportNeg {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact memUnionSupportAdd hP (supportNeg hQ)
/-- 改写后证明HermiteH。 -/
private lemma memAddSupportMul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 化简后证明HermiteH。 -/
private lemma zeroLe_2 {ι S : Type} [CommRing S] {w : ℕ} (P : psIdl S fun _ : ι => m + 1)
    {Q : psIdl S fun _ : ι => m + 1} (hQ : HermiteH p m w Q) : HermiteH p m w (P * Q) := by
  simpa using memAddSupportMul (w := 0) (fun a _ => Nat.zero_le _) hQ
/-- 由sum_induction推出HermiteH。 -/
private lemma sumMembership_6 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m w (f k)) :
    HermiteH p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (HermiteH p m w) (fun _ _ => memUnionSupportAdd) (hermiteCondGtAdd w) h
/-- 用归纳法证明HermiteH。 -/
private lemma succPowSucc_9 {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (k : ℕ) : HermiteH p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact memAddSupportMul ih hP
/-- 用归纳法证明HermiteH。 -/
private lemma sumMemProd_3 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m (w k) (f k)) :
    HermiteH p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact memAddSupportMul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
/-- 改写后证明和式恒等式。 -/
private lemma finsuppEqInl {ι : Type} (a : inrE (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a =
      ∑ v ∈ a.support, a v * depAux_2 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl
/-- 由整数约束推出depAux_2为正。 -/
private lemma valuePos_35 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < depAux_2 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
/-- 改写后证明HermiteH。 -/
private lemma addGt_23 {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [finsuppEqInl]
/-- 改写后证明HermiteH。 -/
private lemma memSupportIffConstantCoeffEq [Fact p.Prime] {ι S : Type} [CommRing S] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hvAux
  rw [finsuppEqInl]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hvAux (valuePos_35 v.2).ne')
/-- 改写后证明HermiteH。 -/
private lemma aevalXSumMembership {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) : HermiteH p m (depAux_2 p m v.1.2) (degNeEval p m J (X v)) := by
  rw [degNeEval, aeval_X]
  exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (addGt_23 (S := S) ⟨(k, v.1.2), v.2⟩)
/-- 由整数约束推出HermiteH。 -/
private lemma evalAux_15 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* psIdl S fun _ : ι => m + 1) (g : inrE (fun _ : κ₁ => m + 1) → psIdl S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : psIdl A fun _ : κ₁ => m + 1} (hP : HermiteH p m w P) : HermiteH p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sumMembership_6 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine zeroLe_2 _ ?_
  have hDistBound_9 := hP d hd
  have hd0Aux : d ≠ 0 := by rintro rfl; simp at hDistBound_9; omega
  obtain ⟨v0, hv0Aux⟩ := Finsupp.support_nonempty_iff.mpr hd0Aux
  rw [Finsupp.prod]
  refine hermiteCond ?_ (sumMemProd_3 d.support (fun v => d v * (depAux_2 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => succPowSucc_9 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv0Aux)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hv0Aux)
  rw [finsuppEqInl] at hDistBound_9
  simp only [mul_add, Finset.sum_add_distrib]
  omega
end HermiteH
section Witt
variable [Fact p.Prime]
/-- 用外延性验证和式恒等式。 -/
private lemma wittVectorEq_70 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)
/-- 化简后证明系数恒等式。 -/
private lemma coeffEq_105 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this
/-- 改写后证明系数恒等式。 -/
private lemma coeffEq_109 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeffEq_105
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    wittVectorEq_70 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]
omit [Fact p.Prime] in
/-- 由整数约束推出系数恒等式。 -/
private lemma aevalIdEqZero {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [aevalId, WittVector.coeff_mk, show j ≤ m by omega]
/-- 改写后证明系数恒等式。 -/
private lemma powerSeriesEq {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl
end Witt
section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
omit [Fact p.Prime] in
/-- 用反证法证明constantCoeff为零。 -/
private lemma constantCoeffEqZero {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega
/-- 逐点验证HermiteH。 -/
private lemma coeffAux_18 (pAux : PrimeCharPCond_4) {κ : Type} (s : ℕ)
    (a b : WittVector p (psIdl Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := pAux p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* psIdl Ω fun _ : Fin 2 => m + 1)
      ((0 : Pt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * aevalId p (fun _ : Fin 2 => m + 1) Ω k) =
      aevalId p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) (aevalId p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : Pt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        degNeEval p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : HermiteH p m (depAux_2 p m j + 1)
      ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 + aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [degNeEval]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : inrE (fun _ : Fin 2 => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := evalAux_15 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (psIdl Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (aevalId p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply wittVectorEq_70
    intro i hi
    rw [WittVector.map_coeff, aevalIdEqZero k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 +
      aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeffEq_105
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring
omit [CharP Ω p] in
/-- 逐点验证系数恒等式。 -/
private lemma powerSeriesEq_8 {ι κ : Type} (x : Pt p ι Ω)
    (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [powerSeriesEq, powerSeriesEq, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]
omit [CharP Ω p] in
/-- 由整数约束推出系数恒等式。 -/
private lemma constantCoeffEqCoeff_3 {ι κ : Type} [Fintype κ] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : CharZeroIntermediateFieldCond_2 p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : HermiteH p m (depAux_2 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeffEqZero (by omega) h0
  have e1 := constantCoeffEqZero (valuePos_35 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (aevalXSumMembership (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0
/-- 改写后证明所需的M存在。 -/
private lemma idealOfVarsEq {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvAux
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hvAux i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this
end Newton
section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
/-- 由整数约束推出所需的x'存在。 -/
private lemma evalBoundAux_10 (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0)
    (hJA : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCond_2 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := pAux p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlinAux : degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [degNeEval]
    refine (aeval_X _ _).trans ?_
    simp [hJA i hi, zero_pow hp0]
  rw [hlinAux, sub_zero, coeffEq_109] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]
/-- 分情形证明所需的x''存在。 -/
private lemma xLeEval (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hLogLePow_14 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (hx' : CharZeroIntermediateFieldCond_2 p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : Pt p ι (psIdl Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCond_2 p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (psIdl Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hBallEq_2
  have hEImpl : ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) ((E i).coeff j) := hE
  set c : inrE (fun _ : ι => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hCNotMemAdjoin : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (c v) := by
    intro v
    have hvAux : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact hermiteCondGtAdd _
    · exact supportNeg (hEImpl _ h _ (by omega))
  have hMatrixNeHA : ∀ k j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hCNotMemAdjoin _
  set σ : (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* psIdl Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hMulEqSubMem : ∀ {w : ℕ} (_ : 0 < w) {P : psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      HermiteH p m w P → HermiteH p m (w + s) (σ P) :=
    fun hw _ hP => evalAux_15 (RingHom.id _) c s hCNotMemAdjoin hw hP
  have bijOnAux_6 : ∀ y : WittVector p (psIdl Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hAddGt_3 : ∀ (K : ι → ι → psIdl Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (degNeEval p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [degNeEval]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → psIdl Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set algebraicNumbers_3 : ι → MvPolynomial ι (WittVector p (psIdl Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hRStrictBound
  obtain ⟨h3, hY⟩ := pAux p m (psIdl Ω fun _ : κ => m + 1) ι ι x' J'
  set powBdA2 : Pt p ι (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      aevalId p (fun _ : ι => m + 1) (psIdl Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → psIdl Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0 * J' l k with hG
  have hY' : CharZeroIntermediateFieldCond_2 p m (fun i => eval x' (algebraicNumbers_3 i)) G
      (fun i => eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := hY powBdA2 h3 ι algebraicNumbers_3
  have hx0 := constantCoeffEqCoeff_3 hx'
  refine ⟨fun l => WittVector.map σ (powBdA2 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        HermiteH p m (depAux_2 p m j + s) ((WittVector.map σ (powBdA2 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (powBdA2 l) - x' l).coeff j =
          σ ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) +
            σ (degNeEval p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      rw [e1, hAddGt_3]
      refine memUnionSupportAdd (hermiteCond (by omega) (hMulEqSubMem (by omega) h)) ?_
      exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (hMatrixNeHA _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hCardEqMulLeMul_2 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.map σ (powBdA2 l) - WittVector.map C (x l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : HermiteH p m (depAux_2 p m j) (degNeEval p m J (X ⟨(l, j), hj2⟩)) := aevalXSumMembership J _
      simpa using memUnionSupportAdd (hermiteCond (by omega) h) h'
    have hsum := coeffAux_18 pAux 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (powBdA2 l) - x' l) ha (fun j hj => hermiteCond (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (powBdA2 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l) := by ring
    have h : HermiteH p m (depAux_2 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have e3A : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (powBdA2 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (powBdA2 l) - x' l).coeff j := by ring
    rw [e3A]
    exact memUnionSupportAdd (memUnionSupportAdd (by simpa using hsum) h) (hermiteCond (by omega) (hδ l j hj))
  ·
    intro i hi
    have hring : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* psIdl Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hvalAux : eval₂ (WittVector.map C) (fun l => WittVector.map σ (powBdA2 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := by
      rw [eval₂_comp_left, hRStrictBound]
      simp only
      rw [eval₂_map, hring]
      rfl
    set Y := eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i) with hAlgebraMapEqAeval
    have hEi : eval x' (algebraicNumbers_3 i) = E i := by simp only [hRStrictBound, hBallEq_2]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hRStrictBound]
        rw [pderiv_map]
        exact powerSeriesEq_8 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hLogLePow_14 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((Y - WittVector.map C (eval x' (algebraicNumbers_3 i))).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEi] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) +
            σ (degNeEval p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      have hMvPolyEqZero : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hOneBound_24 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkT : k ∈ T
          · simp [hkT, hc]
          · simp [hkT, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hOneBound_31 : HermiteH p m (depAux_2 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sumMembership_6 _ _ fun k _ => ?_
        have hn : HermiteH p m 1 (G i k - C (constantCoeff (G i k))) := memSupportIffConstantCoeffEq (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hpowA : HermiteH p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact zeroLe_2 _ hn
        exact hermiteCond (by omega) (memAddSupportMul hpowA (hMatrixNeHA k j hj1))
      have e3A : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hOneBound_24, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hMvPolyEqZero, add_mul]
      rw [e1, hAddGt_3, e3A]
      have hQ := hermiteCond
        (show depAux_2 p m j + (s + 1) ≤ depAux_2 p m j + 1 + s by omega) (hMulEqSubMem (by omega) h)
      convert memUnionSupportAdd hQ hOneBound_31 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hdA : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := subEqAddNegSupportNeg (hermiteCond (by omega) (hd j (by omega))) (hEImpl i hi j hj)
      simpa using this
    have hcar := coeffAux_18 pAux s (E i) (WittVector.map σ Y - E i) (hEImpl i hi) hdA j hj
    rw [hvalAux]
    have e5 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [e5]
    convert memUnionSupportAdd (hermiteCond (by omega) hcar) (hd j hj1) using 1
    ring
end Step
/-- 用归纳法证明ArithCond_51。 -/
theorem aevalCoeff_2 : ArithCond_51 := by
  intro pAux p _ m t Ω ι κ _ _ _ _ T ρ x J hz hEt hJA
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, powerSeriesEq, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hLogLePow_14, hM⟩ := idealOfVarsEq T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hvT hvAux => hEt.2 v hvT fun i hi => by simpa only [hD] using hvAux i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), CharZeroIntermediateFieldCond_2 p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact evalBoundAux_10 pAux T ρ x J hz hJA
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact xLeEval pAux T ρ x J M hLogLePow_14 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => hermiteCond (by omega) (h2 i hi j hj)⟩
end Arithmetic.V.SubIffFam
end
end
end
