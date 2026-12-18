import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- 稠密几何中的尺度界沿用公共证明。以下研究基与矩阵作用的相容性。 -/
/- P.M00347 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FMS.{0} ℚ} {N : FMS.{0} 𝔽}
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEq_207 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem selEq_3 {ι κ : Type} (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [funcGtCardEq, selA, h]
/-- 改写后证明SMS.Sub.pi的上界。 -/
private theorem submSystemBound_9 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (SMS.Sub.pi fun _ : n => U).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ SMS.Sub.pi fun _ :
        n => U := by
  rw [matrixEq_207]
  exact BasisProd.subBd23 _ U
omit [Algebra ℚ 𝔽] in
/-- 改写后证明S.map的上界。 -/
private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem a hx
omit [DecidableEq n] in
/-- 由2推出基数非零。 -/
private theorem cardNeZero_8 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero
namespace BasisBoundedLatticeHomSubActData
variable (st : BasisBoundedLatticeHomSubActData b M N) [Nonempty n]
omit [Nonempty n] in
/-- 改写后证明st.e的上界。 -/
private theorem matrixBound_17 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrixLeS_2 S a)
include st in
/-- 改写后证明st.e的上界。 -/
private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FMS.rank (S ⊓ T) = FMS.rank S := by
    have e := congrArg FMS.rank (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.logAbs, st.logAbs] at e
    exact mul_left_cancel₀ (cardNeZero_8 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FMS.strictrank lt).ne
  · exact inf_eq_left.1 eq
/-- 由le_antisymm推出Function.Injective。 -/
private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.iffOrderHomClassMono.1 h.le) (st.iffOrderHomClassMono.1 h.ge)
open Classical in
/-- 按条件分段定义lift。 -/
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥
omit [Nonempty n] in
/-- 化简后证明st.e恒等式。 -/
private theorem subtypeEqP {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec
omit [Nonempty n] in
/-- 由st.gEqInl推出所需的T存在。 -/
private theorem subEqSubmSys2 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SMS.Sub.pi fun _ :
    n => U := by
  classical exact st.gEqInl _ (submSystemBound_9 U)
omit [Nonempty n] in
/-- 改写后证明所需的T存在。 -/
private theorem toRingEqMap (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.gEqInl _ fun a => ?_
  rw [← φ.app_map]
  exact φ.mono (st.matrixBound_17 S a)
/-- 逐点定义extendZero。 -/
private def extendZero (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (SMS.Sub.pi fun _ : n => U)
  monotone' U V h := st.iffOrderHomClassMono.1 (by
    rw [st.subtypeEqP (st.subEqSubmSys2 U), st.subtypeEqP (st.subEqSubmSys2 V)]
    exact SMS.Sub.subBd5 fun _ => h)
/-- 由st.subtypeEqP推出st.e恒等式。 -/
private theorem submSystemEq_32 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.extendZero ι U) = SMS.Sub.pi fun _ : n => U :=
  st.subtypeEqP (st.subEqSubmSys2 U)
/-- 取subAux_141为st.lift (φ.app _ (st.e ι S))。 -/
private def subAux_141 (φ : M.toSMS.Hom M.toSMS) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))
omit [Nonempty n] in
/-- 由st.subtypeEqP推出st.e恒等式。 -/
private theorem appEq_49 (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.subAux_141 φ ι S) = φ.app _ (st.e ι S) :=
  st.subtypeEqP (st.toRingEqMap φ S)
/-- 逐点定义inj2。 -/
private def inj2 (φ : M.toSMS.Hom M.toSMS) : N.toSMS.Hom N.toSMS where
  app ι _ :=
    { toFun := st.subAux_141 φ ι
      map_sup' := fun S T => st.injectiveAux_7 (by simp only [map_sup, appEq_49])
      map_inf' := fun S T => st.injectiveAux_7 (by simp only [map_inf, appEq_49])
      map_top' := st.injectiveAux_7 (by simp only [map_top, appEq_49])
      map_bot' := st.injectiveAux_7 (by simp only [map_bot, appEq_49]) }
  app_map t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.map t)) = st.e _ ((st.subAux_141 φ _ S).map t)
    simp only [st.map, appEq_49, φ.app_map])
  app_comap t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.comap t)) = st.e _ ((st.subAux_141 φ _ S).comap t)
    simp only [st.comap, appEq_49, φ.app_comap])
/-- 由st.appEq_49推出st.e恒等式。 -/
private theorem injectiveEqEqApp (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.inj2 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.appEq_49 φ S
/-- 由st.inj2构造mulQuotient。 -/
private def mulQuotient {G : Type} [Group G] (a : SMS.Action G M.toSMS)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FMS.rank ((a.hom g).app ι S) = FMS.rank S) :
        FMS.AppD G N where
  hom g := st.inj2 (a.hom g)
  one ι _ S := st.injectiveAux_7 (by rw [injectiveEqEqApp, a.one])
  mul g h ι _ S := st.injectiveAux_7 (by simp only [injectiveEqEqApp, a.mul])
  logAbs g ι _ S := mul_left_cancel₀ (cardNeZero_8 (n := n))
      (by rw [← st.logAbs, ← st.logAbs, injectiveEqEqApp, hlg])
/-- 改写后证明秩恒等式。 -/
private theorem mulLeftCancelSumConstEq {ι : Type} [Fintype ι] (U : M.Sub ι) : FMS.rank (st.extendZero ι U) =
    FMS.rank U := by
  refine mul_left_cancel₀ (cardNeZero_8 (n := n)) ?_
  rw [← st.logAbs, submSystemEq_32, FMS.smsEqSum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 改写后证明st.extendZero恒等式。 -/
private theorem topEq_39 {ι : Type} [Fintype ι] : st.extendZero ι ⊤ = ⊤ :=
  st.injectiveAux_7 (by rw [submSystemEq_32, SMS.Sub.subEqTop7, map_top])
/-- 改写后证明交恒等式。 -/
private theorem injectiveMapInfEq {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.extendZero ι (U ⊓ V) = st.extendZero ι U ⊓ st.extendZero ι V :=
  st.injectiveAux_7 (by rw [map_inf (st.e ι), submSystemEq_32, submSystemEq_32, submSystemEq_32]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)
/-- 用外延性验证st.e恒等式。 -/
private theorem submSystemEq_43 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SMS.Sub.pi fun i => st.extendZero Unit (U i)) = SMS.Sub.pi fun _ : n =>
        SMS.Sub.pi U := by
  rw [SMS.Sub.subEqUniv, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.submSystemEq_32, selEq_3]
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    SMS.Sub.comapSmIff2, SMS.Sub.smsIff, Function.comp_apply]
  exact forall_comm
/-- 改写后证明基数恒等式。 -/
private theorem cardEqSubmSystem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FMS.rank (⨆ i, SMS.Sub.colImage (fun r => v r i) (st.extendZero Unit (U i))) =
      FMS.rank (⨆ p : κ × n, SMS.Sub.colImage (fun r => funcGtCardEq b v r p) (U p.1)) := by
  rw [FMS.sms2, ← st.logAbs, st.map, st.submSystemEq_43]
  exact congrArg FMS.rank (BasisProd.sub38 b v U)
/-- 改写后证明A.SubTopPair。 -/
private theorem act4 (A : GsGeo ℚ) (st : BasisBoundedLatticeHomSubActData b A.M N) :
    A.SubTopPair N (st.extendZero Unit) (st.mulQuotient A.act A.rank_act) where
  logAbs := st.mulLeftCancelSumConstEq
  top := st.topEq_39
  act g S := st.injectiveAux_7 (by
    show st.e _ ((st.inj2 (A.act.hom g)).app Unit (st.extendZero Unit S)) = _
    rw [injectiveEqEqApp, submSystemEq_32, submSystemEq_32, SMS.Hom.appEqSub])
  pair _ _ _ _ a a' := by
    rw [← injectiveMapInfEq, FMS.subCardEq, FMS.subCardEq, mulLeftCancelSumConstEq]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (cardNeZero_8 (n := n)) (by
    rw [st.cardEqSubmSystem_2, st.cardEqSubmSystem_2]
    exact A.power c (funcGtCardEq b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)
end BasisBoundedLatticeHomSubActData
end Stable
/-- 用外延性验证该结论。 -/
theorem basisFinrank_3 : BasisCondNumberFieldCond := by
  intro midNumbers A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := midNumbers 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (BasisBoundedLatticeHomSubActData.act4 A st).cardE
           st := st
           act := fun g _ _ S => st.injectiveEqEqApp (A.act.hom g) S
           ext := st.extendZero
           zEqW := fun _ _ U => st.submSystemEq_32 U
           step := fun _ _ => rfl }⟩
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
universe u
section leftMulMatrixAux_3
variable {K G T : Type} [Field K] [CommRing G]
/-- 用反证法证明Submodule.span恒等式。 -/
private theorem submEqTop_18 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNeA
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeA)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])
/-- 逐点定义matrixAux_610。 -/
private def matrixAux_610 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i
variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FMS.{u} K}
/-- 用归纳法证明Z.map恒等式。 -/
private theorem matrixEqSubmSystem_2 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (hZImpl : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (matrixAux_610 s R) = SMS.Sub.pi fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arAct M.W (R τ) x = fun k => arAct M.W (matrixAux_610 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SMS.Sub.smsIff.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SMS.Sub.specIffTop.1 (SMS.Sub.smsIff.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arAct M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arAct M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arAct M.W (R τ) w = v τ • arAct M.W (R τ) (z σ) := by
        intro v hvAux
        induction hvAux using Submodule.span_induction with
        | mem v hvAux =>
          obtain ⟨a, rfl⟩ := hvAux
          exact ⟨arAct M.W (ρ a) (z σ), hZImpl a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← arActE, hR, actE]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvAux hv' =>
          obtain ⟨w, hw, e⟩ := hvAux
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvAux =>
          obtain ⟨w, hw, e⟩ := hvAux
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submEqTop_18 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k
/-- 逐步推得属于M.rel。 -/
private theorem relBound_57 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (hZImpl : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (SMS.Sub.pi fun τ : s => Z'.map (R τ)) (SMS.Sub.pi fun τ : s => Z.map (R τ)) :=
        (MSys.rel12 _ _ _).symm
    _ = M.rel (Z'.map (matrixAux_610 s R)) (Z.map (matrixAux_610 s R)) := by
        rw [matrixEqSubmSystem_2 s χ hχ R ρ hR hZ', matrixEqSubmSystem_2 s χ hχ R ρ hR hZImpl]
    _ ≤ M.rel Z' Z := MSys.relBd5 _ _ _ _
end leftMulMatrixAux_3
section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEqLeftMulMatrix {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    funcGtCardEq b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]
/-- 由Matrix.map_mul推出乘积恒等式。 -/
private theorem mulEq_580 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ L (s * t) = matZ L s * matZ L t :=
  Matrix.map_mul (f := Int.castRingHom L)
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixOfApplyEq_2 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_3 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 用外延性验证funcGtCardEq恒等式。 -/
private theorem matrixEq_589 {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        matZ ℚ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrixEqLeftMulMatrix, matZ, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← reprEq_3 hb]
    push_cast
    rfl
  · simp
/-- 用外延性验证维数恒等式。 -/
private theorem matrixEq_631 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixAux_109 (Fin (finrank ℚ 𝔽)) t =
      matrixAux_109 (Fin (finrank ℚ 𝔽)) t * funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixEqLeftMulMatrix, matrixAux_109, mul_comm]
/-- 分情形证明秩恒等式。 -/
private theorem matrixFinrankEqFinrankBound (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.rkBd a • matrixFinrank ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) =
      π.rkBd a * π.rkBd (ω j) := by
    have h1 : ∀ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) =
        π.rkBd ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, h]
/-- 用外延性验证秩恒等式。 -/
private theorem matrixFinrankEq_4 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    matZ (AlgClosZMod π.1) t * matrixFinrank ω π ι =
        matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixAux_109, matZ, mul_comm]
end Extension
section Stable
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 改写后证明E.st.e的上界。 -/
private theorem matrixBound_159 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matZ ℚ (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrixEq_589 E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact U.1.smul_mem _ hx
/-- 由trans推出A.red的上界。 -/
private theorem redBound_7 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.map_red_le_and_rel_le P _ _).1.trans ((A.red P).monotone (matrixBound_159 E U a))
end Stable
/-- 改写后证明该结论。 -/
theorem primeMatrix : ArithAllDegreesFormCond_49 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matZ 𝔽 t)) =
      (E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, matrixOfApplyEq_2]
  refine le_trans ?_ (A.map_red_le_and_rel_le P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittField P, E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map
          (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldBasisFinrankActData.polyE, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittField P, (E.polyE ⟨P, τ⟩ S).map (matZ _ t) =
      ((A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map
          (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldBasisFinrankActData.polyE, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankEq_4]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact redBound_7 E P _ a
  have hZImpl : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SMS.Sub.hIdL, ← mulEq_580, matrixEq_631, mulEq_580, ← SMS.Sub.hIdL]
    exact SMS.Sub.monoE _ (redBound_7 E P S a)
  refine relBound_57 s (fun τ => Pair.rkBd ⟨P, τ⟩) ?_ (fun τ => matrixFinrank ω ⟨P, τ⟩ κ)
    (fun a => matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => matrixFinrankEqFinrankBound ⟨P, τ⟩ a)
    hZImpl hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a
end Arithmetic.AllDegreesForm
end
end
end

/- P.M31520 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
/-- 按条件分段定义mat255。 -/
private def mat255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0
/-- 由mat234推出funcGtCardEq恒等式。 -/
private theorem algebraMapEqMatrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    funcGtCardEq b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  BasisProd.mat234 b t
/-- 用外延性验证SMS.Sub.pi恒等式。 -/
private theorem submSystemEq_50 {M : FMS.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SMS.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SMS.Sub.pi fun _ : J =>
        B.comap t :=
  SMS.Sub.ext fun x => by simp only [SMS.Sub.sysActIff, SMS.Sub.smsIff, BasisProd.arAct46]
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 改写后证明基数的上界。 -/
private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos
/-- 改写后证明E.st.e的上界。 -/
private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FMS.rank (S ⊓ T) = FMS.rank S := by
    have h3 := congrArg FMS.rank h1
    rw [E.st.logAbs, E.st.logAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FMS.strictrank hlt).ne h2)
/-- 由le_antisymm推出Function.Injective。 -/
private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)
/-- 改写后证明E.ext恒等式。 -/
private theorem botEq_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveAux_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SMS.Sub.subEqBot10)
/-- 改写后证明交恒等式。 -/
private theorem algebraMapEq_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)
/-- 改写后证明并恒等式。 -/
private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.sub10 (fun _ => U) fun _ => V)
/-- 改写后证明E.ext恒等式。 -/
private theorem evalEqEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.map, E.zEqW, E.zEqW, algebraMapEqMatrix, BasisProd.subE30])
/-- 改写后证明E.ext恒等式。 -/
private theorem comapSubmEq_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.comap, E.zEqW, E.zEqW, algebraMapEqMatrix, submSystemEq_50])
/-- 用外延性验证秩恒等式。 -/
private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FMS.rank (E.ext ι U) =
    FMS.rank U := by
  have h := E.st.logAbs (E.ext ι U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm
/-- 改写后证明RLat.rkDist恒等式。 -/
private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    RLat.rkDist (E.ext ι U) (E.ext ι V) = RLat.rkDist U V := by
  rw [RLat.rkDist, RLat.rkDist, ← E.injectiveMapSupEq, ← E.algebraMapEq_42, FMS.subCardEq, FMS.subCardEq,
      FMS.subCardEq,
    FMS.subCardEq, E.keySumConstEq, E.keySumConstEq]
/-- 改写后证明S.map的上界。 -/
private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem c hx
/-- 化简后证明和式恒等式。 -/
private theorem reprEq_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2
/-- 逐点验证E.ext恒等式。 -/
private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) = S := by
  refine E.injectiveAux_7 ?_
  rw [E.st.map, E.zEqW]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvAux, rfl⟩
    have key : APF.arAct A.M.W (funcGtCardEq E.b (mat255 E.b ι)) v =
        ∑ m, APF.arAct A.M.W (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arEqSum, Finset.sum_apply, funcGtCardEq, mat255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SMS.Sub.smsIff.1 hvAux m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SMS.Sub.smsIff.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arEqSum, funcGtCardEq, mat255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprEq_26, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
/-- 用归纳法证明SMS.GeneratedBy。 -/
private theorem submSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SMS.GeneratedBy E.B.stepSubsps ι S) :
    SMS.GeneratedBy A.stepSubsps (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SMS.GeneratedBy.prodSubms fun _ => SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _
/-- 用归纳法证明SMS.GeneratedBy。 -/
private theorem submSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SMS.GeneratedBy A.stepSubsps ι U) :
    SMS.GeneratedBy E.B.stepSubsps ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botEq_17]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapEq_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalEqEq_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmEq_51]; exact a.comap _
/-- 用外延性验证所需的S'存在。 -/
private theorem smsStrictBd {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SMS.GeneratedBy E.B.stepSubsps ι S' ∧ RLat.rkDist S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (mat255 E.b ι), (E.submSystem_3 hY).map _, ?_⟩
  calc RLat.rkDist S ((E.ext _ Y).map (mat255 E.b ι))
      = RLat.rkDist ((E.ext _ (E.st.e ι S)).map (mat255 E.b ι))
          ((E.ext _ Y).map (mat255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RLat.rkDist (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FMS.subBd7 _ _ _
    _ = RLat.rkDist (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd
end NumberFieldBasisFinrankActData
/-- 由E.submSystem_3推出SubCondCond。 -/
theorem submSystem_10 : SubCondCond := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submSystemFinrank h, fun _ _ _ h => E.submSystem_3 h, fun _ _ S ε hε =>
      E.smsStrictBd S ε hε⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding modularCard
open scoped nonZeroDivisors
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明minkowskiBound恒等式。 -/
private lemma minkowskiBoundEqENNReal (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]
/-- 由minkowskiBound构造minkowskiBoundToReal。 -/
private noncomputable def minkowskiBoundToReal (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1
/-- 由线性关系推出minkowskiBoundToReal至少为一。 -/
private lemma oneBound_144 : 1 ≤ minkowskiBoundToReal 𝔽 := by
  unfold minkowskiBoundToReal
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]
/-- 由Algebra.norm推出Algebra.norm的上界。 -/
private lemma normBoundAux_11 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this
/-- 由多项式不等式推出所需的y存在。 -/
private lemma yNeHouse {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiBoundToReal 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hXEq_2
  have hN : 1 ≤ N := normBoundAux_11 hx
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htdef
  have ht0Aux : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hXEq_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBoundEqENNReal, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow ht0Aux, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ ht0Aux] at this
    exact this.le
/-- 由线性关系推出幂恒等式。 -/
private lemma powEqMul_28 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, powEqMul_28 χ hmul ha k]
      push_cast
      ring
/-- 改写后证明intHt恒等式。 -/
private lemma logEq_20 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : intHt q = Real.log |(q : ℝ)| := by
  rw [intHt, max_eq_right hq]
/-- 用反证法证明秩的上界。 -/
private lemma normFinrankBound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hbdAux : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * localHeight a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * normFinrank a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := normBoundAux_11 ha
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have diffExp : normFinrank a = Real.log N / d := by
    rw [normFinrank, logEq_20 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := yNeHouse (pow_ne_zero k ha)
    have hz0Aux : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hz0Aux, powEqMul_28 χ hmul ha k]
      linarith [(hbdAux z hz0Aux).1]
    have integerAux_15 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [integerAux_15] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have honeA : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : localHeight y ≤ (Real.log M + k * Real.log N) / d := by
      rw [localHeight]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le honeA hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hbdAux y hy0).2
    have h4 : c * localHeight y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [diffExp]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith
/-- 清分母后证明该结论。 -/
theorem normNormNeZeroIff : NumberFieldNormFinrankCond_2 := by
  intro 𝔽 _ _ χ c C hc hmul hbdAux hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hn0Aux : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := normBoundAux_11 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hb0Aux : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hn0Aux hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hn0Aux h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hb0Aux, ← hb, hint n hn0Aux, logEq_20 hN]
  have hMinkowskiBound := normFinrankBound χ c C hc hmul hbdAux hb0Aux
  have hLeRflEq_11 := normFinrankBound χ c C hc hmul hbdAux ha
  have hlb : normFinrank b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [normFinrank, hnb, logEq_20 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : normFinrank a = Real.log |(n : ℝ)| / d := by
    rw [normFinrank, ← hn, logEq_20 hN]
  rw [hlb] at hMinkowskiBound
  rw [hla] at hLeRflEq_11 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hMinkowskiBound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLeRflEq_11
  linarith
end Arithmetic.AllDegreesForm
end

/- P.M22051 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 改写后证明B.pl的上界。 -/
theorem primesMatrix (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.relBd5 (funcGtCardEq ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle
/-- 改写后证明B.op恒等式。 -/
theorem primesMatrix_2 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.scale s X) = (B.pl ℓ).T.scale s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.scale, P.scale, h.e_op, ← EvalNeZero.mapEqUnits (t := funcGtCardEq ω t) (hX := (P.mem X).1 hX)]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end
section
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace NumberFieldPrimesPlaceDegData
/-- 改写后证明B.op的上界。 -/
private theorem opSupSupEqRightLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSMS.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 改写后证明B.op恒等式。 -/
private theorem matrixEqBot_4 (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixAux_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SMS.Sub.matEqBot] at h
  simpa [matZ] using h
/-- 用归纳法证明和式的上界。 -/
private theorem sumLeSup (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)
omit [NumberField F] in
/-- 分情形证明Matrix.single恒等式。 -/
private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matZ (𝓞 F) (mat76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matZ (𝓞 F) (mat76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, mat76, matZ, hk, hi, @eq_comm _ k k', @eq_comm _ i i']
/-- 改写后证明B.op的上界。 -/
theorem matrixMatrixEqSumSingleLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.MatrixCond_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixAux_101, B.matrixAux_101]
  have mulLeAdd : (n.pt.1.pow ι).map (mat76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => i) n.pt.1
  have hscAux := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SMS.Sub.monoE _ hscAux).trans ?_
  simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)
end NumberFieldPrimesPlaceDegData
end Arithmetic.AllDegreesForm
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 用外延性验证B.MatrixCond_4。 -/
theorem primesMatrixCond (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.IsFinGenerated y) :
    B.MatrixCond_4 ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepEq := v.isLUB_realizeFilt y.negShift (L2F.rangeAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.negShift).pt.1 ≤ (v.realizeFiltration y.negShift).pt.1
  set N := (v.realizeFiltration y.negShift).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.realize_eq_pl ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.realize ℓ |>.monotone ?_)
    have ht : mvPolyFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolyFractionRing]
    rw [ht]
    exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.negShift.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneA (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepEq.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepEq
  have h2 := (SMS.Sub.galConnectionSub2 (funcGtCardEq ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end
end

/- P.M00756 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 改写后证明B.op恒等式。 -/
private theorem matrixEqX (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rw [SMS.Sub.matEqS] at h
  simpa [matZ] using h
/-- 改写后证明B.op恒等式。 -/
private theorem xEq_19 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (X : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, httAux, matrixEqX]
/-- 改写后证明B.op的上界。 -/
private theorem opSupSupEqRightLe (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSMS.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 逐点定义subAux_157。 -/
private def subAux_157 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) : (B.pl ℓ).T.toSMS.Sub ι ≃o (B.pl ℓ).T.toSMS.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := xEq_19 ℓ httAux
  right_inv := xEq_19 ℓ (mul_eq_one_comm.1 httAux)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, opSupSupEqRightLe ℓ t⟩
    simpa only [Equiv.coe_fn_mk, xEq_19 ℓ httAux] using opSupSupEqRightLe ℓ t' h
/-- 逐步推得B.realize恒等式。 -/
private theorem map_realize_le (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (S : B.M.Sub ι) : B.realize ℓ (S.map (mvPolyFractionRing t)) = B.op ℓ t (B.realize ℓ S) := by
  refine le_antisymm ?_ (B.matrixSub_2 ℓ t S)
  have hS : (S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t') = S := by
    rw [SMS.Sub.hIdL, mvPolyFractionRing, mvPolyFractionRing, ← Matrix.map_mul, httAux,
        Matrix.map_one _ (map_zero _) (map_one _),
      SMS.Sub.matEqS]
  calc B.realize ℓ (S.map (mvPolyFractionRing t))
      = B.op ℓ t (B.op ℓ t' (B.realize ℓ (S.map (mvPolyFractionRing t)))) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (B.realize ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) := opSupSupEqRightLe ℓ t (B.matrixSub_2 ℓ t' _)
    _ = B.op ℓ t (B.realize ℓ S) := by rw [hS]
/-- 由le_antisymm推出B.pl恒等式。 -/
private theorem primesMatrix_6 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (httAux : t' * t = 1) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.primesMatrix ℓ t X Y) ?_
  have := h.primesMatrix ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [xEq_19 ℓ httAux, xEq_19 ℓ httAux] at this
/-- 逐步推得B.op恒等式。 -/
private theorem powMemSubm_6 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (n : B.X ℓ) (hn : B.MatrixCond_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) =
        n.pt.1.pow ι := by
  refine le_antisymm (B.matrixMatrixEqSumSingleLe ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := opSupSupEqRightLe ℓ t (B.matrixMatrixEqSumSingleLe ℓ t' n hn)
/-- 逐点验证B.grpPrimes恒等式。 -/
theorem primesMatrix_3 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (httAux : t' * t = 1) (hn : B.MatrixCond_4 ℓ n) :
    B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n := by
  have hX := (B.isPurerank ℓ S).1.1
  unfold NumberFieldPrimesPlaceDegData.grpPrimes CSys.limTop2
  rw [map_realize_le ℓ httAux]
  congr 1
  funext φ
  unfold CSys.comapNe
  rw [← h.primesMatrix_2 ℓ t (-φ) hX]
  conv_lhs => rw [← powMemSubm_6 ℓ httAux n hn]
  have hinf := (subAux_157 ℓ httAux).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale (-φ) (B.realize ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, primesMatrix_6 h ℓ httAux, primesMatrix_6 h ℓ httAux]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end

/- P.M75867 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF Module
namespace ToRealInvInvNeTop
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ)
/-- 取LeftMulMatrixCarrier为n → M.W。 -/
def LeftMulMatrixCarrier (_b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ) : Type := n → M.W
/-- 给出AddCommGroup的实例。 -/
instance : AddCommGroup (LeftMulMatrixCarrier b M) := inferInstanceAs (AddCommGroup (n → M.W))
/-- 给出Module的实例。 -/
instance : Module ℚ (LeftMulMatrixCarrier b M) := inferInstanceAs (Module ℚ (n → M.W))
/-- 由arActA构造endAux_14。 -/
def endAux_14 : 𝔽 →+* Module.End ℚ (LeftMulMatrixCarrier b M) where
  toFun a := arAct M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arActEqMap]; rfl
  map_mul' a c := by rw [map_mul, arAct12]; rfl
  map_zero' := by rw [map_zero, arEqZero2]; rfl
  map_add' a c := by rw [map_add, arAct26]; rfl
/-- 给出Module的实例。 -/
instance : Module 𝔽 (LeftMulMatrixCarrier b M) := Module.compHom _ (endAux_14 b M)
/-- 给出IsScalarTower的实例。 -/
instance : IsScalarTower ℚ 𝔽 (LeftMulMatrixCarrier b M) :=
  ⟨fun q a w => by
    change (arAct M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arAct M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arAct22]
    rfl⟩
variable {ι κ : Type}
/-- 逐点定义mat137。 -/
def mat137 (y : ι → LeftMulMatrixCarrier b M) : ι × n → M.W := fun p => y p.1 p.2
/-- 逐点定义leftMulMatrixAux。 -/
def leftMulMatrixAux (x : ι × n → M.W) : ι → LeftMulMatrixCarrier b M := fun i k => x (i, k)
/-- 由leftMulMatrixAux构造toFunMapAdd_9。 -/
def toFunMapAdd_9 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → LeftMulMatrixCarrier b M) where
  toFun := leftMulMatrixAux b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 由A.restrictScalars构造submAux_197。 -/
def submAux_197 (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (toFunMapAdd_9 b M ι)
/-- 由定义得属于submAux_197。 -/
theorem submIff_27 {A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} {x : ι × n → M.W} :
    x ∈ submAux_197 b M A ↔ leftMulMatrixAux b M x ∈ A := Iff.rfl
/-- 逐点验证mat137恒等式。 -/
theorem matrixEqArithAction_3 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → LeftMulMatrixCarrier b M) :
    mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) = arAct M.W (funcGtCardEq b t) (mat137 b M y) := by
  funext p
  calc mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : LeftMulMatrixCarrier b M) := rfl
    _ = ∑ i, ∑ l, funcGtCardEq b t p (i, l) • mat137 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : LeftMulMatrixCarrier b M))
        Finset.univ).trans rfl
    _ = arAct M.W (funcGtCardEq b t) (mat137 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => funcGtCardEq b t p q • mat137 b M y q).symm.trans rfl
/-- 由hy推出submAux_197的上界。 -/
theorem submIff_19 {A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} : submAux_197 b M A ≤ submAux_197 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (mat137 b M y) hy, fun h _ hx => h hx⟩
/-- 逐点验证submAux_197恒等式。 -/
theorem botEq_14 : submAux_197 b M (⊥ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊥ := by
  ext x
  rw [submIff_27, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl
/-- 由eq_top_iff.2推出submAux_197恒等式。 -/
theorem topEq_16 : submAux_197 b M (⊤ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top
/-- 用外延性验证交恒等式。 -/
theorem submEq_33 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A ⊓ B) = submAux_197 b M A ⊓ submAux_197 b M B := by
  ext x
  exact Iff.rfl
/-- 用外延性验证并恒等式。 -/
theorem submEq_39 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A ⊔ B) = submAux_197 b M A ⊔ submAux_197 b M B := by
  ext x
  rw [submIff_27, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨mat137 b M y, hy, mat137 b M z, hz, congrArg (mat137 b M) e⟩
  · rintro ⟨u, hu, v, hvAux, rfl⟩
    exact ⟨leftMulMatrixAux b M u, hu, leftMulMatrixAux b M v, hvAux, rfl⟩
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEq_43 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A.map (arAct (LeftMulMatrixCarrier b M) t)) =
        (submAux_197 b M A).map (arAct M.W (funcGtCardEq b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨mat137 b M y, hy, ?_⟩
    rw [← matrixEqArithAction_3, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨leftMulMatrixAux b M z, hz, congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M z))⟩
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEq_38 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (B.comap (arAct (LeftMulMatrixCarrier b M) t)) =
        (submAux_197 b M B).comap (arAct M.W (funcGtCardEq b t)) := by
  ext x
  have e := congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)
/-- 组合各分量定义submAux_455。 -/
def submAux_455 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → LeftMulMatrixCarrier b M) := {
  carrier := {y | mat137 b M y ∈ S}, add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← matrixEqArithAction_3, actE, arEqEval] at h
    exact h }
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEqS_3 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        submAux_197 b M (submAux_455 b M S hS) = S := by
  ext x
  exact Iff.rfl
/-- 改写后证明SmBotInfBotMem。 -/
theorem rangeGt : SmBotInfBotMem 𝔽 (LeftMulMatrixCarrier b M) fun ι => {A | submAux_197 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submAux_197 b M ⊥ ∈ M.D (ι × n)
    rw [botEq_14]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_33]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_39]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_43]
    exact M.map_mem _ hA
  aMemComap t _ hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_38]
    exact M.comap_mem _ hB
/-- 逐点定义submSystem_9。 -/
def submSystem_9 : SMS.{0} 𝔽 := SMS.srMap (LeftMulMatrixCarrier b M) (fun ι => {A | submAux_197 b M A ∈ M.D (ι × n)})
    (rangeGt b M)
/-- 取subAux_151为⟨submAux_197 b M A.1, A.2⟩。 -/
def subAux_151 (A : (submSystem_9 b M).Sub ι) : M.Sub (ι × n) := ⟨submAux_197 b M A.1, A.2⟩
variable [Fintype ι] [Fintype κ]
/-- 由submIff_19推出subAux_151的上界。 -/
theorem iffSubmIff_2 {A B : (submSystem_9 b M).Sub ι} : subAux_151 b M A ≤ subAux_151 b M B ↔
    A ≤ B :=
  submIff_19 b M
/-- 由iffSubmIff_2推出Monotone。 -/
theorem monotoneAux_47 : Monotone (subAux_151 b M (ι := ι)) :=
  fun _ _ h => (iffSubmIff_2 b M).2 h
/-- 用外延性验证并恒等式。 -/
theorem subtypeSubmEqEq_7 (A B : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊔ B) = subAux_151 b M A ⊔ subAux_151 b M B :=
        Subtype.ext (submEq_39 b M A.1 B.1)
/-- 用外延性验证交恒等式。 -/
theorem subtypeSubmEqEq_8 (A B : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊓ B) = subAux_151 b M A ⊓ subAux_151 b M B :=
        Subtype.ext (submEq_33 b M A.1 B.1)
/-- 用外延性验证subAux_151恒等式。 -/
theorem submSystemEqBot_4 : subAux_151 b M (⊥ : (submSystem_9 b M).Sub ι) = ⊥ :=
  Subtype.ext (botEq_14 b M)
/-- 用外延性验证subAux_151恒等式。 -/
theorem submSystemEqTop_2 : subAux_151 b M (⊤ : (submSystem_9 b M).Sub ι) = ⊤ :=
  Subtype.ext (topEq_16 b M)
/-- 用外延性验证subAux_151恒等式。 -/
theorem subtypeSubmEqEq_6 (t : Matrix κ ι 𝔽) (A : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A.map t) = (subAux_151 b M A).map (funcGtCardEq b t) :=
        Subtype.ext (submEq_43 b M t A.1)
/-- 用外延性验证subAux_151恒等式。 -/
theorem comapSubmEq_73 (t : Matrix κ ι 𝔽) (B : (submSystem_9 b M).Sub κ) :
    subAux_151 b M (B.comap t) = (subAux_151 b M B).comap (funcGtCardEq b t) :=
        Subtype.ext (submEq_38 b M t B.1)
/-- 改写后证明submAux_197的上界。 -/
theorem submBound_55 [DecidableEq ι] (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) (a : 𝔽) :
    (submAux_197 b M A).map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ submAux_197 b M A := by
  rw [← submEq_43]
  refine (submIff_19 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [actE, arEqEval]
  exact A.smul_mem a hy
/-- 由submBound_55推出subAux_151的上界。 -/
theorem matrixBound_203 [DecidableEq ι] (A : (submSystem_9 b M).Sub ι) (a : 𝔽) :
    (subAux_151 b M A).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ subAux_151 b M A :=
  submBound_55 b M A.1 a
/-- 用外延性验证所需的S'存在。 -/
theorem sEq_52 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', subAux_151 b M S' = S :=
  ⟨⟨submAux_455 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (submEqS_3 b M S.1 hS)) S.2⟩,
    Subtype.ext (submEqS_3 b M S.1 hS)⟩
/-- 改写后证明B.map的上界。 -/
theorem bBound_15 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.relBd2 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMSys.relE (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMSys.relBd B fun x hx => hA k ⟨x, hx, rfl⟩)
/-- 由sEq_52推出所需的B'存在。 -/
theorem bEq_21 {A : ℕ → (submSystem_9 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (subAux_151 b M (A k)) B + M.rel B (subAux_151 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', subAux_151 b M B' = B := by
  classical
  exact sEq_52 b M B fun a =>
      bBound_15 M (fun k => matrixBound_203 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
/-- 由2推出基数非零。 -/
theorem cardNeZero_10 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
include b in
omit [DecidableEq n] in
/-- 由index_nonempty推出基数不等。 -/
theorem cardDistinct_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
variable (n) in
omit [DecidableEq n] in
/-- 改写后证明上确界不等。 -/
theorem eNNRealMulISupNe {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (cardNeZero_10 n)])
/-- 由Fintype.card构造cardRel。 -/
def cardRel (A B : (submSystem_9 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M A) (subAux_151 b M B)
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明SMSMap2。 -/
theorem towGt : SMSMap2 (submSystem_9 b M) fun A B => cardRel b M A B where
  relEqZero h := by rw [cardRel, M.rel_eq_zero_of_le ((iffSubmIff_2 b M).2 h), mul_zero]
  hRelE A B := by rw [cardRel, cardRel, subtypeSubmEqEq_8, M.rel_inf]
  rel_add h h' := by
    rw [cardRel, cardRel, cardRel,
        M.rel_add ((iffSubmIff_2 b M).2 h) ((iffSubmIff_2 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [cardRel, cardRel, subtypeSubmEqEq_7, subtypeSubmEqEq_6, comapSubmEq_73,
                        M.rel_map]
/-- 逐点定义submSystemCardRel。 -/
def submSystemCardRel : MSys.{0} 𝔽 := MSys.srMap (submSystem_9 b M) (fun A B => cardRel b M A B)
    (towGt b M)
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明StrictMap2。 -/
theorem strictMulEqZero : StrictMap2 (submSystemCardRel b M) where
  strict h := (iffSubmIff_2 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (cardNeZero_10 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => subAux_151 b M (A k))
            ((monotoneAux_47 b M).comp mono)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A k)) (subAux_151 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => subAux_151 b M (A k))
          ((monotoneAux_47 b M).comp_antitone anti)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A 0)) (subAux_151 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (cardDistinct_2 b) (FMS.relNe _ _)
/-- 由FMS.srMap构造leftMulMatrixAux_2。 -/
def leftMulMatrixAux_2 : FMS.{0} 𝔽 := FMS.srMap (submSystemCardRel b M) (strictMulEqZero b M)
omit [Fintype κ] in
/-- 改写后证明秩恒等式。 -/
theorem cardEq_110 (S : (leftMulMatrixAux_2 b M).Sub ι) :
    FMS.rank (subAux_151 b M S) = Fintype.card n * FMS.rank S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M S) (subAux_151 b M ⊥)).toReal
  rw [submSystemEqBot_4, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl
/-- 由toFun构造toFunMapSup。 -/
def toFunMapSup : BasisBoundedLatticeHomSubActData b M (leftMulMatrixAux_2 b M) where
  e _ _ :=
    { toFun := subAux_151 b M
      map_sup' := subtypeSubmEqEq_7 b M
      map_inf' := subtypeSubmEqEq_8 b M
      map_top' := submSystemEqTop_2 b M
      map_bot' := submSystemEqBot_4 b M }
  logAbs S := cardEq_110 b M S
  map t S := subtypeSubmEqEq_6 b M t S
  comap t S := comapSubmEq_73 b M t S
  gEqInl S hS := sEq_52 b M S hS
end ToRealInvInvNeTop
open ToRealInvInvNeTop in
/-- 由toFunMapSup推出BasisCond。 -/
theorem basisCond : BasisCond :=
  fun _ _ _ _ _ _ b M => ⟨leftMulMatrixAux_2 b M, ⟨toFunMapSup b M⟩⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M39597 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
namespace SymmCompSelfSelfCompSymm
/-- 由Matrix.map_mul推出乘积恒等式。 -/
private theorem mul45 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
/-- 由Matrix.map_one推出matZ为一。 -/
private theorem matEqOne10 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 由mulLin2推出matZ恒等式。 -/
private theorem sel2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (selA ℤ f) =
    selA R f :=
  mulLin2 (Int.castRingHom R) f
/-- 改写后证明matZ恒等式。 -/
private theorem matrixEq_642 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (Matrix.transpose (selA ℤ f)) = Matrix.transpose (selA R f) := by
  show (Matrix.transpose (selA ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (sel2 R f)
/-- 改写后证明乘积为一。 -/
private theorem selEqOne (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
/-- 改写后证明乘积为一。 -/
private theorem selEqOne_3 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    selA R e * selA R e.symm = 1 := by
  rw [selE, e.symm_comp_self, one6]
/-- 逐步推得A.red恒等式。 -/
private theorem redEq_16 (A : AGG) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htsAux : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (matZ ℚ t)) = (A.red P X).map (matZ _ t) := by
  refine le_antisymm ?_ (A.map_red_le_and_rel_le P t X).1
  have h := (A.map_red_le_and_rel_le P s (X.map (matZ ℚ t))).1
  rw [SMS.Sub.hIdL, ← mul45, hst, matEqOne10, SMS.Sub.matEqS] at h
  calc A.red P (X.map (matZ ℚ t))
      = ((A.red P (X.map (matZ ℚ t))).map (matZ _ s)).map (matZ _ t) := by
        rw [SMS.Sub.hIdL, ← mul45, htsAux, matEqOne10, SMS.Sub.matEqS]
    _ ≤ (A.red P X).map (matZ _ t) := SMS.Sub.monoE _ h
/-- 改写后证明A.red恒等式。 -/
private theorem redEq_20 (A : AGG) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (selA ℚ e)) = (A.red P Z).comap (selA _ e) := by
  classical
  rw [← SMS.Sub.comapSmE (selEqOne ℚ e) (selEqOne_3 ℚ e),
    ← SMS.Sub.comapSmE (selEqOne _ e) (selEqOne_3 _ e), ← sel2,
    redEq_16 A P (selEqOne_3 ℤ e) (selEqOne ℤ e), sel2]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem selEq_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : funcGtCardEq b (selA S f) =
        selA R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Ne.symm h']
  · simp [funcGtCardEq, selA, h]
/-- 改写后证明秩恒等式。 -/
private theorem arithActionEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (AlgClosZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arAct W (matrixFinrank ω π ι) x i = ∑ j,
        π.rkBd (ω j) • x (i, j) := by
  classical
  rw [arEqSum, Fintype.sum_prod_type]
  simp [matrixFinrank, ite_smul]
/-- 改写后证明和式恒等式。 -/
private theorem reprEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : AlgClosZMod π.1) * π.rkBd (ω a) = π.rkBd y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]
/-- 用外延性验证秩恒等式。 -/
private theorem matrixFinrankMulMap {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω t) = t.map π.rkBd * matrixFinrank ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixFinrank, funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← reprEqFinrankBound ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
/-- 用外延性验证funcGtCardEq恒等式。 -/
private theorem matrixOfApplyEq {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq E.b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 分情形证明arAct恒等式。 -/
private theorem arithActionEq_130 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arAct W (Matrix.transpose (selA R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arEqSum]
  by_cases h : j' = j
  · subst h; simp [selA, Matrix.transpose_apply]
  · simp [selA, Matrix.transpose_apply, h]
/-- 分情形证明A.red恒等式。 -/
private theorem redEqSubmSys (A : AGG) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (SMS.Sub.pi fun _ : J => U) = SMS.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SMS.Sub.smsIff.2 fun j => ?_
    have hU : (SMS.Sub.pi fun _ : J => U).map (selA ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arAct7]
      exact SMS.Sub.smsIff.1 hy j
    have hle : (A.red P (SMS.Sub.pi fun _ : J => U)).map (selA _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← sel2]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [sel2]
    have := hle ⟨x, hx, rfl⟩
    rwa [arAct7] at this
  · intro x hx
    have hx' : x = ∑ j, arAct (A.res P).M.W (Matrix.transpose (selA (AlgClosZMod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, arithActionEq_130]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selA ℚ fun i : ι => (i, j))) ≤ SMS.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SMS.Sub.smsIff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [arithActionEq_130] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [arithActionEq_130, h]
    have hle : (A.red P U).map (Matrix.transpose (selA _ fun i : ι => (i, j))) ≤
        A.red P (SMS.Sub.pi fun _ : J => U) := by
      rw [← matrixEq_642]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [matrixEq_642]
    exact hle ⟨_, SMS.Sub.smsIff.1 hx j, rfl⟩
/-- 逐点验证维数恒等式。 -/
private theorem submSystemEqV {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SMS.{0} (AlgClosZMod π.1)} (V : M.Sub Unit) :
    (SMS.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixFinrank ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arAct M.W (matrixFinrank ω π Unit) x = ∑ j, π.rkBd (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithActionEqFinrankBound]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SMS.Sub.smsIff.1 hx j)
  · intro v hvAux
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : AlgClosZMod π.1) • v p.1, SMS.Sub.smsIff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) hvAux
    · funext i
      rw [arithActionEqFinrankBound]
      calc ∑ j, π.rkBd (ω j) • ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) * π.rkBd (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [reprEqFinrankBound, map_one, one_smul]
/-- 逐点验证E.polyE恒等式。 -/
private theorem red_directSum {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.directSum S') = ((E.st.e ι S).directSum (E.st.e κ S')).comap (selA ℚ e) := by
    rw [SMS.Sub.dirEqComap, map_inf, E.st.comap, E.st.comap, selEq_3, selEq_3]
    refine SMS.Sub.ext fun x => ?_
    simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.dirIffInl]
    rfl
  simp only [NumberFieldBasisFinrankActData.polyE]
  rw [hY, redEq_20, A.red_directSum]
  refine SMS.Sub.ext fun y => ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SMS.Sub.dirIffInl.1 (SMS.Sub.comapSmIff2.1 hx)
    refine SMS.Sub.dirIffInl.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithActionEqFinrankBound, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hvAux, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SMS.Sub.comapSmIff2.2 (SMS.Sub.dirIffInl.2 ⟨hu, hvAux⟩)
    · funext s
      rcases s with i | k
      · calc _ = arAct _ (matrixFinrank ω π ι) u i := by rw [arithActionEqFinrankBound, arithActionEqFinrankBound]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arAct _ (matrixFinrank ω π κ) u' k := by rw [arithActionEqFinrankBound, arithActionEqFinrankBound]; rfl
          _ = y (Sum.inr k) := congrFun hv' k
end SymmCompSelfSelfCompSymm
open SymmCompSelfSelfCompSymm in
/-- 逐步推得该结论。 -/
theorem polynomialEqAct : ArithAllDegreesFormCond_38 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => red_directSum E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.st.map, matrixOfApplyEq]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)).map (t.map π.rkBd)
        = ((A.red π.1 (E.st.e ι S)).map (matZ _ (funcGtCardEq ω t))).map (matrixFinrank ω π κ) := by
          rw [SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankMulMap]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matZ ℚ (funcGtCardEq ω t)))).map (matrixFinrank ω π κ) :=
          SMS.Sub.monoE _ (A.map_red_le_and_rel_le π.1 _ _).1
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.zEqW, redEqSubmSys, submSystemEqV]
end Arithmetic.AllDegreesForm
end
end
