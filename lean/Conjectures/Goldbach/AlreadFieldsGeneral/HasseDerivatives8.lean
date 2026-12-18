import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M94206 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Module
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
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
/-- 由线性关系推出该结论。 -/
theorem valueNonnegUnfold : NumberFieldLogFinrankCond := by
  intro F _ _
  have hd := oneLeLog_9 F
  have hD : 1 ≤ 1 + logRootDiscriminant F := by linarith [valueNonneg_11 F]
  refine ⟨by simp [logFinrank, cfAux_2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logFinrank
    linarith [one_le_pow₀ (n := B) hd]
  · unfold sizeMvPoly logFinrank
    ring
  · unfold logFinrank
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6 Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond Arithmetic.V.AlgOfSizeQuotOfSizeCond.RelMemVars
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (SubmDenCond)
namespace ArithVariantsCond_17
section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由多项式不等式推出属于smDep。 -/
theorem qMemDep_13 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (ht0Aux : 0 ≤ t) {Q : psIdl K dep}
    (hQ : Q ∈ smDep p dep K 1 c) : Q ∈ smDep p dep K ω (t * c) := by
  rw [depIffSupp] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) ht0Aux)
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hRangeNotMem : 0 ≤ natBd p v := by unfold natBd; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) hRangeNotMem
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees
section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
omit [CharP K p] in
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOverEqSuccPos, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl
/-- 改写后证明系数恒等式。 -/
theorem evalEq_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_25 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← wittVectorEqCoeff_3, h, eval₂_comp_left, eval_map]
  rfl
/-- 用反证法证明和式恒等式。 -/
theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonAux h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values
section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)
/-- 由grpOverMemEval推出属于sm15。 -/
theorem grpOverMemEval_2 (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) K (map (wittVector_25 K m) (mvPolyAux_28 den num e E mon q)) ∈
      sm15 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (aevalId p (fun _ : ArithCarrier_2 α β μ => m + 1) K)
        (mvPolyAux_28 den num e E mon i)) := by
  have h := grpOverMemEval (p := p) (K := K) m k hk (mvPolyAux_28 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h
omit [CharP K p] in
/-- 化简后证明WittVector.map恒等式。 -/
theorem toRingHomEqEval (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (aevalId p (fun _ : ArithCarrier_2 α β μ => n) K)
          (mvPolyAux_28 den num e E mon (.inl l)) := by
  simp only [rel, mvPolyWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      wittVectorEqEval,
    wittVectorEqAevalEq_3, mvPolyAux_28, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations
end ArithVariantsCond_17
open ArithVariantsCond_17 in
set_option maxHeartbeats 1000000 in
/-- 用反证法证明ArithVariantsCond_17。 -/
theorem hkDen : ArithVariantsCond_17 := by
  intro hGGIndepHspanHsize N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden hmonAux
      hsurj inl57 hValuationEqLeMaxRight hsmCore
    hkill hValueNonneg_24 hSubMemIdeal_2 vecMulVecAux x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, overAux_24, -⟩ := hGGIndepHspanHsize p (ResGeo.PFC p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have ext4 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have primesAux_23 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hAddEqMulLeMul : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hkS : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have hnatCore : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have hk1Aux : 1 ≤ k' := by nlinarith
  have hkkCore : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have hAddEq_106 : a + k ≤ c₀ := by omega
  have hMulEqBy_62 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have ht0Aux : 0 ≤ t := (inl57 (.inl (.inl u))).trans (hValuationEqLeMaxRight (.inl u))
  have hHkEq : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast hnatCore
  push_cast at hHkEq
  have hAddEq_100 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have hMon_3 : (k : ℝ) ≤ k' := by exact_mod_cast hkkCore
  have hAddEq_180 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast hAddEq_106
  have hMulEq_142 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast hMulEqBy_62
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hSubtypeDistinct : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold SubmDenCond at hkill
  obtain ⟨𝒳, formHkill, depAux_149, hloc, h, listHeightLog, hhom, htop⟩ := hkill
  set r : Pt p (β ⊕ Unit ⊕ μ × μ) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier_2 α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (aevalId p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p))
      (mvPolyAux_28 den num e E mon i) with hr
  set U : ℕ → Unit → psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) := fun j _ =>
    grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
            (X (inrInl_5 (β := β) (μ := μ) u j)) ^
      arithAllDegreesForm_11 a G j with hU
  set subringAux_13 := sm15 p (ResGeo.PFC p) (m + 1) k' r with hLogBound
  set Z := fun j => null p (ResGeo.PFC p) (m + 1) k' r τ γ U j with hZImpl
  have hx' : ∀ Q ∈ Z 3, ev (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) x Q = 0 := hx
  set mvPolyBound_3 := fun l : ArithCarrier_2 α β μ => grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (X l) with hPowEqLtTwoPowSelf
  set IsIntegralIsIntegralAlgebraMap := grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
    (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (ResGeo.PFC p) m) den)) with hDb
  set CoeffWeightedHomogeneousComponent := grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ)) h) with boundedDegree_138
  set P := pull p (ResGeo.PFC p) (m + 1) (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ) with hP
  have hMvPolyEq_40 := overAux_24 (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ) Sum.inl_injective
  have hR1 : mvPolyBound_3 (.inr (.inl 1)) - (1 + mvPolyBound_3 (.inr (.inl 0)) * IsIntegralIsIntegralAlgebraMap ^ E) ∈ subringAux_13 := by
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Aux (.inr (.inl ()))
    simp only [mvPolyAux_28, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have hR3 : ∀ b j, mvPolyBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolyBound_3 (.inr (.inr (.inl b))) *
      grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ))
            (monomial (mon j) (1 : ResGeo.PFC p))) +
      mvPolyBound_3 (.inr (.inl 2)) * mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringAux_13 := by
    intro b j
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Aux (.inr (.inr (b, j)))
    simp only [mvPolyAux_28, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have hPMemSubmDep : ∀ (ω : ArithCarrier_2 α β μ → ℝ) c A,
      A ∈ smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) (ω ∘ Sum.inl) c →
      P A ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) ω c :=
          fun ω c A hA => hMvPolyEq_40.1 ω c A hA
  have hP1 : ∀ c A, A ∈ smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 c →
      P A ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 c :=
          fun c A hA => hMvPolyEq_40.1 1 c A hA
  have hMvPolySubfield : ∀ f : MvPolynomial (α ⊕ β) (ResGeo.PFC p),
      P (grpOver p _ (ResGeo.PFC p) f) = grpOver p _ (ResGeo.PFC p) (rename Sum.inl f) := hMvPolyEq_40.2.2.2.1
  have hSubfieldEq_7 : (sm15 p (ResGeo.PFC p) (m + 1) k (rel p (ResGeo.PFC p) (m + 1) den num)).map
      P.toLinearMap ≤ subringAux_13 :=
    (Submodule.map_mono (unfoldSubmLe hkkCore _)).trans
        (hMvPolyEq_40.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [toRingHomEqEval den num e E mon (m + 1) l])
  have hMvPolyEq_4 : ∀ (M : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 c →
        P A ∈ M.map P.toLinearMap * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
            (ResGeo.PFC p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have hDenEq_6 : P (aevalEqInl p (ResGeo.PFC p) (m + 1) (β := β) den) = IsIntegralIsIntegralAlgebraMap := by
    rw [denGrpOver, hMvPolySubfield, rename_rename]
  have hAsIdealIff : P (aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u) = mvPolyBound_3 (.inl (.inl u)) := by
    rw [grpOverInl, hMvPolySubfield, rename_X]
  have houseAux_7 : P (grpOver p _ (ResGeo.PFC p) (rename (fun s => Sum.inl (e s)) h)) = CoeffWeightedHomogeneousComponent := by
    rw [hMvPolySubfield, rename_rename]
    rfl
  have hX1 : ∀ l, mvPolyBound_3 l ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 1 := fun l => by
    simpa using depMembership_4 (p := p) (K := ResGeo.PFC p) m (1 : ArithCarrier_2 α β μ → ℝ) l
        (by norm_num)
  have hArithCarrier : ∀ l, mvPolyBound_3 l ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) τ (τ l) :=
    fun l => depMembership_4 m τ l (inl57 l)
  have hSubfieldEq_4 : (rename (Sum.inl ∘ Sum.inl : α → ArithCarrier_2 α β μ)
      (map (wittVector_25 (ResGeo.PFC p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((mvPolyLeTotalDegree _ den).trans hden)
  have hSubmDepEq_5 : IsIntegralIsIntegralAlgebraMap ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 N := by
    refine depBound_5 ?_ (grpOverMemSubmDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast hSubfieldEq_4
  have hSubmDepEq_4 : IsIntegralIsIntegralAlgebraMap ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) τ (t * N) := by
    refine depBound_5 ?_ (grpOverMemSubmDep_2 m _ τ t ht0Aux fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hSubfieldEq_4) ht0Aux
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact hValuationEqLeMaxRight _
  have hSubmDepEq_6 : CoeffWeightedHomogeneousComponent ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 κ := by
    refine depBound_5 ?_ (grpOverMemSubmDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have hSubfieldEqBy_4 : aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ∈ smDep p (fun _ : α ⊕ β => m + 1)
      (ResGeo.PFC p) 1 1 := by
    rw [grpOverInl]
    simpa using depMembership_4 (p := p) (K := ResGeo.PFC p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have hU0Aux : ∀ f, U 0 f = mvPolyBound_3 (.inr (.inl 1)) := fun _ => pow_one _
  have extAux : ∀ f, U 1 f = mvPolyBound_3 (.inl (.inl u)) ^ a := fun _ => rfl
  have hU2Core : ∀ f, U 2 f = mvPolyBound_3 (.inr (.inl 2)) ^ G := fun _ => rfl
  have hXMemBound : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, hMon_4⟩ := hloc Q hQ
    have hHahnSeriesEq : Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B ∈
        smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 (a + k) :=
      sub_mem (depBound_5 (by linarith) (formHkill hQ))
        (depBound_5 (le_of_eq (by ring)) (mulDep (powDep hSubfieldEqBy_4 a) hB))
    have hPY : P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) =
        P Q - mvPolyBound_3 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, hAsIdealIff]
    have hMulMemDep : IsIntegralIsIntegralAlgebraMap ^ E * P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) ∈
        subringAux_13 * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 k := by
      have h1 := hMvPolyEq_4 _ k _ hMon_4
      rw [map_mul, map_pow, hDenEq_6] at h1
      exact mul_le_mul' hSubfieldEq_7 le_rfl h1
    have algMap154 : P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine xMemArith (j := 0) (depBound_5 (by linarith) (hP1 _ _ hHahnSeriesEq)) ?_ fun f => ?_
      · have h1 := hPMemSubmDep τ _ _ (qMemDep_13 (ω := τ ∘ Sum.inl) (fun l => hValuationEqLeMaxRight l) ht0Aux hHahnSeriesEq)
        refine depBound_5 ?_ h1
        nlinarith
      · rw [hU0Aux f]
        exact xMemMul le_sup_left le_rfl
            (yMemSubm_3 (N := subringAux_13) le_rfl (k := 0)
          (xMemDep_2 le_rfl hR1) (hX1 _) (hP1 _ _ hHahnSeriesEq) hMulMemDep (by linarith) (by linarith)
              (by linarith))
    refine xMemArith (j := 1) (depBound_5 hMon_3 (hP1 _ _ (formHkill hQ)))
      (depBound_5 hSubMemIdeal_2 (hPMemSubmDep τ _ _ (depAux_149 hQ))) fun f => ?_
    rw [extAux f, show P Q = mvPolyBound_3 (.inl (.inl u)) ^ a * P B + P
        (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B)
      by rw [hPY]; ring]
    refine add_mem ?_ (xMemDep_2 (by linarith) (Submodule.mem_sup_right algMap154))
    exact xMemMul (le_sup_left.trans le_sup_left) (depBound_5 hMon_3)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => hXMemBound Q hQ
  have htop' : IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogeneousComponent ^ a' ∈ (Z 2 ⊔ subringAux_13) * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
      (ResGeo.PFC p) 1 k := by
    have h1 := hMvPolyEq_4 _ k _ htop
    rw [map_mul, map_pow, map_pow, hDenEq_6, houseAux_7, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV hSubfieldEq_7) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have hGrpOverEq_7 : CoeffWeightedHomogeneousComponent = ∑ j, α' j • grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ))
          (monomial (mon j) (1 : ResGeo.PFC p))) := by
    have h1 := congrArg (fun F => grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ)) F))
          (hEqCoeff mon hmonAux hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have hInrMembership : ∀ (b : μ) (flag : Bool), ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, flag)))) ∈
      smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have hCardBound_13 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringAux_13 := by
      rw [hGrpOverEq_7, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (hR3 b j)
    have hx2 : mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
        (ResGeo.PFC p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulDep (hX1 _) hSubmDepEq_6)
    have hz2 : mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false)))) ∈
        smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulDep (hX1 _) (hInrMembership b false))
    have hdiff := powMemDep_3 (M := subringAux_13) (by linarith)
        (depBound_5 (by linarith) (hInrMembership b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine xMemArith (j := 2) ?_ ?_ fun f => ?_
    · refine depBound_5 ?_ (mulDep (powDep hSubmDepEq_5 E) (powDep (hInrMembership b true) (a' + G)))
      push_cast
      nlinarith
    · refine depBound_5 ?_ (mulDep (powDep hSubmDepEq_4 E) (powDep (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (depBound_5 (hsmCore b j) (hArithCarrier _))) (a' + G)))
      push_cast
      nlinarith
    rw [hU2Core f, show IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (mvPolyBound_3
          (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * IsIntegralIsIntegralAlgebraMap ^ E +
      IsIntegralIsIntegralAlgebraMap ^ E * (mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (xMemDep (le_sup_right.trans le_sup_left) ?_
        (mulMemDep_2 hdiff (powDep hSubmDepEq_5 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hinAux : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1))) =
        (a' + G).choose i • (IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
          IsIntegralIsIntegralAlgebraMap ^ E * ((y * CoeffWeightedHomogeneousComponent) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogeneousComponent ^ a') * (y ^ (a' + j) * CoeffWeightedHomogeneousComponent ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mulMemDep_2 htop' (mulDep (mulDep (powDep (hX1 _) _) (powDep hSubmDepEq_6 j))
            (powDep hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub hinAux]
        push_cast
        ring
      rw [hc]
      push_cast
      have hMemFilterEq_4 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * (mvPolyBound_3 (.inr (.inl 2)) * z) ^ (G + q)) =
          mvPolyBound_3 (.inr (.inl 2)) ^ G * (IsIntegralIsIntegralAlgebraMap ^ E * y ^ i * z ^ G * (mvPolyBound_3 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine xMemMul (le_sup_left.trans le_sup_left) (depBound_5 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mulDep (mulDep (mulDep (powDep hSubmDepEq_5 E) (powDep hx2 i)) (powDep (hInrMembership b false) G))
              (powDep hz2 q)))
      have hPowEqLeMulOfPosRight : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have hPowerSeriesEq_6 : ∀ l, ev (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) x (mvPolyBound_3 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [hPowEqLtTwoPowSelf, grpOverEqAeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have hden0Core : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have hdet0 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have hdetAux : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [hdetAux]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply listHeightLog
    rw [hEqCoeff mon hmonAux hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra hallAux
    push Not at hallAux
    have hMatrixEq_13 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallAux b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have isIntegralAux_184 := RingHom.map_det (iterateFrobenius (ResGeo.PFC p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, isIntegralAux_184]
      exact hMatrixEq_13
    exact hdet0 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := mulLeAdd
  have htRank := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at htRank
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) htRank
  · rw [hDb, grpOverEqAeval, eval_rename]
    have h2 := pow_ne_zero (p ^ m) hden0Core
    rw [evalEq_54] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, hPowerSeriesEq_6]
    exact hb
end Arithmetic.VariantsCore.BelowCond
end
end

/- P.M91049 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.AlgOfSizeQuotOfSizeCond Arithmetic.V.AlgOfSizeQuotOfSizeCond.AlgebraicNumbersPlaceCond_4
open Fintype (card)
section SystemLeadCond
variable {γ ι φ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def integerCoeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : integerCoeffNorm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem integerCoeffNormAdd {σ : Type} (P Q : MvPolynomial σ ℤ) :
    integerCoeffNorm (P + Q) ≤ integerCoeffNorm P + integerCoeffNorm Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem integerCoeffNormMonomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    integerCoeffNorm (monomial m c) = c.natAbs := by
  classical
  unfold integerCoeffNorm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 改写后证明和式的上界。 -/
private theorem integerCoeffNormSum {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    integerCoeffNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, integerCoeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [integerCoeffNorm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (integerCoeffNormAdd _ _).trans (Nat.add_le_add_left ih _)
/-- 逐点定义elimInl_3。 -/
private def elimInl_3 : γ ⊕ ι → Option γ ⊕ LeadInlCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))
/-- 逐点定义sumElimAux_2。 -/
private def sumElimAux_2 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v
/-- 逐点定义sumElimAux。 -/
private def sumElimAux (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v
/-- 改写后证明和式恒等式。 -/
private theorem sumElimEqSum (s : γ ⊕ ι →₀ ℕ) :
    sumElimAux_2 s + sumElimAux s = s.sum fun _ e => e := by
  unfold sumElimAux_2 sumElimAux
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由s.mapDomain构造mapDomainElimInl。 -/
private def mapDomainElimInl (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ LeadInlCarrier ι φ →₀ ℕ :=
  s.mapDomain elimInl_3 + Finsupp.single (.inl none) (K - sumElimAux_2 s) +
    Finsupp.single (.inr (.inl none)) (K - sumElimAux s)
/-- 以求和定义evalNe2。 -/
private def evalNe2 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimInl K s) (P.coeff s)
/-- 化简后证明evalAt恒等式。 -/
private theorem derivationEqProd {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    evalAt c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [evalAt, eval₂_monomial]
/-- 改写后证明幂恒等式。 -/
private theorem prodEqSumElim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumElimAux_2 s * M ^ sumElimAux s := by
  unfold sumElimAux_2 sumElimAux Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由整数约束推出evalAt恒等式。 -/
private theorem derivationEqInl (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evalAt c' x (evalNe2 φ K P) = (c' none * x (.inl none)) ^ K * evalAt c t P := by
  have hvAux : ∀ v, Sum.elim c' x (elimInl_3 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimInl_3, hc, hx]
  have hmonAux : ∀ s ∈ P.support, evalAt c' x (monomial (mapDomainElimInl K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * evalAt c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumElimEqSum s
    have e1 : c' none ^ sumElimAux_2 s * c' none ^ (K - sumElimAux_2 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ sumElimAux s * x (.inl none) ^ (K - sumElimAux s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [derivationEqProd, derivationEqProd, mapDomainElimInl,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hvAux, mul_pow, Finsupp.prod_mul, prodEqSumElim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [evalNe2, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmonAux
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeEvalDistinct (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA K P) :
    BddDegA (2 * K) (evalNe2 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumElimEqSum s
    rw [mapDomainElimInl, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : integerCoeffNorm (evalNe2 φ K P) ≤ integerCoeffNorm P :=
      (integerCoeffNormSum _ _).trans_eq (by simp only [integerCoeffNormMonomial]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
end SystemLeadCond
section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegree_47 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegreeMvPoly_33 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeEq_2 (hP : BddDegA g P) : BddDegA g (-P) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.1 hP
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeLeMax (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeEq (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_7 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_5 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_9 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2
/-- 由多项式不等式推出BddDegA。 -/
private theorem boundedDegreeEval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : PolyDegreeBound g q) (hr : BddDegA g r) : BddDegA ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have htermA : ∀ i ∈ Finset.range (q.natDegree + 1), BddDegA (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => boundedDegree_47 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (sizeEq (hq.2 i) (sizeBound_7 hr i))
  refine boundedDegree_47 ?_ (sizeBound_5 _ _ htermA)
  rw [Finset.card_range]
  have := hq.1
  nlinarith
end Laws
section CoordinateSystem
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 以求和定义mvPolyAux_238。 -/
private def mvPolyAux_238 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X := MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ)
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f)
/-- 以乘积定义mvPolyAux_397。 -/
private def mvPolyAux_397 (K e : ℕ) (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X := MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ)
  X (.inl none) * X (.inr (.inl none)) * polynomialMvPoly_6 * mkSingle * (∏ f, mvPolyAux_1023 f) *
    (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e
/-- 以求和定义mvPolyAux_189。 -/
private def mvPolyAux_189 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X := MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ)
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ A * optionAux_2 f))
    fun inlInr_146 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f) *
      (X (.inr (LeadInlCarrier.polynomialMvPoly_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2))
open Classical in
/-- 整理多项式得XEqGetCond。 -/
private theorem mvPolyMkSingle (𝒜 : UniformlyEncardCond γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalAt c' x mkSingle = (c' none * x (.inl none)) ^ K * evalAt c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalAt c' x polynomialMvPoly_6 =
          (c' none * x (.inl none)) ^ K * evalAt c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalAt c' x (mvPolyAux_1023 f) =
          (c' none * x (.inl none)) ^ K * evalAt c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ singleMembership : φ × ζ, evalAt c' x (subringZMod singleMembership) =
          (c' none * x (.inl none)) ^ K * evalAt c t ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalAt c' x (optionAux_2 f) = (c' none * x (.inl none)) ^ K *
          evalAt c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    XEqGetCond 𝒜 A e (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvPolyAux_238, map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := derivationEq_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, evalAt c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (evalAt c t 𝒜.D)
            (fun f => evalAt c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        inrInl_2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvPolyAux_238, mvPolyAux_397, oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)
end CoordinateSystem
section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 由多项式不等式推出BddDegA等条件同时成立。 -/
private theorem boundedDegreeMvPoly_37 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ} (hD : BddDegA H mkSingle) (hP : BddDegA H polynomialMvPoly_6)
    (hB : ∀ f, BddDegA H (mvPolyAux_1023 f)) (hE : ∀ f, BddDegA H (optionAux_2 f)) (hZImpl : ∀ singleMembership, BddDegA H (subringZMod singleMembership)) :
    BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) ∧
      BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) ∧
      ∀ l, BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod l) := by
  have hCLeH : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have ec2 : ∀ u v : Option γ ⊕ LeadInlCarrier ι φ, BddDegA (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => sizeEq (boundedDegreeMvPoly_33 u) (boundedDegreeMvPoly_33 v)
  have hBoundedDegreeEqBy_2 : BddDegA (card φ * H) (∏ f, mvPolyAux_1023 f) := by
    simpa using sizeBound_9 Finset.univ mvPolyAux_1023 fun f _ => hB f
  have hBoundedDegreeCard : BddDegA (card φ * (1 + 1))
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)) := by
    simpa using sizeBound_9 Finset.univ _ fun f _ => ec2 _ _
  have hclosedAux : ∀ (j : Fin 4) (s : Bool), BddDegA (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) := by
    intro j s
    simpa using sizeBound_5 Finset.univ _ fun f _ =>
      sizeEq (sizeEq (boundedDegreeMvPoly_33 _) (sizeBound_7 (boundedDegreeMvPoly_33 _) A)) (hE f)
  have dualCond_6 : BddDegA (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeBound_7 (boundedDegreeMvPoly_33 _) A) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard)
      (boundedDegreeMvPoly_33 _)) (boundedDegreeMvPoly_33 _)
  refine ⟨boundedDegree_47 ?_ (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) (sizeEq dualCond_6 (hclosedAux 2 true))),
    boundedDegree_47 ?_ (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq
      (ec2 _ _) hP) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard) (boundedDegreeMvPoly_33 _)) (sizeBound_7 (ec2 _ _) K))
      (sizeBound_7 (boundedDegreeMvPoly_33 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := sizeLeMax (boundedDegree_47 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1)))) (hclosedAux 2 true)))
      (boundedDegree_47 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (sizeEq_2 (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0)))) (hclosedAux 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) hComputableEq) hsub)
    nlinarith
  · have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hBoundedDegreeEqBy_2) hBoundedDegreeCard)
      (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0))))) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1))
      (sizeEq hComputableEq (hclosedAux 2 true))) (sizeEq (boundedDegreeMvPoly_33 _) (hZImpl _)))
    nlinarith
/-- 用归纳法证明arithAux的上界。 -/
private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hG'⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hcastAux y)
  have hidAux : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hself _)
  calc arithAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono (hidAux 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_482 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ arithAux a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
end Bounds
open Classical in
/-- 由整数约束推出所需的den存在。 -/
private theorem exDenCof {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (algMap152 : BddDegA K 𝒜.D) (hPK : BddDegA K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, BddDegA K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (boundedDegree_145 : ∀ singleMembership : φ × ζ, BddDegA K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hBoundedDegreeMemUniv : ∀ f, BddDegA K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, BddDegA (4 * (g + 2) * (2 * K + 2)) den ∧
      BddDegA (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, BddDegA (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ XEqGetCond 𝒜 A e den cof num := by
  have hb := boundedDegreeMvPoly_37 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (boundedDegreeEvalDistinct (φ := φ) K algMap152) (boundedDegreeEvalDistinct (φ := φ) K hPK)
    (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBK f)) (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBoundedDegreeMemUniv f))
    (fun singleMembership => boundedDegreeEvalDistinct (φ := φ) K (boundedDegree_145 singleMembership))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, mvPolyMkSingle 𝒜 hW K A e (evalNe2 φ K 𝒜.D)
    (evalNe2 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun singleMembership => evalNe2 φ K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ algMap152.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx singleMembership => derivationEqInl K _ (boundedDegree_145 singleMembership).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBoundedDegreeMemUniv f).1 c' x c t hc hx
/-- 由多项式不等式推出NatDegreeCardCond。 -/
theorem HeightResidueShortCoversData.hstepHsize : IntermediateFieldSubmMatrixData NatDegreeCardCond := by
  intro a G G' hstepA γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hCastSuccEq, hTotalDegreeLeG, hMulEq_13, hHC⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : BddDegA g (-𝒜.W.coeff 0) := sizeEq_2 (hTotalDegreeLeG.2 0)
  have hβ : ∀ f, BddDegA ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => boundedDegreeEval (hHC f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hValueEqZero_18 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : BddDegA ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine boundedDegree_47 ?_ (sizeBound_9 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hBoundedDegreeMemUniv : ∀ f, BddDegA ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine boundedDegree_47 ?_ (sizeEq hCastSuccEq (sizeBound_9 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exDenCof 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (boundedDegree_47 (hgb.trans hValueEqZero_18) hCastSuccEq) hPK (fun f => boundedDegree_47 hValueEqZero_18 (hβ f))
    (fun singleMembership => boundedDegree_47 hValueEqZero_18 (boundedDegreeEval (hMulEq_13 singleMembership.1 singleMembership.2) hr)) hBoundedDegreeMemUniv
  have hT := (powBoundAux_482 a g).trans (hmonoLeSelfPowLe hstepA g)
  exact ⟨den, cof, num, boundedDegree_47 hT h1, boundedDegree_47 hT h2,
    fun l => boundedDegree_47 hT (h3 l), hp⟩
end Arithmetic.V.SubIffFam
end
end
end

/- P.M68748 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
  Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
/-- 改写后证明属于smDep。 -/
private theorem depMembership_8 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [show (1 : psIdl K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, idlEqP, map_zero]
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem depBound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 改写后证明属于smDep。 -/
private theorem depMembership_6 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : inrE dep) :
    (X v : psIdl K dep) ∈ smDep p dep K 1 (natBd p v) := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 用归纳法证明属于smDep。 -/
private theorem prodMemDep_3 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → psIdl K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ smDep p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ smDep p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mulDep (powDep (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))
/-- 改写后证明属于smDep。 -/
private theorem bindMembership {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ}
    {K : Type} [CommRing K] (φ : inrE dep → psIdl K natural37) (hφ : ∀ w, φ w ∈ smDep p natural37 K 1 (natBd p w))
    {γ : ℝ} {R : psIdl K dep} (hR : R ∈ smDep p dep K 1 γ) : bind₁ φ R ∈ smDep p natural37 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 由change推出ev恒等式。 -/
private theorem powerSeriesEqAeval {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _
/-- 由整数约束推出幂为一。 -/
private theorem powEqOne_12 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring
/-- 改写后证明和式的上界。 -/
private theorem sumLeD {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG
/-- 取coordA为⟨(i, j), h⟩。 -/
private def coordA {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(i, j), h⟩
section PrimeCharPCond_18
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
/-- 改写后证明属于smDep。 -/
private theorem coordMemPow {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coordA i 0 hn) : psIdl K fun _ : ι => n) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : natBd p (coordA i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [natBd, coordA]
  rw [← e]
  exact depMembership_6 _
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private theorem coordEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : Pt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coordA i 0 hn)) = (z i).coeff 0 := by
  rw [depEqCoeff]
  rfl
/-- 以求和定义depthAux_2。 -/
private def depthAux_2 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    psIdl K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coordA l 0 hn) ^ α l
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEqDerivation {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : Pt p κ S) :
    ev K _ z (depthAux_2 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [depthAux_2, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 改写后证明属于smDep。 -/
private theorem depthMembership {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    depthAux_2 hn G ^ p ^ (n - 1) ∈ smDep p (fun _ : κ => n) K 1 d := by
  have h1 : depthAux_2 hn G ∈
      smDep p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 Finset.univ
      (fun l => X (coordA l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sumLeD hG hα) (by positivity)
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
/-- 以求和定义polynomialMvPoly_35。 -/
private def polynomialMvPoly_35 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coordA (.inr (some l)) 0 hn) ^ α l) *
    X (coordA (.inr none) 0 hn) ^ (d - ∑ l, α l)
omit [Fact p.Prime] in
/-- 化简后证明ev恒等式。 -/
private theorem supportAlgebraMap {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : Pt p (ζ ⊕ Option Φ) S) :
    ev K _ z (polynomialMvPoly_35 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [polynomialMvPoly_35, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 整理多项式得属于smDep。 -/
private theorem submSumMem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    polynomialMvPoly_35 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : polynomialMvPoly_35 (ζ := ζ) hn d G ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sumLeD hG hα
    have hP := prodMemDep_3 (p := p) Finset.univ
      (fun l => (X (coordA (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        psIdl K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow (p := p) hn _
    have hX := powDep (coordMemPow (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hdimLe_2 := mulDep hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (depBound hdimLe_2 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
end PrimeCharPCond_18
/-- 整理多项式得属于G.support。 -/
private theorem supportEqAeval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sumLeD hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]
/-- 逐点定义bindElimInr。 -/
private def bindElimInr {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : psIdl K fun _ : ζ => n) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : inrE (fun _ : ζ => n) => X (coordA (.inl w.1.1) w.1.2 w.2)) R
/-- 逐点验证ev恒等式。 -/
private theorem inlAeval_2 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p (ζ ⊕ Option Φ) S) (R : psIdl K fun _ : ζ => n) :
    ev K _ z (bindElimInr (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _
/-- 改写后证明属于smDep。 -/
private theorem bindMembershipCoord {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 γ) :
    bindElimInr (Φ := Φ) K R ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bindMembership _ (fun w => ?_) hR
  have e : natBd p (coordA (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = natBd p w := by
    simp only [natBd, coordA]
  rw [← e]
  exact depMembership_6 _
section diffAux_2
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 以乘积定义emptyAux_2。 -/
private def emptyAux_2 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat
/-- 由inl构造inlEmpty。 -/
private def inlEmpty {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * emptyAux_2 y μ.2
/-- 用幂运算定义inlEmptyInl。 -/
private def inlEmptyInl {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  inlEmpty y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D
/-- 逐点定义elimInlEmpty。 -/
private def elimInlEmpty {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (inlEmpty y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))
/-- 化简后证明emptyAux_2恒等式。 -/
private theorem emptyEq_8 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (emptyAux_2 y e) = emptyAux_2 (fun l => φ (y l)) e := by
  simp only [emptyAux_2, map_prod, map_mul, map_pow]
/-- 化简后证明inlEmpty恒等式。 -/
private theorem inlEmptyEq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (inlEmpty y μ) = inlEmpty (fun l => φ (y l)) μ := by
  simp only [inlEmpty, map_mul, emptyEq_8]
/-- 化简后证明inlEmptyInl恒等式。 -/
private theorem mapMulMapPowGt {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (inlEmptyInl 𝒞 b D y f) = inlEmptyInl 𝒞 b D (fun l => φ (y l)) f := by
  simp only [inlEmptyInl, map_mul, map_pow, inlEmptyEq]
/-- 化简后证明elimInlEmpty恒等式。 -/
private theorem arithGt_9 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (elimInlEmpty 𝒞 inv y f i) = elimInlEmpty 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [elimInlEmpty, h, inlEmptyEq]
  · simp [elimInlEmpty]
  · simp [elimInlEmpty]
/-- 改写后证明emptyAux_2恒等式。 -/
private theorem emptyEqProd {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    emptyAux_2 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
/-- 化简后证明inlEmptyInl恒等式。 -/
private theorem elimEqMvPoly {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    inlEmptyInl 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.mvPolyAux_81 b D v u f := by
  simp only [inlEmptyInl, inlEmpty, emptyEqProd, Sum.elim_inl, WittVectorData.mvPolyAux_81, WittVectorData.mvP4,
    wittVector_13]
/-- 逐点验证elimInlEmpty恒等式。 -/
private theorem elimEq_38 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    elimInlEmpty 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.elimEvalEq inv v u f := by
  have hm : inlEmpty (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      wittVector_13 v u :=
    funext fun μ => by simp only [inlEmpty, emptyEqProd, Sum.elim_inl, wittVector_13]
  funext i
  rcases i with i | o
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, WittVectorData.evalE2, Sum.elim_inl, hm]
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl]
end diffAux_2
/-- 改写后证明AevalCond_2。 -/
private theorem wittVectorGt {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : AevalCond_2 I c) :
    AevalCond_2 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm
/-- 改写后证明系数为一。 -/
private theorem coeffEqOne_7 {γ Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {S : Type} [CommRing S] [Algebra (PFC p) S]
    {T : Pt p (Fin s) S} {Θ : WittVector p S} {v : Pt p Φ S} (h : IsPointWittVectorCond 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (wittVectorGt (WittVector.map (algebraMap (PFC p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]
/-- 化简后证明系数恒等式。 -/
private theorem coeffEq_106 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]
/-- 化简后证明系数恒等式。 -/
private theorem coeffEq_84 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this
/-- 将模型条件转移到维特坐标，利用各个系数上的相容性导出矛盾。 -/
theorem hCompSubring : WittVectorCond_5 := by
  intro hComp hGNotMemIdeal γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hBallMembership_3
  classical
  obtain ⟨m, hSubringHComp, hF, hA, srAux7, carrierAux_19, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : AevalCondIsUnitCond 𝓜 I := hV.1
  have hq0Aux : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold InjectiveAlgeCond at hBallMembership_3
  choose Q hQ using fun i => hBallMembership_3 (hSubringHComp i) (srAux7 i) (carrierAux_19 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : MatCoeffCarrier (PFC p) n Φ := ∑ j, depthAux_2 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let subalgebraEnd_3 : ψ × Φ → psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, polynomialMvPoly_35 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      bindElimInr (Φ := Φ) (PFC p) (R j f.1) ^ b
  have hPdeg : P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (depthMembership hn (Γ j) (2 * g) (hrep j).2.2.1) (powDep (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hDegreeLeMul : ∀ f, subalgebraEnd_3 f ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (submSumMem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (powDep (bindMembershipCoord (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hPolyEq_11 : ∀ {S : Type} [CommRing S] [Algebra (PFC p) S] (v : Pt p Φ S), ev (PFC p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (PFC p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, subfieldEqDerivation]
  have hSubfieldEq_13 : ∀ i, ev (PFC p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (PFC p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hPolyEq_11, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hq0Aux, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hSubfieldDistinct : ∀ i, ev (PFC p) _ (vr i) P ≠ 0 := fun i => by
    rw [hSubfieldEq_13]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have htrAux : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] (v' : Pt p Φ Ω') (i : Fin m)
      (χ : hSubringHComp i →ₐ[PFC p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : hSubringHComp i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hPNeBot : InjectiveCond_3 𝓜 p n c P := by
    intro Ω' _ _ T' carrierA v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW hinj
    have hz : ev (PFC p) (fun _ : Φ => n) (Pt.map (χ : hSubringHComp i →+* Ω') (vr i)) = ev (PFC p) _ v' :=
      evalId5L fun l => htrAux Ω' v' i χ hχ l
    rw [← hz, ← sfE]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : hSubringHComp i →+* Ω'))).2 (hSubfieldDistinct i)
  let U := aevalId p (fun _ : Φ ⊕ η ⊕ η => n) (PFC p)
  let Diff : ψ × Φ → MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (inlEmptyInl 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)
  have dvdTrans_3 : ∀ f {S : Type} [CommRing S] [Algebra (PFC p) S] (x : Pt p (Φ ⊕ η ⊕ η) S),
      ev (PFC p) _ x (Diff f) = ev (PFC p) _ (fun l => x (.inl l)) P -
        (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
    intro f S _ _ x
    set φ := ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => wittVecE2 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := PFC p) x l
    have h1 : φ (ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (PFC p) _ (fun l => x (.inl l)) P := by
      rw [sfE]
      exact DFunLike.congr_fun (evalId5L fun l => hU (.inl l)) P
    have h2 : φ ((inlEmptyInl 𝒞 b (2 * g) U f).coeff 0) = (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S)
        (inlEmptyInl 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, mapMulMapPowGt]
      refine coeffEq_84 hn ?_
      rw [mapMulMapPowGt 𝒞 (WittVector.truncate n), mapMulMapPowGt 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)) =
        ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
      rw [sfE]
      refine DFunLike.congr_fun (evalId5L fun i => ?_) (subalgebraEnd_3 f)
      change WittVector.truncate n (WittVector.map _ (elimInlEmpty 𝒞 𝓜.inv U f i)) = _
      rw [arithGt_9, arithGt_9 𝒞 (WittVector.truncate n),
        arithGt_9 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hPNeBot, fun f => ⟨subalgebraEnd_3 f, hDegreeLeMul f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] T' carrierA (v' : Pt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), IsPointWittVectorCond 𝓜 p c T' carrierA v' →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T') → ev (PFC p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' carrierA v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW' hinj
    let _ : Algebra (hSubringHComp i) Ω' := (χ : hSubringHComp i →+* Ω').toAlgebra
    have : IsScalarTower (PFC p) (hSubringHComp i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (PFC p) _ (Sum.elim (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine evalId5L fun l => ?_
      rcases l with l | l
      · exact (htrAux Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38]
    simp only [Sum.elim_inl]
    have hAlgebraMapEq_98 : ∀ l, (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0 =
        algebraMap (hSubringHComp i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) f.2).coeff 0 *
        (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hAlgebraMapEq_98, hAlgebraMapEq_98, ← map_mul, coeffEqOne_7 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (hSubringHComp i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hAlgebraMapEq_98]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hPolyEq_11, WittVectorData.mvPolyAux_81, coeffEq_106]
    simp only [subalgebraEnd_3, map_sum, map_mul, map_pow, supportAlgebraMap, inlAeval_2, Finset.mul_sum,
      WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      supportEqAeval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (PFC p) _ (Pt.map (algebraMap (hSubringHComp j) Ω') (vr j)) (Q j) =
          algebraMap (hSubringHComp j) Ω' (ev (PFC p) _ (vr j) (Q j)) :=
        (sfE (IsScalarTower.toAlgHom (PFC p) (hSubringHComp j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', mvPolyIteratedPreimage]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hq0Aux, zero_mul, zero_mul]
  have hz := hGNotMemIdeal γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38] at hz
  simp only [Sum.elim_inl] at hz
  rw [mvPolyIteratedPreimage]
  exact hz
end Arithmetic.V.SubIffFam
end
end
end

/- P.M86077 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.TaylorExpansionCore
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
    _ = arithAux a x := rfl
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
private theorem wittVectorUnitOfIdeal {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (PFC p)} (hc :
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
    _ = arithAux a x := rfl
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
/-- 由hq.1.trans推出PolyDegreeBound。 -/
private theorem boundedDegree_57 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : PolyDegreeBound g q) : PolyDegreeBound g' q :=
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
private theorem arithAux_152 {b D k k' : ℕ} {P : MatCoeffCarrier (PFC p) n Φ} (hP : WittVectorMvPolyCond 𝓜 𝒞 p n c b D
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
    have hinv := (hH _ _ T Θ v (wittVectorUnitOfIdeal hc S) hptAux.1 hptAux.2.1 hptAux.2.2).2.1 f.2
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
      (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [subfieldEqAeval hn, mvPolySubfield_7]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [evalAt, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [evalAt, iterateFrobenius_def]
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
/-- 以有限类型到标准有限集的等价重新编号，保持求值和与各项次数界。 -/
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
  intro hOne a G G' stepsAux hJC hJEqVolume hST numAux_6 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := stepsAux.1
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
    have := stepsAux.2 g
    omega
  intro b p _ hp c hc hBallMembership_3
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
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (stepsAux.2 _)
  obtain ⟨P, hPdeg, hPdegAux_2, hCoord⟩ := hOne γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hBallMembership_3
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
  let XaCore : MatCoeffCarrier (PFC p) n Φ := X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)
  by_cases hδ : mvPolySubfield_7 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    exfalso
    have hu : IsUnit ((evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hptAux.1.map WittVector.constantCoeff).pow _
    rw [← subfieldEqDerivation_2 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine mvPolyEquivFin (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * XaCore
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
    refine arithAux_152 h2 (hfin _ ?_)
    have h3 := addLeMax hG (xLePow_4 hG hg₁ (by norm_num : 1 ≤ 2)) hPowEqPowBound_5
    have h4 := addLeMax hG h3 (hgx 3)
    exact xLePow_4 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hCarrierBound : Θ.coeff 0 = ev (PFC p) _ v XaCore := by
      have hd := (hΘ (WittVector p S) _ T Θ v (wittVectorUnitOfIdeal hc S) hptAux.1 hptAux.2.1 hptAux.2.2).1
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
          ((evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (PFC p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hOneBound_30, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hCarrierBound]
          ring
end Arithmetic.V.SubIffFam
end
end
end

/- P.M54747 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond Arithmetic.V.UniformlyEncardCond.HasseDerivOneHasseDerivMap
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
private theorem supportLeTotalDegree {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)
/-- 由single_le_sum推出系数的上界。 -/
private theorem coeffLeSupport {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2
end Size
section cardinalAux_3
variable {ι : Type}
/-- 由hq.1.trans推出PolyDegreeBound。 -/
private theorem boundedDegree_7 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : PolyDegreeBound a q) (h : a ≤ b) : PolyDegreeBound b q :=
  ⟨hq.1.trans h, fun k => boundedDegree (hq.2 k) h⟩
/-- 改写后证明PolyDegreeBound。 -/
private theorem polynomialAux_9 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    PolyDegreeBound a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, boundedDegreeMvPoly_3 _]
/-- 改写后证明PolyDegreeBound。 -/
private theorem effectiveFormPoly {a : ℕ} (h : 1 ≤ a) :
    PolyDegreeBound a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [boundedDegree boundedDegreeMvPoly_2 (Nat.zero_le _), boundedDegreeMvPoly_3 _]
/-- 分情形证明PolyDegreeBound。 -/
private theorem polynomialHasseDeriv_2 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : PolyDegreeBound a q) (j : ℕ) : PolyDegreeBound (2 * a) (Polynomial.hasseDeriv j q) := by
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
    ((Finset.card_filter_le _ _).trans (supportLeTotalDegree hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine boundedDegree_3 (boundedDegreeMvPoly_4 (coeffLeSupport hτ hs')) (boundedDegree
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
    (hq : PolyDegreeBound a q) : BddDegA (3 * a) (mvPolyAux_212 q) := by
  rw [mvPolyAux_212, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine boundedDegree (boundedDegreeMembership_2 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact boundedDegree (boundedDegree_3 (boundedDegree_32 (hq.2 k)) (boundedDegree_4 (boundedDegreeMvPoly _) k)) (by omega)
variable [Fintype φ]
/-- 由多项式不等式推出BoundedDegreeCond_2。 -/
private theorem natDegreeZeroLe (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : BoundedDegreeCond_2 g 𝒜) (hτ : BddDegA g τ) : BoundedDegreeCond_2 (40 * (g + 1) ^ 3) (algMap 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), PolyDegreeBound g q →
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
theorem HeightResidueShortCoversData.baseAux_3 : IntermediateFieldSubmMatrixData MvPolyNatDegreeCond := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := natDegreeZeroLe 𝒜 M τ (by omega) h𝒜 hτ
  have hE := powBoundAux_367 hG g
  exact ⟨HasseDerivOneHasseDerivMap.algMap 𝒜 M τ, ⟨boundedDegree hD hE, boundedDegree_7 hW hE,
    fun f i => boundedDegree_7 (hz f i) hE, fun f => boundedDegree_7 (hβ f) hE⟩,
    HasseDerivOneHasseDerivMap.valuesDsimp 𝒜 M τ⟩
end Arithmetic.V.SubIffFam
end
end
end
