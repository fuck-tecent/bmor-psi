import Conjectures.Goldbach.AlreadSlopeTwo.ConvexGeometry
import Conjectures.Goldbach.AlreadSlopeTwo.WittPolynomials
import Conjectures.Goldbach.AlreadSlopeTwo.DegreeUniformity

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

/-! 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 在维特坐标的多项式环上消去变量，追踪求导对权和阶数的影响。 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 -/

section -- P.M28137
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
/-- 证明 (0 : ℝ) < p。 -/ private theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
/-- 求出 idlEqP p ω a 的等价表达式。 -/ private theorem supp6 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 求出 idlEqP p (fun l => ω₁ l + ω₂ l) a 的等价表达式。 -/ private theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [supp6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 改写后证明 natBd p v ≤ 1。 -/ theorem natBd_le_one (v : inrE dep) : natBd p v ≤ 1 := by
  rw [natBd, div_le_one (pow_pos castPosOutLt _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 证明 Q * R ∈ smDep6 p dep K ω (γ + γ')。 -/
theorem smDep_mul_smDepLt (h : Q ∈ smDep p dep K ω γ) (h' : R ∈ smDep6 p dep K ω γ') : Q * R ∈ smDep6 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans_lt (add_lt_add_of_le_of_lt (depIffSupp.1 h b hb) (depIffSupp4.1 h' c hc))
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
/-- 证明Q的等价条件。 -/ private theorem depIff7 {y : Pt p ι K} : Q ∈ smDep4 dep K y ω γ ↔ algIndepEqZero dep K y Q ∈ smDep7 p dep K ω γ := Iff.rfl
/-- 用线性估计证明 Q ∈ smDep4 dep K y ω₁ γ。 -/ theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ smDep4 dep K y ω (γ + γ')) (h' : Q ∈ smDep6 p dep K ω₂ γ') : Q ∈ smDep4 dep K y ω₁ γ := by
  refine depIff7.2 (depIffSupp5.2 fun a ha => ?_)
  have h1 : γ + γ' < idlEqP p ω a := depIffSupp5.1 (depIff7.1 h) a ha
  have h2 : idlEqP p ω₂ a < γ' := depIffSupp4.1 (depMem16 h₂ y h') a ha
  have h3 : idlEqP p ω a ≤ idlEqP p ω₁ a + idlEqP p ω₂ a := (suppLeSumLe hω a).trans_eq (addEq_111 ω₁ ω₂ a)
  linarith
end ring
section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}
variable (p dep K) in
/-- 用零化子定义 mvPolyIffAeval。 -/ def mvPolyIffAeval (N : ℝ) (b : Submodule K (DualCarrier p dep K N)) : Submodule K (psIdl K dep) :=
  b.dualCoannihilator.map (smDep5 p dep K N).subtype
/-- 改写后证明左端表达式等于 M ⊓ smDep5 p dep K N。 -/ theorem depEq_12 (M : Submodule K (psIdl K dep)) : mvPolyIffAeval p dep K N (natEqPoly p dep K N M) = M ⊓ smDep5 p dep K N := by
  rw [mvPolyIffAeval, natEqPoly, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
/-- 求出 mvPolyIffAeval p dep K N (a ⊔ b) 的等价表达式。 -/
theorem depEq_34 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊔ b) = mvPolyIffAeval p dep K N a ⊓ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (smDep5 p dep K N).injective_subtype]
  rfl
/-- 求出 (a ⊓ b).dualCoannihilator 的等价表达式。 -/ private theorem dualCoannihilatorEq {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) : (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]
/-- 求出 mvPolyIffAeval p dep K N (a ⊓ b) 的等价表达式。 -/
theorem depEq_53 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊓ b) = mvPolyIffAeval p dep K N a ⊔ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, dualCoannihilatorEq, Submodule.map_sup]
  rfl
/-- 改写后证明a的等价条件。 -/ theorem depIff {a b : Submodule K (DualCarrier p dep K N)} : a ≤ b ↔ mvPolyIffAeval p dep K N b ≤ mvPolyIffAeval p dep K N a := by
  rw [mvPolyIffAeval, mvPolyIffAeval, Submodule.map_le_map_iff_of_injective (smDep5 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]
/-- 证明 K (mvPolyIffAeval p dep K N b) 的有限性。 -/ private theorem depAux_87 (b : Submodule K (DualCarrier p dep K N)) : Module.Finite K (mvPolyIffAeval p dep K N b) :=
  Module.Finite.map _ _
/-- 改写后证明左端表达式等于 Module.finrank K (smDep5 p dep K N)。 -/ private theorem finrankEq_60 (b : Submodule K (DualCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolyIffAeval p dep K N b) = Module.finrank K (smDep5 p dep K N) := by
  rw [mvPolyIffAeval, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]
/-- 给出 Module.finrank K M + Module.finrank K b 的上界。 -/
theorem finrankBound_25 {a b : Submodule K (DualCarrier p dep K N)} {M : Submodule K (psIdl K dep)} (hb : M ≤ mvPolyIffAeval p dep K N b)
    (ha : Disjoint M (mvPolyIffAeval p dep K N a)) : Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depAux_87 b
  have := depAux_87 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mvPolyIffAeval p dep K N (a ⊔ b) ≤ mvPolyIffAeval p dep K N b := sup_le hb (depIff.1 le_sup_right)
  have hdis : M ⊓ mvPolyIffAeval p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (depIff.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolyIffAeval p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrankEq_60 b
  have h4 := finrankEq_60 (a ⊔ b)
  omega
/-- 逐点验证w的等价条件。 -/ private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : inrE dep → ℕ) (s : ℕ),
    ∀ Q : psIdl K dep, Q ∈ smDep7 p dep K 1 γ ↔ WVD.SuppFinsupp w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have honeA : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨dep3 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := finsuppEqPow (p := p) hn Finset.univ a
  rw [honeA] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt, hw, mul_lt_mul_iff_left₀ (pow_pos castPosOutLt n)]
  rfl
/-- 改写后证明 Q ∈ smDep4 dep K y 1 γ。 -/ theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : psIdl K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ smDep4 dep K y 1 γ) : Q ∈ smDep4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (dep := dep) (K := K) γ
  rw [depIff7, hw] at h ⊢
  rw [map_mul] at h
  refine h.aAux ?_
  have hc : constantCoeff (algIndepEqZero dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, dep14, depEqOne, one_apply_eq_self]
  rwa [hc]
end field
end APF.PPM.WCP
end
end

section -- P.M19582
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}
/-- 改写后证明有限类型的基数的比较关系。 -/ theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤ (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.weightedPointsUpperBound hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证a的等式。 -/ private theorem depE72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjH dep | P (idlEqP p ω a) (idlEqP p ω' a)}.ncard = {a : ProjH dep | P (finsuppWt p ω a) (finsuppWt p ω' a)}.ncard := by
  have hinv : ∀ a : ProjH dep, (a.mapDomain evalEqZero8).mapDomain evalEqZero8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero8 ∘ evalEqZero8 : inrE dep → inrE dep) = id from funext vE10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDom2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDom2, hinv] using hb
/-- 求出 Module.finrank K (restrictSupport K s) 的等价表达式。 -/ private theorem rkEqNcard2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
/-- 求出 restrictSupport K s ⊓ restrictSupport K t 的等价表达式。 -/ private theorem finsuppUnion {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := Submodule.ext fun _ => Set.subset_inter_iff.symm
omit [DecidableEq ι] in
/-- 证明a的比较关系。 -/ private theorem depStrictBd (N : ℝ) : {a : ProjH dep | idlEqP p 1 a < N}.Finite :=
  (depBd4 (p := p) N).subset fun a (ha : idlEqP p 1 a < N) => ha.le
omit [DecidableEq ι] in
/-- 改写后证明左端表达式等于 Module.finrank K (smDep5 p dep K N)。 -/ private theorem finrankEq_43 (N : ℝ) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M) + Module.finrank K (natEqPoly p dep K N M) = Module.finrank K (smDep5 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
omit [DecidableEq ι] in
/-- 求出 Module.finrank K (natEqPoly p dep K N M) 的等价表达式。 -/ private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (psIdl K dep)} {s : Set (ProjH dep)}
    (h : Module.finrank K ↥(smDep5 p dep K N ⊓ M) = Module.finrank K ↥(smDep5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natEqPoly p dep K N M) = ({a : ProjH dep | idlEqP p 1 a < N} \ s).ncard := by
  have h₁ := finrankEq_43 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (depStrictBd (p := p) (dep := dep) N)
  have h₃ : smDep5 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : ProjH dep | idlEqP p 1 a < N} ∩ s) := finsuppUnion _ _
  have h₄ : Module.finrank K (smDep5 p dep K N) = {a : ProjH dep | idlEqP p 1 a < N}.ncard := rkEqNcard2 _
  rw [h, h₃, h₄, rkEqNcard2] at h₁
  omega
/-- 求出 Module.finrank K ↥(U ⊓ M.comap f) 的等价表达式。 -/ private theorem finrankEq_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) : Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq
/-- 改写后证明左端表达式等于 Module.finrank K ↥(smDep5 p dep K N ⊓ M)。 -/ private theorem finrankEq_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M.comap (algIndepEqZero dep K y).toLinearMap) = Module.finrank K ↥(smDep5 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, algIndepEqZero dep K z (algIndepEqZero dep K z' Q) = Q := fun z z' h Q => by
    rw [← trdeg2, h, depEqHom, AlgHom.id_apply]
  exact finrankEq_50 (f := (algIndepEqZero dep K y).toLinearMap)
    (U := smDep5 p dep K N) (g := (algIndepEqZero dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) y)
    (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) (-y)) M
/-- 利用外延性证明维数的比较关系。 -/ theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep4 dep K y ω θ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ finsuppWt p ω a ≤ θ}.ncard := by
  refine (finrankEqDep_5 (s := {a | θ < idlEqP p ω a}) (finrankEq_35 N y _)).trans ?_
  rw [← depE72 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp
/-- 利用外延性证明维数的比较关系。 -/ theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep6 p dep K τ γ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ γ ≤ finsuppWt p τ a}.ncard := by
  refine (finrankEqDep_5 (s := {a | idlEqP p τ a < γ}) rfl).trans ?_
  rw [← depE72 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp
/-- 以 Module.finrank K (smDep6 p dep K 1 (θ * N)) 为上界。 -/ theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (inrE dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (inrE dep) * Module.finrank K (DualCarrier p dep K N) ≤ Module.finrank K (smDep6 p dep K 1 (θ * N)) := by
  let w : inrE dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natBd p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (valPos16 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (natBd_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : ProjH dep | idlEqP p 1 a < N}.ncard : ℝ) ≤ (2 * N) ^ Fintype.card (inrE dep) / ((Fintype.card (inrE dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : ProjH dep | idlEqP p 1 a < N}.ncard ≤ {a : ProjH dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : idlEqP p 1 a < N) => ha.le) (finsuppBd2 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((finsuppLeCard hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, rkEqDep4, rkEqDep4]
  refine le_trans ?_ (cardLeFinsupp hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring
end APF.PPM.WCP
end
end

section -- P.M62172
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section comm
variable {A : Type} [CommRing A] {T : psIdl A dep}
end comm
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjH dep →₀ E}
/-- 用归纳法证明与子模有关的存在性结论。 -/ theorem powMemSubmod_3 (I : ProjH dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjH dep, domDeg p J = k • domDeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [domDeg], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ]
    refine EndFunc.monoSm (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJA, rfl⟩ _ rfl
    rw [mulEqDep]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJA]
    simpa using hL
end APF.PPM.WCP
end
end

section -- P.M64897
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]
variable (K) in
/-- 以 supported K {u | u ≠ y} 定义此量。 -/ abbrev saMvP (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}
omit [DecidableEq σ] in
/-- 证明 (X u : MvPolynomial σ K) ∈ saMvP K y。 -/ theorem mvPolyMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ saMvP K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩
variable (K) in
/-- 根据条件分段定义 θ。 -/ def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (saMvP K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolyMembership_33 h⟩
variable (K) in
/-- 以 Polynomial.aeval (X y) 定义此量。 -/ def ε (y : σ) : Polynomial (saMvP K y) →ₐ[saMvP K y] MvPolynomial σ K := Polynomial.aeval (X y)
variable {y : σ}
/-- 化简后得到 θ K y (X y) = Polynomial.X。 -/ theorem polynomialEq_63 : θ K y (X y) = Polynomial.X := by simp [θ]
/-- 求出 θ K y (X u) 的等价表达式。 -/ theorem polynomialEq_86 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolyMembership_33 h⟩ := by simp [θ, h]
/-- 用归纳法证明 θ K y a = Polynomial.C a。 -/ theorem polynomialEq_34 (a : saMvP K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact polynomialEq_86 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl
omit [DecidableEq σ] in
/-- 证明 ε K y Polynomial.X = X y。 -/ theorem polynomialEq_31 : ε K y Polynomial.X = X y := Polynomial.aeval_X _
omit [DecidableEq σ] in
/-- 证明 ε K y (Polynomial.C a) = a。 -/ theorem polynomialEqA (a : saMvP K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _
/-- 用归纳法证明 ε K y (θ K y Q) = Q。 -/ theorem qEq_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (polynomialEq_34 (algebraMap K (saMvP K y) c))).trans (polynomialEqA _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, polynomialEq_63, polynomialEq_31]
    · rw [polynomialEq_86 h, polynomialEqA]
/-- 用归纳法证明 θ K y (ε K y f) = f。 -/ theorem fEq_8 (f : Polynomial (saMvP K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, polynomialEqA, polynomialEq_31, polynomialEq_34, polynomialEq_63]
/-- 求出 θ K y (pderiv y Q) 的等价表达式。 -/ theorem pderivEqPoly_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (saMvP K y) c) := polynomialEq_34 (algebraMap K (saMvP K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, polynomialEq_63, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [polynomialEq_86 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]
/-- 改写后证明 monomial (a.erase y) c ∈ saMvP K y。 -/ theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ saMvP K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolyMembership_33 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1
/-- 求出 θ K y (monomial a c) 的等价表达式。 -/ theorem monomialEqPoly_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, polynomialEq_63, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact polynomialEq_34 ⟨_, monomialMembership_2 a c⟩
end theta
section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
omit [Fact p.Prime] [DecidableEq ι] in
/-- 求出 idlEqP p ω (Finsupp.single v k) 的等价表达式。 -/ theorem finsuppEqMul (v : inrE dep) (k : ℕ) : idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [DecidableEq ι] in
/-- 改写后证明 monomial a c ∈ smDep2 p dep K ω γ。 -/ theorem monomialDep3 {a : ProjH dep} {γ : ℝ} (h : idlEqP p ω a = γ) (c : K) : monomial a c ∈ smDep2 p dep K ω γ := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]
omit [DecidableEq ι] in
/-- 用归纳法证明左端元素属于 smDep2 p dep K ω (∑ i ∈ s, g i)。 -/ theorem prodMemSubmodDep_5 {κ : Type} (s : Finset κ) {f : κ → psIdl K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialDep3 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
omit [DecidableEq ι] in
/-- 改写后证明左端元素属于 smDep2 p dep K ω (∑ i, (r i - c i))。 -/ theorem detMemSubmodDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (psIdl K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ smDep2 p dep K ω (r i - c k)) : M.det ∈ smDep2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prodMemSubmodDep_5 _ fun i _ => h (s i) i) _
/-- 分情况证明系数的归属条件。 -/ theorem coeffMemSubmodDep_3 {y : inrE dep} {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : psIdl K dep) ∈ smDep2 p dep K ω (γ - k * (ω y.1.1 * natBd p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPoly_2, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · refine monomialDep3 ?_ _
    rw [← depIffSupp2.1 h a ha, ← hk, ← finsuppEqMul, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree
end APF.PPM.WCP.VarPderivCTheory
end
end

section -- P.M53441
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section ring
variable {K : Type} [CommRing K] {y : inrE dep}
/-- 求出 D p K (Finsupp.single x 1) (Q * R) 的等价表达式。 -/ theorem finsupp35 (x : inrE dep) (Q R : psIdl K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqInr x (Q * R), finsuppEqInr x Q, finsuppEqInr x R, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring
omit [Fintype ι] in
/-- 借助整数运算证明左端元素属于 saMvP K y。 -/ theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : inrE dep) :
    D p K (Finsupp.single x 1) (X u) ∈ saMvP K y := by
  refine supported_mono ?_ (finsupp18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega
/-- 用归纳法证明 D p K (Finsupp.single x 1) a ∈ saMvP K y。 -/ theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) {a : psIdl K dep} (ha : a ∈ saMvP K y) :
    D p K (Finsupp.single x 1) a ∈ saMvP K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c =>
    rw [finsuppEqInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)
/-- 用反证法证明 D p K (Finsupp.single y 1) Q = pderiv y Q。 -/
theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : psIdl K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqInr, Finset.sum_eq_single y, (finsupp18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp
variable (K y) in
/-- 给出 conj 的逐点定义。 -/ def conj (E : Module.End K (psIdl K dep)) : Polynomial (saMvP K y) →+ Polynomial (saMvP K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]
omit [Fintype ι] in
/-- 由定义直接得到 conj K y E f = θ K y (E (ε K y f))。 -/ theorem conjEq_3 (E : Module.End K (psIdl K dep)) (f : Polynomial (saMvP K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl
omit [Fintype ι] in
/-- 求出 (conj K y E)^[i] (θ K y Q) 的等价表达式。 -/ theorem conjEqPow (E : Module.End K (psIdl K dep)) (i : ℕ) (Q : psIdl K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjEq_3, qEq_3, pow_succ', mul_apply_eq_comp]
/-- 改写后证明关于ConstSaturation的断言。 -/ theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) : ConstSaturation (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjEq_3, conjEq_3, conjEq_3, map_mul, finsupp35, map_add, map_mul, map_mul, fEq_8, fEq_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjEq_3, polynomialEqA]; exact polynomialEq_34 ⟨_, finsuppMembership_4 hy x a.2⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjEq_3, polynomialEq_31]; exact polynomialEq_34 ⟨_, finsuppMembership_2 hy x y⟩⟩
/-- 用归纳法证明左端元素属于 smDep2 p dep K ω (γ - i * idlEqP p ω I)。 -/
theorem powMemSubmodDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (h : Q ∈ smDep2 p dep K ω γ) (I : ProjH dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ smDep2 p dep K ω (γ - i * idlEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明 natBd p y = 1。 -/ theorem oneEq_80 (hy : y.1.2 + 1 = dep y.1.1) : natBd p y = 1 := by
  rw [natBd, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
/-- 改写后证明 idlEqP p ω J = k * idlEqP p ω I。 -/ theorem mulEq_569 {ω : ι → ℝ} {I J : ProjH dep} {k : ℕ} (h : domDeg p J = k • domDeg p I) :
    idlEqP p ω J = k * idlEqP p ω I := by
  rw [depE, depE, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring
variable {K : Type} [Field K] [Infinite K]
/-- 用归纳法证明与理想有关的存在性结论。 -/ theorem powMemIdeal_4 (I : ProjH dep) (i : ℕ) {c : ℝ} (h : i * idlEqP p 1 I ≤ c) (Q : psIdl K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjH dep, idlEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powMemSubmod_3 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJA, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (mulEq_569 hJA).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE
/-- 选取 x 使 natBd p x * p = 1。 -/ theorem sEq_4 [CharP K p] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : inrE dep, natBd p x * p = 1 ∧ ∀ Q : psIdl K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp21 l j 1 hj]
    exact finsuppEqPderiv hy Q
end APF.PPM.WCP.VarPderivCTheory
end
end

section -- P.M08000
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
variable (p) in
/-- 用维特向量定义 wittVector_28。 -/ def wittVector_28 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ
variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
/-- 用维特向量定义 depAux_26。 -/ def depAux_26 (y : Pt p ι K) : psIdl K dep :=
  ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1)
    (WittVector.map (C : K →+* psIdl K dep) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)
variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
/-- 用维特向量定义 rangeWittVector_2。 -/ def rangeWittVector_2 (D : ℕ) (n : inrE dep → ℕ → A) (β : inrE dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-wittVector_28 p i ξ)) (n β i)
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M08415
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial
/-- 规定 ev A dep z (cardEqMap p dep c l i x) 的等价表达式。 -/
def PrimeDepCond_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : Pt p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (cardEqMap p dep c l i x) = rangeCoeff3 c (dep l) (wittVector_28 p i (z l)) x
/-- 规定 depAux_26 dep c K (wittVec2 p K z) 的等价表达式。 -/ def PrimeDepCond_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), depAux_26 dep c K (wittVec2 p K z) = dep23 p dep c K z
/-- 要求 constantCoeff (depAux_26 dep c K y) = 1。 -/ def PrimeDepCond_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : Pt p ι K), c 0 = 1 → constantCoeff (depAux_26 dep c K y) = 1
/-- 规定 gen dep K ν (depAux_26 dep c K y) 的等价表达式。 -/ def PrimeDepCond_30 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : Pt p ι K, gen dep K ν (depAux_26 dep c K y) =
        ev A dep (Pt.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i))
/-- 用存在条件刻画与子模有关的性质。 -/ def PrimeDepCond_25 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittMod p c → ∀ N : ℝ, N ≤ p → ∃ π : psIdl K dep →ₗ[K] DualCarrier p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : ProjH dep | S (mapDom p a)}).map π = natEqPoly p dep K N (restrictSupport K {a : ProjH dep | ¬ S (domDeg p a)})) ∧
      ∀ (y : Pt p ι K) (B M : Submodule K (psIdl K dep)), B.map π = natEqPoly p dep K N M → (B.map (LinearMap.mulLeft K (depAux_26 dep c K y))).map π =
          natEqPoly p dep K N (M.comap (algIndepEqZero dep K y).toLinearMap)
/-- 要求存在 n 使 InrD p (evalEqZero_3 ht f) D n。 -/ def PrimeDepCond_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : ProjH (elimInrDep dep) →₀ E) (ht : SmBd p K t) (f : A →ₐ[K] E) (T : psIdl A (elimInrDep dep)),
    WittMod p c → (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) → Function.Injective f → DepConstDep p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : Pt p (inrE dep) K, f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : inrE dep → ℕ → A) (M : ℕ), InrD p (evalEqZero_3 ht f) D n ∧ (∀ β : inrE dep, D + β.1.2 + 1 ≤ M) ∧ ∀ x : Pt p (inrE dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamA K A (inrE dep → ℕ)) (D : ℕ)
  (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c → ∀ (β : inrE dep) (ξ : WittVector p K),
    rangeWittVector_2 c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamA K A (inrE dep → ℕ)) (D : ℕ)
  (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c → ∀ (β : inrE dep) (ξ : WittVector p K) (M : ℕ), D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i)) * rangeWittVector_2 c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) ξ)) (n β (D + k))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamA K A (inrE dep → ℕ)) (D : ℕ) (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c → ∀ (y : Pt p ι K) (x : Pt p (inrE dep) K),
      (∀ β : inrE dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) → ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) =
        ∏ β : inrE dep, ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) (x β))) (n β (D + k))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamA K A (inrE dep → ℕ)) (D : ℕ) (n : inrE dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A), SACarrier p c F D n M ν → InrD p F D n → WittMod p c → ∀ y : Pt p ι K,
      ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1) (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) ∈ F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
/-- 要求存在 ϱ 使 Lift p K D t (dep23 p dep c K) ϱ ν。 -/ def PrimeDepCond_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittMod p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : ProjH (elimInrDep dep) →₀ E), SmBd p K t → (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) →
    ∃ (ϱ : psIdl K dep →ₐ[K] E) (ν : inrE dep → E), Lift p K D t (dep23 p dep c K) ϱ ν ∧ ∀ (x : Pt p (inrE dep) K) (y : Pt p ι K),
        (∀ β : inrE dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ iteratedPreimage p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (depAux_26 dep c K y) - val t x * J ∈ iteratedPreimage p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M53602
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial
namespace PrimeDepCond_6
/-- 求出 WittVector.map f (WittVector.frobenius ξ) 的等价表达式。 -/ theorem wittVectorEq_119 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) : WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _
/-- 求出 WittVector.map f (wittVector_28 p i ξ) 的等价表达式。 -/ theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) : WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => wittVectorEq_119 f ξ) i ξ
variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
/-- 证明维特向量的归属条件。 -/ theorem wittVectorMemN_3 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : rangeCoeff3 c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := toRHId h0 n ξ ν
  exact hg ▸ evalAdj h g
/-- 证明维特向量的归属条件。 -/ theorem wittVectorMemN_4 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : rangeCoeff3 c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := toRHId h0 n ξ ν
  exact hg ▸ polyN h hg0
end PrimeDepCond_6
open PrimeDepCond_6 in
/-- 利用单调性证明条件 PrimeDepCond_6。 -/ theorem elimValueValue (h : PrimeDepCond_13) : PrimeDepCond_6 := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := valEqZero53 K
  have hupAux : ∀ w w' : inrE dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) → (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    rangeCoeff3 c (dep l) (WittVector.map (algebraMap K A) (wittVector_28 p i (y l))) (ν l i) with he
  have h1 : ∏ β : inrE dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [ProdEqOneDep.depEqRange fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) = (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => rangeCoeff3 c (dep l) ξ (ν l i)) (wittVectorEq_49 _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True := F.prodGtTrue _ fun l _ => F.prodGtTrue _ fun i _ =>
      wittVectorMemN_3 hc.zero (F.powGtTrue (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈ F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prodMemSub hupAux _ fun l _ => F.prodMemSub hupAux _ fun i hi => ?_
    refine wittVectorMemN_4 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.powGtTrue (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hupAux _ _ (hs.logBd12 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hupAux w w' hw) h4 h3
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M78701
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial
namespace PrimeDepCond_31
variable {p : ℕ} [Fact p.Prime]
/-- 证明 wittVector_28 p i (z : WittVector p S) = z。 -/ theorem wittVectorEq_134 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    wittVector_28 p i (z : WittVector p S) = z := Function.iterate_fixed (map_intCast _ z) i
/-- 求出 val t (wittVec2 p K z) 的等价表达式。 -/ theorem wittVectorEqRange_4 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : ProjH (elimInrDep dep) →₀ E} {f : A →ₐ[K] E} {n : inrE dep → ℕ → A} {M : ℕ}
    (h : ∀ x : Pt p (inrE dep) K, val t x = f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i)))
    (z : inrE dep → ℤ) : val t (wittVec2 p K z) = f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [wittVec2, wittVectorEq_134, map_intCast]
/-- 利用外延性证明维特向量的等式。 -/ theorem aevalEqElimInr_2 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : Pt p ι K) : aeval (fun β : inrE dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (depAux_26 dep c K y) =
      ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [depAux_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, rangeCoeff, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]
end PrimeDepCond_31
open PrimeDepCond_31 in
/-- 分情况证明条件 PrimeDepCond_31。 -/ theorem depHcoeff (h1 : PrimeDepCond_26) (h2 : PrimeDepCond_29) (h3 : PrimeDepCond_20) (h4 : PrimeDepCond_17) (h5 : PrimeDepCond_6) :
    PrimeDepCond_31 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht hCutEqMin
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hvalAux⟩ := ht.inj3
  obtain ⟨n, M, h, hM, hNatDegreeEq_22⟩ := h1 p dep c K A E D t ht f T hc hCutEqMin hf hT hcoeff hvalAux
  obtain ⟨M', ν, g⟩ := h.exSubalgCarrier hc
  refine ⟨_, _, liftGt3 hc h g hM (wittVectorEqRange_4 hNatDegreeEq_22), fun x y hxy => ?_⟩
  have hR : AddCommMon fun u w : inrE dep → ℕ => ∀ β, w β ≤ u β := ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, rangeWittVector_2 c D n β (x β)), (iteratedPreimageIff ht).1 ?_, ?_⟩
  · have := (evalEqZero_3 ht f).prodDep2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => rangeWittVector_2 c D n β (x β)) fun β _ => (evalEqZero_3 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : inrE dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aevalEqElimInr_2, hNatDegreeEq_22, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β) M (hM β), ← h4 p dep c K A (evalEqZero_3 ht f) D n h hc y x hxy, ← map_sub]
    exact (iteratedPreimageIff ht).1 (h5 p dep c K A (evalEqZero_3 ht f) D n M' ν g h hc y)
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M44707
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial
namespace PrimeDepCond_26
/-- 求出 WittVector.map g (WittVector.frobenius ξ) 的等价表达式。 -/ theorem wittVectorEq_119 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl
/-- 求出 WittVector.map g (wittVector_28 p i ξ) 的等价表达式。 -/ theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [wittVector_28, Function.iterate_succ_apply] at ih ⊢
    rw [ih, wittVectorEq_119]
end PrimeDepCond_26
/-- 逐步推得条件 PrimeDepCond_26。 -/ theorem depHcoeff_2 (h : PrimeDepCond_13) : PrimeDepCond_26 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc hCutEqMin hf hT hcoeff hvalAux
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : inrE dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.appE2 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutEqMin I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : sm113 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iteratedPreimageIff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : iteratedPreimage p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutEqMin I β hI
    rw [map_zero]
    exact hb ((iteratedPreimageIff ht).1 hx)
  · rw [← hvalAux x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (elimInrDep dep) c A (valEqZero53 K) (Pt.map (algebraMap K A) x) β i (n β i), PrimeDepCond_26.wittVectorEq_49]
    rfl
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M36677
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial
/-- 利用外延性证明条件 PrimeDepCond_25。 -/ theorem depOut_3 (h : PrimeDepCond_30) : PrimeDepCond_25 := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, hRangeEqBy, htrAux⟩ := fNeSA (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hAlgEqEval2, hvalAux⟩ := ht.inj3
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzeroA : ∀ I l i, dep l ≤ i → p ^ i ≤ domDeg p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [hAlgEqEval2, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hRangeEqBy]
    exact valEqZero377 (hN.trans (castPosOutLe ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprodA⟩ := hT.appE2 hc K (Finset.univ.sup dep) fun I l => hzeroA I l _ (hM l)
  have real32 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzeroA I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : IsLocalIdeal p K ν T := hprodA ▸ prodRange hp real32 _
  have hε : ∀ I, ((endDep p K N).comp f.toLinearMap) (T.coeff I) = prodGt p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAlgEqEval2, prodGtEqDep, ← constEqCoeff (p := p), ← hRangeEqBy]
    rfl
  refine ⟨_, restrictEqDep hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (depAux_26 dep c K y)) = val (E := Module.End K (smDep5 p dep K N)) t y := by
    rw [h p dep c K A ν _ hc.zero real32 hM y, ← hprodA, ← hvalAux]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val (E := Module.End K (smDep5 p dep K N)) t y (val (E := Module.End K (smDep5 p dep K N)) t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [htrAux, htrAux, ← trdeg2, hy, depEqHom, AlgHom.id_apply]
  rw [← dep28 (htrAux y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, endEqMap]
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M35853
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial
namespace PrimeDepCond_17
/-- 求出 WittVector.map f (wittVector_28 p i ξ) 的等价表达式。 -/ private theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) : WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, ConstEqPderiv.wittEqCoeff13 hS, ConstEqPderiv.wittEqCoeff13 hS', map_pow, WittVector.map_coeff]
/-- 化简后得到 wittVector_28 p a ξ = wittVector_28 p b η。 -/ private theorem wittVectorEq_156 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : wittVector_28 p (a + e) ξ = wittVector_28 p (b + e) η) : wittVector_28 p a ξ = wittVector_28 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [wittVector_28, ← Function.iterate_add_apply, add_comm e] using h
end PrimeDepCond_17
open PrimeDepCond_17 in
/-- 借助整数运算证明条件 PrimeDepCond_17。 -/ theorem depMapProd_2 (h : PrimeDepCond_13) : PrimeDepCond_17 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [charIsRing, map_prod, mvPLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (valEqZero53 K), e, outPrEq hc.zero β.2 _ (hB.nil β _), Pt.map, ← wittVectorEq_49 _ (CharP.cast_eq_zero K p) (valEqZero53 K)]
  congr 2
  refine wittVectorEq_156 (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega, show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M92376
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial
/-- 求出 WittVector.map f (wittVector_28 p i ξ) 的等价表达式。 -/ private theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) : WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, wittFrob3, wittFrob3, map_pow, WittVector.map_coeff]
/-- 利用外延性证明条件 PrimeDepCond_30。 -/ theorem depSubsingletonOrNontrivial (h : PrimeDepCond_13) : PrimeDepCond_30 := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← depEqRange (fun l i => rangeCoeff3 c (dep l) (wittVector_28 p i (Pt.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, one81 hc]) hM, depAux_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeff c _ (gen dep K ν : psIdl K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : psIdl K dep →+* A).comp (C : K →+* psIdl K dep)) = algebraMap K A := RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : psIdl K dep →+* A) (WittVector.map C ξ) = WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, wittVectorEq_49, RingHom.coe_coe, gen19]
  rfl
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M31621
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep
/-- 分情况证明条件 PrimeDepCond_29。 -/ theorem depElimInr_3 : PrimeDepCond_29 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AddCommMon fun (m : ℕ) (w : inrE dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow5 D β.1.2), hw.2⟩) (F.prodDep2 hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := toRHId hc.zero (β.1.2 + 1) (-wittVector_28 p i ξ) (n β i)
  rw [hg]
  refine evalAdj (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.comapLinMap β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le, fun β' hβ => Pi.single_eq_of_ne hβ _⟩
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M41995
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep
/-- 借助整数运算证明条件 PrimeDepCond_20。 -/ theorem depRange : PrimeDepCond_20 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.zEqZero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, one47 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, rangeWittVector_2, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact mulEqOne36 hc (valEqZero53 K) (h.nil β i) _
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M83786
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_19
/-- 求出 wittVector_28 p i ((n : WittVector p S)) 的等价表达式。 -/ theorem wittVectorEq_134 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    wittVector_28 p i ((n : WittVector p S)) = (n : WittVector p S) := Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i
end PrimeDepCond_19
/-- 化简后得到条件 PrimeDepCond_19。 -/ theorem depUnfold_2 : PrimeDepCond_19 := by
  intro p _ ι _ _ dep c K _ z
  unfold depAux_26 dep23
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [wittVec2, PrimeDepCond_19.wittVectorEq_134, map_intCast]
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M96485
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial
/-- 改写后证明条件 PrimeDepCond_13。 -/ theorem depDepEq_4 : PrimeDepCond_13 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [dep49, Algebra.algebraMap_self, RingHom.id_apply]
  refine prodRangeEq (fun k hk => ?_) x
  rw [WittVector.map_coeff, valEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff, wittVector_28, wittFrob hp]
  rfl
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M56831
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial
/-- 改写后证明条件 PrimeDepCond_18。 -/ theorem depMapProd : PrimeDepCond_18 := by
  intro p _ ι _ dep c K _ y hc
  rw [depAux_26, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [rangeCoeff, constantCoeff_X, one81 hc]
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end

section -- P.M28689
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
/-- 构造满足支撑条件的 Q₁、γ₁。 -/ theorem depDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ smDep2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧ Q₁ ∈ supported K {u : inrE dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := VarPderivCTheory.sEq_4 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := VarPderivCTheory.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← VarPderivCTheory.qEq_3 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natBd p y = 1 := by rw [VarPderivCTheory.oneEq_80 hy, Pi.one_apply, one_mul]
  have hdx : idlEqP p 1 (Finsupp.single x 1) = natBd p x := by
    rw [VarPderivCTheory.finsuppEqMul, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : psIdl K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupp2.1 (VarPderivCTheory.coeffMemSubmodDep_3 hγ f.natDegree) a ha
    have h2 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (VarPderivCTheory.saMvP K y) p := charP_of_injective_algebraMap (algebraMap K (VarPderivCTheory.saMvP K y)).injective p
  have htriAux : VarPderivCTheory.ConstSaturation (VarPderivCTheory.conj K y E) := VarPderivCTheory.conjFinsupp hy x
  have oneLeExpExp (g : Polynomial (VarPderivCTheory.saMvP K y)) : (VarPderivCTheory.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← VarPderivCTheory.fEq_8 g, VarPderivCTheory.conjEqPow, hxp, VarPderivCTheory.pderivEqPoly_4]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((VarPderivCTheory.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : VarPderivCTheory.saMvP K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriAux.matNeZero4 oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetAux : ((M.det : VarPderivCTheory.saMvP K y) : psIdl K dep) = ((VarPderivCTheory.saMvP K y).val.mapMatrix M).det :=
      AlgHom.map_det (VarPderivCTheory.saMvP K y).val M
    rw [hdetAux]
    refine VarPderivCTheory.detMemSubmodDep (c := fun k => (k : ℝ)) fun i k => ?_
    have := VarPderivCTheory.coeffMemSubmodDep_3 (y := y) (VarPderivCTheory.powMemSubmodDep_4 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← VarPderivCTheory.conjEqPow] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ := Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valPos16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := VarPderivCTheory.matrixEqSum_11 fun i : Fin (f.natDegree + 1) => htriAux.natDegreeBound_6 f i
    rw [← VarPderivCTheory.polynomialEqA, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, VarPderivCTheory.conjEqPow, VarPderivCTheory.qEq_3]
    refine Ideal.mul_mem_left _ _ (VarPderivCTheory.powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valPos16 x).le
end APF.PPM.WCP
end
end

section -- P.M29515
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明 Q ∈ idealDep p c Q。 -/ theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : psIdl K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjH dep) Q ∈ idealDep p c Q := suppMem3 (by rw [depEqZero3]; exact h) Q
  rwa [depEqOne] at h0
/-- 用归纳法证明左端元素属于 idealDep p (k * idlEqP p 1 I) Q。 -/
theorem powMemIdealDep (I : ProjH dep) (k : ℕ) (Q : psIdl K dep) : (D p K I ^ k) Q ∈ idealDep p (k * idlEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep le_rfl Q
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMem ih I
/-- 用归纳法证明左端元素属于 smDep2 p dep K 1 (γ - k * idlEqP p 1 I)。 -/ theorem powMemDep_7 (I : ProjH dep) (k : ℕ) {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ smDep2 p dep K 1 (γ - k * idlEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
section smE
end smE
end APF.PPM.WCP.FinsuppWt
end
end

section -- P.M08473
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep natural37 : ι → ℕ} {K : Type} [Field K]
/-- 以 ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩ 定义此量。 -/ def mvPId12 (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) : inrE dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩
/-- 利用外延性证明 (mvPId12 h) 的单射性。 -/ theorem injectiveAux_68 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (mvPId12 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : inrE dep => w.1) huv)
variable (p) in
/-- 给出 depAux_51 的逐点定义。 -/ def depAux_51 (h : ∀ l, natural37 l ≤ dep l) : ProjH natural37 →+ ProjH dep :=
  up (mvPId12 h) fun v => p ^ (dep v.1.1 - natural37 v.1.1)
/-- 证明 (depAux_51 p h) 的单射性。 -/ theorem injectiveDep_3 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (depAux_51 p h) :=
  inj8 _ _ (injectiveAux_68 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
/-- 清除分母后证明 idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a。 -/
theorem depEq_77 (h : ∀ l, natural37 l ≤ dep l) (a : ProjH natural37) : idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a := by
  refine finsupp9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - natural37 v.1.1) * (p : ℝ) ^ natural37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natBd, mvPId12, Nat.cast_pow]
  rw [hd]
  field_simp
omit [Fact p.Prime] in
/-- 分情况证明和式的比较关系。 -/ theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) : (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self, Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega
/-- 求出 Pt.valBd3 i (x + y) 的等价表达式。 -/ theorem add135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valBd3 i (x + y) = Pt.valBd3 i x + Pt.valBd3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)
variable {h : ∀ l, natural37 l ≤ dep l} {φ : psIdl K natural37 →ₐ[K] psIdl K dep}
/-- 求出 ev K dep z (φ Q) 的等价表达式。 -/ theorem aevalEq_11 (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : psIdl K natural37) :
    ev K dep z (φ Q) = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q
/-- 改写后证明左端表达式等于 C R。 -/ theorem depEq_71 (R : psIdl K dep) :
    ev K dep (Pt.map (C : psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) R = C R := by
  have := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) R
  rw [depEqQ] at this
  exact this.symm
/-- 求出 isRelBind p dep K (φ Q) 的等价表达式。 -/
theorem depEqMonom_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (Q : psIdl K natural37)
    {s : Finset (ProjH natural37)} (hs : (isRelBind p natural37 K Q).support ⊆ s) : isRelBind p dep K (φ Q) = ∑ I ∈ s, monomial (depAux_51 p h I) (φ (D p K I Q)) := by
  rw [isRelBind, aevalEq_11 hφ, add135, eval10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep (psIdl K dep))) (monomial I 1) = monomial (depAux_51 p h I) 1 := by
    refine monomial6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← aevalIdEqZero (p := p) (mvPId12 h v)]
    rfl
  rw [hm, ← aevalEq_11 hφ, depEq_71, C_mul_monomial, mul_one]
/-- 求出 φ (D p K I Q) 的等价表达式。 -/ theorem algebraMapEq_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (I : ProjH natural37)
    (Q : psIdl K natural37) : φ (D p K I Q) = D p K (depAux_51 p h I) (φ Q) := by
  classical
  rw [pderiv2 (depAux_51 p h I), depEqMonom_2 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJA
  rw [coeff_monomial, ite_eq_right ((injectiveDep_3 h).ne hJA)]
/-- 改写后证明 φ R ∈ idealDep p c (φ Q)。 -/ theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) {c : ℝ}
    {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapEq_80 hφ]
    exact suppMem3 (by rwa [depEq_77]) _
  exact hle hR
/-- 选取 Q 使 φ Q = R。 -/ theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {R : psIdl K dep} {γ : ℝ} (hγ : R ∈ smDep2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : inrE dep, natural37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : inrE dep, p ^ (dep w.1.1 - natural37 w.1.1) ∣ b w) : ∃ Q ∈ smDep2 p natural37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supp3 hφ (R := R) fun b hb =>
    neZeroLeLog (injectiveAux_68 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (mvPId12 h v)
  refine ⟨Q, depIffSupp2.2 fun a ha => ?_, hQ⟩
  rw [← depEq_77 h]
  exact depIffSupp2.1 hγ _ (hs a ha)
end APF.PPM.WCP.FinsuppWt
end
end

section -- P.M82888
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}
/-- 用反证法证明支撑的等价条件。 -/ theorem supportedIffSupport : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)
/-- 借助整数运算证明 pderiv u Q ∈ supported K {u | u ≠ y}。 -/ theorem pderivMemSupported_2 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supportedIffSupport] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega
/-- 证明 pderiv y Q = 0。 -/ theorem pderivEqZero_12 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl
end supported
variable {y : inrE dep} {Q : psIdl K dep}
/-- 借助整数运算证明左端元素属于 supported K {u | u ≠ y}。 -/ theorem finsuppMemSupported (hy : y.1.2 + 1 = dep y.1.1) (v : inrE dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [finsuppEqInr]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderivMemSupported_2 h u)
  refine supported_mono ?_ (finsupp18 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega
/-- 用反证法证明 D p K (Finsupp.single y 1) Q = 0。 -/ theorem finsuppEqZero_7 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [finsuppEqInr]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderivEqZero_12 h, mul_zero]
  · rw [(finsupp18 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))
/-- 选取 i 使 (T ^ i) x ≠ 0。 -/ theorem powDistinct_7 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', mul_apply_eq_comp] at hn⟩
/-- 选取 R 使 R ≠ 0。 -/ theorem pderivEqZero_8 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) : ∃ (R : psIdl K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ smDep2 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ idealDep p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : inrE dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : ProjH dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : inrE dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp34 y.1.1 h0 y.1.2 y.2]
    exact finsuppEqZero_7 hy hs
  obtain ⟨i, hi, hNeA, hz⟩ := powDistinct_7 hQ htop
  have hdegAux : idlEqP p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsuppEqMul _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * idlEqP p 1 I ≤ 1 := by
    rw [hdegAux, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * idlEqP p 1 I, hNeA, powMemDep_7 I i hγ, ?_, idealBd hi1 Q (powMemIdealDep I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (valNonneg32 I))
  · clear hi hNeA hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact finsuppMemSupported hy _ ih
  · refine pderivEqZero5 (p := p) fun v hvAux => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hvAux
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp34 y.1.1 h0 j hj, ← hI, hk, pow_succ, mul_apply_eq_comp, hz, map_zero]
end APF.PPM.WCP.FinsuppWt
end
end

section -- P.M58801
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep natural37 : ι → ℕ} {K : Type} [Field K]
variable (p K dep natural37) in
/-- 给出 depAux_49 的逐点定义。 -/ def depAux_49 : psIdl K natural37 →ₐ[K] psIdl K dep := ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep K))
/-- 用线性估计证明 idealDep p c' R ≤ idealDep p (c + c') Q。 -/
theorem idealDepBound_2 {c c' : ℝ} {Q R : psIdl K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWt.idealBd (by linarith) Q (idealDepMem2 h I)
omit [Fintype ι] [DecidableEq ι] in
/-- 求出 depAux_49 p dep natural37 K (X v) 的等价表达式。 -/ private theorem depEq_82 [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) :
    depAux_49 p dep natural37 K (X v) = X (FinsuppWt.mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1) := by
  rw [depAux_49, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.mvPId12 h v)]
  rfl
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 求出 grpOver p dep K (X l) 的等价表达式。 -/ private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
/-- 证明左端元素属于 idealDep p c (depAux_49 p dep natural37 K Q)。 -/
theorem depLiftMem [CharP K p] (h : ∀ l, natural37 l ≤ dep l) {c : ℝ} {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) :
    depAux_49 p dep natural37 K R ∈ idealDep p c (depAux_49 p dep natural37 K Q) := FinsuppWt.comapIdealMem (depEq_82 h) hR
/-- 逐步推得左端表达式等于 grpOver p dep K f。 -/ theorem depEqGrpOver [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (h0 : ∀ l, 1 ≤ natural37 l) (f : MvPolynomial ι K) :
    depAux_49 p dep natural37 K (grpOver p natural37 K f) = grpOver p dep K f := by
  have : (depAux_49 p dep natural37 K).comp (grpOver p natural37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - natural37 l + (natural37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, grpEqDep h0, map_pow, depEq_82 h, grpEqDep fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f
/-- 选取 Q' 使 Q' ≠ 0。 -/ theorem submodDepDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u : inrE dep | u ≠ y}) :
    ∃ (Q' : psIdl K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧ γ' ≤ γ ∧ depAux_49 p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', ext16, hRs, hR0Aux⟩ := FinsuppWt.pderivEqZero_8 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWt.existsBaseChangeToAffine (depEq_82 hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Aux := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Aux
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWt.supportedIffSupport.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWt.pDvd (hR0Aux w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ ext16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])
omit [DecidableEq ι] in
/-- 选取 h 使 h ≠ 0。 -/ private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) : ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm
/-- 选取 Q' 使 Q' ≠ 0。 -/ private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'
/-- 用归纳法证明与多元多项式有关的存在性结论。 -/ theorem mvPolyNeIsHomog_2 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)
end APF.PPM.WCP
end
end

section -- P.M81211
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]
variable {φ : κ → ι} (h : ∀ k, natural37 k = dep (φ k))
variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
/-- 用线性估计证明积的归属条件。 -/ theorem qMemSubmodDep_10 {v : inrE dep} {k : ℕ} (hQ : X v ^ k * Q ∈ smDep6 p dep K ω γ) :
    Q ∈ smDep6 p dep K ω (γ - k * (ω v.1.1 * natBd p v)) := by
  refine depIffSupp4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupp4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith
variable [DecidableEq ι] {n : ℕ} {T : Finset ι}
/-- 证明 (dep10 dep K n T y).F 的单调性。 -/ theorem monotoneDep_2 (y : Pt p ι K) : Monotone (dep10 dep K n T y).F :=
  fun _ _ hx _ hQ => WVD.monotoneMvP (R := K) (fun v : inrE dep => -(dep3 p n T v : ℤ)) hx hQ
/-- 改写后证明左端元素属于 (dep10 dep K n T y).F 0。 -/ theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (psIdl K dep) c ∈ (dep10 dep K n T y).F 0 := by
  show algIndepEqZero dep K y (algebraMap K (psIdl K dep) c) ∈ (WVD.mvP14 K fun v : inrE dep => -(dep3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WVD.mvPMem _ c
/-- 利用单调性证明乘方的归属条件。 -/ theorem depDep7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (dep10 dep K n T y).F (-s)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupp3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (dep3 p n T) a := WVD.mvPolyIff_3.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (dep3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
omit [Fintype ι] in
/-- 改写后证明左端元素属于 smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I)。 -/ theorem depMemSubmodDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (psIdl K dep)}
    (hη : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjH fun _ : κ => m + 1) :
    algIndepEqZero dep K y (ev K _ η (monomial I 1)) ∈ smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I) := by
  classical
  rw [sum14]
  refine depDep7 hn (depMem7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp
end APF.PPM.WCP.SigDep
end
end

section -- P.M19792
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {d n : ℕ}
variable {K : Type} [Field K]
/-- 用反证法证明与积有关的存在性结论。 -/ theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n), 0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WVD.constantCoeffEqZero_3 (n * d) M
  refine ⟨D, fun p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := hD (WVD.dep37 (p := p) (n := d) (k := K)) (rename polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective polyMvP3 injInr3 (by simpa using h))) (renameMemSupp Q) (renameA hQ)
    (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hAdjoinMembership hAevalEqAlgebraMap_4
  refine hH ?_
  rw [gEqZero3 hAdjoinMembership hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [rename4]
    exact rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
end APF.PPM.WCP.ArFm
end
end

section -- P.M90144
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}
omit [Fact p.Prime] [CharP K p] in
/-- 改写后证明左端表达式等于 ev K _ z Q。 -/ theorem mvPolyEq_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : psIdl K (fun _ : Fin d => m + 1)) : WVD.ev K z (rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WVD.ev, aeval_rename]
  rfl
/-- 证明与和有关的存在性结论。 -/ theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WVD.V d) K} (hP : P ∈ supported K {v : WVD.V d | v.2 ≤ m}) :
    ∃ Q : psIdl K (fun _ : Fin d => m + 1), rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvAux => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvAux
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩
variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}
/-- 分情况证明关于多项式的断言。 -/ theorem polynomialDvdArithAction_2 {P : MvPolynomial (WVD.V 2) K} (hP : WVD.elim2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WVD.ev K (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P := by
  -- 按条件 hM 是否成立分支。
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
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
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptAux : (fun i => W ((WVD.arActA (B' b) ![u ^ e * u', l] + ε) i)) = WVD.arActA (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WVD.arActA B (fun i => W (ε i)) i) := by
    rw [WVD.arAct5, WVD.arAct4, hB, WVD.arEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WVD.wittEqAct]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WVD.MemSupportedPoleTheory.centerInv (Z := W u) (S := ![W u', W l]) (η := WVD.arActA B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnAux_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnAux_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WVD.AnalyticAtH.arActA hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptAux] at key
    have := WVD.sfE φ (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring
/-- 分情况证明关于多项式的断言。 -/ theorem polynomialDvdArithAction [Infinite k] {Q : psIdl K (fun _ : Fin 2 => m + 1)}
    (hP : WVD.elim2 B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjH (fun _ : Fin 2 => m + 1)) : Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WVD.arActA (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WVD.arActA (B' b) ![u ^ e * u', l] with hx
  set w : inrE (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) = (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelBind p _ K Q)).coeff I := by
    rw [coeff_map, pderiv2]; rfl
  rw [hG]
  refine WVD.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValEqValUnit : ∀ v : inrE (fun _ : Fin 2 => m + 1), (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := polynomialDvdArithAction_2 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvPolyEq_32, eval10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValEqValUnit]
end APF.PPM.WCP.XNeZeroWt
end
end

section -- P.M43222
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
section PairComm
variable (F : Type) [Field F] [NumberField F]
/-- 以 Nat.clog 2 (finrank ℚ F) + 2 定义此量。 -/ def indicator2 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
/-- 用维数定义 logAux_4。 -/ def logAux_4 : ℝ := Real.log (3 * finrankExp F) + logRootDiscr F
end PairComm
/-- 以 ∑ J, (c J : R) * phaseAux s ∅ J 定义此量。 -/
def valueAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R := ∑ J, (c J : R) * phaseAux s ∅ J
/-- 将 lift、opTgt组织成一组数据。 -/ structure NumFieldLiftValueHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) : Prop where
  lift : ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  opTgt : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) → ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ
/-- 要求存在 r 使 r ≤ 7 * indicator2 F。 -/ def NumFieldIndicatorEq_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * indicator2 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F)) ∧ NumFieldLiftValueHouseData s (10 ^ 5 * indicator2 F ^ 2 * logAux_4 F)
/-- 用和式定义 phaseAux_6。 -/ def phaseAux_6 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R) (g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) R) (I : CardCarrier_2 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * phaseAux s I'.1 J
/-- 限制 |(c J : ℝ)| * Real.exp (ℓ * J.card) 的上界。 -/ def ExpCard {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop := ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B
/-- 将 g、unit 等组织成一组数据。 -/ structure NumFieldMatrixUnitHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ) (ℓ H T : ℝ) where
  g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card = I.1.card
  rank : CardCarrier_2 m r → ℕ
  rank_inj : Function.Injective rank
  cut : ℕ
  shift : ∀ I, ∃ c, (rank I < cut → valueAux s c = 0) ∧ phaseAux_6 s g I c = 1 ∧ (∀ I', rank I < rank I' → phaseAux_6 s g I' c = 0) ∧
    ∀ J, |c J| ≤ if J.card = I.1.card then 1 else 0
  flat : ∀ x : 𝓞 F, RedBaseCond m x → ∃ c, valueAux s c = x ∧ (∀ I, cut ≤ rank I → phaseAux_6 s g I c = 0) ∧ ExpCard ℓ c (Real.exp T * house (x : F) + Real.exp H)
/-- 将 r、r_le 等组织成一组数据。 -/ structure NumFieldRLeIndicatorEqData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * indicator2 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  flag : ∀ m, m < n → NumFieldMatrixUnitHouseData s (m + 1) ℓ H T
/-- 用对数定义 indicatorEqLog。 -/ def indicatorEqLog (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1))
/-- 以 (100 * n * indicator2 F) ^ (n + 3) 定义此量。 -/ def indicatorEq_3 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * indicator2 F) ^ (n + 3)
/-- 规定Nonempty所需满足的全称条件。 -/ def NumFieldIndicatorEq : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (NumFieldRLeIndicatorEqData F n K (indicatorEqLog F n K) (indicatorEq_3 F n))
end Arithmetic.AllDegreesForm
end
end

section -- P.M67895
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section Defs
variable {F : Type} [Field F] [NumberField F]
/-- 要求存在 m 使 Algebra.trace ℚ F (g * (b i : F)) = m。 -/ def TraceHouseCond {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
/-- 要求存在 g 使 TraceHouseCond b g。 -/ def HouseFinrankCond {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, TraceHouseCond b g ∧ house (x - g) ≤ ε
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def HouseFinrankCond_2 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧ ∀ i, house (b' i) * G ≤ 4
/-- 要求存在满足绝对范数条件的 y。 -/ def IdealLogCond (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
/-- 以 aeval (fun i => C (s i) + X i) P 定义此量。 -/ def mvPolyAux_25 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
/-- 要求 η.coeff μ = η'.coeff μ。 -/
def DegreeCoeffCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
/-- 要求以 B 为上界。 -/ def DegreeHouseCond {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
/-- 要求 (∀ i, P.degreeOf i ≤ k) 等条件。 -/ def DegreeOfCoeffCond {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
/-- 将 matrixCard、normLeHeight 等组织成一组数据。 -/ structure IsPresentation {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  matrixCard : NumFieldLiftValueHouseData s Λ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logAux_4 F + Real.log (expLog F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ HouseFinrankCond_2 (fun i => valueAux s (c i)) G ∧ ∀ i, ExpCard ℓ (c i) (2 * G)
end Defs
/-- 要求存在满足共轭绝对值条件的 s。 -/ def NumFieldIndicatorEq_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * indicator2 F * finrank ℚ F * finrankExp F ≤ g →
  ∃ (s : Fin (indicator2 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧ HouseFinrankCond_2 (fun i => valueAux s (c i)) ((2 * g) ^ indicator2 F * g) ∧
    ∀ i, ExpCard (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ indicator2 F * g))
/-- 要求存在 s 使 house (s : F) ≤ Real.exp (7 * D)。 -/
def NumFieldFinrankCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  HouseFinrankCond_2 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logAux_4 F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) → ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, TraceHouseCond b g → HouseFinrankCond b ((s : F) * g) ε → IdealLogCond g (Real.exp (7 * D)) ε D
/-- 要求存在 a 使 a ≠ 0。 -/ def NumFieldLogCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * logAux_4 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 → IdealLogCond (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldHouseCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * indicator2 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExp F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - valueAux t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ indicator2 F * (Real.exp A + 2)
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldFinrankCond_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → HouseFinrankCond_2 b G → a ≠ 0 → house (a : F) ≤ Real.exp A → logAux_4 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (indicator2 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, valueAux t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * indicator2 F * A) ∧ ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * indicator2 F * A) * (1 + house ((a * x : 𝓞 F) : F))
/-- 要求 ℤ, M.mulVec k = 0 等条件。 -/ def MatrixMulVecCond : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
/-- 要求满足 NumFieldIndicatorEq_3。 -/
def ArithAllDegreesFormCond_26 : Prop := NumFieldIndicatorEq_2 → NumFieldFinrankCond_59 → NumFieldLogCond_2 → NumFieldHouseCond_2 → NumFieldFinrankCond_50 →
  MatrixMulVecCond → NumFieldIndicatorEq_3
/-- 用多元多项式定义 evalEqZero_4。 -/ def evalEqZero_4 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldHouseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) → (∀ P, DegreeOfCoeffCond ℓ k P B → DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', DegreeOfCoeffCond (r := r) ℓ k P B → DegreeOfCoeffCond ℓ k' P' B' → DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, ExpCard ℓ c B → ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c
/-- 要求满足 NumFieldLiftValueHouseData s' (10 * Λ + 5)。 -/
def NumFieldExpCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumFieldLiftValueHouseData s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → NumFieldLiftValueHouseData s' (10 * Λ + 5)
/-- 要求存在 c 使 valueAux s c = x。 -/ def NumFieldValueCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), IsPresentation s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ExpCard ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
/-- 用存在条件刻画与指数函数有关的性质。 -/ def NumFieldMvPolyCond_47 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  IsPresentation s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = evalEqZero_4 s ∧ ∀ j, DegreeOfCoeffCond ℓ 2 (κ j) (Real.exp (8 * Λ))
/-- 要求存在满足指数函数条件的 P。 -/ def NumFieldDifferentIdealCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  IsPresentation s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ DegreeOfCoeffCond ℓ 4 P (Real.exp (40 * Λ))
/-- 要求存在满足乘方条件的 P。 -/ def NumFieldSurjectiveCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) → (∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C (δ ^ m ^ 3) * η)
/-- 用存在条件刻画与多元多项式有关的性质。 -/ def IdealMvPolyCond_19 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
/-- 用存在条件刻画与多元多项式有关的性质。 -/ def NumFieldIdealCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (valueAux s) → M.IsMaximal → evalEqZero_4 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evalEqZero_4 s) ∧ ∃ t ∉ M, ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)
/-- 要求 P ∈ evalEqZero_4 s ^ a。 -/ def NumFieldSurjectiveCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (valueAux s) → (∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → P ∈ evalEqZero_4 s ^ a
/-- 要求存在满足指数函数条件的 P'。 -/ def NumFieldMvPolyCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  1 ≤ B → ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → DegreeHouseCond ℓ (a + 1) (mvPolyAux_25 s P) B →
    ∃ P', DegreeCoeffCond (a + 1) (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧ DegreeOfCoeffCond ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
/-- 要求存在满足指数函数条件的 P。 -/ def NumFieldMvPolyCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ η, DegreeHouseCond ℓ m η B → ∃ P, DegreeHouseCond ℓ m (η - mvPolyAux_25 s P) (Real.exp (10 * m * Λ)) ∧
    DegreeOfCoeffCond ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ))
/-- 要求存在满足指数函数条件的 P'。 -/ def NumFieldMvPolyCond_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ P, DegreeHouseCond ℓ m (mvPolyAux_25 s P) B → ∃ P', DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧
    DegreeOfCoeffCond ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (200 * m ^ 3 * Λ))
end Arithmetic.AllDegreesForm
end
end

section -- P.M36312
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 给出 addSubmonoidIffCoeff 的逐点定义。 -/ def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
/-- 以 Ideal.span (Set.range X) ^ m 定义此量。 -/ def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
/-- 用共轭绝对值定义 supportHouse_3。 -/ def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
/-- 规定多元多项式所需满足的全称条件。 -/ def ConstantCoeffMvPolyCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, DegreeCoeffCond m (aeval Φ (aeval G η)) η ∧ DegreeCoeffCond m (aeval G (aeval Φ η)) η
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldFinProdFinEquivCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, RedBaseCond m x → ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C x) ∧ DegreeOfCoeffCond ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (NumFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
/-- 要求存在 b 使 HouseFinrankCond_2 b G。 -/ def NumFieldFinrankCond_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * finrankExp F * house (Δ : F) ≤ G → ∃ b, HouseFinrankCond_2 b G ∧ ∀ i, Δ ∣ b i
/-- 要求存在 r 使 r ≤ 9 * indicator2 F。 -/ def NumFieldHouseCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logAux_4 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicator2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1)))
/-- 要求满足 NumFieldHouseCond_8。 -/ def ArithAllDegreesFormCond_24 : Prop := NumFieldIndicatorEq_3 → NumFieldIndicatorEq_2 → NumFieldExpCond_4 → NumFieldHouseCond_8
/-- 要求满足 NumFieldMvPolyCond_47。 -/ def ArithAllDegreesFormCond_25 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldMvPolyCond_47
/-- 要求满足 NumFieldDifferentIdealCond_2。 -/ def ArithAllDegreesFormCond_32 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldDifferentIdealCond_2
/-- 要求满足 NumFieldIdealCond_9。 -/ def ArithAllDegreesFormCond_22 : Prop := IdealMvPolyCond_19 → NumFieldIdealCond_9
/-- 要求满足 NumFieldSurjectiveCond_2。 -/ def ArithAllDegreesFormCond_27 : Prop := NumFieldIdealCond_9 → NumFieldSurjectiveCond_2
/-- 要求满足 NumFieldMvPolyCond_30。 -/
def ArithAllDegreesFormCond_31 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldMvPolyCond_47 → NumFieldDifferentIdealCond_2 → NumFieldSurjectiveCond_2 → NumFieldMvPolyCond_30
/-- 要求满足 NumFieldMvPolyCond_59。 -/ def ArithAllDegreesFormCond_30 : Prop := NumFieldHouseCond → NumFieldMvPolyCond_59
/-- 要求满足 NumFieldMvPolyCond_52。 -/ def ArithAllDegreesFormCond_23 : Prop := NumFieldHouseCond → NumFieldMvPolyCond_30 → NumFieldMvPolyCond_59 → NumFieldMvPolyCond_52
/-- 要求满足 NumFieldIndicatorEq。 -/
def ArithAllDegreesFormCond_20 : Prop := NumFieldHouseCond_8 → NumFieldHouseCond → NumFieldMvPolyCond_52 → NumFieldFinProdFinEquivCond → NumFieldIndicatorEq
/-- 要求满足 NumFieldDifferentIdealCond。 -/ def ArithAllDegreesFormCond_83 : Prop := NumFieldDifferentIdealCond_3 → NumFieldSurjectiveCond → NumFieldDifferentIdealCond
/-- 要求满足 NumFieldHeightOneSpectrum_11。 -/ def ArithAllDegreesFormCond_79 : Prop := NumFieldDifferentIdealCond_3 → NumFieldHeightOneSpectrum_11
end Arithmetic.AllDegreesForm
end
end

section -- P.M89471
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 要求 Real.exp (-logRootDiscr F) ≤ house x。 -/ def NumFieldExpCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  TraceHouseCond (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscr F) ≤ house x
/-- 要求存在满足共轭绝对值条件的 y。 -/ def NumFieldExpCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscr F) → ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧ (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R → (∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) → s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε
/-- 要求满足 NumFieldExpCond_6。 -/ def ArithAllDegreesFormCond_75 : Prop := NumFieldExpCond_7 → NumFieldExpCond_6
/-- 限制 (R / (4 * finrankExp F)) ^ finrank ℚ F 的上界。 -/ def NumFieldFinrankExpCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExp F)) ^ finrank ℚ F ≤ (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)
/-- 要求存在满足维数条件的 T。 -/ def NumFieldFinrankCond_158 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), HouseFinrankCond_2 b G → ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, TraceHouseCond b t) ∧
    ∀ g, TraceHouseCond b g → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (g - t)
/-- 规定绝对范数所需满足的全称条件。 -/ def NumFieldIdealCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) → (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^ finrank ℚ F
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldHouseCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ), (∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCond b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤ T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)
/-- 要求满足 NumFieldFinrankCond_59。 -/ def ArithAllDegreesFormCond_64 : Prop := NumFieldFinrankExpCond → NumFieldFinrankCond_158 → NumFieldIdealCond_7 →
  NumFieldHouseCond_4 → NumFieldExpCond_6 → NumFieldFinrankCond_59
/-- 由 h 推出 NumFieldFinrankCond_59。 -/ theorem arithmeticAllDegreesForm_67 (hl : NumFieldExpCond_7) (hlo : ArithAllDegreesFormCond_75)
    (hb : NumFieldFinrankExpCond) (hc : NumFieldFinrankCond_158) (hi : NumFieldIdealCond_7) (hn : NumFieldHouseCond_4)
    (h : ArithAllDegreesFormCond_64) : NumFieldFinrankCond_59 := h hb hc hi hn (hlo hl)
end Arithmetic.AllDegreesForm
end
end

section -- P.M70444
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module nonZeroDivisors
/-- 改写后证明x的归属条件。 -/ private lemma xMemFractionalIdeal_2 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩
/-- 利用单调性证明判别式的比较关系。 -/ private lemma oneLeNorm_10 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) (hx0 : x ≠ 0) : 1 ≤ |Algebra.norm ℚ x| * ((discr F).natAbs : ℚ) := by
  set 𝔡 := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hFractionalIdealDistinct_2 : 𝔡 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 𝔡⁻¹ := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hD, ← mul_inv_cancel₀ hFractionalIdealDistinct_2]
    gcongr
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr (xMemFractionalIdeal_2 hx)
  obtain ⟨J, hJA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hJ0Aux : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, eq_comm, mul_eq_zero, FractionalIdeal.spanSingleton_eq_zero_iff, FractionalIdeal.coeIdeal_eq_zero] at hJA
    exact hJA.elim hx0 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hnorm := congrArg FractionalIdeal.absNorm hJA
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)] at hnorm
  rw [← hnorm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0Aux⟩)
/-- 给出 |(Algebra.norm ℚ x : ℝ)| 的上界。 -/ private lemma normHouse {F : Type} [Field F] [NumberField F] (x : F) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  calc ‖Algebra.norm ℚ x‖ ≤ ‖σ x‖ * house x ^ (finrank ℚ F - 1) := h
    _ ≤ house x * house x ^ (finrank ℚ F - 1) := by
        gcongr
        · exact pow_nonneg (house_nonneg x) _
        · exact norm_embedding_le_house x σ
    _ = house x ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得条件 NumFieldExpCond_7。 -/ theorem finrankFinrankPos_8 : NumFieldExpCond_7 := by
  intro F _ _ x hx hx0
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| * |(discr F : ℝ)| := by
    have := oneLeNorm_10 hx hx0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  have hpowA : |(discr F : ℝ)|⁻¹ ≤ house x ^ finrank ℚ F := ((inv_le_iff_one_le_mul₀ hD).mpr h1).trans (normHouse x)
  have hh : 0 < house x := by
    rcases (house_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow finrank_pos.ne'] at hpowA
      exact absurd hpowA (not_le.mpr (inv_pos.mpr hD))
  have diffExp := Real.log_le_log (inv_pos.mpr hD) hpowA
  rw [Real.log_inv, Real.log_pow] at diffExp
  rw [← Real.exp_log hh, Real.exp_le_exp, logRootDiscr, ← neg_div, div_le_iff₀ hd]
  linarith
end Arithmetic.AllDegreesForm
end
end

section -- P.M87434
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 用存在条件刻画与共轭绝对值有关的性质。 -/ def NumFieldBasisCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), BasisFinrankHouseGramSchmidtData F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧ ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧ (∀ j, house (ω' j) ≤ 2 * expLog F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j
/-- 规定多元多项式所需满足的全称条件。 -/ def NumFieldMvPolyCond_78 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) → (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ → DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))
/-- 规定指数函数所需满足的全称条件。 -/ def MvPolyExpCond_3 : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧ (∀ i : Fin r, DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k Q B' → DegreeOfCoeffCond ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B'
/-- 要求满足 ArithAllDegreesFormCond_32。 -/ def ArithAllDegreesFormCond_62 : Prop :=
  NumFieldBasisCond_4 → NumFieldMvPolyCond_78 → MvPolyExpCond_3 → ArithAllDegreesFormCond_32
end Arithmetic.AllDegreesForm
end
end
