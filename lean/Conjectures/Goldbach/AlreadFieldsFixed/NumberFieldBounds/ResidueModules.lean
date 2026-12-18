import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeConstants2

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 在格表达式中组合消失条件，控制良素数处的秩与误差。 从素数集合的最小元和对数界出发，控制约化产生的误差。 -/

/- P.M74154 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ} (ξ : SubmodZModCarrier W n) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
def subAux_29 (x : G.DepTight dep (ι → WittVectorSubfieldCarrier p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.rkE dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def subAux_57 (s : UFRep) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (x : sm6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => G.UFRep.S dep s (G.ptA y a)).eval (subAux_29 ξ Z w σ)
def relDep_2 (s : UFRep) : ℝ :=
  RLat.rel ((G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ Z w σ))
    ((G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ Z w σ))
end Values

def DepCardCond_3 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s

def NormFinrankPrimeCond (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e →
    ∃ L : RelativeAr T s m (fun v l => logNorm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (ξ : SubmodZModCarrier W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* WittVectorSubfieldCarrier p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → MSS → ZMod (p ^ T.n))
        (w : G.mat2 T.dep → A → WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (τ M) ∧ ModuleRealization ζ ξ (σ ^ 2) l ∧ LocU (fun ω α => Z α ω) ∧
        IsFrame (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p, (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
            RLat.val ((x.map (G.DepTight.map fun v : Pt T => y' v.1)).eval (subAux_29 ξ Z w σ))| ≤
              saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))

def NumFieldOrderReductionCond_8 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m : ℕ) (J : ℝ), OrderHypotheses T s m → RulesCond T →
    sizeMvPoly (P m) F ≤ J → NormFinrankPrimeCond F T s m (P m) J

def AbcAt3 : Prop := ∀ D P : ℕ → ℕ, DepCardCond_3 D → NumFieldOrderReductionCond_8 P → NumFieldRulesCondCond (constantM D P)

open Classical in
def PrimeNeZeroCond_61 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResGeo.ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamCond_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResGeo.DenseD W n l η,
      ∀ (j : Fin n) E, LocU E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E)

def MaxLogCond_3 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ maxSubmod 2000 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPmin d n, PowSqLe S (rootsAux_2 2000 n) J t ∧ LogScale n (rootsAux_2 2000 n) (maxAux_13 2000 n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, ModuleRealization (S.ζ' P) (ξ P) S.κ' S.lam

def ArithAllDegreesFormCond_78 : Prop := PrimeNeZeroCond_61 → MaxLogCond_3

end Arithmetic.AllDegreesForm
end
end

/- P.M51641 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)

variable {T : FinRules} {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]

theorem evalEq_255 (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (w : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (s : UFRep) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (b : Bool) (x : sm6 (IhCases T.ι T.V)) :
    subAux_57 ξ Z w σ s Y x =
      ((up T s b x).map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z w σ) := by
  have hf : (fun v : Pt T => Y v.1) 0 = 0 := hY
  unfold subAux_57 up
  rw [accCardEq_4]
  congr 2
  funext a
  exact (depEq_43 s (fun v : Pt T => Y v.1) hf (fun v => ((v, b) : Pt T)) a).symm

end Arithmetic.AllDegreesForm
end

/- P.M62180 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]

/-- 逐步推得积的比较关系。 -/
theorem rulesAux_8 (L : RelativeAr T s m dp w ε) (hH : OrderHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (wr : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
      RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * ε) :
    ∀ r ∈ T.rules,
      |RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |RLat.rel (L.ev T true r.S) (L.ev T false f.P) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
            (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hOneBound_44⟩ := WinWt.rulesForAllData cardDep relativeInequalityAtDistCond hokRelativeInequalityAt ruleUnfold WinWt.ruleForAllData T s m hH
  have htLeRk : ∀ x ∈ unifEqRoot T s, (saMvP2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : sm6 (IhCases T.ι T.V)), up T s b u ∈ unifEqRoot T s →
      (up T s b u ⊓ up T s b' u') ∈ unifEqRoot T s →
      |RLat.rel (L.ev T b u) (L.ev T b' u') -
          RLat.rel (subAux_57 ξ Z wr σ s Y u) (subAux_57 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [evalEq_255 ξ Z wr σ s Y hY b u, evalEq_255 ξ Z wr σ s Y hY b' u']
    exact (relAbsSub _ _ _ _ (w * ε) (w * ε) ((evalAux_33 _ h₁).trans (htLeRk _ h₁))
      ((evalAux_33 _ h₂).trans (htLeRk _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hplAux⟩ := hOneBound_44 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hplAux f hf).1, key _ _ _ _ hS (hplAux f hf).2⟩⟩

end Arithmetic.AllDegreesForm
end

/- P.M03919 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (UFRep)
open APF.PPM.WittGeo (saMvP2)

variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : ResGeo.ResGG p} {A : Type} [Fintype A]

/-- 逐步推得商的等式。 -/
theorem relGt_4 (L : RelativeAr T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : OrderHypotheses T s m) (hdpImpl : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n)) (wr : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
    (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
      RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.RulesSumCond T (fun x x' => RLat.rel (subAux_57 ξ Z wr σ s Y x) (subAux_57 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hIntegrableOnEqBy := WinWt.hxSubmod WinWt.atomSup
  have hOneEq_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depAux_43 hokRelativeInequalityAt relativeInequalityAtDistCond cardDep ruleUnfold WinWt.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneEq_19 relativeInequalityAtDistCond hokRelativeInequalityAt cardDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hR := leRflValuePos hPl WinWt.atomSup relativeInequalityAtDistCond hokRelativeInequalityAt cardDep WinWt.submodEvalEq
    WinWt.univDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hrd := rulesAux_8 L hH hε le_rfl ξ Z wr σ Y hY evalAux_33
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hrule := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Aux⟩ := hdpImpl r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    exact ⟨mul_nonneg hd0Aux hg0, (mul_le_mul hd1Aux hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hC0Aux, hC⟩ :=
    sumCond r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_3 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
      (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hr2Aux hrule
  exact ht.trans (add_le_add le_rfl (leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Aux hC hValueNonneg_24 hKBound_4))

end Arithmetic.AllDegreesForm
end

/- P.M11843 -/
section
namespace Arithmetic.AllDegreesForm

open APF

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev wittVectorFrobeniusEquiv_2 : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p :=
  (WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm

variable (p) in
noncomputable def wittVectorFrobeniusEquiv (n : ℕ) (τ : R →+* WittVectorSubfieldCarrier p) : R →+* WittVectorSubfieldCarrier p :=
  (((WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p) ^ (n - 1)).comp τ

theorem isUnitAux_37 {n : ℕ} {τ : R →+* WittVectorSubfieldCarrier p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittVectorFrobeniusEquiv p n τ x) :=
  h.map (wittVectorFrobeniusEquiv_2 p ^ (n - 1))

private theorem wittVectorEqZ (k : ℕ) (z : WittVectorSubfieldCarrier p) :
    WittVector.frobenius^[k] ((wittVectorFrobeniusEquiv_2 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (ResGeo.PFC p)).apply_symm_apply k z

theorem wittVectorEq_57 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* WittVectorSubfieldCarrier p) (q e : ℕ) (x : R) (y : WittVectorSubfieldCarrier p)
    (h : (q : WittVectorSubfieldCarrier p) ^ e * y = WittVector.frobenius^[n - d] (wittVectorFrobeniusEquiv p n τ x)) :
    (q : WittVectorSubfieldCarrier p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittVectorFrobeniusEquiv,
    RingHom.comp_apply, wittVectorEqZ] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end Arithmetic.AllDegreesForm
end

/- P.M39754 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField

theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem iccMembership_7 {F : Type} [Field F] [NumberField F] {T : FinRules} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hJA : 0 < J) (hV : AdmLogSmallMachineData T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, logNorm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hLeadingCoeffEq := (hV.mvPIffVal r hr f hf).2
  have hCardEq_10 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left hJA.le (by linarith)
  have h0 := logNonneg_3 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hJA.le, (div_le_one hJA).2 (by linarith)⟩

end Arithmetic.AllDegreesForm
end

/- P.M26648 -/
section
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

/-- 逐点验证条件 AbcAt3。 -/
theorem cardLeSelfPow : AbcAt3 := by
  intro D P hD hP F _ _ T J hOverEqAr hOverBd hτ hJA
  have hk : 1 ≤ T.k := hOverEqAr.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n k' hOverEqAr.ne hOverEqAr.dep
    (by have := hOverEqAr.card.1; omega) (by have := hOverEqAr.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (D k') m s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s m := ⟨hOverEqAr, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((logNonneg_3 M).trans hMJ) (by exact_mod_cast hk)
  have monicAux_38 : logNorm M ≤ (m : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := hP F T s m J hH hOverBd hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight,
    hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hHatom⟩ := eqZeroOrPos_2 T.k (D k') m p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBd4,
    fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    wittVectorEq_57 (hOverEqAr.dep l').1 (hOverEqAr.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hY0Aux : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqAr.zero] at h
    simpa using h
  have primeCond_24 := iccMembership_7 hτ hIdealEqBy hV
  have hRelGtEq := relGt_4 L hH primeCond_24 ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hHatom hCardEqLeAddRight
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hAlgNeZero) (Nat.cast_nonneg _)
  have hatom : ∀ a : IhCases T.ι T.V, saMvP2 (sm6.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqAr k' (by omega) r hr
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧
      logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Aux⟩ := primeCond_24 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    have hk3 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hd0Aux hg0,
      ((mul_le_mul hd1Aux hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hk3⟩
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (D k') m _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have ht := WinWt.sumCond_2 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S)
      (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmodSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => by
      obtain ⟨-, -, hMatrixEq_10, hLeRflEq_9, hHatom_2⟩ := hplAux f hf
      exact ⟨hDepHalfPos _ _ hS hMatrixEq_10 (by rw [hPowEqBy_10]; omega),
        hDepHalfPos _ _ hS hHatom_2 (by rw [hPowEqBy_10, hatom]; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)

end Arithmetic.AllDegreesForm
end

/- P.M26685 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open scoped NNReal BigOperators
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

def PrimeNeZeroCond_68 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResGeo.ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamCond_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResGeo.DenseD W n l η,
      E.DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E)

def MaxLogCond_4 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.WidthExpThry.max5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPmin d n, PowSqLe S (E.WidthExpThry.max5 n) J t ∧ LogScale n (E.WidthExpThry.max5 n) (E.WidthExpThry.max5 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, ModuleRealization (S.ζ' P) (ξ P) S.κ' S.lam

def ArithAllDegreesFormCond_91 : Prop := PrimeNeZeroCond_68 → MaxLogCond_4

end Arithmetic.AllDegreesForm
end
end

/- P.M60356 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime]

def subfieldAux_7 (D : ℕ) (t : PFC p) : PFC p := (iterateFrobeniusEquiv (PFC p) p D).symm t
def adjoinRoot (D : ℕ) (t : (PFC p)ˣ) : (PFC p)ˣ :=
  Units.map (iterateFrobeniusEquiv (PFC p) p D).symm.toMonoidHom t

def AtTopCond_2 (p : ℕ) {L : Type} [CRL L] (x : ℕ → L2F L) (y : L2F L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) y (c / (p : ℝ) ^ D)

abbrev IsUnitRealZMODCondCarrier (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittVectorSubfieldCarrier p
def IsUnitRealZMODCondCarrier.IsUnitRealZMODCondCond (v : IsUnitRealZMODCondCarrier p) : Prop := ∃ l, IsUnit (v l)
def IsUnitRealZMODCondCarrier.RealZMODCond (n : ℕ) (v v' : IsUnitRealZMODCondCarrier p) : Prop := ∀ l, (p : WittVectorSubfieldCarrier p) ^ n ∣ v l - v' l
def mvPolyAux_30 {m : ℕ} (a : VecPow p m) : IsUnitRealZMODCondCarrier p := a.mapRange (fun x => (x.val : WittVectorSubfieldCarrier p)) (by simp)
def sumMvPoly {m : ℕ} (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : IsUnitRealZMODCondCarrier p :=
  v.sum fun l x => x • mvPolyAux_30 (g.1 (bVec l))
def wittVectorTeichmuller {m : ℕ} (u : List (VecPow p m × PFC p)) : IsUnitRealZMODCondCarrier p :=
  (u.map fun l => WittVector.teichmuller p l.2 • mvPolyAux_30 l.1).sum
def submodSubfieldSubfield {m : ℕ} (D : ℕ) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) :=
  u.map fun l => (l.1, subfieldAux_7 D l.2)

section Abstract
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

def SubmodSubfieldSubfieldCond_2 : Prop := ∀ u u' : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (X.rkEqSm D (submodSubfieldSubfield D u)) (X.rkEqSm D (submodSubfieldSubfield D u')) (c / (p : ℝ) ^ D)

def SubmodSubfieldSubfieldCond_3 : Prop := ∀ u : List (VecPow p m × PFC p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  SuccH (X.rkEqSm D (submodSubfieldSubfield D u)) (X.rkEqSm D' (submodSubfieldSubfield D' u)) (c / (p : ℝ) ^ D)

structure WordSubmodSubfieldSubfieldRule where
  pt : IsUnitRealZMODCondCarrier p → Ω.F
  word : ∀ (u : List (VecPow p m × PFC p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittVectorTeichmuller u).RealZMODCond (m + 1) w →
    AtTopCond_2 p (fun D => X.rkEqSm D (submodSubfieldSubfield D u)) (pt w)
  move : ∀ (g : stabPow p m) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (sumMvPoly g w)
  smLeSum : ∀ a (t : (PFC p)ˣ) (w : IsUnitRealZMODCondCarrier p), a ≠ 0 → w 0 = 0 →
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PFC p) * w a)))

/-- 将 line、congr 等组织成一组数据。 -/
structure LineRealZMODCondIntRuleData extends WordSubmodSubfieldSubfieldRule X where
  line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F
  congr : ∀ (v v' : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v' 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      v.RealZMODCond (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : VecPow p m) j, a 0 = 0 → SgRk a → j ≤ m + 1 → line (mvPolyAux_30 a) j = X.ζ (isHomMap a j)
  hSubmodSubfieldEq : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (sumMvPoly g v) j
  hJLeAdd : ∀ a (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p) j, a ≠ 0 → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j)
  swap : ∀ (g : stabPow p m) (i : ℕ) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  overLine : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      X.Over {N | RkH 1 0 N} (line v j)
  cNePow : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (APF.RMA.box (APF.RMA.box (line v j) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) =
        (APF.RMA.box (pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))
end Abstract

def PrimeSubfieldCond_6 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ}, SFModules m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ), p ≠ 2 → Q X

def PrimeSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FMS.{0} (PFC p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SuccH (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, AtTopCond_2 p x y) ∧
  (∀ y y', AtTopCond_2 p x y → AtTopCond_2 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass = 1 → 0 ≤ c → SuccH y y' c → dist y y' ≤ c

def PrimeMatrixCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (WittVectorSubfieldCarrier p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))) →
  (∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : PFC p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittVectorSubfieldCarrier p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def PrimeMatrixCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (WittVectorSubfieldCarrier p)), IsFrame w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def ArithAllDegreesFormCond_15 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X → SubmodSubfieldSubfieldCond_3 X →
    Nonempty (WordSubmodSubfieldSubfieldRule X)
def ArithAllDegreesFormCond_17 : Prop := PrimeSubfieldCond_2 → PrimeMatrixCond_8 → PrimeMatrixCond_7 →
  PrimeSubfieldCond_6 fun X => Nonempty (WordSubmodSubfieldSubfieldRule X) → Nonempty (LineRealZMODCondIntRuleData X)

section Rule
variable [NeZero p] {W : ResGG p} {n : ℕ}

def matrixAux_90 {A σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PFC p) * w α k else w α k

def MatrixSubfieldCond (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → MSS → ZMod (p ^ n))
    (l : A) (N : MatMod W.M) : Prop :=
  (∀ a, N.DifferentiableIcc (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PFC p)ˣ),
      IsFrame w →
    AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D t)) • ξ Z w a) (ξ Z (matrixAux_90 l t w) a)

/-- 将 base、pull 等组织成一组数据。 -/
structure BaseSubmodZModRuleData (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a,
      LocU (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → (∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  smLeSum : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A),
      LocU (fun ω α => Z α ω) →
    ∃ N, MatrixSubfieldCond ζ ξ Z l N
  indepFunGt : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MSS → ZMod (p ^ n)),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ n),
      LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧
          MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N
  mvPDvdEval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → LocU (fun ω α => E α ω) → (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤
        subMemL (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section LinearSystem
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def GamZModCond (ξ : SubmodZModCarrier W (m + 1)) : Prop :=
  BaseSubmodZModRuleData (S.gramEqDet (gam U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
            (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧ N.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))

def LamGamCond (ξ : SubmodZModCarrier W (m + 1)) : Prop :=
  GamZModCond S U lam m ξ ∧ BaseSubmodZModBotData (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))

def LamSubmodCond_2 (ok : ∀ {A : Type}, (A → WittVectorSubfieldCarrier p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)),
      LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), LocU (fun ω α => Z α ω) → IsFrame w → ok (w ()) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def DerivationMatrixPosValData {A : Type} (w : A → WittVectorSubfieldCarrier p) : Prop := ∃ (a b : A) (c : ℕ) (t : PFC p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end LinearSystem

def PrimeNeZeroCond_3 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}, PrSys D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → Q S U lam m

def LamSubfieldCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (φ : Ω.toSMS.Hom W.M.toSMS)
      (hφ : FMS.SubAppH φ)
    (Λ : LineRealZMODCondIntRuleData X) (h : sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ),
    (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
        g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    h • isHomA hφ (Λ.line v j) = isHomA hφ (Λ.line (sumMvPoly g v) j)

def LamCond_4 : Prop := PrimeSubfieldCond_2 → LamSubfieldCond →
    (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => ∃ ξ, GamZModCond S U lam m ξ

def PrimeNeZeroCond_5 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}, BotCases W n →
    SubmodZModCarrier W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    ValMvP ζ κ → BaseSubmodZModRuleData ζ ξ → Q ζ ξ κ

def LamCond_3 : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun _ ξ _ =>
    SubmodZModCond_4 ξ
def LamCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ
def LamCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ κ₁ l,
    SmOnePt ζ κ κ₁ l → SubmodZModCond_21 ξ l
def LamCond_8 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData
def LamGamCond_4 : Prop := PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData →
    LamSubmodCond_2 S U lam m fun _ => True
def LamGamCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) →
  (LamSubmodCond_2 S U lam m fun _ => True) → ∀ ξ, LamGamCond S U lam m ξ →
    SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
def PrimeNeZeroCond_28 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ →
    SubmodZModCond_8 ζ ξ κ →
  SubmodZModCond_15 ξ κ
def PrimeNeZeroCond_50 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_15 ξ κ → SubmodZModCond_25 ξ κ
def PrimeNeZeroCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W) (n : ℕ)
    (ζ : BotCases c.W' n)
  (ξ : SubmodZModCarrier c.W' n) (κ : ℝ), (BaseSubmodZModRuleData ζ ξ → BaseSubmodZModRuleData (backA c ζ) fun Z w a =>
      c.evalEqZero2 (ξ Z w a)) ∧
    (SubmodZModCond_8 ζ ξ κ → SubmodZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ)
def PrimeNeZeroCond_72 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W)
    (D : DigMod c.W') (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
    ∃ ξ, ModuleRealization (backA c (S.gramEqDet (gam U) (m + 1))) ξ (wtInner p (gam U) (gam U)) lam
def ArithAllDegreesFormCond_71 : Prop := PrimeNeZeroCond_72 → PrimeNeZeroCond_68

/-- 借助整数运算证明条件 PrimeNeZeroCond_72。 -/
theorem lamOdd_2 (lim : PrimeSubfieldCond_2) (unifEqRoot : PrimeMatrixCond_8) (frame : PrimeMatrixCond_7)
    (congr : PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X) (rangeBd2 : PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_3 X)
    (orbit : ArithAllDegreesFormCond_15)
    (line : ArithAllDegreesFormCond_17) (suppAlg : LamSubfieldCond) (rule : LamCond_4) (transport : LamCond_3)
    (bGt : LamCond_2)
    (modulus : LamCond_9) (leaf : LamCond_8) (cardIffValEq : LamGamCond_4) (action : LamGamCond_2)
    (evalEqMap : PrimeNeZeroCond_28)
    (fibre : PrimeNeZeroCond_50) (inc : PrimeNeZeroCond_63) : PrimeNeZeroCond_72 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.seven_le; omega
  have lines : PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X) := fun p _ m Ω κ X h =>
    line lim unifEqRoot frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (rangeBd2 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, LamGamCond S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim suppAlg lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, bGt lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport unifEqRoot frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U)) :=
    action p c.W' D S U lam m hU hI ok full
      (cardIffValEq p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).evalEqZero2 c
  have rule' := (inc p W c _ _ ξ (wtInner p (gam U) (gam U))).1 hξ.1.1
  have act' : SubmodZModCond_8 _ (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : SubmodZModCond_4 fun Z w a => c.evalEqZero2 (ξ Z w a) :=
      transport unifEqRoot frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := bGt lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have isUnitComap : SubmodZModCond_15 (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ :=
      evalEqMap lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (smulGram c (S.lam3 ok.pf ok.le)), isUnitComap,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr isUnitComap, tr, act'⟩

end Arithmetic.AllDegreesForm
end
end

/- P.M31360 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

def ArithAllDegreesFormCond_9 : Prop := PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X

def ArithAllDegreesFormCond_41 : Prop := PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_3 X

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M71539 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}

def SubmodZModCond_11 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))

def SubmodZModCond_12 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a

def SubmodZModCond_13 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, LocU (fun ω α => Z α ω) → IsFrame w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y

def SubmodZModCond_17 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → IsFrame w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def SmMod7 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → SubEqCases (ξ Z w a)

def SubmodZModCond_10 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def SubmodZModCond_19 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → LocU (fun ω α => Z α ω) →
        IsFrame w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmodZModCond_20 (ξ : SubmodZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MSS → ZMod (p ^ n))
      (v : Matrix Unit A (WittVectorSubfieldCarrier p)) (j : Fin n),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → IsFrame v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)

def matrixAux_184 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : ResGeo.PFC p) :
    Matrix Unit (A ⊕ B) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t else 0

/-- 要求 IsUnit g.det 等条件。 -/
def MatAlg (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → MSS → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) →
        (∀ i, IsFrame (L i)) →
    ∃ E : B → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ),
        (∀ y, isHomA hΦ (isHomA hΨ y) = y) ∧ ∀ i,
            SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

def MatrixCond_24 : Prop := PrimeNeZeroCond_5 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  MatAlg ξ (1 : Matrix B B (WittVectorSubfieldCarrier _)) ∧ ∀ g h : Matrix B B (WittVectorSubfieldCarrier _), MatAlg ξ g → MatAlg ξ h →
      MatAlg ξ (g * h)

def MatrixCond_21 : Prop := PrimeNeZeroCond_5 fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittVectorSubfieldCarrier p)), (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → MatAlg ξ g → MatAlg ξ h

def MatrixTransvectionCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → MatAlg ξ (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))

def SubfieldMatrixCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (ResGeo.PFC p)ˣ), MatAlg ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : ResGeo.PFC p))))

def MatrixDetCond_9 : Prop := PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)), g.det = 1 → MatAlg ξ g) →
      SubmodZModCond_4 ξ

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

def ArithAllDegreesFormCond_11 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_11 ξ ∧ SubmodZModCond_12 ξ

def ArithAllDegreesFormCond_10 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ κ => SubmodZModCond_4 ξ → SubmodZModCond_13 ξ κ

def ArithAllDegreesFormCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_17 ξ

def SystemLeadCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SmMod7 ξ

def MatrixIsUnitCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)),
      LocU (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) a = ξ Z w a

def SubmodZModCond_6 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a
      (t : σ → (ResGeo.PFC p)ˣ),
    LocU (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResGeo.PFC p)) a = ζ E a

def SubmodZModCond_18 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def ArithAllDegreesFormCond_3 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_6 → SubmodZModCond_18 →
  PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_10 ξ

def SubmodZModCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
    SubmodZModCond_10 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : WittVectorSubfieldCarrier p), α ≠ γ →
    LocU (fun ω α => E α ω) → (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * χ) •
        (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p))) a = ζ E a

def ArithAllDegreesFormCond_4 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_9 → PrimeNeZeroCond_5 fun _ ξ _ =>
    SubmodZModCond_4 ξ → SubmodZModCond_10 ξ →
  SubmodZModCond_19 ξ

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm

theorem frameRule (mul : MatrixCond_24) (congr : MatrixCond_21) (fderivEqAdd : MatrixTransvectionCond)
    (sc : SubfieldMatrixCond)
    (fin : MatrixDetCond_9) : LamCond_3 := by
  intro unifEqRoot frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (unifEqRoot p n B (fun g => MatAlg ξ g) (fun a b c hab => fderivEqAdd p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

/-- 由 lim 推出 LamCond_2。 -/
theorem limRule (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2)
    (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (one : SubmodZModCond_18) (unit : ArithAllDegreesFormCond_3) (gramAux_7 : SubmodZModCond_9)
    (mvPDvdEval : ArithAllDegreesFormCond_4) :
    LamCond_2 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : SubmodZModCond_10 ξ := unit lim gramAux_8 lamVec one p W n ζ ξ κ hn hp ex rule tr
  have as : SubmodZModCond_11 ξ ∧ SubmodZModCond_12 ξ := gramAux_6 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zMod_5, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    mvPDvdEval lim gramAux_8 gramAux_7 p W n ζ ξ κ hn hp ex rule tr u⟩

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace MatrixCond_24

variable {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {n : ℕ}

theorem wittVectorConstantCoeff_2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)}
    {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set r : WittVectorSubfieldCarrier p →+* ResGeo.PFC p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem isHomogEqX (x : W.M.F) : isHomA (FMS.SubAppH.idA W.M) x = x := L2F.ext (funext fun _ => rfl)

theorem isHomogEq_2 {φ ψ : W.M.toSMS.Hom W.M.toSMS} (hφ : FMS.SubAppH φ) (hψ : FMS.SubAppH ψ)
    (x : W.M.F) :
    isHomA (hφ.comp hψ) x = isHomA hψ (isHomA hφ x) := L2F.ext (funext fun _ => rfl)

theorem antiSubLeSelf (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : SuccH x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem valStrictBd3 {x y z : W.M.F} {c c' : ℝ} (h : SuccH x y c) (h' : SuccH y z c') :
    SuccH x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem matrixAux_225 (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] :
    MatAlg ξ (1 : Matrix B B (WittVectorSubfieldCarrier p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZImpl _ => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  refine ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA W.M, FMS.SubAppH.idA W.M,
      fun y => by rw [isHomogEqX, isHomogEqX],
    fun i => ?_⟩
  rw [isHomogEqX, Matrix.mul_one]
  exact antiSubLeSelf _ hε.le

theorem rAux (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hg : MatAlg ξ g) (hh : MatAlg ξ h) : MatAlg ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  obtain ⟨optionAux_2, idealSpan_49, closedBallMembership⟩ := hh.2 Z (fun i => L i * g) a hZImpl (fun i => wittVectorConstantCoeff_2 (hL i) hg.1)
  obtain ⟨Eval6, natural39, valSr2⟩ := hg.2 optionAux_2 L a idealSpan_49 hL
  refine ⟨Eval6, natural39, fun ε hε => ?_⟩
  obtain ⟨hHalfPos_2, hHalfPos_4, hIsHomogEq_2, hcommAux, hHalfPos_3, hRat⟩ := closedBallMembership (ε / 2) (half_pos hε)
  obtain ⟨hValSubringHalfPos_2, hSAAux, quotAux_5, hValSubringHalfPos, hValSubringHalfPos_3, hValSubringHalfPos_4⟩ := valSr2 (ε / 2) (half_pos hε)
  refine ⟨hHalfPos_2.comp hValSubringHalfPos_2, hSAAux.comp hHalfPos_4, quotAux_5.comp hIsHomogEq_2, hcommAux.comp hValSubringHalfPos, fun y => ?_, fun i => ?_⟩
  · rw [isHomogEq_2 hcommAux hValSubringHalfPos, isHomogEq_2 quotAux_5 hIsHomogEq_2, hValSubringHalfPos_3, hHalfPos_3]
  · have step := valStrictBd3 ((PPM.isHomIff hIsHomogEq_2).2 (hValSubringHalfPos_4 i)) (hRat i)
    rw [add_halves, ← isHomogEq_2 quotAux_5 hIsHomogEq_2, Matrix.mul_assoc] at step
    exact step

end MatrixCond_24

/-- 由 p 推出 MatrixCond_24。 -/
theorem matrixCond_21 : MatrixCond_24 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MatrixCond_24.matrixAux_225 ξ, fun _ _ hg hh => MatrixCond_24.rAux ξ hg hh⟩

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace MatrixCond_21

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorEq_68 {n : ℕ} (hn : 0 < n) {x y : WittVectorSubfieldCarrier p}
    (hxy : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittVectorSubfieldCarrier p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem wittVectorEq_80 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => wittVectorEq_68 hn (hgh a b)

theorem wittVectorEq_22 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem wittVectorConstantCoeff_2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)}
    {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← wittVectorEq_22]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem powDvdMul_3 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittVectorSubfieldCarrier p))
    {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittVectorSubfieldCarrier p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end MatrixCond_21

open MatrixCond_21 in
/-- 改写后证明条件 MatrixCond_21。 -/
theorem wittVectorIsUnitOfCoeffZeroNeZero : MatrixCond_21 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdetAux, homMove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, wittVectorEq_22, ← wittVectorEq_80 hn hgh,
        ← wittVectorEq_22]
    exact (hdetAux.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, valuationAlgebraMap_5⟩ := homMove Z L a hZImpl hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := valuationAlgebraMap_5 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZImpl (wittVectorConstantCoeff_2 (hL i) hdetAux)
        (powDvdMul_3 (L i) hgh)
    have hi : SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.ResGeo Arithmetic.AllDegreesForm

private theorem matrixEq_504 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def toFunMatrix {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

/-- 逐点验证条件 MatrixTransvectionCond。 -/
theorem matrixDetTransvectionOfNe : MatrixTransvectionCond := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZImpl hL
  have hE : LocU (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => toFunMatrix hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrixEq_504]
      rfl
    rw [key]
    exact ExpDep.smIndep hZImpl _
  have hidAux : ∀ y, PPM.isHomA (FMS.SubAppH.idA W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA _, FMS.SubAppH.idA _,
    fun y => by rw [hidAux, hidAux], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZImpl hE (hL i)
  rw [matrixEq_504] at hp
  rw [hidAux]
  convert PPM.SuccH.reflA (ξ Z (L i * Matrix.transvection a b (c : WittVectorSubfieldCarrier p)) (x i)) hε.le using 2

end Arithmetic.AllDegreesForm.ModuleRealization.Frames

end

end
end

/- P.M33362 -/
section
section

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM

namespace PrimeSubfieldCond_2
variable {L : Type} [CRL L]

theorem distBd35 {x y : L2F L} {δ : ℝ} (hδ : 0 ≤ δ) (h : SuccH x y δ) : dist x y ≤
    δ * √(totalRank L) :=
  L2F.distLeMul4 hδ (fun a => h.1 a) fun a => h.2 a

theorem isClosedAux_8 (x : L2F L) (δ : ℝ) : IsClosed {z : L2F L | SuccH x z δ} := by
  have eq : {z : L2F L | SuccH x z δ} = {z | x.shift (-δ) ≤ z} ∩ {z | z ≤ x.shift δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (L2F.clBd.preimage (continuous_const.prodMk continuous_id)).inter
    (L2F.clBd.preimage (continuous_id.prodMk continuous_const))

theorem tendstoPeriodic (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem xEqY_2 (p : ℕ) [Fact p.Prime] {y y' : L2F L} {c : ℝ}
    (h : ∀ᶠ D in atTop, SuccH y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendstoPeriodic p |c|).mul_const √(totalRank L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact distBd35 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end PrimeSubfieldCond_2

open PrimeSubfieldCond_2 in
/-- 逐步推得条件 PrimeSubfieldCond_2。 -/
theorem hyPos : PrimeSubfieldCond_2 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have rangeBd2 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendstoPeriodic p |c|).mul_const √(totalRank (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (distBd35 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := L2F.completeSpace (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete rangeBd2
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosedAux_8 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine xEqY_2 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := distBd35 hc h
    rwa [show totalRank (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end Arithmetic.AllDegreesForm

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm
namespace PrimeMatrixCond_7

open APF.ResGeo (PFC)

variable {p : ℕ} [Fact p.Prime]

theorem linearIndependentEqCoeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hw : IsFrame w) :
    ∃ (i : σ ↪ A) (v : A → A → PFC p), LinearIndependent (PFC p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → PFC p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PFC p) r := hw
  have hs : LinearIndepOn (PFC p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PFC p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PFC p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnitDet_11 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p))
    (v : A → A → PFC p)
    (hvAux : LinearIndependent (PFC p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmapAux : (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PFC p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdetAux : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmapAux, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdetAux]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hvAux)).ne_zero

theorem matrixEqOne_50 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p))]
  exact hu.mul_val_inv

end PrimeMatrixCond_7

open PrimeMatrixCond_7 in
/-- 分情况证明条件 PrimeMatrixCond_7。 -/
theorem matrixWittVector_3 : PrimeMatrixCond_7 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hvAux, hvw⟩ := linearIndependentEqCoeff w hw
  let h : Matrix A A (WittVectorSubfieldCarrier p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have mulLeAdd : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [mulLeAdd, hvw]
    · simp [h, hx]
  have hu := isUnitDet_11 h v hvAux hres
  exact ⟨i, _, matrixEqOne_50 h hu, fun α => ⟨rfl, fun l => mulLeAdd α l⟩⟩

end Arithmetic.AllDegreesForm

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.RMA APF.PPM APF.PPM.SFModules
open APF.ResGeo (PFC VecPow)

variable {p : ℕ} [Fact p.Prime]

private theorem subfieldEq_11 (D e : ℕ) (t : PFC p) : subfieldAux_7 (D + e) t ^ p ^ e =
    subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  conv_rhs => rw [subfieldAux_7, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PFC p) p (D + e)).apply_symm_apply t]
  simp only [subfieldAux_7, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      (add_comm) e D]

private theorem powEq_206 (D e : ℕ) (a : ℝ) :
    coeffMs p (D + e) (a + 1 / (p : ℝ) ^ D) = coeffMs p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold coeffMs
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def ArithAllDegreesFormCond_85 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) (p D : ℕ)
    (u : (mvMat M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, MsCell φ ∧ PderivGt p D φ ∧ u.1 = N.instMulIdCard fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FMS.{0} K} {N : MatMod M} {D : ℕ}

omit [Fact p.Prime] in
private theorem ArithAllDegreesFormCond_85.fderivE {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) :
    ArithAllDegreesFormCond_85 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← addEqOne (C := N.framePre)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem ArithAllDegreesFormCond_85.opTgt {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) {c : ℝ} {y : M.F}
    (hy : N.TorH p D c y) :
    SuccH (sgSub u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hLogEmbeddingEq, hu'⟩ := ArithAllDegreesFormCond_85.fderivE ⟨φ, hs, hper, hu⟩
  refine sgSubIff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hLogEmbeddingEq a]
end Periodic

section CMProps
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

/-- 逐点验证关于乘方的断言。 -/
private theorem torAux_6 (D e : ℕ) (s : (PFC p)ˣ) :
    ArithAllDegreesFormCond_85 (X.nlA 0) p D (((X.nlA 0).tor p D (s ^ p ^ e))⁻¹ * (X.nlA 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (coeffMs p (D + e) a - ((p ^ e : ℕ) : ℤ) * coeffMs p D a),
    ((MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map₂
        (MsCell.coeffFinsupp (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := powEq_206 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [powEq_206, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, MatMod.torEqPow, MatMod.torEqPow, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _

/-- 选取 u 使 ArithAllDegreesFormCond_85 (X.nlA 0) p D u。 -/
private theorem gamEqSubgroupSub (D e : ℕ) (w : VecPow p m) (t : PFC p) : ∃ u : (mvMat Ω)ˣ,
    ArithAllDegreesFormCond_85 (X.nlA 0) p D u ∧
    X.gam 0 w (D + e) (subfieldAux_7 (D + e) t) =
        sgSub u⁻¹ * X.gam 0 w D (subfieldAux_7 D t) * sgSub u := by
  by_cases ht : subfieldAux_7 (D + e) t = 0
  · have ht' : subfieldAux_7 D t = 0 := by rw [← subfieldEq_11 D e, ht,
                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, MsCell.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (addEqOne (C := (X.nlA 0).framePre)).symm
    · rw [ht, ht', gamEqOne, gamEqOne, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : subfieldAux_7 D t ≠ 0 := by
      rw [← subfieldEq_11 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, subfieldEq_11])
    refine ⟨_, torAux_6 X D e s, ?_⟩
    simp only [SFModules.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem gamEq_30 (D : ℕ) (l : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submodSubfieldSubfield D (l :: u)) = X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submodSubfieldSubfield D u) := by
  simp only [rkEqSm, subA6, submodSubfieldSubfield, List.map_cons, List.prod_cons, mul_smul]

private theorem existsAtTop_3 (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nlA 0).TorH p D c (X.rkEqSm D (submodSubfieldSubfield D u)) := by
  obtain ⟨c, hc⟩ := X.valBd38 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.valBd13 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2)) D D =
      X.rkEqSm D (submodSubfieldSubfield D u) := by
    simp only [valBd13, submSubfldSubfld2.at, submodSubfieldSubfield, List.map_map]
    rfl
  exact e ▸ hD D

/-- 用归纳法证明 SubmodSubfieldSubfieldCond_3 X。 -/
private theorem nilEventually_2 : SubmodSubfieldSubfieldCond_3 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact SuccH.reflA _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := existsAtTop_3 X u
    obtain ⟨c₂, h₂⟩ := existsAtTop_3 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvAux, hg⟩ := gamEqSubgroupSub X D e l.1 l.2
    rw [gamEq_30] at h₂ ⊢
    rw [gamEq_30, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvAux.opTgt (h₁.opTgt hxy)).trans hxy.symm
    have n₃ : SuccH (X.gam 0 l.1 D (subfieldAux_7 D l.2) • sgSub v • X.rkEqSm (D + e) (submodSubfieldSubfield (D + e) u))
        (X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submodSubfieldSubfield D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvAux.fderivE.opTgt (h₂.opTgt n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMProps

theorem nilEventually : ArithAllDegreesFormCond_41 := fun _ _ _ _ _ X _ => nilEventually_2 X

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)

def PrimeSubfieldCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittVectorSubfieldCarrier p), ∃ t : ℕ → PFC p,
  (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)

end Arithmetic.AllDegreesForm.ModuleRealization

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF.PPM
open APF.ResGeo (PFC)

theorem succWittVector : PrimeSubfieldCond_4 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end Arithmetic.AllDegreesForm.ModuleRealization

end
end

/- P.M14970 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def PrimeNeZeroCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W)
    (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
    S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) =
        (APF.RMA.box (S.co (gam U) lam (m + 1) (isHomE ι (bVec l : VecPow p m))) (lam • ResGeo.negFil W {elimBind p m ι l})) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l))

/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ)
    (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A)
  (N : MatMod W.M) (h : sgEquiv),
    LocU (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => moveVar h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsFrame w →
      h • ξ Z w a = ξ (fun α => moveVar h (Z α)) w a) →
    MatrixSubfieldCond ζ ξ Z l N → MatrixSubfieldCond ζ ξ (fun α => moveVar h (Z α)) l (MatMod.map (W.rank_act h) N)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

/-- 分情况证明 IsFrame (matrixAux_90 l t w)。 -/
private theorem subfieldToFun {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type}
    [DecidableEq A] (l : A)
    (t : (PFC p)ˣ) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) : IsFrame (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold IsFrame
  rw [mvPIffEval]
  exact hw.map' f ker

private theorem torAux_3 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGG p) (h : sgEquiv)
    (N : MatMod W.M) (D : ℕ)
    (t : (PFC p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : SuccH (sgSub (N.tor p D t) • x) y c) :
    SuccH (sgSub ((MatMod.map (W.rank_act h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
  change SuccH (sgSub ((MatMod.map hk N).tor p D t) • isHomA hk x) (isHomA hk y) c
  rw [← MatMod.unitsEqTor N hk, ← isHomEqSgSub hk, isHomIff hk]
  exact hxy

theorem comapBoundTor : PrimeNeZeroCond_7 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨comapBdL, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
    show (MatMod.map hk N).DifferentiableIcc (ζ (fun α => moveVar h (Z α)) a)
    rw [← hζ a]
    exact FMS.cone4 _ (hk Unit) N.topA (comapBdL a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have exMatFull := torAux_3 W h N D (adjoinRoot D t) hD
    rw [hξ w a hw, hξ (matrixAux_90 l t w) a (subfieldToFun l t hw)] at exMatFull
    exact exMatFull

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M84916 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

def OverAevalEqCond (O : WordSubmodSubfieldSubfieldRule X) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | RkH 1 0 N} y ∧
    (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) =
        (APF.RMA.box (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))

def EquivSwapCond (g : stabPow p m) (i : ℕ) : Prop := ∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

def ArithAllDegreesFormCond_33 : Prop := ∀ (L : Type) [CRL L] (x y : L2F L), SuccH x y 0 → x = y

def PrimeSubfieldCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | RkH 1 0 N} x → X.Over {N | RkH 1 0 N} y →
  SuccH (APF.RMA.box (APF.RMA.box x (X.ζ (isHomMap (bVec 0) k))) (X.ζ (eval2 (bVec 0))))
      (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) k))) (X.ζ (eval2 (bVec 0)))) c → SuccH x y c

def PrimeSubfieldCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (𝒩 : Set (sr5 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → AtTopCond_2 p x y → X.Over 𝒩 y

def PrimeSubmodSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 →
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittVectorTeichmuller u).RealZMODCond (m + 1) w

def PrimeSubfieldCond_12 : Prop := PrimeSubfieldCond_2 → PrimeSubmodSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (w w' : IsUnitRealZMODCondCarrier p),
  w 0 = 0 → w' 0 = 0 → w.RealZMODCond (m + 1) w' → O.pt w = O.pt w'

def PrimeSubfieldCond_7 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → SgRk a → j ≤ m + 1 → OverAevalEqCond O (mvPolyAux_30 a) j (X.ζ (isHomMap a j))

def PrimeSubfieldCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → OverAevalEqCond O v j y →
      OverAevalEqCond O (sumMvPoly g v) j (X.a g • y)

def PrimeSubfieldCond_13 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_17 → PrimeSubfieldCond_15 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (a : ℕ) (t : (PFC p)ˣ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → OverAevalEqCond O v j y →
  ∃ y', OverAevalEqCond O (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j y' ∧
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y'

def PrimeSubfieldCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (g : stabPow p m) (i : ℕ) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → EquivSwapCond g i → X.a g • X.ζ (isHomMap a j) = X.ζ (isHomMap a j)

def PrimeSubgroupZModCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : stabPow p m) (i : ℕ), EquivSwapCond s i →
    g.1 (bVec 0) = bVec 0 →
  g.1 (bVec i) = bVec i → valStrictBd g (hyp 1 0) = hyp 1 0 → valStrictBd g (hyp 1 i) = hyp 1 i → s * g = g * s

def PrimeSubfieldCond_10 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (s : stabPow p m) (i a : ℕ) (t : (PFC p)ˣ) (y y' : Ω.F),
  EquivSwapCond s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y' → X.a s • y' = y'

/-- 要求 v ∈ C。 -/
def PrimeSubmodSubfieldCond : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (IsUnitRealZMODCondCarrier p)),
  (∀ a : VecPow p m, SgRk a → (∀ f ∈ F, a f = 0) → mvPolyAux_30 a ∈ C) →
  (∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCond (m + 1) v' →
      v' ∈ C) →
  (∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C) →
  (∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) →
  ∀ v : IsUnitRealZMODCondCarrier p, v.IsUnitRealZMODCondCond → (∀ f ∈ F, v f = 0) → v ∈ C

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

def ArithAllDegreesFormCond_16 : Prop := PrimeSubfieldCond_4 → PrimeSubmodSubfieldCond_2

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem valueEqZero_360 {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]

private theorem realZMODCond_3 {v v' : IsUnitRealZMODCondCarrier p} {n : ℕ} (c : WittVectorSubfieldCarrier p) (h : v.RealZMODCond n v') :
    (c • v).RealZMODCond n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem supportEqZero (v : IsUnitRealZMODCondCarrier p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

/-- 改写后证明条件 ArithAllDegreesFormCond_17。 -/
theorem limUniq (digits : PrimeSubfieldCond_4) (zero : ArithAllDegreesFormCond_33) (cancel : PrimeSubfieldCond_17)
    (cancelAux_2 : PrimeSubfieldCond_15)
    (unifEqRoot : ArithAllDegreesFormCond_16) (existsIsAlgFieldIntermediate : PrimeSubfieldCond_12) (base : PrimeSubfieldCond_7) (move : PrimeSubfieldCond_11) (smLeSum : PrimeSubfieldCond_13)
    (spanBoundGt : PrimeSubfieldCond_14) (cancelAux : PrimeSubgroupZModCond) (rangeIoc : PrimeSubfieldCond_10) (relationGt : PrimeSubmodSubfieldCond) :
        ArithAllDegreesFormCond_17 := by
  intro lim vAddRingChar traceEqZero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', OverAevalEqCond O v j y → OverAevalEqCond O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact SuccH.reflA _ le_rfl))
  let line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (OverAevalEqCond O v j)
  have update5 : ∀ {v j y}, OverAevalEqCond O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (OverAevalEqCond O v j) ⟨y, hy⟩) hy
  have hRealZMODCond : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.RealZMODCond (m + 1) v' →
      O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) = O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h0Aux hc =>
    existsIsAlgFieldIntermediate lim (unifEqRoot digits) p m Ω κ X O _ _ (valueEqZero_360 _ h0) (valueEqZero_360 _ h0Aux)
            (realZMODCond_3 _ hc)
  let C : ℕ → Set (IsUnitRealZMODCondCarrier p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, OverAevalEqCond O v j y ∧
    ∀ s : stabPow p m, EquivSwapCond s i → X.a s • y = y}
  have hGrpOverEq_9 : ∀ i (v : IsUnitRealZMODCondCarrier p), v.IsUnitRealZMODCondCond → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have sf4 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have AddSubgroupEncardCond : i ∈ ({0, i} : Finset ℕ) := by simp
    refine relationGt vAddRingChar traceEqZero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (isHomMap a j), base lim p m Ω κ X O a j (hF 0 sf4) ha hj,
        fun s hs => spanBoundGt p m Ω κ X s i a j (hF 0 sf4) (hF i AddSubgroupEncardCond) hs⟩
    · intro v v' hvAux hFAux_2 hHBEq_2 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hRealZMODCond v v' j (hFAux_2 0 sf4) (hHBEq_2 0 sf4) hc]⟩, hs⟩
    · intro g v hvAux hFAux_2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hFAux_2 0 sf4) (hg 0 sf4).1 (hg 0 sf4).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, cancelAux p m g s i hs' (hg 0 sf4).1 (hg i AddSubgroupEncardCond).1 (hg 0 sf4).2 (hg i AddSubgroupEncardCond).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v hvAux hFAux_2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ sf4)
      have hai : a ≠ i := fun e => ha (e ▸ AddSubgroupEncardCond)
      obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j y ha0 (hFAux_2 0 sf4) hj hy
      exact ⟨y', hy', fun s hs' => rangeIoc lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → OverAevalEqCond O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hGrpOverEq_9 _ v hu h0 (supportEqZero v) h0 (supportEqZero v) j hj
    rw [update5 hy]
    exact hy
  refine ⟨{
    toWordSubmodSubfieldSubfieldRule := O
    line := line
    congr := ?_
    int := ?_
    hSubmodSubfieldEq := ?_
    hJLeAdd := ?_
    swap := ?_
    overLine := ?_
    cNePow := ?_ }⟩
  · intro v v' j h0 h0Aux hu hj hc
    have hg := good v j h0 hu hj
    exact (update5 (y := line v j) ⟨hg.1, by rw [hg.2, hRealZMODCond v v' j h0 h0Aux hc]⟩).symm
  · intro a j h0 ha hj
    exact update5 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (update5 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [update5 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hGrpOverEq_9 i v hu h0 hi h0 hi j hj
    rw [update5 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM

/-- 逐点验证条件 ArithAllDegreesFormCond_33。 -/
theorem subZeroLeAntisymm : ArithAllDegreesFormCond_33 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  apply L2F.ext; funext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_17

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

omit [Fact p.Prime] in
theorem finsuppSingle_24 {N : sr5 p m} (h : RkH 1 0 N) : ConstStmt (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SpanEqEqSelf.finsuppSingle8 (N' := ⊥) le bot_le 1
  · have line : eval2 (bVec 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ eval2 (bVec 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (SpanEqEqSelf.isComplEval (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SpanEqEqSelf.finsuppSingle8 inf_le_left le_rfl 1

theorem comapBoundSubmodSystem {x : Ω.F} (hx : X.Over {N | RkH 1 0 N} x) : (X.nlA 0).DifferentiableIcc x := by
  have comapBdL := hx Ω (SMS.Hom.idA Ω.toSMS) (FMS.SubAppH.idA Ω) (X.nlA 0) fun N hN =>
    X.powBd24 hN.inlInr11 (finsuppSingle_24 hN)
  have statement_eq_proof_type : isHomA (FMS.SubAppH.idA Ω) x = x := L2F.ext rfl
  rwa [statement_eq_proof_type] at comapBdL

theorem evalDistinctBotLe_2 (k : ℕ) : (X.nlA 0).DifferentiableIcc (X.ζ (isHomMap (bVec 0) k)) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (p := p) (m := m) (N := ⊥) bot_le
      (SpanEqEqSelf.evalIdBd2 (bVec 0) k) 1
  rw [bot_sup_eq] at evalNe2
  exact X.powBd24 (.inl (smSingleton _ _)) evalNe2

end PrimeSubfieldCond_17

open PrimeSubfieldCond_17 in
/-- 改写后证明条件 PrimeSubfieldCond_17。 -/
theorem aevalEqTop : PrimeSubfieldCond_17 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : L2F.IsOpp (X.ζ (eval2 (bVec 0))) (X.nlA 0).degEv := X.aevalId2L 0 ▸ (X.nlA 0).topA
  have topAux_12 := (X.nlA 0).topA.stepA (comapBoundSubmodSystem hx) (evalDistinctBotLe_2 k)
  have topAux_13 := (X.nlA 0).topA.stepA (comapBoundSubmodSystem hy) (evalDistinctBotLe_2 k)
  rw [X.aevalId2L 0] at topAux_12 topAux_13
  have opTgt := h.equivEqZero hz topAux_12 topAux_13
  have sup : (⊥ : sr5 p m) ⊔ isHomMap (ResGeo.column 1 0) k = isHomMap (bVec 0) k := bot_sup_eq _
  rw [← sup] at opTgt
  have hSm29 := SFModules.hNTop (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy opTgt
  simpa [X.bGt.bot, boxEqTop] using hSm29

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

section

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm

variable {K : Type} [Field K] {M : FMS.{0} K}

private theorem comapBoundCellIff (n : MatMod M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.MsSetCell (S i)) :
    n.MsSetCell (⨅ i, S i) := by
  obtain ⟨C, -, -, comapBdL⟩ := n.cellIff
  refine (comapBdL _).1 (msStab fun E _ => ?_)
  refine le_iInf fun i => (SMS.Sub.monotoneLLe _ (iInf_le S i)).trans ?_
  exact stab11 ((comapBdL (S i)).2 (h i)) _

private theorem stepEq_57 {L : Type} [CRL L] (z : ℕ → L2F L) (w : L2F L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (opTgt : ∀ D, SuccH (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (opTgt D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((opTgt D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem limEventuallyAtTop {p : ℕ} (hp : 1 < p) (n : MatMod M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.DifferentiableIcc (z D)) (lim : AtTopCond_2 p z w) : n.DifferentiableIcc w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have opTgt : ∀ D, SuccH (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hFacE _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [stepEq_57 (fun D => z (D + D₀)) w _ he opTgt a]
  exact comapBoundCellIff n _ fun D => hz (D + D₀) _

/-- 由 p 推出 PrimeSubfieldCond_15。 -/
theorem limOut : PrimeSubfieldCond_15 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limEventuallyAtTop (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (isHomIff h).2 hD⟩

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC VecPow bVec)

namespace ArithAllDegreesFormCond_16

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem addEq_118 (u v : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ v) = wittVectorTeichmuller u + wittVectorTeichmuller v := by
  simp [wittVectorTeichmuller, List.map_append, List.sum_append]

theorem flatMapEqSum {ι : Type} (L : List ι) (f : ι → List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (L.flatMap f) = (L.map fun i => wittVectorTeichmuller (f i)).sum := by
  induction L with
  | nil => simp [wittVectorTeichmuller]
  | cons a L ih => simp [List.flatMap_cons, addEq_118, ih]

theorem mvPolyEqFinsupp (l c : ℕ) (hc : c < m + 1) :
    mvPolyAux_30 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : VecPow p m) =
        Finsupp.single l ((p : WittVectorSubfieldCarrier p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvPolyAux_30
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def submodSubfieldSubfield_3 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) : List (VecPow p m × PFC p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem finsuppSingle_11 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) (hn : n ≤ m + 1) :
    wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [submodSubfieldSubfield_3, wittVectorTeichmuller]
  | succ n ih =>
    have hlast := mvPolyEqFinsupp (p := p) (m := m) l n (by omega)
    rw [submodSubfieldSubfield_3, List.range_succ, List.map_append, addEq_118, ← submodSubfieldSubfield_3, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittVectorTeichmuller, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end ArithAllDegreesFormCond_16

open ArithAllDegreesFormCond_16 in
/-- 分情况证明条件 ArithAllDegreesFormCond_16。 -/
theorem supportToList_2 : ArithAllDegreesFormCond_16 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submodSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submodSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hAlgNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hAlgNeZero]
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end
end

/- P.M50401 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}

def matrixFinrank (y : WittVectorSubfieldCarrier p) : Matrix Unit Bool (WittVectorSubfieldCarrier p) := Matrix.of fun _ b => if b then y else 1

def submodZMod_20 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → MSS → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def ZModTorCond (ξ : SubmodZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PFC p)ˣ) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub ((L z).tor p D (adjoinRoot D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p) *
          (y - (z.val : WittVectorSubfieldCarrier p)))) a)

def ZModMatrixFinrankCond (ξ : SubmodZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PFC p) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub (torUnits L D w (subfieldAux_7 D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) a)

/-- 要求存在满足乘方条件的 c。 -/
def GamLamCond {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) → ∀ z : WittVectorSubfieldCarrier p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + o] x = z →
        SuccH (sgSub (ofFnUnits (fun y => (X.finsuppEqAdd y).map hφ) D x) • ((X.finsuppEqAdd 0).map hφ).up)
          (ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def LamSubmodCond_9 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)),
      LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), LocU (fun ω α => Z α ω) → IsFrame w →
      (∀ k, ∃ r : ℤ, (p : WittVectorSubfieldCarrier p) ^ (o + 1) ∣ w () k - r) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

/-- 要求存在满足模整数环条件的 C。 -/
def LamSubfieldCond_4 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PFC p)ˣ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      SuccH (sgSub (N'.tor p D (adjoinRoot D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomE ι (bVec 1 : VecPow p m) ω)))
        (sgSub (N.tor p D (adjoinRoot D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomE ι (bVec 1 : VecPow p m) ω)))
        (C / (p : ℝ) ^ D)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}

def matrixAux_289 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

def singleWittVector {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PFC p) : A →
    WittVectorSubfieldCarrier p :=
  ∑ l, Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))

def elimMatrix_3 (ξ : SubmodZModCarrier W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → MSS → ZMod (p ^ n)) (V : N × L → MSS → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → PFC p) (j : Fin n) (i : N) : W.M.F :=
  (APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1))
    (ResGeo.boxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixAux_289 (Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)))

/-- 要求以 L * ((j : ℝ) + 1) * κ / (N + 1) 为上界。 -/
def PrimeNeZeroCond_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
      (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → PFC p) (j : Fin n),
      LocU (fun ω α => Sum.elim Z V α ω) → IsFrame (matrixAux_289 (singleWittVector k c t)) →
      dist (ξ Z (matrixAux_289 (singleWittVector k c t)) (Pi.single ((), j) 1))
          (ResGeo.boxSum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def LamSubmodCond_14 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    (∃ N : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ
        (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) true N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) ∧ N.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1)) ∧
    ∃ N' : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) finIdx
        (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) ∧ N'.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)

def ArithAllDegreesFormCond_53 : Prop := PrimeNeZeroCond_7 → PrimeNeZeroCond_4 → LamSubmodCond_14

def LamSubmodCond_13 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))) (c : ℕ) (t : PFC p), LamGamCond S U lam m ξ →
             LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    finIdx (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0)
          (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def ArithAllDegreesFormCond_58 : Prop := PrimeSubfieldCond_2 → LamSubmodCond_9 → LamSubmodCond_14 → LamSubfieldCond_4 →
    LamSubmodCond_13

def LamCond_12 : Prop := LamSubmodCond_13 → PrimeNeZeroCond_3 fun S U lam m =>
    LamSubmodCond_2 S U lam m DerivationMatrixPosValData

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def LamGamCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : MatMod W.M),
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.TopConst (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.degEv else N'.degEv)

def LamSubmodCond_12 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.stepCan (APF.RMA.box N'.up N.up) (APF.RMA.box N'.degEv N.degEv)
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomE ι (bVec 1 : VecPow p m) ω)))

/-- 要求存在满足模整数环条件的 c'。 -/
def LamSubmodCond_11 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.TorH p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomE ι (bVec 1 : VecPow p m) ω)))

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm

namespace ToLpAddSubAddEqSubSubTheory
variable {K : Type} [Field K] {M : FMS.{0} K}

/-- 逐点验证关于乘方的断言。 -/
theorem torAux_5 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : MatMod M}
    (hC : L2F.TopConst (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.degEv else N₁.degEv))
    {y : M.F} (hk : L2F.stepCan (APF.RMA.box N₁.up N₂.up) (APF.RMA.box N₁.degEv N₂.degEv) y) {c : ℝ} (hF : N₁.TorH p D c y)
    (t : Kˣ) :
    SuccH (sgSub (N₁.tor p D t⁻¹) • y) (sgSub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.cellIff
  have H₁ : SubCell C fun q => q false :=
    ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : SubCell C fun q => q true :=
    ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : subMemMem H₁ = N₁ := nId8 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : subMemMem H₂ = N₂ := nId8 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (subMemMem (H₁.add H₂)).up = (APF.RMA.box N₁.up N₂.up) := by
    rw [← e₁, ← e₂]
    show C.subMemL _ = (APF.RMA.box (C.subMemL _) (C.subMemL _))
    rw [← C.subMemE]
    exact congrArg C.subMemL eL
  have degEv : (subMemMem (H₁.add H₂)).degEv = (APF.RMA.box N₁.degEv N₂.degEv) := by
    rw [← e₁, ← e₂]
    show C.subMemL _ = (APF.RMA.box (C.subMemL _) (C.subMemL _))
    rw [← C.subMemE, ← neg_add]
    exact congrArg (fun f => C.subMemL (-f)) eL
  have comapBdL : (subMemMem (H₁.add H₂)).DifferentiableIcc y := by
    show L2F.stepCan _ _ y
    rw [up, degEv]
    exact hk
  have F₀ : (subMemMem (H₁.add H₂)).TorH p D 0 y := MatMod.TorH.zeroStab comapBdL
  have F₁ : (subMemMem H₁).TorH p D c y := e₁ ▸ hF
  have F₂ : (subMemMem H₂).TorH p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := powGt18 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [comapCellEq H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : sgSub ((subMemMem (H₁.add H₂)).tor p D t) • y = y :=
    sgEqX fun a => by rw [MatMod.torEqPow]; exact MatMod.stabA (comapBdL a) _
  have opTgt := torA H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at opTgt
  have := opTgt.symm.smul (sgSub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end ToLpAddSubAddEqSubSubTheory
end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm

/-- 改写后证明条件 LamSubfieldCond_4。 -/
theorem lamHunif_3 (comm : LamGamCond_3) (comapBdL : LamSubmodCond_12) (valBd2 : LamSubmodCond_11) :
    LamSubfieldCond_4 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  obtain ⟨c', hc'⟩ := valBd2 p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hMulEqDivMulLeSelf lamHunif_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hk := comapBdL p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : adjoinRoot D t⁻¹ = (adjoinRoot D t)⁻¹ := by simp [adjoinRoot]
  rw [e]
  exact ToLpAddSubAddEqSubSubTheory.torAux_5 (Fact.out : p.Prime).ne_zero hC hk hD (adjoinRoot D t)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

theorem limStandard (mvPIffEval : LamSubmodCond_9) (levels : ArithAllDegreesFormCond_53)
    (comm : LamGamCond_3)
    (comapBdL : LamSubmodCond_12) (valBd2 : LamSubmodCond_11) (cardMembership : ArithAllDegreesFormCond_58)
    (standard : LamCond_12)
    (move : PrimeNeZeroCond_7) (lamSubmodSubfield : PrimeNeZeroCond_4) : LamCond_8 :=
  fun lim => standard (cardMembership lim mvPIffEval (levels move lamSubmodSubfield) (lamHunif_3 comm comapBdL valBd2))

end Arithmetic.AllDegreesForm.ModuleRealization

end
end

/- P.M78178 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}

def topBot_3 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j))

def SubmodZModCond_26 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) →
    k * radius (ξ Z w a) ^ 2 - topBot_3 κ top bot a ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (onePointSubfield_2 s))
        (ξ Z (matrixAux_83 top bot s w) a)

structure SubmodZModMatrixBotData (ξ : SubmodZModCarrier W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  fib : c.rHBd (onePointSubfield_2 s) = ξ Z (matrixAux_83 top bot s w) b
  specIdentity : ∀ᶠ t in cofinite, c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_83 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) b) -
      topBot_3 κ top bot b ≤ ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.rHEqSupp

def SubmodZModCond_27 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → ∃ c, SubmodZModMatrixBotData ξ κ Z w top bot N s a a c

def matrixAux_163 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  matrixAux_83 (fun _ : Unit => α) (fun _ => γ) t w

structure IsUnitRelativeInequalityAtCond (ξ : SubmodZModCarrier W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResGeo.PFC p))
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  dg : c.rHEqSupp ≤ eNNRealLeMetric n κ (fun j => e (α, j)) - eNNRealLeMetric n κ fun j => e (γ, j)
  fib : ∃ B : Finset (ResGeo.PFC p), Disjoint B F ∧ ∀ t : ResGeo.PFC p, t ∉ B → ∀ t' : WittVectorSubfieldCarrier p, t'.coeff 0 = t →
    c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_163 α γ t' w) e ∧
      radius (ξ Z w e) ^ 2 ≤ c.intSubr (t : ResGeo.PFC p) (ξ Z (matrixAux_163 α γ t' w) e)

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M23115 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

def PrimeNeZeroCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_26 ξ κ → SubmodZModCond_15 ξ κ

def PrimeNeZeroCond_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_27 ξ κ → SubmodZModCond_26 ξ κ

def PrimeNeZeroCond_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a b (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z w b))

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M56422 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

def PrimeNeZeroCond_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ)
    (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (s : WittVectorSubfieldCarrier p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmodZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) (APF.RMA.box c₁ c₂)

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M03349 -/
section
noncomputable section
namespace Arithmetic.E
open APF

theorem arithmeticAux_83 : MaxCondCardCondCond :=
  ⟨PairUpper.maxCond_3, PairUpper.maxCond_6, PairUpper.maxCond, PairUpper.absPowMulComm, PairUpper.cardCond_27, PairUpper.cardCond_32, PairUpper.cardCond_30,
      PairUpper.primesCond_2,
    PairUpper.hBHq, PairUpper.primesCard, PairUpper.cardTransLt, PairUpper.arithmeticAux_110, PairUpper.filterLeDivIff,
        PairUpper.filterPrimes_3,
    PairUpper.powBoundCastNonneg⟩

end Arithmetic.E
end
end
