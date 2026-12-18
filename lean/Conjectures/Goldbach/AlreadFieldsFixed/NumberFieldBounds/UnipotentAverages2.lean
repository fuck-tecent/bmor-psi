import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.OrbitSplitting
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances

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

/-! 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 从素数集合的最小元和对数界出发，控制约化产生的误差。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 -/

/- P.M48670 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA MatIsSymmCases

/-- 选取 θ 使 f₀ θ ≤ B₀ + τ * B。 -/
theorem EvalGtNcard.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → sm12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcard ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcard (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  set good : Finset (sm12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine UFRep.filterLeM _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have powLeMul4 : EvalGtNcard ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine imLeTrans _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact sm12.rkLeNcard good
  exact (powLeMul4.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.erA a := by
  filter_upwards [bLeDist hA h₀ 1, arSubIff n (le_trans (by norm_num) h₀), MatPosBits.hat, valPos13 h₀, mulBd7 1 a,
    antitoneBd, evalEqDep 4, evalE9 2 1, lamBd 1 c, cBd 1] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erA a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Sc.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA h₀ in
/-- 给出 radius (stabProj B.X u) ^ 2 的上界。 -/
theorem logDetEq {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (_hy : y.mom1 = 0) (hG : G.mom1 = 0) (distAux_15 : dist y (stabProj B.X y) ≤ κ)
    (evalAlgebraMapAux_5 : dist G (stabProj B.Y G) ≤ ε) (off : ∃ I, RenamingDisjoint I G ∧ coordIdx q B.natural3 ∉ I) (hz : dist z₀ (APF.RMA.box y (ϱ • G)) ≤ κ)
    (pos : cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G)) (hu : |u.mom1| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ * radius G + 1 ≤ m) :
    radius (stabProj B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indepIff.1 (B.valE2 hq hq')).2.2
  have infPlace : 0 ≤ κ := dist_nonneg.trans hz
  have real75 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvPBd4, hErr_12⟩ := smMatCl (X := A.M.F) B.X
  obtain ⟨ratFunc_6, hRatFunc_13⟩ := smMatCl (X := A.M.F) B.Y
  have suppE : ∀ x : A.M.F, cPair x (stabProj B.X y) = 0 → |cPair x y| ≤ radius x * κ := fun x hx => by
    simpa [hx] using (matLeDist2 x y (stabProj B.X y)).trans (mul_le_mul_of_nonneg_left distAux_15 (valNN x))
  have hPowEqAeval : |cPair G y| ≤ radius G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact suppE G (matEqZero6 (Finset.disjoint_singleton_right.2 hX) (matH2 hG) hI
      (projEqRenamingZEq (dependsCoord q B.natural3) y))
  have hSupportEqEq := suppE _ (matEqZero3 indep.symm (matH2 (valueEqZero_100 B.Y hG)) (smMat11 _ _) (smMat11 _ _))
  have distEq_47 : radius (stabProj B.Y G) ^ 2 = radius G ^ 2 - dist G (stabProj B.Y G) ^ 2 := projEqDist ratFunc_6 hRatFunc_13 G
  have short : radius (stabProj B.Y G) ≤ radius G := projBd ratFunc_6 hRatFunc_13 G
  have low : ϱ * radius (stabProj B.Y G) ^ 2 - 2 * κ * radius (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) := by
    have self : cPair G (stabProj B.Y G) = radius (stabProj B.Y G) ^ 2 := (projE ratFunc_6 hRatFunc_13 G).2.1
    have box := matBd (stabProj B.Y G) y (ϱ • G)
    have evalBd := (matLeDist (stabProj B.Y G) (APF.RMA.box y (ϱ • G)) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (valNN _))
    rw [matE2, matE _ G, self] at box
    rw [matE _ z₀] at evalBd
    linarith [(abs_le.1 hSupportEqEq).1]
  have submodAux_179 : _ ≤ radius (stabProj B.Y u) ^ 2 := powLeProj ratFunc_6 hRatFunc_13 (smMat11 B.Y G) real75 (by positivity) low
  have split : radius (stabProj B.X u) ^ 2 + radius (stabProj B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polyIff u) ^ 2 :=
    starE clAux2.1 clAux2.2 mvPBd4 hErr_12 ratFunc_6 hRatFunc_13 (fun x hx => by
      rw [show CAT0.proj _ x = polyIff x from polyIff4 indep hx]
      exact (projE clAux2.1 clAux2.2 x).1) u
  have inv : radius (polyIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valNN _) ((distBd16 u).trans hu) 2
  have hErr_7 := powEqMat y (ϱ • G)
  have hErr_6 := spanLeCard y (ϱ • G)
  rw [val3] at hErr_7 hErr_6
  rw [matE2, matE y] at hErr_7
  have up : radius z₀ ^ 2 ≤ (radius (APF.RMA.box y (ϱ • G)) + κ) ^ 2 :=
    pow_le_pow_left₀ (valNN _) ((distBd15 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (stabProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg evalAlgebraMapAux_5 2
  have y₀ := valNN y
  have G₀ : 0 ≤ ϱ * radius G := mul_nonneg real75 (valNN G)
  have e₁ : κ * (ϱ * radius (stabProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * radius (APF.RMA.box y (ϱ • G)) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * cPair G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hPowEqAeval).2 real75
    have : κ * (ϱ * radius G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [distEq_47] at submodAux_179
  linarith
omit hA in
/-- 选取 σ 使 Function.Injective (boxMod2 ℚ ∘ σ)。 -/
private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
        ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 11, valPos13 h₀, antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxMod2 ℚ : Fin (s.boxSubmodZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellA : 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ≤ 5 * s.tiA 12 :=
    calc 5 * r * (s.polyMvP 16 : ℝ) ^ 2 = 5 * (s.polyMvP 16 * (r * s.polyMvP 16)) := by ring
      _ ≤ 5 * (s.polyMvP 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiA 12 := by rw [lamEq_5 l₀.le, lamEq_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardAux_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellA
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) +
      injectiveData_2 A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ := fun σ => by
    have : (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepCondInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valNN _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0))]
  have mean : ∀ p : sm12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ)) ≤ 6 * s.tiA 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveEq_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1), injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt22 (K := AlgClosZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiA 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiA 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiA; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellA, hInjectiveEq_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcard.addBound_154 _ (fun σ p => err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcard.filterH le_rfl mean)
  have t₁ : s.tiA 12 * s.lam ^ 11 = s.tiA 1 := lamEq_8 l₀ 1 11
  have t₂ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiA 12 ≤ s.tiA 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiA 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiA 12 + (5 * s.tiA 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiA 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiA 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
      ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxMod2 (AlgClosZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeRk (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ]
omit hA in
/-- 构造满足距离条件的 u。 -/
private theorem errGtLam (a' : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧
        sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [arithmeticSubIff_12 n h₀ a', evalEqDep 3, cLeLam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
/-- 给出 radius y' ^ 2 的上界。 -/
private theorem powLeLam_10 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erA a * s.lam ^ 2 := by
  filter_upwards [distLeMul_33 hA h₀ a c ha, evalEqDep 3, evalE9 140 1, cLeLam 10, oneLeLam_2 a, antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiA 2 * s.lam = s.tiA 1 := by simpa using lamEq_8 l₀ 1 1
  have t₃ : s.tiA 3 * s.lam = s.tiA 2 := by simpa using lamEq_8 l₀ 2 1
  have t₄ : s.tiA 16 ≤ s.tiA 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiA 16 * s.lam ^ 4 ≤ s.tiA 1 := (lamEq_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiEq_2 := anti.2.2.1 16
  have hMulEq_85 : 10 * s.tiA 1 ≤ 1 := by nlinarith
  have cellA : 3 * s.tiA 16 ≤ s.tiA 2 := by nlinarith
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.erA a) ^ 2 ≤ 36 * s.erA a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.erA a * s.erA a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erA a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erA a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erA a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (stabProj B.X u) + 3 * s.tiA 16 := by
    have h₁ := (distBound_34 B.X u.negShift u).trans_eq (dist7 u)
    rw [mean] at h₁
    linarith [distBd15 y' (stabProj B.X u.negShift), distBd15 (stabProj B.X u.negShift) (stabProj B.X u), hz.mean]
  have short : radius (stabProj B.X u) ≤ s.lam ^ 4 := (projBd (smMatCl B.X).1 (smMatCl B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valNN _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiEq_2.le
  have e₆ : s.tiA 16 * s.tiA 16 ≤ s.tiA 1 * s.tiA 1 :=
    mul_self_le_mul_self hAntiEq_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiA 1 * (10 * s.tiA 1) ≤ s.tiA 1 * 1 := by gcongr
  linarith
/-- 构造满足半径条件的 a。 -/
theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erA a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erA a' * s.lam ^ 2 ∧ MatAlg B y G (s.erA a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, errGtLam (d := d) (n := n) h₀ a', injectiveLeErr (A := A) h₀, injectiveBound hA h₀,
    powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega), mulLeLam_2 h₀, evalEqDep 2, evalE9 4 1, cLeLam 10, lamBd 3 (C₁ + 42),
    cBd 2, antitoneBd, powBdA19 40 0 a', oneLeLam_2 (a' + 1), mulBd7 4 (a' + 1)]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti erA one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, rkEqSm (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepH3 _).2 hz.cellA) e₀ e₁
  have c₁ := rkEqSm (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := rkEqSm (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellA hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGsGeo) (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mom1 = z₀.mom1 := injectiveDataEq A.mass pos inj z₀ hz.cellA (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).mom1| ≤ 2 * s.tiA 16 := mean ▸ hz.mean
  have range : StepH (ξ 0) (r * s.polyMvP 16) := stepCondInjectiveData A.mass σ 0
  obtain ⟨y', rat, opTgt, lift⟩ := proj 𝒮 B.X (ξ 0).negShift _ _ uo ⟨_, dependsCoord _ _⟩ (IsRat.isMaxIffAlgMap hA fin range)
    (by linarith [rkEqSm (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmodZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxMod2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, rkEqSm (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), rkEqSm (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CAT0.distBd14 ((smMatCl B.X).1.projSmul (smMatCl B.X).2) y' (smMat11 B.X _)).trans
      (opTgt.trans (anti.2.2.2 (by norm_num)))
  ·
    have valE2 : LocU B.X := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valE2 (smMat11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabProj B.X).mono (by linarith)
    have d₁ := (distBd3 p.1 (ξ 0).negShift (ξ 0)).trans_eq (dist7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rat4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRed3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
    have rationalAux_5 := mul_le_mul_of_nonneg_right erA l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulEq_85 21 (by norm_num)]
  ·
    have product : cPair z₀ (stabProj B.Y G) ≤ cPair (ξ 0) (stabProj B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellA (fun i a => by
        rw [stepEq_22, ← mat11 (B.g (i + 1)) (L2F.ofLatEl (z₀.step a)), smMat11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      opTgt (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erA (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPLeRk : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, rkEqSm (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBd56 p.1 mvPLeRk (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFil p.1 z₀) (A.reduceFil p.1 z₀) _).trans ?_
    rw [dist_smul, dist_comm _ (A.reduceFil p.1 z₀)]
    linarith [hMulEq_85 21 (by norm_num)]

end APF.ResGeo
end
end

/- P.M73837 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
theorem lamE : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
theorem matZMod (r : ℕ) : (s.matZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.valPos5 r).le
theorem arPos : 0 < s.srMem ∧ s.srMem ≤ 1 := ⟨h.valPos4 2, h.powLeLeOneInvPosLe (Nat.zero_le 2)⟩
theorem arithmeticLeLam : (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arPos
  have := h.lamStrictBd
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem expBd2 : winMass s.srMem ≤ s.srMem := by
  obtain ⟨h₀, h₁⟩ := h.arPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffPt2

def MatDer (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) :=
  logBound_62 n (by omega) _
theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem coordBound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), oneBound_58 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
theorem arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [coordBound n h₀, MatPosBits.hat] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
theorem oneBd15 (n : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff6, powBdA19 n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.erA 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.erA 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erA] using hn

section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
theorem smMat11 {Γ : Type} (Z : MSS → Γ) (u : X) : StabFix Z (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1
omit [CAT0 X] [IsIsometricSMul (↥MixRen) X] in
theorem submodMatrix_12 {Γ : Type} (Z : MSS → Γ) : StabFix Z (0 : X) := fun g _ => valEqZero4 g
end Cone

variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 构造满足半径条件的 C'。 -/
theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := isRatBd2 hA 1
  obtain ⟨C₂, prodMulDistribHprod⟩ := isRatBd hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, hF, prodMulDistribHprod, lamBd 1 (C₁ + 1)] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v (APF.RMA.box u (s.lamE • F)), spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)))
      (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)), hs.oneBd14 (c + 2)]

/-- 选取 C' 使 IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C')。 -/
theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3 := by
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, prodMulDistribHprod, hproj, evalE9 4 r, lamBd 1 (c + C₁ + 2)]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  have aevalAux_88 := hy.smul hA (s.matZMod r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hRkE : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W) (s.matZMod r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)) =
        (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      (APF.RMA.box (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W)) (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W))]

end APF.ResGeo.MvPCases
end
end

/- P.M15198 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)

include hA in
theorem filterUpwardsIsRat (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le

include h₀
theorem famZMod_3 {j a c : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) : ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, coordBound n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩

theorem subIffFam : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [arithmeticSubIff_4 n h₀, oneBd15 n, valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]

include hA
/-- 选取 C' 使 IsRat d w (s.lam ^ k) (s.lam ^ C')。 -/
theorem submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := submodMatrixLeLam (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [subIff6, hQ, lamBd 1 c] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]

omit hA h₀ in
/-- 选取 yo 使 sm7 S.T j (δ + 4 * e) yo。 -/
theorem resLam {p : Nat.Primes} {lam η : ℝ} (S : DenseD (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : StepH w R)
    (hsh : sm7 S.T j δ (locA3 B.smZMod5 (stabProj B.smZMod5 u))) (opTgt : dist (B.g 6 • A.reduceFil p w) (S.evalEqZero2 (stabProj B.smZMod5 u)) ≤ e) :
    ∃ yo, sm7 S.T j (δ + 4 * e) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p w) (S.evalEqZero2 (yo B.X)) ≤ e := by
  have hX := coord3 hq B.natural3
  have back : moveVar (B.g 6)⁻¹ B.smZMod5 = B.X := eIdL _ _
  set x := (B.g 6)⁻¹ • stabProj B.smZMod5 u with hx
  have read : locA3 B.smZMod5 (stabProj B.smZMod5 u) B.X = x := by rw [← back]; exact loc6 (smMat11 _ _) _
  have fix : StabFix B.X x := back ▸ (smMat11 B.smZMod5 u).smul _
  have distLeMul2 : dist (A.reduceFil p w) (S.evalEqZero2 x) ≤ e := by
    rwa [hx, S.appTopEq, ← dist_smul (B.g 6), smul_inv_smul]
  have liftBd : dist (A.reduceFil p w) (S.evalEqZero2 (x.truncate R)) ≤ e := by
    rw [S.smLocEq3, ← ((stepCondRes (δ := 0) p).1 hw).lamE2]
    exact le_trans (by simpa using (L2F.lipschitzGtLam R).dist_le_mul _ _) distLeMul2
  obtain ⟨eqv, hEqvFix⟩ := eqvEqY hX (y := x.truncate R) fun g hg => by rw [actStepCondEq, fix g hg]
  refine ⟨locA3 B.X (x.truncate R), (hsh.opTgt eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, hEqvFix, ← S.dist8]
    linarith [dist_triangle_left (S.evalEqZero2 x) (S.evalEqZero2 (x.truncate R)) (A.reduceFil p w)]
  · rw [hEqvFix]
    exact stepH2 R x
  · rwa [hEqvFix]

/-- 构造满足半径条件的 a。 -/
theorem ackMem (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erA a') ∧ radius y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := distLePolyIff n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ 2
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [subIff6, hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, arithmeticSubIff_4 n h₀, subIffFam (A := A) (n := n) h₀,
    lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  set ε := s.erA (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBd10]) (by linarith)
  have hOneBoundEq_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [val3, hs.lamE] at hCoordSmall
  choose valueNonpos fix opTgt sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardEq_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBd8 (by omega) (by omega)))
    (by linarith [hs.lamBd10, hs.facBd]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.facBd]⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := opTgt p E hE
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq,
      DenseD.rangeStepEq _ (coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X))
      (APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X)) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩

end APF.ResGeo.MvPCases
end
end

/- P.M34938 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀

/-- 选取 a 使 SubIffFamCond_2 d n C₀ j a' C'。 -/
theorem eval8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, isRelBind (n := n) hA h₀ 4, arithmeticSubIff_13 n h₀, arithmeticBound_2 n h₀, lamBd 1 C',
    oneLeLam_2 (a₁ + a' + 2), mulBd7 3 (a' + 1)] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) ne
  have hXY := B.valE2 (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : LocU (mvPPoly2 B.X (lieLeNorm B.Y)) :=
    indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y (APF.RMA.box (s.matZMod r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y))))) hw le_rfl
    (by linarith [hs.powBoundAux_72])
  refine ⟨B.natural2, w, hw, ((shadow.depGt hSmall_7).depGt isRelBind).mono ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToE, opTgt⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p B.X)) ≤ s.erA (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left opTgt (pow_pos hs.valPos5 r).le
  have hMulLeMulOfNonnegRightEq_21 := mul_le_mul_of_nonneg_right (hs.powLeLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToE).mono (by linarith)) hXY (by linarith [hs.oneBd14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.erA (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [DenseD.dist8]
  exact hyh E hE

/-- 选取 a 使 SubIffFam d n C₀ j a' C'。 -/
theorem castEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBd hA h₀ 4
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [subIff6, h, h', hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, coordBound n h₀, arithmeticSubIff_4 n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  set δ := s.erA (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ 1) (coordIdx (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd hq (s.leLeftLamLe n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lieLeNorm B.Y) (mulEqCard 1 B.natural2 le_rfl)
    fun ω => (qBd _ ω).trans (by exact_mod_cast prodLeDeg base (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mulLePow10, hs.t]
    linarith [hs.lamBd10, hs.derivle (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivle (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBd52]) (by linarith [hs.powBd52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBd7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBd7 (show C₁ < c + C₁ + 2 by omega),
      hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmodMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, StabFix (pairV B.X B.Y) valueNonpos ∧ (SubmodSubmodCondCond (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
        dist valueNonpos (APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a₁ * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ≤ s.erA a₁ * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos))) ≤ s.erA a₁ * s.lam → ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ s.erA (a' + 1) * s.lam)) := fun p => by
    by_cases mid : SubmodSubmodCondCond (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, submodMatrix_12 _, fun h => absurd h mid⟩
  choose valueNonpos fix hzo using hValueNonposSubmodMatrix
  obtain ⟨w, hw, -, -, hSmall_7⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lamBd7 (show 4 < 5 by omega), hs.oneLeLam 4]) fix
  refine ⟨B.natural3, w, hw, EvalGtNcard.mono (((shadow.depGt lift).depGt hRedEqVerts).depGt hSmall_7) ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, opTgt⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hCoeffMemBd⟩ := hat _ B.natural3 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, monic35⟩ := hat 1 B.natural2 le_rfl p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hCoeffMemBd monic35
    rw [← (𝒮 p).dist8, DenseD.coneMatEq, DenseD.isoEqEq, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)) ((𝒮 p).evalEqZero2 (yh p E₁))
      (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))
    rw [AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ monic35) hl.le
    linarith [opTgt E₁ hCoeffMemBd, hs.oneBd14 4, dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)))
      (APF.RMA.box ((𝒮 p).evalEqZero2 (yh p E₁)) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locA (locAux_13 (coord3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLt2 j hj).eqv _ _ hE.1, ← (𝒮 p).dist8, DenseD.appTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))

/-- 选取 a 使 SubIffFamCond_3 d n C₀ (j + 1) a' C'。 -/
theorem maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, arSubIff3 (n := n) hA h₀ 1, arithmeticBound_2 n h₀, oneBd15 n,
    oneLeLam_2 (a' + 1), mulBd7 2 (a' + 1)] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := mulEqCard.1
  obtain ⟨g, l', indepFunGt, move⟩ := locEqCoord (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.hLt2 j hj).eqv) (locAux_13 (coord3 hq l).1) g
  rw [show moveVar g (lieLeNorm (coordVar _ l)) = lieLeNorm (coordVar _ l') from congrArg lieLeNorm move] at lift'
  have hX := coord3 hq l'
  have ind := indepA (dependsCoord _ l') hI (Finset.disjoint_singleton_left.2 indepFunGt)
  choose E₀ dist12 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind mulEqCard hV
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) mulEqCard.1 (indepEquiv hX ind) (small _ (sumLeCard n _))
    (hy.g hA g)
  have hGLeLam : s.lamE ≠ 0 := fun e => hl.ne' (by rw [← hs.lamE, e, NNReal.coe_zero])
  have leRfl_3 : RedFun 𝒮 (2 * s.erA (a' + 1)) (5 * s.erA (a' + 1)) (s.lamE⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift' hSmall_7) (by linarith [hs.powLeLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFil p.1 (g • y)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.q j (E₀ p))) ≤ s.erA (a' + 1) * s.lam := by
      rw [← hs.pow20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (dist12 p)) (pow_pos hs.valPos5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • w)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G (j + 1) E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hGLeLam, one_smul, hs.lamE, ← AGG.resE] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldEq_2 := hs.mulLeOne2 a'.succ_pos
  obtain ⟨G, hShadow, submodExpEq_7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, submodExpEq_7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valuePos_21 1]

end APF.ResGeo.MvPCases
end
end

/- P.M65488 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)

theorem arithmeticInitCond {s : Sc} {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitH d 𝒮 B G ε D) (hε : ε ≤ ε') : InitH d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem ratMono {s : Sc} (hs : toAffPt2 s) {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : MvPIsLeft d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    MvPIsLeft d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBd.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, opTgt⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, opTgt.trans hl⟩⟩

/-- 逐点验证关于和的断言。 -/
theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : DenseD (p := p) (A.res p) n s.lam s.srMem) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MSS → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (opTgt : dist y (S.evalEqZero2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist G (S.evalEqZero2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (APF.RMA.box y (hiN s.srMem s.lam • G))) (APF.RMA.box y (hiN s.srMem s.lam • G)) ≤ e) :
    PderivGt S.T s j (e + 2 * δ + 2 * (hiN s.srMem s.lam * ε)) q' yo := by
  set ϱ := hiN s.srMem s.lam
  have hX := coord3 hq B.natural3
  have hY := locAux_13 (coord3 hq' B.natural2).1
  have close : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E))) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneMatEq, S.isoEqEq]
    refine (distBd _ _ _ _).trans (add_le_add opTgt ?_)
    rw [RMA.distE]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimes s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locA hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdL _ _))] at this
    have exMatFull : (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) = B.g p • (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))) := by
      rw [isoWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1, zE4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [exMatFull, ← S.dist8, S.appTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))))
      (B.g p • (APF.RMA.box y (ϱ • G))) (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valE2 hq hq').1 hXY.1 fun c => ((B.valE2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimes s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdL g (lieLeNorm B.Y) ▸ hE.locA (hY.locA g) g⁻¹
  have shift : (mvPPoly2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isoWithEq, isoWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locA _), (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1,
    zE4, ← shift] at this

include h₀
theorem mapsToE : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff6, arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩

include hA
/-- 构造满足乘方条件的 a。 -/
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erA b) ∧ MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1) := by
  obtain ⟨a₁, honeA⟩ := ackMem (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, hstepA⟩ := lamBound_26 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, honeA⟩ := honeA c
  obtain ⟨C₂, hstepA⟩ := hstepA c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, honeA, hstepA, evalE9 1 (2 * b + 3), lamBd 1 (C₁ + C₂ + 2)]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  set ε := s.erA (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hε0 : 0 < ε := hs.valPos4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowA : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.erA b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBd7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBd8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.erA b ^ 2 = s.erA (2 * b) := by rw [Sc.erA, Sc.erA, ← pow_mul, mul_comm]
  refine (existsValCond (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.erA (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPIsLeft d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValH := fun y => MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1))
    (by have := hs.valPos4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.erA (2 * b) = s.t ^ 2 := by
      have := hs.pow20 (2 * b) 0
      rw [zero_add, Sc.erA, Sc.erA, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.erA, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valPos4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeA 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valNN _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFinA, move⟩ := hstepA 𝒮 j hj B G y _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.erA b * s.lam) ^ 2) with small | largeAux
    · have : √Ψ ≤ s.erA b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valPos4 b) hl).le, small⟩
      exact .inl (EvalGtNcard.mono move (hs.powLeLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeAux
      linarith [mul_le_mul_of_nonneg_right (hs.mulBd8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]

theorem starE {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' := by
  obtain ⟨a, hitAux⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', hitAux⟩ := hitAux c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, famZMod_3 h₀ h, hitAux, mapsToE (d := d) (n := n) h₀, oneLeLam_2 (a' + 1)]
    with s hs lamAux_116 hitAux hper one 𝒮
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩

end APF.ResGeo.MvPCases
end
end

/- P.M70276 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem existsStarEqAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' :=
  MvPCases.starE hA h₀ hj a'
theorem existsAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' :=
  MvPCases.eval8 hA h₀ hj a'
theorem existsUnusedSectionVars {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' :=
  MvPCases.castEqV hA h₀ hj a'
theorem existsUnusedSectionVars_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' :=
  MvPCases.maxIdealId2 hA h₀ hj a'
theorem unusedSectionVarsAux (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 :=
  MvPCases.filterUpwardsIsRat hA a

end APF.ResGeo
end
end

/- P.M72616 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

theorem ar23 {s : Sc} {𝒮 : FamA A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : IsRatVal d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : IsRatVal d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem inj2 : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [arSubIff8 (A := A) (n := n) h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩

/-- 构造满足乘方条件的 C'。 -/
theorem lamBd28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) →
    ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hproj⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hproj, arSubIff3 (n := n) hA h₀ 1, inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    antitoneBd, arSubIff2, powBdA19 n 0 1, cLeLam 1]
    with s hproj hSupE htrAux mulEqCard ⟨_, erA, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  have tiA : s.tiA (C₁ + 1) ≤ s.tiA 1 := anti (by omega)
  have hw₀ : 0 ≤ winMass s.srMem := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRatCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedFun 𝒮 (ς + s.tiA 1) (e + 2 * s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L :=
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit : √(n * winMass s.srMem) ≤ 1 := by
    have h₁ : s.erA 1 ≤ 1 := by simpa [Sc.erA] using erA (Nat.zero_le 1)
    have h₂ : n * winMass s.srMem ≤ n * s.erA 2 := by gcongr; exact hw.expBd2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit, ((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRatCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)

/-- 构造满足对数条件的 C'。 -/
theorem adjoinEq_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hSLeUniv⟩ := polynomialEqIdeal (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, hrem⟩ := lamBd28 (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hSLeUniv, hrem, addNeLog n (C₀ := C₀) (by omega), smBd5 n h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithmeticSubIff_5, arSubIff2, lamNonneg, mulBd7 16 (κ + 5), antitoneBd,
    evalE9 2 κ, lamBd 2 c₁, lamBd (2 * C₁) 1, lamBd2, evalEqDep 8, valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegStarEq := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegStarEq.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegStarEq
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegStarEq.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * s.srMem * √(winMass s.srMem) / k := by have := hw.pos; positivity
  refine ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.val5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.erA (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.erA] using erA (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith

end APF.ResGeo.TranscendentalEval
end
end

/- P.M34694 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

theorem mulLePow_17 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [cBd C₁, cBd 1, evalEqDep 1] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr

theorem powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [evalEqDep 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩

def oneA (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.erA (κ + 5) + r * (s.erA (κ + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))

/-- 给出 k * (oneA s κ k r + s.erA (κ + 6)) 的上界。 -/
theorem addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.erA (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [arithmeticSubIff_5, evalEqDep ((928 * √n) ^ 2), evalEqDep 1, antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.erA (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.erA (κ + 5) ≤ 2 * s.t ^ κ * s.erA (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.erA];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.erA (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc k * (oneA s κ k r + s.erA (κ + 6)) = k * s.erA (κ + 5) + k * s.erA (κ + 6) +
        r * (k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))

/-- 清除分母后证明 r * (1 / k) ≤ 1 / 2 等条件。 -/
theorem rLeAdd (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA a := by
  filter_upwards [arithmeticSubIff_5, evalEqDep 4, antitoneBd, powBdA19 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.erA (a + 3) := by rw [Sc.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.erA 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.erA b ≤ s.t⁻¹ * s.erA (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.erA (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA (a + 3) + 5 * s.t * (s.t⁻¹ * s.erA (a + 3) +
          2 * 1 * s.t⁻¹ * s.erA (a + 3) + s.t⁻¹ * s.erA (a + 3)) + 5 * s.t * s.erA (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.erA (a + 3) := by field_simp; ring
      _ ≤ s.erA a := memComplSingletonIff_7.trans (anti (by omega))

/-- 构造满足乘方条件的 M。 -/
theorem rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [lamNonneg, mulLePow2 n (C₀ := C₀) (by omega), evalE9 (n * ((n + 4) * C₀ + 22)) 1, evalE9 6 1,
    lamBd (4 * n * C₁) 1, lamBd 1 (c + c' + 1 + 2 + 1 + 1), lamBd2, cBd 4]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩

end APF.ResGeo.TranscendentalEval
end
end

/- P.M57946 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

def Sc.kkA (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := TranscendentalEval.adjoinEq_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, TranscendentalEval.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C) : ∀ᶠ s : Sc in subIff2,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalEval.inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), powBdA19 2 0 a, mulBd7 1 (a + 1), antitoneBd, evalEqDep 1, cBd 1]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 选取 a 使 SubIffFam4 d n C₀ C₁ (j + 1) a' C'。 -/
theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCond_3 d n C₀ (j + 1) a c → SubIffFam4 d n C₀ C₁ j a c → SubIffFam4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', xRepAux_3⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalEval.rLeLam n h₀ C₁ c c'
  refine ⟨M + 1, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, zLeLam h₀ hj hT0Aux hA, TranscendentalEval.mulLePow_17 C₁, TranscendentalEval.powBoundAux_99 (κ := a' + 3) (by omega),
    TranscendentalEval.addLeMul (Nat.zero_lt_of_lt hj) (a' + 3), TranscendentalEval.rLeAdd a', TranscendentalEval.lamNonneg, TranscendentalEval.arSubIff2, antitoneBd,
    mulLePow2 n (C₀ := C₀) (by omega), lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.val5 at σ
  change s.t ^ (a' + 3) ≤ s.kkA (a' + 3) at hk
  change (s.kkA (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkA (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.val5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.erA (a' + 3 + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (TranscendentalEval.oneA s (a' + 3) k r)
    (s.val5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine TranscendentalEval.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.val5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalEval.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalEval.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(winMass s.srMem) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
theorem ar30 (C₁ : ℝ) (a : ℕ) : SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneBd, evalEqDep 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le

end APF.ResGeo
end
end

/- P.M38226 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

private theorem lamBound_58 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.erA a ≤ s.erA a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, lamBound_58 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem SubIffFamCond_2.mono {j a c c' : ℕ} (h : SubIffFamCond_2 d n C₀ j a c) (hc : c ≤ c') : SubIffFamCond_2 d n C₀ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') : SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem succPosLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCond_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsAux hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsAevalEq hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := existsStarEqAevalEq hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨diagonalAux_6, hCBd3⟩ := h₅ c₄
    exact ⟨diagonalAux_6, hCBd3 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem monoZeroLeLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFam4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, ar30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := succPosLe hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem zLeValEq (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erA 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end APF.ResGeo
end
end

/- P.M11504 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpenSubmod : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem submodInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem gamSubmod (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubmod.measurableSet (submodInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmodEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmodEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA

open Classical in
private theorem lamGamSubmod [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    LamSm 𝒥 := by
  intro hNeA hI lam hl
  have ok := gamSubmod h hNeA hI hl
  obtain ⟨zilberHeights, srMem3, opTgt⟩ := mesPr4 h hl
  have zeta := S.lam3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSubmod (submodInclusion hI) ok n
  rw [sm132, zilberHeights] at zeta exact
  rw [srMem3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))

private theorem LamSm.evalEqZero2 (c : Core W) {𝒥 : ExpSr c.W' n η Λ} (h : LamSm 𝒥) {zeta4 : ExpSr W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MSS → ZMod (p ^ n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a)) :
    LamSm zeta4 := by
  intro hNeA hI lam hl
  obtain ⟨ζ, zeta, exact, opTgt⟩ := h hNeA hI lam hl
  refine ⟨backA c ζ, smulGram c zeta, exact.evalEqZero2 c, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le (opTgt E a hE)

open Classical in
theorem combEqAdd_3 (W : ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamSm 𝒥) ∧ ∀ l : Λ, ∃ S : DenseD W n l η, ∀ (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have ex : LamSm 𝒥 := lamGamSubmod S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zeta4, ⟨hK', ex.evalEqZero2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, ResGeo.towerOfSubRead (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
end Prime

/-- 逐步推得resAtTop的等式。 -/
theorem andLamBoundGt {A : AGG} (d : ArakDeg A) {C} (h : d.NumMap C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValEq (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJA ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.val5, Sc.t, Sc.srMem]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erA, Sc.t]; linarith)

end APF.PPM
end
end

/- P.M06879 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits Ultralimits.BddDeg ResGeo

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr

theorem windowSumBounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * winMass η ≤ zeta2 η Λ ∧ zeta2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * winMass η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub2 hη existsCongr (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombToNNRealThry.subLeAdd4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

end Windows

theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + srMem J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendstoSubringMembership.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJA => ?_) (h.mono fun J hJA => ?_)
  · exact div_le_div_of_nonneg_right hJA.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJA.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr

end Side

/-- 构造满足极限条件的 b、C。 -/
theorem primesRes_3 {A : AGG} {d : ArakDeg A} (hB : resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => srMem3 J (Λ J) / lePrimes b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => cardLI θ (srMem J) (Real.log J ^ b)
  have largeAux := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * srMem J < 1 - θ :=
    (tendstoSubringMembership.const_mul 3).eventually_lt_const (by linarith)
  have log11 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n, PrimesResErr d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, largeAux, small, logLePow_6 b one_pos, eventually_ge_atTop 2]
      with J matNeZero ht small range hJA
    obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := memPosMem h0 h1 hη existsCongr hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := matNeZero (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
        (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
        fun l hl => (mem l hl).2.trans logBd17
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [srMem, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (comapSm3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := log11.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendstoGtAtTop_51 (by omega) 2 (largeAux.mono fun J ht => ?_), ?_⟩
  · exact rangeBdNonneg h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity)
  · simpa only [pow_one] using tendstoGtAtTop_51 (b := b) (by omega) 1 (f := fun J => srMem3 J (Λ J))
      (largeAux.mono fun J ht => by
        simpa only [pow_one] using sumLeMul4 h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity))

end APF.PPM.SideWindows
end
end

/- P.M75260 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg

structure LogScale (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBd7 : Real.log J ≤ t
  hJBound : 20 ≤ J
  hBBd2 : 20 ≤ b
  hPowBd14 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_4 : t ^ C ≤ J
  hPowLeJ_3 : t ^ (10 * (b + 30)) ≤ J

structure PairUpper {A : AGG} (d : ArakDeg A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.NumMap c₀
  containsSpecialLinearLog : LogScale n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  log11 : PrimesResErr d b C J (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) ζ
  comapSm3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PPM.SideWindows.PrNeZeroSide (srMem J) (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) (lePrimes b J)
        (ζ' P) (ζ P)

namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
def t (W : PairUpper d n) : ℝ := Real.log W.J
def Λ (W : PairUpper d n) : Finset ℝ := cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b)
end PairUpper

def pSL : ℝ := 10 ^ 30
def facBd {A : AGG} (d : ArakDeg A) (n : ℕ) : Filter (PairUpper d n) := Filter.principal {W | pSL ≤ W.t}

class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end Arithmetic.E
end
end

/- P.M46731 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA

/-- 将 c₀、hA 等组织成一组数据。 -/
structure PrimesPmin {A : AGG} (d : ArakDeg A) (n : ℕ) where
  c₀ : ℝ
  hA : d.NumMap c₀
  W : Finset Nat.Primes
  pmin : ℕ
  real18 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ real18
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  eXA : ℝ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  lam3 : ∀ P ∈ W, SmOnePt (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), LocU (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, PPM.ValMvP (ζ' P) κ'
  opTgt : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eXA * ∑ q, (a q : ℝ)
  srScale2 : ℕ → ℝ → ℝ
  cbA : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        Ar5 (ζ P) κ α γ a k (srScale2 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  hEvenA : ℕ
  hL : ℝ
  logAck : ℝ
  eL : ℝ
  real26 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFinGenerated (lift z j) ∧ BinFm.IntStep (lift z j) hEvenA ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + logAck ∧
    ∀ P ∈ W, ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E real26 ∧
      dist (A.reduceFil P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η

namespace PrimesPmin
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)

def SmH (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y S.ratFuncSubmodule ∧ d.D y ≤ S.TrdegOverCondition
def lamBinEntropy_2 : ℝ := 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η
def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
def binBd (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.real18))
def EvalGtNcard (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end PrimesPmin

variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 将 card、subA 等组织成一组数据。 -/
structure PowSqLe (S : PrimesPmin d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  subA : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  real18 : S.real18 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  zilberHeights : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  eXA : 0 ≤ S.eXA ∧ S.eXA ≤ √(2 * n) * S.lam / t ^ 2
  srScale2 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.srScale2 k s ∧ S.srScale2 k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  hEvenA : (S.hEvenA : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  logAck : 0 ≤ S.logAck ∧ S.logAck ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  real26 : 0 ≤ S.real26 ∧ S.real26 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ratFuncSubmodule : S.ratFuncSubmodule = ⌊J ^ (1 / 4 : ℝ)⌋₊
  TrdegOverCondition : S.TrdegOverCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic.E
end
end

/- P.M70776 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA

def MaxCond_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
def MaxCond_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x * y) (w + w')
def MaxCond_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x + y) (max w w' + 1)
def CardCondCond_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
def CardCond_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
def CardCond_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
def CardCond_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)

def PrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
def PrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
def PrimesCardCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) → S.EvalGtNcard (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def PrimesCardCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.EvalGtNcard m q → m < S.W.card → ∃ P ∈ S.W, q P
def PrimesLogCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
def PrimesLogCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.EvalGtNcard (2 * T / ε) fun P => f P ≤ ε
def ExpIsUnitCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcard (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def max18 (M n : ℕ) : ℕ := max (max n 10) M
def rootsAux_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + max18 M n + 5
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
def maxAux_13 (M n : ℕ) : ℕ := max (rootsAux_2 M n * cW n) (10 * ((n + 4) * 10 + 21))
def maxSubmod (M n : ℕ) : ℕ := maxAux_13 M n + 10 * (rootsAux_2 M n + 30) + rootsAux_2 M n * cW n

def PrNeZero82 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
  𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def PrimesCond_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)

def primes5 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n)
def srMem7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def srMem2 : ℝ := 3 / √W.t
def srCard2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def srCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def srCard3 : ℝ := √(2 * n) * srMem W.J * (lePrimes W.b W.J : ℝ)
def srCard4 (k : ℕ) (s : ℝ) : ℝ := srMem W.J * (n * zilberHeights W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lePrimes W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairUpper

def ExpBd : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (idealNeZero J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primes5 J) \ B).card ∧
    ∀ P ∈ primes5 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def PrimesCondCond_3 : Prop := PrimesCond_4 → ExpBd

def ContainsSpecialLinearLamCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ),
    PowSqLe S b J t →
  LogScale n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algIndepEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binBd p ≤ S.lam / t ^ 6

def MaxCondCardCondCond : Prop :=
  MaxCond_10 ∧ MaxCond_15 ∧ MaxCond_14 ∧ CardCondCond_17 ∧ CardCond_41 ∧ CardCond_34 ∧ CardCond_32 ∧
  PrimesCond ∧ PrimesCond_2 ∧ PrimesCardCond_5 ∧ PrimesCardCond_6 ∧ PrimesLogCond_6 ∧ PrimesLogCond_7 ∧ ExpIsUnitCond ∧
  ContainsSpecialLinearLamCond

end Arithmetic.E
end
end

/- P.M00409 -/
section
open scoped BigOperators
noncomputable section

namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg

theorem powBoundAux_135 {J : ℝ} (_hJA : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primes5 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem cardEq_44 (J : ℝ) : (primes5 J).card = idealNeZero J := by
  unfold primes5
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [idealNeZero, Finset.filter_filter, and_self])



end Arithmetic.E.PairUpper

namespace Arithmetic.E.PairUpper.WinWt
open Arithmetic.E APF APF.Ultralimits APF.Ultralimits.BddDeg

theorem leTransOneLePow : PrimesCond_4 := by
  intro J hJA
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : APF.ResGeo.UFRep.iocFilter m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hTendstoEqBy : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (APF.ResGeo.UFRep.powLeFilter hJA hTendstoEqBy).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

/-- 逐步推得条件 PrimesCondCond_3。 -/
theorem leTransLtOfLtOfLe : PrimesCondCond_3 := by
  intro hW J hJA B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hJ0Aux : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hValueNeZero_34 : (0 : ℝ) < J ^ 10 := pow_pos hJ0Aux 10
  refine ⟨?_, ?_⟩
  · have hn : (primes5 J).card ≤ ((primes5 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primes5 J).card : ℝ) ≤ (((primes5 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [cardEq_44] at hr
    have h9Aux := hW J hJA
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0Aux 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := powBoundAux_135 hJ0Aux.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hValueNeZero_34 hA
    have hl2Aux : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hValueNeZero_34.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end Arithmetic.E.PairUpper.WinWt
end
end

/- P.M71132 -/
section

end
