import Conjectures.Goldbach.AlreadFieldsFixed.WittCoordinateFiltrations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在平方零理想上展开维特坐标，比较幂零条件和系数等式。 -/

/- P.M14641 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (GenFrRootJacData)
/-- 汇集frame、top等数据。 -/
structure FrameTopSideSideData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ
/-- 由Option构造TowerConstsAux。 -/
abbrev TowerConstsAux (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s
namespace FrameTopSideSideData
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
/-- 逐点定义towerA。 -/
def towerA {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstsAux Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))
/-- 用幂运算定义mvP4。 -/
def mvP4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)
/-- 要求ev恒等式。 -/
def FpDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n)
    (R : psIdl (ResGeo.PFC p) fun _ : TowerConstsAux Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g =>
                                          WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    IsUnit (derivationAux_2 c' T 𝓜.dl) → evalDerivation c' T Θ 𝓜.W = 0 →
    (∀ f, derivationAux_2 c' T 𝓜.dl * v f = evalDerivation c' T Θ (𝓜.el f)) →
    ev (ResGeo.PFC p) _ T Q =
      (κ.mvP4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (κ.towerA 𝓜 v u) R
end FrameTopSideSideData
/-- 要求Function.support等条件同时成立。 -/
def NumFieldInfinitePlaceCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)
/-- 要求绝对范数的上界。 -/
def NumFieldFinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)
/-- 要求所需的u存在。 -/
def NumFieldFinitePlaceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)
/-- 要求ht的上界。 -/
def NumFieldLogCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m
end Arithmetic.V.FinitePlaceCoreTheory
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Height
/-- 分情形证明Function.support。 -/
theorem supportGtPosLog_2 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])
/-- 由single_le_sum推出Real.posLog的上界。 -/
theorem posLogBound {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)
/-- 改写后证明该结论。 -/
theorem supportFinitePlace : NumFieldInfinitePlaceCond_4 := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => supportGtPosLog_2 (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f)))
          f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (posLogBound (fun g => w (v g)) (a w))
        (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => posLogBound (fun g => w (v g)) (b w)
end Arithmetic.V.FinitePlaceCoreTheory
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Module
/-- 改写后证明对数高度的上界。 -/
theorem heightLeFinrank_2 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
/-- 由线性关系推出NumFieldLogCond_9。 -/
theorem finrankFinrankPos_6 : NumFieldLogCond_9 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := heightLeFinrank_2 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;>
      linarith
end Arithmetic.V.FinitePlaceCoreTheory
end
end
end

/- P.M10357 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
/-- 要求IsUnit等条件同时成立。 -/
def IsPointAux {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : BinGauss γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (derivationAux_2 c T 𝓜.dl) ∧ evalDerivation c T Θ 𝓜.W = 0 ∧ ∀ f, derivationAux_2 c T 𝓜.dl * v f =
        evalDerivation c T Θ (𝓜.el f)
/-- 要求所需的η存在。 -/
def PrimeMvPolyCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : WVD.MulSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (psIdl S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ smDep3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (domDeg p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)).coeff j ∈ smDep3 p _ S 1 t
/-- 要求所需的θ'存在。 -/
def PolyMonicCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → rowAux n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ rowAux n θ' θ
/-- 要求所需的R'存在。 -/
def PrimeCharPCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k → ∃ R' : MatCoeffCarrier K n (Option ζ),
      R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 要求PrimeCharPCond_8。 -/
def ArithTaylorExpansionCond : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_8
end Arithmetic.V.WittTaylorExpansion
end
end
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section weights
/-- 取depAux_2为(p : ℤ) ^ v.1.2。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2
/-- 整理多项式得乘积恒等式。 -/
theorem finsuppEq_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明Finsupp.weight非负。 -/
theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ Finsupp.weight (depAux_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depAux_2, nsmul_eq_mul]; positivity
/-- 由多项式不等式推出Finsupp.weight至少为一。 -/
theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjH dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depAux_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvAux := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • depAux_2 p w := fun w _ => by
    simp only [depAux_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [depAux_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvAux
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith
/-- 用归纳法证明幂恒等式。 -/
theorem powEqFinsupp {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (depAux_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [idlEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natBd, depAux_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : idlEqP p 1 a ≤ c) : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2
/-- 改写后证明idlEqP的上界。 -/
theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : idlEqP p 1 a ≤ c := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp
/-- 由depIffSupp.2推出属于smDep。 -/
theorem fMemSubmodDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : MatCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WVD.mvP14 K (depAux_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ smDep p _ K 1 c :=
  depIffSupp.2 fun a ha => cBound_3 hn ((WVD.mvPIffSupp.1 hf a ha).trans hx)
end weights
section mvPolyAux_29
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 : WVD.MulSubgroups (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WVD.mvP14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
    , add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WVD.mvP14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WVD.mvP14 K wz).mul (hf c.1) (hg c.2)
variable {K wz ws}
/-- 由hxy推出Monotone。 -/
theorem monotoneMvPoly_2 : Monotone (mvPolyAux_29 K wz ws).F := by
  intro x y hxy f hf b
  exact WVD.monotoneMvP wz (sub_le_sub_right hxy _) (hf b)
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WVD.mvP14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WVD.mvP14 K wz).one
  · exact zero_mem _
end mvPolyAux_29
section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明ev恒等式。 -/
theorem depEq_5 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := sfE (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm
/-- 化简后证明ev恒等式。 -/
theorem depEqMonom {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : ProjH dep) :
    ev K dep (aevalId p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h
/-- 改写后证明系数恒等式。 -/
theorem dep17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : Pt p ι B)
    (R : psIdl K dep) (I : ProjH dep) :
    (ev K dep (Pt.map (C : B →+* psIdl B dep) x + aevalId p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [eval10 (Pt.map C x) (aevalId p dep B) R (s := insert I (isRelBind p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [depEq_5, depEqMonom, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJA
    rw [depEq_5, depEqMonom, coeff_C_mul, coeff_monomial, if_neg hJA, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WVD.MulSubgroups (psIdl R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : inrE dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WVD.AnalyticAtH Φ γ m (aevalId p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalId p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalId p dep R l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
/-- 改写后证明属于Φ.F。 -/
theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH Φ γ (n - 1) (z l))
    (a : ProjH fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depAux_2 p) a) := by
  unfold ev
  refine Φ.mvPLeSupp hm hK (fun v => γ * depAux_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppEq_19]
end taylor
end Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
end
end
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
namespace PolyMonicCond_2
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
/-- 用外延性验证rowAux的等价刻画。 -/
theorem addIffWittVector {n : ℕ} {a b : WittVector p A} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this
/-- 改写后证明rowAux。 -/
theorem evalAux_17 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : rowAux m a b) :
    rowAux m (f.eval a) (f.eval b) := by
  rw [addIffWittVector] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_16 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_14 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]
/-- 整理多项式得所需的k存在。 -/
theorem existsWittVectorEval (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, wittVectorEq_16, wittVectorEq_16,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring
/-- 用幂运算定义polyE2。 -/
def polyE2 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))
/-- 由整数约束推出rowAux等条件同时成立。 -/
theorem evalPolyEq [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : rowAux j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    rowAux (j + 1) (g.eval (polyE2 g j θ)) 0 ∧ rowAux j (polyE2 g j θ) θ := by
  have h0Aux : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := existsWittVectorEval g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h0Aux
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [polyE2, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, wittVectorEqCoeff_14,
            wittVectorEqCoeff_14,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : rowAux j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [addIffWittVector] at hz ⊢
    rw [polyE2, map_add, hz, map_zero, add_zero]
/-- 定义isHomEqMat的取值规则。 -/
def isHomEqMat (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => polyE2 g (n + k) (isHomEqMat g n θ k)
/-- 用归纳法证明rowAux等条件同时成立。 -/
theorem evalEqPoly_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    rowAux (n + k) (g.eval (isHomEqMat g n θ k)) 0 ∧ rowAux n (isHomEqMat g n θ k) θ ∧
      ((Polynomial.derivative g).eval (isHomEqMat g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := evalPolyEq g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact evalAux_17 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos
/-- 用归纳法证明rowAux。 -/
theorem leInductionBase [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (existsDenCast : k ≤ l) : rowAux (n + k) (isHomEqMat g n θ l) (isHomEqMat g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    have s := (evalPolyEq g (j := n + l) (by omega) (evalEqPoly_2 g hn h0 hu l).1
      ((evalEqPoly_2 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)
/-- 用外延性验证PolyMonicCond_2。 -/
theorem natDegreeAux : Arithmetic.V.WittTaylorExpansion.PolyMonicCond_2 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, rowAux (m + 1) (WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i)
        (isHomEqMat g n θ (m + 1)) :=
      fun m i hi => ((leInductionBase g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [evalAux_17 g (hθ i) i (Nat.lt_succ_self i), (evalEqPoly_2 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (evalEqPoly_2 g hn h0 hu (i + 1)).2.1 i hi
end PolyMonicCond_2
end Arithmetic.V.WittTaylorExpansion
end
end
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData AvoidsCenters)
/-- 改写后证明该结论。 -/
theorem aevalEq_54 : ArithTaylorExpansionCond := by
  intro hGGIndepHspanHsize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegAux, -, htRank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegAux, ?_⟩
  let u : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := aevalId p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (MatCoeffCarrier K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : inrE fun _ : Option ζ => n) := by
    simp [u, aevalId, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatCoeffCarrier K n (Option ζ))) :=
      ((algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ)))).comp
        (algebraMap K (MatCoeffCarrier K n (Option ζ)))).toAlgebra
    let φ : MatCoeffCarrier K n (Option ζ) →ₐ[K] FractionRing (MatCoeffCarrier K n (Option ζ)) :=
      { algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x'
        (some w) =
        Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none *
          Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [sfE, htRank _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, sfE]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact wittVecE2 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [sfE, map_mul, map_pow, map_pow, sfE] at h1
  have e1 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatCoeffCarrier K n (Option ζ) →ₐ[K] S => f R') (evalId5L fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatCoeffCarrier K n ζ →ₐ[K] S => f R) (evalId5L fun w => hu (some w))
  have e3A : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [e1, e2, e3A] at h1
  exact h1
end Arithmetic.V.WittTaylorExpansion
end
end
end

/- P.M31973 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
section zifyAux
variable {p : ℕ} [Fact p.Prime]
/-- 逐点定义wittVector_33。 -/
def wittVector_33 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (m : ℕ) : WVD.MulSubgroups (WittVector p S) where
  F γ := { carrier := {a | WVD.AnalyticAtH Φ γ m a}
           zero_mem' := WVD.AnalyticAtH.aevalIff
         , add_mem' := fun ha hb => WVD.AnalyticAtH.add ha hb
           neg_mem' := fun ha => WVD.AnalyticAtH.exAlgClos ha }
  one := WVD.AnalyticAtH.ackMem
  mul := fun ha hb => WVD.AnalyticAtH.mul ha hb
/-- 由ha推出Monotone。 -/
theorem monotoneWittVector_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittVector_33 (p := p) Φ m).F := fun _ _ h _ ha => WVD.AnalyticAtH.mono hΦ ha h
end zifyAux
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 {σ A : Type} [CommRing A] (𝔉 : WVD.MulSubgroups A) (w : σ → ℕ) (k : ℤ) :
    WVD.MulSubgroups (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
         , add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A} (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (mvPolyAux_29 𝔉 w k).F := fun _ _ h _ hP a => monotoneAux_94 (by linarith) (hP a)
/-- 逐点定义supportSup_3。 -/
def supportSup_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k
section Eval
variable {γ ι B : Type} [CommRing B]
/-- 改写后证明属于Q.totalDegree。 -/
theorem derivationMemTotalDegree (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [derivationAux_2, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvAux : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WVD.MulSubgroups.inlMemInr 𝔉 fun i _ => by simpa using WVD.MulSubgroups.pow 𝔉 (hvAux i) (a i)
  have h2 := 𝔉.mul (WVD.MulSubgroups.natAbsMvP 𝔉 (Q.coeff a)) h1
  refine monotoneAux_94 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this
/-- 改写后证明属于supportSup_3。 -/
theorem evalDerivationMemSupportSup (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ a ∈ 𝔉.F (supportSup_3 a) := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (derivationMemTotalDegree 𝔉 monotoneAux_94 hc hx (a.coeff k)) (by simpa using WVD.MulSubgroups.pow 𝔉 hΘ k)
  refine monotoneAux_94 ?_ h
  have : (a.coeff k).totalDegree + k ≤ supportSup_3 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this
variable {B' : Type} [CommRing B']
/-- 逐点验证derivationAux_2恒等式。 -/
theorem wittVectorEqDerivation (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (derivationAux_2 c x Q) = derivationAux_2 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl
/-- 用外延性验证evalDerivation恒等式。 -/
theorem elimEq (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalDerivation c x Θ a) = evalDerivation (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalDerivation, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  exact RingHom.ext fun Q => wittVectorEqDerivation g c x Q
/-- 逐点验证属于给定集合。 -/
theorem evalDerivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierA : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - carrierA ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        evalDerivation c x Θ a - evalDerivation c x' carrierA a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, elimEq, elimEq, h1, Ideal.Quotient.eq.2 hΘ]
end Eval
section Weights
variable {p : ℕ} [Fact p.Prime]
/-- 取depAux_2为p ^ v.1.2。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 用归纳法证明和式恒等式。 -/
theorem sumEqFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : ProjH fun _ : κ => n) :
    ∑ k, domDeg p J k = Finsupp.weight (depAux_2 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb => simp only [domDeg, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [domDeg, depAux_2, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 逐点验证幂恒等式。 -/
theorem powEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : ProjH fun _ : ι => n) :
    idlEqP p 1 J * (p : ℝ) ^ n = (Finsupp.weight (depAux_2 p) J : ℝ) * p := by
  have h := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valLtOne2]
  have h2 : dep3 p n (Finset.univ : Finset ι) = (depAux_2 p : inrE (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [dep3, depAux_2]
  rw [h1, h2] at h
  linarith
end Weights
section Ideals
/-- 以求和定义idealMvPoly_36。 -/
def idealMvPoly_36 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) :=
  { carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
    zero_mem' := by simp
  , add_mem' := fun {P Q} hP hQ a ha => by
      classical
      rcases Finset.mem_union.mp (support_add ha) with h | h
      exacts [hP a h, hQ a h]
    smul_mem' := fun c {P} hP a ha => by
      classical
      rw [smul_eq_mul] at ha
      obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
      rcases hP e he with ⟨k, hk⟩ | h
      · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
      · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp)) }
variable {ν κ A : Type} [CommRing A] [Fintype ν]
/-- 改写后证明属于idealMvPoly_36。 -/
theorem inrMembership_5 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ idealMvPoly_36 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha
/-- 逐步推得属于idealMvPoly_36。 -/
theorem inlMembership_5 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ idealMvPoly_36 ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha
/-- 逐点验证属于给定集合。 -/
theorem derivationMemI {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 c x Q - derivationAux_2 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, wittVectorEqDerivation, wittVectorEqDerivation, h1]
/-- 整理多项式得属于idealMvPoly_36。 -/
theorem evalDerivationMembership {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x (Θ + X (.inl u)) a - evalDerivation c x Θ a - evalDerivation c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      idealMvPoly_36 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (idealMvPoly_36 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inlMembership_5 u
  rw [map_sub, map_sub, map_mul, elimEq, elimEq, elimEq, map_add]
  simp only [evalDerivation, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring
/-- 逐点定义idealAux_14。 -/
def idealAux_14 {R : Type} [CommRing R] (𝔉 : WVD.MulSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R :=
  { carrier := 𝔉.F x
    zero_mem' := zero_mem _
  , add_mem' := add_mem
    smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha }
end Ideals
section erwAux_2
variable {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A}
/-- 由定义得属于mvPolyAux_29。 -/
theorem mvPolyIffCoeff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (mvPolyAux_29 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F x := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F 0 := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact monotoneAux_94 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _
end erwAux_2
section EvalMvPolyCond
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 由max构造maxSupportSup。 -/
def maxSupportSup : ℕ :=
  max (1 + max (supportSup_3 𝓜.W) (supportSup_3 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)
/-- 逐点定义univSup_7。 -/
def univSup_7 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) + 2 + 2 * maxSupportSup 𝓜
variable {S : Type} [CommRing S]
/-- 逐点定义mvPolyAux_144。 -/
def mvPolyAux_144 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C matrixAux_91 * (evalDerivation (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalDerivation (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalDerivation (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))
/-- 逐点定义mvPolyAux_152。 -/
def mvPolyAux_152 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (derivationAux_2 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - derivationAux_2 (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))
/-- 逐点定义matZMod。 -/
def matZMod (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalDerivation c T Θ
      (𝓜.el f) * vb)
/-- 整理多项式得属于idealMvPoly_36。 -/
theorem mvPolyMembership_10 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h1 := evalDerivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (carrierA := C Θ + X (.inl ()))
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalDerivationMembership (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C matrixAux_91) (add_mem h1 h2)
  rw [mvPolyAux_144]
  convert this using 2
  ring
/-- 化简后证明属于idealMvPoly_36。 -/
theorem mvPolyMembership_8 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvPolyAux_152 𝓜 c T vb ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h := derivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)
section EtaleCoordinatesGenusCond
variable (𝔉 : WVD.MulSubgroups S) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include monotoneAux_94 hc hT
/-- 由整数约束推出属于mvPolyAux_29。 -/
theorem mvPolyMembership_11 {Θ matrixAux_91 : S} (hΘ : Θ ∈ 𝔉.F 1) (hMatrixMembership : matrixAux_91 ∈ 𝔉.F 1) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mvPolyMembership_3 monotoneAux_94 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (supportSup_3 𝓜.W : ℤ)
      (supportSup_3 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hMatrixMembership)) h4
  rw [mvPolyAux_144]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 由整数约束推出属于mvPolyAux_29。 -/
theorem mvPolyMembership_9 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    mvPolyAux_152 𝓜 c T vb ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := derivationMemTotalDegree 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := derivationMemTotalDegree 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [mvPolyAux_152]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 由h1推出属于supportSup_3。 -/
theorem matrixZModMemSupportSup {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (hvAux : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    matZMod 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supportSup_3 (𝓜.el f) + 1)) := by
  have h1 := evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc (fun i => add_mem (hT i) (monotoneAux_94 zero_le_one (hε i)))
    (add_mem hΘ (monotoneAux_94 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (monotoneAux_94 zero_le_one existsCongr))
  have h3 := 𝔉.mul (evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvAux _) (sub_mem h2 h3)
end EtaleCoordinatesGenusCond
/-- 整理多项式得属于给定集合。 -/
theorem matrixZModMemI (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) : matZMod 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := evalDerivationMemI I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierA := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : matZMod 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalDerivation c T Θ (𝓜.el f)) * (vb + η') + evalDerivation c T Θ (𝓜.el f) * η') := by rw [matZMod]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ existsCongr))
variable {S' : Type} [CommRing S']
/-- 化简后证明matZMod恒等式。 -/
theorem matrixZModEq_7 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (matZMod 𝓜 c T Θ vb v ε η η' f) =
      matZMod 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [matZMod, map_mul, map_sub, map_add, elimEq, Function.comp_def]
/-- 化简后证明eval₂Hom恒等式。 -/
theorem evalEqMatrix_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ matrixAux_91 : S) :
    eval₂Hom g y (mvPolyAux_144 𝓜 c T Θ matrixAux_91) =
        -g matrixAux_91 * (evalDerivation (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalDerivation (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalDerivation (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvPolyAux_144, map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']
/-- 化简后证明eval₂Hom恒等式。 -/
theorem evalEqDerivation_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvPolyAux_152 𝓜 c T vb) =
        -g vb * (derivationAux_2 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      derivationAux_2 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [mvPolyAux_152, map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']
end EvalMvPolyCond
section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 改写后证明rowAux的等价刻画。 -/
theorem addIffWittVector {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    rowAux (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WVD.wittIffCoeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩
/-- 改写后证明所需的carrierA存在。 -/
theorem existsWittVectorIsPoint (lift : PolyMonicCond_2) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPointAux 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * derivationAux_2 c T 𝓜.dl = 1)
    (he : v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (isNilpotentAux_21 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (evalDerivation c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalDerivation c T Θ 𝓜.W - evalDerivation c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (derivationAux_2 c (fun i => T i + ε i) 𝓜.dl - derivationAux_2 c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierA : WittVector p A) (v' : Φ → WittVector p A), IsPointAux 𝓜 c (T + ε) carrierA v' ∧
      ∀ f, rowAux (m + 1) (v' f) (v f * (1 + matZMod 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (isNilpotentAux_21 i)
  have hFrame4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have hValueNeZero_26 : IsUnit (WittVector.constantCoeff (derivationAux_2 c x 𝓜.dl)) := by
    have h := derivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← wittVectorEqDerivation, ← wittVectorEqDerivation] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : rowAux (m + 1) ((Polynomial.C (derivationAux_2 c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [addIffWittVector]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (derivationAux_2 c T 𝓜.dl)) * existsCongr +
      (1 - (tr (derivationAux_2 c x 𝓜.dl) - tr (derivationAux_2 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValEqOne : IsUnit (((Polynomial.derivative
      (Polynomial.C (derivationAux_2 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact hValueNeZero_26
  obtain ⟨d, hd, hFinrankEq_4⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hValEqOne
  have hd1Aux : derivationAux_2 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : rowAux (m + 1) ((𝓜.W.map (derivationAux_2 c x)).eval (Θ + η)) 0 := by
    rw [addIffWittVector, Polynomial.eval_map, map_zero]
    change tr (evalDerivation c x (Θ + η) 𝓜.W) = 0
    have hPolyGtMap := congrArg tr hP.2.1
    have heAux := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolyGtMap heAux
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalDerivation c x (Θ + η) 𝓜.W)) * heAux +
      (tr (v e) * tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hPolyGtMap +
      (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heAux
  have hIsUnitEqBy : IsUnit (((Polynomial.derivative (𝓜.W.map (derivationAux_2 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalDerivation c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalDerivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hFrame4 (Polynomial.derivative 𝓜.W)
    rw [← elimEq, ← elimEq] at h
    have hu : IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierA, hCarrierBd, hCarrierLift⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hIsUnitEqBy
  rw [Polynomial.eval_map] at hCarrierBd
  refine ⟨carrierA, fun f => d * evalDerivation c x carrierA (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1Aux, hCarrierBd, fun f => ?_⟩,
      fun f => ?_⟩
  · change derivationAux_2 c x 𝓜.dl * (d * evalDerivation c x carrierA (𝓜.el f)) = evalDerivation c x carrierA (𝓜.el f)
    rw [← mul_assoc, hd1Aux, one_mul]
  · rw [addIffWittVector] at hFinrankEq_4 hCarrierLift ⊢
    have hOneEq_13 : tr (evalDerivation c x carrierA (𝓜.el f)) = tr (evalDerivation c x (Θ + η) (𝓜.el f)) := by
      rw [elimEq, elimEq, hCarrierLift]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hFinrankEq_4, hOneEq_13]
    simp only [matZMod, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalDerivation c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalDerivation c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'
end Point
section Weight
variable {p : ℕ} [Fact p.Prime]
/-- 逐点定义depAux_28。 -/
def depAux_28 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WVD.MulSubgroups (psIdl S fun _ : κ => n) :=
  WVD.mvP14 S fun v => -(depAux_2 p v : ℤ)
/-- 化简后证明属于depAux_28。 -/
theorem pMemDep_2 {S κ : Type} [CommRing S] {n : ℕ} (P : psIdl S fun _ : κ => n) :
    P ∈ (depAux_28 p S κ n).F 0 := by
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [depAux_28] using this
/-- 清分母后证明属于depAux_28。 -/
theorem pMemDep_3 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : psIdl S fun _ : κ => m + 1} (h : P ∈ smDep3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WVD.SuppFinsupp (depAux_2 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ idlEqP p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := powEqFinsupp (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (depAux_2 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := p ^ j)).2 hw
  simpa [depAux_28] using this
/-- 改写后证明属于depAux_28。 -/
theorem aevalEqMemDep_2 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalId p (fun _ : κ => m + 1) S i).coeff j ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  have := WVD.mvPMem2 (R := S) (fun v : inrE (fun _ : κ => m + 1) => -(depAux_2 p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [depAux_2, depAux_28] using this
/-- 改写后证明系数恒等式。 -/
theorem wittVectorEq_10 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : inrE (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (aevalId p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WVD.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _
/-- 整理多项式得IsNilpotent。 -/
theorem isNilpotentCoeff {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : ProjH fun _ : κ => m + 1, (t : ℝ) ≤ idlEqP p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : inrE (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdegAux : (t : ℝ) ≤ idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := powEqFinsupp (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (depAux_2 p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [depAux_2, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hdeq : idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hdeq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdegAux
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0
end Weight
end Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
end
end
end

/- P.M12065 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF.PPM.WCP MvPolynomial
section natCastNonneg_2
variable {σ S : Type} [CommRing S]
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WVD.MulSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
    , add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)
/-- 由定义得属于mvPolyAux_29。 -/
theorem mvPolyIffCoeff {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvPolyAux_29 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvPolyAux_29 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mvPolyIffCoeff.1 hP) J)
variable (S) in
/-- 按条件分段定义submodAux_137。 -/
def submodAux_137 : WVD.MulSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _
/-- 化简后证明属于submodAux_137。 -/
theorem submodIff_22 {x : ℤ} {a : S} : a ∈ (submodAux_137 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]
/-- 改写后证明Monotone。 -/
theorem monotoneSubmod : Monotone (submodAux_137 S).F := fun x y h a ha => by
  rw [submodIff_22] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha
end natCastNonneg_2
section sm82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WVD.MulSubgroups R} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v))
    (d : σ →₀ ℕ) : WVD.AnalyticAtH F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih
/-- 整理多项式得WVD.AnalyticAtH。 -/
theorem powZeroSubSelf_2 {z z' : WittVector p R} {γ δ : ℤ} (hz : WVD.AnalyticAtH F γ m z)
    (hz' : WVD.AnalyticAtH F γ m z') (hd : WVD.AnalyticAtH F (δ + γ) m (z - z')) (k : ℕ) :
    WVD.AnalyticAtH F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WVD.AnalyticAtH.aevalIff
  rw [← geom_sum₂_mul]
  refine ((WVD.AnalyticAtH.mprA (γ := k * γ) fun i hi => ?_).mul hd).ofeqA (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ofeqA ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow_2 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v)) (hz' : ∀ v, WVD.AnalyticAtH F (γ v) m (z' v))
    (hd : ∀ v, WVD.AnalyticAtH F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WVD.AnalyticAtH F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).ofeqA (by ring)).add
      (((powZeroSubSelf_2 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).ofeqA (by ring))
end sm82
section weights
variable {κ : Type} {dep : κ → ℕ}
/-- 逐点定义depAux_2。 -/
def depAux_2 (p : ℕ) (dep : κ → ℕ) : ProjH dep →+ ℤ :=
  Finsupp.weight fun v : inrE dep => (p : ℤ) ^ v.1.2
/-- 用归纳法证明depAux_2恒等式。 -/
theorem depEqSum_3 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : ProjH dep) :
    depAux_2 p dep J = ∑ l, (domDeg p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Nat.cast_add]
  | single v k =>
    rw [depAux_2, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, Finsupp.weight_single]
    · intro l _ hl
      simp [domDeg, Finsupp.weight_single, Ne.symm hl]
    · simp
/-- 改写后证明idlEqP恒等式。 -/
theorem depEq_78 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : ProjH fun _ : κ => m + 1) : idlEqP p 1 J = (depAux_2 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depE, depEqSum_3]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl_2 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]
end weights
section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem mvPolyWittVector_9 {σ : Type} (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : WVD.AnalyticAtH Φ γ m a) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mvPolyIffCoeff]
  intro J
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA; simpa using ha j hj
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem submodAux_315 {m : ℕ} (a : WittVector p S) : WVD.AnalyticAtH (submodAux_137 S) 0 m a := fun j _ => by
  rw [submodIff_22]; left; simp
omit [Fact p.Prime] in
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 {σ : Type} {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvPolyAux_29 Φ w).F x := by
  classical
  rw [mvPolyIffCoeff]
  intro J
  rw [coeff_X]
  split_ifs with hJA
  · subst hJA; rw [h1]; exact Φ.one
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 化简后证明属于mvPolyAux_29。 -/
theorem depMemMvPoly {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (v : inrE dep) :
    (X v : psIdl S dep) ∈ (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  mvPolyMembership_3 v (by simp [depAux_2, Finsupp.weight_single])
omit [Fact p.Prime] in
/-- 由dep推出WVD.AnalyticAtH。 -/
theorem depAevalEq {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (m : ℕ) (l : κ) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ (k • depAux_2 p dep)) (-k) m (aevalId p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : inrE dep) : MvPolynomial (inrE dep) S) else 0) ∈
    (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact depMemMvPoly Φ k ⟨(l, j), h⟩
  · exact zero_mem _
end points
section natCastNonneg_3
variable {ν κ : Type} [Fintype ν] [Fintype κ]
/-- 由线性关系推出和式的上界。 -/
theorem inlBound_8 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith
/-- 由线性关系推出和式的上界。 -/
theorem inlBound_7 {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith
end natCastNonneg_3
section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]
/-- 由eval₂构造wittVector_81。 -/
def wittVector_81 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (psIdl S fun _ : κ => m + 1)) (i : ν) : WittVector p (psIdl S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)
/-- 由多项式不等式推出WVD.AnalyticAtH等条件同时成立。 -/
theorem mvPolyGtWittVector_3 [Fintype ν] [Fintype κ] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (psIdl S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m
        (wittVector_81 m N η i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m
          (wittVector_81 m N η i) := by
  rw [wittVector_81, eval₂_eq]
  constructor
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact depAevalEq Φ (2 * c) m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 Φ _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 hΦ _) ?_
    rw [finsuppEqInl_2]
    have h2 := (inlBound_8 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using depAevalEq (submodAux_137 S) 1 m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 (submodAux_137 S) _ (submodAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 monotoneSubmod _) ?_
    rw [finsuppEqInl_2]
    have h1 := (inlBound_8 (hsupp i d hd)).2
    linarith
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem mvPolyGtWittVector_2 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (psIdl S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (existsCongr : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittVector_81 m N η i - wittVector_81 m N η' i) := by
  rw [wittVector_81, wittVector_81, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WVD.AnalyticAtH.mprA fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalId p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalId p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvAux => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvAux)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WVD.AnalyticAtH.aevalIff
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (psIdl S fun _ : κ => m + 1),
        (∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aevalId p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using depAevalEq (submodAux_137 S) 1 m l
    have hRangeNotMem : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aevalId p _ S) v - Sum.elim η' (aevalId p _ S) v) := by
      rintro (l | l)
      · exact (hd l).ofeqA (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WVD.AnalyticAtH.aevalIff
    refine ((mvPolyWittVector_9 (submodAux_137 S) _ (submodAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow_2 _ _ _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (monotoneMvPoly_2 monotoneSubmod _) ?_
    rw [finsuppEqInl_2]
    have h2 := inlBound_7 (hsupp i d hd') hA
    linarith
end iteration
/-- 用归纳法证明PrimeMvPolyCond。 -/
theorem hsuppWittVector : PrimeMvPolyCond := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittVector_81 m N)^[n + 1] 0 = wittVector_81 m N ((wittVector_81 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m
        ((wittVector_81 m N)^[r] 0 i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m
        ((wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WVD.AnalyticAtH.aevalIff, WVD.AnalyticAtH.aevalIff⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact mvPolyGtWittVector_3 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((wittVector_81 m N)^[r + 1] 0 i - (wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := mvPolyGtWittVector_2 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.ofeqA (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittVector_81 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mvPolyIffCoeff.1 ((good (t * p ^ m) i).2 j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submodIff_22.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ idlEqP p 1 J
      rw [depEq_78, div_le_div_iff_of_pos_right hpmAux]
      have h1 : (p : ℤ) ^ j ≤ depAux_2 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJA)
  · intro J
    refine hΦ ?_ (mvPolyIffCoeff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, depEqSum_3]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittVector_81 m N)^[t * p ^ m] 0)
        (aevalId p (fun _ : κ => m + 1) S)) (N i) = (wittVector_81 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mvPolyIffCoeff.1 ((diff (t * p ^ m) i).exAlgClos j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submodIff_22.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ idlEqP p 1 J
      rw [depEq_78, le_div_iff₀ hpmAux]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ depAux_2 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJA)
end Arithmetic.V.WittTaylorExpansion
end
end
end

/- P.M46618 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求所需的Q存在。 -/
def PrimeWittVectorCond_4 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ smDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ smDep p _ _ 1 k ∧ κ.FpDual 𝓜 l D p n c Q R
end Arithmetic.V.FinitePlaceCoreTheory
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement Height
/-- 改写后证明Function.support。 -/
theorem supportGtLog_6 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])
/-- 整理多项式得幂恒等式。 -/
theorem powEqAdd_2 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F)
    (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    infinitePlaceMult_2 (fun f => x f ^ m * y f ^ k) a b = m * infinitePlaceMult_2 x a b + k * infinitePlaceMult_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) =
      m * Real.log r + k * Real.log t :=
    fun r t hr ht0Aux => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht0Aux), Real.log_pow,
                               Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
        (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (supportGtLog_6 z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F,
          Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
        (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [infinitePlaceMult_2]
  rw [e1, e2]
  ring
/-- 由hfin推出对数的上界。 -/
theorem infinitePlaceLeLogHeight_2 (sizes : NumFieldInfinitePlaceCond_4) {F Φ : Type} [Field F] [NumberField F]
    [Fintype Φ]
    (v : Φ → F) (hvAux : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hlpAux : ∀ r : ℝ, Real.log r ≤ Real.posLog r :=
      fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlpAux _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (supportGtLog_6 v hvAux b) hfin fun w => hlpAux _
end Arithmetic.V.FinitePlaceCoreTheory
end
end
end

/- P.M23085 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss)
namespace FiltrationWeightTheory
section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
end Tower
section Weight
variable (p : ℕ)
/-- 逐点定义depAux_2。 -/
def depAux_2 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : ℤ :=
  Finsupp.weight (fun v : inrE dep => (p : ℤ) ^ v.1.2) a
/-- 由map_add推出和式恒等式。 -/
theorem depEq_37 {ι : Type} {dep : ι → ℕ} (a b : ProjH dep) :
    depAux_2 p (a + b) = depAux_2 p a + depAux_2 p b := map_add _ _ _
/-- 由map_zero推出depAux_2为零。 -/
theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depAux_2 p (0 : ProjH dep) = 0 := map_zero _
variable [Fact p.Prime]
/-- 清分母后证明幂恒等式。 -/
theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ n = p * (depAux_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, natBd]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 由整数约束推出idlEqP的上界。 -/
theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) (k : ℝ) :
    idlEqP p 1 a ≤ k ↔ (depAux_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depAux_2 p a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩
/-- 改写后证明属于smDep。 -/
theorem depMemSubmodDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : psIdl K dep) ∈ smDep p dep K 1 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight
section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)
/-- 逐点定义addSubgroupAux_28。 -/
def addSubgroupAux_28 (x : ℤ) : AddSubgroup (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) :=
  { carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ smDep p _ K 1 (N * idlEqP p 1 J) ∧
      (x < depAux_2 p a → (G.coeff J).coeff a = 0)}
    zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  , add_mem' := fun {G H} hG hH J a => by
      refine ⟨?_, fun h => ?_⟩
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
    neg_mem' := fun {G} hG J a => by
      refine ⟨?_, fun h => ?_⟩
      · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
      · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero] }
variable {p n N}
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem addSubgroupMembership_9 {h : psIdl K fun _ : Φ => n} (hh : h ∈ smDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · rw [coeff_C]
    split_ifs with ha
    · subst hJA ha
      refine ⟨by simpa [idlEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem mvPolyMemAddSubgroup {P : psIdl (psIdl K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) :
    (MvPolynomial.map C P : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem addSubgroupMembership_5 (v : inrE fun _ : ι => n) :
    (C (X v) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [idlEqP] using depMemSubmodDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depAux_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
variable (p n N) in
/-- 逐点定义addSubgroupLeRfl。 -/
def addSubgroupLeRfl : WVD.MulSubgroups (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupAux_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmodDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJA := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJA] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depEq_37] at h
      rcases lt_or_ge x (depAux_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]
/-- 由hxy推出Monotone。 -/
theorem monotoneAux_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩
/-- 改写后证明属于addSubgroupLeRfl。 -/
theorem algebraMapMembership_8 (c : K) :
    algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmodDep_3 p c) le_rfl
/-- 用归纳法证明属于Ψ.F。 -/
theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WVD.MulSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
  (κ : FrameTopSideSideData Φ B s) (n : ℕ)
end Universal
section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
end Clear
end FiltrationWeightTheory
end Arithmetic.V.WittTaylorExpansion
end
end
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
namespace ModelIdealCond_3
open FiltrationWeightTheory
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 逐点验证IsPointAux。 -/
theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, derivationAux_2 (fun g => f (c g)) (fun i => f (T i)) P = f (derivationAux_2 c T P) := fun P => by
    rw [derivationAux_2, derivationAux_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalDerivation (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalDerivation c T Θ a) :=
      fun a => by
    rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩
/-- 改写后证明AevalCond_2。 -/
theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCond_2 I c) : AevalCond_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Main
section Trunc
variable (p : ℕ) [Fact p.Prime]
/-- 改写后证明ev恒等式。 -/
theorem depEqMvPoly {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : psIdl K dep) :
    ev K dep (aevalId p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalId p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q
/-- 由sfE推出ev恒等式。 -/
theorem depEq_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S)
    (Q : psIdl K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (sfE (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm
variable (S : Type) [CommRing S] (s n t : ℕ)
/-- 逐点定义idealAux_13。 -/
def idealAux_13 : Ideal (psIdl S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ idlEqP p 1 J})
/-- 逐点定义IdealCarrier。 -/
abbrev IdealCarrier : Type := psIdl S (fun _ : Fin s => n) ⧸ idealAux_13 p S s n t
/-- 由Pt.map构造idealCarrier。 -/
def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalId p _ S)
/-- 由WittVector.map构造wittVectorIdealCarrier。 -/
def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) :=
  WittVector.map (algebraMap S _)
variable {p S s n t}
/-- 改写后证明ev恒等式。 -/
theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : psIdl K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPoly p]
  exact (sfE (Ideal.Quotient.mkₐ K (idealAux_13 p S s n t)) (aevalId p _ S) Q).symm
/-- 由定义得Ideal.Quotient.mk恒等式。 -/
theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealAux_13 p S s n t) (C x) =
    algebraMap S (IdealCarrier p S s n t) x := rfl
/-- 用反证法证明系数恒等式。 -/
theorem coeffEq_18 {P P' : psIdl S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealAux_13 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjH fun _ : Fin s => n}
    (hJA : idlEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealAux_13, mem_ideal_span_monomial_image] at h
  by_contra hNeA
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeA)
  have : idlEqP p 1 J' ≤ idlEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ idlEqP p 1 J' := hJ'
  linarith
end Trunc
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)
/-- 逐点定义wittVectorEval_2。 -/
def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : inrE (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)
end Main
end ModelIdealCond_3
end Arithmetic.V.WittTaylorExpansion
end
end
end

/- P.M78840 -/
/- 估计本原元与范数形式所需的参数。 -/
section
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.Affine
open APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}
variable (p K s n) in
/-- 逐点定义elimAevalEq。 -/
def elimAevalEq : Pt p (Option (Fin s)) (MatCoeffCarrier K n (Fin s)) := fun o => o.elim 1 (aevalId p _ K)
variable (K s n) in
/-- 逐点定义该量。 -/
abbrev ArithTaylorExpansionCarrier : Type := psIdl (MatCoeffCarrier K n (Fin s)) fun _ : Option (Fin s) => n
variable (p K s n) in
/-- 逐点定义depAux_76。 -/
abbrev depAux_76 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) := WVD.mvP14 _ fun v => -ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v
variable (p K s n) in
/-- 按条件分段定义mvPolyDep_3。 -/
abbrev mvPolyDep_3 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) :=
  ToAlgHomApplyCoeToAlgHomTheory.mvPolyAux_29 K (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) fun v : inrE (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v
variable (K s) in
/-- 逐点定义pNeTotalDegree。 -/
def pNeTotalDegree : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X
/-- 化简后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_90 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v => -ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v) a = -Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) a := by
  have h := finsuppEq_19 (-1) (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) a
  simp only [neg_one_mul] at h
  exact h
/-- 由线性关系推出属于depAux_76。 -/
theorem fMemDep_2 (f : ArithTaylorExpansionCarrier K s n) : f ∈ (depAux_76 p K s n).F 0 := by
  refine WVD.mvPIffSupp.2 fun a _ => ?_
  rw [finsuppEq_90]
  linarith [finsuppNonneg (p := p) a]
/-- 由线性关系推出Finsupp.weight的上界。 -/
theorem finsuppBound_13 {f : ArithTaylorExpansionCarrier K s n} {x : ℤ} (hf : f ∈ (depAux_76 p K s n).F x)
    {a : ProjH fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤
        Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) a := by
  have h1 := WVD.mvPIffSupp.1 hf a ha
  rw [finsuppEq_90] at h1
  linarith
/-- 改写后证明属于depAux_76。 -/
theorem algebraMapMemDep_3 (c : K) :
    algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (depAux_76 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WVD.mvPMem _ _
/-- 改写后证明属于mvPolyDep_3。 -/
theorem algebraMapMembership_26 (c : K) : algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (mvPolyDep_3 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact ToAlgHomApplyCoeToAlgHomTheory.mvPolyMembership_4 (WVD.mvPMem _ _)
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depGt_6 (o : Option (Fin s)) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) (-1) m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WVD.mvPMem2 _ v
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_5 (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) none) :=
  univGt _ none m fun v hvAux => by
    have h := ToAlgHomApplyCoeToAlgHomTheory.mvPolyMembership_3 (K := K) (wz := ToAlgHomApplyCoeToAlgHomTheory.depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v) v
    simp only [hvAux, if_true] at h
    rw [zero_mul]
    exact h
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_8 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvAux => by
    have h := ToAlgHomApplyCoeToAlgHomTheory.mvPolyMembership_3 (K := K) (wz := ToAlgHomApplyCoeToAlgHomTheory.depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v) v
    simp only [hvAux, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depWittVector_4 (w : WittVector p (MatCoeffCarrier K n (Fin s))) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) 0 m (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem wittVectorGt_9 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m
      (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n)
          (aevalId p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine ToAlgHomApplyCoeToAlgHomTheory.mvPolyMembership_4 ?_
  by_cases hj : j < n
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact WVD.mvPMem2 (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) _
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
set_option maxHeartbeats 1200000 in
/-- 改写后证明属于smDep。 -/
theorem submodDepMembership_5 (hn : 0 < n) {A : MatCoeffCarrier K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ smDep p _ K 1 c) :
    ev K _ (elimAevalEq p K s n) A ∈ smDep p _ K 1 c := by
  refine fMemSubmodDep hn ?_ le_rfl
  unfold ev
  refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun a => ?_) (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) _ _ A (fun v _ => ?_)
    fun a ha => finsuppLePow hn (depIffSupp.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (MatCoeffCarrier K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WVD.monotoneMvP _ (by simp [ToAlgHomApplyCoeToAlgHomTheory.depAux_2]) (WVD.mvP14 K (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aevalId p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
      rw [hc]
      exact WVD.mvPMem2 (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) _
/-- 改写后证明ev恒等式。 -/
theorem grpOverEq_9 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (elimAevalEq p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (pNeTotalDegree K s f) := by
  have h : (ev K _ (elimAevalEq p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (pNeTotalDegree K s) := by
    refine algHom_ext fun o => ?_
    have hvAux : (aevalId p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (FinsuppWt.numEqOne (fun _ => hn) o) := by
      rw [← FinsuppWt.aevalIdEqZero (p := p) (A := K) (FinsuppWt.numEqOne (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvAux, depEqCoeff]
    cases o with
    | none => simp [FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree]
    | some l => simp [FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree, grpOver]
  exact DFunLike.congr_fun h f
/-- 改写后证明pNeTotalDegree恒等式。 -/
theorem polynomialEq_90 (f : MvPolynomial (Option (Fin s)) K) :
    pNeTotalDegree K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : pNeTotalDegree K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K)
      (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [pNeTotalDegree, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl
/-- 改写后证明系数恒等式。 -/
theorem coeffEqOptionEquivLeft_2 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (pNeTotalDegree K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support,
        f.coeff (m.optionElim i) := by
  rw [polynomialEq_90, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_48 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]
/-- 用反证法证明pNeTotalDegree非零。 -/
theorem aevalNeZero_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ)
    (h0 : f ≠ 0) :
    pNeTotalDegree K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (pNeTotalDegree K s f).coeff a.some = 0 := by simp [hz]
  rw [coeffEqOptionEquivLeft_2] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNeA
    have h1 := hf hNeA
    have h2 := hf ha
    rw [← hae, finsuppEq_48] at h2
    rw [finsuppEq_48] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp
/-- 由整数约束推出pNeTotalDegree的上界。 -/
theorem totalDegreeBound_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) :
    (pNeTotalDegree K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeffEqOptionEquivLeft_2] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [finsuppEq_48] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega
/-- 用反证法证明所需的t存在。 -/
theorem finsuppBound_4 {k N : ℕ} (hN : 0 < N) {Q : MatCoeffCarrier K n (Fin s)}
    {Qs : MatCoeffCarrier K n (Option (Fin s))}
    (hclAux : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjH fun _ : Option (Fin s) => n) (hI : Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) I < N) :
    ∃ (t : Finset (ProjH fun _ : Fin s => n)) (c : (ProjH fun _ : Fin s => n) → MatCoeffCarrier K n (Fin s)),
      ev K _ (elimAevalEq p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) J ≤ Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) I ∧
        c J ∈ (WVD.mvP14 K (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p)).F (Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), e = aevalId p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), z = Pt.map C (aevalId p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ArithTaylorExpansionCarrier K s n), u = ∑ i ∈ Finset.range (M + 1),
      (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ArithTaylorExpansionCarrier K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), y = fun j => (z j + e (some j)) * u :=
      ⟨_, rfl⟩
  obtain ⟨pt, hptAux⟩ : ∃ pt : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), pt = fun o => o.elim 1 y * x :=
      ⟨_, rfl⟩
  have m1 : Monotone (depAux_76 p K s n).F := WVD.monotoneMvP _
  have he1 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact depGt_6 o _
  have hz0Aux : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact depWittVector_4 _ _
  have hSubEqBy_2 : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact aevalEqGt_5 _
  have hSubEq_4 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact aevalEqGt_8 j _
  have hzJ : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact wittVectorGt_9 j _
  have hu1 : WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WVD.AnalyticAtH.mprA fun i _ => WVD.AnalyticAtH.mono m1 ((he1 none).exAlgClos.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) u := by
    have h := (WVD.AnalyticAtH.ackMem (Φ := depAux_76 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (ArithTaylorExpansionCarrier K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WVD.AnalyticAtH.mprA fun i _ => (hSubEqBy_2.exAlgClos.pow i).ofeqA (mul_zero _)
  have hxJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WVD.AnalyticAtH.ackMem (Φ := mvPolyDep_3 p K s n) (m := n - 1)).add hSubEqBy_2
  have hOneBd22 : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Aux j).mul hu1).ofeqA (by norm_num)).add (((he1 (some j)).mul hu0).ofeqA (by norm_num))
  have hSubEq_10 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hSubEq_4 j)).mul huJ).ofeqA (add_zero _)).add (hzJ j).exAlgClos
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), d =
      Pt.map C (elimAevalEq p K s n) + e - pt :=
    ⟨_, rfl⟩
  have isIntegralAux_188 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptAux, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map,
            elimAevalEq, map_one]
        ring
      rw [h0]
      exact WVD.AnalyticAtH.aevalIff
    | some j =>
      have hzjImpl : Pt.map C (elimAevalEq p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptAux, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzjImpl, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Aux j).add ((he1 (some j)).mono m1 (by norm_num))).mul
          ((he1 none).exAlgClos.pow (M + 1))).ofeqA
        (by push_cast; ring)
  have h1 : ev K _ (elimAevalEq p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (elimAevalEq p K s n) + e := by rw [hd]; abel
    rw [hs, he, dep17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (isRelBind p _ K Qs).support ⊆ insert 0 (isRelBind p _ K Qs).support := Finset.subset_insert _ _
    have h10Aux : ev K _ d (monomial (0 : ProjH fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [eval10 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _),
        MvPolynomial.coeff_add, depEqOne,
      Module.End.one_apply, h10Aux, mul_one]
    have hmem : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (depAux_76 p K s n).F
            (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJA => ?_
      have hm := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 isIntegralAux_188 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := oneLeFinsupp (p := p) (Finset.ne_of_mem_erase hJA)
        nlinarith
      have h := (depAux_76 p K s n).mul (fMemDep_2 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0Aux : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNeA
      have := finsuppBound_13 hmem (mem_support_iff.2 hNeA)
      push_cast at this hI
      omega
    rw [hz0Aux, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (isRelBind p _ K Q).support,
      C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [eval10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, depEq_5, depEqQ]
  refine ⟨(isRelBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptAux, hclAux, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hLogLeAbcStatement : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvPolyDep_3 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvPolyDep_3 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WVD.MulSubgroups.pow _ (WVD.MulSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hELeJ := depMemFinsupp (mvPolyDep_3 p K s n) ToAlgHomApplyCoeToAlgHomTheory.monotoneMvPoly_2 algebraMapMembership_26 hSubEq_10 J
    have dependsOnAux_18 := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 hOneBd22 J
    have hprodJ := (mvPolyDep_3 p K s n).mul hLogLeAbcStatement hELeJ
    have hDepEq_11 := (depAux_76 p K s n).mul
        (fMemDep_2 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) dependsOnAux_18
    refine ⟨?_, ?_⟩
    · have := finsuppBound_13 hDepEq_11 (mem_support_iff.2 hc)
      linarith
    · have hc' := hprodJ I
      refine WVD.monotoneMvP _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : inrE (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else ToAlgHomApplyCoeToAlgHomTheory.depAux_2 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [ToAlgHomApplyCoeToAlgHomTheory.depAux_2, nsmul_eq_mul] <;> positivity
      linarith
end affine
end Arithmetic.V.WittTaylorExpansion.Affine
namespace Arithmetic.V.WittTaylorExpansion
open APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
end Arithmetic.V.WittTaylorExpansion
end
end
end

/- P.M36356 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open Module AbcStatement Filter
/-- 按条件分段定义mvPIffEval。 -/
def mvPIffEval {𝒮 : UFZero} (X : FldZeroZero 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.CharZero4 i w f then 𝒮.𝔸.val i (m f a) else 0
/-- 逐点定义surjIffVal。 -/
def surjIffVal (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end
end

/- P.M18719 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module MvPolynomial Filter Height Real
open Arithmetic.V (PtA)
open Arithmetic.V.RationalAbc (UltrafilterNumFieldFieldCharData elimPadicNorm UltrafilterNumFieldCond)
/-- 取PlaceA为Option Nat.Primes。 -/
abbrev PlaceA : Type := Option Nat.Primes
/-- 汇集U、J等数据。 -/
structure UFRep : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumFieldFieldCharData U J fun _ => ℚ
/-- 要求属于给定集合。 -/
def UFRep.SubalgebraCond (𝒮 : UFRep) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i
/-- 以求和定义supportEq_2。 -/
def UFRep.supportEq_2 (𝒮 : UFRep) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : PlaceA) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (elimPadicNorm w (𝒮.𝔸.val i (g a)))
/-- 汇集M、q等数据。 -/
structure CoordinateSystem extends UFRep where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  midNumbers : ∀ j x, toUFRep.SubalgebraCond (P (j + 1)) x → toUFRep.SubalgebraCond (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toUFRep.SubalgebraCond (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  genAux : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  generates : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)
namespace CoordinateSystem
variable (𝒯 : CoordinateSystem)
end CoordinateSystem
end Arithmetic.AdditivePointCond_2
end
end
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}
/-- 逐点定义size。 -/
def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a
/-- 汇集A、y等数据。 -/
structure ProjVarsCond2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  matNeZero3 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite
namespace ProjVarsCond2
variable (g : ProjVarsCond2 K n)
end ProjVarsCond2
end Arithmetic.AdditivePointCond_2
end
end
end

/- P.M59597 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}
namespace ProjVarsCond2
variable (g : ProjVarsCond2 K n)
/-- 以求和定义height。 -/
def height (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end ProjVarsCond2
end Arithmetic.AdditivePointCond_2
end
end
end

/- P.M05325 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.MvPDen
open IsWeightedHomogLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valAuxL
/-- 要求rangeNonunits等条件同时成立。 -/
def ExplicitInequalities : Prop := ∀ rangeNonunits 𝒟 e B C, MvPolyCardCond_21 rangeNonunits 𝒟 e B C →
  NumFieldMvPolyCond_20 rangeNonunits 𝒟 (val5 e) (lift e B) (lift e C) ∧
      NumFieldMvPolyCond_18 rangeNonunits 𝒟 (val5 e) (lift e B) (lift e C)
end Arithmetic.MvPDen
end
end
