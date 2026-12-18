import Conjectures.Goldbach.AlreadFieldsFixed.PolynomialSizeBounds
import Conjectures.Goldbach.AlreadFieldsFixed.WittCoefficientsAndRelativeBounds
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 对系数子模引入乘法滤过，验证维特坐标求值保持给定的界。 -/

/- P.M23488 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain
/-- 取PrA为HeightOneSpectrum (𝓞 L)。 -/
abbrev PrA (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
/-- 由WithZero.log构造valIdL。 -/
def valIdL (w : PrA L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
/-- 要求q.Prime等条件同时成立。 -/
def Over (w : PrA L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
/-- 由比值定义pMemIdeal。 -/
def pMemIdeal (w : PrA L) (q : ℕ) (y : L) : ℝ := (valIdL w y : ℝ) / (valIdL w (q : L) : ℝ)
/-- 要求赋值小于一。 -/
def ValCond_2 (w : PrA L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
/-- 要求两项恒等式。 -/
def ValSubringIdealCond (w : PrA L) (y : L) : Prop := ∀ g, ValCond_2 w g → g y = y
end
/-- 逐点定义polynomialAlgNumbers。 -/
def polynomialAlgNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
/-- 由a.eval₂构造sub4。 -/
def sub4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgNumbers c x) Θ
/-- 要求系数恒等式。 -/
def rowAux {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
/-- 要求所需的H存在。 -/
def ValSMon {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroH κ m J H ∧ aeval t H = 0
/-- 汇集D、W等数据。 -/
structure AlgA (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polyMvP : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzA : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgA
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
/-- 要求IsUnit等条件同时成立。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgNumbers c x 𝒜.D) →
    sub4 c x Θ 𝒜.W = 0 →
  IsUnit (sub4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.idealMvPolynomial f i) = 0
/-- 要求ev恒等式。 -/
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgNumbers c x 𝒜.D).coeff 0) → rowAux n (sub4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgNumbers c x 𝒜.D).coeff 0 * Y i = (sub4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowAux n (polynomialAlgNumbers c x 𝒜.D * Z i) (sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.zzA f i))) →
    (polynomialAlgNumbers c x 𝒜.D).coeff 0 * β = (sub4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end AlgA
/-- 汇集dl、W等数据。 -/
structure BinGauss (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace BinGauss
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (c : γ → ℤ)
/-- 逐点定义arg。 -/
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
/-- 要求IsUnit等条件同时成立。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (polynomialAlgNumbers c T 𝓜.dl) →
  sub4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgNumbers c T 𝓜.dl * v f = sub4 c T Θ (𝓜.el f)) →
  IsUnit (sub4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ sub4 c T (sub4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
/-- 逐点定义val。 -/
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  sub4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
/-- 按条件分段定义inlEqOne。 -/
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrA L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end BinGauss
end Arithmetic.submoduleMatrix.Core
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明null的上界。 -/
theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤
      smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))
end Arithmetic.submoduleMatrix.Core
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.RationalPointAux
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
/-- 逐点定义MatCoeffCarrier。 -/
abbrev MatCoeffCarrier (ι : Type) : Type := psIdl K fun _ : ι => n
/-- 由eval₂Hom构造mvPolyWittVector。 -/
def mvPolyWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
/-- 逐点定义pull。 -/
def pull {σ ι : Type} (e : σ → ι) : MatCoeffCarrier K n σ →ₐ[K] MatCoeffCarrier K n ι := ev K _ fun s => aevalId p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 逐点定义rel。 -/
def rel : Pt p β (MatCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den * aevalId p _ K (.inr l) - mvPolyWittVector p K
      (fun a => aevalId p _ K (.inl a)) (num l)
/-- 逐点定义aevalEqInl。 -/
def aevalEqInl : MatCoeffCarrier K n (α ⊕ β) := (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
/-- 要求ev为零。 -/
def EvalCond (A : MatCoeffCarrier K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolyWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
/-- 逐点定义maxIdealId。 -/
def maxIdealId {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap
/-- 要求所需的T存在。 -/
def CharZeroIsAlgClosedCond_16 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalEqInl p K n (β := β) den ≠ 0 → ∃ T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        aevalEqInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
      T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
      aevalEqInl p K n den ^ (n * (b - t)) * T A ∈ maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1
          (b + n * c * b : ℕ)
/-- 要求属于maxIdealId。 -/
def MvPolyWittVectorCond : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjH fun _ : ι => n) (A : MatCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maxIdealId p K n t k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 b →
  D p K I A ∈ maxIdealId p K n (t - idlEqP p 1 I) k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1
      (b + c * k)
/-- 要求属于Submodule.span。 -/
def MvPolyWittVectorCond_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : MatCoeffCarrier K n ι)
  (I : ProjH fun _ : ι => n), 0 < n → F.totalDegree ≤ c → idlEqP p 1 I < e →
  let g := (mvPolyWittVector p K (aevalId p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
      smDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ smDep p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p _ K 1 (b + c * e)
/-- 要求smDep等条件同时成立。 -/
def InjectiveSubmodDepCond : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ smDep p _ K (τ ∘ e) γ → pull p K n e A ∈ smDep p _ K τ γ) ∧
  (∀ I, ∃ I', idlEqP p 1 I' = idlEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ)) (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (sm15 p K n k r).map (pull p K n e).toLinearMap ≤ sm15 p K n k r'
/-- 要求所需的R'存在。 -/
def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k →
  ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 逐点定义aevalEqInl_2。 -/
def aevalEqInl_2 (a : α) : MatCoeffCarrier K n (α ⊕ β) := (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end
/-- 要求Fintype等条件同时成立。 -/
def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCond_16 p K n den num) ∧ MvPolyWittVectorCond p K n ∧ MvPolyWittVectorCond_2 p K n ∧ InjectiveSubmodDepCond p K n ∧ AvoidsCenters p K n
end Arithmetic.submoduleMatrix.RationalPointAux
end
end
end

/- P.M96506 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.HomMonomMapFinsuppProdTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 改写后证明两项为零。 -/
theorem aEqZero_6 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h
/-- 改写后证明idlEqP为零。 -/
theorem depEqZero_4 (ω : ι → ℝ) : idlEqP p ω (0 : ProjH dep) = 0 := by
  rw [idlEqP, map_zero]
/-- 改写后证明和式恒等式。 -/
theorem addEq_99 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b := by
  rw [idlEqP, idlEqP, idlEqP, map_add]
/-- 改写后证明idlEqP恒等式。 -/
theorem finsuppEqDep (v : inrE dep) : idlEqP p 1 (Finsupp.single v 1) = natBd p v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp
variable [Fact p.Prime]
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmodDep_15 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : psIdl K dep) ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 改写后证明属于smDep。 -/
theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  rw [← C_1]; exact depMembership_5 1 hγ
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmodDep_6 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : psIdl K dep) ∈ smDep3 p dep K ω γ := by
  rw [← C_1]; exact depMemSubmodDep_15 1 hγ
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : natBd p v ≤ γ) :
    (X v : psIdl K dep) ∈ smDep p dep K 1 γ :=
  depIffSupp.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmodDep_14 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : γ ≤ natBd p v) :
    (X v : psIdl K dep) ∈ smDep3 p dep K 1 γ :=
  depIffSupp3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 由hQ推出smDep的上界。 -/
theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由hQ推出smDep3的上界。 -/
theorem submodDepBound_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : smDep3 p dep K ω γ ≤ smDep3 p dep K ω γ' :=
  fun _ hQ => depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
end degrees
section natCastNonneg_2
variable {S σ : Type} [CommRing S]
/-- 用归纳法证明属于Φ.F。 -/
theorem powMemMul_7 (Φ : WVD.MulSubgroups S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring
/-- 用归纳法证明属于Φ.F。 -/
theorem prodMemSum_2 (Φ : WVD.MulSubgroups S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact Φ.mul (powMemMul_7 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow {Φ : WVD.MulSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WVD.AnalyticAtH Φ γ m (z v)) :
    WVD.AnalyticAtH Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Φ 0 m (1 : WittVector p S))
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).ofeqA (by push_cast; ring)
end natCastNonneg_2
section mvPolyAux_64
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
/-- 由carrier构造addSubgroupDep。 -/
def addSubgroupDep (M : ℝ → Submodule K A) : AddSubgroup (psIdl A dep) :=
  { carrier := {P | ∀ J, P.coeff J ∈ M (idlEqP p 1 J)}
  , add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
    zero_mem' J := by simp
    neg_mem' {a} ha J := by simpa using neg_mem (ha J) }
variable {p}
/-- 由定义得属于addSubgroupDep。 -/
theorem coeffIff_14 {M : ℝ → Submodule K A} {P : psIdl A dep} :
    P ∈ addSubgroupDep p M ↔ ∀ J, P.coeff J ∈ M (idlEqP p 1 J) := Iff.rfl
variable (p dep)
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WVD.MulSubgroups (psIdl A dep) where
  F γ := addSubgroupDep p (M γ)
  one := coeffIff_14.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero_4]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeffIff_14.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJA : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 J := by
      rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeffIff_14.1 ha x.1) (coeffIff_14.1 hb x.2))
    rwa [hJA] at this
end mvPolyAux_64
section outPr
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}
variable (p n) in
/-- 用幂运算定义该量。 -/
def arithmeticSubmodMatrix_31 : ℝ := (p : ℝ) / (p : ℝ) ^ n
/-- 由positivity推出该量非负。 -/
theorem valueNonneg_115 : 0 ≤ arithmeticSubmodMatrix_31 p n := by
  unfold arithmeticSubmodMatrix_31; positivity
/-- 整理多项式得natBd恒等式。 -/
theorem inrEq_5 (v : inrE fun _ : ι => n) : natBd p v = (p : ℝ) ^ v.1.2 * arithmeticSubmodMatrix_31 p n := by
  simp only [natBd, arithmeticSubmodMatrix_31]; ring
variable (p K n ι) in
/-- 按条件分段定义submodAux_293。 -/
def submodAux_293 (γ : ℤ) (s : ℝ) : Submodule K (MatCoeffCarrier K n ι) := if (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s then ⊤ else ⊥
/-- 化简后证明属于submodAux_293。 -/
theorem xMemSubmod_3 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (h : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s) :
    x ∈ submodAux_293 p K n ι γ s := by
  simp [submodAux_293, h]
/-- 化简后证明两项为零。 -/
theorem xEqZero_21 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (hx : x ∈ submodAux_293 p K n ι γ s)
    (h : ¬ (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s) : x = 0 := by
  simpa [submodAux_293, h] using hx
variable (p K n ι) in
/-- 逐点定义mvPolySubmod_2。 -/
def mvPolySubmod_2 : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (submodAux_293 p K n ι) (xMemSubmod_3 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s
    · by_cases h2 : (δ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * arithmeticSubmodMatrix_31 p n ≤ s + t := by linarith
        simp [submodAux_293, h1, h2, h3]
      · simp [submodAux_293, h2]
    · simp [submodAux_293, h1]
/-- 由定义得属于mvPolySubmod_2。 -/
theorem coeffIff_7 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmod_2 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submodAux_293 p K n ι γ (idlEqP p 1 J) := Iff.rfl
variable [Fact p.Prime]
variable (p K n ι) in
/-- 逐点定义mvPolySubmodDep。 -/
def mvPolySubmodDep : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => smDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmodMatrix_31 p n - s))
      (depMembership_2 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n - (s + t) =
          (γ * arithmeticSubmodMatrix_31 p n - s) + (δ * arithmeticSubmodMatrix_31 p n - t) := by
        push_cast; ring
      show x * y ∈ smDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n - (s + t))
      rw [e]; exact mulDep hx hy
/-- 由定义得属于mvPolySubmodDep。 -/
theorem coeffIff_8 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmodDep p K n ι).F γ ↔ ∀ J, P.coeff J ∈ smDep p (fun _ : ι => n) K 1
        (γ * arithmeticSubmodMatrix_31 p n - idlEqP p 1 J) := Iff.rfl
/-- 由多项式不等式推出Monotone。 -/
theorem monotoneAux_25 : Monotone (mvPolySubmodDep p K n ι).F := fun γ δ h _ hP => coeffIff_8.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine depBound ?_ (coeffIff_8.1 hP J)
  nlinarith [valueNonneg_115 (p := p) (n := n)]
variable (K) in
/-- 逐点定义submodAux_285。 -/
def submodAux_285 (r : Pt p κ (MatCoeffCarrier K n ι)) (lo hi e : ℝ) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    smDep p (fun _ : ι => n) K 1 e
variable {r : Pt p κ (MatCoeffCarrier K n ι)}
/-- 改写后证明乘积的上界。 -/
theorem submodBound_35 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submodAux_285 K r lo₁ hi₁ e₁ * submodAux_285 K r lo₂ hi₂ e₂ ≤ submodAux_285 K r lo hi e := by
  subst hl hh he
  unfold submodAux_285
  rw [mul_mul_mul_comm]
  have h1 : (smDep3 p (fun _ : κ => n) K 1 lo₁ ⊓ smDep p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (smDep3 p (fun _ : κ => n) K 1 lo₂ ⊓ smDep p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (smDep3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ smDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mulDep4 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mulDep (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : smDep p (fun _ : ι => n) K 1 e₁ * smDep p (fun _ : ι => n) K 1 e₂ ≤
      smDep p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mulDep ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)
/-- 由2推出submodAux_285的上界。 -/
theorem submodBound_29 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submodAux_285 K r lo hi e ≤ submodAux_285 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (submodDepBound_3 hl) (depBound hh)) hx) (depBound he hy)
/-- 改写后证明属于submodAux_285。 -/
theorem mulMemSubmod_5 {lo hi e e' : ℝ} {x y : MatCoeffCarrier K n ι} (hx : x ∈ submodAux_285 K r lo hi e)
    (hy : y ∈ smDep p (fun _ : ι => n) K 1 e') : x * y ∈ submodAux_285 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold submodAux_285 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mulDep ha hb :
      smDep p (fun _ : ι => n) K 1 e * smDep p (fun _ : ι => n) K 1 e' ≤
              smDep p (fun _ : ι => n) K 1 (e + e')) hw)) h
/-- 改写后证明属于submodAux_285。 -/
theorem xMemSubmod_7 {lo hi e : ℝ} {x : MatCoeffCarrier K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ smDep p (fun _ : ι => n) K 1 e) : x ∈ submodAux_285 K r lo hi e := by
  have h1 : (1 : MatCoeffCarrier K n ι) ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨depMemSubmodDep_6 hl, depMembership_2 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h
variable (K r) in
/-- 逐点定义mvPolySubmod_5。 -/
def mvPolySubmod_5 (c : ℝ) : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => submodAux_285 K r (γ * arithmeticSubmodMatrix_31 p n - s) (γ * arithmeticSubmodMatrix_31 p n)
      (c * (γ * arithmeticSubmodMatrix_31 p n) - s))
    (xMemSubmod_7 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      submodBound_35 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
/-- 由定义得属于mvPolySubmod_5。 -/
theorem coeffIff_9 {c : ℝ} {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmod_5 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submodAux_285 K r (γ * arithmeticSubmodMatrix_31 p n - idlEqP p 1 J) (γ * arithmeticSubmodMatrix_31 p n)
          (c * (γ * arithmeticSubmodMatrix_31 p n) - idlEqP p 1 J) := Iff.rfl
/-- 分情形证明属于mvPolySubmod_5。 -/
theorem pMembership_5 {c : ℝ} {γ δ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n}
    (hI : P ∈ (mvPolySubmod_2 p K n ι).F γ)
    (hT : P ∈ (mvPolySubmodDep p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (mvPolySubmod_5 K r c).F γ :=
  coeffIff_9.2 fun J => by
    by_cases h : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ idlEqP p 1 J
    · refine xMemSubmod_7 (by linarith) (mul_nonneg (by exact_mod_cast hγ) valueNonneg_115) ?_
      have := coeffIff_8.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [xEqZero_21 (coeffIff_7.1 hI J) h]; exact zero_mem _
end outPr
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqSubfield {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K x P) = mvPolyWittVector p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (mvPolyWittVector p K x) =
      mvPolyWittVector p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [mvPolyWittVector, WittVector.map_coeff, hφ]
    · simp [mvPolyWittVector]
  exact RingHom.congr_fun e P
/-- 化简后证明系数恒等式。 -/
theorem coeffEq_97 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (mvPolyWittVector p K x P).coeff j = (mvPolyWittVector p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (mvPolyWittVector p K x) =
      (WittVector.truncate N).comp (mvPolyWittVector p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [mvPolyWittVector]) fun i => by simpa [mvPolyWittVector] using h i
  exact DepVec.wittIffCoeff.1 (RingHom.congr_fun e P) j hj
variable (p K n ι) in
/-- 逐点定义aevalEq_180。 -/
def aevalEq_180 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (aevalId p (fun _ : ι => n) K)
variable (p K n ι) in
/-- 逐点定义mvPolyElimInr_5。 -/
def mvPolyElimInr_5 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  aevalEq_180 p K n ι + aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι)
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqCoeff_4 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P).coeff j := by
  have h1 : isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (mvPolyElimInr_5 p K n ι) :
          MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
        (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, wittVectorEqSubfield _ (fun a => by simp)]
  exact coeffEq_97 (fun l => wittVecE2 (mvPolyElimInr_5 p K n ι) l) P hj
/-- 由symm推出mvPolyWittVector恒等式。 -/
theorem aevalEqEqWittVector_2 (P : MvPolynomial ι (WittVector p K)) :
    mvPolyWittVector p K (aevalEq_180 p K n ι) P =
      WittVector.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
          (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P) :=
  (wittVectorEqSubfield _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem coeffIffDegreeNonneg {m : ℕ} (a : WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 0 m a := fun j _ => coeffIff_7.2 fun J => xMemSubmod_3 (by
  have := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)
omit [Fact p.Prime] in
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_4 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_7.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine xMemSubmod_3 ?_
    rw [← h, finsuppEqDep, inrEq_5]
    simp [DepVec.elimInrDep4]
  · exact zero_mem _
/-- 改写后证明属于mvPolySubmodDep。 -/
theorem algebraMapMembership_17 (a : K) :
    algebraMap K (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) a ∈ (mvPolySubmodDep p K n ι).F 0 := coeffIff_8.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, depEqZero_4, MvPolynomial.algebraMap_eq]; exact depMembership_5 a (by simp)
  · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEq_247 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (aevalEq_180 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeffIff_8.2 fun J => ?_
    classical
    simp only [aevalEq_180, Pt.map, WittVector.map_coeff,
        DepVec.aevalIdL (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero]
      refine depMembership_6 _ (le_of_eq ?_)
      rw [inrEq_5]; simp [DepVec.elimInrDep4]
    · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_3 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_8.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, finsuppEqDep, inrEq_5]
    exact depMembership_2 (by simp [DepVec.elimInrDep4])
  · exact zero_mem _
/-- 由aevalEq_247推出WVD.AnalyticAtH。 -/
theorem aevalEq_427 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (mvPolyElimInr_5 p K n ι l) :=
  (aevalEq_247 hm l).add (aevalEqGt_3 hm l)
/-- 由线性关系推出WVD.AnalyticAtH。 -/
theorem asSumMapSum {m : ℕ} {z : ι → WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)}
    (hz : ∀ l, WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) c m (mvPolyWittVector p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [mvPolyWittVector, eval₂Hom_monomial]
  have h1 : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WVD.AnalyticAtH.coeffEqSupp (fun w => algebraMapMembership_17 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotoneAux_25 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem aevalEq_220 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 1 m (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K
        (aevalEq_180 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolyWittVector, eval₂Hom_C, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (P * X l) - mvPolyWittVector p K (aevalEq_180 p K n ι) (P * X l) =
        mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P * aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l +
          (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K (aevalEq_180 p K n ι) P) * aevalEq_180 p K n
              ι l := by
      simp only [map_mul, mvPolyWittVector, eval₂Hom_X', mvPolyElimInr_5, Pi.add_apply]
      ring
    rw [e]
    exact (((coeffIffDegreeNonneg _).mul (aevalEqGt_4 hm l)).ofeqA (zero_add 1)).add
      ((hP.mul (coeffIffDegreeNonneg _)).ofeqA (add_zero 1))
/-- 改写后证明属于submodAux_285。 -/
theorem coeffMemSubmod_2 {r : Pt p κ (MatCoeffCarrier K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * arithmeticSubmodMatrix_31 p n) (hh : (p : ℝ) ^ j * arithmeticSubmodMatrix_31 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ submodAux_285 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepVec.elimInrDep4 i j hj), Submodule.mem_inf.2
      ⟨depMemSubmodDep_14 _ (by rw [inrEq_5]; exact hl), depMembership_6 _ (by rw [inrEq_5]; exact hh)⟩, by
        exact depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h
/-- 整理多项式得属于mvPolySubmod_5。 -/
theorem coeffMemPow_4 {r : Pt p κ (MatCoeffCarrier K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) ∈ (mvPolySubmod_5 K r c).F (1 * (p : ℤ) ^ j) :=
  coeffIff_9.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero, sub_zero]
      exact coeffMemSubmod_2 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) valueNonneg_115))
    · exact zero_mem _
/-- 由整数约束推出属于mvPolySubmod_5。 -/
theorem aevalEqMembership_10 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [aevalEqEqCoeff_4 _ hj]
  have hT : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) c (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (asSumMapSum (aevalEq_427 hm) c _ (hF i)).add
      (asSumMapSum (aevalEq_247 hm) c _ (hF i)).exAlgClos
  have hG : WVD.AnalyticAtH (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' =>
    pMembership_5 (aevalEq_220 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WVD.AnalyticAtH (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' => by
    rw [aevalEqEqWittVector_2, WittVector.map_coeff]
    exact coeffMemPow_4 (r := fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : mvPolyWittVector p K (aevalEq_180 p K n ι) (F i) +
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) =
      mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h
/-- 改写后证明属于mvPolySubmod_5。 -/
theorem aevalEqMembership_9 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : ProjH fun _ : κ => n) :
    isRelBind p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prodMemSum_2 _ a.support _ (fun v => a v) _ fun v _ =>
      aevalEqMembership_10 F c hF v.1.1 v.2
omit [Fact p.Prime] in
/-- 整理多项式得idlEqP恒等式。 -/
theorem finsuppEq_12 (a : ProjH fun _ : κ => n) :
    idlEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inrEq_5]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring
/-- 由线性关系推出属于submodAux_285。 -/
theorem aevalEqMemSubmod [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : ProjH fun _ : ι => n) (a : ProjH fun _ : κ => n)
    (addBoundCls : t ≤ idlEqP p 1 a)
    (hak : idlEqP p 1 a ≤ k) {B : MatCoeffCarrier K n ι} (hB : B ∈ smDep p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submodAux_285 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (t - idlEqP p 1 I) k
          (b + c * k) := by
  classical
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeffIff_9.1 (aevalEqMembership_9 F c hF a) x.1
  rw [← finsuppEq_12] at h1
  have h3 := mulMemSubmod_5 h1 (depMem x.2 hB)
  have hx1 : 0 ≤ idlEqP p 1 x.1 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ idlEqP p 1 x.2 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalLePow : (c : ℝ) * idlEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact submodBound_29 (by linarith) hak (by linarith) h3
end surjectiveEqCoeff
end Arithmetic.submoduleMatrix.ConstSaturation.HomMonomMapFinsuppProdTheory
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux HomMonomMapFinsuppProdTheory
/-- 改写后证明MvPolyWittVectorCond。 -/
theorem primeCharP_9 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    MvPolyWittVectorCond p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (aevalEqMemSubmod F c k t b hF I a
      (depIffSupp3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupp.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M20409 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 分情形证明所需的m存在。 -/
theorem jEqPow {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R]
    [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm
/-- 由2推出乘积的上界。 -/
theorem mulBoundAux_229 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
/-- 由degNonneg推出idlEqP非负。 -/
theorem valNonneg32 (a : ProjH fun _ : ι => n) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 整理多项式得幂恒等式。 -/
theorem powEq_333 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring
/-- 用反证法证明幂至少为一。 -/
theorem oneLePow_15 (hn : 0 < n) {m : ProjH fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
  obtain ⟨v, hvAux⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvAux)
  have hs : idlEqP p 1 (Finsupp.single v 1 : ProjH fun _ : ι => n) =
      (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [idlEqP, Finsupp.weight_single, natBd]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, mLeAdd, hs, mul_add, powEq_333 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (valNonneg32 _)
  linarith
/-- 改写后证明idlEqP至少为一。 -/
theorem oneBound_129 [CharP K p] (hn : 0 < n) (Z : psIdl K fun _ : ι => n)
    {J : ProjH fun _ : ι => n}
    (hJA : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ idlEqP p 1 J := by
  rw [pderiv2, map_pow] at h
  obtain ⟨m, rfl⟩ := jEqPow (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hJA (smul_zero _)
  have e : idlEqP p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
    rw [idlEqP, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact oneLePow_15 hn hm
/-- 由hQ推出smDep的上界。 -/
theorem depBound_9 {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K 1 γ ≤ smDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 用归纳法证明属于smDep。 -/
theorem evalMemTotalDegree_2 {σ : Type} (φ : WittVector p K →+* psIdl K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ smDep p (fun _ : ι => n) K 1 0) (x : σ → psIdl K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ smDep p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ smDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hprodA : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ smDep p (fun _ : ι => n) K 1
      (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulDep (powDep (hx i) (s i)) ih
  refine depBound_9 ?_ (mulDep (hφ (F.coeff s)) (hprodA s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ
/-- 改写后证明属于smDep。 -/
theorem aevalEqMemTotalDegree [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ smDep p
        (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine depIffSupp.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) =
        (aevalId p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepVec.aevalIdL (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [idlEqP, Finsupp.weight_single]
    simp [natBd, DepVec.elimInrDep4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => n)))) a ∈
      smDep p (fun _ : ι => n) K 1 0 := fun a => by
    refine depIffSupp.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (psIdl K fun _ : ι => n),
        WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff,
          coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [idlEqP]
    · exact absurd rfl hm
  have hF' := evalMemTotalDegree_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine depBound_9 ?_ (powDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, powEq_333 hn 0, pow_zero, mul_one]
  exact_mod_cast hF
variable [Fintype ι] [DecidableEq ι]
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 {N : Submodule K (psIdl K fun _ : ι => n)} {x y : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * smDep p (fun _ : ι => n) K 1 γ) (hy : y ∈ smDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * smDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb => mulDep ha hb) h
/-- 由mul_mem_mul推出属于Submodule.span。 -/
theorem mul_mem_span_singleton_mul {s t x : psIdl K fun _ : ι => n}
    {M : Submodule K (psIdl K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h
/-- 由mul_mem_mul推出属于Submodule.span。 -/
theorem yMemSubmod_7 {y : psIdl K fun _ : ι => n} {γ : ℝ} (hy : y ∈ smDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : psIdl K fun _ : ι => n)} * smDep p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : psIdl K fun _ : ι => n)) hy
  rwa [one_mul] at h
/-- 改写后证明乘积的上界。 -/
theorem submodBound_10 {s t : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (ht : t ∈ smDep p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * smDep p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * smDep p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mulDep ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)
variable {g : psIdl K fun _ : ι => n} {c : ℕ}
/-- 用归纳法证明属于Submodule.span。 -/
theorem powMemSubmod_3 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjH fun _ : ι => n), k ≤ N → idlEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * smDep p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 0 := by simpa using powDep hg 0
    exact yMemSubmod_7 (depBound_9 (sub_le_self _ (valNonneg32 I)) (depMem I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mul_mem_span_singleton_mul     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine yMemSubmod_7         (depBound_9 ?_ (mulDep hg (depMem I (powDep hg N))))
        have := valNonneg32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := valNonneg32 (p := p) q.2
        have hk1Aux : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : idlEqP p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mulMemDep_2 h4 (depMem q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - idlEqP p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact mulBoundAux_229 le_rfl (depBound_9 hle) h5
/-- 由线性关系推出属于Submodule.span。 -/
theorem powMemSubmod_10 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : psIdl K fun _ : ι => n} (hA : A ∈ smDep p (fun _ : ι => n) K 1 b) (I : ProjH fun _ : ι => n)
    (hI : idlEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p (fun _ : ι => n) K 1
        (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (valNonneg32 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valNonneg32 (p := p) q.2
  have hq1Aux : idlEqP p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := powMemSubmod_3 hg hD (a + (k + 1)) k q.1 (by omega) hq1Aux
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mulMemDep_2 (submodBound_10 hg h1) (depMem q.2 hA)
  refine mulBoundAux_229 le_rfl (depBound_9 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]
/-- 用归纳法证明属于Submodule.span。 -/
theorem submodStrictBound (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J)
    (A : psIdl K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjH fun _ : ι => n), idlEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K
          {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
        smDep p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valNonneg32 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjH fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    have hrestA := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hrestA, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩))
            (depBound_9 ?_ (powDep hg e))
      push_cast
      nlinarith
    · obtain ⟨hNeA, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hNeA
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine mulBoundAux_229 le_rfl (depBound_9 ?_)
          (mulMemDep_2 (mulBoundAux_229 h5 le_rfl h4) (depMem q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]
end
end Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory
open Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory APF.PPM.WCP in
/-- 由hn推出该结论。 -/
theorem Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_8 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.MvPolyWittVectorCond_2 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ smDep p (fun _ : ι => n) K 1 c := aevalEqMemTotalDegree hn F hF
  have hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J :=
    fun J hJA h => oneBound_129 hn _ hJA h
  refine ⟨?_, fun a b hA => powMemSubmod_10 hg hD a e b hA I hI⟩
  have h := submodStrictBound hg hD A e I hI
  rwa [← Nat.cast_mul] at h
end
end
end

/- P.M62833 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.RationalPointAux
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 要求所需的B存在。 -/
def WittVectorCoeffCond : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (MatCoeffCarrier K n ι)), 0 < n →
    Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ smDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 →
      ∀ j < n,
    ∃ B ∈ smDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end
end Arithmetic.submoduleMatrix.RationalPointAux
end
end
section
noncomputable section
namespace Arithmetic
open modularCard
/-- 由hJ'推出T.ValConj。 -/
theorem FinRules.ValConj.mono {T : FinRules} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValConj J₀ Q) (hJA : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.ValConj J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJA) hJ') y
      ⟨hy.zero, hy.adm, fun v hvAux l => le_trans ?_ (hy.small v hvAux l), hy.wt, hy.mvPIffVal⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))
end Arithmetic
end
end
end

/- P.M74411 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement
/-- 逐点定义matrixDet_2。 -/
def matrixDet_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det
/-- 汇集A、φ等数据。 -/
structure PtA (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F
open Classical in
/-- 按条件分段定义val。 -/
def PtA.val {K F : Type} [Field K] [Field F] (z : PtA K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0
open Classical in
/-- 按条件分段定义infinitePlaceMult。 -/
def infinitePlaceMult {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
/-- 汇集K、κ等数据。 -/
structure FieldCharZeroCharZeroContractionData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  contractionAux : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 取projectionType74411为T。 -/
private abbrev projectionType74411 {T : Sort*} (_ : T) := T
/-- 给出projectionType74411的实例。 -/
instance : projectionType74411 @FieldCharZeroCharZeroContractionData.field := @FieldCharZeroCharZeroContractionData.field
/-- 给出projectionType74411的实例。 -/
instance : projectionType74411 @FieldCharZeroCharZeroContractionData.charZero := @FieldCharZeroCharZeroContractionData.charZero
/-- 要求所需的S存在。 -/
def MatFld (𝒟 : Set ℕ) : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F],
          finrank ℚ F = d →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0
end Arithmetic.V
end
end
end

/- P.M47699 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 由eval₂Hom构造derivationAux_2。 -/
def derivationAux_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)
/-- 由a.eval₂构造evalDerivation。 -/
def evalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (derivationAux_2 c x) Θ
/-- 要求求值为零。 -/
def AevalCond_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0
/-- 要求所需的H存在。 -/
def MvPolyAevalCond_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0
/-- 以求和定义infinitePlaceMult_2。 -/
def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))
/-- 汇集D、W等数据。 -/
structure UniformlyEncardCond (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic
namespace UniformlyEncardCond
variable {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
/-- 要求evalDerivation非零。 -/
def CharZeroMvPolyCond_2 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AevalCond_2 I c → derivationAux_2 c x 𝒜.D ≠ 0 → evalDerivation c x Θ 𝒜.W = 0 →
      evalDerivation c x Θ (Polynomial.derivative 𝒜.W) ≠ 0
/-- 要求ev恒等式。 -/
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ i, derivationAux_2 c' x 𝒜.D * Z i = evalDerivation c' x Θ (𝒜.z f i)) → derivationAux_2 c' x 𝒜.D * β =
        evalDerivation c' x Θ (𝒜.β f) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R
/-- 要求所需的m存在。 -/
def AlgebraMapRedCond (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → psIdl (ResGeo.PFC p) fun _ : σ => n)
        (R : Fin m → φ → psIdl (ResGeo.PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)
end UniformlyEncardCond
/-- 要求IsUnit等条件同时成立。 -/
def AevalCondIsUnitCond {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c →
    IsUnit (derivationAux_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 →
        (∀ f, derivationAux_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationAux_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
/-- 要求所需的a存在。 -/
def AevalCondIsUnitCond_2 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      AevalCond_2 I c →
    IsUnit (derivationAux_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 →
        (∀ f, derivationAux_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * derivationAux_2 c T 𝓜.dl = 1 ∧
        v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1
end Arithmetic.V
end
end
end

/- P.M44987 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V.RationalAbc
open NumberField Module AbcStatement Filter Matrix
/-- 汇集L、val等数据。 -/
structure UltrafilterNumFieldFieldCharData (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U,
      val i x = a i
/-- 取projectionType44987为T。 -/
private abbrev projectionType44987 {T : Sort*} (_ : T) := T
/-- 给出projectionType44987的实例。 -/
instance : projectionType44987 @UltrafilterNumFieldFieldCharData.field := @UltrafilterNumFieldFieldCharData.field
/-- 给出projectionType44987的实例。 -/
instance : projectionType44987 @UltrafilterNumFieldFieldCharData.charZero := @UltrafilterNumFieldFieldCharData.charZero
/-- 要求ht的上界。 -/
def UltrafilterNumFieldFieldCharData.CharZeroH {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)]
    (𝔸 : UltrafilterNumFieldFieldCharData U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i
/-- 逐点定义elimPadicNorm。 -/
def elimPadicNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)
/-- 汇集U、J等数据。 -/
structure UFZero : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumFieldFieldCharData U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i
/-- 汇集K、ι等数据。 -/
structure FldZeroZero (𝒮 : UFZero) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroH (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroH y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 给出projectionType44987的实例。 -/
instance : projectionType44987 @FldZeroZero.field := @FldZeroZero.field
/-- 给出projectionType44987的实例。 -/
instance : projectionType44987 @FldZeroZero.charZero := @FldZeroZero.charZero
namespace FldZeroZero
variable {𝒮 : UFZero} (X : FldZeroZero 𝒮)
/-- 要求elimPadicNorm为一。 -/
def CharZero4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1
/-- 逐点定义coeffEq_2。 -/
def coeffEq_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)
/-- 用上确界定义matrixDet_6。 -/
def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)
/-- 以求和定义intE。 -/
def intE {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U
/-- 由X.intE构造intCoeff。 -/
def intCoeff {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE Φ (X.coeffEq_2 X.D) - X.intE Φ (X.coeffEq_2 v)
end FldZeroZero
/-- 要求Nonempty。 -/
def UltrafilterNumFieldCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (UltrafilterNumFieldFieldCharData U J F)
end Arithmetic.V.RationalAbc
end
end
end

/- P.M61759 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
/-- 以求和定义supportCoeff。 -/
def supportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 要求P.totalDegree的上界。 -/
def MatDer (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ supportCoeff P ≤ X ^ b
/-- 要求q.natDegree的上界。 -/
def NatDegreeCoeffCond (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatDer X b (q.coeff k)
/-- 要求MatDer等条件同时成立。 -/
def ArithSubmodMatrixCond_8 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) : Prop :=
  MatDer X b 𝓜.dl ∧ NatDegreeCoeffCond X b 𝓜.W ∧ (∀ f, NatDegreeCoeffCond X b (𝓜.el f) ∧ NatDegreeCoeffCond X b (𝓜.mp f)) ∧ ∀ β,
      MatDer X b (𝓜.P β)
section Symbols
variable {L : Type} [Field L]
/-- 逐点定义该量。 -/
def arithmeticSubmodMatrix_2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]
/-- 逐点定义该量。 -/
def arithmeticSubmodMatrix_5 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]
/-- 汇集perm、coord等数据。 -/
structure PermEquivPermData (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  algMap17 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype
variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
/-- 要求b.algMap17为零。 -/
def PermEquivPermData.ShiftCond (b : PermEquivPermData d) : Prop := b.shift = true → (b.algMap17 : ℕ) = 0
/-- 按条件分段定义algMap。 -/
def PermEquivPermData.algMap (b : PermEquivPermData d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.algMap17 : ℕ)) * arithmeticSubmodMatrix_2 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0
/-- 取val为b.algMap ζ x ^ d.factorial。 -/
def PermEquivPermData.val (b : PermEquivPermData d) : L := b.algMap ζ x ^ d.factorial
/-- 以求和定义evalLeUniv。 -/
def PermEquivPermData.evalLeUniv (b : PermEquivPermData d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algMap17 : ℕ)) * arithmeticSubmodMatrix_5 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)
/-- 逐点定义matrixDependent。 -/
def matrixDependent (H : Fin s → PermEquivPermData d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).algMap ζ x) • (H a).evalLeUniv ζ x g).det
/-- 汇集prim、ne等数据。 -/
structure FilterH : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hValueNeZero_9 : ∀ b : PermEquivPermData d, b.evalLeUniv ζ x g ≠ 0 → b.algMap ζ x ≠ 0
/-- 要求两项恒等式。 -/
def SubmodCond_5 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)
end Symbols
section primeAlgNumbers
variable {L : Type} [Field L] [NumberField L]
/-- 按条件分段定义valuationAux_6。 -/
def valuationAux_6 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L) (H : Fin s → PermEquivPermData d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algMap ζ x) = 1 then 0 else 1
/-- 要求ValCond_2等条件同时成立。 -/
def SubgroupZpowersCond (w : PrA L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ValCond_2 w γ ∧ ∀ h, ValCond_2 w h → h ∈ Subgroup.zpowers γ
end primeAlgNumbers
/-- 要求所需的w存在。 -/
def NumFieldIsGaloisCond_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterH ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → PrA L) (H : Nat.Primes → Fin s → PermEquivPermData d) (τ : L →+* ℂ)
        (SmIndepH : Fin s → PermEquivPermData d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDependent ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).ShiftCond) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCond (w q) γ ∧ SubmodCond_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      matrixDependent ζ (fun i => σ i x₀) g SmIndepH ≠ 0 ∧ (∀ a, (SmIndepH a).perm = 1 ∧ (SmIndepH a).ShiftCond) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-pMemIdeal (w q) q (matrixDependent ζ (fun i => σ i x₀) g (H q)) -
          valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDependent ζ (fun i => σ i x₀) g SmIndepH)‖
/-- 要求b.val恒等式。 -/
def NumFieldIsPrimitiveRootCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : PermEquivPermData d),
    IsPrimitiveRoot ζ d.factorial → b.ShiftCond → SubmodCond_5 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x
/-- 由Fin构造Frame。 -/
abbrev Frame (d s : ℕ) := Fin s → Option (PermEquivPermData d)
/-- 由Bool构造该量。 -/
abbrev ArithSubmodMatrixCarrier_2 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermEquivPermData d ⊕ PermEquivPermData d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)
/-- 汇集theoremProved、ne等数据。 -/
structure ModelEmptyNumFieldPermData {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  theoremProved : 𝓜.ValConj Empty.elim
  ne : polynomialAlgNumbers Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (polynomialAlgNumbers Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (polynomialAlgNumbers Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (polynomialAlgNumbers Empty.elim fun i => (t i : L))).Splits
  root : sub4 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0
/-- 要求ValSMon。 -/
def MvPolyCardCond_4 (d : ℕ) (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (ArithSubmodMatrixCarrier_2 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ArithSubmodMatrixCond_8 X b 𝓜 → rkBd3 b m * Real.log X ≤ J →
        ModelEmptyNumFieldPermData 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        ValSubringIdealCond (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
    ValSMon (zilberHeights b) m J t
/-- 逐点定义lmulCharpoly。 -/
def lmulCharpoly {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i
/-- 要求所需的H存在。 -/
def MvPolyAevalCond_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer X κ H ∧ aeval t H = 0
/-- 汇集left、right等数据。 -/
structure MvPIsLeft (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hScaleDistinct : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonic : ∀ i, (eqn i).Monic ∧ NatDegreeCoeffCond X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0
/-- 以求和定义imEqLm。 -/
def MvPIsLeft.imEqLm {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l
/-- 要求对数高度的上界。 -/
def NumFieldLmulCharpolyCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : MvPIsLeft X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.imEqLm i) ≤ G b * AbcStatement.ht x₀
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumFieldLmulCharpolyCond_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : MvPIsLeft X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : BinGauss Empty s (ArithSubmodMatrixCarrier_2 d s S) S),
      ArithSubmodMatrixCond_8 X (G b) 𝓜 ∧ ModelEmptyNumFieldPermData 𝓜 (G b) S₀.imEqLm L ϑ ∧ FilterH ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermEquivPermData d, matrixDependent ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.primrecGtUnpair2 β) * matrixDependent ζ (fun i => σ i x₀) g H) ^ 2 = 1
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end
section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
/-- 由hX推出幂的上界。 -/
theorem powBoundAux_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ec2 b')
/-- 由h.1.trans推出MatDer。 -/
theorem MatDer.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatDer X b P) (hX : 1 ≤ X)
    (ec2 : X ≤ X') (hb : b ≤ b') : MatDer X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundAux_352 hX ec2 hb)⟩
/-- 由h.1.trans推出NatDegreeCoeffCond。 -/
theorem NatDegreeCoeffCond.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCond X b q) (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCond X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ec2 hb⟩
/-- 逐点定义mono。 -/
def MvPIsLeft.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (hX : 1 ≤ X)
    (ec2 : X ≤ X')
    (hb : b ≤ b') : MvPIsLeft X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundAux_352 hX ec2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundAux_352 hX ec2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundAux_352 hX ec2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ec2 hb, (S.eqnMonic i).2.2⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial IntermediateField
/-- 取mvPolyFractionRing_2为MvPolynomial (Fin s) ℤ。 -/
abbrev mvPolyFractionRing_2 (s : ℕ) := MvPolynomial (Fin s) ℤ
/-- 由FractionRing构造fractionRingAlgClosure。 -/
abbrev fractionRingAlgClosure (s : ℕ) := FractionRing (mvPolyFractionRing_2 s)
/-- 由AlgebraicClosure构造该量。 -/
abbrev algebraicClosureIntegralClosure (s : ℕ) := AlgebraicClosure (fractionRingAlgClosure s)
/-- 由IntermediateField构造该量。 -/
abbrev intermediateFieldAux_17 (s : ℕ) := IntermediateField (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s)
/-- 由algebraMap构造algebraMapMvPoly。 -/
def algebraMapMvPoly {s : ℕ} (K : intermediateFieldAux_17 s) (i : Fin s) : K :=
  algebraMap (fractionRingAlgClosure s) K (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) (MvPolynomial.X i))
/-- 汇集D、coord等数据。 -/
structure IntermediateFieldDerivationCoordData {s : ℕ} (K : intermediateFieldAux_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapMvPoly K j) = if i = j then 1 else 0
/-- 逐点定义det。 -/
def IntermediateFieldDerivationCoordData.det {s : ℕ} {K : intermediateFieldAux_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial
variable {σ : Type}
/-- 改写后证明supportCoeff恒等式。 -/
theorem supportCoeffEqCoeff_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_2 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]
/-- 改写后证明supportCoeff恒等式。 -/
theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]
/-- 化简后证明supportCoeff为零。 -/
theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by simp [supportCoeff]
/-- 改写后证明supportCoeff为一。 -/
theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs]; rfl
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqZero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐步推得乘积的上界。 -/
theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q)
      = supportCoeff (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs _ _))
    _ = supportCoeff P * supportCoeff Q := by
        unfold supportCoeff
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 用归纳法证明幂的上界。 -/
theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff (P ^ k) ≤ supportCoeff P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 改写后证明乘积的上界。 -/
theorem supportCoeffBound_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 逐步推得求值的上界。 -/
theorem aevalLeSum {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, MatDer X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs]
    refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.RationalPointAux
/-- 定义maximalEqLog的取值规则。 -/
def maximalEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
/-- 要求所需的u存在。 -/
def ClsPrimesCondition : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      intHt (u f) ≤ intHt (a f) ∧ intHt (A f) ≤ intHt (a f) ∧ intHt (B f) ≤ intHt b ∧ intHt (lam f) ≤ intHt (a f) ∧
               intHt (mu f) ≤ intHt b + intHt (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intHt (u f)
/-- 由Option构造LeadInlCarrier。 -/
abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
/-- 以乘积定义optionLeftEqZero。 -/
def optionLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end
end
end

/- P.M80816 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement MvPolynomial
/-- 汇集B、u等数据。 -/
structure Frames (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0
/-- 取projectionType80816为T。 -/
private abbrev projectionType80816 {T : Sort*} (_ : T) := T
/-- 给出projectionType80816的实例。 -/
instance : projectionType80816 @Frames.fintype := @Frames.fintype
/-- 逐点定义evalIff。 -/
def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : PtA P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F
/-- 要求aeval等条件同时成立。 -/
def AevalElimCond_2 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0
/-- 要求AlgebraicIndependent。 -/
def CharZeroAlgIndependent_2 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), AevalElimCond_2 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)
/-- 要求属于aeval。 -/
def Dominates {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0
namespace Frames
variable {P : Pair} (𝒰 : Frames P)
/-- 由Fin构造Index。 -/
abbrev Index : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B
/-- 逐点定义gen。 -/
def gen : 𝒰.Index → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.matrixDet (𝒰.u β))
end Frames
end Arithmetic.V.CharZeroH
end
end
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明属于Real.log。 -/
theorem infinitePlaceEqZero_3 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hvAux : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprodA := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprodA
  have h := congrArg Real.log hprodA
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvAux v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvAux v) _).ne'
end Arithmetic.V.CharZeroH
end
end
end

/- P.M00680 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.valAuxL
open IsWeightedHomogLogHeightTheory AbcStatement NumberField Height MvPolynomial Module
/-- 汇集σ、ν等数据。 -/
structure CoordinateSystem : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [leadAux_10 : Fintype σ]
  [leadAux_12 : DecidableEq σ]
  [leadAux_11 : Fintype ν]
  [leadAux_15 : DecidableEq ν]
  [leadAux_13 : Fintype B]
  [leadAux_14 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k
/-- 取projectionType00680为T。 -/
private abbrev projectionType00680 {T : Sort*} (_ : T) := T
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_10 := @CoordinateSystem.leadAux_10
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_12 := @CoordinateSystem.leadAux_12
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_11 := @CoordinateSystem.leadAux_11
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_15 := @CoordinateSystem.leadAux_15
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_13 := @CoordinateSystem.leadAux_13
/-- 给出projectionType00680的实例。 -/
instance : projectionType00680 @CoordinateSystem.leadAux_14 := @CoordinateSystem.leadAux_14
namespace CoordinateSystem
variable (S : CoordinateSystem)
/-- 由比值定义LeadInlCarrier。 -/
abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}
/-- 汇集P、X等数据。 -/
structure BinGauss (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  leadEqSubmatrix : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  inlEqValueNonpos_2 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.evalEqPoly j (X (.inl s)) = if (free j).1 = s then 1 else 0
/-- 组合各分量定义gen。 -/
def BinGauss.gen {S : CoordinateSystem} {lead : S.B → S.σ} (M : S.BinGauss lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩
end CoordinateSystem
open CoordinateSystem
end Arithmetic.V.valAuxL
end
end
end

/- P.M52590 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
namespace OneLePowIffForallCongrRightTheory
/-- 改写后证明两项恒等式。 -/
theorem aEq_51 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))
/-- 改写后证明pMemIdeal恒等式。 -/
theorem valuationAEqEq {L : Type} [Field L] [NumberField L] (w : PrA L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    pMemIdeal w q a = -pMemIdeal w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases aEq_51 h with rfl | rfl <;> simp
  rw [pMemIdeal, pMemIdeal, valIdL, this, WithZero.log_inv, ← neg_div, valIdL, valIdL]
  push_cast
  rfl
/-- 化简后证明对数恒等式。 -/
theorem logEq_58 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases aEq_51 h with rfl | rfl <;> simp
/-- 改写后证明赋值恒等式。 -/
theorem valuationIff_22 {L : Type} [Field L] [NumberField L] (w : PrA L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩
/-- 由多项式不等式推出商的上界。 -/
theorem powLeAdd {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (hsbAux : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (hJA : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have b0A : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have J0A : 0 ≤ J := le_trans (by positivity) hJA
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ b0A (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left ContainsSpecialLinearPtsCondition (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ b0A]
    refine le_trans ?_ hJA
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this b0A.le]
  linarith
variable {d : ℕ} {G : ℕ → ℕ} {rkBd3 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}
/-- 由整数约束推出MvPolyAevalCond_2等条件至少一项成立。 -/
theorem factorizationRelation (hH : NumFieldLmulCharpolyCond_2 G) (hS : NumFieldLmulCharpolyCond_3 G) (hW : MvPolyCardCond_4 d G rkBd3) (hP : NumFieldIsGaloisCond_2)
    (hF : NumFieldIsPrimitiveRootCond)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : MvPIsLeft X b s r (lmulCharpoly d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (hJA : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (hLogLeAbcStatement : Real.log X ≤ AbcStatement.ht x₀)
    (ht : rkBd3 (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨ ValSMon (G (G b)) m (AbcStatement.ht x₀) S₀.imEqLm := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, hsmImpl, hat, hgen, hdetAux, hfr⟩
  obtain ⟨w, H, τ, SmIndepH, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen hdetAux
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, hGenEq⟩ := hfr SmIndepH hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX hsmImpl ht hat
    (hH X b s r d F x₀ S₀ hd hX hb hLogLeAbcStatement) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, perm11⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [perm11])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.inlEqOne Empty.elim S₀.imEqLm ϑ (w q) (β q) =
        valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [BinGauss.inlEqOne, valuationAux_6]
      refine if_congr ?_ rfl rfl
      simp only [hβ, PermEquivPermData.val, valuationIff_22 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).algMap ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuationAEqEq (w q) (q : Nat.Primes) (hph q), eps, logEq_58 τ hGenEq,
        sub_neg_eq_add]
    exact (powLeAdd hs (by omega) hat.card (hn.trans hG) hY hJA).trans hsum
end OneLePowIffForallCongrRightTheory
open OneLePowIffForallCongrRightTheory
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由hQ推出smDep的上界。 -/
theorem depBound_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 化简后证明属于smDep。 -/
theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  have h0 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
    simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  exact depBound_5 h h0
/-- 由mul_le_mul'推出属于M'。 -/
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx
/-- 由2推出乘积的上界。 -/
theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    smDep p dep K ω γ * smDep p dep K ω γ' ≤ smDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s t : ℝ} {x y : psIdl K dep}
    (hx : x ∈ M * smDep p dep K ω s) (hy : y ∈ smDep p dep K ω t) :
        x * y ∈ M * smDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this
/-- 由xMemMul推出属于M'。 -/
theorem xMemDep {ω : ι → ℝ} {M M' : Submodule K (psIdl K dep)} {s s' : ℝ} {x : psIdl K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * smDep p dep K ω s) : x ∈ M' * smDep p dep K ω s' :=
  xMemMul hM (depBound_5 hs) hx
/-- 由mul_mem_mul推出属于smDep。 -/
theorem xMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : psIdl K dep}
    (hx : x ∈ M) : x ∈ M * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h
/-- 整理多项式得属于Submodule.span。 -/
theorem yMemSubmod_3 {N M : Submodule K (psIdl K dep)} (hNM : N ≤ M) {v a g Y : psIdl K dep}
    {k q s b : ℝ} (hvAux : v - (1 + a * g) ∈ N * smDep p dep K 1 k) (ha : a ∈ smDep p dep K 1 1)
    (hY : Y ∈ smDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * smDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * smDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (depBound_5 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemDep le_sup_right hs (mulMemDep_2 hMulMemDep ha)
  · exact xMemDep (hNM.trans le_sup_right) hAddLeB (mulMemDep_2 hvAux hY)
end
section maximalEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end maximalEqLog
/-- 改写后证明属于null。 -/
theorem xMemArith {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ}
    {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p _ K 1 k) (h2 : x ∈ smDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k r ⊔ null p K n k r τ γ U j) * smDep p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 由map_mono推出sm15的上界。 -/
theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ι => n)) : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_5 (Nat.cast_le.2 hk)))
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end
end
end

/- P.M02031 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement NumberField Height Real Module MvPolynomial
/-- 逐点定义specEq_3。 -/
def specEq_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p
/-- 汇集msLeVolume、algMapIff等数据。 -/
structure UniformlyEncardCond (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  msLeVolume : ℕ
  algMapIff : ℕ
  chartA : Fin msLeVolume → Fin (P.M + 1)
  s : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartA t = b, specEq_3 P b (r t * s t) = den
  c : Fin msLeVolume → Fin N → Fin algMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin msLeVolume → Fin algMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specEq_3 P (chartA t) (s t) * (f i / P.x (chartA t) ^ k) =
    ∑ a, specEq_3 P (chartA t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    specEq_3 P (chartA t) (s t * P.g j ^ n) * u t a l i = specEq_3 P (chartA t) p ∧
    specEq_3 P (chartA t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specEq_3 P (chartA t) p'
/-- 由log构造logNorm。 -/
def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)
/-- 汇集ι、z等数据。 -/
structure BinGauss {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  inlEqValueNonpos_2 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  algebraMapMembership : ∀ b c, ι c ∈ P.chartA b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.evalEqPoly j (z i.succ.castSucc) = if i = j then 1 else 0
end Arithmetic.V.MatrixLinearIndependentCondition
end
end
end

/- P.M58000 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求基数的上界。 -/
def CardBddDegreeCond (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : BinGauss γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ BddDegA g 𝓜.dl ∧ NatDegreeBddDegreeCond g 𝓜.W ∧
    (∀ f, NatDegreeBddDegreeCond g (𝓜.el f)) ∧ ∀ β, BddDegA g (𝓜.P β)
/-- 汇集γ、U等数据。 -/
structure MvPIsLeft (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
/-- 取projectionType58000为T。 -/
private abbrev projectionType58000 {T : Sort*} (_ : T) := T
/-- 给出projectionType58000的实例。 -/
instance : projectionType58000 @MvPIsLeft.fintype := @MvPIsLeft.fintype
/-- 要求基数的上界。 -/
def MvPIsLeft.CardAbs {σ : Type} (S : MvPIsLeft σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, BddDegA g (S.H j)) ∧ ∀ i, BddDegA g (S.R i)
/-- 逐点定义vEqAlgIndependent。 -/
def MvPIsLeft.vEqAlgIndependent {σ F : Type} (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i
/-- 要求ht的上界。 -/
def NumFieldQuotOfSizeCond (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M17668 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 由RingHom.ker构造evalEqZero_4。 -/
def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)
/-- 逐点定义elimAux_21。 -/
def elimAux_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v
/-- 要求系数为零。 -/
def DegreeEvalDerivationCond {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalDerivation c x ϑ a = 0 → ∀ k, derivationAux_2 c x (a.coeff k) = 0
/-- 要求derivationAux_2为零。 -/
def CharZeroIntermediateFieldCond_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AevalCond_2 (evalEqZero_4 c) c' → ∀ f, derivationAux_2 c x f = 0 → derivationAux_2 c' x' f = 0
/-- 要求AevalCond_2。 -/
def MvPolyPolyCond : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → DegreeEvalDerivationCond c x ϑ W →
  evalDerivation c x ϑ W = 0 → (∀ f, derivationAux_2 c x dl * v f = evalDerivation c x ϑ (el f)) →
  (∀ f, derivationAux_2 c x f = 0 → derivationAux_2 c' x' f = 0) → IsUnit (derivationAux_2 c' x' dl) → evalDerivation c' x' Θ W = 0 →
  (∀ f, derivationAux_2 c' x' dl * v' f = evalDerivation c' x' Θ (el f)) →
    AevalCond_2 (evalEqZero_4 (elimAux_21 c x ϑ v)) (elimAux_21 c' x' Θ v')
end Arithmetic.V.MvPolyPolyRootClsData
end
end
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
/-- 由ringHom_ext推出两项恒等式。 -/
theorem fEqG_13 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h
/-- 逐点定义mvPolyAux_371。 -/
def mvPolyAux_371 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationEqMvPoly_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x f = (mvPolyAux_371 γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : derivationAux_2 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvPolyAux_371 γ ι).toRingHom := by
    apply fEqG_13
    intro i
    cases i <;> simp [derivationAux_2, mvPolyAux_371]
  exact RingHom.congr_fun h f
/-- 用外延性验证该结论。 -/
theorem unfoldMvPoly : CharZeroIntermediateFieldCond_8 := by
  unfold CharZeroIntermediateFieldCond_8
  intro K _ _ κ γ ι c x hc hx S _ c' x' hsatAux f hf
  set F := mvPolyAux_371 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply fEqG_13
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← derivationEqMvPoly_2]
    exact hf
  have hmapAux : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hmapAux
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [derivationEqMvPoly_2, eval₂_eq_eval_map, ← hF]
  have hzeroA : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hsatAux _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hzeroA, map_zero]
end Arithmetic.V.MvPolyPolyRootClsData
end
end
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
/-- 要求所需的N存在。 -/
def PolyMvPolyCond_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, derivationAux_2 c x dl * v f = evalDerivation c x Θ (el f)) →
      derivationAux_2 c x dl ^ N * aeval (elimAux_21 c x Θ v) g = evalDerivation c x Θ a
/-- 改写后证明PolyMvPolyCond_20。 -/
theorem polynomialEval_5 (n : ℤ) : PolyMvPolyCond_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalDerivation, Polynomial.eval₂_C]; simp [derivationAux_2]⟩
/-- 化简后证明PolyMvPolyCond_20。 -/
theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolyMvPolyCond_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [elimAux_21, evalDerivation, derivationAux_2]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [elimAux_21, evalDerivation]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvAux => by simpa [elimAux_21] using hvAux f⟩
/-- 整理多项式得PolyMvPolyCond_20。 -/
theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g)
    (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 整理多项式得PolyMvPolyCond_20。 -/
theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g)
    (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalDerivation, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 由induction_on推出PolyMvPolyCond_20。 -/
theorem mvPolyInductionOn_5 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : PolyMvPolyCond_20 dl el g :=
  MvPolynomial.induction_on g (polynomialEval_5 dl el) (fun _ _ => polynomialEval_8 dl el)
    (fun _ n hp => polynomialEval_4 dl el hp (polynomialDerivation dl el n))
/-- 改写后证明evalDerivation恒等式。 -/
theorem convRhsPolyEq {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalDerivation c x Θ W = 0) :
    evalDerivation c x Θ (Polynomial.modByMonic a W) = evalDerivation c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]
/-- 用外延性验证evalDerivation为零。 -/
theorem valueEqZero_354 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, derivationAux_2 c x (r.coeff k) = 0) :
        evalDerivation c x Θ r = 0 := by
  have hmapAux : r.map (derivationAux_2 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalDerivation, ← Polynomial.eval_map, hmapAux, Polynomial.eval_zero]
/-- 改写后证明MvPolyPolyCond。 -/
theorem unfoldHunit : MvPolyPolyCond := by
  unfold MvPolyPolyCond AevalCond_2
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminAux hValuePos_4 hvAux hrel hunit hΘ hv' g hg
  rw [evalEqZero_4, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvPolyInductionOn_5 dl el g
  have hK := ha K c x ϑ v hvAux
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalDerivation c x ϑ (Polynomial.modByMonic a W) = 0 := (convRhsPolyEq c x ϑ a W hValuePos_4).trans hK.symm
  have hcoefA := hminAux (Polynomial.modByMonic a W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalDerivation c' x' Θ (Polynomial.modByMonic a W) = 0 := valueEqZero_354 c' x' Θ _ fun k => hrel _ (hcoefA k)
  rw [convRhsPolyEq c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'
end Arithmetic.V.MvPolyPolyRootClsData
end
end
end

/- P.M90938 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCond
open AbcStatement NumberField MvPolynomial Module
/-- 要求所需的List存在。 -/
def CutWt : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCond T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    AevalPderivCond (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x
end Arithmetic.V.EffectiveForm.PrimeCharPCond
end
end
end

/- P.M19029 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 汇集indep、base等数据。 -/
structure Sized (g : ℕ) (X : FieldCharZeroCharZeroContractionData) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)
variable (G : ℕ → ℕ)
end Arithmetic.V.EffectiveForm.Field
end
end
end
