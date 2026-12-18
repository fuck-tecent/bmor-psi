import Conjectures.Goldbach.AlreadFieldsFixed.WittCoordinateFiltrations
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 分解线性项的乘积关系，考察子模经过线性映射后的像。 -/

/- P.M69566 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 逐点定义specialize。 -/
def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f
/-- 要求所需的Submodule存在。 -/
def SubmodDenCond (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ smDep p _ K 1 k ∧ 𝒳 ≤ smDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k,
        aevalEqInl p K n den ^ E * (Q - aevalEqInl_2 p K n u ^ a * B) ∈
      sm15 p K n k (rel p K n den num) * smDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalEqInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ sm15 p K n k (rel p K n den num)) * smDep p _ K 1 k
/-- 要求所需的m存在。 -/
def MvPDen (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ smDep p _ K τ γ ∧ P i ∈ smDep p _ K 1 k ∧ R i ∈ smDep p _ K 1 k ∧ A i ∈ smDep p _ K 1 k ∧
      EvalCond p K n den num (P i - aevalEqInl_2 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    EvalCond p K n den num (aevalEqInl p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)
/-- 汇集discr、small等数据。 -/
structure NumFieldDenMvPolyCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationAux_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationAux_2 c (z ∘ .inl) den * z (.inr l) = derivationAux_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intHt M ≤ k * J
/-- 要求所需的H存在。 -/
def MvPolyIsHomogCond_5 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0
/-- 要求所需的ρ存在。 -/
def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的N存在。 -/
def NumFieldLogCond_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)
/-- 要求对数至少为一。 -/
def NumFieldMaxCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧ ht (x : F) ≤ varLocalHeight x ∧
  intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x ∧
  (x ≠ 0 → intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      varLocalHeight (n : 𝓞 F) = intHt n
/-- 由Fin构造ArithCarrier_2。 -/
abbrev ArithCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool
/-- 定义mvPolyAux_28的取值规则。 -/
def mvPolyAux_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))
/-- 由Option构造LeadInlCarrier。 -/
abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
/-- 取InrInlCarrier为Option (φ × Bool × ζ)。 -/
abbrev InrInlCarrier (ζ φ : Type) : Type := Option (φ × Bool × ζ)
/-- 按条件分段定义polynomialMvPoly_5。 -/
def LeadInlCarrier.polynomialMvPoly_5 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ :=
  .inr (.inl (f, if s then 1 else 0))
/-- 取isOfFinOrderEqValEq为.inl (o.map .inl)。 -/
def LeadInlCarrier.isOfFinOrderEqValEq {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)
open Classical in
/-- 以求和定义inrInl_2。 -/
def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'
/-- 要求IsUnit等条件同时成立。 -/
def XEqGetCond {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (derivationAux_2 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalDerivation c t Θ 𝒜.W = 0 →
      let D := derivationAux_2 c t 𝒜.D
      let β := fun f => evalDerivation c t Θ (𝒜.β f)
      (IsUnit (derivationAux_2 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.polynomialMvPoly_5 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (inrInl_2 A x D β 2 true)) ∧
      derivationAux_2 c' x den * x (.inl none) ^ e * ∏ f, β f =
        derivationAux_2 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * inrInl_2 A x D β 2 true ∧
      (IsUnit (derivationAux_2 c' x den) → ∀ w : InrInlCarrier ζ φ → R,
          (∀ l, derivationAux_2 c' x den * w l = derivationAux_2 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.polynomialMvPoly_5 f s) * evalDerivation c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
          x (.inr (.inr 0)) * (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))
end Arithmetic.V.DegreeOneTransfer
end
end
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.DenCofCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V
variable {p : ℕ} [Fact p.Prime]
/-- 由iterateFrobenius构造wittVector_19。 -/
def wittVector_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 由定义得wittVector_19恒等式。 -/
theorem wittVectorEqCoeff_2 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_19 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 逐点定义grpOverInr。 -/
def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
variable {K : Type} [Field K] {n : ℕ}
/-- 取bottomA为⟨(l, 0), hn⟩。 -/
def bottomA {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalId p (fun _ : ι => n) K l).coeff 0 = X (bottomA hn l) := by
  simp [aevalId, hn, bottomA]
omit [Fact p.Prime] in
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqCoeff_3 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x ((aevalId p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalEqEqBottom hn]
  exact depEqCoeff (K := K) x _
/-- 改写后证明ev恒等式。 -/
theorem coeffEq_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x (grpOverInr p K n l) = wittVector_19 p n S (x l) := by
  rw [grpOverInr, map_pow, aevalEqEqCoeff_3 hn, wittVectorEqCoeff_2]
/-- 清分母后证明属于smDep。 -/
theorem submodDepMembership {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [grpOverInr, aevalEqEqBottom hn, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [natBd, bottomA, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring
/-- 由hn推出属于smDep。 -/
theorem submodDepMembership_2 {ι : Type} (hn : 0 < n) (l : ι) :
    grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K 1 1 :=
  submodDepMembership hn 1 l
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω a)
    (hab : a ≤ b) :
    A ∈ smDep p _ K ω b :=
  depIffSupp.2 fun c hc => (depIffSupp.1 h c hc).trans hab
/-- 整理多项式得属于smDep。 -/
theorem pMemSubmodDep {ι : Type} {ω : ι → ℝ} {A : MatCoeffCarrier K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ smDep2 p _ K 1 c) : A ∈ smDep p _ K ω (t₀ * c) := by
  refine SuppWt.qMemDep2 (ω' := fun _ => t₀) hω le_rfl (depIffSupp.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupp2.1 h a ha]
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep {ι α : Type} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ smDep p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ smDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqCoeff_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (mvPolyWittVector p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (mvPolyWittVector p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [mvPolyWittVector, WittVector.map_coeff]
    · simp [mvPolyWittVector, aevalEqEqCoeff_3 hn]
  exact DFunLike.congr_fun h F
/-- 化简后证明mvPolyWittVector恒等式。 -/
theorem derivationEq_4 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    mvPolyWittVector p K x (specialize c F) = derivationAux_2
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (mvPolyWittVector p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      derivationAux_2 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [mvPolyWittVector, derivationAux_2]
  exact DFunLike.congr_fun h F
/-- 改写后证明ev恒等式。 -/
theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (grpOver p (fun _ : ι => n) K h) =
        aeval (fun l => wittVector_19 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => wittVector_19 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    show ev K _ x (grpOverInr p K n l) = _
    exact coeffEq_9 hn x l
  exact DFunLike.congr_fun this h
/-- 改写后证明属于smDep。 -/
theorem aevalEqMemTotalDegree [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      smDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
        (fun a => grpOverInr p K n a) F := by
    rw [← wittVectorEqCoeff_2, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [wittVectorEqCoeff_2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => powDep (submodDepMembership_2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha
section Homogenize
variable {σ : Type}
/-- 以求和定义aevalEq_19。 -/
def aevalEq_19 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)
/-- 改写后证明a.degree的上界。 -/
theorem degreeLeE {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he
/-- 由整数约束推出aevalEq_19。 -/
theorem aevalEqIsHomog {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (aevalEq_19 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degreeLeE he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_38 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (aevalEq_19 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aevalEq_19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degreeLeE he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]
/-- 化简后证明aevalEq_19非零。 -/
theorem aevalEqNeZero_2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    aevalEq_19 e h ≠ 0 := by
  intro H
  have := aevalEq_38 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize
/-- 用外延性验证EvalCond。 -/
theorem evalCondDen {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatCoeffCarrier K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (mvPolyWittVector p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, mvPolyWittVector p K (x ∘ Sum.inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    EvalCond p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmapAux : ∀ F, mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (mvPolyWittVector p K (x ∘ Sum.inl) F) := by
    intro F
    have : mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (mvPolyWittVector p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [mvPolyWittVector, WittVector.map_coeff]
      · simp [mvPolyWittVector, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmapAux, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmapAux, hmapAux, ← hrel l, map_mul]; rfl)
  rw [← sfE] at key
  exact hj (by rw [key, map_zero])
/-- 改写后证明乘积恒等式。 -/
theorem mulEqY {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]
/-- 由hy.map推出系数非零。 -/
theorem coeffNeZero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
/-- 验证Function.Injective。 -/
theorem injectiveAux_22 {σ ν φ : Type} :
    Function.Injective (LeadInlCarrier.isOfFinOrderEqValEq (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [LeadInlCarrier.isOfFinOrderEqValEq]
/-- 定义inlInr_26的取值规则。 -/
def inlInr_26 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ
  | none => .inl (LeadInlCarrier.polynomialMvPoly_5 f s)
  | some i => .inr (some (f, s, i))
/-- 由inlInr_26推出Function.Injective。 -/
theorem injectiveInlInr {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (inlInr_26 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]
section SubgroupCoreConditionCondition
variable (p K n) {ι ζ φ : Type} [Fintype φ]
/-- 以求和定义cexpAux_3。 -/
def cexpAux_3 (j : Fin 4) (s : Bool) (R' : φ → MatCoeffCarrier K n (Option ζ)) :
    MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p K n (.inl (.inr (.inl (f, j)))) * pull p K n (inlInr_26 s f) (R' f)
/-- 由grpOverInr构造inlInr_32。 -/
def inlInr_32 (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  grpOverInr p K n (.inl (.inr (.inr 1))) * cexpAux_3 p K n 2 true R'
/-- 由cexpAux_3构造cexpInr。 -/
def cexpInr (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  cexpAux_3 p K n 3 false R' + grpOverInr p K n (.inr none) * cexpAux_3 p K n 2 true R'
/-- 逐点定义aevalEqCof。 -/
def aevalEqCof {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (A' : MatCoeffCarrier K n (Option σ)) : MatCoeffCarrier K n (LeadInlCarrier (σ ⊕ ν) φ) :=
  (mvPolyWittVector p K (fun a => aevalId p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n LeadInlCarrier.isOfFinOrderEqValEq A'
end SubgroupCoreConditionCondition
end Arithmetic.V.DegreeOneTransfer.DenCofCond
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V DenCofCond
end Arithmetic.V.DegreeOneTransfer
end
end
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial
namespace AlgNumbersPlaceCond_4
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationEqElim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    derivationAux_2 c x (X v) = Sum.elim c x v := by
  simp [derivationAux_2]
/-- 改写后证明evalDerivation恒等式。 -/
theorem derivationEq_10 {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalDerivation c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c t Θ q = derivationAux_2 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = derivationAux_2 c t (-𝒜.W.coeff 0) := by
    rw [evalDerivation, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalDerivation, Polynomial.eval₂_at_apply]
/-- 由mul_left_cancel推出乘积恒等式。 -/
theorem mulIff_6 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn
/-- 改写后证明乘积恒等式。 -/
theorem mulIffAdd {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mulIff_6 hd hus hn]
  constructor <;> intro h <;> linear_combination -h
end AlgNumbersPlaceCond_4
end Arithmetic.V.DegreeOneTransfer
end
end
end

/- P.M10859 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 要求BddDegA等条件同时成立。 -/
def BddDegreeCond_2 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ) : Prop :=
  BddDegA g 𝒜.D ∧ NatDegreeBddDegreeCond g 𝒜.W ∧ (∀ f i, NatDegreeBddDegreeCond g (𝒜.z f i)) ∧ ∀ f, NatDegreeBddDegreeCond g (𝒜.β f)
/-- 要求MvPolyAevalCond_2。 -/
def NumFieldInfinitePlaceCond_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
          (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 →
          (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
/-- 要求所需的ρ存在。 -/
def IdealMvPolyCond_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        𝒜.CharZeroMvPolyCond_2 I →
    𝒜.AlgebraMapRedCond I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
        BddDegreeCond_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 要求所需的t存在。 -/
def PrimeCharPCond_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
      den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalEqInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → SubmodDenCond p K n den num e u τ (a * γ + t₀ * t) a a κ E k'
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_7 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的C存在。 -/
def CardNumFieldCond_4 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤
    G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w
/-- 要求CommRing等条件同时成立。 -/
def MvPolyBddDegreeCond_2 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), BddDegA g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, varLocalHeight (c j) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) →
        varLocalHeight (derivationAux_2 c x f) ≤ G g * L
/-- 要求所需的y存在。 -/
def NumFieldFinrankCond_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + G (finrank ℚ F) * logDiscr F
/-- 要求所需的c₀存在。 -/
def PrimeDenCond : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
        (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmodDenCond p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
            (fun l => aevalId p (fun _ : ArithCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j =
            0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x
          (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0
/-- 要求所需的N存在。 -/
def CardNumFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤
          N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F
/-- 要求所需的den存在。 -/
def NatDegreeCardCond : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 →
  ∃ den cof num, BddDegA (G g) den ∧ BddDegA (G g) cof ∧ (∀ l, BddDegA (G g) (num l)) ∧
      XEqGetCond 𝒜 A e den cof num
/-- 要求MvPDen。 -/
def DenCofCond_3 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      XEqGetCond 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → BddDegA g den →
      BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i,
          A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValEq
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 要求IdealMvPolyCond_22。 -/
def EffectiveFormLiftCond : Prop := NumFieldLogCond_2 → ∀ G G', Lift G G' → DenMvPolyCond_7 G → CardNumFieldCond G →
  NatDegreeCardCond G → DenCofCond_3 G → MvPolyBddDegreeCond_2 G → NumFieldQuotOfSizeCond G →
      IdealMvPolyCond_22 G' (· = 1)
end Arithmetic.V.EffectiveForm.MatFld
end
end
end

/- P.M06796 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]
/-- 用归纳法证明求值恒等式。 -/
theorem renameEqAeval_3 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]
/-- 用归纳法证明map恒等式。 -/
theorem mvPolyInductionOnEq (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]
/-- 逐点验证specialize恒等式。 -/
theorem renameEq (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, renameEqAeval_3]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp
/-- 用归纳法证明specialize恒等式。 -/
theorem renameEq_5 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]
end Substitution
section PrAxioms
variable {γ α β σ μ R : Type} [CommRing R]
/-- 定义mvPolyAux_71的取值规则。 -/
def mvPolyAux_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename
                           (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X
                          (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))
/-- 改写后证明specialize恒等式。 -/
theorem mvPolyEq_36 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (mvPolyAux_71 den num e u a E mon q) =
      mvPolyAux_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ArithCarrier_2 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowA : ∀ (P : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hX, renameEq]
  · cases b <;> simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hpowA, hX, renameEq]
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, haddAux, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithCarrier_2 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameEq_5]
    simp
end PrAxioms
end Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
end
end
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
namespace MvPowerSeriesCond
section Height
variable {F : Type} [Field F] [NumberField F]
/-- 由finrank_pos推出维数的上界。 -/
theorem finrankStrictBound_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
/-- 验证totalWeight恒等式。 -/
theorem totalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F
/-- 改写后证明ht为零。 -/
theorem valueEqZero_19 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]
/-- 改写后证明ht为零。 -/
theorem singleEq_7 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]
/-- 借助单调性证明和式的上界。 -/
theorem addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrankStrictBound_3 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeightEqFinrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr
/-- 借助单调性证明乘积的上界。 -/
theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y
/-- 改写后证明ht恒等式。 -/
theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
/-- 改写后证明商的上界。 -/
theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := mulLeAdd_2 x y⁻¹
  rwa [unfoldLogHeightEq] at h
end Height
/-- 改写后证明a.degree的上界。 -/
theorem degreeLeTotalDegree_2 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S}
    {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]
/-- 整理多项式得幂恒等式。 -/
theorem evalEqSupport {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i,
        (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdegAux : a.degree ≤ D := (degreeLeTotalDegree_2 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel hdegAux]]
  ring
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqDerivation {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (derivationAux_2 c x P) = derivationAux_2 (fun g => algebraMap (𝓞 F) F (c g))
        (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold derivationAux_2
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1
/-- 用反证法证明MvPolyAevalCond_2。 -/
theorem supportDegree {σ F : Type} [Fintype σ] [Field F] [NumberField F] (bGt : NumFieldMaxCond)
    {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : MvPolyIsHomogCond_5 κ r P) : MvPolyAevalCond_2 κ r t := by
  classical
  obtain ⟨H, hH0, hconstAux, hHc, hSumElim⟩ := h
  have hdegAux : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun hNeA => (mem_support_iff.mp ha) (hconstAux.coeff_eq_zero hNeA)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [hdegAux a ha, hab] at h1
      rw [hdegAux b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support,
      monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with hHAux
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b =
      algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [hHAux, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp hH0
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((bGt F).2 (H.coeff a0) 0).2.2.2.1).trans (hHc a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [hHAux, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_, coeff_monomial,
        ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← hdegAux a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, MvPowerSeriesCond.valueEqZero_19]; exact hr
    · rw [h]; exact (((bGt F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (hHc a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, hHAux, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
          Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← hdegAux a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [hSumElim, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
        fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')
/-- 清分母后证明inrInl_2恒等式。 -/
theorem inrInlEqInr {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : LeadInlCarrier ι φ → F) (D : F)
    (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    inrInl_2 A x D B j s = (∏ f, B f) * ∑ f,
        x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A / (B f / D) := by
  classical
  unfold inrInl_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]
end MvPowerSeriesCond
end Arithmetic.V.DegreeOneTransfer
end
end
end

/- P.M15014 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 要求MvPolyIsHomogCond_5。 -/
def MonInjectiveCond : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, varLocalHeight (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        MvPolyIsHomogCond_5 κ L y
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationAux_2)
/-- 要求求值恒等式。 -/
def MvPolyEvalCond_22 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (derivationAux_2 c x g)
/-- 要求aevalEqInl非零。 -/
def PrimeDenCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    aevalEqInl p K n (β := β) den ≠ 0
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open MvPolynomial NumberField Module Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationAux_2)
namespace DegreeApplyMonTheory
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明varLocalHeight为零。 -/
theorem valueEqZero_189 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]
/-- 化简后证明varLocalHeight恒等式。 -/
theorem bGtEq (bGt : NumFieldMaxCond) (n : ℕ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  simpa using ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n
/-- 化简后证明varLocalHeight为零。 -/
theorem valueEqZero_122 (bGt : NumFieldMaxCond) : varLocalHeight (1 : 𝓞 F) = 0 := by
  simpa [intHt] using bGtEq (F := F) bGt 1
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeCard (bGt : NumFieldMaxCond) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    varLocalHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, varLocalHeight (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_122 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((bGt F).2 (g a) (∏ i ∈ s, g i)).1]
/-- 化简后证明幂的上界。 -/
theorem powLeMul (bGt : NumFieldMaxCond) (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  simpa using prodLeCard bGt (Finset.range n) (fun _ => x)
/-- 改写后证明幂的上界。 -/
theorem evalLeDegree (bGt : NumFieldMaxCond) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, varLocalHeight (y j) ≤ B) : varLocalHeight (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prodLeCard bGt _ _).trans (Finset.sum_le_sum fun j _ =>
    (powLeMul bGt _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))
/-- 用归纳法证明和式的上界。 -/
theorem sumLeLog (bGt : NumFieldMaxCond) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_189, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((bGt F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith
/-- 改写后证明varLocalHeight的上界。 -/
theorem detLeCard_3 (bGt : NumFieldMaxCond) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, varLocalHeight (A i j) ≤ B) :
    varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermA : ∀ π : Equiv.Perm μ, varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prodLeCard bGt _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((bGt F).2 _ 0).2.2.1]
  refine (sumLeLog bGt _ _ (by positivity) fun π _ => htermA π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]
end DegreeApplyMonTheory
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
namespace MonInjectiveCond
/-- 化简后证明varLocalHeight为零。 -/
theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]
/-- 改写后证明和式恒等式。 -/
theorem monomialEq_18 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hmonAux.ne hi]
  · simp
/-- 改写后证明和式为零。 -/
theorem monomialEqZero_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]
end MonInjectiveCond
open MonInjectiveCond in
/-- 分情形证明MonInjectiveCond。 -/
theorem monMonom : MonInjectiveCond := by
  intro σ μ _ κ mon hmonAux hdegAux F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomialEq_18 mon hmonAux c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hdegAux b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomialEq_18 mon hmonAux c b]
      exact hc b
    · push Not at ha
      rw [monomialEqZero_2 mon c a ha, valueEqZero_189]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open MvPolynomial Arithmetic.V.DegreeOneTransfer
open Arithmetic.V (derivationAux_2)
/-- 用归纳法证明MvPolyEvalCond_22。 -/
theorem mvPolyInductionOn : MvPolyEvalCond_22 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, derivationAux_2]
  | add p q hp hq => simp only [specialize, derivationAux_2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, derivationAux_2, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.BirationalData
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace PrimeDenCond_3
/-- 化简后证明系数恒等式。 -/
theorem evalEq_225 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h
/-- 逐点验证系数恒等式。 -/
theorem aevalEqEqEval_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [mvPolyWittVector, coe_eval₂Hom, evalEq_225, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, evalEq_225]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aevalId, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _
end PrimeDenCond_3
open PrimeDenCond_3 in
/-- 改写后证明PrimeDenCond_3。 -/
theorem denKey : PrimeDenCond_3 := by
  intro p _ K _ n α β den x hn hx hEq34
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEq34
  rw [aevalEqInl, map_pow, aevalEqEqEval_2 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key
end Arithmetic.Variants.UniformVojtaSteps.BirationalData
end
end
end

/- P.M95579 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.NumRk10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 要求对数为零。 -/
def NumFieldInfinitePlaceCond_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0
/-- 要求ht等条件同时成立。 -/
def NumFieldInfinitePlaceCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x
end Arithmetic.Variants.UniformVojtaSteps.NumRk10
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.NumRk10
open NumberField
namespace NumFieldInfinitePlaceCond_24
/-- 化简后证明两项非零。 -/
theorem valueNeZero_233 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx
/-- 化简后证明两项非零。 -/
theorem valueNeZero_217 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx
/-- 改写后证明对数恒等式。 -/
theorem logEqFinitePlace {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact valueNeZero_233 hx w
/-- 改写后证明对数恒等式。 -/
theorem logEqInfinitePlace_4 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F,
        v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (valueNeZero_217 hx v)
end NumFieldInfinitePlaceCond_24
open NumFieldInfinitePlaceCond_24 in
/-- 改写后证明该结论。 -/
theorem logProdAbsEqOne : NumFieldInfinitePlaceCond_24 := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, logEqInfinitePlace_4 hx, logEqFinitePlace hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (valueNeZero_217 hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx
end Arithmetic.Variants.UniformVojtaSteps.NumRk10
end
end
section
noncomputable section
namespace Arithmetic.Variants.UniformVojtaSteps.NumRk10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
namespace NumFieldInfinitePlaceCond_11
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出Real.posLog的上界。 -/
theorem posLogLeHeight_2 (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤
    Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have htermA : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F,
      w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith
/-- 由线性关系推出对数的上界。 -/
theorem logLeHeight_2 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤
    Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := posLogLeHeight_2 x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := posLogLeHeight_2 x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]
/-- 改写后证明维数恒等式。 -/
theorem finrankEqLog (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]
end NumFieldInfinitePlaceCond_11
/-- 改写后证明该结论。 -/
theorem heightLogHeight_2 : NumFieldInfinitePlaceCond_11 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (NumFieldInfinitePlaceCond_11.finrankEqLog x).symm ▸ NumFieldInfinitePlaceCond_11.logLeHeight_2 x v⟩
end Arithmetic.Variants.UniformVojtaSteps.NumRk10
end
end
end

/- P.M64108 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCond
open MvPolynomial
namespace CutWt
/-- 改写后证明和式恒等式。 -/
private lemma finsuppEqSum_2 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
/-- 由整数约束推出和式的上界。 -/
private lemma mvPolyLtTotalDegree {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← finsuppEqSum_2]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega
/-- 用反证法证明所需的i存在。 -/
private lemma aevalEqMvPoly_2 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have hNeA : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at hNeA
  obtain ⟨m, hm, hm0⟩ := hNeA
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))
/-- 改写后证明p.totalDegree非零。 -/
private lemma totalDegreeNeZero {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F)
    (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])
/-- 用归纳法证明所需的List存在。 -/
private lemma evalEqTotalDeg {σ F : Type} [Field F] [CharZero F] (y : σ → F) (n : ℕ) :
    ∀ p : MvPolynomial σ F, p.totalDegree ≤ n → p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List σ) (j : σ), ℓ.length + 1 ≤ p.totalDegree ∧
          eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    exact absurd (Nat.le_zero.1 hn) (totalDegreeNeZero y p hp hy)
  | succ n ih =>
    intro p hn hp hy
    have hdegAux := totalDegreeNeZero y p hp hy
    by_cases hj : ∃ j, eval y (pderiv j p) ≠ 0
    · obtain ⟨j, hj⟩ := hj
      exact ⟨[], j, by simpa using Nat.one_le_iff_ne_zero.2 hdegAux, hy, hj⟩
    · push Not at hj
      obtain ⟨i, hi⟩ := aevalEqMvPoly_2 p hdegAux
      have hlt := mvPolyLtTotalDegree p i hi
      obtain ⟨ℓ, j, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i)
      refine ⟨ℓ ++ [i], j, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2
/-- 用归纳法证明map恒等式。 -/
private lemma foldrEq_3 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]
/-- 改写后证明求值恒等式。 -/
private lemma aevalEq_115 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hvAux
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
    exact h t.2
end CutWt
open CutWt in
/-- 分情形证明CutWt。 -/
theorem evRange : CutWt := by
  intro ι R F _ _ _ _ _ _ T ρ x μ hρ hμ hx
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  obtain ⟨ℓ, j, hl, h1, h2⟩ := evalEqTotalDeg (fun t : T => x t) _
      (map (algebraMap R F) μ) le_rfl hμ hy
  refine ⟨ℓ, j, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree :=
        Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, foldrEq_3]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, foldrEq_3]
    exact h2
  obtain ⟨algMap148, algMap151⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact algMap148 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v hvAux hsum
    have hvj : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [aevalEq_115, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [aevalEq_115]
        split_ifs with hLogBound_42
        · rw [hvAux l (Finset.mem_erase.2 ⟨hl, hLogBound_42⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact hvj
      · exact hvAux l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine algMap151 v hvT fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this
end Arithmetic.V.EffectiveForm.PrimeCharPCond
end
end
end

/- P.M19410 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)
/-- 逐点定义submodAux_17。 -/
def submodAux_17 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (smDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap
/-- 要求属于submodAux_17。 -/
def OfEquivEquivCond {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submodAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end
/-- 要求Monotone等条件同时成立。 -/
def PrimeCharPCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (submodAux_17 p K n x) ∧ (1 : S) ∈ submodAux_17 p K n x 0 ∧
    (∀ a b y z, y ∈ submodAux_17 p K n x a → z ∈ submodAux_17 p K n x b → y * z ∈ submodAux_17 p K n x (a + b)) ∧
    (∀ l, OfEquivEquivCond p K n x 1 (x l)) ∧ (∀ m : ℤ, OfEquivEquivCond p K n x 0 m) ∧
    (∀ (c : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c b → OfEquivEquivCond p K n x c (a + b) ∧
        OfEquivEquivCond p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c' b →
        OfEquivEquivCond p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, OfEquivEquivCond p K n x c (y l)) →
      submodAux_17 p K n y k ≤ submodAux_17 p K n x (c * k)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submodAux_17 p K n x ((c + 1) * k : ℕ)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_74 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ submodAux_17 p K n x k
/-- 以乘积定义expBd。 -/
def expBd {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i
/-- 要求两项条件等条件同时成立。 -/
def IsDomainEvalCond : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1),
          (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)
/-- 要求所需的Θ存在。 -/
def PrimeCharPCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i =>
        (Θ i).coeff 0
/-- 要求所需的R存在。 -/
def PrimeWittVectorCond : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (k : ℝ),
      0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω] (x : Pt p (σ ⊕ ν) Ω)
        (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x) →
          (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, derivationAux_2 c' x 𝒜.D * Z i = evalDerivation c' x 0 (𝒜.z f i)) → derivationAux_2 c' x 𝒜.D * β =
          evalDerivation c' x 0 (𝒜.β f) →
      ∃ y ∈ submodAux_17 p (ResGeo.PFC p) n Z k,
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ smDep p _ (ResGeo.PFC p) 1 k, 𝒜.FpDual p n c f Q₀ R
/-- 由Fin构造Base。 -/
abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit
/-- 汇集trivial、values等数据。 -/
structure ElimInrH {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (derivationAux_2 c x ℬ.D) →
    let χ := derivationAux_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, derivationAux_2 c x ℬ.D * β = evalDerivation c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, derivationAux_2 c x ℬ.D * Z w = evalDerivation c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
            (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
            (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := derivationAux_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 =
          𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      derivationAux_2 c x ℬ.D ≠ 0
/-- 要求乘积恒等式。 -/
def MvPolyAevalCond_6 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
/-- 化简后证明idlEqP恒等式。 -/
theorem finsuppEqMul_5 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : inrE dep) (e : ℕ) :
    idlEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natBd p w := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 改写后证明和式恒等式。 -/
theorem depEqCoeff_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S]
    [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : inrE dep) (e : ℕ) (a : ProjH dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) =
        (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) =
      monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]
/-- 用归纳法证明ev恒等式。 -/
theorem elimEq_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type}
    [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : ProjH fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : ProjH fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        idlEqP p 1 a = m * ((p : ℝ) / p ^ n) + idlEqP p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [idlEqP]⟩
  next w e a _ he ih =>
    rw [depEqCoeff_4, mLeAdd, finsuppEqMul_5]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * natBd (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + idlEqP p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + idlEqP p 1 b
          rw [hd]
          simp only [natBd, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (inrE fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t)
              (depEqCoeff_4 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, finsuppEqMul_5, hd]
        simp only [natBd, id]
        ring
/-- 清分母后证明PrimeCharPCond_41。 -/
theorem submodMemMap : PrimeCharPCond_41 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hvAux y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, hPv⟩ := Submodule.mem_map.1 (hvAux 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at hPv
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hLogBd45 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegAux : idlEqP p 1 a ≤ k := (depIffSupp.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases elimEq_13 p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ idlEqP p 1 b := degNonneg (fun _ => zero_le_one) b
  have hmqAux : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hLogBd45]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : η => n) K 1 (idlEqP p 1 b) :=
      depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1,
      depIffSupp.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, hPv]⟩
  refine (depIffSupp.1 (mulDep (powDep hP (k * p ^ (n - 1) - m)) hmonAux) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hLogBd45]
    ring
  have e3A : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, e3A]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hmqAux]
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
namespace LieDerivativeTraces
/-- 用归纳法证明属于给定集合。 -/
theorem rootMembership {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpowA : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmonAux : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add,
            Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpowA v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmonAux m))
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 由定义得Monotone。 -/
theorem monotoneAux_3 : Monotone (submodAux_17 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, depIffSupp.2 fun m hm => (depIffSupp.1 hQ m hm).trans hab, rfl⟩
/-- 化简后证明属于submodAux_17。 -/
theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submodAux_17 p K n x a)
    (hz : z ∈ submodAux_17 p K n x b) :
    y * z ∈ submodAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 改写后证明属于submodAux_17。 -/
theorem submodZeroMemMem : (1 : S) ∈ submodAux_17 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, depIffSupp.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [idlEqP]
  · exact absurd rfl hm
/-- 改写后证明属于submodAux_17。 -/
theorem mulMembership_16 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ submodAux_17 p K n x γ) :
    (m : S) * y ∈ submodAux_17 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m
/-- 改写后证明属于submodAux_17。 -/
theorem monomialMemPow (v : inrE fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ submodAux_17 p K n x (natBd p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, depIffSupp.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [idlEqP, Finsupp.weight_single]
/-- 由整数约束推出属于submodAux_17。 -/
theorem mvPolyMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submodAux_17 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntAdj72 | isIntAdj72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact isIntAdj72)]
    simp
  · have hprodA : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprodA, hcard, Nat.sub_sub_self isIntAdj72] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsbAux : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsbAux]
    have hvAux : (x l).coeff 0 ∈ submodAux_17 p K n x ((p : ℝ) / p ^ n) := by
      simpa [natBd] using monomialMemPow (K := K) x (⟨(l, 0), hn⟩ : inrE fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hvAux
    · simpa using neg_mem hvAux
/-- 由多项式不等式推出属于submodAux_17。 -/
theorem sumMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submodAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submodAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := mulMembership_16 x (N : ℤ) (submodZeroMemMem (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := mulMembership_16 x ((-1) ^ (a + 1) * a)
            (mvPolyMemPow (K := K) x e hn he ha)
        push_cast at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2Aux⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Aux
        have h := mulMembership_16 x ((-1) ^ c.1)
          (mulMemAdd x (mvPolyMemPow (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a
variable (K n) in
/-- 逐点定义submodAux_348。 -/
def submodAux_348 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submodAux_17 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}
/-- 由线性关系推出Monotone。 -/
theorem monotoneSubmod_3 {N : ℕ} (e : Fin N → S) : Monotone (submodAux_348 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotoneAux_3 x (by linarith) hs, rfl⟩
/-- 逐点验证属于submodAux_348。 -/
theorem submodMembership_57 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submodAux_348 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using submodZeroMemMem (K := K) (n := n) x, by
      funext i; simp⟩
/-- 逐点验证属于submodAux_348。 -/
theorem mulMemSubmod_8 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submodAux_348 K n x e a) (hg : g ∈ submodAux_348 K n x e b) :
        f * g ∈ submodAux_348 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold submodAux_348 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t,
      monotoneAux_3 x (le_of_eq ?_) (mulMemAdd x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring
/-- 改写后证明属于submodAux_17。 -/
theorem sumMembership_33 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submodAux_348 K n x e γ) : ∑ i, f i ∈ submodAux_17 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : submodAux_348 K n x e γ ≤ (submodAux_17 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mulMemAdd x hs (sumMemPow (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ submodAux_17 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h
end
end LieDerivativeTraces
open LieDerivativeTraces in
/-- 逐点验证PrimeCharPCond_74。 -/
theorem submodMemMap_2 : PrimeCharPCond_74 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sumMembership_33 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine rootMembership (submodAux_348 K n x e) (monotoneSubmod_3 x e) (submodMembership_57 x e)
    (fun a b f g => mulMemSubmod_8 x e) (fun v => (1 : Option η → ℝ) v.1.1 * natBd p v) _ ?_ Q k
    fun m hm => depIffSupp.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, monotoneAux_3 x (le_of_eq (by simp [natBd]))
        (submodZeroMemMem (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by
        simpa [natBd] using monomialMemPow (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M84070 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
section bGt
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 由hab推出Monotone。 -/
theorem monotoneAux_3 : Monotone (submodAux_17 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans hab
/-- 改写后证明属于submodAux_17。 -/
theorem algebraMapMemSubmod_2 (c : K) : algebraMap K S c ∈ submodAux_17 p K n x 0 := by
  classical
  refine ⟨C c, depIffSupp.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [idlEqP]
    · exact absurd rfl hd
  · simp
/-- 化简后证明属于submodAux_17。 -/
theorem submodZeroMemMem : (1 : S) ∈ submodAux_17 p K n x 0 := by
  simpa using algebraMapMemSubmod_2 p K n x 1
/-- 化简后证明属于submodAux_17。 -/
theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submodAux_17 p K n x a)
    (hz : z ∈ submodAux_17 p K n x b) :
    y * z ∈ submodAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 用归纳法证明属于submodAux_17。 -/
theorem powMemMul {a : ℝ} {y : S} (hy : y ∈ submodAux_17 p K n x a) (e : ℕ) :
    y ^ e ∈ submodAux_17 p K n x (e * a) := by
  induction e with
  | zero => simpa using submodZeroMemMem p K n x
  | succ e ih =>
    have h := mulMemAdd p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring
/-- 用归纳法证明属于submodAux_17。 -/
theorem mvPolyMemSubmod {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submodAux_17 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ submodAux_17 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (monotoneAux_3 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ submodAux_17 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using submodZeroMemMem p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mulMemAdd p K n x (powMemMul p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support
omit [Algebra K S] in
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 (v : inrE fun _ : η => n) :
    (X v : psIdl K fun _ : η => n) ∈ smDep p (fun _ : η => n) K 1 (natBd p v) :=
  depIffSupp.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [idlEqP, Finsupp.weight_single]
/-- 改写后证明OfEquivEquivCond。 -/
theorem oneMulDepMembership (l : η) : OfEquivEquivCond p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, depMembership_6 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVector_40 (m : ℤ) : OfEquivEquivCond p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
  exact algebraMapMemSubmod_2 p K n x _
/-- 逐点定义submodAux_268。 -/
def submodAux_268 : WVD.MulSubgroups S where
  F z := (submodAux_17 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using submodZeroMemMem p K n x
  mul := fun ha hb => by
    have h := mulMemAdd p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h
/-- 由整数约束推出OfEquivEquivCond的等价刻画。 -/
theorem submodIff_48 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    OfEquivEquivCond p K n x c a ↔ WVD.AnalyticAtH (submodAux_268 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)
end bGt
/-- 整理多项式得PrimeCharPCond_2。 -/
theorem monotoneWittVector : PrimeCharPCond_2 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨monotoneAux_3 p K n x, submodZeroMemMem p K n x, fun a b y z => mulMemAdd p K n x,
    oneMulDepMembership p K n x, wittVector_40 p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (submodIff_48 p K n x hn).1 ha
      have hb' := (submodIff_48 p K n x hn).1 hb
      exact ⟨(submodIff_48 p K n x hn).2 (ha'.add hb'), (submodIff_48 p K n x hn).2 ha'.exAlgClos⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (submodIff_48 p K n x hn).1 ha
      have hb' := (submodIff_48 p K n x hn).1 hb
      exact (submodIff_48 p K n x hn).2 ((ha'.mul hb').ofeqA (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine mvPolyMemSubmod p K n x (fun v : inrE fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * natBd p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : inrE fun _ : η' => n => (c : ℝ) * natBd p v) d =
          c * idlEqP p 1 d := by
        rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (depIffSupp.1 hQ d hd) (Nat.cast_nonneg c)
end Arithmetic.V.UniformlyEncardCond
end
end
section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 用归纳法证明系数为零。 -/
theorem wittVectorEqZero_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)
/-- 化简后证明系数恒等式。 -/
theorem wittVectorEqCoeff_21 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_78 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_14 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]
/-- 按条件分段定义mvPowerSeries_5。 -/
def mvPowerSeries_5 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0
/-- 按条件分段定义wittVector_29。 -/
def wittVector_29 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEqA (a : WittVector p S) (j : ℕ) : mvPowerSeries_5 a j + wittVector_29 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
/-- 化简后证明wittVector_29恒等式。 -/
theorem wittVectorEq_52 (a : WittVector p S) (j : ℕ) :
    wittVector_29 a j = (⇑WittVector.verschiebung)^[j] ((wittVector_29 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVector_29, WittVector.coeff_mk, hi]
/-- 分情形证明系数恒等式。 -/
theorem wittVectorEqCoeff_4 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      mvPowerSeries_5 y j + (⇑WittVector.verschiebung)^[j] ((wittVector_29 y j).shift j + e) := by
    rw [iterate_map_add, ← wittVectorEq_52, ← add_assoc, wittVectorEqA]
  rw [hsum, WittVector.coeff_add_of_disjoint, wittVectorEqCoeff_21,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (wittVectorEqZero_2 _ hi)
    · exact Or.inl (by simp [mvPowerSeries_5, WittVector.coeff_mk, hi])
/-- 用归纳法证明系数恒等式。 -/
theorem evalEq_78 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]
/-- 整理多项式得系数恒等式。 -/
theorem evalEq_46 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (mvPowerSeries_5 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hValueNonneg : (wittVector_29 θ j).coeff 0 = 0 := by simp [wittVector_29, WittVector.coeff_mk, hj]
  have hd : ((wittVector_29 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, wittVector_29, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (mvPowerSeries_5 θ j) (wittVector_29 θ j)
  have key : g.eval θ = g.eval (mvPowerSeries_5 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j) *
        (wittVector_29 θ j).shift j) := by
    rw [← wittVectorEq_78, ← wittVectorEq_52]
    conv_lhs => rw [← wittVectorEqA θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hValueNonneg, mul_zero, add_zero]
    exact evalEq_78 _ (by simp [mvPowerSeries_5, WittVector.coeff_mk, hj])
  rw [key, wittVectorEqCoeff_4, WittVector.mul_coeff_zero,
      wittVectorEqCoeff_14, hd, hw]
end Witt
/-- 定义natDegreeMvPoly的取值规则。 -/
def natDegreeMvPoly (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * natDegreeMvPoly G c j
/-- 由多项式不等式推出Monotone。 -/
theorem monotoneAux_14 (G c : ℕ) : Monotone (natDegreeMvPoly G c) :=
  monotone_nat_of_le_succ fun j => by
    show natDegreeMvPoly G c j ≤ 2 * c + (G + 1) * natDegreeMvPoly G c j
    nlinarith [Nat.zero_le (natDegreeMvPoly G c j), Nat.zero_le G]
end Arithmetic.V.UniformlyEncardCond
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
variable {S : Type} [CommRing S]
/-- 整理多项式得乘积恒等式。 -/
theorem univEqEval {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring
/-- 用归纳法证明乘积恒等式。 -/
theorem prodEq_35 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring
/-- 由整数约束推出求值恒等式。 -/
theorem evalEqHasseDeriv (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring
/-- 由整数约束推出乘积恒等式。 -/
theorem coeffEqHasseDeriv {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have hWt : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [hWt] at hη
  have hPolyGtMap : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have hprodA : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have key1Impl : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, hprodA, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have key2Impl : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prodEq_35, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, key1Impl, key2Impl⟩
  apply mul_left_cancel₀ hPolyGtMap
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη
/-- 由定义得IsDomainEvalCond。 -/
theorem minpolyNe : IsDomainEvalCond := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => univEqEval Θ ϑ u i
  exact ⟨h1, fun j hj => coeffEqHasseDeriv Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => evalEqHasseDeriv a M ha ϑ (Θ i) (ε i) η (h1 i)⟩
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M14523 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc.Sized
open Polynomial APF APF.PPM.WCP Arithmetic.V.UniformlyEncardCond
/-- 要求OfEquivEquivCond。 -/
def PrimeCharPCond_157 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        OfEquivEquivCond p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCond p K n x c' θ
/-- 用归纳法证明PrimeCharPCond_157。 -/
theorem huSubsingletonOrNontrivial (hs : PrimeCharPCond_2) (G c n : ℕ) : PrimeCharPCond_157 G c n (natDegreeMvPoly G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByEq_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCond p K n x a z →
      OfEquivEquivCond p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hWittVectorEq_9 : ∀ a : ℕ, OfEquivEquivCond p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCond p K n x a z → ∀ m : ℕ,
      OfEquivEquivCond p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ submodAux_17 p K n x a → ∀ m : ℕ,
      y ^ m ∈ submodAux_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, OfEquivEquivCond p K n x C (f k)) →
      OfEquivEquivCond p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCond p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1)
        (hWittVectorEq_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submodAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powerInvariant_J h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submodAux_17 p K n x
      (natDegreeMvPoly G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPoly G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMem : OfEquivEquivCond p K n x (natDegreeMvPoly G c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have htRank : OfEquivEquivCond p K n x (c + G * natDegreeMvPoly G c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByEq_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMem k))
      have hidAux := evalEq_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidAux
      simp only [WittVector.zero_coeff] at hidAux
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalAux_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [naturalAux_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPoly G c i) ≤ natDegreeMvPoly G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPoly G c i
        nlinarith [Nat.zero_le (natDegreeMvPoly G c i)]
      calc _ = ((c + (c + G * natDegreeMvPoly G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c hj.le) (main j hj)
end Arithmetic.submoduleMatrix.Loc.Sized
end
end
end

/- P.M12534 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
namespace MvPolyIsHomogCond_11
/-- 以求和定义l1Aux。 -/
def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明l1Aux恒等式。 -/
theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    l1Aux P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
/-- 改写后证明和式的上界。 -/
theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) : l1Aux (P + Q) ≤
    l1Aux P + l1Aux Q := by
  classical
  rw [coeffEq_7 (P + Q) _ support_add, coeffEq_7 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffEq_7 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
theorem supportBound_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Aux (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Aux (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明l1Aux恒等式。 -/
theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1Aux]
  · simp [l1Aux, support_monomial, hc]
/-- 化简后证明l1Aux恒等式。 -/
theorem supportEq_4 {σ : Type} (P : MvPolynomial σ ℤ) : l1Aux (-P) = l1Aux P := by
  simp [l1Aux, support_neg]
/-- 改写后证明l1Aux的上界。 -/
theorem renameBound {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : l1Aux (rename e P) ≤
    l1Aux P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, monomialEqNatAbs]
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : BddDegA g P) :
    BddDegA g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (renameBound e P).trans h.2⟩
/-- 由totalDegree_neg推出BddDegA。 -/
theorem boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (supportEq_4 P).le.trans h.2⟩
end MvPolyIsHomogCond_11
end Arithmetic.V.EffectiveForm.HeightBounds
end
end
end

/- P.M85575 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace PolyMvPolyCond_5
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegree_6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound_3 P Q
  have h' : Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff P + Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff
    omega
  exact h.trans h'
/-- 改写后证明BddDegA。 -/
theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound_2 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
end PolyMvPolyCond_5
end Arithmetic.V.EffectiveForm.CardAbs
end
end
end
