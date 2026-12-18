import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants8

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
通过多项式的构造和消失阶估计得到子空间界。
-/

/- P.M01815 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
/-- 逐点定义subfieldAux_9。 -/
def subfieldAux_9 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    Pt p (InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) (ResGeo.PFC p) (l, x.2))
    (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂ x.1)
/-- 以求和定义subfieldAux_14。 -/
def subfieldAux_14 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin N) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m)
    (a b) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) (ResGeo.PFC p) (InrCarrierCarrier.y b j, i)
/-- 逐点定义subfieldAux_24。 -/
def subfieldAux_24 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (P : psIdl (ResGeo.PFC p) fun _ : Fin N => m) : psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m :=
  grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
    ev (ResGeo.PFC p) (fun _ : Fin N => m) (subfieldAux_14 p N q d t m i a) P
/-- 取matrixWittVector为((B f).map (σ i))⁻¹。 -/
def matrixWittVector (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (ResGeo.PFC p)) :=
  ((B f).map (σ i))⁻¹
end
/-- 以乘积定义subfieldAux_40。 -/
def subfieldAux_40 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  grpOver p _ (ResGeo.PFC p) (∏ i : Fin d, X (InrCarrierCarrier.maxLeRange, i) ^ kappa12 N q d t * X (InrCarrierCarrier.g, i) ^ kappa16 N q d t)
/-- 以乘积定义subfieldAux_60。 -/
def subfieldAux_60 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2) (ResGeo.PFC p)) :
    psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  grpOver p _ (ResGeo.PFC p) (∏ i : Fin d, aeval ![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapE, i)] (h i))
/-- 用幂运算定义arithmeticRoth_15。 -/
def arithmeticRoth_15 (N q d t : ℕ) : ℕ :=
  (kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4) ^ 4
/-- 由比值定义arithmeticRoth_22。 -/
def arithmeticRoth_22 (N q d t u : ℕ) : ℕ := kappa22 N q d t u / 2
/-- 要求所需的R'存在。 -/
def PrimeWittVectorCond_29 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ smDep2 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f j, ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) P ∈
      smDep3 p _ _ (valLtOne2 {j}) (kappa9 N q t * kappa12 N q d t)) →
    ∃ R' : psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1,
      R' ∈ smDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧ R' ∈ smDep p _ _ (fun x => inlInr_10 N q d t c h' x.1) (arithmeticRoth_5 N q d t u h' 0 / d) ∧
      subfieldAux_24 p N q d t (kappa10 N q t + 1) i a P - R' ∈
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * smDep p _ _ 1 (arithmeticRoth_15 N q d t)
/-- 要求属于Submodule.span。 -/
def PrimeWittVectorCond_26 : Prop :=
  PrimeCharPCond_103 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ smDep2 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResGeo.PFC p) _ (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N e)
          (ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) P) ∈
        submodAux_130 p (ResGeo.PFC p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1))) →
    subfieldAux_24 p N q d t (kappa10 N q t + 1) i a P ∈
      (Submodule.span (ResGeo.PFC p) {grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) ^ kappa12 N q d t} ⊔
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p _ _ 1 (arithmeticRoth_15 N q d t)
/-- 要求所需的h存在。 -/
def PrimeWittVectorCond_20 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kappa16 N q d t) ∧
    subfieldAux_40 p N q d t * subfieldAux_60 p N q d t h ∈
      (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) *
        smDep p _ _ 1 (arithmeticRoth_22 N q d t u)
/-- 要求属于sm15。 -/
def PrimeWittVectorCond_10 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (x : InrCarrierCarrier_2 N q d (kappa5 N t)) (i : Fin d), 1 ≤ kappa22 N q d t u →
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
            (map ((iterateFrobenius (ResGeo.PFC p) p (kappa10 N q t)).comp ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂ x))) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))
/-- 要求该结论。 -/
def ArithRothCond_21 : Prop :=
  PrimeCharPCond_124 → PrimeCharPCond_103 → PrimeCharPCond_45 → PrimeCharPCond_95 → PrimeWittVectorCond_10 → PrimeWittVectorCond_29 → PrimeWittVectorCond_26 → PrimeWittVectorCond_20
/-- 要求乘积的上界。 -/
def ArithRothCond_26 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (kappa12 N q d t + kappa16 N q d t) : ℕ) +
        4 * (kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) + kappa16 N q d t + 2) ≤ arithmeticRoth_22 N q d t u ∧
      2 * arithmeticRoth_22 N q d t u ≤ kappa22 N q d t u
/-- 要求该结论。 -/
def ArithRothCond_29 : Prop := PrimeWittVectorCond_20 → PrimeInfinitePlaceCond → ArithRothCond_26 → PrimeWittVectorCond_10 → PrimeWittVectorCond_12
end Arithmetic.Roth.Subspace
end
end

/- P.M66423 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
/-- 逐点定义wittVectorAevalEq_3。 -/
def wittVectorAevalEq_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    Pt p (Fin N) (psIdl K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittVector_17 p (m + 1) (aevalId p (fun _ : Fin (N + 1) => m + 1) K 0) *
    aevalId p (fun _ : Fin (N + 1) => m + 1) K i.succ
/-- 要求a.support等条件同时成立。 -/
def PrimeWittVectorCond_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* psIdl K fun _ : ι => n) (c b) *
        aevalId p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ idlEqP p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n
/-- 要求domDeg恒等式。 -/
def PrimeCharPCond_32 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((wittVectorAevalEq_3 p K m N i).coeff j).support,
      domDeg p a 0 = m * p ^ j ∧ domDeg p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → domDeg p a k.succ = 0
/-- 要求a.support等条件同时成立。 -/
def PrimeWittVectorCond_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((aevalId p (fun _ : ι => n) K u - aevalId p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* psIdl K fun _ : ι => n) (c k) * aevalId p (fun _ : ι => n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      domDeg p a u + domDeg p a e = p ^ j ∧ domDeg p a u + ∑ k, domDeg p a (y k) = p ^ j
/-- 要求所需的W存在。 -/
def PrimeSubmodDepCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : psIdl K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ smDep2 p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P
/-- 要求和式恒等式。 -/
def PrimeCharPCond_30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (matA20 : Matrix (Fin N) (Fin N) (WittVector p K)),
    matA20.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p (Fin N) S)
      (P : psIdl K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (matA20 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N matA20⁻¹) P) = ev K (fun _ : Fin N => m + 1) z P
end Arithmetic.Roth.Subspace
end
end

/- P.M94974 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.BinaryAevalXLeftTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic
section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep2 {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由hQ推出smDep的上界。 -/
theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y := fun _ hQ => qMemDep2 hQ h
/-- 化简后证明属于smDep。 -/
theorem depMembership_2 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : psIdl K dep) ∈ smDep p dep K ω x := by
  rw [← mul_one (C c : psIdl K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (qMemDep2 depMembership_2 hx)
/-- 由2推出乘积的上界。 -/
theorem depBound_7 (x y : ℝ) : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulDep ha hb
/-- 由2推出属于M'。 -/
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_10 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ M * smDep p dep K ω x) (hQ : Q ∈ smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * smDep p dep K ω x * smDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_7 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ smDep p dep K ω x) (hQ : Q ∈ M * smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_8 (A B : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ A * smDep p dep K ω x) (hQ : Q ∈ B * smDep p dep K ω y) : P * Q ∈ (A * B) * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * smDep p dep K ω x * (B * smDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1
/-- 由xMemMul推出属于smDep。 -/
theorem xMemDep (M : Submodule K (psIdl K dep)) {x y : ℝ} {P : psIdl K dep} (hP : P ∈ M * smDep p dep K ω x)
    (h : x ≤ y) : P ∈ M * smDep p dep K ω y :=
  xMemMul le_rfl (depBound h) hP
/-- 化简后证明属于smDep。 -/
theorem xMemDep_2 (M : Submodule K (psIdl K dep)) {x : ℝ} (hx : 0 ≤ x) {P : psIdl K dep} (hP : P ∈ M) :
    P ∈ M * smDep p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (qMemDep2 (depMembership_2 (p := p) (ω := ω)) hx)
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep {α : Type} (S : Finset α) (f : α → psIdl K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ smDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ smDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulDep (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明smDep等条件同时成立。 -/
theorem submodDepMembership_4 {α : Type} [DecidableEq α] (M : Submodule K (psIdl K dep)) (A : α → Submodule K (psIdl K dep))
    (y : α → psIdl K dep) {a b c e β : ℝ} (hAddBd15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ smDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * smDep p dep K ω a ⊔ M * smDep p dep K ω b) (hc : ∀ i, y i ∈ smDep p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ smDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * smDep p dep K ω (S.card * a) ⊔ M * smDep p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · have h1 : (1 : psIdl K dep) ∈ (1 : Submodule K (psIdl K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep2 (mulDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Aux, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1A, hy1, y2, hy2, hyyAux⟩ := Submodule.mem_sup.1 (hy j)
    have hDepEq_7 : x1 ∈ smDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvAux => mulDep (hIhy hu) hvAux) hx1
    have e1 : y j * (x1 + x2Aux) = y1A * x1 + y2 * x1 + y j * x2Aux := by rw [← hyyAux]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact xMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact xMemDep _ (mulMemDep_10 M hy2 hDepEq_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBd15 hn])
    · exact xMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)
/-- 用归纳法证明属于smDep。 -/
theorem depMembership_11 {α : Type} [DecidableEq α] (M : Submodule K (psIdl K dep)) (x y : α → psIdl K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * smDep p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ smDep p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ smDep p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * smDep p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have hjSImpl : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi)) (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact xMemDep _ (mulMemDep_7 M (hx j hjSImpl) ih') (by linarith)
    · exact xMemDep _ (mulMemDep_10 M (hxy j hjSImpl)
        (prodMemDep S y c fun i hi => hy i (hS i hi))) (by linarith)
/-- 由线性关系推出属于smDep。 -/
theorem powMemDep_3 (M : Submodule K (psIdl K dep)) {x y : psIdl K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * smDep p dep K ω b) (hx : x ∈ smDep p dep K ω c) (hy : y ∈ smDep p dep K ω c) (n : ℕ) :
    x ^ n - y ^ n ∈ M * smDep p dep K ω (b + n * c) := by
  have key := depMembership_11 M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => xMemDep M hxy (by linarith)) (fun _ _ => hx) (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key
end degrees
section fmA
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 由多项式不等式推出属于smDep。 -/
theorem aevalMemDep_2 (M : Submodule K (psIdl K dep)) (x y : Fin 2 → psIdl K dep) {b c : ℝ} (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * smDep p dep K ω b) (hx : ∀ j, x j ∈ smDep p dep K ω c)
    (hy : ∀ j, y j ∈ smDep p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * smDep p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := depMembership_11 M (fun j => x j ^ s j) (fun j => y j ^ s j) b (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => powMemDep_3 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => powDep (hx j) (s j))
    (fun j _ => powDep (hy j) (s j))
  refine xMemDep M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith
/-- 整理多项式得求值恒等式。 -/
theorem aevalEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra K S] {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h = g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring
/-- 由aeval构造mvPolyAux_46。 -/
def mvPolyAux_46 (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h
/-- 逐点验证求值恒等式。 -/
theorem aevalEq_84 {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K) (v : Fin 2 → S) :
    aeval v (mvPolyAux_46 j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [mvPolyAux_46, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]
/-- 逐点验证mvPolyAux_46非零。 -/
theorem mvPolyNeZero_8 (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) : mvPolyAux_46 j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aevalEq_84, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K) j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e
/-- 改写后证明mvPolyAux_46。 -/
theorem mvPolyIsHomog_5 (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolyAux_46 j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [mvPolyAux_46, aeval_def]
  exact this
end fmA
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
/-- 由整数约束推出属于smDep。 -/
theorem depMembership_4 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    grpOver p (fun _ : κ => n + 1) K (X l) ∈ smDep p (fun _ : κ => n + 1) K 1 1 := by
  simpa using SigDep.qDep (grpDep (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))
/-- 化简后证明属于smDep。 -/
theorem grpOverMemSubmodDep_5 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ)
    (e : ℕ) : grpOver p (fun _ : κ => n + 1) K (X l) ^ e ∈ smDep p (fun _ : κ => n + 1) K 1 e := by
  simpa using powDep (depMembership_4 (p := p) (K := K) n l) e
/-- 改写后证明属于smDep。 -/
theorem subfieldMemSubmodDep_18 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    {P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1} {γ : ℝ} (hP : P ∈ smDep2 p _ _ 1 γ) :
    ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 γ := by
  have hz : ∀ j, WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (kappa10 N q t + 1) Finset.univ) 1 (kappa10 N q t) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a j) := by
    intro j
    refine WVD.AnalyticAtH.mprA fun b _ => ?_
    have h1 : WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (kappa10 N q t + 1) Finset.univ) 0 (kappa10 N q t)
        (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p)
          fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact SigDep.algDep _
    have h2 := depMem3 (p := p) (K := ResGeo.PFC p)
      (dep := fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (n := kappa10 N q t + 1) Finset.univ
      (InrCarrierCarrier.y b j, i) (kappa10 N q t)
    exact (h1.mul h2).ofeqA (by simp)
  simpa using SigDep.depMemDep (fun _ => le_rfl) hz (SigDep.qDep hP)
/-- 由mulDep推出属于smDep。 -/
theorem subfieldMemSubmodDep_5 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    {P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1} {γ : ℝ} (hP : P ∈ smDep2 p _ _ 1 γ) :
    subfieldAux_24 p N q d t (kappa10 N q t + 1) i a P ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (kappa12 N q d t + γ) :=
  mulDep (grpOverMemSubmodDep_5 (kappa10 N q t) _ _) (subfieldMemSubmodDep_18 i a hP)
end exMatDiagonal
section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 清分母后证明属于submodSubfield_14。 -/
theorem prodMemSubmodSubfield (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {DsImpl : ℝ} (hDs : 0 ≤ DsImpl)
    (hk1Aux : (d : ℝ) * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u)
    (hk2Aux : (d : ℝ) * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u)
    (x r : Fin d → psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
    (hr1 : ∀ i, r i ∈ smDep p _ _ 1 (arithmeticRoth_15 N q d t))
    (hr2Aux : ∀ i, r i ∈ smDep p _ _ (fun x => inlInr_10 N q d t c h' x.1) (arithmeticRoth_5 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * smDep p _ _ 1 (arithmeticRoth_15 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (ResGeo.PFC p) {grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) ^ kappa12 N q d t} ⊔
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p _ _ 1 (arithmeticRoth_15 N q d t))
    (hxg : ∀ i, x i ∈ smDep p _ _ 1 (kappa12 N q d t + DsImpl)) :
    ∏ i, x i ∈ (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) *
        smDep p _ _ 1 (d * (kappa12 N q d t + DsImpl + arithmeticRoth_15 N q d t)) := by
  classical
  have hT0Aux : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ arithmeticRoth_15 N q d t := Nat.cast_nonneg _
  have hd0Aux : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (ResGeo.PFC p)
      {grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) ^ kappa12 N q d t} ≤
        smDep p _ _ 1 (kappa12 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact grpOverMemSubmodDep_5 (kappa10 N q t) _ (kappa12 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (ResGeo.PFC p)
      {grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) ^ kappa12 N q d t} *
        smDep p _ _ 1 (arithmeticRoth_15 N q d t : ℝ) ⊔ (sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p _ _ 1 (arithmeticRoth_15 N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (submodDepMembership_4 (sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) _ r (a := (arithmeticRoth_15 N q d t : ℝ)) (b := (arithmeticRoth_15 N q d t : ℝ)) (c := (arithmeticRoth_15 N q d t : ℝ)) (e := (kappa12 N q d t : ℝ)) (β := (kappa12 N q d t : ℝ) + (arithmeticRoth_15 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have hZImpl : ∏ i, r i ∈ submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
               (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 := by
    simp only [submodSubfield_14, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact qMemDep2 (prodMemDep _ _ (fun _ => (arithmeticRoth_15 N q d t : ℝ)) fun i _ => hr1 i) (by simpa using hk1Aux)
    · refine qMemDep2 (prodMemDep _ _ (fun _ => arithmeticRoth_5 N q d t u h' 0 / d) fun i _ => hr2Aux i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hvAux =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (depBound hk1Aux hvAux))
        (Submodule.mul_le.2 fun u hu v hvAux =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (depBound hk2Aux hvAux))) key
  have hdiff := depMembership_11 (sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) x r 0 (fun _ => (kappa12 N q d t : ℝ) + DsImpl + (arithmeticRoth_15 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => xMemDep _ (hxr i) (by linarith)) (fun i _ => qMemDep2 (hxg i) (by linarith))
    (fun i _ => qMemDep2 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact xMemMul le_sup_right (depBound (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact xMemDep_2 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Submodule.mem_sup_left hZImpl)
end product
section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 用归纳法证明所需的h存在。 -/
theorem mvPolyMemSubmodDep {HasDerivAtCond : Type} (V : Submodule K (psIdl K dep)) (adm : HasDerivAtCond → Prop) (ψ : Fin d → psIdl K dep)
    (x : Fin d → HasDerivAtCond → psIdl K dep) (ValH : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → psIdl K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → HasDerivAtCond, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * smDep p dep K 1 δ₀)
    (hNeA : ∃ c, adm c) (submodDep_17 : ∀ i (nonUnitalSubalgebra : Submodule K (psIdl K dep)), (∀ c, adm c → x i c ∈ nonUnitalSubalgebra) →
      ∃ h ∈ ValH i, form i h ∈ nonUnitalSubalgebra * smDep p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ ValH i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * smDep p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ ValH i) ∧
      ∀ ch : Fin d → HasDerivAtCond, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * smDep p dep K 1 (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → HasDerivAtCond) → Fin d → psIdl K dep := fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → HasDerivAtCond) → psIdl K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → HasDerivAtCond) (z : psIdl K dep) (g : Fin d → psIdl K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi hgjAux
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hgjAux]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let nonUnitalSubalgebra : Submodule K (psIdl K dep) := ⨅ (ch : Fin d → HasDerivAtCond) (_ : ∀ i, adm (ch i)),
        (V * smDep p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ nonUnitalSubalgebra := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨castGt_2, hOrderEqBy, hjm⟩ := submodDep_17 j nonUnitalSubalgebra hNN
      refine ⟨Function.update h j castGt_2, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hOrderEqBy
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j castGt_2) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : nonUnitalSubalgebra * smDep p dep K 1 b ≤
            (V * smDep p dep K 1 (δ₀ + (insert j s).card * b)).comap (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine xMemDep _ (mulMemDep_10 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := hNeA
  simpa using hh (fun _ => c0) fun _ => hc0
end binary
section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 由多项式不等式推出属于smDep。 -/
theorem aevalMemDep (x : Fin 2 → psIdl K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ smDep p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) : aeval x h ∈ smDep p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep2 (prodMemDep _ _ (fun j => (s j : ℝ) * c)
    fun j _ => powDep (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmodDep_4 [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j) ∈ smDep p (fun _ : ι => m + 1) K 1 ((N - 1 : ℕ) : ℝ) := by
  have e : grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => grpOver p (fun _ : ι => m + 1) K (X (y b (inrCarrier j i)))).det := by
    simp only [mvPolyAux_38, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : psIdl K fun _ : ι => m + 1) ∈ smDep p _ K 1 0 := by
    simpa using powDep (neg_mem (depMembership_2 (p := p) (ω := (1 : ι → ℝ)) (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) => grpOver p (fun _ : ι => m + 1) K (X (y b (inrCarrier j i)))).det ∈
      smDep p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prodMemDep (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        grpOver p (fun _ : ι => m + 1) K (X (y b (inrCarrier j i)))) (s i) i) (fun _ => 1)
      (fun i _ => depMembership_4 (p := p) (K := K) m _)
    simpa using this
  simpa using mulDep h1 h2
end pair
end Arithmetic.Roth.Subspace.BinaryAevalXLeftTheory
end
end

/- P.M59354 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
variable {p : ℕ} [Fact p.Prime]
section general
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 改写后证明idlEqP恒等式。 -/
theorem supportEq_5 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]
/-- 化简后证明属于smDep。 -/
theorem depMemSubmodDep_18 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemSubmodDep_6 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hγ
/-- 用归纳法证明属于smDep。 -/
theorem prodMemSubmodDep_2 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep p dep K ω (β v)) : ∏ v ∈ s, f v ^ e v ∈ smDep p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmodDep_18 (p := p) (K := K) (dep := dep) ω
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
/-- 改写后证明属于smDep。 -/
theorem depMemSubmodDep_8 {ι' : Type} {natural37 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (z : Pt p ι (psIdl K natural37))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ smDep p natural37 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ∈ smDep p dep K W γ) : ev K dep z Q ∈ smDep p natural37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemSubmodDep_6 ?_ (prodMemSubmodDep_2 ω a.support _ a
    (fun v => W v.1.1 * natBd p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← supportEq_5]
  exact depIffSupp.1 hQ a ha
/-- 改写后证明属于smDep。 -/
theorem depMemSubmodDep_9 {ι' : Type} {natural37 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : Pt p ι (psIdl K natural37))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ smDep p natural37 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ∈ smDep p dep K W γ) (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ smDep p natural37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemSubmodDep_6 ?_ (prodMemSubmodDep_2 ω a.support _ a
    (fun v => W v.1.1 * natBd p v) fun v hvAux => hz v.1.1 (hS a ha v hvAux) v.1.2 v.2))
  rw [← supportEq_5]
  exact depIffSupp.1 hQ a ha
/-- 整理多项式得idlEqP恒等式。 -/
theorem mulEq_208 (ω : ι → ℝ) (W : ℝ) (a : ProjH dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    idlEqP p ω a = W * idlEqP p 1 a := by
  rw [supportEq_5, supportEq_5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hvAux => by rw [h v hvAux, Pi.one_apply]; ring
/-- 由depIffSupp.2推出属于smDep。 -/
theorem pMemSubmodDep {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).le
end general
section addLtCard
variable (N q d t u : ℕ)
/-- 整理多项式得乘积恒等式。 -/
theorem mulEqAdd_19 : kappa13 N q d t * kappa12 N q d t = d * ((kappa10 N q t + 1) * kappa14 N q d t + kappa12 N q d t) := by
  unfold kappa13 kappa14; ring
/-- 化简后证明kappa13至少为一。 -/
theorem oneBound_104 {d : ℕ} (hd : 1 ≤ d) : 1 ≤ kappa13 N q d t := by
  unfold kappa13
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q)))
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_155 : 4 + 4 * d * N ≤ kappa12 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have hN : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold kappa12 kappa11
  nlinarith [Nat.zero_le ((4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1))]
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_144 : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + 1 ≤ arithmeticRoth_15 N q d t := by
  unfold arithmeticRoth_15
  set S := kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4
  calc kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_176 : (kappa10 N q t + 1) * kappa14 N q d t ≤ kappa22 N q d t u := by
  have key : ∀ S : ℕ, kappa10 N q t + 1 ≤ S → kappa14 N q d t ≤ S → (kappa10 N q t + 1) * kappa14 N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (kappa10 N q t + 1) * kappa14 N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold kappa22
  exact key _ (by omega) (by omega)
/-- 由整数约束推出kappa22至少为一。 -/
theorem oneBound_88 : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)
/-- 清分母后证明商恒等式。 -/
theorem addEq_209 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    arithmeticRoth_5 N q d t u h' 0 / d = (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) * kappa12 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [arithmeticRoth_5]
  field_simp
end addLtCard
section depAux_156
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由2推出乘积的上界。 -/
theorem mulLeM {M M' M'' : Submodule K (psIdl K dep)} (h : M' ≤ M'') : M * M' ≤ M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)
/-- 整理多项式得属于smDep。 -/
theorem mulMemSubmodDep_2 {M : Submodule K (psIdl K dep)} {x y : ℝ} {F G : psIdl K dep} (hF : F ∈ M * smDep p dep K 1 x)
    (hG : G ∈ smDep p dep K 1 y) : G * F ∈ M * smDep p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mulDep hr hG)
  · rw [mul_add]; exact add_mem ha hb
/-- 由mulLeM推出属于smDep。 -/
theorem pMemDep {M : Submodule K (psIdl K dep)} {x y : ℝ} (hxy : x ≤ y) {F : psIdl K dep}
    (hF : F ∈ M * smDep p dep K 1 x) : F ∈ M * smDep p dep K 1 y :=
  mulLeM (fun _ h => qMemSubmodDep_6 hxy h) hF
/-- 由多项式不等式推出属于smDep。 -/
theorem powMemSubmodDep_2 {M : Submodule K (psIdl K dep)} {x y F : psIdl K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ smDep p dep K 1 c) (hy : y ∈ smDep p dep K 1 c) (hF : F ∈ smDep p dep K 1 c') (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * smDep p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mulDep (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine qMemSubmodDep_6 ?_ (mulDep (powDep hx a) (powDep hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end depAux_156
section objects
variable (p) (N q d t : ℕ)
/-- 逐点定义SubfieldCarrier_2。 -/
abbrev SubfieldCarrier_2 : Type := psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1
/-- 逐点定义SubfieldCarrier_6。 -/
abbrev SubfieldCarrier_6 : Type := psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1
/-- 取elimInr_20为⟨(l, 0), Nat.succ_pos _⟩。 -/
def elimInr_20 (l : InrCarrierCarrier N q d (kappa5 N t) × Fin d) : inrE fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩
/-- 以求和定义subfieldCarrier_3。 -/
def subfieldCarrier_3 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin (N + 1)) (SubfieldCarrier_2 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (SubfieldCarrier_2 p N q d t))
    (aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.epImpl ρ, i)) fun k =>
      ∑ b, WittVector.map (C : ResGeo.PFC p →+* SubfieldCarrier_2 p N q d t) (a b) *
        aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.n ρ k b, i)
/-- 以求和定义subfieldCarrier。 -/
def subfieldCarrier (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin (N + 1)) (SubfieldCarrier_6 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (SubfieldCarrier_6 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : ResGeo.PFC p →+* SubfieldCarrier_6 p N q d t) (-a b) *
      aevalId p _ (ResGeo.PFC p) ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)
variable {R : Type} [CommRing R]
/-- 逐点定义subfieldAux_28。 -/
def subfieldAux_28 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) :
    psIdl (ResGeo.PFC p) fun _ : Fin (N + 1) => kappa10 N q t + 1 :=
  ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (wittVectorAevalEq_3 p (ResGeo.PFC p) (kappa10 N q t) N)
    (ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
      (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) P)
/-- 逐点定义subfieldCarrier_2。 -/
def subfieldCarrier_2 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) : Pt p (Fin (N + 1)) (SubfieldCarrier_2 p N q d t) :=
  Pt.map (ev (ResGeo.PFC p) (fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
    (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))).toRingHom (subfieldCarrier p N q d t i ρ a)
/-- 以求和定义insertRange_2。 -/
def insertRange_2 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) :
    SubfieldCarrier_2 p N q d t :=
  ∑ I ∈ (isRelBind p _ (ResGeo.PFC p) (subfieldAux_28 p N q d t σ B i (finIdx15 ρ) P)).support with idlEqP p 1 I < 1,
    ev (ResGeo.PFC p) _ (subfieldCarrier_3 p N q d t i ρ a) (D p (ResGeo.PFC p) I (subfieldAux_28 p N q d t σ B i (finIdx15 ρ) P)) *
      ev (ResGeo.PFC p) _ (subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a) (monomial I 1)
end objects
section chain
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_60 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (y : WittVector p S) :
    WittVector.map f (wittVector_17 p n y) = wittVector_17 p n (WittVector.map f y) := by
  simp only [wittVector_17, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]
/-- 化简后证明WittVector.truncate恒等式。 -/
theorem wittVectorEq_71 {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n) {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittVector_17 p k y) = WittVector.truncate n (wittVector_17 p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (DepVec.wittIffCoeff.1 h) 0 hn
  simp only [wittVector_17, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEq_62 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittVector_17 p n y * y) = WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [mul_comm (wittVector_17 p n y) y, map_pow]
  exact wittVectorTeichmuller_3 p S n y j hj
/-- 由wittVecE2推出WittVector.truncate恒等式。 -/
theorem wittVectorEq_64 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ) (z : Pt p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : psIdl K (fun _ : ι => n) →+* S)
      (aevalId p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  wittVecE2 (dep := fun _ : ι => n) (K := K) z l
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_63 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : Pt p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : psIdl K dep →+* S) (WittVector.map (C : K →+* psIdl K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqSuccPos_2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : ι => m + 1) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl
/-- 化简后证明和式恒等式。 -/
theorem subfieldEqAevalEq_2 {R : Type} [CommRing R] (N q d t : ℕ) (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i) =
      aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.n ρ k b, i) - aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.epImpl ρ, i) *
        ∑ j, WittVector.map (C : ResGeo.PFC p →+* SubfieldCarrier_2 p N q d t) (σ i (B (finIdx15 ρ) k j)) *
          aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.y b j, i) := by
  simp only [subfieldAux_9, mvPolyAux_40, mvPolyAux_65, mvPolyAux_111, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C, RingHom.comp_apply]
end chain
section depAux_157
variable (N q d t : ℕ) {R : Type} [CommRing R]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 整理多项式得幂恒等式。 -/
theorem elimInrEqSubfield (hF : PrimeCharPCond_30) (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (hdetAux : (σ i (B (finIdx15 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (z : Pt p (Fin N) S) (x : S),
      ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) z P) :
    X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ, i)) ^ ((kappa10 N q t + 1) * W) *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P =
      ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1)
        (subfieldCarrier_3 p N q d t i ρ a + subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a)
        (subfieldAux_28 p N q d t σ B i (finIdx15 ρ) P) := by
  classical
  set z := subfieldCarrier_3 p N q d t i ρ a + subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a with hz
  set ε : WittVector p (SubfieldCarrier_2 p N q d t) := aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.epImpl ρ, i) with hε
  set x := subfieldAux_14 p N q d t (kappa10 N q t + 1) i a with hx
  set matA20 : Matrix (Fin N) (Fin N) (WittVector p (ResGeo.PFC p)) := (B (finIdx15 ρ)).map (σ i) with hMatrixBound_2
  have hdet' : matA20.det.coeff 0 ≠ 0 := by
    rw [hMatrixBound_2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetAux
  set w : Pt p (Fin N) (SubfieldCarrier_2 p N q d t) := fun j => wittVector_17 p (kappa10 N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ, i)) := aevalEqEqSuccPos_2 (kappa10 N q t) _
  have h1 : ev (ResGeo.PFC p) (fun _ : Fin N => (kappa10 N q t + 1)) w P = X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ, i)) ^ ((kappa10 N q t + 1) * W) * ev (ResGeo.PFC p) _ x P := by
    have e1 : ev (ResGeo.PFC p) (fun _ : Fin N => (kappa10 N q t + 1)) w =
        ev (ResGeo.PFC p) _ (fun j => WittVector.teichmuller p (X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ, i)) ^ (kappa10 N q t + 1)) * x j) := by
      refine evalId5L fun j => ?_
      show WittVector.truncate (kappa10 N q t + 1) (wittVector_17 p (kappa10 N q t + 1) ε * ε * x j) = WittVector.truncate (kappa10 N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, wittVectorEq_62, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (ResGeo.PFC p) (kappa10 N q t) N matA20 hdet' (SubfieldCarrier_2 p N q d t) w P
  have hz0Aux : z 0 = ε := by
    simp [hz, subfieldCarrier_3, subfieldCarrier_2, subfieldCarrier, Pt.map, hε]
  have hzkImpl : ∀ k : Fin N, WittVector.truncate (kappa10 N q t + 1) (z k.succ) = WittVector.truncate (kappa10 N q t + 1)
      (∑ b, WittVector.map (C : (ResGeo.PFC p) →+* SubfieldCarrier_2 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ResGeo.PFC p) →+* SubfieldCarrier_2 p N q d t) (σ i (B (finIdx15 ρ) k j)) *
          aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (ResGeo.PFC p) →+* SubfieldCarrier_2 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ResGeo.PFC p) →+* SubfieldCarrier_2 p N q d t) (σ i (B (finIdx15 ρ) k j)) * aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.y b j, i)) =
        ∑ b, WittVector.map (C : (ResGeo.PFC p) →+* SubfieldCarrier_2 p N q d t) (a b) * aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (ResGeo.PFC p) (SubfieldCarrier_2 p N q d t)) (-a b) *
          subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [subfieldEqAevalEq_2, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, subfieldCarrier_3, subfieldCarrier_2, subfieldCarrier, Pt.map, Fin.cases_succ, map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, wittVectorEq_63, wittVectorEq_64]
  have h3 : ev (ResGeo.PFC p) (fun _ : Fin N => (kappa10 N q t + 1)) (Pt.map (ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => (kappa10 N q t + 1)) z : (psIdl (ResGeo.PFC p) fun _ : Fin (N + 1) => kappa10 N q t + 1) →+* SubfieldCarrier_2 p N q d t)
      (wittVectorAevalEq_3 p (ResGeo.PFC p) (kappa10 N q t) N)) =
      ev (ResGeo.PFC p) _ (fun k => ∑ j, WittVector.map (algebraMap (ResGeo.PFC p) (SubfieldCarrier_2 p N q d t)) (matA20 k j) * w j) := by
    refine evalId5L fun k => ?_
    show WittVector.truncate (kappa10 N q t + 1) (WittVector.map (ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => (kappa10 N q t + 1)) z : (psIdl (ResGeo.PFC p) fun _ : Fin (N + 1) => kappa10 N q t + 1) →+* SubfieldCarrier_2 p N q d t)
      (wittVector_17 p (kappa10 N q t + 1) (aevalId p _ (ResGeo.PFC p) 0) * aevalId p _ (ResGeo.PFC p) k.succ)) = _
    rw [map_mul, wittVectorEq_60, map_mul, wittVectorEq_71 (Nat.succ_pos _) (wittVectorEq_64 (kappa10 N q t + 1) z 0),
      wittVectorEq_64 (kappa10 N q t + 1) z k.succ, hz0Aux, hzkImpl k, ← map_mul]
    refine congrArg (fun v : WittVector p (SubfieldCarrier_2 p N q d t) => WittVector.truncate (kappa10 N q t + 1) v) ?_
    simp only [hw, hx, subfieldAux_14, hMatrixBound_2, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [subfieldAux_28, sfE, h3, show matrixWittVector p N q d σ B i (finIdx15 ρ) = matA20⁻¹ from rfl, h2, h1]
end depAux_157
end Arithmetic.Roth.Subspace
end
end

/- P.M62305 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
/-- 由inr构造inrInl_24。 -/
def inrInl_24 (g : InrCarrier_2 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier_2 N q d (kappa5 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))
/-- 用幂运算定义wittVectorSubfield_6。 -/
def wittVectorSubfield_6 (M : ℤ) : WittVector p (ResGeo.PFC p) := Ring.inverse ((M : WittVector p (ResGeo.PFC p)) ^ kappa5 N t)
/-- 以求和定义subfieldAux_43。 -/
def subfieldAux_43 (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin (N + 1)) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  Fin.cases (motive := fun _ => WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1))
    (aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.u g, i)) fun k =>
    ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (wittVectorSubfield_6 p N t M * a b) * aevalId p _ (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i)
/-- 逐点定义subfieldAux_38。 -/
def subfieldAux_38 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin N) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  Pt.map (ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldAux_43 p N q d t M i g a)).toRingHom
    (Pt.map (ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
        (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1)))
/-- 以求和定义subfieldAux_44。 -/
def subfieldAux_44 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin N) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (matrixWittVector p N q d σ B i g.1 j k * wittVectorSubfield_6 p N t M) *
    ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (a b) * aevalId p _ (ResGeo.PFC p) (inrInl_24 N q d t g k b, i)
/-- 逐点定义subfieldAux_45。 -/
def subfieldAux_45 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    Pt p (Fin N) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  Pt.map (ev (ResGeo.PFC p) (fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))).toRingHom
    (subfieldAux_44 p N q d t σ B M i g a)
end
end Arithmetic.Roth.Subspace
end
end

/- P.M96052 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
/-- 由map_coeff推出constantCoeff恒等式。 -/
theorem wittVectorEq_79 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) = f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0
/-- 取elimInr_16为⟨(l, 0), Nat.succ_pos m⟩。 -/
def elimInr_16 {κ : Type} (m : ℕ) (l : κ) : inrE fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩
/-- 清分母后证明幂为一。 -/
theorem finsuppEqOne (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    idlEqP p (1 : κ → ℝ) (Finsupp.single (elimInr_16 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, elimInr_16, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 化简后证明和式恒等式。 -/
theorem grpOverEqWittVector_2 (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (ResGeo.PFC p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    grpOver p (fun _ : ι × κ => m + 1) (ResGeo.PFC p)
            (map ((iterateFrobenius (ResGeo.PFC p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => aevalId p (fun _ : ι × κ => m + 1) (ResGeo.PFC p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  haveI : CharP (psIdl (ResGeo.PFC p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (psIdl (ResGeo.PFC p) fun _ : ι × κ => m + 1) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : ι × κ => m + 1) (ResGeo.PFC p)).toRingHom.comp
      ((map ((iterateFrobenius (ResGeo.PFC p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (psIdl (ResGeo.PFC p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => aevalId p (fun _ : ι × κ => m + 1) (ResGeo.PFC p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, wittVectorEq_79, iterateFrobenius_def, grpOver, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, grpOver, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this
/-- 改写后证明该结论。 -/
theorem elimInrHsupp : PrimeWittVectorCond_10 := by
  intro N q d t u p _ R _ σ B finIdx15 M M₀ jjImpl j₁ j₂ x i hk
  let v := elimInr_16 (kappa10 N q t) (x, i)
  have hsupp : (X v ^ p ^ kappa10 N q t :
      psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1).support =
      {Finsupp.single v (p ^ kappa10 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne p (kappa10 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ kappa10 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · rw [grpOverEqWittVector_2]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
end Arithmetic.Roth.Subspace
end
end

/- P.M87123 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
variable {p : ℕ} [Fact p.Prime]
section primeDefectAxioms
variable {K : Type} [Field K]
/-- 改写后证明domDeg为零。 -/
theorem valueEqZero_336 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjH dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : domDeg p a l = 0 := by
  rw [domDeg, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvAux => by rw [if_neg (h v hvAux), smul_zero]
/-- 由多项式不等式推出idlEqP的上界。 -/
theorem submodBound_41 {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : ProjH fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (maxAux_112 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) (h1 : domDeg p a u + domDeg p a e = p ^ j)
    (h2 : domDeg p a u + ∑ k, domDeg p a (y k) = p ^ j) (ω : ι → ℝ) (submodAux_53 submodAux_699 : ℝ) (eqZeroOrEqSucc : ∀ k, ω (y k) = submodAux_699)
    (hu : ω u ≤ submodAux_53) (he : ω e + submodAux_699 ≤ submodAux_53) : idlEqP p ω a ≤ submodAux_53 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [depE]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, domDeg p a l = 0 := fun l hl => valueEqZero_336 fun v hvAux hvl => hl (by
    rcases hs v hvAux with h | h | ⟨k, hk⟩
    · rw [← hvl, h]; exact Finset.mem_insert_self _ _
    · rw [← hvl, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← hvl, ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨maxAux_112, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have heAux : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert heAux, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [eqZeroOrEqSucc]
  have hsum : (∑ k, (domDeg p a (y k) : ℝ)) = domDeg p a e := by
    have : ∑ k, domDeg p a (y k) = domDeg p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, submodAux_699 * ((domDeg p a (y k) : ℝ) * p / (p : ℝ) ^ n) = submodAux_699 * ((domDeg p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (domDeg p a u : ℝ) + domDeg p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hAevalEqPow : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((domDeg p a u : ℝ) + domDeg p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hAevalEqPow]
  have hU : (0 : ℝ) ≤ domDeg p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ domDeg p a e := Nat.cast_nonneg _
  have k1A := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have k2A := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((domDeg p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (domDeg p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((domDeg p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (domDeg p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e3A : submodAux_699 * ((domDeg p a e : ℝ) * p / (p : ℝ) ^ n) = submodAux_699 * (domDeg p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, e3A]
  nlinarith
/-- 整理多项式得idlEqP恒等式。 -/
theorem succEq_9 {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ} {a : ProjH fun _ : Fin (N + 1) => m + 1}
    (h0 : domDeg p a 0 = m * p ^ j) (hk : domDeg p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → domDeg p a k'.succ = 0) :
    idlEqP p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [depE, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp) (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring
/-- 改写后证明idlEqP恒等式。 -/
theorem sumEq_63 {n N : ℕ} (ω : Fin N → ℝ) (b : ProjH fun _ : Fin N => n) :
    idlEqP p ω b = ∑ k, ω k * idlEqP p (valLtOne2 {k}) b := by
  rw [depE]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [depE, Finset.sum_eq_single k (fun l _ hl => by simp [valLtOne2, hl]) (by simp)]
  simp [valLtOne2]
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : inrE dep) :
    (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 * natBd p v) := by
  rw [X, depIffSupp]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_single, one_smul]
/-- 清分母后证明属于smDep。 -/
theorem succPosMemSubmodDep {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : ι => m + 1) : psIdl K fun _ : ι => m + 1) ^ k ∈
      smDep p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine qMemSubmodDep_6 (le_of_eq ?_) (powDep (depMembership_6 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd]
  field_simp
  ring
/-- 清分母后证明属于smDep。 -/
theorem grpOverMemSubmodDep_6 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [grpOver, aeval_X, aevalEqEqSuccPos_2]
  refine qMemSubmodDep_6 (le_of_eq ?_) (succPosMemSubmodDep m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end primeDefectAxioms
section normLeEval
variable (N q d t : ℕ) {R : Type} [CommRing R]
/-- 改写后证明属于smDep。 -/
theorem subfieldCarrierCoeff (hL : PrimeWittVectorCond_8) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (finsuppStrictBd : ℝ) (wn : Fin N → ℝ) (h0 : ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBd)
    (hn : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < kappa10 N q t + 1, (subfieldCarrier_3 p N q d t i ρ a l).coeff j ∈
      smDep p _ (ResGeo.PFC p) ω ((Fin.cases finsuppStrictBd wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.epImpl ρ, i)).coeff j =
        X ⟨((InrCarrierCarrier.epImpl ρ, i), j), hj⟩ := by
      simp only [aevalId, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [subfieldCarrier_3, Fin.cases_zero]
    rw [hc]
    refine qMemSubmodDep_6 (le_of_eq ?_) (depMembership_6 ω _)
    simp only [natBd, h0]
  · simp only [subfieldCarrier_3, Fin.cases_succ]
    refine depIffSupp.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (ResGeo.PFC p) _ (kappa10 N q t + 1) (Fin (N - 1)) a (fun b => (InrCarrierCarrier.n ρ k b, i)) j hj a' ha'
    rw [mulEq_208 ω (wn k) a' (fun v hvAux => by obtain ⟨b, hb⟩ := hs v hvAux; rw [← hb, hn]), hd]
/-- 改写后证明属于smDep。 -/
theorem subfieldCarrierCoeff_2 (hL : PrimeWittVectorCond_8) (hR : PrimeWittVectorCond_9)
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (submodAux_53 submodAux_699 : ℝ) (hy : ∀ b j, ω (InrCarrierCarrier.y b j, i) = submodAux_699)
    (hu : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) ≤ submodAux_53) (he : ω (InrCarrierCarrier.epImpl ρ, i) + submodAux_699 ≤ submodAux_53) :
    ∀ l : Fin (N + 1), ∀ j < kappa10 N q t + 1, (subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a l).coeff j ∈
      smDep p _ (ResGeo.PFC p) ω ((Fin.cases 0 (fun _ => submodAux_53) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [subfieldCarrier_2, subfieldCarrier, Pt.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [subfieldCarrier_2, Pt.map, Fin.cases_succ, WittVector.map_coeff]
  refine depMemSubmodDep_9 ω (fun _ => submodAux_53)
    {x | ∃ b, x = ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [subfieldEqAevalEq_2]
    refine depIffSupp.2 fun a' ha' => ?_
    have maxAux_112 : ((InrCarrierCarrier.n ρ k b : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.epImpl ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.n ρ k b, i) ∧
        ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.epImpl ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (ResGeo.PFC p) _ (kappa10 N q t + 1) N (fun j => σ i (B (finIdx15 ρ) k j))
      (InrCarrierCarrier.n ρ k b, i) (InrCarrierCarrier.epImpl ρ, i) (fun j => (InrCarrierCarrier.y b j, i)) maxAux_112 hy' hinj j' hj' a' ha'
    exact submodBound_41 _ _ _ maxAux_112 hy' hinj hs h1 h2 ω submodAux_53 submodAux_699 (fun j => hy b j) (hu k b) he
  · refine depIffSupp.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (ResGeo.PFC p) _ (kappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)) j hj a' ha'
    rw [mulEq_208 (fun _ => submodAux_53) submodAux_53 a' (fun _ _ => rfl), hd]
  · intro a' ha' v hvAux
    obtain ⟨hs, _⟩ := hL p (ResGeo.PFC p) _ (kappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v hvAux
    exact ⟨b, hb.symm⟩
/-- 改写后证明属于smDep2。 -/
theorem subfieldMemSubmodDep_4 (hL : PrimeWittVectorCond_8) {m N : ℕ} (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p (ResGeo.PFC p)))
    {P : psIdl (ResGeo.PFC p) fun _ : Fin N => m + 1} {D : ℝ} (hP : P ∈ smDep2 p _ (ResGeo.PFC p) 1 D) :
    ev (ResGeo.PFC p) (fun _ : Fin N => m + 1) (wittVectorAevalEq p (ResGeo.PFC p) m N srMvP2) P ∈
      smDep2 p _ (ResGeo.PFC p) 1 D := by
  have h := depMemSubmodDep_10 (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittVectorAevalEq p (ResGeo.PFC p) m N srMvP2) (c := 1) (fun l j hj => depIffSupp2.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (ResGeo.PFC p) (Fin N) (m + 1) (Fin N) (fun j => srMvP2 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h
/-- 改写后证明属于smDep2。 -/
theorem subfieldMemSubmodDep_2 (hS : PrimeCharPCond_32) {m N : ℕ} {P' : psIdl (ResGeo.PFC p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ smDep2 p _ (ResGeo.PFC p) 1 D) :
    ev (ResGeo.PFC p) (fun _ : Fin N => m + 1) (wittVectorAevalEq_3 p (ResGeo.PFC p) m N) P' ∈
      smDep2 p _ (ResGeo.PFC p) 1 ((m + 1) * D) :=
  depMemSubmodDep_10 (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1) (wittVectorAevalEq_3 p (ResGeo.PFC p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => depIffSupp2.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (ResGeo.PFC p) m N k j hj a ha
      rw [succEq_9 1 k h0 hk ho]
      simp) hP
/-- 由ω'推出属于smDep。 -/
theorem subfieldMemSubmodDep_3 (hS : PrimeCharPCond_32) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : psIdl (ResGeo.PFC p) fun _ : Fin N => m + 1} {constZeroA : ℝ}
    (hP : P' ∈ smDep p _ (ResGeo.PFC p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) constZeroA) :
    ev (ResGeo.PFC p) (fun _ : Fin N => m + 1) (wittVectorAevalEq_3 p (ResGeo.PFC p) m N) P' ∈
      smDep p _ (ResGeo.PFC p) ω' constZeroA :=
  depMemSubmodDep_8 ω' _ (wittVectorAevalEq_3 p (ResGeo.PFC p) m N) (fun k j hj => depIffSupp.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (ResGeo.PFC p) m N k j hj a ha
    exact le_of_eq (succEq_9 ω' k h0 hk ho)) hP
end normLeEval
section low
variable (N q d t : ℕ) {R : Type} [CommRing R]
/-- 由多项式不等式推出属于smDep。 -/
theorem insertRangeMemSubmodDep (hL : PrimeWittVectorCond_8) (hR : PrimeWittVectorCond_9)
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1)
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (finsuppStrictBd : ℝ) (wn : Fin N → ℝ) (submodAux_53 submodAux_699 submodConstantZero constZeroA : ℝ)
    (h0 : ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBd) (hn : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) = wn k) (hy : ∀ b j, ω (InrCarrierCarrier.y b j, i) = submodAux_699)
    (hu : ∀ k, wn k ≤ submodAux_53) (he : finsuppStrictBd + submodAux_699 ≤ submodAux_53) (hWr : 0 ≤ submodAux_53)
    (hminAux : ∀ l, submodConstantZero ≤ (Fin.cases finsuppStrictBd wn : Fin (N + 1) → ℝ) l) (hMatBd : submodConstantZero ≤ submodAux_53)
    (hQ : subfieldAux_28 p N q d t σ B i (finIdx15 ρ) P ∈ smDep p _ (ResGeo.PFC p) (Fin.cases finsuppStrictBd wn : Fin (N + 1) → ℝ) constZeroA) :
    insertRange_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a P ∈ smDep p _ (ResGeo.PFC p) ω (constZeroA + (submodAux_53 - submodConstantZero)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := depMemSubmodDep_8 ω _ (subfieldCarrier_3 p N q d t i ρ a)
    (subfieldCarrierCoeff N q d t hL i ρ a ω finsuppStrictBd wn h0 hn) (depMem I hQ)
  have hm : (monomial I 1 : psIdl (ResGeo.PFC p) fun _ : Fin (N + 1) => kappa10 N q t + 1) ∈
      smDep p _ (ResGeo.PFC p) (Fin.cases 0 (fun _ => submodAux_53) : Fin (N + 1) → ℝ)
        (idlEqP p (Fin.cases 0 (fun _ => submodAux_53) : Fin (N + 1) → ℝ) I) :=
    depIffSupp.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := depMemSubmodDep_8 ω _ (subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a)
    (subfieldCarrierCoeff_2 N q d t hL hR σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ a ω submodAux_53 submodAux_699 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine qMemSubmodDep_6 ?_ (mulDep h1 h2)
  have hI0 : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hlo : submodConstantZero * idlEqP p 1 I ≤ idlEqP p (Fin.cases finsuppStrictBd wn : Fin (N + 1) → ℝ) I := by
    rw [← mulEq_208 (fun _ => submodConstantZero) submodConstantZero I (fun _ _ => rfl)]
    exact suppLeSumLe hminAux I
  have hhi : idlEqP p (Fin.cases 0 (fun _ => submodAux_53) : Fin (N + 1) → ℝ) I ≤ submodAux_53 * idlEqP p 1 I := by
    rw [← mulEq_208 (fun _ => submodAux_53) submodAux_53 I (fun _ _ => rfl)]
    refine suppLeSumLe (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low
section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]
variable (p) in
/-- 以乘积定义subfieldCarrier_4。 -/
def subfieldCarrier_4 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) :
    SubfieldCarrier_2 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
    X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W) *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ₀, i)) ^ kappa12 N q d t *
    insertRange_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a P
/-- 清分母后证明幂恒等式。 -/
theorem powEqAdd_3 {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp
/-- 由线性关系推出属于smDep。 -/
theorem subfieldCarrierMemSubmodDep (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ)
    (finsuppStrictBd wn Bl : ℝ) (h0 : ∀ ρ, ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBd) (hn : ω (InrCarrierCarrier.n' ρ₀, i) = wn)
    (hlowAux : insertRange_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a P ∈ smDep p _ (ResGeo.PFC p) ω Bl)
    (hsum : ∑ ρ, cn ρ = kappa13 N q d t * kappa12 N q d t) :
    subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P ∈ smDep p _ (ResGeo.PFC p) ω
      (((kappa13 N q d t * kappa12 N q d t : ℕ) - cn ρ₀ : ℝ) * finsuppStrictBd +
        ((p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W : ℕ) : ℝ) * (finsuppStrictBd / (p : ℝ) ^ kappa10 N q t) +
        kappa12 N q d t * wn + Bl) := by
  have h1 := prodMemSubmodDep_2 ω (Finset.univ.erase ρ₀)
    (fun ρ => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)))
    cn (fun ρ => ω (InrCarrierCarrier.epImpl ρ, i)) (fun ρ _ => grpOverMemSubmodDep_6 (kappa10 N q t) ω _)
  have h2 := succPosMemSubmodDep (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) ω (InrCarrierCarrier.epImpl ρ₀, i)
    (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)
  have h3 := powDep (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) ω (InrCarrierCarrier.n' ρ₀, i)) (kappa12 N q d t)
  refine qMemSubmodDep_6 (le_of_eq ?_) (mulDep (mulDep (mulDep h1 h2) h3) hlowAux)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term
section eqZeroOrEqSucc_3
variable (N q d t u : ℕ) {R : Type} [CommRing R]
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqSuccPos_2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : ι => m + 1) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalEqEqSuccPos_2, Nat.add_sub_cancel]
  try rfl
/-- 化简后证明属于sm15。 -/
theorem grpOverMemSubmod_2 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) -
            (∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i))) ^
              kappa13 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inl 0))) i (oneBound_88 N q d t u)
  simpa [mvPolyAux_40, mvPolyAux_65, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h
/-- 化简后证明属于sm15。 -/
theorem grpOverMemSubmod (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ, i)) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)) *
              grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inl ρ)) i (oneBound_88 N q d t u)
  simpa [mvPolyAux_40, mvPolyAux_65, map_sub, map_mul, rename_X, map_X] using h
end eqZeroOrEqSucc_3
end Arithmetic.Roth.Subspace
end
end
