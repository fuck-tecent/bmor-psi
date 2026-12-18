import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 在维特坐标下展开方程并提升可分根。 -/

/- P.M44174 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)
/-- 用子模定义 submodAux_17。 -/ def submodAux_17 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (smDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap
/-- 规定 a.coeff j 属于右端集合。 -/ def OfEquivEquivCond {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submodAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end
/-- 规定 Monotone (submodAux_17 p K n x) 等条件。 -/ def PrimeCharPCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (submodAux_17 p K n x) ∧ (1 : S) ∈ submodAux_17 p K n x 0 ∧
    (∀ a b y z, y ∈ submodAux_17 p K n x a → z ∈ submodAux_17 p K n x b → y * z ∈ submodAux_17 p K n x (a + b)) ∧
    (∀ l, OfEquivEquivCond p K n x 1 (x l)) ∧ (∀ m : ℤ, OfEquivEquivCond p K n x 0 m) ∧
    (∀ (c : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c b → OfEquivEquivCond p K n x c (a + b) ∧ OfEquivEquivCond p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c' b → OfEquivEquivCond p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, OfEquivEquivCond p K n x c (y l)) →
      submodAux_17 p K n y k ≤ submodAux_17 p K n x (c * k)
/-- 要求存在满足条件的自然数 c'。 -/ def PrimeCharPCond_123 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) → OfEquivEquivCond p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCond p K n x c' θ
/-- 规定 v ^ (k * p ^ (n - 1)) * y 属于右端集合。 -/ def PrimeCharPCond_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submodAux_17 p K n x ((c + 1) * k : ℕ)
/-- 规定 ∑ i, y i ∈ submodAux_17 p K n x k。 -/ def PrimeCharPCond_74 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ submodAux_17 p K n x k
/-- 用导数定义 expBd。 -/ def expBd {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i
/-- 要求存在 E 等，使所列约束同时成立。 -/ def PrimeCharPCond_10 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n) (y : Ω),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submodAux_17 p K n x k'
/-- 要求存在满足所列约束的 τ。 -/ def MvPolyAevalCond_25 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E
/-- 规定所列各项次数条件。 -/ def IsDomainEvalCond : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)
/-- 要求存在 Θ 使 W = ∏ i, (X - C (Θ i))。 -/ def PrimeCharPCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0
/-- 要求存在 R 使 𝒜.FpDual p n c f Q₀ R。 -/ def PrimeWittVectorCond : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω] (x : Pt p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x) → (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, derivationAux_2 c' x 𝒜.D * Z i = evalDerivation c' x 0 (𝒜.z f i)) → derivationAux_2 c' x 𝒜.D * β = evalDerivation c' x 0 (𝒜.β f) →
      ∃ y ∈ submodAux_17 p (ResGeo.PFC p) n Z k,
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ smDep p _ (ResGeo.PFC p) 1 k, 𝒜.FpDual p n c f Q₀ R
/-- 取值为 Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit。 -/ abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit
/-- 汇集 trivial、values 等数据。 -/ structure ElimInrH {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (derivationAux_2 c x ℬ.D) →
    let χ := derivationAux_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, derivationAux_2 c x ℬ.D * β = evalDerivation c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, derivationAux_2 c x ℬ.D * Z w = evalDerivation c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := derivationAux_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      derivationAux_2 c x ℬ.D ≠ 0
/-- 要求存在 ℬ 使 ElimInrH 𝒜 M τ ℬ。 -/ def MvPolyNatDegreeCond_2 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), ∃ ℬ, ElimInrH 𝒜 M τ ℬ
/-- 规定左端为 ∑ i, expBd ε i ^ E。 -/ def MvPolyAevalCond_6 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E
/-- 要求存在满足所列约束的 R。 -/ def IsAlgClosedSubfieldCond {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ smDep p (fun _ : ζ => n) (ResGeo.PFC p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : Pt p ζ S), evalDerivation c' x Θ 𝒜.W = 0 →
        (∀ i, derivationAux_2 c' x 𝒜.D * Z i = evalDerivation c' x Θ (𝒜.z f i)) → derivationAux_2 c' x 𝒜.D * β = evalDerivation c' x Θ (𝒜.β f) →
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R
/-- 要求存在 E 等，使所列约束同时成立。 -/ def IdealMvPolyCond_58 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ → ElimInrH 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)) f Q₀, AevalCond_2 I c → IsAlgClosedSubfieldCond 𝒜 p n k c f Q₀ →
      ∃ R' ∈ smDep p _ (ResGeo.PFC p) 1 k', ℬ.FpDual p n c f Q₀ R'
/-- 规定 NumFieldInfinitePlaceCond_17 的适用条件。 -/ def IdealMvPolyCond_68 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (M E : ℕ)
  τ ℬ (d e : ℕ) (δ C : ℝ), 0 < E → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ → ElimInrH 𝒜 M τ ℬ →
    ℬ.NumFieldInfinitePlaceCond_17 I d e δ C → 𝒜.NumFieldInfinitePlaceCond_17 I d e δ C
/-- 规定条件 PrimeCharPCond_10。 -/ def ArithCond_121 : Prop := PrimeCharPCond_2 → PrimeCharPCond_123 → PrimeCharPCond_41 → PrimeCharPCond_74 → PrimeCharPCond_10
/-- 规定条件 IdealMvPolyCond_58。 -/ def ArithCond_593 : Prop := PrimeCharPCond_2 → PrimeCharPCond_10 → IsDomainEvalCond → PrimeCharPCond_36 → PrimeWittVectorCond → IdealMvPolyCond_58
/-- 证明条件 ArithAbelianHeightsCond_5。 -/ theorem etaleLamForms (sum : MvPolyAevalCond_25) (base : MvPolyNatDegreeCond_2) (form : IdealMvPolyCond_58) (lift : IdealMvPolyCond_68) : ArithAbelianHeightsCond_5 := by
  intro h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d _ hn etaleLam fmA δ hδ C
  obtain ⟨M, hM⟩ : ∃ M, ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun f => (𝒜.β f).natDegree).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun q : φ × ζ => (𝒜.z q.1 q.2).natDegree).bddAbove
    exact ⟨max M₁ M₂, fun f => ⟨le_max_of_le_left (h₁ ⟨f, rfl⟩), fun i => le_max_of_le_right (h₂ ⟨(f, i), rfl⟩)⟩⟩
  obtain ⟨E, k', hE, hk, form⟩ := form 𝒜.W.natDegree M n k hn
  obtain ⟨τ, hτ⟩ := sum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬ⟩ := base γ σ ν ζ φ 𝒜 M τ
  have et' : ℬ.CharZeroMvPolyCond_2 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalDerivation]
  have coverAux_3 : ℬ.AlgebraMapRedCond I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, g, h₀, he, hg, hR⟩ := fmA p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', g, h₀, he, hg, fun i =>
      ⟨depIffSupp.2 fun a ha => (depIffSupp.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  exact lift γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE etaleLam hτ hℬ
    (h γ σ (Option ν) _ φ ℬ I n k' e d (by simp [hℬ.trivial]) hn et' coverAux_3 δ hδ C)
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M19180 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
variable {γ ι : Type}
/-- 给出 f.comp (derivationAux_2 c x) 的等价表达式。 -/ theorem derivationEq_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (derivationAux_2 c x) = derivationAux_2 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [derivationAux_2]) fun i => by cases i <;> simp [derivationAux_2]
/-- 证明条件 AevalCond_2 I (f ∘ c)。 -/ theorem mvPolyAeval_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AevalCond_2 I c) : AevalCond_2 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]
/-- 证明左端非零。 -/ theorem evalNeZero_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (derivationAux_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → psIdl K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* psIdl K fun _ : ι => n := derivationAux_2 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : psIdl K (fun _ : ι => n) →ₐ[K] Polynomial (psIdl K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationAux_2]) fun i => ?_
    rcases i with g | l
    · simp [h, derivationAux_2, φ]
    · have hNeA : (⟨(e l, 0), hn⟩ : inrE fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : inrE fun _ : ι => n => w.1.1) h')
      simp only [h, derivationAux_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNeA)
  have hQ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNeA : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have htRank : (ev K (fun _ : ι => n) x : psIdl K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (derivationAux_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationAux_2]) fun i => ?_
      rcases i with g | l
      · simp [h, derivationAux_2, ev]
      · simp only [h, derivationAux_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← htRank]
  exact (map_ne_zero_iff _ hx).2 hNeA
/-- 取值为 ⟨(some v.1.1, v.1.2), v.2⟩。 -/ def elimInr_17 {ζ : Type} (n : ℕ) (v : inrE fun _ : ζ => n) : inrE fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩
/-- 证明单射性。 -/ theorem injectiveElimInr_5 {ζ : Type} (n : ℕ) : Function.Injective (elimInr_17 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [elimInr_17, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
/-- 证明左端属于 smDep p _ K 1 k。 -/ theorem mvPolyMembership_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) : MvPolynomial.rename (elimInr_17 n) R ∈ smDep p _ K 1 k := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injectiveElimInr_5 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  rw [idlEqP, idlEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injectiveElimInr_5 n)]
  rfl
/-- 化简左端为 1。 -/ theorem powEqOne_6 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]
/-- 证明左端属于 smDep p _ K 1 1。 -/ theorem mvPolyMembership_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ^ p ^ (n - 1) ∈ smDep p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ∈ smDep p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine depIffSupp.2 fun a ha => le_of_eq ?_
    rw [depIffSupp2.1 (SuppWt.depMembership_12 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [natBd]
  have := powDep h1 (p ^ (n - 1))
  rwa [powEqOne_6 p hn] at this
/-- 证明 s ^ m ∈ submodAux_17 p K n x (m * a)。 -/ theorem powMemMul_9 (bGt : PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ submodAux_17 p K n x a) (m : ℕ) : s ^ m ∈ submodAux_17 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := bGt p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
/-- 给出 ε ^ M * (↑v⁻¹ * A) 的等价表达式。 -/ theorem powEqSum_2 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZImpl : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZImpl j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring
/-- 证明 (expBd ε i).coeff 0 非零。 -/ theorem expBoundNeZero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (expBd ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (expBd ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (expBd ε i) = _
    rw [expBd, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-- 证明条件 ArithCond_593。 -/ theorem bGtTrace : ArithCond_593 := by
  intro bGt trace expansion wittVectorConstantCoeff specIdentity N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine specIdentity γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β subringAux_16 c' hinj hD insertOnePoint hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) Ω).injective p
  have hunit : IsUnit (derivationAux_2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
  obtain ⟨hSubring_5, hSubring_3, hSubring_4, hArithActionEq⟩ := hWittVector_19 subringAux_16 insertOnePoint
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := derivationAux_2 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = derivationAux_2 (cc ∘ c') (cc ∘ x') := derivationEq_2 cc c' x'
  have hc0 : AevalCond_2 I (cc ∘ c') :=
    mvPolyAeval_2 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have hRatFuncEq_2 : derivationAux_2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncEq_2 h.1 h.2
  obtain ⟨carrierAux_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierAux_13 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefA, hexpAux⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  rw [hW] at hSubring_5 hSubring_3 hSubring_4
  have hCoeffEqSubring : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringAux_16 (.inl j) := fun j =>
    (hcoefA j j.2).trans (hSubring_5 j).symm
  have hDx : (derivationAux_2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hDx
  set Dv := hValEqOne.unit with hDv
  set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with natDegreeEval_2
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i) with evalAux_36
  have oneLeExpExp : ∀ i, evalDerivation c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalDerivation, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgIndependentGt : ∀ i w, χ 𝒜.D * EvalElimCondition i w = evalDerivation c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hWittVectorEqUnitSpec, natDegreeEval_2]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have hTrueEq : ∀ i, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalDerivation c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
    have := hWittVector_20 β hβ
    rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filter54 : cc β ≠ 0 := by rw [hβ']; exact ((Dv⁻¹ * wittVector_121).isUnit.map cc).ne_zero
  have hEvalEq_9 : ∀ i, cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', evalAux_36, Option.elim]
      calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : psIdl (ResGeo.PFC p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (elimInr_17 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have hSubmodDepEqBy_2 : R' ∈ smDep p _ (ResGeo.PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulDep (mvPolyMembership_13 p _ aevalCoeff_5) (mvPolyMembership_6 p _ hn none)
  have htRank : ∀ i, ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hCastSuccEq_2 : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R := fun i => by
    have h3 := hTrueEq i
    have h2 := hAlgIndependentGt i
    have h1 := oneLeExpExp i
    exact hR (Θ i) _ (EvalElimCondition i) h1 h2 h3
  have hy : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [htRank, hCastSuccEq_2 i, hEvalEq_9 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]
  have hPowEqSubring : ∀ i w, ε i ^ M * Z' i w = ∑ j, subringAux_16 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact powEqSum_2 wittVector_121 (ε i) _ _ _
        (hexpAux M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
    | some w =>
      exact powEqSum_2 Dv (ε i) _ _ _
        (hexpAux M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
  have key := tr p (ResGeo.PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringAux_16 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hCoeffEqSubring ⟨j, hj⟩⟩) hPowEqSubring hSubmodDepEqBy_2 hy
  have hTU : cc (∑ i, expBd ε i ^ E) * cc (subringAux_16 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfunAux : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => subringAux_16 (.inl j) :=
      funext hCoeffEqSubring
    rw [hfunAux, hArithActionEq, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := bGt p (ResGeo.PFC p) n (Base 𝒜.W.natDegree M ζ) Ω subringAux_16
  have hU : cc (subringAux_16 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submodAux_17 p (ResGeo.PFC p) n subringAux_16 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := powMemMul_9 bGt p (ResGeo.PFC p) n subringAux_16 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, powEqOne_6 p hn] at this
  refine ⟨cc (subringAux_16 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (subringAux_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (subringAux_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) *
            (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, expBd ε i ^ E) * cc (subringAux_16 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M40197 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 证明各维特分量所需的子模条件。 -/ private theorem gcongrAux (hL : PrimeCharPCond_2) {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)
/-- 由单调性得各维特分量所需的子模条件。 -/ private theorem gcongrAux_2 (hL : PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a :=
  gcongrAux hL h (Nat.cast_le.2 hc)
/-- 证明各维特分量所需的子模条件。 -/ private theorem wittVector_12 (c : ℝ) : OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
/-- 证明各维特分量所需的子模条件。 -/ private theorem castOne (hL : PrimeCharPCond_2) (l : η) : OfEquivEquivCond p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l
/-- 由单调性得各维特分量所需的子模条件。 -/ private theorem wittVector_27 (hL : PrimeCharPCond_2) (c : ℕ) (m : ℤ) : OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 证明各维特分量所需的子模条件。 -/ private theorem arithmeticFixedDegree (hL : PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c b) : OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 证明各维特分量所需的子模条件。 -/ private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2
/-- 证明各维特分量所需的子模条件。 -/ private theorem lenAux (hL : PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c' b) : OfEquivEquivCond p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb
/-- 证明有限和满足 OfEquivEquivCond 条件。 -/ private theorem sumMembership_4 (hL : PrimeCharPCond_2) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCond p K n x c (f i)) : OfEquivEquivCond p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCond p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h
/-- 归纳得各维特分量所需的子模条件。 -/ private theorem wittVectorSucc (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) (m : ℕ) :
    OfEquivEquivCond p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 证明各维特分量所需的子模条件。 -/ private theorem evalAux_3 (hL : PrimeCharPCond_2) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, OfEquivEquivCond p K n x c (q.coeff m)) (hθ : OfEquivEquivCond p K n x c θ) (hD : q.natDegree ≤ D) :
    OfEquivEquivCond p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm => gcongrAux_2 hL (lenAux hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'
/-- 证明各维特分量所需的子模条件。 -/ private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _
end Laws
section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}
/-- 由定义得 WittVector.constantCoeff a = a.coeff 0。 -/ private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl
/-- 证明 (a ^ m).coeff 0 = a.coeff 0 ^ m。 -/ private theorem coeffEq_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]
/-- 用维特向量映射定义 proj。 -/ private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)
/-- 取值为 WittVector.map (Pi.constRingHom (Fin N) Ω)。 -/ private abbrev wittVec3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)
/-- 证明 a.coeff j i = (proj i a).coeff j。 -/ private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]
/-- 证明 a = b。 -/ private theorem wEq_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]
/-- 证明 proj i (wittVec3 a) = a。 -/ private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVec3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 化简左端为 f i。 -/ private theorem projEq_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 给出 proj i ((q.map wittVec3).eval t) 的等价表达式。 -/ private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVec3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVec3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]
/-- 证明 (q.eval a).coeff 0 = (q.eval b).coeff 0。 -/ private theorem evalEq_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]
/-- 证明含维特坐标的等式。 -/ private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), wittVec3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9, WittVector.map_coeff]
  rfl
end Roots
/-- 化简左端为 z。 -/ private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring
/-- 证明条件 ArithCond_121。 -/ theorem succPosHaveI : ArithCond_121 := by
  intro hL hR hC hP N M n k hn
  obtain ⟨c₂, hc₂⟩ := hR N 2 n
  obtain ⟨c₄, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpAux η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z a R y hw hx hZImpl aevalCoeff_5 hy
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : Fin N → Ω, v = fun i => (expBd ε i).coeff 0 := ⟨_, rfl⟩
  have hMulEq_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvAux, hd, he, expBd, ← hg, WittVector.mul_coeff_zero]
  have hv0Aux : ∀ i, v i ≠ 0 := fun i => by rw [hvAux]; exact hw i
  have hd0Aux : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodA⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]; exact mul_inv_cancel₀ (hv0Aux i)
  have hcoefA : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) → ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) ((g.map wittVec3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVec3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : OfEquivEquivCond p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_27 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using lenAux hL (hcoefA F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVec3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVec3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) → (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        OfEquivEquivCond p K n F ((N + 1) * 1 : ℕ) (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)) :=
    fun F heAux hF => evalAux_3 hL _ _ (hWittVector_3 F hF) heAux hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact evalEq_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e) * WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulEq_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVec3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne hL none
  have hGenEq_2 : ∀ l, OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (wittVec3 (x l)) := fun l => castOne hL (some l)
  have hWittVectorEqGen_2 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := castOne hL none
  have hWittVectorEqGen_3 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne hL (some none)
  have hWittVectorEqCastOne : ∀ l, OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (wittVec3 (x l)) := fun l => castOne hL (some (some l))
  have hv₁ : OfEquivEquivCond p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenAux hL (hWittVector F₁ hWittVectorEqGen hGenEq_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrAux_2 hL h (by omega)
  set submonoidAux_6 := ((derivative g).map wittVec3).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with poly118
  have hI : OfEquivEquivCond p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidAux_6 :=
    gcongrAux_2 hL (lenAux hL (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne) hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidAux_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [poly118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodA]
    rw [hMulEq_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Aux i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixEq_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixEq_4, WittVector.coeff_mk, he]
  have hDerivativeEq_5 : (((derivative g).map wittVec3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixEq_4, projEq_9, hd]
  have hInfinitePlace : OfEquivEquivCond p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVec3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrAux_2 hL (hcoefA F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wEq_3 fun i => ?_
      rw [projEqEval, hMatrixEq_4, projEq_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeEq_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]
      rw [hMulEq_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Aux i)]
    · rw [hε0]; exact gcongrAux_2 hL hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrAux_2 hL (lenAux hL hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVec3 (x (a w j)) * submonoidAux_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 := fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, OfEquivEquivCond p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : OfEquivEquivCond p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc hL hInfinitePlace M
    have hB : OfEquivEquivCond p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), wittVec3 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithmeticFixedDegree_4 hL (sumMembership_4 hL _ _ fun j _ => gcongrAux_2 hL
        (lenAux hL (hWittVectorEqCastOne _) (wittVectorSucc hL hInfinitePlace (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : OfEquivEquivCond p K n F₂ (1 + M * (N + 2) : ℕ) (∑ j : Fin (M + 1), wittVec3 (x (a w j)) * submonoidAux_6 ^ (j : ℕ)) :=
      sumMembership_4 hL _ _ fun j _ => gcongrAux_2 hL (lenAux hL (hWittVectorEqCastOne _) (wittVectorSucc hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (wittVectorCoeff_6 ^ M) * X + C (-(∑ j : Fin (M + 1), wittVec3 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidAux_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithmeticFixedDegree hL ?_ ?_
      · split_ifs
        · exact gcongrAux_2 hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrAux_2 hL hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wEq_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixEq_4, hZModEqSubgroup, projEq_9, projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffEq_31, coeffEq_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrAux_2 hL (wittVectorTeichmuller_2 hΨ) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrAux_2 hL (wittVectorTeichmuller_2 (wittVectorSucc hL hI M)) (Nat.le_add_left _ _)
  have hSubringZModEq : ev K (fun _ : ζ => n) subringZMod R = fun _ => y := funext fun i => by
    show Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ submodAux_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModEq] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclAux := hC p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffEq_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, wittVectorEqCoeff_9, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := hP p K n N η Ω x e _ hn hCoeffEq_4 _ hclAux
  have h1 : (∑ i, expBd ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← wittVectorEqCoeff_9, map_sum]; simp only [map_pow, wittVectorEqCoeff_9, hvAux]
  have key : (∑ i, expBd ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M67324 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
section bGt
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 证明 (submodAux_17 p K n x) 单调。 -/ theorem monotoneAux_3 : Monotone (submodAux_17 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans hab
/-- 证明 algebraMap K S c ∈ submodAux_17 p K n x 0。 -/ theorem algebraMapMemSubmod_2 (c : K) : algebraMap K S c ∈ submodAux_17 p K n x 0 := by
  classical
  refine ⟨C c, depIffSupp.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [idlEqP]
    · exact absurd rfl hd
  · simp
/-- 证明 (1 : S) ∈ submodAux_17 p K n x 0。 -/ theorem submodZeroMemMem : (1 : S) ∈ submodAux_17 p K n x 0 := by
  simpa using algebraMapMemSubmod_2 p K n x 1
/-- 证明 y * z ∈ submodAux_17 p K n x (a + b)。 -/ theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submodAux_17 p K n x a) (hz : z ∈ submodAux_17 p K n x b) :
    y * z ∈ submodAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 归纳得 y ^ e ∈ submodAux_17 p K n x (e * a)。 -/ theorem powMemMul {a : ℝ} {y : S} (hy : y ∈ submodAux_17 p K n x a) (e : ℕ) :
    y ^ e ∈ submodAux_17 p K n x (e * a) := by
  induction e with
  | zero => simpa using submodZeroMemMem p K n x
  | succ e ih =>
    have h := mulMemAdd p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring
/-- 证明 aeval g P ∈ submodAux_17 p K n x k。 -/ theorem mvPolyMemSubmod {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submodAux_17 p K n x (u v))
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
/-- 证明给定元素属于指定的滤过层。 -/ theorem depMembership_6 (v : inrE fun _ : η => n) : (X v : psIdl K fun _ : η => n) ∈ smDep p (fun _ : η => n) K 1 (natBd p v) :=
  depIffSupp.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [idlEqP, Finsupp.weight_single]
/-- 证明各维特分量所需的子模条件。 -/ theorem oneMulDepMembership (l : η) : OfEquivEquivCond p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, depMembership_6 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩
/-- 证明各维特分量所需的子模条件。 -/ theorem wittVector_40 (m : ℤ) : OfEquivEquivCond p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebraMapMemSubmod_2 p K n x _
/-- 用幂定义 submodAux_268。 -/ def submodAux_268 : WVD.MulSubgroups S where
  F z := (submodAux_17 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using submodZeroMemMem p K n x
  mul := fun ha hb => by
    have h := mulMemAdd p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h
/-- 给出 OfEquivEquivCond p K n x c a 的充要条件。 -/ theorem submodIff_48 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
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
/-- 证明条件 PrimeCharPCond_2。 -/ theorem monotoneWittVector : PrimeCharPCond_2 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨monotoneAux_3 p K n x, submodZeroMemMem p K n x, fun a b y z => mulMemAdd p K n x,
    oneMulDepMembership p K n x, wittVector_40 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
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
    · have hw : Finsupp.weight (fun v : inrE fun _ : η' => n => (c : ℝ) * natBd p v) d = c * idlEqP p 1 d := by
        rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (depIffSupp.1 hQ d hd) (Nat.cast_nonneg c)
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M65150 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial
namespace HasseDerivOneHasseDerivMapTheory
section Algebra
variable {S : Type} [CommRing S]
/-- 证明 d * β = coeffEqSign。 -/ theorem mulEq_623 {d w b t β coeffEqSign : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * coeffEqSign) : d * β = coeffEqSign :=
  hD.mul_left_cancel (by linear_combination d * h)
/-- 证明 d * Z = c * P * u ^ j。 -/ theorem mulEqPow_37 {d w b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)
/-- 证明 coeffEqSign * Z = c * P * u ^ j。 -/ theorem mulEqPow_39 {d w b' coeffEqSign t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * coeffEqSign) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * coeffEqSign) * t * Z = d * w ^ (K - j) * b' * t * c * P) : coeffEqSign * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination coeffEqSign * h - (d * b' * coeffEqSign * t * c * P * w ^ (K - j)) * hq + (d * b' * coeffEqSign * t * c * P * u ^ j) * hK)
/-- 证明 Z = g * u ^ e。 -/ theorem zEqPow_2 {d w b t u Z g : S} {K e : ℕ} (hELeK : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w hELeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)
/-- 证明 t * (u ^ N) ^ m * Z = 1。 -/ theorem powEqOne_20 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)
/-- 给出 a * c ^ (e - 1) * u ^ e 的等价表达式。 -/ theorem powEq_338 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring
/-- 证明 g * u ^ e = g * w ^ j * u ^ N。 -/ theorem powEq_318 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq
/-- 证明含有限和的等式。 -/ theorem rangeEq_92 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2
/-- 给出 φ (MvPolynomial.aeval g τ) 的等价表达式。 -/ theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ
end Algebra
/-- 用多元多项式定义 mvPId12。 -/ def mvPId12 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom
variable {γ σ ν : Type}
/-- 用多元多项式定义 mvPolyAux_212。 -/ def mvPolyAux_212 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPId12 γ σ ν) (MvPolynomial.X (.inr (.inr none)))
/-- 证明含导子的等式。 -/ theorem derivationEq_64 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (derivationAux_2 c x).comp (mvPId12 γ σ ν) = derivationAux_2 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [derivationAux_2, mvPId12])
    (fun i => by rcases i with g | l <;> simp [derivationAux_2, mvPId12])
/-- 给出 derivationAux_2 c x (mvPolyAux_212 a) 的等价表达式。 -/ theorem derivationEq_65 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    derivationAux_2 c x (mvPolyAux_212 a) = (a.map (derivationAux_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvPolyAux_212, hom_eval₂, derivationEq_64, eval_map]
  congr 1
  simp [derivationAux_2]
/-- 给出 evalDerivation c x 0 (C a) 的等价表达式。 -/ theorem evalDerivationEqDerivation_2 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalDerivation c x 0 (C a) = derivationAux_2 c x a :=
  eval₂_C _ _
variable {ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
/-- 取值为 mvPolyAux_212 (derivative 𝒜.W)。 -/ def mvPolyAux_106 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvPolyAux_212 (derivative 𝒜.W)
/-- 取值为 𝒜.W.natDegree + M + 1。 -/ def eeA : ℕ := 𝒜.W.natDegree + M + 1
/-- 用次数定义 mvPolyAux_218。 -/ def mvPolyAux_218 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvPolyAux_212 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvPolyAux_212 𝒜.W ^ (𝒜.W.natDegree - j - 1)
/-- 用代入值定义 mvPolyAux_226。 -/ def mvPolyAux_226 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
/-- 用有限和定义 mvPolyAux_213。 -/ def mvPolyAux_213 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
    (mvPolyAux_226 𝒜 τ).coeff k * (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolyAux_226 𝒜 τ).natDegree - k)
/-- 将左端的多项式次数写成右端的代入值。 -/ theorem derivationEqMvPoly_4 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * derivationAux_2 c x (mvPolyAux_106 𝒜) = 1) :
    derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => derivationAux_2 c x (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * derivationAux_2 c x (mvPolyAux_106 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := mvP7 (eval₂RingHom (derivationAux_2 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
          derivationAux_2 c x ((mvPolyAux_226 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvPolyAux_213, map_sum]
        simp only [map_mul, map_pow]
        exact rangeEq_92 _ _ _ _ hs
    _ = (mvPolyAux_226 𝒜 τ).eval₂ (derivationAux_2 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvPolyAux_226, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]
variable [Fintype φ]
/-- 取值为 ∏ f, mvPolyAux_212 (𝒜.β f)。 -/ def mvPolyAux_285 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvPolyAux_212 (𝒜.β f)
/-- 用幂定义 valuationEqSubring。 -/ def valuationEqSubring : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ
/-- 按构造子分别给出 ackBd 的值。 -/ def ackBd (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - (𝒜.W.natDegree - j)) * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ *
      mvPolyAux_218 𝒜 j
  | .inr (.inl (some i, j)) => mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.z f i)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.β f)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 *
      (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
/-- 用赋值定义 algMap。 -/ def algMap : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := valuationEqSubring 𝒜 M τ
  W := X
  z f w := C (ackBd 𝒜 M τ f w)
  β f := C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))
  monic := monic_X
/-- 证明条件 ElimInrH 𝒜 M τ (algMap 𝒜 M τ)。 -/ theorem valuesDsimp : ElimInrH 𝒜 M τ (algMap 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (derivationAux_2 c x (valuationEqSubring 𝒜 M τ)) := hD
    simp only [valuationEqSubring, map_mul, map_pow] at hD'
    have hIsUnitOfMulIsUnitLeftEq := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left hIsUnitOfMulIsUnitLeftEq
    have hb := isUnit_of_mul_isUnit_right hIsUnitOfMulIsUnitLeftEq
    have hd := isUnit_of_mul_isUnit_left hDistBound_9
    have hw := (isUnit_pow_iff (by unfold eeA; omega : eeA 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have htRank : ∀ a, (a.map (derivationAux_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) = derivationAux_2 c x (mvPolyAux_212 a) :=
      fun a => (derivationEq_65 c x a).symm
    have hχ : ∀ q, derivationAux_2 c (x ∘ Sum.map id some) q = derivationAux_2 c x (mvPId12 γ σ ν q) :=
      fun q => (RingHom.congr_fun (derivationEq_64 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, htRank]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (derivationAux_2 c x (mvPolyAux_212 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvPolyAux_212 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [htRank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * β =
          evalDerivation c x 0 (C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))) := hβ
      rw [evalDerivationEqDerivation_2] at h
      simp only [valuationEqSubring, map_mul, map_pow] at h
      rw [hχ, htRank]
      exact mulEq_623 hD' h
    have h : ∀ w, derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * Z w = derivationAux_2 c x (ackBd 𝒜 M τ f w) := fun w => by
      have h' : derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * Z w = evalDerivation c x 0 (C (ackBd 𝒜 M τ f w)) := hZImpl w
      rwa [evalDerivationEqDerivation_2] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = derivationAux_2 c x (mvPolyAux_218 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      exact zEqPow_2 (by unfold eeA; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hAddLeN := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, htRank, mvPolyAux_218, map_mul, map_pow, map_neg, map_one]
      exact powEq_338 (by omega)
    · have hJLeM := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, htRank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_37 (by unfold eeA; omega) hD' hu hj
    · have hJLeM := j.isLt
      have hsplit : derivationAux_2 c x (mvPolyAux_285 𝒜) =
          derivationAux_2 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) *
            derivationAux_2 c x (mvPolyAux_212 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvPolyAux_285, ← Finset.prod_erase_mul Finset.univ (fun g => mvPolyAux_212 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2Aux := hD'
      rw [hsplit] at hD2Aux
      simp only [hasseDeriv_map, htRank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_39 (by unfold eeA; omega) hD2Aux hu hj
    · have hj := h (.inr (.inr ()))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree := by
        rw [derivationEqMvPoly_4 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hAddLeN := j.isLt
        rw [hY j, map_mul, map_pow]
        exact powEq_318 hu (by omega)
      rw [hτ]
      exact powEqOne_20 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show derivationAux_2 c x (valuationEqSubring 𝒜 M τ) ≠ 0
    have hw : derivationAux_2 c x (mvPolyAux_106 𝒜) ≠ 0 := by
      rw [mvPolyAux_106, derivationEq_65, ← derivative_map]
      exact hW'
    have hAlgebraMapCoeff : derivationAux_2 c x (mvPolyAux_212 𝒜.W) = 0 := by
      rw [derivationEq_65]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * derivationAux_2 c x (mvPolyAux_106 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1Aux : mvPolyAux_212 (derivative 𝒜.W) = mvPolyAux_106 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, derivationAux_2 c x (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hAddLeN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * derivationAux_2 c x (mvPolyAux_106 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvPolyAux_218, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1Aux, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(derivationAux_2 c x (mvPolyAux_106 𝒜) * derivationAux_2 c x (mvPolyAux_106 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvPolyAux_218, map_mul, map_pow, hAlgebraMapCoeff, zero_pow h1, mul_zero, zero_mul]
    have ht : derivationAux_2 c x (mvPolyAux_213 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := derivationEqMvPoly_4 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => derivationAux_2 c x (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : derivationAux_2 c x (mvPolyAux_285 𝒜) ≠ 0 := by
      rw [mvPolyAux_285, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [derivationEq_65]; exact hβ f
    have hd : derivationAux_2 c x (mvPId12 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, derivationEq_64]
      exact hD0
    simp only [valuationEqSubring, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht
end HasseDerivOneHasseDerivMapTheory
/-- 证明条件 MvPolyNatDegreeCond_2。 -/ theorem valuesDsimp_2 : MvPolyNatDegreeCond_2 := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨HasseDerivOneHasseDerivMapTheory.algMap 𝒜 M τ, HasseDerivOneHasseDerivMapTheory.valuesDsimp 𝒜 M τ⟩
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M60047 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime]
/-- 证明两组条件等价。 -/ private theorem wittIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (derivationAux_2 c x P) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (derivationAux_2 c x) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 证明两侧 truncate 的值相同。 -/ private theorem wittVectorEq_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (derivationAux_2 c x P) = WittVector.truncate n (derivationAux_2 c x' P) := by
  have e : (WittVector.truncate n).comp (derivationAux_2 c x) = (WittVector.truncate n).comp (derivationAux_2 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2, h]
  exact RingHom.congr_fun e P
/-- 给出 WittVector.truncate n a 的等价表达式。 -/ private theorem wittVectorEq_35 {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]
/-- 化简左端为 WittVector.map (algebraMap K C) w。 -/ private theorem wittVectorEq_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqDerivation_2 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (derivationAux_2 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      derivationAux_2 (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [wittVectorEqDerivation]
  simp only [wittVectorEq_17]
/-- 给出 evalDerivation c x 0 a 的等价表达式。 -/ private theorem evalDerivationEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalDerivation c x 0 a = derivationAux_2 c x (a.coeff 0) := by
  rw [evalDerivation, Polynomial.eval₂_at_zero]
/-- 证明 ev K dep z Q = ev K dep z' Q。 -/ private theorem evalId5L {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : Pt p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : psIdl K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : inrE dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]
/-- 化简左端为 f (ev K dep z Q)。 -/ private theorem aevalEq_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : psIdl K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]
/-- 给出 ev K dep z (MvPolynomial.X v) 的等价表达式。 -/ private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : inrE dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _
/-- 证明 ev K dep (aevalId p dep K) Q = Q。 -/ private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : psIdl K dep) : ev K dep (aevalId p dep K) Q = Q := by
  have h : (fun v : inrE dep => (aevalId p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [aevalId, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]
/-- 证明两侧 truncate 的值相同。 -/ private theorem wittVectorEq_24 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) {S : Type}
    [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) x : _ →+* S)
        (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)) (c g))
          (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)) := by
  rw [wittVectorEqDerivation_2]
  apply wittVectorEq_30
  intro l
  rw [wittIffCoeff]
  intro j hj
  simp [WittVector.map_coeff, aevalId, hj]
  exact (depEqCoeff (K := ResGeo.PFC p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm
/-- 证明条件 PrimeWittVectorCond。 -/ theorem baseChangeToAffine : PrimeWittVectorCond := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : psIdl (ResGeo.PFC p) (fun _ : σ ⊕ ν => n),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittIffCoeff.1 (wittVectorEq_24 n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S),
      evalDerivation c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, evalDerivation, Polynomial.eval₂_X] at h
  by_cases h0 : logDetGt = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have hpowA := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowA
  haveI : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n) (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away logDetGt) hpowA
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) := Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))
  let c₀ := fun g => WittVector.map (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)) (c g)
  have hDerivationEq : (derivationAux_2 c₀ x₀ 𝒜.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (wittVectorEqDerivation_2 i₀ c (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := derivationAux_2 c₀ x₀ 𝒜.D) (by rw [hDerivationEq, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = derivationAux_2 c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : Pt p ζ (Localization.Away logDetGt) := fun i => ↑u⁻¹ * derivationAux_2 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away logDetGt) := ↑u⁻¹ * derivationAux_2 c₀ x₀ ((𝒜.β f).coeff 0)
  have dependsOnAux_13 : ∀ i, derivationAux_2 c₀ x₀ 𝒜.D * Z₀ i = derivationAux_2 c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : derivationAux_2 c₀ x₀ 𝒜.D * β₀ = derivationAux_2 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  letI alg : Algebra (ResGeo.PFC p) Ω₀ := (ι₀.comp (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResGeo.PFC p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := hInjectiveEqAlgebraMap_2
  have hSpecNeWittVector : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have htRank : ∀ Q, ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [aevalEq_11]
    show j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))) Q) = _
    rw [aevalEq_11, depEqQ]
  have hinj : Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hMulLeAdd ((htRank a).symm.trans (hab.trans (htRank b))))
  have hDerivationGtWittVector : (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g)) (Pt.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationEq]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (Pt.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (Pt.map (j₀ : _ →+* Ω₀) Z₀) hinj hDerivationGtWittVector
    (fun i => by (rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnAux_13 i, map_mul]) <;> rfl)
    (by (rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀, ← map_mul]) <;> rfl)
  unfold submodAux_17 at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (ResGeo.PFC p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) (fun _ : ζ => n) Z₀ R := by
    apply hMulLeAdd
    have e₁ := aevalEq_11 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := aevalEq_11 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD hMonic hZImpl hβ
  obtain rfl := hΘ S _ x Θ hMonic
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
  let hMap_299 := ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S := IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := fun a => IsLocalization.lift_eq _ a
  have finsuppSingle_55 : ∀ r, ψ (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt) r) = algebraMap (ResGeo.PFC p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n), hψ]
    exact hMap_299.commutes r
  let hMap_302 : Localization.Away logDetGt →ₐ[ResGeo.PFC p] S := { ψ with commutes' := finsuppSingle_55 }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    intro l
    rw [wittIffCoeff]
    intro j hj
    have hu : (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalId, hj]
    show _ = hMap_302 (i₀ ((aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g))
      (Pt.map (hMap_302 : _ →+* S) x₀) P = WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 hMap_302 c x₀ P).symm
  have htrAux : ∀ P, WittVector.truncate n (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact wittVectorEq_30 n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ 𝒜.D) * WittVector.map (hMap_302 : _ →+* S) (Z₀ i) =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnAux_13 i]
    exact wittVectorEq_35 n hD (htrAux 𝒜.D) (htrAux _) ((hZImpl i).trans (evalDerivationEqDerivation _ _ _)) h'
  have hWittVecE : WittVector.truncate n β = WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) β₀) := by
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ 𝒜.D) * WittVector.map (hMap_302 : _ →+* S) β₀ =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact wittVectorEq_35 n hD (htrAux 𝒜.D) (htrAux _) (hβ.trans (evalDerivationEqDerivation _ _ _)) h'
  have e := congrArg hMap_302 hE
  rw [map_mul, map_pow, ← aevalEq_11 (fun _ : σ => n) hMap_302, ← aevalEq_11 (fun _ : ζ => n) hMap_302] at e
  rw [wittIffCoeff.1 hWittVecE 0 hn,
    evalId5L (K := ResGeo.PFC p) _ (fun l j hj => wittIffCoeff.1 (hx (.inl l)) j hj),
    evalId5L (K := ResGeo.PFC p) _ (fun i j hj => wittIffCoeff.1 (hZS i) j hj)]
  exact e
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M24940 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
/-- 化简左端为 e * natBd p w。 -/ theorem finsuppEqMul_5 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : inrE dep) (e : ℕ) :
    idlEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natBd p w := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 给出代入值的等价表达式。 -/ theorem depEqCoeff_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : inrE dep) (e : ℕ) (a : ProjH dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) = (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) = monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]
/-- 归纳得所列各项维特向量条件。 -/ theorem elimEq_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S]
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
          _ = _ := congrArg (fun t => u ^ m * t) (depEqCoeff_4 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, finsuppEqMul_5, hd]
        simp only [natBd, id]
        ring
/-- 证明条件 PrimeCharPCond_41。 -/ theorem submodMemMap : PrimeCharPCond_41 := by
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
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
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
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : η => n) K 1 (idlEqP p 1 b) := depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1, depIffSupp.2 fun a' ha' => ?_, by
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

/- P.M67488 -/
section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 化简左端为 0。 -/ theorem wittVectorEqZero_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)
/-- 化简左端为 z.coeff 0。 -/ theorem wittVectorEqCoeff_21 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0
/-- 给出 y * (⇑WittVector.verschiebung)^[j] d 的等价表达式。 -/ theorem wittVectorEq_78 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]
/-- 化简左端为 y.coeff 0 ^ p ^ j。 -/ theorem wittVectorEqCoeff_14 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 用维特向量定义 mvPowerSeries_5。 -/ def mvPowerSeries_5 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0
/-- 用系数定义 wittVector_29。 -/ def wittVector_29 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i
/-- 由外延性得 mvPowerSeries_5 a j + wittVector_29 a j = a。 -/ theorem wittVectorEqA (a : WittVector p S) (j : ℕ) : mvPowerSeries_5 a j + wittVector_29 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
/-- 给出 wittVector_29 a j 的等价表达式。 -/ theorem wittVectorEq_52 (a : WittVector p S) (j : ℕ) :
    wittVector_29 a j = (⇑WittVector.verschiebung)^[j] ((wittVector_29 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVector_29, WittVector.coeff_mk, hi]
/-- 化简左端为 y.coeff j + e.coeff 0。 -/ theorem wittVectorEqCoeff_4 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      mvPowerSeries_5 y j + (⇑WittVector.verschiebung)^[j] ((wittVector_29 y j).shift j + e) := by
    rw [iterate_map_add, ← wittVectorEq_52, ← add_assoc, wittVectorEqA]
  rw [hsum, WittVector.coeff_add_of_disjoint, wittVectorEqCoeff_21, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (wittVectorEqZero_2 _ hi)
    · exact Or.inl (by simp [mvPowerSeries_5, WittVector.coeff_mk, hi])
/-- 证明 (f.eval a).coeff 0 = (f.eval b).coeff 0。 -/ theorem evalEq_78 (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]
/-- 给出 (g.eval θ).coeff j 的等价表达式。 -/ theorem evalEq_46 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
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
  have hw : ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hValueNonneg, mul_zero, add_zero]
    exact evalEq_78 _ (by simp [mvPowerSeries_5, WittVector.coeff_mk, hj])
  rw [key, wittVectorEqCoeff_4, WittVector.mul_coeff_zero, wittVectorEqCoeff_14, hd, hw]
end Witt
/-- 按构造子分别给出 natDegreeMvPoly 的值。 -/ def natDegreeMvPoly (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * natDegreeMvPoly G c j
/-- 证明 (natDegreeMvPoly G c) 单调。 -/ theorem monotoneAux_14 (G c : ℕ) : Monotone (natDegreeMvPoly G c) :=
  monotone_nat_of_le_succ fun j => by
    show natDegreeMvPoly G c j ≤ 2 * c + (G + 1) * natDegreeMvPoly G c j
    nlinarith [Nat.zero_le (natDegreeMvPoly G c j), Nat.zero_le G]
/-- 证明条件 PrimeCharPCond_123。 -/ theorem huSubsingletonOrNontrivial_3 (hs : PrimeCharPCond_2) : PrimeCharPCond_123 := by
  intro G c n
  refine ⟨natDegreeMvPoly G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByEq_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCond p K n x a z → OfEquivEquivCond p K n x b z := by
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
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ submodAux_17 p K n x a → ∀ m : ℕ, y ^ m ∈ submodAux_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, OfEquivEquivCond p K n x C (f k)) →
      OfEquivEquivCond p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCond p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1) (hWittVectorEq_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submodAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powerInvariant_J h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submodAux_17 p K n x (natDegreeMvPoly G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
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
          exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c (show l ≤ i by omega)) (ih l hli hl)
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
      have naturalAux_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [naturalAux_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPoly G c i) ≤ natDegreeMvPoly G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPoly G c i
        nlinarith [Nat.zero_le (natDegreeMvPoly G c i)]
      calc _ = ((c + (c + G * natDegreeMvPoly G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c hj.le) (main j hj)
/-- 证明条件 PrimeCharPCond_123。 -/ theorem arithmeticAux_206 : PrimeCharPCond_123 := huSubsingletonOrNontrivial_3 monotoneWittVector
end Arithmetic.V.UniformlyEncardCond
end

end
