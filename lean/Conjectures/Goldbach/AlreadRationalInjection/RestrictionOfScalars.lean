import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds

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
限制标量，将数域中的数据转回有理数。
-/

/- P.M09399 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 要求所需的θ存在。 -/
def NumFieldFinrankCond_95 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), NumFieldPolyRankNullData F d θ f Δ co
/-- 要求所需的Nf存在。 -/
def NumFieldPolyCond_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))
/-- 要求所需的ρ'存在。 -/
def NumFieldPolyCond_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, intHt ((ρ' q).coeff a) ≤ B + kappa1 d k * logDiscr_7 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))
/-- 要求所需的σ存在。 -/
def NumFieldPolyCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))
/-- 要求所需的p存在。 -/
def NumFieldPolyCond_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    NumFieldPolyRankNullData F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, intHt ((ρ' q).coeff a) ≤ J / (((Q + 1) * blockSize k : ℕ) : ℝ) + kappa1 d k * logDiscr_7 F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * blockSize k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * blockSize k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ blockSize k < p ∧
      NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2)
/-- 要求NullSubfieldCond_5。 -/
def NumFieldPolyCond_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2) →
    NullSubfieldCond_5 p n s k σ z ρ u g τ γ
end Arithmetic
end
end

/- P.M12133 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
/-- 要求所需的θ存在。 -/
def NumFieldFinrankCond_201 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F
/-- 要求所需的f存在。 -/
def NumFieldFinrankCond_205 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
/-- 要求所需的Δ存在。 -/
def NumFieldPolyCond_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)
/-- 要求intHt的上界。 -/
def NumFieldPolyCond_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    Δ ≠ 0 → intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, intHt (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
/-- 要求该结论。 -/
def ArithCond_298 : Prop := NumFieldFinrankCond_201 → NumFieldFinrankCond_205 → NumFieldPolyCond_10 → NumFieldPolyCond_12 → NumFieldFinrankCond_95
end Arithmetic
end
end

/- P.M93498 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 要求属于smDep2。 -/
def PrimeWittVectorCond_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : ProjH (fun _ : ι × Fin d => n)),
    wittVectorAevalEq_2 p K ι d n c (monomial a 1) ∈ smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (idlEqP p (fun q => ω q.1) a)
/-- 要求ev恒等式。 -/
def PrimeWittVectorCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : Pt p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittVectorAevalEq_2 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))
/-- 要求wittVectorAevalEq_2恒等式。 -/
def PrimeCharPCond_112 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittVectorAevalEq_2 p K ι d n c (grpOver p (fun _ : ι × Fin d => n) K (X q)) =
      grpOver p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))
/-- 要求null的上界。 -/
def PrimeCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → psIdl K fun _ : ν => n),
    (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν => n) K 1 k' ⊓ smDep p (fun _ : ν => n) K τ' (γ' j)) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s
/-- 要求交的上界。 -/
def PrimeSubmodDepCond_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ γ ≤
      smDep p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)
/-- 要求sm15的上界。 -/
def PrimeWittVectorCond_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : Pt p (κ × Fin d) (psIdl K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k r'
/-- 要求系数恒等式。 -/
def NumFieldPolyCond_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))).coeff j
/-- 要求和式恒等式。 -/
def NumFieldPolyCond_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf
/-- 要求NumFieldPolyCond_15。 -/
def PrimeCondCond_17 : Prop :=
  PrimeWittVectorCond_23 → PrimeWittVectorCond_25 → PrimeCharPCond_112 → PrimeCond_25 → PrimeSubmodDepCond_5 → PrimeWittVectorCond_33 → NumFieldPolyCond_13 → NumFieldPolyCond_21 → NumFieldPolyCond_15
/-- 要求所需的α存在。 -/
def PrimePolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : ResGeo.PFC p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (ResGeo.PFC p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a
/-- 要求NumFieldPolyCond_11。 -/
def ArithCond_316 : Prop := PrimePolyCond_4 → NumFieldPolyCond_11
end Arithmetic
end
end

/- P.M37527 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial
/-- 改写后证明求值恒等式。 -/
theorem aevalEqCoeff_4 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明求值恒等式。 -/
theorem exteriorPowerEqPowersetCard (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aevalEqCoeff_4 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 分情形证明两项为零。 -/
theorem rEqZero_5 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := exteriorPowerEqPowersetCard d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 由整数约束推出该结论。 -/
theorem fDvdR (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  rw [← modByMonic_eq_zero_iff_dvd hmonAux]
  refine rEqZero_5 d θ b hb _ (hdegAux ▸ natDegree_modByMonic_lt R hmonAux hf1) ?_
  have e : (Polynomial.modByMonic R f) + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ ((Polynomial.modByMonic R f)) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm
/-- 由this.symm推出求值恒等式。 -/
theorem polynomialEq_6 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm
/-- 用外延性验证两项恒等式。 -/
theorem xEqY_64 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtPow_4 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => xEqY_64 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
/-- 用反证法证明minpoly恒等式。 -/
theorem minpolyEqAeval (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegAux]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (hmonAux.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aevalEqCoeff_4 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_738 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ ((Polynomial.modByMonic p f)) = aeval θ p := by
  have e : (Polynomial.modByMonic p f) + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]
/-- 组合各分量定义powerBasisAux_2。 -/
def powerBasisAux_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hdpImpl⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp
/-- 由powerBasisAux_2推出powerBasisAux_2恒等式。 -/
theorem powerBasisEqPow_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (a : Fin d) : (powerBasisAux_2 d θ hind hd hdpImpl).basis a = θ ^ (a : ℕ) :=
  (powerBasisAux_2 d θ hind hd hdpImpl).basis_eq_pow a
/-- 改写后证明判别式恒等式。 -/
theorem discrEqFinrank (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisAux_2 d θ hind hd hdpImpl).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (powerBasisAux_2 d θ hind hd hdpImpl).gen = θ := rfl
  rw [hg, minpolyEqAeval d θ hind f hmonAux hdegAux hf, derivative_map, aeval_map_algebraMap]
/-- 由整数约束推出所需的v存在。 -/
theorem mulEqSum_26 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, hf]; rfl
  have hg : IsIntegral ℤ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hlt : ((Polynomial.modByMonic p f)).natDegree < d := hdegAux ▸ natDegree_modByMonic_lt p hmonAux hf1
  refine ⟨fun a => ((Polynomial.modByMonic p f)).coeff a, ?_⟩
  rw [← aevalEqCoeff_4 θ d _ hlt]
  apply xEqY_64
  rw [polynomialEq_6, aevalEq_738 (θ : F) f hFMemIntermediateField p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp
/-- 逐点定义matrixAux_744。 -/
def matrixAux_744 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f)).coeff i
/-- 用外延性验证所需的N存在。 -/
theorem norm2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := powerBasisEqPow_2 d θ hind hd hdpImpl
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hM : Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)) =
      (matrixAux_744 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f)).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f)) := by
      rw [aevalEq_738 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f)).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) hmonAux hf1
      omega
    rw [e]
    refine (exteriorPowerEqPowersetCard d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)))
        ((matrixAux_744 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (powerBasisAux_2 d θ hind hd hdpImpl).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have hdetAux : (((matrixAux_744 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (powerBasisAux_2 d θ hind hd hdpImpl).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (matrixAux_744 d f)
  have hLtAux_10 : (matrixAux_744 d f).det = (-1) ^ d * (matrixAux_744 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) +
      C ((matrixAux_744 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (matrixAux_744 d f).charpoly
    have : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) +
        C ((matrixAux_744 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := fDvdR d θ _ hb f hmonAux hdegAux hdpImpl hf _ hR
  refine ⟨(matrixAux_744 d f).det, hdetAux, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (matrixAux_744 d f).charpoly).comp (derivative f)), ?_⟩
  rw [hLtAux_10, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg
/-- 由整数约束推出共轭绝对值的上界。 -/
theorem houseLePow_7 (d : ℕ) (θ : F) (f : ℤ[X]) (hdegAux : f.natDegree = d) (hdpImpl : 0 < d) (M : ℝ) (hM0Aux : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (exp149 : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aevalEqCoeff_4 θ d _ hlt]
  refine (scaleRootsIffEval _ _).trans ?_
  have htermA : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (houseBound_3 _ _).trans ?_
    apply mul_le_mul _ _ (houseNonneg _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) hM0Aux
    · refine (hpowA _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (houseNonneg _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ exp149 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => htermA a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp
/-- 借助单调性证明Algebra.norm的上界。 -/
theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
/-- 改写后证明系数的上界。 -/
theorem evalLeMax (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (hminAux : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hminAux, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)
/-- 由多项式不等式推出intHt的上界。 -/
theorem powBoundAux_1618 (d : ℕ) (hdpImpl : 0 < d) (N : ℤ) (H X : ℝ) (exp149 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    intHt N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpImpl
  have hd0Aux : (d : ℝ) ≠ 0 := by positivity
  have hH0 : H ≠ 0 := by positivity
  have hM0Aux : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hH0) (by norm_num)
  have hMdImpl : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero hM0Aux hd0Aux
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ hH0
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero hMdImpl hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ exp149
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have e3A : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ exp149
    have e4 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have e5 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le e4 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le e5 e3A)
  unfold intHt
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul hd0Aux hX1, Real.log_mul hMdImpl hP, Real.log_mul hM0Aux hd0Aux,
      Real.log_mul (pow_ne_zero _ hH0) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdpImpl]; simp
  rw [hc] at h2
  have hLdNonneg : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2Aux : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Aux : 0 ≤ Real.log H := Real.log_nonneg exp149
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) hl2Aux
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have i1A : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have i2A := mul_le_mul_of_nonneg_left i1A (show (0 : ℝ) ≤ d by positivity)
  have i3A : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have i4A := mul_le_mul_of_nonneg_right i3A (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith
end NormMulLeNormSumLeTheory
open NormMulLeNormSumLeTheory Polynomial NumberField in
/-- 由整数约束推出NumFieldPolyCond_10。 -/
theorem mvPolyDistinct_2 : NumFieldPolyCond_10 := by
  intro F _ _ d θ f hd hmonAux hdegAux oneLeExpExp hind hH
  have hdpImpl : 0 < d := hd ▸ Module.finrank_pos
  have hAlgIndependentEqRestrict := linearIndependentGtPow_4 d θ hind
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, oneLeExpExp]; rfl
  have hminAux := minpolyEqAeval d (θ : F) hAlgIndependentEqRestrict f hmonAux hdegAux hFMemIntermediateField
  obtain ⟨N, hN, A, B, hAB⟩ := norm2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField
  have indepAux_45 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [polynomialEq_6, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAevalEq_108 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro inlInr
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, inlInr]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := rEqZero_5 d (θ : F) _ (powerBasisEqPow_2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl) _ hlt hY
    have hc := congrArg (fun p : ℤ[X] => p.coeff (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← hdegAux]; exact hmonAux
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub hdpImpl]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := oneLeLogDiscr F
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := evalLeMax d (θ : F) hd f hminAux
    have logMax_18 := houseLePow_7 d (θ : F) f hdegAux hdpImpl _ (by positivity) hc _ exp149 (le_max_right _ _)
    have hnorm := normLeHouse_2 (aeval θ (derivative f))
    rw [polynomialEq_6, hd, ← indepAux_45] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (houseNonneg _) logMax_18 _)
    have hb := powBoundAux_1618 d hdpImpl N _ _ exp149 hX hH hN'
    have e : intHt ((-1) ^ (d * (d - 1) / 2) * N) = intHt N := by
      unfold intHt
      rw [Int.cast_mul, abs_mul, hAevalEq_108, one_mul]
    rw [e]
    exact hb
  · refine mulEqSum_26 d θ hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux oneLeExpExp _ ?_
    rw [discrEqFinrank d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField, ← hN]
    push_cast
    ring
end Arithmetic
end
end

/- P.M40973 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open NumberField
namespace ModByMonicEqOfDvdSubModByMonicEqTheory
/-- 改写后证明幂恒等式。 -/
theorem polynomialEq_141 {f : Polynomial ℤ} {d n : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hn : n < d) :
    (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f) = Polynomial.X ^ n := by
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero, hd]
  exact_mod_cast hn
/-- 由整数约束推出modByMonic的上界。 -/
theorem natDegreeLtD_2 {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (p : Polynomial ℤ) : ((Polynomial.modByMonic p f)).natDegree < d := by
  have h1 : f ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  exact hd ▸ Polynomial.natDegree_modByMonic_lt p hf h1
/-- 由整数约束推出乘积恒等式。 -/
theorem polynomialEq_212 {f r : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hr : r.natDegree < d) :
    (Polynomial.modByMonic (Polynomial.X * r) f) = Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f := by
  have h := Polynomial.modByMonic_eq_of_dvd_sub hf
    (show f ∣ Polynomial.X * r - (Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f) from
      ⟨Polynomial.C (r.coeff (d - 1)), by ring⟩)
  rw [h]
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_eq_natDegree hf.ne_zero, hd, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rcases Nat.lt_or_ge (k + 1) (d + 1) with h' | h'
  · have hk : k = d - 1 := by omega
    have hk1Aux : k + 1 = f.natDegree := by omega
    rw [hk1Aux, hf.coeff_natDegree, hk]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1)]
    ring
/-- 化简后证明差的上界。 -/
theorem subLeAdd_17 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b
/-- 由三角不等式及乘积的绝对值公式得到系数递推所需的估计。 -/
private theorem normDiffProd (a b c : ℤ) (x y : ℝ)
    (ha : |(a : ℝ)| ≤ x) (hb : |(b : ℝ)| ≤ x) (hc : |(c : ℝ)| ≤ y) :
    |((a - b * c : ℤ) : ℝ)| ≤ x * (1 + y) := by
  rw [Int.cast_sub, Int.cast_mul]
  refine (subLeAdd_17 _ _).trans ?_
  rw [abs_mul, mul_add, mul_one]
  exact add_le_add ha (mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb))
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 用归纳法证明系数的上界。 -/
theorem polynomialLePow_5 {f : Polynomial ℤ} {d : ℕ} {E : ℝ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hE0 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) :
    ∀ n b, |((((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have hMemFilterEq_3 : (1 : ℝ) ≤ 1 + E := by linarith
  have small : ∀ n, n < d → ∀ b,
      |((((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    intro n hn b
    rw [polynomialEq_141 hf hd hn, Polynomial.coeff_X_pow]
    refine le_trans ?_ (one_le_pow₀ hMemFilterEq_3)
    split_ifs <;> simp
  intro n
  induction n with
  | zero => exact small 0 (by omega)
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact small _ hn
    · intro b
      have hdivAux : (Polynomial.modByMonic (Polynomial.X ^ (n + 1) : Polynomial ℤ) f)
          = (Polynomial.modByMonic (Polynomial.X * ((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f))) f) := by
        apply Polynomial.modByMonic_eq_of_dvd_sub hf
        refine ⟨Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) /ₘ f), ?_⟩
        have := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f
        linear_combination (-Polynomial.X) * this
      rw [hdivAux, polynomialEq_212 hf hd hd1Aux (natDegreeLtD_2 hf hd hd1Aux _), Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      have hX : |((((Polynomial.X * ((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f))).coeff b) : ℤ) : ℝ)|
          ≤ (1 + E) ^ (n + 1 - d) := by
        rcases b with _ | b
        · rw [Polynomial.coeff_X_mul_zero, Int.cast_zero, abs_zero]
          positivity
        · rw [Polynomial.coeff_X_mul]
          exact ih b
      have hexpAux : n + 1 + 1 - d = (n + 1 - d) + 1 := by omega
      rw [hexpAux, pow_succ]
      exact normDiffProd _ _ _ _ _ hX (ih (d - 1)) (hE b)
/-- 用幂运算定义polynomialCoeff_7。 -/
def polynomialCoeff_7 (f : Polynomial ℤ) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((Polynomial.modByMonic (Polynomial.X ^ ((a : ℕ) + j) : Polynomial ℤ) f)).coeff i
/-- 以求和定义matrixAux_234。 -/
def matrixAux_234 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * polynomialCoeff_7 f d i j a
/-- 以求和定义mvPolyAux_729。 -/
def mvPolyAux_729 (f : Polynomial ℤ) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)
/-- 整理多项式得求值恒等式。 -/
theorem mvPolyEqMatrix_15 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (mvPolyAux_729 f d) = (matrixAux_234 f d m).det := by
  rw [Matrix.det_apply]
  simp only [mvPolyAux_729, matrixAux_234, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_univ_sum, Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring
/-- 改写后证明mvPolyAux_729的上界。 -/
theorem mvPolyLeD_4 (f : Polynomial ℤ) (d : ℕ) : (mvPolyAux_729 f d).totalDegree ≤ d := by
  unfold mvPolyAux_729
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]
/-- 改写后证明乘积至多为一。 -/
theorem mvPolyCoeff_15 {d : ℕ} (φ : Fin d → Fin d) (e : Fin d →₀ ℕ) :
    |(((∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ)
      = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun q => ∃ s, q = MvPolynomial.monomial s (1 : ℤ)) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩
    · intro i _
      exact ⟨Finsupp.single _ 1, rfl⟩
  rw [hs, MvPolynomial.coeff_monomial]
  split_ifs <;> simp
/-- 借助单调性证明系数的上界。 -/
theorem mvPolyCoeff_14 (f : Polynomial ℤ) (d : ℕ) (T : ℝ) (hT0Aux : 0 ≤ T)
    (hT : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((mvPolyAux_729 f d).coeff e : ℝ)| ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * T ^ d := by
  have ha : ∀ σ : Equiv.Perm (Fin d), ∀ φ : Fin d → Fin d,
      |(((MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ T ^ d := by
    intro σ φ
    rw [MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have h2 : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i) : ℤ) : ℝ)| ≤ T ^ d := by
      rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
      have hs : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ∏ i, |(polynomialCoeff_7 f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr with i hi
            exact hT _ _ _
        _ = T ^ d := by simp
    calc _ ≤ T ^ d * 1 := mul_le_mul h2 (mvPolyCoeff_15 φ e) (abs_nonneg _) (by positivity)
      _ = T ^ d := mul_one _
  unfold mvPolyAux_729
  simp only [MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d),
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))), T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ha σ φ)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.card_univ,
          Fintype.card_perm]
        simp
        ring
/-- 改写后证明幂恒等式。 -/
theorem powEqPoly_2 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f)
  rw [map_add, map_mul, oneLeExpExp, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  rw [← h, Polynomial.aeval_eq_sum_range' (natDegreeLtD_2 hf hd hd1Aux _), Finset.sum_range]
/-- 逐步推得和式恒等式。 -/
theorem sumEqMatrix_10 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, m a • θ ^ ((a : ℕ) + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, pow_add]
    _ = ∑ a : Fin d, ∑ i : Fin d, (m a * polynomialCoeff_7 f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [powEqPoly_2 θ hf hd hd1Aux oneLeExpExp ((a : ℕ) + j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        rfl
    _ = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrixAux_234, Matrix.of_apply, Finset.sum_smul]
/-- 逐点验证和式恒等式。 -/
theorem lamEq_9 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) {f : Polynomial ℤ}
    (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (matrixAux_234 f d m).det := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hAlgIndependentEq_2 : LinearIndependent ℤ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := by
    have h := hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    convert h using 1
    funext a
    simp
  have hAlgIndependentEqRestrict : LinearIndependent ℚ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hAlgIndependentEq_2
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hAlgIndependentEqRestrict (by simp [hrank])
  have hB : ∀ a, B a = (algebraMap (𝓞 F) F θ) ^ (a : ℕ) := fun a => by simp [B]
  have hx : ∀ j, algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j
      = ∑ i : Fin d, ((matrixAux_234 f d m i j : ℤ) : ℚ) • B i := by
    intro j
    rw [hB j, ← map_pow, ← map_mul, sumEqMatrix_10 θ hf hd hd1Aux oneLeExpExp m j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_pow, hB i]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)))
      = (matrixAux_234 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  have := RingHom.map_det (Int.castRingHom ℚ) (matrixAux_234 f d m)
  simpa using this.symm
/-- 由多项式不等式推出系数的上界。 -/
theorem mvPolyLeNormFormConstant (F : Type) [Field F] [NumberField F] (d : ℕ) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (coeffAux_64 : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F)
    (e : Fin d →₀ ℕ) : intHt ((mvPolyAux_729 f d).coeff e) ≤ normFormConstant d * logDiscr_7 F := by
  have hX1 : 1 ≤ logDiscr_7 F := by
    unfold logDiscr_7
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc0 : 0 ≤ (primitiveElementConstant d : ℝ) * logDiscr_7 F := by positivity
  have hE1 : 1 ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := by linarith [Real.add_one_le_exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)]
  have hE : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := fun i =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (coeffAux_64 i))
  have cofNorm : (1 : ℝ) ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hell : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := by
    intro i j a
    have hi := i.isLt
    have hj := j.isLt
    have ha := a.isLt
    unfold polynomialCoeff_7
    exact (polynomialLePow_5 hf hd hd1Aux (by linarith) hE _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := mvPolyCoeff_14 f d _ (by linarith) hell e
  have hK1 : (1 : ℝ) ≤ ((d.factorial * d ^ d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) d)
    exact_mod_cast this
  have hKle : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * d) := by
    have : d.factorial * d ^ d ≤ d ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
    exact_mod_cast this
  have hOneLeMul_2 : 1 ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ cofNorm)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have realAux_80 : Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    calc Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.log ((d : ℝ) ^ (2 * d)) :=
          Real.log_le_log (by linarith) hKle
      _ = ((2 * d : ℕ) : ℝ) * Real.log d := Real.log_pow _ _
      _ ≤ ((2 * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 2 * (d : ℝ) ^ 2 := by push_cast; nlinarith
  have hLog20 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
    calc Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))
        ≤ Real.log (2 * Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
  have hLogNonneg : 0 ≤ Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_nonneg (by linarith)
  unfold intHt
  calc Real.log (max 1 |((mvPolyAux_729 f d).coeff e : ℝ)|)
      ≤ Real.log (((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d) :=
        Real.log_le_log (by positivity) (max_le hOneLeMul_2 hc)
    _ = Real.log ((d.factorial * d ^ d : ℕ) : ℝ)
        + (d : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ 2 * (d : ℝ) ^ 2 + (d : ℝ) * (((d : ℝ) - 1) * (1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F)) := by
        have hPrimitiveElementConstantEqUnfold : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
        rw [Nat.cast_sub hd1Aux, Nat.cast_one]
        have hLogEqBy_258 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
          calc _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := hLog20
            _ = _ := by rw [hPrimitiveElementConstantEqUnfold]
        have hd0Aux : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        gcongr
    _ ≤ (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3) * logDiscr_7 F := by
        have h3 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by positivity
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (logDiscr_7 F - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
    _ ≤ (normFormConstant d : ℝ) * logDiscr_7 F := by
        have hNormFormConstantEqUnfold : (normFormConstant d : ℝ) = 16 * ((d : ℝ) + 2) ^ 5 := by unfold normFormConstant; push_cast; ring
        rw [hNormFormConstantEqUnfold]
        have aevalEqEvalEval : 16 * ((d : ℝ) + 2) ^ 5 - (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3)
            = 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by ring
        have hp0 : 0 ≤ 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by
          positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
end ModByMonicEqOfDvdSubModByMonicEqTheory
open ModByMonicEqOfDvdSubModByMonicEqTheory in
/-- 由整数约束推出NumFieldPolyCond_20。 -/
theorem finrankFinrankPos_28 : NumFieldPolyCond_20 := by
  intro F _ _ d θ f Δ co hT
  have hd1Aux : 1 ≤ d := by
    have h0 : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [hT.rank] at h0
    omega
  refine ⟨mvPolyAux_729 f d, mvPolyLeD_4 f d, fun e => mvPolyLeNormFormConstant F d hT.monic hT.hNatDegreeEqD hd1Aux hT.hCoeffLePrimitiveElementConstant e, fun m => ?_⟩
  rw [mvPolyEqMatrix_15, lamEq_9 F d θ hT.monic hT.hNatDegreeEqD hd1Aux hT.root hT.rank hT.indep m]
end Arithmetic
end
end

/- P.M43051 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明共轭绝对值为零。 -/
theorem hzeroA : house (0 : F) = 0 := by
  unfold house
  simp
end House
section Poly
variable {F : Type} [Field F] [NumberField F]
/-- 由定义得algebraMap恒等式。 -/
theorem aevalEqMvPowerSeries (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
/-- 以求和定义mvPolyAux_849。 -/
def mvPolyAux_849 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)
/-- 逐点定义lexAux。 -/
def lexAux (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1
/-- 化简后证明lexAux。 -/
theorem isWeightedHomogLex (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_849 θ d l) (Finsupp.single l 1) := by
  unfold mvPolyAux_849
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (lexAux ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (lexAux ι d) (l, a))
  simpa [lexAux] using this
/-- 由mvPolyAux_849推出IsHomogeneous。 -/
theorem isHomogMvPoly (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvPolyAux_849 θ d l) 1 := by
  unfold mvPolyAux_849
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _
/-- 整理多项式得共轭绝对值的上界。 -/
theorem houseLePow_6 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvPolyAux_849 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (houseNonneg _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [aevalEqMvPowerSeries, map_mul, map_pow, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
      refine (houseBound_3 _ _).trans (mul_le_mul ?_ (hP _) (houseNonneg _) (by positivity))
      refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, aevalEqMvPowerSeries, map_zero, hzeroA]
      positivity
  unfold mvPolyAux_849
  rw [Finset.mul_sum, coeff_sum, aevalEqMvPowerSeries, map_sum]
  refine (scaleRootsIffEval _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _
end Poly
section Mono
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义mvPolyAux_811。 -/
def mvPolyAux_811 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m 1)
/-- 改写后证明mvPolyAux_811为一。 -/
theorem mvPolyEqOne_35 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvPolyAux_811 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvPolyAux_811
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]
/-- 改写后证明和式恒等式。 -/
theorem mvPolyEq_665 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvPolyAux_811 θ d (Finsupp.single a b + f) = mvPolyAux_849 θ d a ^ b * mvPolyAux_811 θ d f := by
  unfold mvPolyAux_811
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)
/-- 要求lexAux等条件同时成立。 -/
def ValH (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (lexAux ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H
/-- 用归纳法证明ValH。 -/
theorem valuationCondFinsupp (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : ValH θ d P v e H) (a : ι) (b : ℕ) :
    ValH θ d (mvPolyAux_849 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvPolyAux_849 θ d a ^ (b + 1) * P = (mvPolyAux_849 θ d a ^ b * P) * mvPolyAux_849 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (isWeightedHomogLex θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (isHomogMvPoly θ d a)
      convert this using 1
      omega
    · intro n
      have := houseLePow_6 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring
/-- 用归纳法证明ValH。 -/
theorem valuationCondGtSum (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    ValH θ d (mvPolyAux_811 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [mvPolyEqOne_35]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using honeA
      · rw [aevalEqMvPowerSeries, map_zero, hzeroA]
        simp
  | single_add a b f ha hb ih =>
    rw [mvPolyEq_665]
    have := valuationCondFinsupp θ d M hM hM1 _ _ _ _ ih a b
    have mvPolySubring : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [mvPolySubring]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring
end Mono
section Main
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义mvPolyAux_788。 -/
def mvPolyAux_788 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (evalNe2 (Δ : 𝓞 F) k P)
/-- 由整数约束推出和式恒等式。 -/
theorem evalDistinctEq_20 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    evalNe2 Δ (k + 1) P = C Δ * evalNe2 Δ k P := by
  unfold evalNe2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring
/-- 由max推出lexAux。 -/
theorem isWeightedHomogLex_2 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_811 θ d m) m :=
  (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1
/-- 用反证法证明系数恒等式。 -/
theorem mvPolyEqCoeff_34 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (mvPolyAux_788 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (lexAux ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (lexAux ι d) n).sum fun _ t => t) *
      (mvPolyAux_811 θ d (Finsupp.weight (lexAux ι d) n)).coeff n := by
  classical
  have htermA : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m c) = C c * mvPolyAux_811 θ d m := by
    intro m c
    unfold mvPolyAux_811
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold mvPolyAux_788 evalNe2
  rw [map_sum, coeff_sum]
  simp_rw [htermA, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (lexAux ι d) n → (mvPolyAux_811 θ d m).coeff n = 0 := by
    intro m hNeA
    by_contra hc
    exact hNeA (isWeightedHomogLex_2 θ d m hc).symm
  by_cases h0 : Finsupp.weight (lexAux ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (lexAux ι d) n)]
    · intro m _ hNeA
      rw [hz m hNeA, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hNeA : m ≠ Finsupp.weight (lexAux ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hNeA, mul_zero]
/-- 改写后证明和式恒等式。 -/
theorem supportEqCoeff_8 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]
/-- 由多项式不等式推出乘积的上界。 -/
theorem primitiveElementConstantBound_2 (d k : ℕ) : k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d ≤ kappa1 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hk1Aux : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hD3EqAdd : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd1Aux : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have distAux_14 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hD3EqAdd)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk hd1Aux).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have BallEncardCondition : k * d * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk distAux_14)
  have BallSigCondition : primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hk1Aux hD3EqAdd))
  have E : kappa1 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold kappa1
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 BallEncardCondition BallSigCondition
  omega
end Main
section Final
variable {F : Type} [Field F] [NumberField F]
/-- 分情形证明对数的上界。 -/
theorem logBound_547 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hdegAux : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * intHt Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMdefA
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlpAux : 0 ≤ intHt Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (mvPolyAux_788 θ d Δ k P).coeff n = 0
  · rw [hz, aevalEqMvPowerSeries, map_zero, hzeroA, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * intHt Δ := mul_nonneg (Nat.cast_nonneg _) hlpAux
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMeasureLeAdd))
    linarith
  set m := Finsupp.weight (lexAux ι d) n with hm
  have hc := mvPolyEqCoeff_34 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hmkImpl : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hdegAux
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE1 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [aevalEqMvPowerSeries, map_pow, map_intCast]
    refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvPolyAux_811 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((valuationCondGtSum θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hE1 hmkImpl)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hprodA : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [aevalEqMvPowerSeries, map_mul, map_mul, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
    refine (houseBound_3 _ _).trans ?_
    refine mul_le_mul ?_ h3 (houseNonneg _) (by positivity)
    refine (houseBound_3 _ _).trans ?_
    exact mul_le_mul h1 h2 (houseNonneg _) (by positivity)
  have diffExp : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hE1, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hprodA)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlAImpl : Real.log A ≤ B := hB m
  have hLENeZero : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hOneLeLogDiscr : Real.log D = intHt Δ := rfl
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hLENeZero hk0Aux
  rw [hOneLeLogDiscr] at diffExp
  linarith
end Final
/-- 用外延性验证NumFieldPolyCond_9。 -/
theorem rangeEqIdeal : NumFieldPolyCond_9 := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hdegAux hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => mvPolyAux_788 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, supportEqCoeff_8] at hn
    have hTn : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := mvPolyEqCoeff_34 θ d Δ k (ρ q.1) n
    change (mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n ≠ 0 at hTn
    rw [hc] at hTn
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hTn)
    have hS := right_ne_zero_of_mul hTn
    have hh := (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (lexAux ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hdegAux q.1)
  · intro q n
    rw [supportEqCoeff_8]
    refine (hT.hLogBound_22 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := logBound_547 d k θ Δ (ρ q.1) B hB0 (hdegAux q.1) (hB q.1) n
    have hX := oneLeLogDiscr F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.hPrimitiveElementConstantBound
    have hθ := hT.hθ
    have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d : ℕ) : ℝ) ≤ (kappa1 d k : ℝ) := by
      exact_mod_cast primitiveElementConstantBound_2 d k
    push_cast at hN
    have i1A : (k : ℝ) * intHt Δ ≤ k * (primitiveElementConstant d * logDiscr_7 F) := mul_le_mul_of_nonneg_left hΔ hk0Aux
    have i2A : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant d * logDiscr_7 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hd0Aux) hk0Aux
    have i3A : (k : ℝ) * d ≤ k * d * logDiscr_7 F := by nlinarith [mul_nonneg hk0Aux hd0Aux]
    have i4A := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ logDiscr_7 F by linarith)
    change Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant d * logDiscr_7 F ≤ B + kappa1 d k * logDiscr_7 F
    nlinarith
  · intro i
    rw [evalDistinctEq_20 _ _ _ (hdegAux i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * mvPolyAux_788 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (mvPolyAux_788 θ d Δ k (ρ i)).support, monomial n' (co ((mvPolyAux_788 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, supportEqCoeff_8, eq_intCast, zsmul_eq_mul]
    ring
end HouseNormMulLeTheory
/-- 由rangeEqIdeal推出NumFieldPolyCond_9。 -/
theorem mvPolyEqAeval_13 : NumFieldPolyCond_9 := HouseNormMulLeTheory.rangeEqIdeal
end Arithmetic
end
end

/- P.M28980 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
namespace AbsAbsCoeffRenameEqZeroTheory
/-- 化简后证明intHt为零。 -/
theorem valueEqZero_439 : intHt 0 = 0 := by simp [intHt]
/-- 改写后证明乘积的上界。 -/
theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
/-- 由intHt推出intHt的上界。 -/
theorem unfoldLogLeLogLe_2 {x y : ℤ} (h : |x| ≤ |y|) : intHt x ≤ intHt y := by
  unfold intHt
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h
/-- 改写后证明intHt恒等式。 -/
theorem unfoldCastAbsEq (x : ℤ) : intHt |x| = intHt x := by
  unfold intHt
  rw [Int.cast_abs, abs_abs]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul_5 (x : ℤ) (n : ℕ) : intHt (x ^ n) ≤ n * intHt x := by
  induction n with
  | zero => simp [intHt]
  | succ n ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ n) x
    push_cast
    linarith
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_559 (b : Prop) [Decidable b] (r : ℤ) : intHt ((if b then 1 else -1) * r) = intHt r := by
  split_ifs
  · rw [one_mul]
  · unfold intHt
    rw [neg_one_mul, Int.cast_neg, abs_neg]
/-- 由succ_le_of_lt推出该量至少为一。 -/
theorem oneLePrimitiveElementConstant (k : ℕ) : 1 ≤ primitiveElementConstant k := Nat.succ_le_of_lt (by unfold primitiveElementConstant; positivity)
/-- 由整数约束推出大小关系。 -/
theorem primitiveElementConstantBound_3 {d k : ℕ} (h : d ≤ k) : primitiveElementConstant d ≤ primitiveElementConstant k := by
  unfold primitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 由整数约束推出normFormConstant的上界。 -/
theorem normFormConstantBound {d k : ℕ} (h : d ≤ k) : normFormConstant d ≤ normFormConstant k := by
  unfold normFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 由整数约束推出kappa1的上界。 -/
theorem unfoldMulLeMulLeftLe {d k : ℕ} (h : d ≤ k) : kappa1 d k ≤ kappa1 k k := by
  unfold kappa1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 由整数约束推出幂的上界。 -/
theorem primitiveElementConstantLeBlock (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (by omega)
/-- 由整数约束推出和式的上界。 -/
theorem primitiveElementConstantLeBlock_2 (k : ℕ) : kappa1 k k + primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc kappa1 k k + primitiveElementConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_right _ h1
/-- 由整数约束推出normFormConstant的上界。 -/
theorem normFormConstantLeBlockSize (k : ℕ) : normFormConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)    := Nat.mul_le_mul_right _ h1
/-- 由多项式不等式推出幂的上界。 -/
theorem primitiveElementConstantLeBlock_3 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant d ≤ blockSize k ∧ kappa1 d k + 1 ≤ blockSize k ∧ normFormConstant d ≤ blockSize k ∧ 20 * d * primitiveElementConstant d ≤ blockSize k ∧
      2 * k + 2 ≤ blockSize k ∧ primitiveElementConstant d ≤ blockSize k := by
  have b := primitiveElementConstantLeBlock k
  have c1 := primitiveElementConstantBound_3 hdk
  have t1 := oneLePrimitiveElementConstant k
  have kkA : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (normFormConstantBound hdk).trans (normFormConstantLeBlockSize k), ?_, ?_, ?_⟩
  · have := unfoldMulLeMulLeftLe (k := k) hdk
    have := primitiveElementConstantLeBlock_2 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans kkA))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have e3A : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant d ≤ 20 * k ^ 2 * primitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)
/-- 用归纳法证明求值恒等式。 -/
theorem castRingHomEqEval {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 用归纳法证明求值恒等式。 -/
theorem evalEq_147 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 整理多项式得求值恒等式。 -/
theorem evalDistinctEqEval_2 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (evalNe2 Δ e P) = Δ ^ e * eval x P := by
  unfold evalNe2
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdegAux : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdegAux]
  rw [this]
  ring
/-- 改写后证明Algebra.norm恒等式。 -/
theorem normEqFinrank_3 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1
end AbsAbsCoeffRenameEqZeroTheory
open AbsAbsCoeffRenameEqZeroTheory in
/-- 分情形证明NumFieldPolyCond_19。 -/
theorem pairEq_10 : NumFieldPolyCond_19 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hn0Aux hnk _ hTotalDegreeLeD succLeOfLt hEvalEqNorm normAux_3 succLeOfLt_3 succLeOfLt_2 hC hJ₀ hJA hz hρ hst hM hMJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, f3A, f4, f5, pairEq_2⟩ := primitiveElementConstantLeBlock_3 hdk hk
  have hD : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have hD0 : 0 ≤ logDiscr_7 F := by linarith only [hD]
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blockSizePos k)
  have hWdef : (((Q + 1) * blockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize k : ℝ) := by push_cast; ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hWD : (((Q + 1) * blockSize k : ℕ) : ℝ) * logDiscr_7 F ≤ J := hJA
  have num5 : (blockSize k : ℝ) * logDiscr_7 F ≤ J := by
    have : (blockSize k : ℝ) ≤ (((Q + 1) * blockSize k : ℕ) : ℝ) := by
      rw [hWdef]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hAevalGtElim])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hWD
  have hJ0Aux : 0 < J := by nlinarith only [num5, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize k → (c : ℝ) * logDiscr_7 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans num5
  have hQ : ∀ y : ℝ, y ≤ (blockSize k : ℝ) * logDiscr_7 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize k : ℝ) * logDiscr_7 F) := mul_le_mul_of_nonneg_left hy hAevalGtElim
    have h2 : 0 ≤ (blockSize k : ℝ) * logDiscr_7 F := mul_nonneg (by positivity) hD0
    rw [hWdef] at hWD
    linarith only [h1, h2, hWD]
  generalize hTotalDegreeLeG : (((Q + 1) * blockSize k : ℕ) : ℝ) = W at hWdef hWD succLeOfLt_3
  have aevalDerivative_7 : arithmeticAux_66 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold arithmeticAux_66; ring
  have hByEq_381 : arithmeticAux_66 k ≤ 1 / 20 := by
    unfold arithmeticAux_66
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hValueEqZero_15]
  have hUnfoldEq_24 : 0 ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
  have hzC : ∀ q : ι × Fin d, intHt (co (z q.1) q.2) ≤ (τ q.1 + arithmeticAux_66 k) * J ∧ τ q.1 + arithmeticAux_66 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.hLogBound_22 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant d : ℝ) * logDiscr_7 F ≤ arithmeticAux_66 k * J := by
      rw [aevalDerivative_7, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hByEq_381]⟩
  have algebraMapAux_170 : ∀ q : κ × Fin d, CharZeroH (blockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(normAux_3 q).trans (by omega), fun m => ?_⟩
    have h1 := succLeOfLt_3 q m
    have hWpos : 0 < W := by rw [hWdef]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJ0Aux.le hWpos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWpos.ne'
    have hDx : logDiscr_7 F ≤ J / W := by rw [le_div_iff₀ hWpos]; linarith only [hWD]
    have c2 : (1 : ℝ) + kappa1 d k ≤ blockSize k := by exact_mod_cast (by omega : 1 + kappa1 d k ≤ blockSize k)
    have h2 : (kappa1 d k : ℝ) * logDiscr_7 F ≤ kappa1 d k * (J / W) :=
      mul_le_mul_of_nonneg_left hDx (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + kappa1 d k) * (J / W) ≤ blockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : intHt ((ρ' q).coeff m) ≤ blockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * intHt ((ρ' q).coeff m) ≤ Q * (blockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 hAevalGtElim
    have hBlockSizeEqHWdef : ((Q : ℝ) + 1) * blockSize k * (J / W) = J := by rw [← hWdef]; exact hxW
    have h6Aux : 0 ≤ (blockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hBlockSizeEqHWdef, h6Aux]
  have hzeroA : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (succLeOfLt_2 i)
    rw [evalEq_147] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, evalDistinctEqEval_2 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, castRingHomEqEval]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hEvalEqNorm, ← hT.coord x, map_mul, normEqFinrank_3, hT.rank]
  have hUMemO : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold mvPolyAux_367
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hCardBoundEqBy : ∀ j < s, (∀ _f : Unit, CharZeroH (blockSize k) Q J (mvPolyAux_367 co Nf z u j) ∧ g j ≤ blockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) ∧
        intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))) ∧
      0 ≤ γ j + arithmeticAux_66 k * k ∧
      γ j + arithmeticAux_66 k * k + 1 / (blockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hNLeJ, hValueNonneg_24, hMatBd⟩ := hst j hj
    have inlInr : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, valueEqZero_439, zero_div, mul_zero] at hMatBd
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, hValueNonneg_24, this]
    have hv0Aux : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) inlInr
    have hlowAux : intHt (Algebra.norm ℤ (z (u j))) ≤ intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply unfoldLogLeLogLe_2
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hupAux : intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := arithmeticBound (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := powLeMul_5 Δ d
      have e3A : (d : ℝ) * intHt Δ ≤ d * (primitiveElementConstant d * logDiscr_7 F) :=
        mul_le_mul_of_nonneg_left hT.hPrimitiveElementConstantBound (Nat.cast_nonneg _)
      have e4 := hA _ f4
      push_cast at e4
      linarith only [e1, e2, e3A, e4, hNLeJ]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      (add_nonneg) hValueNonneg_24 (mul_nonneg hUnfoldEq_24 (Nat.cast_nonneg _)), ?_⟩
    · unfold mvPolyAux_367
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold mvPolyAux_367
      rw [coeff_C_mul, mulEq_559]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : intHt ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant d * logDiscr_7 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact succLeOfLt b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), valueEqZero_439]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant d : ℝ) ≤ blockSize k := by exact_mod_cast f3A
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [hUMemO]
      exact abs_pos.mpr hv0Aux
    · rw [hUMemO, unfoldCastAbsEq]
      exact hupAux
    · rw [Fintype.sum_unique, hUMemO, unfoldCastAbsEq]
      have hk0Aux : (k : ℝ) ≠ 0 := by positivity
      have e1 : arithmeticAux_66 k * k = 1 / 20 * (1 / k) := by
        unfold arithmeticAux_66
        field_simp
      have hAddLePmin : (2 * k : ℝ) ≤ blockSize k := by exact_mod_cast (by omega : 2 * k ≤ blockSize k)
      have e2 : 1 / (blockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) hAddLePmin
      have e3A : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlowAux hJ0Aux.le) (Nat.cast_nonneg _)
      have hk1Aux : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, e1, e2, e3A, hmono, hk1Aux]
  have hMC : intHt (M * Δ) ≤ (blockSize k : ℝ) * J := by
    have e1 := arithmeticBound M Δ
    have e2 := hT.hPrimitiveElementConstantBound
    have e3A := hA _ pairEq_2
    have e4 : ((k : ℝ) + 1) * J ≤ blockSize k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize k)) hJ0Aux.le
    linarith only [e1, e2, e3A, e4, hMJ]
  obtain ⟨p, hp, hPDvdM, hpk, hvAux⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => mvPolyAux_367 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨algebraMapAux_170 q, hzeroA q⟩) hCardBoundEqBy (mul_ne_zero hM hT.ne) hMC
  exact ⟨p, hp, hPDvdM, hpk, fun G hG => hvAux G hG⟩
end Arithmetic
end
end
