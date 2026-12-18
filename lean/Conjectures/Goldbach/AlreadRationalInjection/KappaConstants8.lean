import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants2
import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial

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
逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M45929 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 由mvPolyAux_65构造mvPolyAux_40。 -/
def mvPolyAux_40 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) : InrCarrierCarrier_2 N q d (kappa5 N t) → MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) R :=
  mvPolyAux_65 R B finIdx15 M M₀ jjImpl j₁ j₂ (kappa13 N q d t) (arithmeticRoth_7 N q t) (kappa15 N q t)
/-- 以乘积定义submodSubfield_14。 -/
def submodSubfield_14 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (m k : ℕ)
    (ρ : InrCarrierCarrier_2 N q d r₁ → MvPolynomial (InrCarrierCarrier N q d r₁) R) (τ : InrCarrierCarrier N q d r₁ → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d r₁ × Fin d => m) :=
  null (ι := InrCarrierCarrier N q d r₁ × Fin d) (κ := InrCarrierCarrier_2 N q d r₁ × Fin d) (φ := Unit) p (ResGeo.PFC p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalId p (fun _ : InrCarrierCarrier N q d r₁ × Fin d => m) (ResGeo.PFC p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapEq_9 j, i))) ^ g j)
/-- 要求所需的ex存在。 -/
def PrimeWittVectorCond_12 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    grpOver p _ (ResGeo.PFC p)
            (∏ i, X (InrCarrierCarrier.maxLeRange, i) ^ kappa12 N q d t * X (InrCarrierCarrier.g, i) ^ kappa16 N q d t * X (InrCarrierCarrier.comapE, i) ^ ex i) ∈
      submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u)
        (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂) (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 以乘积定义normComapEq。 -/
def normComapEq {N q d r₁ : ℕ} (z : InrCarrierCarrier N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrierCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrierCarrier.g) * Algebra.norm ℤ (z InrCarrierCarrier.comapE) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det
/-- 汇集rel、coeff等数据。 -/
structure MatrixRelEvalNormData (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvPolyAux_40 N q d t (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ x) = 0
  coeff : ∀ x a, modularCard.varLocalHeight ((mvPolyAux_40 N q d t (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, modularCard.varLocalHeight (z l) ≤ inlInr_10 N q d t c h' l * J
  weight : ∀ l, inlInr_10 N q d t c h' l ≤ kappa22 N q d t u
  cbA : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuationNeZeroIffLe : jjImpl ≤ d
  valueNeZero_11 : j₁ ≠ j₂
  mvPIffVal : ∀ j ≤ d, intHt (Algebra.norm ℤ (z (comapEq_9 j))) ≤ (kappa22 N q d t u : ℝ) * J ∧ 0 ≤ arithmeticRoth_5 N q d t u h' j ∧
    arithmeticRoth_5 N q d t u h' j + 1 / (kappa22 N q d t u : ℝ) ≤ arithmeticRoth_6 N q d t u j * (intHt (Algebra.norm ℤ (z (comapEq_9 j))) / J)
  ne : normComapEq z B M M₀ ≠ 0
  small : intHt (normComapEq z B M M₀) ≤ (kappa22 N q d t u : ℝ) * J
end Field
/-- 要求所需的z存在。 -/
def NumFieldFinrankCond_46 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affHt ξ →
    ∃ (z : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixRelEvalNormData N q d t u B finIdx15 M M₀ jjImpl j₁ j₂ c' h' ((cF N q d t u : ℝ) * logDiscr_3 B) J z
/-- 要求基数的上界。 -/
def CardCond_23 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrierCarrier N q d (kappa5 N t)) ≤ kappa22 N q d t u ∧ Fintype.card (InrCarrierCarrier_2 N q d (kappa5 N t)) ≤ kappa22 N q d t u ∧
    d + 1 ≤ kappa22 N q d t u ∧ kappa10 N q t + 1 ≤ kappa22 N q d t u ∧ (∀ j ≤ d, arithmeticRoth_6 N q d t u j ≤ kappa22 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ)
      (j₁ j₂ : Fin N) (x : InrCarrierCarrier_2 N q d (kappa5 N t)),
      (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂ x).totalDegree ≤ kappa22 N q d t u
/-- 要求对数非负。 -/
def NumFieldMatrixCond_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ logDiscr_3 B
end Arithmetic.Roth.Subspace
end
end

/- P.M51975 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 用幂运算定义kappa29。 -/
def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 用反证法证明kappa29。 -/
theorem matrixPushNeg {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : CardCond_16 B) (hW : ArithRothCond_11)
    (hP : CardCond_23) (hD : NumFieldMatrixCond_10) (hF : NumFieldFinrankCond_46 cF) (hA : PrimeWittVectorCond_12) : NumFieldFinrankCond_148 (kappa29 B cF) := by
  intro N q d t u hN F _ _ hd matA20 hB T infinitePlaceAux_42 submoduleZMod_2 y hy c a J hc hclAux mulLeAdd ha2Aux diffExp matrixSubmodZMod_4 htLeRk hordAux hvol hJA ξ hξ hMonoEq_5
  by_contra hcon
  push_neg at hcon
  have hd1Aux : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hAlgebraMapLeT, hcR, hdk, hmkImpl, hgk, hdegAux⟩ := hP N q d t u hN hd1Aux
  obtain ⟨hD0, hD1⟩ := hD F q N matA20
  have hk0Aux : 0 < kappa22 N q d t u := by omega
  have hKBound : kappa22 N q d t u ≤ 5 * kappa22 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B (5 * kappa22 N q d t u ^ 2) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * logDiscr_3 matA20 := ⟨_, rfl⟩
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hh1Impl : (1 : ℝ) ≤ logDiscr_3 matA20 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * logDiscr_3 matA20 ≤ J := by
    rw [kappa29, ← hQ] at hJA
    push_cast at hJA
    exact hJA
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * logDiscr_3 matA20 =
      Q * o + Q * logDiscr_3 matA20 + o + logDiscr_3 matA20 := by rw [ho]; ring
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have multinomialAux_2 : (Q : ℝ) ≤ Q * logDiscr_3 matA20 := le_mul_of_one_le_right hAevalGtElim hh1Impl
  have conjAux_4 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * logDiscr_3 matA20 := mul_le_mul_of_nonneg_left hD1 hAevalGtElim
  have hsum : (Q : ℝ) * o + Q * logDiscr_3 matA20 + o + logDiscr_3 matA20 ≤ J := e1 ▸ hJ'
  have hPolyEqMinpoly_2 : 0 ≤ (Q : ℝ) * logDiscr_3 matA20 := mul_nonneg hAevalGtElim (by linarith only [hh1Impl])
  have hMulEqMulNonneg_13 : 0 ≤ (Q : ℝ) * o := mul_nonneg hAevalGtElim hONonneg_2
  have hIsOpenEqErase : (Q : ℝ) * o ≤ J := by linarith only [hsum, hPolyEqMinpoly_2, hONonneg_2, hh1Impl]
  have isCoprimeIdeal_4 : (Q : ℝ) ≤ J := by linarith only [hsum, multinomialAux_2, hMulEqMulNonneg_13, hONonneg_2, hh1Impl]
  have hValEqValLeOneIff : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by linarith only [hsum, conjAux_4, hMulEqMulNonneg_13, hONonneg_2, hh1Impl]
  have hAnalyticAt : o ≤ J := by linarith only [hsum, hMulEqMulNonneg_13, hPolyEqMinpoly_2, hh1Impl]
  obtain ⟨z, finIdx15, M, M₀, jjImpl, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd matA20 hB T infinitePlaceAux_42 submoduleZMod_2 y hy c a J hc hclAux mulLeAdd ha2Aux diffExp matrixSubmodZMod_4 htLeRk hordAux hvol (ho ▸ hAnalyticAt) ξ hξ hMonoEq_5 hcon
  rw [← ho] at fd
  have torsionPoints_3 := hO d (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N t)) (kappa10 N q t + 1) (d + 1) (5 * kappa22 N q d t u ^ 2) (hAlgebraMapLeT.trans hKBound)
    (hcR.trans hKBound) ((Nat.le_succ d).trans (hdk.trans hKBound)) (Nat.succ_pos _) (hmkImpl.trans hKBound) (hdk.trans hKBound)
  rw [← hQ] at torsionPoints_3
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hW d (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N t)) (kappa10 N q t + 1) (d + 1) (kappa22 N q d t u) Q Q
    hk0Aux torsionPoints_3 F hd J z (mvPolyAux_40 N q d t (𝓞 F) matA20 finIdx15 M M₀ jjImpl j₁ j₂) comapEq_9 (arithmeticRoth_6 N q d t u)
    (inlInr_10 N q d t c' h') (arithmeticRoth_5 N q d t u h') (normComapEq z matA20 M M₀) isCoprimeIdeal_4 hValEqValLeOneIff (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨hdegAux _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hAevalGtElim).trans hIsOpenEqErase, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.mvPIffVal j (by omega)).1, (fd.mvPIffVal j (by omega)).2.1,
      (fd.mvPIffVal j (by omega)).2.2⟩) fd.ne fd.small
  have matrixAux_35 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ normComapEq z matA20 M M₀) → False := fun h1 h2 => hPDvdM (h1.trans h2)
  have hMatrixEq_60 : ¬ (p : ℤ) ∣ M := fun h => matrixAux_35 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hMatrixEq_51 : ¬ (p : ℤ) ∣ M₀ := fun h => matrixAux_35 h ((dvd_mul_left _ _).mul_right _)
  have hdetAux : ∀ i f, (σ i (matA20 f).det).coeff 0 ≠ 0 := fun i f =>
    modularCard.aevalNeZero_5 (hσ (matA20 f).det) (fun h => matrixAux_35 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hd1Aux p hkp (𝓞 F) σ matA20 finIdx15 M M₀ jjImpl j₁ j₂ fd.valuationNeZeroIffLe fd.valueNeZero_11 hMatrixEq_60 hMatrixEq_51 hdetAux
    c' h' fd.cbA fd.hb
  have hz := hkill _ hmem
  have up := modularCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.maxLeRange)) (fun h => matrixAux_35 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have inlInrSubmod := modularCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.g)) (fun h => matrixAux_35 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have submodAux_54 := modularCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.comapE)) (fun h => matrixAux_35 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, modularCard.coeffEq_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (inlInrSubmod i)))) (pow_ne_zero _ (pow_ne_zero _ (submodAux_54 i)))) hz
/-- 由hR推出kappa30。 -/
theorem arithmeticRoth_82 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : CardCond_16 B) (hW : ArithRothCond_11)
    (hP : CardCond_23) (hD : NumFieldMatrixCond_10) (hF : NumFieldFinrankCond_46 cF) (hA : PrimeWittVectorCond_12) (hR : ArithRothCond_13) :
    NumFieldFinrankCond_25 (kappa30 (kappa29 B cF)) :=
  hR _ (matrixPushNeg hO hW hP hD hF hA)
/-- 由torsionPoints_3推出kappa30。 -/
theorem blockSizeAux_3 {B blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : CardCond_5 B) (hO : BlockSizeCardCond blockSize)
    (torsionPoints_3 : BlockSizeCardCondCond) (hW : ArithRothCond_11) (hP : CardCond_23) (hD : NumFieldMatrixCond_10) (hF : NumFieldFinrankCond_46 cF)
    (hA : PrimeWittVectorCond_12) (hR : ArithRothCond_13) : NumFieldFinrankCond_25 (kappa30 (kappa29 (kappa31 B blockSize) cF)) :=
  arithmeticRoth_82 (torsionPoints_3 B blockSize hB hO) hW hP hD hF hA hR
end Arithmetic.Roth.Subspace
end
end

/- P.M07010 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 取kappa3为16 * (d + 1) ^ 2。 -/
def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2
/-- 取对数定义logDiscr_4。 -/
def logDiscr_4 (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (kappa3 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)
/-- 逐点定义sg22。 -/
def sg22 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))
/-- 要求所需的θ存在。 -/
def NumFieldFinrankCond_185 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ : F) - x w| ≤ Real.exp (logDiscr_4 F d)
/-- 要求所需的β存在。 -/
def NumFieldFinrankCond_73 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (logDiscr_4 F d)
/-- 要求所需的u存在。 -/
def NumFieldFinrankCond_127 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)
/-- 要求所需的A存在。 -/
def NumFieldFinrankCond_58 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) : F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, modularCard.varLocalHeight (A g) ≤ ((d : ℝ) + 2) * ∑ g', modularCard.varLocalHeight (V g') + intHt x + ((Fintype.card ι : ℝ) + 1) * logDiscr_4 F d
/-- 要求所需的μ存在。 -/
def LinearIndependentSubgroupCond : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, sg22 y j = μ * ξ j
/-- 要求所需的j₁存在。 -/
def NumFieldAffineHeightCond_3 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affHt ξ ≤ ((N : ℝ) - 1) * affHt (![ξ j₁, ξ j₂] : Fin 2 → F)
/-- 要求所需的a存在。 -/
def NumFieldFinrankCond_64 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (jjImpl : ℕ), jjImpl ≤ d ∧ M₀ ≠ 0 ∧ intHt M₀ ≤ logDiscr_4 F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (jjImpl : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], modularCard.varLocalHeight x ≤ affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + logDiscr_4 F d) ∧
      modularCard.varLocalHeight g ≤ max (modularCard.varLocalHeight ξ₁) (modularCard.varLocalHeight ξ₂) + logDiscr_4 F d ∧
      (d : ℝ) * affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - logDiscr_4 F d ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
/-- 要求intHt的上界。 -/
def NumFieldFinrankCond_171 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    intHt (Algebra.norm ℤ x) ≤ (d : ℝ) * modularCard.varLocalHeight x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * modularCard.varLocalHeight x) ≤ Real.log (w (x : F)))
end Arithmetic.Roth.Subspace
end
end

/- P.M95391 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 以求和定义arithmeticRoth_37。 -/
def arithmeticRoth_37 {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := kappa9 N q t * ∑ i, c i + N * kappa8 N q
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 汇集inj、zero等数据。 -/
structure MatrixInfinitePlaceNumNumData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  hAddBound_8 : ∀ b i, modularCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  hAddBound_9 : ∀ ρ, modularCard.varLocalHeight (ε ρ) ≤ (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * J
  hMulBound_15 : modularCard.varLocalHeight θ ≤ 2 * kappa11 N q d t * J
  hNumBound_2 : ∀ w i b, modularCard.varLocalHeight (ε (num w) * ∑ j, B (infinitePlaceAux_42 w) i j * y b j) ≤
    (2 * kappa11 N q d t + c w i + 1 / (2 * kappa13 N q d t)) * J
  hNumLeAdd : ∀ w, modularCard.varLocalHeight (ε (num w) * θ) ≤ (3 * kappa11 N q d t - arithmeticRoth_37 q t (c w) + 1 / (2 * kappa13 N q d t)) * J
  hSumBound : modularCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≤
    ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J
  valueNeZero_46 : (∑ ρ, ε ρ) ^ kappa13 N q d t * θ ≠ 0
  realAux_23 : ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) -
      kappa9 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * kappa8 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)|
/-- 汇集hMNeZero、hOBound_2等数据。 -/
structure MatrixFinitePlaceNumData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (M : ℤ) : Prop where
  hMNeZero : M ≠ 0
  hOBound_2 : intHt M ≤ o
  valueNeZero_17 : ∀ g, u g ≠ 0
  hSumEqPow : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  hUnivEqPow : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ arithmeticRoth_7 N q t g' = (M : 𝓞 F) ^ kappa15 N q t
  hAddBound_7 : ∀ g, modularCard.varLocalHeight (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  hMulBound_6 : ∀ x, modularCard.varLocalHeight (y' x) ≤ kappa21 N q d t * J
  hMulBound_10 : ∀ g, modularCard.varLocalHeight (A g) ≤ kappa21 N q d t * J
  mvP4 : kappa9 N q t * logIdeal_3 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤
    ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|
/-- 汇集valueNeZero_11、hValueNeZero_5等数据。 -/
structure PMembershipSubgroupNumData (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (jjImpl : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  valueNeZero_11 : j₁ ≠ j₂
  valuationNeZeroIffLe : jjImpl ≤ d
  hValueNeZero_5 : M₀ ≠ 0
  hOBound : intHt M₀ ≤ o
  pMembership : (M₀ : 𝓞 F) * sg22 y j₁ = g * a
  totalDegreeEqZero_2 : (M₀ : 𝓞 F) * (sg22 y j₂ + (jjImpl : 𝓞 F) * sg22 y j₁) = g * cc
  cardMemIdeal : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  hValueNeZero_2 : g ≠ 0
  hCcNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  hAddBound_6 : modularCard.varLocalHeight a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hAddBound_5 : modularCard.varLocalHeight cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hMulBound_5 : modularCard.varLocalHeight g ≤ N * J
  hMulBound_7 : modularCard.varLocalHeight s₀ ≤ kappa21 N q d t * J
  hMulBound_8 : modularCard.varLocalHeight t₀ ≤ kappa21 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field
/-- 要求所需的num存在。 -/
def NumFieldFinrankCond_125 (spanBoundSubmod : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (infinitePlaceAux_42 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (spanBoundSubmod N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), MatrixInfinitePlaceNumNumData N q d t B infinitePlaceAux_42 y c J num ε θ
/-- 要求所需的mvPEqDet存在。 -/
def NumFieldFinrankCond_156 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (submoduleZMod_2 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, modularCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∃ (mvPEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F) (M : ℤ),
      MatrixFinitePlaceNumData N q d t B T a y ((cN N q d t u : ℝ) * logDiscr_3 B) J mvPEqDet y' A M
/-- 要求所需的j₁存在。 -/
def NumFieldFinrankCond_131 (countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, modularCard.varLocalHeight (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (countablePolynomial N q d t u : ℝ) * logDiscr_3 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affHt ξ →
    ∃ (j₁ j₂ : Fin N) (jjImpl : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      PMembershipSubgroupNumData N q d t u y ((countablePolynomial N q d t u : ℝ) * logDiscr_3 B) J j₁ j₂ jjImpl M₀ a cc g s₀ t₀ h'
/-- 要求乘积非负。 -/
def ArithRothCond_28 : Prop :=
  ∀ (N q d t u : ℕ) (S E restrictDegreeAux_2 submodCompletionLen x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N q - d) * J ≤ restrictDegreeAux_2 →
    kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ submodCompletionLen →
    restrictDegreeAux_2 + submodCompletionLen ≤ x →
    0 ≤ arithmeticRoth_5 N q d t u 0 0 ∧ arithmeticRoth_5 N q d t u 0 0 + 1 / (kappa22 N q d t u : ℝ) ≤ arithmeticRoth_6 N q d t u 0 * (x / J)
/-- 要求乘积非负。 -/
def ArithRothCond_25 : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ arithmeticRoth_5 N q d t u h' j ∧ arithmeticRoth_5 N q d t u h' j + 1 / (kappa22 N q d t u : ℝ) ≤ arithmeticRoth_6 N q d t u j * (x / J)
/-- 由kappa15构造kappa23。 -/
def kappa23 (spanBoundSubmod cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (spanBoundSubmod N q d t u + cN N q d t u + countablePolynomial N q d t u + 1)
/-- 要求kappa23。 -/
def CountablePolyCond : Prop :=
  ∀ spanBoundSubmod cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumFieldFinrankCond_125 spanBoundSubmod → NumFieldFinrankCond_156 cN → NumFieldFinrankCond_131 countablePolynomial → ArithRothCond_28 → ArithRothCond_25 →
    NumFieldFinrankCond_171 → NumFieldFinrankCond_46 (kappa23 spanBoundSubmod cN countablePolynomial)
/-- 用幂运算定义kappa24。 -/
def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3
/-- 由kappa13构造kappa25。 -/
def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d
/-- 由kappa3构造kappa26。 -/
def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1
/-- 用幂运算定义kappa27。 -/
def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N
end Arithmetic.Roth.Subspace
end
end

/- P.M33177 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.OneLeExpHouseTheory
open NumberField Arithmetic MvPolynomial
variable {F : Type} [Field F] [NumberField F]
/-- 由house推出共轭绝对值非负。 -/
theorem houseNonneg_2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值为零。 -/
theorem houseEqZero_2 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp
/-- 改写后证明共轭绝对值至多为一。 -/
theorem houseLeOne_2 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_10 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_8 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 改写后证明共轭绝对值恒等式。 -/
theorem houseEq_2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_7 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeN (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := houseBound_7 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h
section Poly
variable {σ : Type}
/-- 以求和定义supportHouse_4。 -/
def supportHouse_4 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)
/-- 由sum_nonneg推出supportHouse_4非负。 -/
theorem supportHouseNonneg_2 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ supportHouse_4 p :=
  Finset.sum_nonneg fun _ _ => houseNonneg_2 _
/-- 改写后证明supportHouse_4恒等式。 -/
theorem supportHouseEqHouse_11 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    supportHouse_4 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold supportHouse_4
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, houseEqZero_2]
/-- 分情形证明共轭绝对值的上界。 -/
theorem houseLeSupportHouse_2 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ supportHouse_4 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => houseNonneg_2 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, houseEqZero_2]
    exact supportHouseNonneg_2 p
/-- 化简后证明supportHouse_4为零。 -/
theorem supportHouseEqZero_7 : supportHouse_4 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [supportHouse_4]
/-- 改写后证明supportHouse_4恒等式。 -/
theorem supportHouseEqHouse_13 (m : σ →₀ ℕ) (c : 𝓞 F) : supportHouse_4 (MvPolynomial.monomial m c) = house (c : F) := by
  classical
  rw [supportHouseEqHouse_11 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]
/-- 改写后证明supportHouse_4恒等式。 -/
theorem supportHouseEqHouse_2 (c : 𝓞 F) : supportHouse_4 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, supportHouseEqHouse_13]
/-- 改写后证明supportHouse_4至多为一。 -/
theorem supportHouseLeOne_2 : supportHouse_4 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, supportHouseEqHouse_2]
  exact houseLeOne_2
/-- 改写后证明supportHouse_4至多为一。 -/
theorem supportHouseLeOne_3 (v : σ) : supportHouse_4 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, supportHouseEqHouse_13]
  exact houseLeOne_2
/-- 改写后证明和式的上界。 -/
theorem supportHouseBound_4 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p + q) ≤ supportHouse_4 p + supportHouse_4 q := by
  classical
  rw [supportHouseEqHouse_11 (p + q) MvPolynomial.support_add,
    supportHouseEqHouse_11 p Finset.subset_union_left, supportHouseEqHouse_11 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact houseBound_10 _ _
/-- 改写后证明supportHouse_4恒等式。 -/
theorem supportHouseEq_2 (p : MvPolynomial σ (𝓞 F)) : supportHouse_4 (-p) = supportHouse_4 p := by
  unfold supportHouse_4
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, houseEq_2]
/-- 改写后证明差的上界。 -/
theorem supportHouseBound_10 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p - q) ≤ supportHouse_4 p + supportHouse_4 q := by
  rw [sub_eq_add_neg, ← supportHouseEq_2 q]
  exact supportHouseBound_4 _ _
/-- 由supportHouse_4推出和式的上界。 -/
theorem supportHouseBound_8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    supportHouse_4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_4 (f i) :=
  Finset.le_sum_of_subadditive supportHouse_4 supportHouseEqZero_7.le supportHouseBound_4 s f
/-- 逐步推得乘积的上界。 -/
theorem supportHouseBound_6 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p * q) ≤ supportHouse_4 p * supportHouse_4 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc supportHouse_4 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, supportHouse_4 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        supportHouseBound_8 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F) : F) := by
        refine Finset.sum_le_sum fun a _ => (supportHouseBound_8 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [supportHouseEqHouse_13]
        exact houseBound_8 _ _
    _ = supportHouse_4 p * supportHouse_4 q := by
        unfold supportHouse_4
        rw [Finset.sum_mul_sum]
/-- 用归纳法证明乘积的上界。 -/
theorem supportHouseBound_9 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    supportHouse_4 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportHouseLeOne_2
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_6 _ _).trans (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_2 _))
/-- 用归纳法证明幂的上界。 -/
theorem supportHouseBound_7 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : supportHouse_4 (p ^ n) ≤ supportHouse_4 p ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne_2
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_6 _ _).trans (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_2 _))
/-- 改写后证明supportHouse_4的上界。 -/
theorem supportHouseBound_21 (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : supportHouse_4 (u • p) ≤ supportHouse_4 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, supportHouseEq_2])
/-- 逐步推得supportHouse_4的上界。 -/
theorem supportHouseLeCard {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, supportHouse_4 (M i j) ≤ B) :
    supportHouse_4 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc supportHouse_4 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, supportHouse_4 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := supportHouseBound_8 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (supportHouseBound_21 _ _).trans ?_
        refine (supportHouseBound_9 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => supportHouseNonneg_2 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
end Poly
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeCard {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := supportHouseLeCard (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞 F)).mapMatrix A)
    (B := B) (fun i j => by rw [RingHom.mapMatrix_apply, Matrix.map_apply, supportHouseEqHouse_2]; exact hB i j)
  rwa [← RingHom.map_det, supportHouseEqHouse_2] at h
/-- 由Real.log_nonneg推出varLocalHeight非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ modularCard.varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 由Real.exp_log推出共轭绝对值恒等式。 -/
theorem maxEqExp_2 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (modularCard.varLocalHeight x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
/-- 由maxEqExp_2推出共轭绝对值的上界。 -/
theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (modularCard.varLocalHeight x) :=
  (maxEqExp_2 x) ▸ le_max_right _ _
/-- 改写后证明varLocalHeight的上界。 -/
theorem logBound_21 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp L) : modularCard.varLocalHeight x ≤ L := by
  unfold modularCard.varLocalHeight
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)
/-- 改写后证明varLocalHeight为零。 -/
theorem valueEqZero_33 : modularCard.varLocalHeight (0 : 𝓞 F) = 0 := by
  unfold modularCard.varLocalHeight
  rw [houseEqZero_2, max_eq_left zero_le_one, Real.log_one]
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_3 (x y : 𝓞 F) : modularCard.varLocalHeight (x * y) ≤ modularCard.varLocalHeight x + modularCard.varLocalHeight y := by
  refine logBound_21 _ (add_nonneg (valueNonneg_7 x) (valueNonneg_7 y)) ?_
  rw [Real.exp_add]
  exact (houseBound_8 x y).trans (mul_le_mul (houseLeExp x) (houseLeExp y)
    (houseNonneg_2 y) (Real.exp_pos _).le)
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul (x : 𝓞 F) (n : ℕ) : modularCard.varLocalHeight (x ^ n) ≤ n * modularCard.varLocalHeight x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact logBound_21 _ le_rfl (by rw [Real.exp_zero]; exact houseLeOne_2)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mulLeAdd_3 _ _).trans (by linarith)
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeCard {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : modularCard.varLocalHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, modularCard.varLocalHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact logBound_21 _ le_rfl (by rw [Real.exp_zero]; exact houseLeOne_2)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (mulLeAdd_3 _ _).trans (by linarith)
/-- 由Real.log_nonneg推出intHt非负。 -/
theorem valNonneg15 (M : ℤ) : 0 ≤ intHt M := Real.log_nonneg (le_max_left _ _)
/-- 由Real.exp_log推出max恒等式。 -/
theorem maxEqExp (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (intHt M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
/-- 化简后证明对数的上界。 -/
theorem logBound_61 (M : ℤ) : Real.log |(M : ℝ)| ≤ intHt M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using valNonneg15 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)
/-- 改写后证明乘积的上界。 -/
theorem arithmeticBound (M M' : ℤ) : intHt (M * M') ≤ intHt M + intHt M' := by
  unfold intHt
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeSum_2 {ι : Type} (s : Finset ι) (f : ι → ℤ) : intHt (∏ i ∈ s, f i) ≤ ∑ i ∈ s, intHt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intHt]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arithmeticBound _ _).trans (by linarith)
/-- 由houseBound_7推出共轭绝对值的上界。 -/
theorem houseLeExp_4 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (intHt M) :=
  (houseBound_7 M).trans ((le_max_right _ _).trans (maxEqExp M).le)
end Arithmetic.Roth.Subspace.OneLeExpHouseTheory
end
end

/- P.M91701 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic MvPolynomial OneLeExpHouseTheory
section Field
variable {F : Type} [Field F] [NumberField F]
namespace OneLeExpHouseTheory
variable {σ : Type}
/-- 由trans推出乘积的上界。 -/
theorem supportHouseLeMul_2 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p * q) ≤ a * b :=
  (supportHouseBound_6 p q).trans (mul_le_mul hp hq (supportHouseNonneg_2 q) ((supportHouseNonneg_2 p).trans hp))
/-- 由trans推出和式的上界。 -/
theorem supportHouseLeAdd {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p + q) ≤ a + b :=
  (supportHouseBound_4 p q).trans (add_le_add hp hq)
/-- 由trans推出差的上界。 -/
theorem supportHouseLeAdd_2 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p - q) ≤ a + b :=
  (supportHouseBound_10 p q).trans (add_le_add hp hq)
/-- 由trans推出幂的上界。 -/
theorem supportHouseLePow_4 {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : supportHouse_4 p ≤ a) (n : ℕ) :
    supportHouse_4 (p ^ n) ≤ a ^ n :=
  (supportHouseBound_7 p n).trans (pow_le_pow_left₀ (supportHouseNonneg_2 p) hp n)
/-- 改写后证明幂至多为一。 -/
theorem supportHouseLeOne_4 (v : σ) (n : ℕ) : supportHouse_4 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (supportHouseLePow_4 (supportHouseLeOne_3 v) n).trans (by rw [one_pow])
/-- 改写后证明supportHouse_4的上界。 -/
theorem supportHouseLeExp_6 (M : ℤ) : supportHouse_4 (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤ Real.exp (intHt M) := by
  rw [supportHouseEqHouse_2]
  exact houseLeExp_4 M
end OneLeExpHouseTheory
/-- 由maxHouse推出共轭绝对值的上界。 -/
theorem houseLeMaxHouse_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ maxHouse B := by
  unfold maxHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))
/-- 由le_max_left推出maxHouse至少为一。 -/
theorem oneLeMaxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxHouse B :=
  le_max_left _ _
variable {N q d r₁ : ℕ}
/-- 逐步推得supportHouse_4的上界。 -/
private theorem supportHouseLeMaxHouse (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    supportHouse_4 (mvPolyAux_111 (𝓞 F) B f i b : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ N * maxHouse B := by
  unfold mvPolyAux_111
  refine (supportHouseBound_8 _ _).trans ?_
  calc ∑ j : Fin N, supportHouse_4 (C (B f i j) * X (InrCarrierCarrier.y b j) : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, maxHouse B * 1 := Finset.sum_le_sum fun j _ =>
        OneLeExpHouseTheory.supportHouseLeMul_2 (by rw [supportHouseEqHouse_2]; exact houseLeMaxHouse_2 B f i j)
          (supportHouseLeOne_3 _)
    _ = N * maxHouse B := by simp
/-- 逐步推得supportHouse_4的上界。 -/
private theorem supportHouseLeFactorial (j : Fin N) :
    supportHouse_4 (mvPolyAux_134 (𝓞 F) j : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold mvPolyAux_134
  have h1 : supportHouse_4 ((-1 : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (OneLeExpHouseTheory.supportHouseLePow_4 (a := 1) (by rw [supportHouseEq_2]; exact supportHouseLeOne_2) _).trans
      (by rw [one_pow])
  have h2 := supportHouseLeCard (Matrix.of fun b i : Fin (N - 1) =>
    (X (InrCarrierCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact supportHouseLeOne_3 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := OneLeExpHouseTheory.supportHouseLeMul_2 h1 h2
    _ = _ := one_mul _
/-- 逐步推得乘积至多为一。 -/
private theorem supportHouseLeOne_7 (G : InrCarrier_2 N q r₁ → ℕ) (g : InrCarrier_2 N q r₁) :
    supportHouse_4 (X (InrCarrierCarrier.A g) * mvPolyAux_131 (𝓞 F) G g : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold mvPolyAux_131
  calc _ ≤ 1 * 1 := OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 _)
        ((supportHouseBound_9 _ _).trans (Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _)
          (fun g' _ => OneLeExpHouseTheory.supportHouseLeOne_4 _ _)))
    _ = 1 := one_mul 1
/-- 用指数函数定义factorialMaxHouse。 -/
def factorialMaxHouse (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) * maxHouse B *
    Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) * Real.exp (intHt M₀)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 由多项式不等式推出supportHouse_4的上界。 -/
theorem supportHouseLeMul {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (hjj : jjImpl ≤ d) (j₁ j₂ : Fin N) (x : InrCarrierCarrier_2 N q d (kappa5 N t)) :
    supportHouse_4 (mvPolyAux_40 N q d t (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ x) ≤ 2 * factorialMaxHouse N q d t B M M₀ := by
  have hH : 1 ≤ maxHouse B := oneLeMaxHouse B
  have hAevalEqZero : 1 ≤ Real.exp (intHt M) := Real.one_le_exp (valNonneg15 M)
  have hExpEqOneLeExp_2 : 1 ≤ Real.exp (intHt M₀) := Real.one_le_exp (valNonneg15 M₀)
  have hF1Aux : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have linkAux_3 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hMap_2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) linkAux_3
  have hFactorialEqFactorialLe : ((N - 1).factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) := one_le_pow₀ (by linarith)
  have hDe : (d : ℝ) ^ (kappa13 N q d t) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (pow_le_pow_left₀ hd0Aux (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hDj : (jjImpl : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (by have : (jjImpl : ℝ) ≤ d := by exact_mod_cast hjj
        linarith : (jjImpl : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hT0Aux : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have cofNorm : (1 : ℝ) ≤ (kappa20 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (intHt M) ^ (kappa5 N t) ≤ Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_right _ _)
  have hMg : Real.exp (intHt M) ^ (kappa15 N q t) ≤ Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) := one_le_pow₀ hAevalEqZero
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) → a₃ ≤ (kappa20 N q t : ℝ) + 1 →
      a₄ ≤ maxHouse B → a₅ ≤ Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) → a₆ ≤ Real.exp (intHt M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ factorialMaxHouse N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ hCBd3 hJumpEqJumpLift
    unfold factorialMaxHouse
    gcongr
  have hP1 : 1 ≤ factorialMaxHouse N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
      hF1Aux hD1 cofNorm hH hM1 hExpEqOneLeExp_2
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show supportHouse_4 (X (InrCarrierCarrier.n ρ i b) - X (InrCarrierCarrier.epImpl ρ) * mvPolyAux_111 (𝓞 F) B (finIdx15 ρ) i b : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.n ρ i b : InrCarrierCarrier N q d (kappa5 N t)))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.epImpl ρ : InrCarrierCarrier N q d (kappa5 N t)))
        (supportHouseLeMaxHouse (d := d) (r₁ := kappa5 N t) B (finIdx15 ρ) i b))
    have := hP N 1 1 (maxHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith) zero_le_one
      zero_le_one linkAux_3 hD1 cofNorm le_rfl hM1 hExpEqOneLeExp_2
    exact hb.trans (by nlinarith)
  · show supportHouse_4 (X (InrCarrierCarrier.n' ρ) - X (InrCarrierCarrier.epImpl ρ) * X InrCarrierCarrier.polyMvP : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.n' ρ : InrCarrierCarrier N q d (kappa5 N t)))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.epImpl ρ : InrCarrierCarrier N q d (kappa5 N t)))
        (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.polyMvP : InrCarrierCarrier N q d (kappa5 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show supportHouse_4 (X InrCarrierCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ)) ^ kappa13 N q d t * X InrCarrierCarrier.polyMvP : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ d :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun ρ _ => supportHouseLeOne_3 _).trans (by simp))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.maxLeRange : InrCarrierCarrier N q d (kappa5 N t)))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4 hs (kappa13 N q d t))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.polyMvP : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP 1 ((d : ℝ) ^ kappa13 N q d t) 1 1 1 1 zero_le_one (pow_nonneg hd0Aux _) zero_le_one zero_le_one
        zero_le_one zero_le_one hF1Aux hDe cofNorm hH hM1 hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (X InrCarrierCarrier.exMatTr - X InrCarrierCarrier.maxLeRange * ∏ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.u g) ^ arithmeticRoth_7 N q t g :
        MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hp : supportHouse_4 (∏ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.u g) ^ arithmeticRoth_7 N q t g : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ 1 :=
        (supportHouseBound_9 _ _).trans (Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _)
          (fun g _ => OneLeExpHouseTheory.supportHouseLeOne_4 _ _))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.exMatTr : InrCarrierCarrier N q d (kappa5 N t)))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.maxLeRange : InrCarrierCarrier N q d (kappa5 N t))) hp)
      exact hb.trans (by nlinarith)
  · show supportHouse_4 (C (M : 𝓞 F) ^ kappa5 N t * mvPolyAux_111 (𝓞 F) B g.1 i b -
      X (InrCarrierCarrier.u g) ^ (g.2 i : ℕ) * X (InrCarrierCarrier.y' g i b) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
      (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M) (kappa5 N t))
        (supportHouseLeMaxHouse (d := d) (r₁ := kappa5 N t) B g.1 i b))
      (OneLeExpHouseTheory.supportHouseLeMul_2
        (OneLeExpHouseTheory.supportHouseLeOne_4 (F := F) (InrCarrierCarrier.u g : InrCarrierCarrier N q d (kappa5 N t)) (g.2 i : ℕ))
        (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.y' g i b : InrCarrierCarrier N q d (kappa5 N t))))
    have := hP N 1 1 (maxHouse B) (Real.exp (intHt M) ^ kappa5 N t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one linkAux_3 hD1 cofNorm le_rfl hMr hExpEqOneLeExp_2
    have e : Real.exp (intHt M) ^ kappa5 N t * (N * maxHouse B) =
        (N : ℝ) * 1 * 1 * maxHouse B * Real.exp (intHt M) ^ kappa5 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show supportHouse_4 ((∑ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.A g) * mvPolyAux_131 (𝓞 F) (arithmeticRoth_7 N q t) g) -
        C (M : 𝓞 F) ^ kappa15 N q t : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.A g) * mvPolyAux_131 (𝓞 F) (arithmeticRoth_7 N q t) g :
          MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ kappa20 N q t :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun g _ => supportHouseLeOne_7 _ _).trans
          (by simp [kappa20, InrCarrier_2, Fintype.card_prod, Fintype.card_fun]))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 hs (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M) (kappa15 N q t))
      have h1 := hP 1 1 (kappa20 N q t) 1 1 1 zero_le_one zero_le_one hT0Aux zero_le_one zero_le_one zero_le_one
        hF1Aux hD1 (by linarith) hH hM1 hExpEqOneLeExp_2
      have h2 := hP 1 1 1 1 (Real.exp (intHt M) ^ kappa15 N q t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hF1Aux hD1 cofNorm hH hMg hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * mvPolyAux_134 (𝓞 F) j₁ - X InrCarrierCarrier.g * X InrCarrierCarrier.a : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M₀)
          (supportHouseLeFactorial (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.g : InrCarrierCarrier N q d (kappa5 N t)))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.a : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (intHt M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hFactorialEqFactorialLe hD1 cofNorm hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * (mvPolyAux_134 (𝓞 F) j₂ + C (jjImpl : 𝓞 F) * mvPolyAux_134 (𝓞 F) j₁) -
        X InrCarrierCarrier.g * X InrCarrierCarrier.comapE : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hx := OneLeExpHouseTheory.supportHouseLeAdd (supportHouseLeFactorial (F := F) (q := q) (d := d)
          (r₁ := kappa5 N t) j₂)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (p := (C (jjImpl : 𝓞 F) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F))) (a := (jjImpl : ℝ))
          (by rw [supportHouseEqHouse_2]; exact houseLeN (F := F) jjImpl)
          (supportHouseLeFactorial (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M₀) hx)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.g : InrCarrierCarrier N q d (kappa5 N t)))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.comapE : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) ((jjImpl : ℝ) + 1) 1 1 1 (Real.exp (intHt M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le hFactorialEqFactorialLe hDj cofNorm hH hM1 le_rfl
      have e : Real.exp (intHt M₀) * (((N - 1).factorial : ℝ) + (jjImpl : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((jjImpl : ℝ) + 1) * 1 * 1 * 1 * Real.exp (intHt M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show supportHouse_4 (X InrCarrierCarrier.submodAux_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapE - C (M₀ : 𝓞 F) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (OneLeExpHouseTheory.supportHouseLeAdd
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.submodAux_50 : InrCarrierCarrier N q d (kappa5 N t)))
            (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.a : InrCarrierCarrier N q d (kappa5 N t))))
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.tendstoAtTop : InrCarrierCarrier N q d (kappa5 N t)))
            (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.comapE : InrCarrierCarrier N q d (kappa5 N t)))))
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (intHt M₀)) zero_le_two zero_le_one zero_le_one zero_le_one zero_le_one
        (Real.exp_pos _).le hMap_2 hD1 cofNorm hH hM1 le_rfl
      exact hb.trans (by nlinarith)
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLeExp_4 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) :
    2 * factorialMaxHouse N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + Real.log (maxHouse B) +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * intHt M + intHt M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialEqBy_2 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) ≤ Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ kappa6 N q := by
    have h8Aux : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h8Aux (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (kappa20 N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) := by
    have hr : ((kappa5 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * kappa5 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (kappa5 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((kappa5 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (kappa5 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ kappa6 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ kappa6 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (kappa20 N q t : ℝ) = q * ((kappa5 N t : ℝ) + 1) ^ N := by unfold kappa20; push_cast; ring
    rw [hn, Real.exp_add]
    have hq0Aux : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((kappa5 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((kappa5 N t : ℝ) + 1) ^ N := by nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : maxHouse B ≤ Real.exp (Real.log (maxHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (oneLeMaxHouse B))).ge
  have hH0 : 0 ≤ maxHouse B := le_trans zero_le_one (oneLeMaxHouse B)
  have hMk : Real.exp (intHt M) ^ (kappa5 N t + kappa15 N q t) =
      Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * intHt M) := (Real.exp_nat_mul _ _).symm
  unfold factorialMaxHouse
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) * maxHouse B *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * intHt M) * Real.exp (intHt M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) * Real.exp (Real.log (maxHouse B)) *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * intHt M) * Real.exp (intHt M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring
/-- 由kappa10构造zeroLeOne。 -/
def zeroLeOne (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10
/-- 由定义得kappa22恒等式。 -/
theorem powEq_278 (N q d t u : ℕ) : kappa22 N q d t u = zeroLeOne N q d t u ^ 8 := rfl
/-- 由整数约束推出zeroLeOne的上界。 -/
theorem nBound_10 (N q d t u : ℕ) :
    N ≤ zeroLeOne N q d t u ∧ q ≤ zeroLeOne N q d t u ∧ d ≤ zeroLeOne N q d t u ∧ kappa11 N q d t ≤ zeroLeOne N q d t u ∧
      kappa13 N q d t ≤ zeroLeOne N q d t u ∧ kappa21 N q d t ≤ zeroLeOne N q d t u ∧ 10 ≤ zeroLeOne N q d t u := by
  unfold zeroLeOne
  omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_292 (N q d t u : ℕ) : 20 * zeroLeOne N q d t u ^ 4 ≤ kappa22 N q d t u := by
  rw [powEq_278]
  have h := (nBound_10 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ zeroLeOne N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * zeroLeOne N q d t u ^ 4 ≤ zeroLeOne N q d t u ^ 4 * zeroLeOne N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = zeroLeOne N q d t u ^ 8 := by ring
end Field
end Arithmetic.Roth.Subspace
end
end

/- P.M96110 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Arithmetic
open scoped NNReal nonZeroDivisors
/-- 借助单调性证明所需的u存在。 -/
theorem uNeInfinitePlace_4 {F : Type} [Field F] [NumberField F] (U : Ideal (𝓞 F)) (hU : U ≠ ⊥)
    (t : ℝ≥0) (ht : (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F <
      (t : ℝ) ^ Module.finrank ℚ F) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) < t := by
  classical
  have hU0Aux : U ≠ 0 := by rwa [Ideal.zero_eq_bot]
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨U, mem_nonZeroDivisors_of_ne_zero hU0Aux⟩
  have hM : minkowskiBound F I = ENNReal.ofReal ((Ideal.absNorm U : ℝ) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) * 2 ^ Module.finrank ℚ F) := by
    rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top F I).ne]
    congr 1
    simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank]
    rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))]
    simp only [I, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hV : volume (convexBodyLT F (fun _ ↦ t)) =
      ENNReal.ofReal ((convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F) := by
    rw [convexBodyLT_volume]
    simp only [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow]
  have hcf : (1 : ℝ) ≤ convexBodyLTFactor F := by exact_mod_cast one_le_convexBodyLTFactor F
  have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by
    have h0 : 0 ≤ √|(discr F : ℝ)| := Real.sqrt_nonneg _
    calc (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * (1 * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F := by gcongr
      _ = (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by ring
  have hA0Aux : 0 ≤ (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F := by positivity
  have ht0Aux : 0 ≤ (t : ℝ) ^ Module.finrank ℚ F := by positivity
  have hlt : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F < (convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F :=
    (hA.trans_lt ht).trans_le (le_mul_of_one_le_left ht0Aux hcf)
  have h : minkowskiBound F I < volume (convexBodyLT F (fun _ ↦ t)) := by
    rw [hM, hV]
    exact (ENNReal.ofReal_lt_ofReal_iff (hA0Aux.trans_lt hlt)).mpr hlt
  obtain ⟨a, ha, hnz, hw⟩ := exists_ne_zero_mem_ideal_lt F I h
  have ha' : a ∈ (U : FractionalIdeal (𝓞 F)⁰ F) := ha
  obtain ⟨u, hu, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ha'
  refine ⟨u, hu, ?_, fun w ↦ ?_⟩
  · rintro rfl
    exact hnz (by simp)
  · simpa using hw w
/-- 由多项式不等式推出该结论。 -/
theorem finrankPosDiscr : NumFieldFinrankCond_127 := by
  intro d F _ _ hd U hU
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hN : (0 : ℝ) < Ideal.absNorm U := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hU)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hs : (d : ℝ) + 1 + Real.log |(discr F : ℝ)| ≤ logDiscr_4 F d := by
    unfold logDiscr_4 kappa3
    push_cast
    have hk : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hL hk]
  have hexpAux : (2 : ℝ) ^ d * √|(discr F : ℝ)| < Real.exp (logDiscr_4 F d) := by
    have h1 : √|(discr F : ℝ)| ≤ |(discr F : ℝ)| := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have h2 : (2 : ℝ) ^ d ≤ Real.exp d := by
      have := Real.exp_nat_mul 1 d
      rw [mul_one] at this
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) he.le d
    calc (2 : ℝ) ^ d * √|(discr F : ℝ)| ≤ Real.exp d * |(discr F : ℝ)| :=
          mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ < Real.exp d * |(discr F : ℝ)| * Real.exp 1 :=
          lt_mul_of_one_lt_right (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
      _ = Real.exp ((d : ℝ) + 1 + Real.log |(discr F : ℝ)|) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
          ring
      _ ≤ Real.exp (logDiscr_4 F d) := Real.exp_le_exp.mpr hs
  have hB0 : 0 ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d) := by positivity
  have hBd : (Real.exp (logDiscr_4 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)) ^ d =
      Real.exp (logDiscr_4 F d) ^ d * Ideal.absNorm U := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hN.le (by omega)]
  have hsdImpl : Real.exp (logDiscr_4 F d) ≤ Real.exp (logDiscr_4 F d) ^ d :=
    le_self_pow₀ (Real.one_le_exp (by linarith)) (by omega)
  obtain ⟨u, hu, hu0, hlt⟩ := uNeInfinitePlace_4 U hU
    (Real.toNNReal (Real.exp (logDiscr_4 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d))) (by
      rw [Real.coe_toNNReal _ hB0, hd, hBd]
      calc (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ d
            = ((2 : ℝ) ^ d * √|(discr F : ℝ)|) * Ideal.absNorm U := by ring
        _ < Real.exp (logDiscr_4 F d) * Ideal.absNorm U := mul_lt_mul_of_pos_right hexpAux hN
        _ ≤ Real.exp (logDiscr_4 F d) ^ d * Ideal.absNorm U := mul_le_mul_of_nonneg_right hsdImpl hN.le)
  refine ⟨u, hu, hu0, fun w ↦ ?_⟩
  have h := hlt w
  rw [Real.coe_toNNReal _ hB0] at h
  exact h.le
end Arithmetic.Roth.Subspace
end
end

/- P.M89749 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module
open scoped IntermediateField NNReal ENNReal Classical
/-- 借助单调性证明minkowskiBound的上界。 -/
theorem minkowskiBoundLeNNReal (F : Type) [Field F] [NumberField F] :
    minkowskiBound F ↑1 ≤
      ((NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ finrank ℚ F : ℝ≥0) : ℝ≥0∞) := by
  have hK : |discr F| ≤ (((discr F).natAbs : ℕ) : ℤ) := by simp
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank,
    volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt ((discr F).natAbs : ℝ≥0) : ℝ≥0∞) =
      (1 : ℝ≥0∞) * NNReal.sqrt ((discr F).natAbs : ℝ≥0) by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, ← Int.cast_abs,
      NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]
/-- 由多项式不等式推出所需的a存在。 -/
theorem intermediateFieldEqInfinitePlace (F : Type) [Field F] [NumberField F] :
    ∃ a : 𝓞 F, ℚ⟮(a : F)⟯ = ⊤ ∧ ∀ w : InfinitePlace F,
      w (a : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : ℝ≥0 := NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ finrank ℚ F + 1 with hB
  have hlt : minkowskiBound F ↑1 < (B : ℝ≥0∞) := by
    refine (minkowskiBoundLeNNReal F).trans_lt ?_
    rw [hB, ENNReal.coe_lt_coe]
    exact lt_add_one _
  have hbasisInr : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    rw [hB, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_pow, NNReal.coe_natCast,
      Nat.cast_natAbs, Int.cast_abs, NNReal.coe_one, NNReal.coe_ofNat]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hbasisInr]
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isReal F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLTFactor F * B := by gcongr; exact_mod_cast one_le_convexBodyLTFactor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    rw [NNReal.coe_max, NNReal.coe_one, max_eq_left hB1, hbasisInr] at h1
    linarith
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isComplex F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLT'Factor F * B := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    have hs : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith [hbasisInr]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 由整数约束推出所需的θ存在。 -/
theorem mixedEmbeddingLeFinrank (F : Type) [Field F] [NumberField F] (a : 𝓞 F)
    (ha : ℚ⟮(a : F)⟯ = ⊤) (H : ℝ) (hH : 1 ≤ H) (haHImpl : ∀ w : InfinitePlace F, w (a : F) ≤ H)
    (y : mixedSpace F) :
    ∃ θ : 𝓞 F, ‖y - mixedEmbedding F (θ : F)‖ ≤ finrank ℚ F * H ^ (finrank ℚ F - 1) := by
  set n := (minpoly ℚ (a : F)).natDegree with hn
  have hnd : n = finrank ℚ F := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a : F)).1 ha
  set v : Fin n → mixedSpace F := fun i => mixedEmbedding F ((a : F) ^ (i : ℕ)) with hvAux
  have hLinearIndependentPowEq := linearIndependent_pow (K := ℚ) (a : F)
  have hCardEqBy_21 : Fintype.card (Fin n) = finrank ℚ F := by simp [hnd]
  have hspanQ := hLinearIndependentPowEq.span_eq_top_of_card_eq_finrank' hCardEqBy_21
  let bQ : Basis (Fin n) ℚ F := Basis.mk hLinearIndependentPowEq hspanQ.ge
  have hmem : ∀ f : F, mixedEmbedding F f ∈ Submodule.span ℝ (Set.range v) := by
    intro f
    rw [← bQ.sum_repr f, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    simp [bQ, hvAux, Basis.mk_apply]
  have hspanA : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [latticeBasis_apply]
    exact hmem _
  have hcard : Fintype.card (Fin n) = finrank ℝ (mixedSpace F) := by
    rw [Fintype.card_fin, mixedEmbedding.finrank, hnd]
  let b : Basis (Fin n) ℝ (mixedSpace F) :=
    Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspanA hcard) hspanA
  have hb : ∀ i, b i = v i := by
    intro i; simp [b, Basis.mk_apply]
  refine ⟨∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ), ?_⟩
  have hθ : mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by
    have hc : ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
        ∑ i, ⌊b.repr y i⌋ • (a : F) ^ (i : ℕ) := by
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, map_pow]
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  have hdiff : y - mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, Int.fract (b.repr y i) • v i := by
    rw [hθ]
    calc y - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i
        = ∑ i, b.repr y i • b i - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by rw [b.sum_repr y]
      _ = ∑ i, Int.fract (b.repr y i) • v i := by
        simp_rw [hb, ← Finset.sum_sub_distrib, ← sub_smul, Int.self_sub_floor]
  rw [hdiff]
  have hvle : ∀ i : Fin n, ‖v i‖ ≤ H ^ (finrank ℚ F - 1) := by
    intro i
    rw [hvAux, norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => ?_
    rw [normAtPlace_apply, map_pow]
    calc w (a : F) ^ (i : ℕ) ≤ H ^ (i : ℕ) := pow_le_pow_left₀ (apply_nonneg _ _) (haHImpl w) _
      _ ≤ H ^ (finrank ℚ F - 1) := pow_le_pow_right₀ hH (by have := i.isLt; omega)
  calc ‖∑ i, Int.fract (b.repr y i) • v i‖ ≤ ∑ i, ‖Int.fract (b.repr y i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, H ^ (finrank ℚ F - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine le_trans (norm_smul_le _ _) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
        calc Int.fract (b.repr y i) * ‖v i‖ ≤ 1 * ‖v i‖ :=
              mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
          _ ≤ H ^ (finrank ℚ F - 1) := by rw [one_mul]; exact hvle i
    _ = finrank ℚ F * H ^ (finrank ℚ F - 1) := by simp [hnd]
/-- 由多项式不等式推出判别式的上界。 -/
theorem finrankLeExp_3 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) * (Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) ^ (finrank ℚ F - 1) ≤
      Real.exp (logDiscr_4 F (finrank ℚ F)) := by
  set d := finrank ℚ F with hd
  have hd1Aux : 1 ≤ d := Module.finrank_pos
  set N : ℝ := |(discr F : ℝ)| with hN
  have hN1 : 1 ≤ N := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [hN, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  set E : ℝ := Real.exp 1 * N with hE
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hE2Aux : 2 ≤ E := by rw [hE]; nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hexpAux : Real.exp (logDiscr_4 F d) = E ^ kappa3 d := by
    have inlInr : (0 : ℝ) < N := by linarith
    simp only [logDiscr_4, Real.exp_nat_mul, Real.exp_add, ← hN, Real.exp_log inlInr, hE]
  rw [hexpAux]
  have hsq : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2Aux_3 : (2 : ℝ) ^ d ≤ E ^ d := pow_le_pow_left₀ (by norm_num) hE2Aux d
  have hH : Real.sqrt N * 2 ^ d + 2 ≤ E ^ (d + 2) := by
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1Aux
    have primesAux_23 : N ≤ E := by rw [hE]; nlinarith
    have hs0 := Real.sqrt_nonneg N
    calc Real.sqrt N * 2 ^ d + 2 ≤ N * 2 ^ d + N * 2 ^ d := by nlinarith
      _ = 2 * (N * 2 ^ d) := by ring
      _ ≤ E * (E * E ^ d) := by
          apply mul_le_mul hE2Aux _ (by positivity) (by linarith)
          exact mul_le_mul primesAux_23 h2Aux_3 (by positivity) (by linarith)
      _ = E ^ (d + 2) := by ring
  have hSubmodEq_3 : (d : ℝ) ≤ E ^ d := by
    have : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hRingIntegers : d + (d + 2) * (d - 1) ≤ kappa3 d := by
    unfold kappa3
    calc d + (d + 2) * (d - 1) ≤ d + (d + 2) * d := by gcongr; exact Nat.sub_le d 1
      _ ≤ 16 * (d + 1) ^ 2 := by nlinarith
  calc (d : ℝ) * (Real.sqrt N * 2 ^ d + 2) ^ (d - 1) ≤ E ^ d * (E ^ (d + 2)) ^ (d - 1) :=
        mul_le_mul hSubmodEq_3 (pow_le_pow_left₀ (by positivity) hH _) (by positivity) (by positivity)
    _ = E ^ (d + (d + 2) * (d - 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ E ^ kappa3 d := pow_le_pow_right₀ hE1 hRingIntegers
/-- 由多项式不等式推出该结论。 -/
theorem sqrtDiscr : NumFieldFinrankCond_185 := by
  intro d F _ _ hd x hx
  subst hd
  obtain ⟨a, ha, haHImpl⟩ := intermediateFieldEqInfinitePlace F
  have exp149 : (1 : ℝ) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
    have := Real.sqrt_nonneg |(discr F : ℝ)|
    have : (0 : ℝ) ≤ 2 ^ finrank ℚ F := by positivity
    nlinarith
  let y : mixedSpace F := (fun w => x w.1, fun w => (x w.1 : ℂ))
  obtain ⟨θ, hθ⟩ := mixedEmbeddingLeFinrank F a ha _ exp149 haHImpl y
  refine ⟨θ, fun w => ?_⟩
  have key : |w (θ : F) - x w| ≤ ‖y - mixedEmbedding F (θ : F)‖ := by
    rcases w.isReal_or_isComplex with hw | hw
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_fst_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩ = x w - embedding_of_isReal hw (θ : F) := by
        simp [y]
      rw [h2] at h1
      rw [← norm_embedding_of_isReal hw, ← abs_of_nonneg (hx w), ← Real.norm_eq_abs (x w)]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_snd_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩ = (x w : ℂ) - w.embedding (θ : F) := by
        simp [y]
      rw [h2] at h1
      have h3 : ‖(x w : ℂ)‖ = x w := by rw [Complex.norm_real, Real.norm_of_nonneg (hx w)]
      rw [← norm_embedding_eq w, ← h3]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
  exact key.trans (hθ.trans (finrankLeExp_3 F))
end Arithmetic.Roth.Subspace
end
end
