import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeConstants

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

/-! 用迹、整方程和共轭绝对值估计整环生成元及其表示中的系数。 -/

/- P.M97681 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def TraceHouseCond {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def HouseFinrankCond {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, TraceHouseCond b g ∧ house (x - g) ≤ ε
def HouseFinrankCond_2 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def IdealLogCond (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def mvPolyAux_25 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def DegreeCoeffCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def DegreeHouseCond {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def DegreeOfCoeffCond {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure IsPresentation {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  matrixCard : NumFieldLiftValueHouseData s Λ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logAux_4 F + Real.log (expLog F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      HouseFinrankCond_2 (fun i => valueAux s (c i)) G ∧
    ∀ i, ExpCard ℓ (c i) (2 * G)
end Defs

def NumFieldIndicatorEq_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤ g →
  ∃ (s : Fin (indicator2 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    HouseFinrankCond_2 (fun i => valueAux s (c i)) ((2 * g) ^ indicator2 F * g) ∧
    ∀ i, ExpCard (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ indicator2 F * g))
def NumFieldFinrankCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  HouseFinrankCond_2 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logAux_4 F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, TraceHouseCond b g → HouseFinrankCond b ((s : F) * g) ε → IdealLogCond g (Real.exp (7 * D)) ε D
def NumFieldLogCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logAux_4 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IdealLogCond (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def NumFieldHouseCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * indicator2 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExp F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - valueAux t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ indicator2 F * (Real.exp A + 2)
def NumFieldFinrankCond_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → HouseFinrankCond_2 b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logAux_4 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (indicator2 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        valueAux t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * indicator2 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * indicator2 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def MatrixMulVecCond : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def ArithAllDegreesFormCond_26 : Prop := NumFieldIndicatorEq_2 → NumFieldFinrankCond_59 → NumFieldLogCond_2 → NumFieldHouseCond_2 →
    NumFieldFinrankCond_50 →
  MatrixMulVecCond → NumFieldIndicatorEq_3

def evalEqZero_4 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def NumFieldHouseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, DegreeOfCoeffCond ℓ k P B → DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', DegreeOfCoeffCond (r := r) ℓ k P B → DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, ExpCard ℓ c B → ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c
def NumFieldExpCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumFieldLiftValueHouseData s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      NumFieldLiftValueHouseData s' (10 * Λ + 5)
def NumFieldValueCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    IsPresentation s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ExpCard ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def NumFieldMvPolyCond_47 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  IsPresentation s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      evalEqZero_4 s ∧
    ∀ j, DegreeOfCoeffCond ℓ 2 (κ j) (Real.exp (8 * Λ))
def NumFieldDifferentIdealCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  IsPresentation s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      DegreeOfCoeffCond ℓ 4 P (Real.exp (40 * Λ))
def NumFieldSurjectiveCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (valueAux s) → (∀ i, ∃ P,
      DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C (δ ^ m ^ 3) * η)
def IdealMvPolyCond_19 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def NumFieldIdealCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (valueAux s) → M.IsMaximal →
      evalEqZero_4 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evalEqZero_4 s) ∧ ∃ t ∉ M, ∀ P ∈ evalEqZero_4 s,
      t * P ∈ Ideal.span (Set.range f)
def NumFieldSurjectiveCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (valueAux s) → (∀ i, ∃ P,
      DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → P ∈ evalEqZero_4 s ^ a
def NumFieldMvPolyCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  1 ≤ B → ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → DegreeHouseCond ℓ (a + 1) (mvPolyAux_25 s P) B →
    ∃ P', DegreeCoeffCond (a + 1) (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧
        DegreeOfCoeffCond ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def NumFieldMvPolyCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ η, DegreeHouseCond ℓ m η B → ∃ P, DegreeHouseCond ℓ m (η - mvPolyAux_25 s P) (Real.exp (10 * m * Λ)) ∧
    DegreeOfCoeffCond ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ))
def NumFieldMvPolyCond_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ P, DegreeHouseCond ℓ m (mvPolyAux_25 s P) B → ∃ P', DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧
    DegreeOfCoeffCond ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def NumFieldHouseCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (valueAux s) → (∀ i, ∃ P,
        DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def DegreeMvPoCond {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def DegreeMvPolyCond {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  DegreeMvPoCond i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvPolyAux_120 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def ConstantCoeffMvPolyCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, DegreeCoeffCond m (aeval Φ (aeval G η)) η ∧ DegreeCoeffCond m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure MvPHouse (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  leSupMemUnivLe : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  hExpBound_3 : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  hTotalDegreeLtM : ∀ i, DegreeCoeffCond 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (mvPolyAux_120 i₁ a h i)
def MvPHouse.suppIdeal {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : MvPHouse s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvPolyAux_120 i₁ N.a N.h i)
def IdealSpanCond {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure MvPolyRankRankInjHouseData (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, ConstantCoeffMvPolyCond m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (addSubmonoidIffCoeff r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  finsuppDistinct : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  eNNRealLeMul : ∀ μ ∈ addSubmonoidIffCoeff r m, |wt μ| ≤ H
  shift : ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ N : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧ (aeval Φ (mvPolyAux_25 s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, rank μ < rank ν → (aeval Φ (mvPolyAux_25 s P)).coeff ν = 0) ∧
    DegreeOfCoeffCond ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def NumFieldMvPolyCond_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      DegreeCoeffCond m (mvPolyAux_25 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)) →
  finrankExp F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (MvPHouse s m i₁ i₂ β A)
def MvPolyMvPolyCond_2 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, DegreeCoeffCond 2 (h i) 0) → ∃ Φ,
      ConstantCoeffMvPolyCond m Φ (mvPolyAux_120 i₁ a h)
def NumFieldMvPolyCond_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPHouse s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.suppIdeal '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def NumFieldSupportHouseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : MvPHouse s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, IdealSpanCond m i₁ i₂ N.suppIdeal Γ ∧ supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ supportHouse_3 ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MvPolyDegreeCond : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → ConstantCoeffMvPolyCond m Φ G → IdealSpanCond m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ DegreeMvPoCond i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def NumFieldMvPolyCond_114 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPHouse s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → ConstantCoeffMvPolyCond m Φ (mvPolyAux_120 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C γ * η)) →
      finrankExp F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ M : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧
    (aeval Φ (mvPolyAux_25 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → (aeval Φ (mvPolyAux_25 s P)).coeff ν = 0) ∧
    DegreeHouseCond ℓ m (mvPolyAux_25 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def RankInjOnCond : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (addSubmonoidIffCoeff r m) ∧
    ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ ν ∈ addSubmonoidIffCoeff r m, DegreeMvPolyCond i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (addSubmonoidIffCoeff r m).card ≤ (r + 1) ^ m ∧
  ((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def NumFieldHouseCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), IsPresentation s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logAux_4 F) →
  (∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)) →
  Nonempty (MvPolyRankRankInjHouseData s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + indicator2 F))
    (m ^ 5 * logAux_4 F + 40 * m ^ 4 * (r + indicator2 F) * (r + 1) ^ m))
def NumFieldFinProdFinEquivCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvPolyRankRankInjHouseData s m k' ℓ H E) →
  Nonempty (NumFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def NumFieldHouseCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logAux_4 F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicator2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1)))

def ArithAllDegreesFormCond_24 : Prop := NumFieldIndicatorEq_3 → NumFieldIndicatorEq_2 → NumFieldExpCond_4 →
    NumFieldHouseCond_8
def ArithAllDegreesFormCond_25 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldMvPolyCond_47
def ArithAllDegreesFormCond_32 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldDifferentIdealCond_2
def ArithAllDegreesFormCond_22 : Prop := IdealMvPolyCond_19 → NumFieldIdealCond_9
def ArithAllDegreesFormCond_27 : Prop := NumFieldIdealCond_9 → NumFieldSurjectiveCond_2
def ArithAllDegreesFormCond_31 : Prop := NumFieldHouseCond → NumFieldValueCond → NumFieldMvPolyCond_47 → NumFieldDifferentIdealCond_2 →
    NumFieldSurjectiveCond_2 → NumFieldMvPolyCond_30
def ArithAllDegreesFormCond_30 : Prop := NumFieldHouseCond → NumFieldMvPolyCond_59
def ArithAllDegreesFormCond_23 : Prop := NumFieldHouseCond → NumFieldMvPolyCond_30 → NumFieldMvPolyCond_59 → NumFieldMvPolyCond_52
def ArithAllDegreesFormCond_50 : Prop := NumFieldMvPolyCond_38 → NumFieldSupportHouseCond
def ArithAllDegreesFormCond_47 : Prop := NumFieldSupportHouseCond → MvPolyDegreeCond → NumFieldMvPolyCond_114
def ArithAllDegreesFormCond_39 : Prop := NumFieldSurjectiveCond → NumFieldMvPolyCond_52 → NumFieldMvPolyCond_44 → MvPolyMvPolyCond_2 →
    NumFieldMvPolyCond_114 → RankInjOnCond →
  NumFieldHouseCond_11
def ArithAllDegreesFormCond_20 : Prop := NumFieldHouseCond_8 → NumFieldValueCond → NumFieldDifferentIdealCond_2 →
    NumFieldHouseCond_3 → NumFieldHouseCond_11 →
  NumFieldFinProdFinEquivCond → NumFieldIndicatorEq

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

def NumFieldExpCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  TraceHouseCond (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscr F) ≤ house x

def NumFieldExpCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscr F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def ArithAllDegreesFormCond_75 : Prop := NumFieldExpCond_7 → NumFieldExpCond_6

def NumFieldFinrankExpCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExp F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def NumFieldFinrankCond_158 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), HouseFinrankCond_2 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, TraceHouseCond b t) ∧
    ∀ g, TraceHouseCond b g → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (g - t)

def NumFieldIdealCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def NumFieldHouseCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCond b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def ArithAllDegreesFormCond_64 : Prop := NumFieldFinrankExpCond → NumFieldFinrankCond_158 → NumFieldIdealCond_7 →
  NumFieldHouseCond_4 → NumFieldExpCond_6 → NumFieldFinrankCond_59

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

def MatrixLinearIndependentCond_5 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def MatrixMulVecCond_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def MatrixCond_28 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def MatrixCondCond_10 : Prop := MatrixLinearIndependentCond_5 → MatrixMulVecCond_2 → MatrixCond_28 →
  MatrixMulVecCond

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def NumFieldBasisCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), BasisFinrankHouseGramSchmidtData F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * expLog F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def NumFieldMvPolyCond_78 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def MvPolyExpCond_3 : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k Q B' →
    DegreeOfCoeffCond ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), DegreeOfCoeffCond ℓ k P B →
    DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B'

def ArithAllDegreesFormCond_62 : Prop :=
  NumFieldBasisCond_4 → NumFieldMvPolyCond_78 → MvPolyExpCond_3 → ArithAllDegreesFormCond_32

end Arithmetic.AllDegreesForm

end
end

/- P.M66232 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
open NumberField Module Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]

theorem traceLeFinrank (z : F) :
    |((Algebra.trace ℚ F z : ℚ) : ℝ)| ≤ finrank ℚ F * house z := by
  have h : ((Algebra.trace ℚ F z : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ z) (fun σ => σ z) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h2 : |((Algebra.trace ℚ F z : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun φ _ => norm_embedding_le_house z φ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]

theorem zEqTrace {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (b' i * z) • b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have := congrArg (fun x => Algebra.trace ℚ F (b' j * x)) hα
    simpa [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hb, Finset.sum_ite_eq] using this
  have hspImpl : Submodule.span ℚ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℚ (Set.range b) := hspImpl ▸ Submodule.mem_top
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Finset.mul_sum, map_sum, map_smul, hb, Finset.sum_ite_eq]

theorem zEqTrace_2 {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (z * b i) • b' i := by
  have hb2 : ∀ i j, Algebra.trace ℚ F (b i * b' j) = if i = j then 1 else 0 := fun i j => by
    rw [mul_comm, hb j i]; simp [eq_comm]
  simpa [mul_comm] using zEqTrace hb2 z

theorem emptyEq {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (J : Finset (Fin a)) :
    ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) = ((phaseAux sc ∅ J : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_map, constantZeroNumberField]

theorem valueEqPhase {r : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : F) * ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux]

theorem mulEq_517 (Y : F →ₗ[ℚ] ℝ) (k : ℤ) (v : F) : Y ((k : F) * v) = k * Y v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, Rat.smul_def]
  simp

/-- 构造满足共轭绝对值条件的 g。 -/
theorem valueLeFinrank {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) :
    ∃ g : F, TraceHouseCond (fun i => valueAux sc (c i)) g ∧
      ∀ x : F, |Y x - (Algebra.trace ℚ F (g * x) : ℝ)| ≤
        η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by
  classical
  let n : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (J.map e)
  refine ⟨∑ i, (n i : ℚ) • b' i, fun j => ⟨n j, ?_⟩, fun x => ?_⟩
  · simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']
  have hYbEqLam : ∀ i, |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((valueAux sc (c i) : 𝓞 F) : F) - n i =
        ∑ J, (c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e)) := by
      rw [valueEqPhase, map_sum]
      simp only [n, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib,
          emptyEq s sc e constantZeroNumberField]
      congr 1
      exact Finset.sum_congr rfl fun J _ => mulEq_517 Y _ _
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hx := zEqTrace hb x
  have hStarEq_2 : Y x = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * Y
      ((valueAux sc (c i) : 𝓞 F) : F) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Rat.smul_def]
  have htx : ((Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℚ) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * n i := by
    rw [Finset.sum_mul, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have hdiff : Y x - (Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i) := by
    rw [hStarEq_2, htx, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have htermA : ∀ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) *
      (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)| ≤
      η * (finrank ℚ F * 2 ^ a * 8) * house x := by
    intro i
    rw [abs_mul]
    have ht := (traceLeFinrank (b' i * x)).trans
      (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    have hhx := house_nonneg x
    have coneAux_47 := house_nonneg (b' i)
    calc |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)| * |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i|
        ≤ (finrank ℚ F * (4 / G * house x)) * (2 ^ a * (2 * G) * η) :=
          mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbiAux hhx) (Nat.cast_nonneg _))) (hYbEqLam i) (abs_nonneg _)
            (by positivity)
      _ = η * (finrank ℚ F * 2 ^ a * 8) * house x := by field_simp; ring
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)|
      ≤ ∑ _i : Fin (finrank ℚ F), η * (finrank ℚ F * 2 ^ a * 8) * house x :=
          Finset.sum_le_sum fun i _ => htermA i
    _ = η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by simp [Finset.card_univ]; ring

theorem traceEq_23 (k : ℤ) (v : F) :
    Algebra.trace ℚ F ((k : F) * v) = k * Algebra.trace ℚ F v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, smul_eq_mul]

/-- 用归纳法证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) g。 -/
theorem traceRoundMap (g : F)
    (h : ∀ x : 𝓞 F, ∃ m : ℤ, |((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) - m| ≤ 1 / 4) :
    TraceHouseCond (id : 𝓞 F → 𝓞 F) g := by
  let t : 𝓞 F → ℝ := fun y => ((Algebra.trace ℚ F (g * y) : ℚ) : ℝ)
  have h0 : ∀ y, |t y - round (t y)| ≤ 1 / 4 := fun y => by
    obtain ⟨m, hm⟩ := h y
    exact (round_le _ m).trans hm
  have h2 : ∀ y : 𝓞 F, t (2 * y) = 2 * t y := fun y => by
    simp only [t]
    rw [show g * ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (g * y) by
      rw [show ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (y : F) by
        simp only [map_mul, RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]]; ring,
      traceEq_23]
    push_cast; ring
  have key : ∀ n : ℕ, ∀ y, |t y - round (t y)| ≤ 1 / 4 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro y
      have hA := ih (2 * y)
      have hB := h0 y
      rw [h2] at hA
      have hMatBd : round (2 * t y) = 2 * round (t y) := by
        have hlt : |((round (2 * t y) : ℤ) : ℝ) - ((2 * round (t y) : ℤ) : ℝ)| < 1 := by
          have : (1 : ℝ) / 4 / 2 ^ n ≤ 1 / 4 := by
            apply div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          push_cast
          calc |((round (2 * t y) : ℤ) : ℝ) - 2 * round (t y)|
              = |(2 * t y - 2 * round (t y)) - (2 * t y - round (2 * t y))| := by ring_nf
            _ ≤ |2 * t y - 2 * round (t y)| + |2 * t y - round (2 * t y)| := abs_sub _ _
            _ = 2 * |t y - round (t y)| + |2 * t y - round (2 * t y)| := by
                rw [← mul_sub, abs_mul, abs_two]
            _ < 1 := by linarith
        have h' : |round (2 * t y) - 2 * round (t y)| < 1 := by exact_mod_cast hlt
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
      rw [hMatBd] at hA
      push_cast at hA
      rw [← mul_sub, abs_mul, abs_two] at hA
      rw [pow_succ, ← div_div]
      linarith
  intro x
  refine ⟨round (t x), ?_⟩
  have hz : |t x - round (t x)| = 0 := by
    by_contra hNeA
    have hpos : 0 < |t x - round (t x)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hNeA)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
    have := key n x
    have h4 : (1 : ℝ) / 4 / 2 ^ n ≤ (1 / 2) ^ n := by
      rw [one_div_pow, div_div]
      exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
    linarith
  have : t x = round (t x) := by linarith [abs_eq_zero.1 hz]
  have h5 : ((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) = ((round (t x) : ℤ) : ℝ) := this
  exact_mod_cast h5

theorem tracePhase {r : ℕ} (s : Fin r → 𝓞 F) (g : F) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (g * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    {κ : Type} [Fintype κ] (n : κ → ℤ) (K : κ → Finset (Fin r)) :
    |((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ)| ≤ (∑ k, |(n k : ℝ)|) * η := by
  have he : ((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ) = ∑ k, (n k : ℝ) *
        (((Algebra.trace ℚ F (g * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ξ (K k)) := by
    rw [Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, traceEq_23]
    push_cast
    ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)

theorem sumMulSmulMulAssoc {b : Fin (finrank ℚ F) → 𝓞 F} {b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0)
    (m : Fin (finrank ℚ F) → ℤ) : TraceHouseCond b (∑ i, (m i : ℚ) • b' i) := fun j =>
  ⟨m j, by simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']⟩

theorem houseEq_6 (q : ℚ) : house (q : F) = |(q : ℝ)| := by
  have h : canonicalEmbedding F (q : F) = fun _ => ((q : ℝ) : ℂ) :=
    funext fun φ => by simp [canonicalEmbedding.apply_at]
  rw [house, h, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]

theorem houseBound_15 (q : ℚ) (x : F) : house (q • x) ≤ |(q : ℝ)| * house x := by
  rw [Rat.smul_def]
  exact (house_mul_le _ _).trans (by rw [houseEq_6])

/-- 清除分母后证明共轭绝对值的等式。 -/
theorem valueGt_2 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (k : Fin r) (hk : ∀ j, e j ≠ k)
    (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (tendsto16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) (h : F)
    (hh : ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x) :
    HouseFinrankCond (fun i => valueAux sc (c i)) ((s k : F) * h)
      (η * (8 * finrank ℚ F * (2 ^ a + C * house ((s k : 𝓞 F) : F)))) := by
  classical
  let m : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (insert k (J.map e))
  refine ⟨∑ i, (m i : ℚ) • b' i, sumMulSmulMulAssoc hb m, ?_⟩
  have hsk := house_nonneg ((s k : 𝓞 F) : F)
  have hmono : ∀ J : Finset (Fin a), ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) =
      (s k : F) * ((phaseAux sc ∅ J : 𝓞 F) : F) := by
    intro J
    have hKLeJ : k ∉ J.map e := by
      simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hk j hj
    simp [phaseEqProd, Finset.prod_insert hKLeJ, Finset.prod_map, constantZeroNumberField]
  have hSgEqSm : ∀ i, |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i = ∑ J, (c i J : ℝ) *
        (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e))) := by
      rw [valueEqPhase, Finset.mul_sum, map_sum]
      simp only [m, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hmono]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm, mulEq_517]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) -
          ξ (insert k (J.map e)))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hT : ∀ i, |((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) :
      ℝ) - m i|
      ≤ 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by
    intro i
    have h2 := hh ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))
    have h3 : house ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) ≤
        house ((s k : 𝓞 F) : F) * (2 * G) :=
      (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (tendsto16 i) hsk)
    rw [show (s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F) =
      h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) by ring]
    calc _ ≤ |((Algebra.trace ℚ F (h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))) : ℚ) : ℝ) -
            Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))| +
          |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| := abs_sub_le _ _ _
      _ ≤ η * C * (house ((s k : 𝓞 F) : F) * (2 * G)) + 2 ^ a * (2 * G) * η := by
          rw [abs_sub_comm]
          exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hη hC))) (hSgEqSm i)
      _ = 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by ring
  have hexpAux := zEqTrace_2 hb ((s k : F) * h)
  have hdiff : (s k : F) * h - ∑ i, (m i : ℚ) • b' i =
      ∑ i, (Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i := by
    conv_lhs => rw [hexpAux]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  refine (house_sum_le_sum_house _ _).trans ?_
  have htermA : ∀ i, house ((Algebra.trace ℚ F
      ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) •
      b' i) ≤ η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by
    intro i
    refine (houseBound_15 _ _).trans ?_
    rw [show (((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i : ℚ) : ℝ)) =
      ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i by
        push_cast; rfl]
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    calc _ ≤ (2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F))) * (4 / G) :=
          mul_le_mul (hT i) hbiAux (house_nonneg _) (by positivity)
      _ = η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by field_simp; ring
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i)
      ≤ ∑ _i : Fin (finrank ℚ F), η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) :=
        Finset.sum_le_sum fun i _ => htermA i
    _ = _ := by simp [Finset.card_univ]; ring

theorem arithmeticAllDegreesForm_37 {ι : Type} {b : ι → 𝓞 F} {x : F} {ε ε' : ℝ} (h : HouseFinrankCond b x ε)
    (hε : ε ≤ ε') : HouseFinrankCond b x ε' := by
  obtain ⟨g, hg, hx⟩ := h
  exact ⟨g, hg, hx.trans hε⟩

/-- 用归纳法证明 TraceHouseCond b (∑ g ∈ t, g) 等条件。 -/
theorem sumMemCard {ι : Type} {b : ι → 𝓞 F} (s' : F) (ε : ℝ) (t : Finset F)
    (ht : ∀ g ∈ t, TraceHouseCond b g ∧ HouseFinrankCond b (s' * g) ε) :
    TraceHouseCond b (∑ g ∈ t, g) ∧ HouseFinrankCond b (s' * ∑ g ∈ t, g) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ⟨0, by simp⟩, 0, fun i =>
        ⟨0, by simp⟩, by simpa using (house_intCast (K := F) 0).le⟩
  | insert g t hgt ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨hg1, hg2⟩ := ht g (Finset.mem_insert_self g t)
    rw [Finset.sum_insert hgt, Finset.card_insert_of_notMem hgt]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hg1 i
      obtain ⟨m', hm'⟩ := h1 i
      exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
    · obtain ⟨u, hu, hu'⟩ := hg2
      obtain ⟨u', hu2, hMulInvEq⟩ := h2
      refine ⟨u + u', fun i => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hu i
        obtain ⟨m', hm'⟩ := hu2 i
        exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
      · rw [show s' * (g + ∑ x ∈ t, x) - (u + u') = (s' * g - u) + (s' * ∑ x ∈ t, x - u') by ring]
        refine (house_add_le _ _).trans ?_
        push_cast
        linarith

theorem houseLePow {m : ℕ} (t : Fin m → 𝓞 F) (B : ℝ) (hB : 1 ≤ B)
    (ht : ∀ i, house ((t i : 𝓞 F) : F) ≤ B) (J : Finset (Fin m)) :
    house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ m := by
  classical
  have h1 : house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ J.card := by
    rw [phaseEqProd]
    induction J using Finset.induction_on with
    | empty => simpa using (house_intCast (K := F) 1).le
    | insert i J hIMemRange ih =>
      rw [Finset.prod_insert hIMemRange, Finset.card_insert_of_notMem hIMemRange, pow_succ']
      push_cast
      exact (house_mul_le _ _).trans (mul_le_mul (ht i) (by simpa using ih) (house_nonneg _)
        (by linarith))
  exact h1.trans (pow_le_pow_right₀ hB (by simpa using J.card_le_univ))

end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
end
end

/- P.M41267 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IdealsHouseEqSupTheory
open NumberField Module MvPolynomial

section Norms
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem numberFieldEqZero : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

theorem houseEqOne_3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

theorem houseEq (z : F) : house (-z) = house z := by
  simp only [house, map_neg, norm_neg]

theorem supportHouseEqHouse_8 (ℓ : ℝ) (η : MvPolynomial (Fin r) F)
    (s : Finset (Fin r →₀ ℕ)) (hs : η.support ⊆ s) :
    supportHouse_3 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, numberFieldEqZero, zero_mul]

theorem valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]

theorem supportHouseEqHouse_3 (ℓ : ℝ) (μ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial μ c : MvPolynomial (Fin r) F) = house c * Real.exp (ℓ * μ.degree) := by
  rw [supportHouseEqHouse_8 ℓ _ {μ} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial]
  simp

theorem supportHouseEqHouse (ℓ : ℝ) (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, supportHouseEqHouse_3]; simp

theorem supportHouseEqExp (ℓ : ℝ) (j : Fin r) :
    supportHouse_3 ℓ (X j : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  rw [X, supportHouseEqHouse_3, houseEqOne_3, Finsupp.degree_single]; simp

theorem addBound_36 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p + q) ≤ supportHouse_3 ℓ p + supportHouse_3 ℓ q := by
  classical
  rw [supportHouseEqHouse_8 ℓ (p + q) _ support_add,
    supportHouseEqHouse_8 ℓ p (p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_8 ℓ q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem unfoldSupportNegEq (ℓ : ℝ) (p : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-p) = supportHouse_3 ℓ p := by
  unfold supportHouse_3
  rw [support_neg]
  exact Finset.sum_congr rfl fun μ _ => by rw [coeff_neg, houseEq]

theorem subLeAdd_2 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p - q) ≤ supportHouse_3 ℓ p + supportHouse_3 ℓ q := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ q]; exact addBound_36 ℓ p (-q)

theorem sumBound_13 {ι : Type} (ℓ : ℝ) (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)

/-- 给出 supportHouse_3 ℓ (p * q) 的上界。 -/
theorem mulBoundAux_10 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p * q) ≤ supportHouse_3 ℓ p * supportHouse_3 ℓ q := by
  have hpq : p * q = ∑ μ ∈ p.support, ∑ ν ∈ q.support,
      monomial (μ + ν) (p.coeff μ * q.coeff ν) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => monomial_mul_monomial
  rw [hpq]
  refine (sumBound_13 ℓ _ _).trans ?_
  refine ((Finset.sum_le_sum fun μ _ => sumBound_13 ℓ _ _)).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
  rw [← supportHouse_3, supportHouseEqHouse_3, map_add]
  push_cast
  rw [mul_add, Real.exp_add]
  have h := house_mul_le (p.coeff μ) (q.coeff ν)
  have h1 := (Real.exp_pos (ℓ * μ.degree)).le
  have h2 := (Real.exp_pos (ℓ * ν.degree)).le
  calc house (p.coeff μ * q.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
      ≤ house (p.coeff μ) * house (q.coeff ν) *
          (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg h1 h2)
    _ = _ := by ring

theorem powBoundAux_62 (ℓ : ℝ) (p : MvPolynomial (Fin r) F) (n : ℕ) :
    supportHouse_3 ℓ (p ^ n) ≤ supportHouse_3 ℓ p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, supportHouseEqHouse, houseEqOne_3]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ p))

theorem mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  rw [← C_1, supportHouseEqHouse, h]

theorem prodBound_2 (ℓ : ℝ) (s : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using mvPolyLeOne_3 ℓ
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))

theorem supportHouseLeHouse_5 (ℓ t : ℝ) (x : Fin r → MvPolynomial (Fin r) F)
    (hx : ∀ k, supportHouse_3 ℓ (x k) ≤ t) (ν : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (aeval x (monomial ν c)) ≤ house c * t ^ ν.degree := by
  rw [aeval_monomial, algebraMap_eq]
  refine (mulBoundAux_10 ℓ _ _).trans ?_
  rw [supportHouseEqHouse]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg c)
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine (prodBound_2 ℓ _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _) fun i _ => ?_)
  exact (powBoundAux_62 ℓ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 ℓ _) (hx i) _)

/-- 给出 supportHouse_3 ℓ (aeval x (pderiv j H)) 的上界。 -/
theorem supportHouseLeExp_5 (ℓ β t : ℝ) (m : ℕ) (x : Fin r → MvPolynomial (Fin r) F)
    (H : MvPolynomial (Fin r) F) (j : Fin r) (ht0Aux : 0 ≤ t) (ht1Aux : t ≤ 1)
    (hx : ∀ k, supportHouse_3 ℓ (x k) ≤ t) (hH2 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0)
    (hCoeffEqZero : ∀ μ : Fin r →₀ ℕ, m ≤ μ.degree → H.coeff μ = 0)
    (hHc : ∀ μ, house (H.coeff μ) ≤ Real.exp β) :
    supportHouse_3 ℓ (aeval x (pderiv j H)) ≤ (m : ℝ) ^ (r + 1) * Real.exp β * t := by
  classical
  have hsupp : ∀ μ ∈ H.support, 2 ≤ μ.degree ∧ μ.degree < m := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff] at hμ
    exact ⟨not_lt.mp fun h => hμ (hH2 μ h), not_le.mp fun h => hμ (hCoeffEqZero μ h)⟩
  have htermA : ∀ μ ∈ H.support, supportHouse_3 ℓ (aeval x (pderiv j (monomial μ (H.coeff μ)))) ≤
      (m : ℝ) * Real.exp β * t := by
    intro μ hμ
    obtain ⟨h2, hm⟩ := hsupp μ hμ
    rw [pderiv_monomial]
    refine (supportHouseLeHouse_5 ℓ t x hx _ _).trans ?_
    rw [mul_comm (H.coeff μ), house_nat_mul]
    by_cases hj : μ j = 0
    · rw [hj, Nat.cast_zero, zero_mul, zero_mul]; positivity
    · have hle : Finsupp.single j 1 ≤ μ :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
      have hdegAux : (μ - Finsupp.single j 1).degree + 1 = μ.degree := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [map_add, Finsupp.degree_single]
      have hpowA : t ^ (μ - Finsupp.single j 1).degree ≤ t :=
        pow_le_of_le_one ht0Aux ht1Aux (by omega)
      have hFinsuppEq : (μ j : ℝ) ≤ m := by exact_mod_cast (Finsupp.le_degree j μ).trans hm.le
      exact mul_le_mul (mul_le_mul hFinsuppEq (hHc μ) (house_nonneg _) (Nat.cast_nonneg _)) hpowA
        (pow_nonneg ht0Aux _) (by positivity)
  have hcard : H.support.card ≤ m ^ r := by
    calc H.support.card = (H.support.image (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ))).card :=
          (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
      _ ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
          refine Finset.card_le_card fun f hf => ?_
          obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hf
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_range.mpr ((Finsupp.le_degree i μ).trans_lt (hsupp μ hμ).2)
      _ = m ^ r := by simp [Fintype.card_piFinset]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc supportHouse_3 ℓ (aeval x (pderiv j H))
      = supportHouse_3 ℓ (∑ μ ∈ H.support, aeval x (pderiv j (monomial μ (H.coeff μ)))) := by
        conv_lhs => rw [as_sum H]
        rw [map_sum, map_sum]
    _ ≤ ∑ μ ∈ H.support, (m : ℝ) * Real.exp β * t :=
        (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum htermA)
    _ = H.support.card * ((m : ℝ) * Real.exp β * t) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r * ((m : ℝ) * Real.exp β * t) := by
        gcongr
        exact_mod_cast hcard
    _ = (m : ℝ) ^ (r + 1) * Real.exp β * t := by ring

end Norms

section Ideals

/-- 用归纳法证明左端元素属于 Ideal.span (Set.range δ) ^ 2。 -/
theorem aevalMemIdeal_2 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (p : MvPolynomial σ R) (x δ : σ → S) :
    aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j ∈
      Ideal.span (Set.range δ) ^ 2 := by
  classical
  -- 对 p 作归纳，分别处理初始情形与归纳步骤。
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have h : aeval (x + δ) (p + q) - aeval x (p + q) - ∑ j, aeval x (pderiv j (p + q)) * δ j =
        (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) q - aeval x q - ∑ j, aeval x (pderiv j q) * δ j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [h]; exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have hs : ∑ j, aeval x (pderiv j p) * δ j ∈ Ideal.span (Set.range δ) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hp1 : aeval (x + δ) p - aeval x p ∈ Ideal.span (Set.range δ) := by
      have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hp) hs
      rwa [sub_add_cancel] at this
    have hsingle : ∑ j, aeval x (pderiv j (X n : MvPolynomial σ R)) * δ j = δ n := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        aeval x p * δ n + x n * ∑ j, aeval x (pderiv j p) * δ j := by
      rw [← hsingle, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    have hkeyAux : aeval (x + δ) (p * X n) - aeval x (p * X n) -
        ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        x n * (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) p - aeval x p) * δ n := by
      rw [hsum, map_mul, map_mul, aeval_X, aeval_X, Pi.add_apply]; ring
    rw [hkeyAux]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hp1 (Ideal.subset_span ⟨n, rfl⟩)

theorem powBoundAux_250 {R : Type} [CommRing R] (I L : Ideal R) : (I ⊔ L) ^ 2 ≤ I ^ 2 ⊔ L := by
  rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  have h1 : I * L ≤ L := Ideal.mul_le_right
  have h2 : L * I ≤ L := Ideal.mul_le_left
  have h3 : L * L ≤ L := Ideal.mul_le_left
  exact sup_le (sup_le le_sup_left (h1.trans le_sup_right))
    (sup_le (h2.trans le_sup_right) (h3.trans le_sup_right))

theorem idealSpan_13 {R : Type} [CommRing R] {r : ℕ}
    (p : MvPolynomial (Fin r) R) (hp : constantCoeff p = 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h : p ∈ Ideal.span ((X : Fin r → MvPolynomial (Fin r) R) '' Set.univ) := by
    rw [mem_ideal_span_X_image]
    intro μ hμ
    by_contra hNeA
    have hμ0 : μ = 0 := by
      ext i; by_contra hi; exact hNeA ⟨i, Set.mem_univ i, hi⟩
    rw [hμ0, MvPolynomial.mem_support_iff, ← constantCoeff_eq] at hμ
    exact hμ hp
  rwa [Set.image_univ] at h

theorem aevalIdeal {R : Type} [CommRing R] {r : ℕ}
    (x : Fin r → MvPolynomial (Fin r) R)
    (hx : ∀ k, x k ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)))
    (p : MvPolynomial (Fin r) R)
    (hp : p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R))) :
    aeval x p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h := Ideal.mem_map_of_mem (aeval x : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R) hp
  rw [Ideal.map_span] at h
  refine (Ideal.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simpa using hx k

theorem pderivIdeal {R : Type} [CommRing R] {r : ℕ} (H : MvPolynomial (Fin r) R)
    (hH2 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0) (j : Fin r) :
    pderiv j H ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  refine idealSpan_13 _ ?_
  rw [constantCoeff_eq, coeff_pderiv, hH2 _ (by simp), zero_mul]

end Ideals

section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]

theorem houseLeR (z : F) (c : ℝ)
    (h : ∀ w : InfinitePlace F, w z ≤ c) : house z ≤ c := by
  rw [house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : F →+* ℂ => ‖φ z‖₊)
  rw [hφ, coe_nnNorm, ← InfinitePlace.apply]
  exact h _

theorem houseBound_12 (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : house z⁻¹ ≤ c⁻¹ := by
  refine houseLeR _ _ fun w => ?_
  rw [map_inv₀]
  exact inv_anti₀ hc (h w)

theorem zNeZero (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : z ≠ 0 := by
  intro hz
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := h w
  rw [hz, map_zero] at this
  linarith

end primeAlgNumbers

/-- 利用单调性证明 2 * Real.exp (ℓ - A) ≤ 1 等条件。 -/
theorem expBound_51 (m r : ℕ) (ℓ β A : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hℓ : 0 ≤ ℓ)
    (hβ : 0 ≤ β) (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    2 * Real.exp (ℓ - A) ≤ 1 ∧ 2 * Real.exp (ℓ - A) ≤ Real.exp ℓ ∧
      Real.exp β * (2 * Real.exp (ℓ - A)) ≤ Real.exp ℓ ∧
      (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A))) ≤ 1 / 20 ∧
      Real.exp β * Real.exp (-A) ≤ 1 / 4 ∧ 4 ≤ Real.exp A ∧ Real.exp β ≤ Real.exp A := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hMLeR_2 : (r : ℝ) ≤ m * r := by nlinarith
  have h12 : 12 ≤ 3 * (m : ℝ) * (r + 3) := by nlinarith
  have hExpEqBy_49 : Real.exp (-12) ≤ 1 / 13 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (12 : ℝ)])
  have hExpEqExpLeExp_3 : Real.exp (ℓ - A) ≤ 1 / 13 := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqBy_49
  have hExpEqBy_44 : Real.exp (ℓ - A) ≤ Real.exp ℓ * (1 / 13) := by
    calc Real.exp (ℓ - A) ≤ Real.exp (ℓ + -12) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ℓ * Real.exp (-12) := Real.exp_add _ _
      _ ≤ Real.exp ℓ * (1 / 13) := by gcongr
  have hE := Real.exp_pos ℓ
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, Real.exp_le_exp.mpr (by linarith)⟩
  · calc Real.exp β * (2 * Real.exp (ℓ - A)) = 2 * Real.exp (ℓ + (β - A)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (ℓ + -12) := by gcongr; linarith
      _ = 2 * (Real.exp ℓ * Real.exp (-12)) := by rw [Real.exp_add]
      _ ≤ 2 * (Real.exp ℓ * (1 / 13)) := by gcongr
      _ ≤ Real.exp ℓ := by linarith
  · have hExpEqLogLeIffLeExp_3 : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hExpEqAddOneLeExp_3 : (r : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
    have hpowA : (m : ℝ) ^ (r + 1) ≤ Real.exp (((r : ℝ) + 1) * m) := by
      calc (m : ℝ) ^ (r + 1) ≤ Real.exp m ^ (r + 1) := pow_le_pow_left₀ (by positivity) hExpEqLogLeIffLeExp_3 _
        _ = Real.exp (((r : ℝ) + 1) * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hExpEqBy_45 : Real.exp (-8) ≤ 1 / 81 := by
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h8Aux : Real.exp 8 = Real.exp 2 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hExpEqBy_4 : (81 : ℝ) ≤ Real.exp 8 := by
        rw [h8Aux]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h2 4]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hExpEqBy_4
    calc (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A)))
        ≤ Real.exp r * (Real.exp (((r : ℝ) +   1) * m) * Real.exp β * (2 * Real.exp (ℓ - A))) := by
          gcongr
      _ = 2 * Real.exp (r + ((r : ℝ) + 1) * m  + β + (ℓ - A)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-8) := by gcongr; nlinarith
      _ ≤ 1 / 20 := by linarith
  · rw [← Real.exp_add]
    linarith [(Real.exp_le_exp.mpr (by linarith : β + -A ≤ -12)).trans hExpEqBy_49]
  · linarith [Real.add_one_le_exp A]

theorem elimE2 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPHouse s m i₁ i₂ β A) (i : Fin r) :
    N.suppIdeal i = (X i - C ((N.a i : 𝓞 F) : F) * X i₁) +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
  rw [MvPHouse.suppIdeal, mvPolyAux_120, aeval_eq_bind₁, map_bind₁, ← aeval_eq_bind₁]
  simp only [map_add, map_sub, map_mul, map_X, map_C, aeval_X]

end Arithmetic.AllDegreesForm.IdealsHouseEqSupTheory
end
end

/- P.M10169 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
open NumberField Module Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

/-- 逐点验证和式的等式。 -/
theorem ringOfIntegersEqZero {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (phaseAux s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (phaseAux s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have hvAux : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJA : ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (phaseAux s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (phaseAux s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have hPhaseEq : phaseAux (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((phaseAux s ∅ J : 𝓞 F) : F) := by
      simp [phaseEqProd, map_prod]
    simp only [RingHom.coe_coe] at hPhaseEq ⊢
    rw [hPhaseEq, hJA, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have hv0Aux := Matrix.eq_zero_of_vecMul_eq_zero hE hvAux
  have hviImpl : v i = 0 := congrFun hv0Aux i
  have : ((∑ J, ((ω.repr (phaseAux s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← hviImpl]; push_cast; rfl
  exact_mod_cast this

theorem ringOfIntegersEq (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

/-- 改写后证明与Y有关的存在性结论。 -/
theorem mEq_22 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := ringOfIntegersEq (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have topAux_64 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, topAux_64]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

/-- 用反证法证明 NumFieldLiftValueHouseData s Λ。 -/
theorem ringOfIntegersBasis {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (expAux_163 C ThetaHeightBounds Λ : ℝ) (hValuePos_40 : 0 < expAux_163) (hC : 0 ≤ C)
    (housePhase : ∀ J, house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ ThetaHeightBounds)
    (polynomialPadicAlgCl_2 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ expAux_163 →
      (∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, TraceHouseCond (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (finsuppSingle_53 : expAux_163 * (1 + C * ThetaHeightBounds) < 1) (hKC : MatrixMulVecCond)
    (realAux_47 : ((2 : ℝ) ^ r) ^ 2 / expAux_163 ≤ Real.exp Λ) (finrankAux_24 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    NumFieldLiftValueHouseData s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have hrepr : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (valueAux s c) i = ∑ J, c J * ω.repr (phaseAux s ∅ J) i := by
    intro c i
    simp only [valueAux, phaseEqProd, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have hzeroA : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (phaseAux s ∅ J) i = 0) →
      valueAux s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [hrepr, h i, Finsupp.coe_zero, Pi.zero_apply]
  have hTraceEq_11 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((valueAux s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) := by
    intro h c
    rw [valueEqPhase, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, traceEq_23]
  let mat52 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (phaseAux s ∅ (mat52.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → valueAux s (k ∘ mat52) = 0 := by
    intro k hk
    refine hzeroA _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp mat52]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M expAux_163 hValuePos_40 (by
    intro ξ y hGt_13 k hk
    obtain ⟨Y, hY⟩ := ringOfIntegersEq (fun i => y (eι i))
    have hAddEqZero_10 : ∀ J, Y ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (mat52 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y (ξ ∘ mat52) expAux_163 hValuePos_40.le le_rfl (fun J => by
      rw [hAddEqZero_10]; exact hGt_13 (mat52 J))
    choose m hm using fun J => hSubalgebraEqMulLeMulOfNonnegRight (phaseAux s ∅ J)
    have heq : ∀ J, ξ (mat52 J) = m J := by
      intro J
      have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ expAux_163 := by
        rw [hAddEqZero_10]; exact hGt_13 (mat52 J)
      have h3 : ((Algebra.trace ℚ F (h * ((phaseAux s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : expAux_163 * C * house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ expAux_163 * C * ThetaHeightBounds :=
        mul_le_mul_of_nonneg_left (housePhase J) (by positivity)
      have h5 : |((ξ (mat52 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (mat52 J) : ℝ) - m J|
            = |((ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)) +
                (Y ((phaseAux s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have h6Aux : |ξ (mat52 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6Aux)
    have hvAux := hmul k hk
    have ht := hTraceEq_11 h (k ∘ mat52)
    rw [hvAux] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ mat52) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h8Aux : ∑ J, m J * (k ∘ mat52) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp mat52, ← h8Aux]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have valuationAlgebraMap_5 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, hk0Aux, factorialAux_2⟩ := hK (x ∘ mat52.symm) (fun i => by
      have h1 := ringOfIntegersEqZero s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp mat52]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ mat52, hmul k hk0Aux, fun J => ?_⟩
    have h1 := factorialAux_2 (mat52 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ realAux_47)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, valueAux s (c + c') = valueAux s c + valueAux s c' := by
    intro c c'
    simp [valueAux, add_mul, Finset.sum_add_distrib]
  have carrier18 : ∀ x : 𝓞 F, ∃ c, valueAux s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => valueAux s c
        map_zero' := by simp [valueAux]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, isSymmAux_36, hStarEq_2⟩ := mEq_22 V.range x₀ hx₀
    have hmono : ∀ J, phaseAux s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, valueAux, Pi.single_apply]⟩
    choose ξ hξ using fun J => isSymmAux_36 _ (hmono J)
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y ξ 0 le_rfl hValuePos_40.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := hSubalgebraEqMulLeMulOfNonnegRight x₀
    refine hStarEq_2 ⟨m, ?_⟩
    have h1 := hLogEqBy_16 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, valuationAlgebraMap_5⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have hAevalEq_9 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hPle : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases hJA : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := hJA
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro labOfApply _ hNeA; simp [Finset.map_inj, hNeA]
        · simp
      rw [this]; exact hc i J'
    · push Not at hJA
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [hJA J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := carrier18 x
  have hPhaseEq : ∀ (φ : F →+* ℂ) J, phaseAux (fun i => φ (s i)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [phaseEqProd, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [hPhaseEq]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, valueEqPhase, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, hAevalEq_9 i (fun J => φ ((phaseAux s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [valueEqPhase, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [emptyEq s sc e constantZeroNumberField]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [zEqTrace hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, hValueNonneg_66, hc₁⟩ := valuationAlgebraMap_5 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, hValueNonneg_66, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (traceLeFinrank _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hbiAux (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hPle i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right finrankAux_24 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem phaseEq_2 {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((phaseAux s ∅ (A ∪ B) : 𝓞 F) : F) = ((phaseAux s ∅ A : 𝓞 F) : F) * ((phaseAux s ∅ B : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_union hAB]

theorem houseBound_25 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((valueAux t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((phaseAux t ∅ J : 𝓞 F) : F) := by
  rw [valueEqPhase]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

/-- 构造满足维数条件的 m。 -/
theorem traceLeFinrank_2 {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j)
    (aevalMemSubmod_2 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubmod_2 j)
    (tiA : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (chooseBasisIndex : ∀ j, s (e₄ j) = tiA j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (tendsto16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : TraceHouseCond (fun i => valueAux sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (integerAux_19 : HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (FAux GaloisOrbitLemmas BddDegreeCond_3 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - valueAux aevalMemSubmod_2 cf ∧ ∀ J, |(cf J : ℝ)| ≤ FAux)
    (hHT : ∀ J, house ((phaseAux aevalMemSubmod_2 ∅ J : 𝓞 F) : F) ≤ GaloisOrbitLemmas)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ BddDegreeCond_3 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ BddDegreeCond_3 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * FAux * η + finrank ℚ F * 2 ^ a₄ *
        (BddDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * BddDegreeCond_3 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have hunitAux_5 : 0 ≤ BddDegreeCond_3 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ FAux := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have hHouseNonnegEq : 0 ≤ GaloisOrbitLemmas := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • valueAux sc (c i)
  have hValueEq_9 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have hValueEq_2 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    rw [hValueEq_9]
    conv_lhs => enter [1]; rw [zEqTrace hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hLogHeightEq_11 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [hValueEq_2]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (houseBound_15 _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (tendsto16 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have hTraceEq_3 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((valueAux sc (c i) : 𝓞 F) : F) := by
      rw [hValueEq_9]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, traceEq_23, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, hChooseBasisIndex_5, hci⟩ := hinf z
  obtain ⟨δ, hδ, hMinLeRightEq⟩ := integerAux_19
  have hDegEq_2 : house ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * FAux * GaloisOrbitLemmas := by
    refine (houseBound_25 aevalMemSubmod_2 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((phaseAux aevalMemSubmod_2 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), FAux * GaloisOrbitLemmas :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * FAux * GaloisOrbitLemmas := by simp [Finset.card_univ]; ring
  have hHouseEqBy : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas := by
    rw [← hz]
    have e1 : ((x' - valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add hLogHeightEq_11 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using hDegEq_2
  set finrankAux_34 := BddDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas)) with finrankAux_33
  have hci' : ∀ i J, |(ci i J : ℝ)| ≤ finrankAux_34 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) hunitAux_5)
  have hAbsNonnegEq_5 : 0 ≤ finrankAux_34 := (abs_nonneg _).trans (hci' ⟨0, Module.finrank_pos⟩ ∅)
  have hWittVectorEq_4 : x' = valueAux aevalMemSubmod_2 cf + (∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have cofNorm : ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((phaseAux s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [valueEqPhase]
    simp_rw [emptyEq s aevalMemSubmod_2 e₃ chooseBasisIndex_3]
  have hT2Impl : ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((phaseAux s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, valueEqPhase, valueEqPhase, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [phaseEq_2 s hd, emptyEq s tiA e₄ chooseBasisIndex, emptyEq s sc e₁ chooseBasisIndex_2]
    ring
  obtain ⟨maxLeMaxRightMap, hMBound⟩ := hδ z₁
  simp only [id] at hMBound
  have E1Impl := tracePhase s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := tracePhase s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← cofNorm] at E1Impl
  rw [← hT2Impl] at E2
  have SpecialClosureComplexity : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * BddDegreeCond_3 := by
    refine (traceLeFinrank _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul hMinLeRightEq hChooseBasisIndex_5 (house_nonneg _) ((house_nonneg _).trans hMinLeRightEq)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * FAux := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), FAux := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * FAux := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * finrankAux_34 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), finrankAux_34 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (hci' _ _) (hc _ _) (abs_nonneg _) hAbsNonnegEq_5
      _ = _ := by simp [Finset.card_univ]; ring
  have ringKrullDimAux : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [hWittVectorEq_4]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap, ?_⟩
  rw [hTraceEq_3, ringKrullDimAux, hMBound]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((maxLeMaxRightMap : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
end
end

/- P.M96562 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
open NumberField Module MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def univImage_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

lemma univImageMembership {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ univImage_2 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma univImageLePow (k : ℕ) : (univImage_2 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

lemma finsuppEqSum_3 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)

private lemma houseEqZero_5 : house (0 : F) = 0 := by simp [house]

private lemma houseEqOne_4 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

private lemma houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]

lemma valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

lemma houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ supportHouse_3 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
    exact valueNonneg_41 ℓ η

lemma addBound_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [houseEq_4 ℓ (support_add (p := η) (q := η')),
    houseEq_4 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    houseEq_4 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

lemma unfoldSupportNegEq (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  unfold supportHouse_3
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]

lemma subLeAdd_2 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η - η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ η']
  exact addBound_36 ℓ η (-η')

private lemma supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]

lemma sumBound_13 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)

lemma monomialLeHouse (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    supportHouse_3 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma mvPolyLeHouse (ℓ : ℝ) (x : F) : supportHouse_3 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (monomialLeHouse ℓ 0 x).trans ?_
  simp

lemma mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvPolyLeHouse (r := r) ℓ (1 : F)
  rw [houseEqOne_4] at this
  simpa using this

lemma supportHouseLeExp_2 (ℓ : ℝ) (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := monomialLeHouse (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [houseEqOne_4, one_mul] at this
  simpa [X, Finsupp.degree_single] using this

/-- 给出 supportHouse_3 ℓ (η * η') 的上界。 -/
lemma mulBoundAux_10 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (sumBound_13 ℓ _ _).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (monomialLeHouse ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma powBoundAux_62 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (η ^ k) ≤ supportHouse_3 ℓ η ^ k := by
  induction k with
  | zero => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ η))

lemma supportHouseLeHouse (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (C x * η) ≤ house x * supportHouse_3 ℓ η :=
  (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvPolyLeHouse ℓ x) (valueNonneg_41 ℓ η))

lemma supportHouseLePow_2 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : DegreeOfCoeffCond ℓ k P
    B) :
    supportHouse_3 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ univImage_2 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact univImageMembership fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [houseEq_4 ℓ hsub]
  calc ∑ μ ∈ univImage_2 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ univImage_2 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (univImage_2 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast univImageLePow k

lemma prodBound_2 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))

lemma aevalLeSupport_2 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (supportHouseLeHouse ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (prodBound_2 ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _)
    (fun i _ => powBoundAux_62 ℓ _ _))
end Norm

section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}

def icoAux_7 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)

private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp

private lemma coeffEq_70 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp

lemma icoEq {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (icoAux_7 m x) = icoAux_7 m (φ x) := by
  simp [icoAux_7, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]

lemma coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0) (hg : DegreeCoeffCond b g
    0) :
    DegreeCoeffCond (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, mvPolyEqZero_18]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, mvPolyEqZero_18, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, mvPolyEqZero_18,         mul_zero]

private lemma absurdNotLtZero_2 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond a (f * g) 0 := by
  have h0 : DegreeCoeffCond 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using coeffMulSumEqZero hf h0

private lemma sumMembership_44 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, DegreeCoeffCond a (f i) 0) : DegreeCoeffCond a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvPolyEqZero_18]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvPolyEqZero_18]

lemma degreeFinsupp_2 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : DegreeCoeffCond k (f
    ^ k) 0 := by
  have h1 : DegreeCoeffCond 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvPolyEqZero_18]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih h1

lemma icoAux_5 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) 0 := by
  rw [icoAux_7, Finset.sum_mul]
  apply sumMembership_44
  intro k hk
  have hmkImpl : m ≤ k := (Finset.mem_Ico.mp hk).1
  have hpowA : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmkImpl]
  rw [hpowA]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact absurdNotLtZero_2 (degreeFinsupp_2 hx m) _

/-- 借助整数运算证明 DegreeCoeffCond m (icoAux_7 m x * g) g。 -/
lemma icoAux_8 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      icoAux_7 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [icoAux_7, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have hlowAux : DegreeCoeffCond m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sumMembership_44
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hpowA : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowA]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact absurdNotLtZero_2 (degreeFinsupp_2 hy m) _
  intro μ hμ
  have h := hlowAux μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      icoAux_7 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeffEq_70, h, mvPolyEqZero_18, zero_add]

lemma powerSeriesEqEval (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        (add_zero)]

/-- 逐步推得 (icoAux_7 m x).degreeOf i ≤ 2 * m - 1。 -/
lemma icoLeMul (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (icoAux_7 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [icoAux_7, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, realAux_88⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have hk2Aux : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have htermA : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i realAux_88).trans htermA
end ExpSr

section Trace
variable {F : Type} [Field F] [NumberField F]

private lemma normLeHouse_6 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this

lemma traceLeFinrank (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact normLeHouse_6 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]

lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnNorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this

lemma linearMapEqFinBasis (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl

open Classical in
/-- 分情况证明和式的等式。 -/
lemma sumEq_113 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := linearMapEqFinBasis (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]

lemma valueNonneg_48 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this

lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  unfold logAux_4 finrankExp
  have h0 := valueNonneg_48 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith

lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity

lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega

lemma finrankLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (indicator2 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := h3
    _ ≤ Real.exp 1 ^ indicator2 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (indicator2 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace

end Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
end
end

/- P.M70031 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPoly_43 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}
  , add_mem' {p q} hp hq ν hν hdegAux := by
      classical
      rcases Finset.mem_union.1 (support_add hν) with h | h
      exacts [hp ν h hdegAux, hq ν h hdegAux]
    zero_mem' ν hν := by simp at hν
    smul_mem' c p hp ν hν hdegAux := by
      classical
      rw [smul_eq_mul] at hν
      obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
      rw [map_add] at hdegAux ⊢
      exact le_add_left (hp b hb (by omega)) }

private theorem idealMulLe (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    idealMvPoly_43 (R := R) f m s * idealMvPoly_43 f m t ≤ idealMvPoly_43 f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν hdegAux => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at hdegAux ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))

private theorem arithmeticAllDegreesForm_58 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    idealMvPoly_43 (R := R) f m t ≤ idealMvPoly_43 f m s :=
  fun _ hp ν hν hdegAux => h.trans (hp ν hν hdegAux)

private theorem powSuccSuccMul_2 (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, idealMvPoly_43 (R := R) f m s ^ n ≤ idealMvPoly_43 f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (powSuccSuccMul_2 f m s n)).trans (idealMulLe f m _ _)

private theorem finsuppDegree (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    idealMvPoly_43 (R := R) Finsupp.degree m m ≤ idealMvPoly_43 f m t :=
  fun _ hp ν hν hdegAux => absurd (hp ν hν hdegAux) (by omega)

private theorem monomialMembership_3 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ idealMvPoly_43 f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]

private theorem subMemFinsupp {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m a b) :
    a - b ∈ idealMvPoly_43 Finsupp.degree m m :=
  fun ν hν hdegAux => absurd (by rw [coeff_sub, h ν hdegAux, sub_self]) (mem_support_iff.1 hν)

private theorem pMemFinsupp {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ idealMvPoly_43 Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have real32 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst real32
  exact mem_support_iff.1 hν h

private theorem lowLeIdeal {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact pMemFinsupp (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using powSuccSuccMul_2 (R := R) Finsupp.degree m 1 m

private def MonomCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ idealMvPoly_43 f m (f α + 1)

private theorem MonomCond.zModIff {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomCond f m α a) : a ∈ idealMvPoly_43 f m (f α) := by
  have := add_mem (arithmeticAllDegreesForm_58 f m (Nat.le_succ _) h) (monomialMembership_3 f m α)
  rwa [sub_add_cancel] at this

private theorem MonomCond.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : MonomCond f m α a) (hb : MonomCond f m β b) :
    MonomCond f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold MonomCond
  rw [e, map_add]
  exact add_mem
    (arithmeticAllDegreesForm_58 f m (by omega) (idealMulLe f m _ _ (Ideal.mul_mem_mul ha hb.zModIff)))
    (arithmeticAllDegreesForm_58 f m (by omega)
      (idealMulLe f m _ _ (Ideal.mul_mem_mul (monomialMembership_3 f m α) hb)))

private theorem monomialCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    MonomCond (R := R) f m 0 1 := by
  unfold MonomCond
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _

private theorem monomialCondMemProd {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, MonomCond f m (α i) (a i)) :
    MonomCond f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monomialCond f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem MonomCond.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomCond f m α a) (n : ℕ) :
    MonomCond f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    monomialCondMemProd f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h

private def mapDomainAux_2 (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1

private theorem addEqDegree (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    mapDomainAux_2 i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [mapDomainAux_2, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]

private def finsuppApplyAddHom (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • mapDomainAux_2 i₁ + Finsupp.applyAddHom i₂

private theorem mapDomainEq_6 (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    finsuppApplyAddHom K i₁ i₂ ν = K * mapDomainAux_2 i₁ ν + ν i₂ := by
  simp [finsuppApplyAddHom]

private theorem finsuppEqAdd_10 (K : ℕ) (i₁ i₂ i : Fin r) :
    finsuppApplyAddHom K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [mapDomainEq_6, mapDomainAux_2, Finsupp.weight_single, one_smul, Finsupp.single_apply]

private theorem addBound_439 {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ DegreeMvPoCond i₁ i₂ ν μ) : finsuppApplyAddHom (m + 2) i₁ i₂ ν ≤ finsuppApplyAddHom (m + 2) i₁ i₂ μ := by
  rw [mapDomainEq_6, mapDomainEq_6]
  have hν' := addEqDegree i₁ ν
  have hμ' := addEqDegree i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold DegreeMvPoCond at h
  rcases Nat.lt_or_ge (mapDomainAux_2 i₁ ν) (mapDomainAux_2 i₁ μ) with hlt | hgeAux
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : mapDomainAux_2 i₁ ν = mapDomainAux_2 i₁ μ := by omega
    rw [he]
    omega

/-- 分情况证明关于代入值的断言。 -/
private theorem monomialCondFinsupp {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : ConstantCoeffMvPolyCond m Φ G) (hrep : IdealSpanCond m i₁ i₂ G Γ) (i : Fin r) :
    MonomCond (finsuppApplyAddHom (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := finsuppApplyAddHom (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ idealMvPoly_43 (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    monomialMembership_3 f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ idealMvPoly_43 (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact subMemFinsupp this
  have sm679 : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ idealMvPoly_43 (R := R) f m t :=
    fun j t ht => by
      have := add_mem (finsuppDegree f m t (hG j)) (arithmeticAllDegreesForm_58 f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine sm679 j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (powSuccSuccMul_2 f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine sm679 i₂ _ ?_
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m t) := fun t =>
    (lowLeIdeal fun j => (hinv.1 j).1).trans (Ideal.comap_mono (finsuppDegree f m t))
  have hmainA : Γ i - G i ∈
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, finsuppEqAdd_10]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (arithmeticAllDegreesForm_58 f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (arithmeticAllDegreesForm_58 f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (arithmeticAllDegreesForm_58 f m (by omega))))
          (hT.trans (Ideal.comap_mono (arithmeticAllDegreesForm_58 f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold MonomCond
  rw [e]
  exact add_mem hmainA (finsuppDegree f m _ (hG i))

/-- 用反证法证明条件 MvPolyDegreeCond。 -/
theorem hleadMonomCond : MvPolyDegreeCond := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν algebraMapAux_156
  classical
  set f := finsuppApplyAddHom (m + 2) i₁ i₂
  have hlead : MonomCond f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := monomialCondMemProd f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (monomialCondFinsupp h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := addBound_439 hν algebraMapAux_156
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]

end Arithmetic.AllDegreesForm
end
end
