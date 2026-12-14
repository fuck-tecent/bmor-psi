import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Defs.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

section
variable {X Y : Type}

/- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

/- Read matrix as (output × input) coefficient tensor -/
def vec {R : Type*} (M : Matrix X Y R) (p : X × Y) := M p.1 p.2

/- Operator norm bound (valid irrespective of matrix norm scopes) -/
def Op [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : Y → ℂ, eu (M *ᵥ u) ≤ b * eu u

end

structure Thermal (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  pos {X} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  smul {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    ρ L (c • x) = ‖c‖ ^ t * ρ L x
  continuous {X} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : Op M b) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, ρ L (x i) ^ (width s + t)⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : Profile.Block s L x) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) :
    ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, ρ L (x i) ^ (width s + t/2)⁻¹

variable {t : ℝ}

/- Address a price coordinate. -/
structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ

instance instCoordFin :
    ∀ (self : Coord), Finite self.X :=
  @Coord.fin

instance instCoordNe :
    ∀ (self : Coord), Nonempty self.X :=
  @Coord.ne

def Thermal.eval (P : Thermal t) (c : Coord) : ℝ := P.ρ c.layout c.val

instance : TopologicalSpace (Thermal t) :=
  TopologicalSpace.induced Thermal.eval inferInstance

/- Log nat, default 0 -/
def Thermal.log (P : Thermal t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) := Real.log (P.ρ L x)

/- Thermal upper bounds relative to a profile `v`, an embedding `σ`,
and a subfield `K`. Only the values of σ on K matter. -/
structure ProfileBound (P : Thermal t) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Move.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

/- Cold price (nat log), default 0 -/
def ice {X : Type} (v : Profile) (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  Real.log (v.ρ L x)

def reward (t g : ℝ) : ℝ :=
  (t / 2 - 4 * g) * Real.log 2 - t ^ 2 * Real.log 2 ^ 2 / (2 * g)

def Move {X : Type} (t : ℝ) (L L' : Layout Plane X) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d a b : I → Plane) (A B : I → X → Bool),
    (∀ i, d i ≠ 0 ∧ L.At (a i) (A i) ∧ L.At (b i) (B i)) ∧
    (∀ s x y, L.rel s x y →
      (∀ i, a i + d i = s → A i x = A i y) →
      (∀ i, b i - d i = s → B i x = B i y) →
      L'.rel s x y) ∧
    r ≤ ∑ i, reward t ‖d i‖

namespace Move

lemma refl {X : Type} (t : ℝ) (L : Layout Plane X) : Move t L L 0 :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, fun _ _ _ h _ _ => h, by simp⟩

lemma pi {t : ℝ} {J : Type} [Fintype J] {X : J → Type}
    {L L' : ∀ j, Layout Plane (X j)} {r : J → ℝ}
    (h : ∀ j, Move t (L j) (L' j) (r j)) :
    Move t (Layout.pi L) (Layout.pi L') (∑ j, r j) := by
  choose I inst d a b A B h using h
  refine ⟨(j : J) × I j, inferInstance,
    (fun i => d i.1 i.2), (fun i => a i.1 i.2), (fun i => b i.1 i.2),
    (fun i x => A i.1 i.2 (x i.1)), (fun i x => B i.1 i.2 (x i.1)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d0,ha,hb⟩ := (h i.1).1 i.2
    exact ⟨d0, fun _ _ he => ha _ _ (he i.1), fun _ _ he => hb _ _ (he i.1)⟩
  · intro s x y he ha hb j
    exact (h j).2.1 s _ _ (he j) (fun i => ha ⟨j,i⟩) (fun i => hb ⟨j,i⟩)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => (h j).2.2

lemma pow {X : Type} {t : ℝ} {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (n : ℕ) :
    Move t (L.pow n) (L'.pow n) (n*r) := by
  simpa using pi (fun _ : Fin n => h)

end Move

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Height.lean -/
section

/- ## Bridge theorem and its height input -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped BigOperators

/- Dyadic smallness, using integral levels. -/
def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)

/- Height input: simultaneous archimedean and dyadic obstruction,
with natural log rates. -/
def Height (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (T : X → K), T ≠ 0 →
    (∀ i, IsIntegral ℤ (T i)) →
    ∀ (a : (K →+* ℂ) → ℝ) (b δ : ℝ), 0 < δ →
      ∑ σ, (a σ + b) < 0 →
      ¬ ∀ᶠ n : ℕ in atTop,
        let Cheap (E : (Fin n → X) → K) :=
          v.ρ (L.pow n) (K.subtype ∘ (tpow T n - E))
            ≤ Real.exp (n * (ice v L (K.subtype ∘ T) - δ))
        (∀ σ : K →+* ℂ, ∃ E, Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n * a σ)) ∧
          (∃ E, Cheap E ∧ DyadicNormBound E (Real.exp (n * b)))

def Stable (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ) (z : Plane),
    v.ρ (L.map (z + ·)) x = v.ρ L x

def Bridge (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {t r : ℝ}, 0 < t → Move t L L' r →
    ∀ T : X → K, T ≠ 0 → (∀ i, IsIntegral ℤ (T i)) →
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * ice v L' (K.subtype ∘ T) - ice v L (K.subtype ∘ T) + r ≤
        (∑ σ : K →+* ℂ, (P σ).log L (σ ∘ T)) / Fintype.card (K →+* ℂ)

/- Assembly: the Archimedean bridge inequality on each integral test. -/
def BridgeBound : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∀ (v : Profile), v.Tight → Stable v → Height K v → Bridge K v

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean -/
section

/- Euclidean and operator norm basics. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

lemma eu_nonneg (x : X → ℂ) : 0 ≤ eu x := norm_nonneg _

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

lemma eu_pos {x : X → ℂ} (hx : x ≠ 0) : 0 < eu x := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))

lemma eu_add (x y : X → ℂ) : eu (x + y) ≤ eu x + eu y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

lemma eu_smul (c : ℂ) (x : X → ℂ) : eu (c • x) = ‖c‖ * eu x :=
  norm_smul c (WithLp.toLp 2 x)

lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

lemma eu_sq (x : X → ℂ) : eu x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

lemma norm_le_eu (x : X → ℂ) (i : X) : ‖x i‖ ≤ eu x := by
  rw [← sq_le_sq₀ (norm_nonneg _) (eu_nonneg _), eu_sq]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma eu_sum (s : Finset I) (x : I → X → ℂ) :
    eu (∑ i ∈ s, x i) ≤ ∑ i ∈ s, eu (x i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (eu_add ..).trans (by gcongr)

lemma eu_tmul (x : X → ℂ) (y : Y → ℂ) :
    eu (tmul x y) = eu x * eu y := by
  apply (sq_eq_sq₀ (eu_nonneg _) (mul_nonneg (eu_nonneg _) (eu_nonneg _))).mp
  rw [mul_pow, eu_sq, eu_sq, eu_sq, Fintype.sum_prod_type]
  simp only [tmul, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

lemma eu_tpi [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → ℂ) : eu (tpi x) = ∏ i, eu (x i) := by
  apply (sq_eq_sq₀ (eu_nonneg _) (Finset.prod_nonneg fun _ _ => eu_nonneg _)).mp
  simp only [eu_sq, ← Finset.prod_pow, Fintype.prod_sum, tpi, norm_prod]

lemma eu_tpow (x : X → ℂ) (n : ℕ) : eu (tpow x n) = eu x ^ n := by
  simp [tpow, eu_tpi]

@[simp]
lemma eu_single [DecidableEq X] (i : X) (c : ℂ) : eu (Pi.single i c : X → ℂ) = ‖c‖ := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (norm_nonneg _), eu_sq, Finset.sum_eq_single i] <;> simp +contextual

@[simp]
lemma eu_conj (x : X → ℂ) : eu (conj ∘ x) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]; simp

lemma eu_comp_equiv (x : X → ℂ) (e : Y ≃ X) : eu (x ∘ e) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)

lemma eu_comp_le (x : X → ℂ) {f : Y → X} (hf : Function.Injective f) :
    eu (x ∘ f) ≤ eu x := by
  rw [← sq_le_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image f))
    (f := fun i => ‖x i‖ ^ 2) (fun i _ _ => sq_nonneg _)
  rwa [Finset.sum_image hf.injOn] at this

lemma op_iff [DecidableEq Y] (M : Matrix X Y ℂ) (b : ℝ) : Op M b ↔ ‖M‖ ≤ b := by
  constructor
  · rintro ⟨h, hm⟩
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ h (fun v => hm v.ofLp)
  · exact fun h => ⟨(norm_nonneg _).trans h, fun x =>
      (M.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_right h (eu_nonneg _))⟩

namespace Op
variable {M : Matrix X Y ℂ} {a b : ℝ}

lemma norm [DecidableEq Y] (M : Matrix X Y ℂ) : Op M ‖M‖ := (op_iff ..).mpr le_rfl

lemma mono (h : Op M a) (hle : a ≤ b) : Op M b := (op_iff ..).mpr (((op_iff ..).mp h).trans hle)

lemma sq (h : Op M a) (x) : eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (eu_nonneg _) (h.2 x) 2

lemma of_sq (h : 0 ≤ a) (hm : ∀ x, eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2) : Op M a :=
  ⟨h, fun x => (sq_le_sq₀ (eu_nonneg _) (mul_nonneg h (eu_nonneg _))).mp (by rw [mul_pow]; exact hm x)⟩

lemma one [DecidableEq X] : Op (1 : Matrix X X ℂ) 1 := ⟨zero_le_one, by simp⟩

lemma mul {N : Matrix Y Z ℂ} (h : Op M a) (g : Op N b) : Op (M * N) (a * b) := by
  rw [op_iff] at *
  exact (M.l2_opNorm_mul N).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

lemma sum (s : Finset I) {M : I → Matrix X Y ℂ} {a : I → ℝ} (h : ∀ i ∈ s, Op (M i) (a i)) :
    Op (∑ i ∈ s, M i) (∑ i ∈ s, a i) := by
  simp only [op_iff] at *
  exact norm_sum_le_of_le _ h

lemma conjTranspose (h : Op M a) : Op Mᴴ a := by
  rwa [op_iff, Matrix.l2_opNorm_conjTranspose, ← op_iff]

lemma conj_map (h : Op M a) : Op (M.map conj) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (conj ∘ x)
  rw [eu_conj, ← eu_conj (M *ᵥ _)] at h'
  convert h' using 2
  ext; simp [Matrix.mulVec, dotProduct]

lemma transpose (h : Op M a) : Op Mᵀ a := by
  convert h.conj_map.conjTranspose using 1
  ext; simp

lemma diagonal [DecidableEq X] (x : X → ℂ) (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ b) :
    Op (Matrix.diagonal x) b := by
  rwa [op_iff, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]

lemma reindex (h : Op M a) (e : Z ≃ X) (f : W ≃ Y) : Op (M.submatrix e f) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (x ∘ f.symm)
  rw [eu_comp_equiv, ← eu_comp_equiv (M *ᵥ _) e] at h'
  rwa [Matrix.submatrix_mulVec_equiv]

lemma col (x : X → ℂ) [Unique Y] :
    Op (Matrix.of (fun i (_ : Y) => x i)) (eu x) := by
  refine ⟨eu_nonneg _, fun y => ?_⟩
  rw [show _ *ᵥ y = y default • x from ?_, eu_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (norm_le_eu ..) (eu_nonneg _)
  · ext; simp [Matrix.mulVec, dotProduct, mul_comm]

end Op

omit [Fintype X] in
lemma kronecker_one_mulVec [DecidableEq Z] (M : Matrix X Y ℂ) (y : Y × Z → ℂ) (i : X) (j : Z) :
    ((M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ y) (i,j) = (M *ᵥ (fun k => y (k,j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

lemma Op.kronecker_one {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op (M ⊗ₖ (1 : Matrix Z Z ℂ)) a := by
  refine .of_sq h.1 fun y => ?_
  rw [eu_sq, Fintype.sum_prod_type_right, eu_sq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kronecker_one_mulVec]
  simpa only [eu_sq] using h.sq (fun k => y (k,j))

lemma Op.one_kronecker {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op ((1 : Matrix Z Z ℂ) ⊗ₖ M) a := by
  convert (h.kronecker_one (Z := Z)).reindex (Equiv.prodComm Z X) (Equiv.prodComm Z Y) using 1
  ext; exact mul_comm ..

lemma Op.kronecker {M : Matrix X Y ℂ} {N : Matrix Z W ℂ} {a b : ℝ}
    (h : Op M a) (g : Op N b) :
    Op (M ⊗ₖ N) (a * b) := by
  simpa [← Matrix.mul_kronecker_mul] using h.kronecker_one.mul g.one_kronecker

lemma Op.pi [Fintype I] [DecidableEq I] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {M : ∀ i, Matrix (A i) (B i) ℂ} {a : I → ℝ} (h : ∀ i, Op (M i) (a i)) :
    Op (Matrix.of (fun (x : ∀ i, A i) (y : ∀ i, B i) => ∏ i, M i (x i) (y i))) (∏ i, a i) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n IH =>
    rcases isEmpty_or_nonempty I with e|hne
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine Op.of_sq zero_le_one fun v => ?_
      simp [eu_sq, Matrix.mulVec, dotProduct]
    · obtain ⟨i⟩ := hne
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← ‹Fintype.card I = n›]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      have k := IH _ lt (A := fun j => A j.val) (B := fun j => B j.val)
        (fun j : {j // j ≠ i} => h j) rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne a i]
      convert ((h i).kronecker k).reindex (Equiv.piSplitAt i A) (Equiv.piSplitAt i B) using 1
      ext x y
      exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => M j (x j) (y j)) i

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Eigenvector.lean -/
section

/- ## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

The trick used here: impose the closed tests “shift by x is ≥ scalar
b throughout, or is ≤ throughout”. To add such a test, pass to
Cesàro sums of iterates (shifted and divided by b), and normalize.
Commutation preserves older tests. If normalizers before division
tend to infinity, compactness gives the ≥ side; otherwise we get ≤.

Requesting ≥ for a single target shift at all growth rates seen
infinitely often from a given input, then adding the tests for all
shifts, gives a common eigenvector realizing (at least) those rates.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/- A closed half-test. -/
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

/- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/CompactSelection.lean -/
section

/- ## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

/- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X]

lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

/- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) := {
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩, add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩ }

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

end
