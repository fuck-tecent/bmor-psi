import Conjectures.Erdos.ProgressionsPort.G0139
import Conjectures.Erdos.ProgressionsPort.G0140

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTagRestrictionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I : Type*} [Fintype I]

theorem polynomialTagLinearEmbedding_mass_le (E : B → I → ℝ)
    {L : ℝ} (hE : ∀ b i, |E b i| ≤ L) (j : U ⊕ B) :
    realPolynomialMass (polynomialTagLinearEmbedding E j) ≤
      max 1 ((Fintype.card I : ℝ) * L) := by
  classical
  cases j with
  | inl u =>
      simpa only [polynomialTagLinearEmbedding_inl, realPolynomialMass_X]
        using le_max_left 1 ((Fintype.card I : ℝ) * L)
  | inr b =>
      rw [polynomialTagLinearEmbedding_inr]
      apply (realPolynomialMass_sum_le _ _).trans
      apply le_trans (b := ∑ _i : I, L)
      · apply Finset.sum_le_sum
        intro i _
        exact (realPolynomialMass_C_mul_le _ _).trans
          (by simpa only [realPolynomialMass_X, mul_one] using hE b i)
      · simp

theorem polynomialTagLinearEmbedding_totalDegree_le (E : B → I → ℝ)
    (j : U ⊕ B) : (polynomialTagLinearEmbedding E j).totalDegree ≤ 1 := by
  classical
  cases j with
  | inl u => simp
  | inr b =>
      rw [polynomialTagLinearEmbedding_inr]
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp)

theorem polynomialTagRestriction_mass_le (E : B → I → ℝ)
    (p : MvPolynomial (U ⊕ B) ℝ) {L : ℝ} {s : ℕ}
    (hE : ∀ b i, |E b i| ≤ L) (hp : p.totalDegree ≤ s) :
    realPolynomialMass (aeval (polynomialTagLinearEmbedding E) p) ≤
      realPolynomialMass p * (max 1 ((Fintype.card I : ℝ) * L)) ^ s :=
  realPolynomialMass_substitution_le p (polynomialTagLinearEmbedding E)
    (le_max_left _ _) (polynomialTagLinearEmbedding_mass_le E hE) hp

theorem polynomialTagRestriction_totalDegree_le (E : B → I → ℝ)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    (aeval (polynomialTagLinearEmbedding E) p).totalDegree ≤ p.totalDegree := by
  change (eval₂Hom C (polynomialTagLinearEmbedding E) p).totalDegree ≤ p.totalDegree
  simpa only [mul_one] using polynomial_substitution_totalDegree_le p
    (polynomialTagLinearEmbedding E) (polynomialTagLinearEmbedding_totalDegree_le E) le_rfl

theorem polynomialTagLinearEmbedding_coefficientGrid (E : B → I → ℝ)
    (d : ℕ) (hE : ∀ b i, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * E b i)
    (j : U ⊕ B) :
    realPolynomialCoefficientGrid d (polynomialTagLinearEmbedding E j) := by
  classical
  cases j with
  | inl u => exact realPolynomialCoefficientGrid_X d _
  | inr b =>
      apply (realPolynomialCoefficientGrid_iff d _).mpr
      change C (d : ℝ) * (∑ i, C (E b i) * X (Sum.inr i)) ∈
        integralRealPolynomialSubring (U ⊕ I)
      rw [Finset.mul_sum]
      apply (integralRealPolynomialSubring (U ⊕ I)).sum_mem
      intro i _
      obtain ⟨z, hz⟩ := hE b i
      rw [← mul_assoc, ← map_mul, ← hz]
      exact (integralRealPolynomialSubring (U ⊕ I)).mul_mem
        (C_int_mem_integralRealPolynomialSubring z) (X_mem_integralRealPolynomialSubring _)

theorem polynomialTagRestriction_coefficientGrid (E : B → I → ℝ)
    (p : MvPolynomial (U ⊕ B) ℝ) (q d s : ℕ)
    (hE : ∀ b i, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * E b i)
    (hp : p.totalDegree ≤ s) (hq : realPolynomialCoefficientGrid q p) :
    realPolynomialCoefficientGrid (q * d ^ s)
      (aeval (polynomialTagLinearEmbedding E) p) :=
  realPolynomialCoefficientGrid_substitute p (polynomialTagLinearEmbedding E)
    q d s hp hq (polynomialTagLinearEmbedding_coefficientGrid E d hE)

theorem polynomialTagRestriction_mass_le_of_coeff_le [Fintype U] [Fintype B]
    (E : B → I → ℝ) (p : MvPolynomial (U ⊕ B) ℝ)
    {L M : ℝ} {s : ℕ} (hM : 0 ≤ M)
    (hE : ∀ b i, |E b i| ≤ L) (hp : p.totalDegree ≤ s)
    (hcoeff : ∀ α, |p.coeff α| ≤ M) :
    realPolynomialMass (aeval (polynomialTagLinearEmbedding E) p) ≤
      (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
        (max 1 ((Fintype.card I : ℝ) * L)) ^ s := by
  have hmass : realPolynomialMass p ≤
      ((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M :=
    monomialArray_abs_sum_le p.support id (fun _ _ _ _ h => h) s
      (fun α hα => (le_totalDegree hα).trans hp) (fun α => p.coeff α) hM
      (fun α _ => hcoeff α)
  exact (polynomialTagRestriction_mass_le E p hE hp).trans
    (mul_le_mul_of_nonneg_right hmass
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) s))

theorem polynomialTagRestriction_coeff_le_of_coeff_le [Fintype U] [Fintype B]
    (E : B → I → ℝ) (p : MvPolynomial (U ⊕ B) ℝ)
    {L M : ℝ} {s : ℕ} (hM : 0 ≤ M)
    (hE : ∀ b i, |E b i| ≤ L) (hp : p.totalDegree ≤ s)
    (hcoeff : ∀ α, |p.coeff α| ≤ M) (α : (U ⊕ I) →₀ ℕ) :
    |(aeval (polynomialTagLinearEmbedding E) p).coeff α| ≤
      (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
        (max 1 ((Fintype.card I : ℝ) * L)) ^ s :=
  (realPolynomialMass_coeff_le _ α).trans
    (polynomialTagRestriction_mass_le_of_coeff_le E p hM hE hp hcoeff)

theorem polynomialSubspaceRestriction_mass_le
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) {L : ℝ} {s : ℕ}
    (he : ∀ i b, |(e i : B → ℝ) b| ≤ L) (hp : p.totalDegree ≤ s) :
    realPolynomialMass (polynomialSubspaceRestriction K e p) ≤
      realPolynomialMass p * (max 1 ((Fintype.card I : ℝ) * L)) ^ s :=
  polynomialTagRestriction_mass_le _ p (fun b i => he i b) hp

theorem polynomialSubspaceRestriction_totalDegree_le
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    (polynomialSubspaceRestriction K e p).totalDegree ≤ p.totalDegree :=
  polynomialTagRestriction_totalDegree_le _ p

theorem polynomialSubspaceRestriction_coefficientGrid
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) (q d s : ℕ)
    (he : ∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b)
    (hp : p.totalDegree ≤ s) (hq : realPolynomialCoefficientGrid q p) :
    realPolynomialCoefficientGrid (q * d ^ s) (polynomialSubspaceRestriction K e p) :=
  polynomialTagRestriction_coefficientGrid _ p q d s (fun b i => he i b) hp hq

theorem polynomialSubspaceRestriction_coeff_le [Fintype U] [Fintype B]
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) {L M : ℝ} {s : ℕ} (hM : 0 ≤ M)
    (he : ∀ i b, |(e i : B → ℝ) b| ≤ L) (hp : p.totalDegree ≤ s)
    (hcoeff : ∀ α, |p.coeff α| ≤ M) (α : (U ⊕ I) →₀ ℕ) :
    |(polynomialSubspaceRestriction K e p).coeff α| ≤
      (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
        (max 1 ((Fintype.card I : ℝ) * L)) ^ s :=
  polynomialTagRestriction_coeff_le_of_coeff_le _ p hM (fun b i => he i b) hp hcoeff α

theorem polynomialSubspaceRestriction_coeff_div
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) (q d s : ℕ) (hq : 0 < q) (hd : 0 < d)
    (he : ∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b)
    (hp : p.totalDegree ≤ s) (hgrid : realPolynomialCoefficientGrid q p)
    (α : (U ⊕ I) →₀ ℕ) :
    ∃ z : ℤ, (polynomialSubspaceRestriction K e p).coeff α =
      (z : ℝ) / (q * d ^ s : ℕ) := by
  obtain ⟨z, hz⟩ := polynomialSubspaceRestriction_coefficientGrid K e p q d s he hp hgrid
  refine ⟨z α, (eq_div_iff ?_).mpr ?_⟩
  · exact_mod_cast (Nat.mul_pos hq (pow_pos hd s)).ne'
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using (congrFun hz α).symm

theorem polynomialSubspaceRestriction_mass_le_exp
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (p : MvPolynomial (U ⊕ B) ℝ) {a v : ℝ} {s : ℕ} (hv : 0 ≤ v)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp v)
    (he : ∀ i b, |(e i : B → ℝ) b| ≤ Real.exp v)
    (hp : p.totalDegree ≤ s) (hmass : realPolynomialMass p ≤ Real.exp a) :
    realPolynomialMass (polynomialSubspaceRestriction K e p) ≤
      Real.exp (a + (s : ℝ) * (2 * v)) := by
  have hentry : max 1 ((Fintype.card I : ℝ) * Real.exp v) ≤ Real.exp (2 * v) := by
    apply max_le
    · exact Real.one_le_exp (mul_nonneg (by norm_num) hv)
    · calc
        _ ≤ Real.exp v * Real.exp v :=
          mul_le_mul_of_nonneg_right hdim (Real.exp_nonneg v)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ realPolynomialMass p * (max 1 ((Fintype.card I : ℝ) * Real.exp v)) ^ s :=
      polynomialSubspaceRestriction_mass_le K e p he hp
    _ ≤ Real.exp a * (Real.exp (2 * v)) ^ s :=
      mul_le_mul hmass (pow_le_pow_left₀
        (le_trans zero_le_one (le_max_left _ _)) hentry s)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) s) (Real.exp_nonneg a)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem polynomialTagRestriction_denominator_le_exp (q d s : ℕ) {v : ℝ}
    (hq : (q : ℝ) ≤ Real.exp v) (hd : (d : ℝ) ≤ Real.exp v) :
    ((q * d ^ s : ℕ) : ℝ) ≤ Real.exp (((s : ℝ) + 1) * v) := by
  simp only [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp v * (Real.exp v) ^ s :=
      mul_le_mul hq (pow_le_pow_left₀ (Nat.cast_nonneg d) hd s)
        (pow_nonneg (Nat.cast_nonneg d) s) (Real.exp_nonneg v)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem exists_polynomialSubspaceRestriction_denominator [Fintype B]
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (E : B → I → ℚ) (he : ∀ i b, (e i : B → ℝ) b = (E b i : ℝ))
    {H : ℕ} (hE : ∀ b i, RationalHeightLE (E b i) H)
    (q s : ℕ) (hq : 0 < q) :
    ∃ q' : ℕ, 0 < q' ∧
      q' ≤ q * H ^ ((Fintype.card B * Fintype.card I) * s) ∧ q ∣ q' ∧
      ∀ p : MvPolynomial (U ⊕ B) ℝ, p.totalDegree ≤ s →
        realPolynomialCoefficientGrid q p →
        realPolynomialCoefficientGrid q' (polynomialSubspaceRestriction K e p) := by
  classical
  let d := matrixDenominator E
  have hd : 0 < d := matrixDenominator_pos E
  have hclear : ∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b := by
    intro i b
    refine ⟨clearedMatrix E b i, ?_⟩
    rw [he i b]
    have h := congrFun (congrFun (clearedMatrix_cast E) b) i
    change ((clearedMatrix E b i : ℤ) : ℚ) = (d : ℚ) * E b i at h
    exact_mod_cast h
  refine ⟨q * d ^ s, Nat.mul_pos hq (pow_pos hd s), ?_, dvd_mul_right q _, ?_⟩
  · apply Nat.mul_le_mul_left q
    simpa only [← pow_mul] using Nat.pow_le_pow_left (matrixDenominator_le E hE) s
  · intro p hp hgrid
    exact polynomialSubspaceRestriction_coefficientGrid K e p q d s hclear hp hgrid

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedSlicedPhysicalResidueIdentity
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem containedProgressionCubePi_residue
    {G : Type*} [Fintype G] (L : ℕ) (hL : 0 < L)
    (H step : G → ℕ) (c : G → ℤ) (hH : ∀ g, 0 < H g)
    (hsubset : ∀ g, integerProgressionSupport (c g) (step g : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (L : ℤ))
    (x : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hx : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight x ≠ 0)
    (q : ℕ) :
    (fun g => ((containedProgressionCubeMap Empty L (H g) (step g) (c g)
      hL (hsubset g) (x g) none : ℤ) : ZMod q)) =
      fun g => ((c g + (step g : ℤ) * (x g none : ℤ) : ℤ) : ZMod q) := by
  funext g
  have hb := integerScalarCubePi_root_bounds H hH x hx g
  have hc : IntegerScalarCube (H g) (fun a => (x g a : ℤ)) := by
    intro row
    have he : row = ∅ := Subsingleton.elim _ _
    simp only [he, integerScalarCubeValue, Finset.sum_empty, add_zero]
    exact ⟨hb.1, by have := hH g; omega⟩
  rw [containedProgressionCubeMap_value Empty L (H g) (step g) (c g) hL (hsubset g) (x g) hc]
  rfl

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedActiveContainedProgression_residue_join
    (step H : Input → ℕ) (c : Input → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (v : ∀ j, IntegerScalarCubeBox Empty (H j))
    (hv : (FiniteProbabilityWeights.pi
      (fun j => integerScalarCubeWeights Empty (H j) (hH j))).weight v ≠ 0)
    (q : ℕ) (u : PrincipalAxisTuples (α := Empty) short sides) :
    principalResidueLabel q (principalAxisJoin short u
      (allocatedActiveContainedProgression B U basis S step H c hsubset v)) =
      allocatedPrincipalResidueJoin B U basis S q u
        (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q)) := by
  rw [allocatedPrincipalResidueJoin_label_join]
  congr 1
  funext j
  rw [allocatedActiveContainedProgression_value B U basis S step H c hH hsubset v hv j]

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorSubspaceCorrectionRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3

private theorem boundedExponentWindow_finite (K : Type*) [Fintype K] (s : ℕ) :
    ({m : K →₀ ℕ | m.sum (fun _ n => n) ≤ s} : Set (K →₀ ℕ)).Finite := by
  classical
  let S := {m : K →₀ ℕ // m.sum (fun _ n => n) ≤ s}
  let f : S → List.Vector (Option K) s := fun m => paddedExponentWord m.val s m.property
  have hf : Function.Injective f := by
    intro m n hmn
    apply Subtype.ext
    apply Finsupp.ext
    intro k
    have hc := congrArg
      (fun v : List.Vector (Option K) s => (v.val : Multiset (Option K)).count (some k)) hmn
    simpa only [f, paddedExponentWord_count] using hc
  let _ : Finite ↥({m : K →₀ ℕ | m.sum (fun _ n => n) ≤ s} : Set (K →₀ ℕ)) :=
    Finite.of_injective f hf
  exact Set.toFinite _

noncomputable def boundedExponentWindow (K : Type*) [Fintype K] (s : ℕ) :
    Finset (K →₀ ℕ) :=
  (boundedExponentWindow_finite K s).toFinset

@[simp] theorem boundedExponentWindow_mem_iff {K : Type*} [Fintype K]
    (s : ℕ) (m : K →₀ ℕ) :
    m ∈ boundedExponentWindow K s ↔ m.sum (fun _ n => n) ≤ s :=
  (boundedExponentWindow_finite K s).mem_toFinset

theorem boundedExponentWindow_card_le (K : Type*) [Fintype K] (s : ℕ) :
    (boundedExponentWindow K s).card ≤ (Fintype.card K + 1) ^ s :=
  boundedExponentSet_card_le _ s (fun m hm => (boundedExponentWindow_mem_iff s m).mp hm)

theorem support_subset_boundedExponentWindow {K R : Type*} [Fintype K] [CommSemiring R]
    (p : MvPolynomial K R) {s : ℕ} (hp : p.totalDegree ≤ s) :
    p.support ⊆ boundedExponentWindow K s := by
  intro m hm
  exact (boundedExponentWindow_mem_iff s m).mpr ((MvPolynomial.le_totalDegree hm).trans hp)

end Erdos3

end

section

namespace Erdos3
open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I : Type*} [Fintype B] [Fintype I]

theorem exists_finite_subspace_normalized_correction_representatives
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (S : Finset ((U ⊕ I) →₀ ℕ)) (bound : ℝ) (hbound : 0 ≤ bound)
    (q : ℕ) (hq : 0 < q)
    (admissible : (MvPolynomial (U ⊕ B) ℝ × MvPolynomial (U ⊕ B) ℝ) → Prop)
    (hsupport : ∀ sr, admissible sr →
      (polynomialSubspaceRestriction K e sr.1).support ⊆ S ∧
      (polynomialSubspaceRestriction K e sr.2).support ⊆ S)
    (hslow : ∀ sr, admissible sr → ∀ α,
      |(polynomialSubspaceRestriction K e sr.1).coeff α| ≤ bound)
    (hrat : ∀ sr, admissible sr → ∀ α,
      ∃ z : ℤ, (polynomialSubspaceRestriction K e sr.2).coeff α = (z : ℝ) / q)
    (hidentity : ∀ sr, admissible sr → ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b) P =
        eval (Sum.elim (fun i => u i / H i)
          (fun i => b i - eval u (A i))) sr.1 + eval (Sum.elim u b) sr.2) :
    ∃ m : ℕ, m ≤ (2 * ⌈(q : ℝ) * bound⌉₊ + 3) ^ S.card ∧
      ∃ candidate : Fin m →
        (MvPolynomial (U ⊕ B) ℝ × MvPolynomial (U ⊕ B) ℝ),
        (∀ j, admissible (candidate j)) ∧
        ∀ sr, admissible sr → ∃ j,
          polynomialSubspaceRestriction K e (candidate j).1 =
            polynomialSubspaceRestriction K e sr.1 ∧
          polynomialSubspaceRestriction K e (candidate j).2 =
            polynomialSubspaceRestriction K e sr.2 ∧
          ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
            eval (Sum.elim u b) (candidate j).1 = eval (Sum.elim u b) sr.1 ∧
            eval (Sum.elim u b) (candidate j).2 = eval (Sum.elim u b) sr.2 := by
  let restrict := fun sr : MvPolynomial (U ⊕ B) ℝ × MvPolynomial (U ⊕ B) ℝ =>
    (polynomialSubspaceRestriction K e sr.1, polynomialSubspaceRestriction K e sr.2)
  obtain ⟨n, hn, restricted, _, hcover⟩ :=
    exists_finite_normalized_real_grid_corrections H hH
      (normalizedChartSubspaceCoordinates K e A hA) S
      (polynomialSubspaceRestriction K e P) bound hbound q hq
  have hcoverage : ∀ sr, admissible sr → ∃ i, restricted i = restrict sr := by
    intro sr hsr
    apply hcover
    refine ⟨(hsupport sr hsr).1, (hsupport sr hsr).2, hslow sr hsr, hrat sr hsr, ?_⟩
    exact normalizedChart_subspace_decomposition K e H A hA P sr.1 sr.2
      (hidentity sr hsr)
  obtain ⟨m, hm, candidate, hvalid, hcomplete⟩ :=
    exists_finite_fiber_representatives restrict admissible restricted hcoverage
  refine ⟨m, hm.trans hn, candidate, hvalid, ?_⟩
  intro sr hsr
  obtain ⟨j, hj⟩ := hcomplete sr hsr
  have hleft := congrArg Prod.fst hj
  have hright := congrArg Prod.snd hj
  refine ⟨j, hleft, hright, ?_⟩
  intro u b hb
  exact ⟨polynomialSubspaceRestriction_eval_eq K e _ _ hleft u b hb,
    polynomialSubspaceRestriction_eval_eq K e _ _ hright u b hb⟩

end Erdos3

end

section

namespace Erdos3
open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I η α : Type*} [Fintype B] [Fintype I] [Fintype η]

theorem exists_finite_vector_subspace_normalized_correction_representatives
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : B → MvPolynomial U ℝ)
    (hA : ∀ d, (fun b => (A b).coeff d) ∈ K)
    (P : η → MvPolynomial (U ⊕ B) ℝ)
    (S : Finset ((U ⊕ I) →₀ ℕ)) (bound : ℝ) (hbound : 0 ≤ bound)
    (q : ℕ) (hq : 0 < q)
    (slow rat : α → η → MvPolynomial (U ⊕ B) ℝ) (admissible : α → Prop)
    (hsupport : ∀ a, admissible a → ∀ i,
      (polynomialSubspaceRestriction K e (slow a i)).support ⊆ S ∧
      (polynomialSubspaceRestriction K e (rat a i)).support ⊆ S)
    (hslow : ∀ a, admissible a → ∀ i d,
      |(polynomialSubspaceRestriction K e (slow a i)).coeff d| ≤ bound)
    (hrat : ∀ a, admissible a → ∀ i d,
      ∃ z : ℤ, (polynomialSubspaceRestriction K e (rat a i)).coeff d = (z : ℝ) / q)
    (hidentity : ∀ a, admissible a → ∀ i (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b) (P i) =
        eval (Sum.elim (fun j => u j / H j)
          (fun j => b j - eval u (A j))) (slow a i) + eval (Sum.elim u b) (rat a i)) :
    ∃ m : ℕ, m ≤ ((2 * ⌈(q : ℝ) * bound⌉₊ + 3) ^ S.card) ^ Fintype.card η ∧
      ∃ candidate : Fin m → α,
        (∀ j, admissible (candidate j)) ∧
        ∀ a, admissible a → ∃ j, ∀ i,
          polynomialSubspaceRestriction K e (slow (candidate j) i) =
            polynomialSubspaceRestriction K e (slow a i) ∧
          polynomialSubspaceRestriction K e (rat (candidate j) i) =
            polynomialSubspaceRestriction K e (rat a i) := by
  classical
  let restrict : α → η →
      (MvPolynomial (U ⊕ I) ℝ × MvPolynomial (U ⊕ I) ℝ) :=
    fun a i => (polynomialSubspaceRestriction K e (slow a i),
      polynomialSubspaceRestriction K e (rat a i))
  choose n hn c _hc hcover using fun i : η =>
    exists_finite_normalized_real_grid_corrections H hH
      (normalizedChartSubspaceCoordinates K e A hA) S
      (polynomialSubspaceRestriction K e (P i)) bound hbound q hq
  let Index := ∀ i : η, Fin (n i)
  let enum : Index ≃ Fin (Fintype.card Index) := Fintype.equivFin Index
  let family : Fin (Fintype.card Index) → η →
      (MvPolynomial (U ⊕ I) ℝ × MvPolynomial (U ⊕ I) ℝ) :=
    fun j i => c i (enum.symm j i)
  have hcoverage : ∀ a, admissible a → ∃ j, family j = restrict a := by
    intro a ha
    have each (i : η) : ∃ j, c i j = restrict a i := by
      apply hcover i
      refine ⟨(hsupport a ha i).1, (hsupport a ha i).2,
        hslow a ha i, hrat a ha i, ?_⟩
      exact normalizedChart_subspace_decomposition K e H A hA (P i)
        (slow a i) (rat a i) (hidentity a ha i)
    choose indices hi using each
    refine ⟨enum indices, ?_⟩
    funext i
    simpa only [family, Equiv.symm_apply_apply] using hi i
  obtain ⟨m, hm, candidate, hvalid, hcomplete⟩ :=
    exists_finite_fiber_representatives restrict admissible family hcoverage
  refine ⟨m, hm.trans ?_, candidate, hvalid, ?_⟩
  · change Fintype.card (∀ i : η, Fin (n i)) ≤ _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∏ _i : η, (2 * ⌈(q : ℝ) * bound⌉₊ + 3) ^ S.card :=
        Finset.prod_le_prod (fun i _ => hn i)
      _ = _ := by simp
  · intro a ha
    obtain ⟨j, hj⟩ := hcomplete a ha
    refine ⟨j, fun i => ?_⟩
    have hi := congrFun hj i
    exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩

end Erdos3

end

section

namespace Erdos3
open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I η α : Type*} [Fintype U] [Fintype B] [Fintype I] [Fintype η]

theorem exists_finite_primitive_subspace_correction_representatives
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : B → MvPolynomial U ℝ)
    (hA : ∀ d, (fun b => (A b).coeff d) ∈ K)
    (P : η → MvPolynomial (U ⊕ B) ℝ)
    (s q d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (L M : ℝ) (hM : 0 ≤ M)
    (he : ∀ i b, |(e i : B → ℝ) b| ≤ L)
    (hegrid : ∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b)
    (slow rat : α → η → MvPolynomial (U ⊕ B) ℝ) (admissible : α → Prop)
    (hdegree : ∀ a, admissible a → ∀ i,
      (slow a i).totalDegree ≤ s ∧ (rat a i).totalDegree ≤ s)
    (hcoeff : ∀ a, admissible a → ∀ i ex, |(slow a i).coeff ex| ≤ M)
    (hgrid : ∀ a, admissible a → ∀ i, realPolynomialCoefficientGrid q (rat a i))
    (hidentity : ∀ a, admissible a → ∀ i (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b) (P i) =
        eval (Sum.elim (fun j => u j / H j)
          (fun j => b j - eval u (A j))) (slow a i) + eval (Sum.elim u b) (rat a i)) :
    let Rcap := (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
      (max 1 ((Fintype.card I : ℝ) * L)) ^ s
    ∃ m : ℕ,
      m ≤ ((2 * ⌈((q * d ^ s : ℕ) : ℝ) * Rcap⌉₊ + 3) ^
        ((Fintype.card (U ⊕ I) + 1) ^ s)) ^ Fintype.card η ∧
      ∃ candidate : Fin m → α,
        (∀ j, admissible (candidate j)) ∧
        ∀ a, admissible a → ∃ j, ∀ i,
          polynomialSubspaceRestriction K e (slow (candidate j) i) =
            polynomialSubspaceRestriction K e (slow a i) ∧
          polynomialSubspaceRestriction K e (rat (candidate j) i) =
            polynomialSubspaceRestriction K e (rat a i) := by
  classical
  dsimp only
  let Rcap := (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
    (max 1 ((Fintype.card I : ℝ) * L)) ^ s
  have hRcap : 0 ≤ Rcap := mul_nonneg
    (mul_nonneg (pow_nonneg (by positivity) s) hM)
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) s)
  obtain ⟨m, hm, candidate, hvalid, hcover⟩ :=
    exists_finite_vector_subspace_normalized_correction_representatives
      K e H hH A hA P (boundedExponentWindow (U ⊕ I) s)
      Rcap hRcap (q * d ^ s) (Nat.mul_pos hq (pow_pos hd s))
      slow rat admissible
      (fun a ha i => ⟨support_subset_boundedExponentWindow _
        ((polynomialSubspaceRestriction_totalDegree_le K e _).trans (hdegree a ha i).1),
        support_subset_boundedExponentWindow _
        ((polynomialSubspaceRestriction_totalDegree_le K e _).trans (hdegree a ha i).2)⟩)
      (fun a ha i ex => polynomialSubspaceRestriction_coeff_le K e (slow a i) hM he
        (hdegree a ha i).1 (hcoeff a ha i) ex)
      (fun a ha i ex => polynomialSubspaceRestriction_coeff_div K e (rat a i)
        q d s hq hd hegrid (hdegree a ha i).2 (hgrid a ha i) ex)
      hidentity
  refine ⟨m, hm.trans ?_, candidate, hvalid, hcover⟩
  apply Nat.pow_le_pow_left
  exact Nat.pow_le_pow_right (by omega)
    (boundedExponentWindow_card_le (U ⊕ I) s)

end Erdos3

end

section

namespace Erdos3

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

theorem exists_uniform_finite_subspace_correction_representatives (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {U B I η α : Type*} [Fintype U] [Fintype B] [Fintype I] [Fintype η]
        (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
        (H : U → ℝ) (_hH : ∀ i, 1 ≤ H i) (A : B → MvPolynomial U ℝ),
        (∀ d, (fun b => (A b).coeff d) ∈ K) →
        ∀ (P : η → MvPolynomial (U ⊕ B) ℝ) (q d : ℕ) (p L M : ℝ),
        0 < q → 0 < d → 0 ≤ p →
        (Fintype.card U : ℝ) ≤ p → (Fintype.card B : ℝ) ≤ p →
        (Fintype.card I : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
        (q : ℝ) ≤ Real.exp ((p + a) ^ a) → (d : ℝ) ≤ Real.exp ((p + a) ^ a) →
        L ≤ Real.exp ((p + a) ^ a) → 0 ≤ M → M ≤ Real.exp ((p + a) ^ a) →
        (∀ i b, |(e i : B → ℝ) b| ≤ L) →
        (∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b) →
        ∀ (slow rat : α → η → MvPolynomial (U ⊕ B) ℝ) (admissible : α → Prop),
        (∀ x, admissible x → ∀ i,
          (slow x i).totalDegree ≤ s ∧ (rat x i).totalDegree ≤ s) →
        (∀ x, admissible x → ∀ i ex, |(slow x i).coeff ex| ≤ M) →
        (∀ x, admissible x → ∀ i, realPolynomialCoefficientGrid q (rat x i)) →
        (∀ x, admissible x → ∀ i (u : U → ℝ) (b : B → ℝ), b ∈ K →
          eval (Sum.elim u b) (P i) =
            eval (Sum.elim (fun j => u j / H j)
              (fun j => b j - eval u (A j))) (slow x i) +
              eval (Sum.elim u b) (rat x i)) →
        ∃ m : ℕ, (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ candidate : Fin m → α,
            (∀ j, admissible (candidate j)) ∧
            ∀ x, admissible x → ∃ j, ∀ i,
              polynomialSubspaceRestriction K e (slow (candidate j) i) =
                polynomialSubspaceRestriction K e (slow x i) ∧
              polynomialSubspaceRestriction K e (rat (candidate j) i) =
                polynomialSubspaceRestriction K e (rat x i) := by
  obtain ⟨C, hC, hbudget⟩ := exists_finite_primitive_correction_budget s a
  refine ⟨C, hC, ?_⟩
  intro U B I η α _ _ _ _ K e H hH A hA P q d p L M hq hd hp
    hU hB hI hη hqCap hdCap hLCap hM hMCap he hegrid
    slow rat admissible hdegree hcoeff hgrid hidentity
  obtain ⟨m, hm, candidate, hvalid, hcover⟩ :=
    exists_finite_primitive_subspace_correction_representatives
      K e H hH A hA P s q d hq hd L M hM he hegrid
      slow rat admissible hdegree hcoeff hgrid hidentity
  refine ⟨m, (Nat.cast_le.mpr hm).trans ?_, candidate, hvalid, hcover⟩
  simpa only [Fintype.card_sum] using
    hbudget (Fintype.card U) (Fintype.card B) (Fintype.card I) (Fintype.card η)
      q d p L M hp hU hB hI hη hqCap hdCap hLCap hM hMCap

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module
open scoped BigOperators

variable {U B I η α V : Type*} [Fintype U] [Fintype B] [Fintype I] [Fintype η]
  [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]

omit [Fintype U] [Fintype B] [Fintype η] [IsScalarTower ℚ ℝ V] in
private theorem coordinate_grid_of_vector_grid (basis : Basis η ℝ V)
    (q : ℕ) (P : VectorPolynomial (U ⊕ B) ℚ V)
    (h : ∀ ex, (fun i => basis.coord i (coefficients P ex)) ∈ realDenominatorGrid q)
    (i : η) : realPolynomialCoefficientGrid q (coordinate (basis.coord i).toAddMonoidHom P) := by
  classical
  choose z hz using h
  refine ⟨fun ex => z ex i, funext fun ex => ?_⟩
  simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, Pi.smul_apply, smul_eq_mul]
    using congrFun (hz ex) i

theorem exists_finite_vector_correction_representatives
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K) (basis : Basis η ℝ V)
    (H : U → ℝ) (hH : ∀ i, 1 ≤ H i) (A : B → MvPolynomial U ℝ)
    (hA : ∀ ex, (fun b => (A b).coeff ex) ∈ K)
    (P : VectorPolynomial (U ⊕ B) ℚ V)
    (s q d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (L M : ℝ) (hM : 0 ≤ M)
    (he : ∀ i b, |(e i : B → ℝ) b| ≤ L)
    (hegrid : ∀ i b, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (e i : B → ℝ) b)
    (slow rat : α → VectorPolynomial (U ⊕ B) ℚ V) (admissible : α → Prop)
    (hdegree : ∀ a, admissible a → ∀ i,
      (coordinate (basis.coord i).toAddMonoidHom (slow a)).totalDegree ≤ s ∧
      (coordinate (basis.coord i).toAddMonoidHom (rat a)).totalDegree ≤ s)
    (hcoeff : ∀ a, admissible a → ∀ i ex, |basis.coord i (coefficients (slow a) ex)| ≤ M)
    (hgrid : ∀ a, admissible a → ∀ ex,
      (fun i => basis.coord i (coefficients (rat a) ex)) ∈ realDenominatorGrid q)
    (hidentity : ∀ a, admissible a → ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval₂ (Sum.elim u b) P =
        eval₂ (Sum.elim u b) (realChartSubstitute (normalizedRealPolynomialChart H A) (slow a)) +
        eval₂ (Sum.elim u b) (rat a)) :
    let Rcap := (((Fintype.card (U ⊕ B) : ℝ) + 1) ^ s * M) *
      (max 1 ((Fintype.card I : ℝ) * L)) ^ s
    ∃ m : ℕ,
      m ≤ ((2 * ⌈((q * d ^ s : ℕ) : ℝ) * Rcap⌉₊ + 3) ^
        ((Fintype.card (U ⊕ I) + 1) ^ s)) ^ Fintype.card η ∧
      ∃ candidate : Fin m → α,
        (∀ j, admissible (candidate j)) ∧
        ∀ a, admissible a → ∃ j, ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
          eval₂ (Sum.elim u b) (slow (candidate j)) = eval₂ (Sum.elim u b) (slow a) ∧
          eval₂ (Sum.elim u b) (rat (candidate j)) = eval₂ (Sum.elim u b) (rat a) ∧
          eval₂ (Sum.elim u b)
              (realChartSubstitute (normalizedRealPolynomialChart H A) (slow (candidate j))) =
            eval₂ (Sum.elim u b)
              (realChartSubstitute (normalizedRealPolynomialChart H A) (slow a)) := by
  let scalar := fun (p : VectorPolynomial (U ⊕ B) ℚ V) i =>
    coordinate (basis.coord i).toAddMonoidHom p
  obtain ⟨m, hm, candidate, hvalid, hcover⟩ :=
    exists_finite_primitive_subspace_correction_representatives K e H hH A hA
      (scalar P) s q d hq hd L M hM he hegrid
      (fun a => scalar (slow a)) (fun a => scalar (rat a)) admissible hdegree
      (fun a ha i ex => by simpa only [scalar, coeff_coordinate,
        LinearMap.toAddMonoidHom_coe] using hcoeff a ha i ex)
      (fun a ha i => coordinate_grid_of_vector_grid basis q (rat a) (hgrid a ha) i)
      (by
        intro a ha i u b hb
        have h := congrArg (basis.coord i) (hidentity a ha u b hb)
        rw [eval₂_normalizedRealPolynomialChart] at h
        simpa only [map_add, coordinate_eval₂] using h)
  refine ⟨m, hm, candidate, hvalid, ?_⟩
  intro a ha
  obtain ⟨j, hj⟩ := hcover a ha
  have heval (t : α → VectorPolynomial (U ⊕ B) ℚ V)
      (ht : ∀ i, polynomialSubspaceRestriction K e (scalar (t (candidate j)) i) =
        polynomialSubspaceRestriction K e (scalar (t a) i))
      (u : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
      eval₂ (Sum.elim u b) (t (candidate j)) = eval₂ (Sum.elim u b) (t a) := by
    apply basis.repr.injective
    ext i
    change basis.coord i _ = basis.coord i _
    rw [coordinate_eval₂, coordinate_eval₂]
    exact polynomialSubspaceRestriction_eval_eq K e _ _ (ht i) u b hb
  refine ⟨j, ?_⟩
  intro u b hb
  refine ⟨heval slow (fun i => (hj i).1) u b hb,
    heval rat (fun i => (hj i).2) u b hb, ?_⟩
  rw [eval₂_normalizedRealPolynomialChart, eval₂_normalizedRealPolynomialChart]
  exact heval slow (fun i => (hj i).1) _ _
    (K.sub_mem hb (normalizedChartSubspaceCoordinates_eval_mem K A hA u))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRowSlicedIdealApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

variable (rowSets : Fin m → Finset (Finset α))

local notation "jets" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "siteRadius" => allocatedRowSlicedSiteRadius rowSets
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

variable (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) → ℝ)

theorem allocatedRowSlicedIdealCutoff_complex_mul
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ (siteRadius : ℝ)) → χ v = 1)
    (z : AllocatedLongJetRows B U b S jets) :
    (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) *
      (allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) =
      (allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
  by_cases hz : allocatedRowSlicedIdeal B U b S rowSets δ center width
      (allocatedLongJetRealCoordinates B U b S z) = 0
  · rw [hz, Complex.ofReal_zero, mul_zero]
  · have hp : (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) = 1 := by
      apply Finset.prod_eq_one
      intro s _
      rw [hone _ (allocatedRowSlicedIdealCoordinates_bound B U b S rowSets δ hδ hδ1 center width hw z hz s),
        Complex.ofReal_one]
    rw [hp, one_mul]

theorem allocatedRowSlicedIdealApproximation_error {T : Type*} [Fintype T]
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ (siteRadius : ℝ)) → χ v = 1)
    (a : T → ℂ) (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) (ε : ℝ)
    (herr : ∀ v : Finset α → LayerSamplerAxis I n → ℝ,
      ‖(∏ s, (χ (v s) : ℂ)) * (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ center width
          (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
            (fun s d => v s d.val)) : ℂ) - ∑ i, a i * ∏ s, f i s (v s)‖ ≤ ε)
    (z : AllocatedLongJetRows B U b S jets) :
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ‖(volume : ℂ) * (allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)‖ ≤ ε ∧
    ‖(allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      (∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro volume
  have hdensity := congrArg Complex.ofReal (allocatedRowSlicedIdealCoordinates_density B U b S rowSets hR δ center width z)
  simp only [Complex.ofReal_mul] at hdensity
  have hcutoff := allocatedRowSlicedIdealCutoff_complex_mul B U b S rowSets center width δ hδ hδ1 hw χ hone z
  have hpoint := herr (allocatedRowIdealCoordinates B U b S rowSets z)
  rw [← hdensity] at hpoint
  have hproduct : (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) *
      ((volume : ℂ) * (allocatedRowSlicedIdeal B U b S rowSets δ center width
        (allocatedLongJetRealCoordinates B U b S z) : ℂ)) =
      (volume : ℂ) * (allocatedRowSlicedIdeal B U b S rowSets δ center width
        (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
    rw [mul_left_comm, hcutoff]
  rw [hproduct] at hpoint
  refine ⟨hpoint, ?_⟩
  have hvolume : 0 < volume := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hvolumeC : (volume : ℂ) ≠ 0 := by exact_mod_cast hvolume.ne'
  calc
    _ = ‖((volume : ℂ) * (allocatedRowSlicedIdeal B U b S rowSets δ center width
          (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ := by
      congr 1
      field_simp [hvolumeC]
    _ = _ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvolume]
    _ ≤ _ := div_le_div_of_nonneg_right hpoint hvolume.le

theorem exists_allocated_row_sliced_ideal_site_approximation (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (siteRadius : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let radius : ℝ≥0 := allocatedRowSlicedSiteRadius rowSets
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * radius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)) (Fintype.card α) p
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + C) (f i s)) ∧
        (∀ i s v, (∃ d, 2 * (radius : ℝ) < |v d|) → f i s v = 0) ∧
        ∀ z : AllocatedLongJetRows B U b S jets,
          ‖(volume : ℂ) * (allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)‖ ≤ ε ∧
          ‖(allocatedRowSlicedIdeal B U b S rowSets δ center width (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            (∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro radius C Q volume
  obtain ⟨χ, hone, k, hk, hcard, a, f, ha, hf, hLf, hfsupport, herr⟩ :=
    exists_normalized_active_sliced_ideal_site_approximation (G := G) (Z := G × Option α) (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1)
      hLayer grid (fun a => (Subtype.val : jets a.val.1 → Finset α)) center width δ hδ
      radius (allocatedRowSlicedSiteRadius_pos rowSets) hε hp hbox hεp hδp
  let alternateUniverse : Finset (Finset α × LayerSamplerAxis I n → Fin k) :=
    @Finset.univ _ (@Pi.instFintype (Finset α × LayerSamplerAxis I n) (fun _ => Fin k)
      (@instDecidableEqProd (Finset α) (LayerSamplerAxis I n) inferInstance
        (fun a b => Classical.propDecidable (a = b)))
      inferInstance (fun _ => Fin.fintype k))
  have huniv : (Finset.univ : Finset (Finset α × LayerSamplerAxis I n → Fin k)) =
      alternateUniverse := by
    ext i
    simp only [alternateUniverse, Finset.mem_univ]
  have hcard' : (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
      Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) := by
    simpa only [Q, Fintype.card_eq_nat_card] using hcard
  refine ⟨k, hk, hcard', a, f, ?_, hf, ?_, hfsupport, ?_⟩
  · calc
      (∑ i, ‖a i‖) = alternateUniverse.sum (fun i => ‖a i‖) := by rw [huniv]
      _ ≤ _ := ha
  · simpa only [Q] using hLf
  · intro z
    refine allocatedRowSlicedIdealApproximation_error B U b S rowSets center width hR δ hδ hδ1 hw χ hone a f ε ?_ z
    intro v
    rw [huniv]
    exact herr v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedNestedEndpointDimensionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

private theorem exists_endpointDimension_local_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x pnum : ℝ}, 0 ≤ x → pnum ∈ Set.Icc 0 x →
      ∀ nX M : ℕ, (nX : ℝ) ≤ x → (M : ℝ) ≤ x →
      allocatedComparisonDimension m pnum ≤ (x + C) ^ C ∧
        ((nX + m * M : ℕ) : ℝ) ≤ (x + C) ^ C := by
  let Q : Polynomial ℕ := allocatedComparisonDimension m Polynomial.X +
    Polynomial.C (m + 1) * Polynomial.X
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro x pnum hx hnum nX M hnX hM
  have htotal : allocatedComparisonDimension m x + (m + 1 : ℕ) * x ≤ (x + C) ^ C := by
    simpa [Q, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound x hx
  have hdim0 : 0 ≤ allocatedComparisonDimension m x := (allocatedComparisonDimension_bounds m hx).1
  have hmul0 : (0 : ℝ) ≤ (m + 1 : ℕ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  have hmod : ((nX + m * M : ℕ) : ℝ) ≤ (m + 1 : ℕ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    nlinarith only [hnX, hmul]
  exact ⟨(allocatedComparisonDimension_mono m hnum.1 hnum.2).trans
    (by linarith only [htotal, hmul0]), hmod.trans (by linarith only [htotal, hdim0])⟩

private theorem exists_endpointDimension_uniform_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, m ≤ s →
      ∀ {x pnum : ℝ}, 0 ≤ x → pnum ∈ Set.Icc 0 x →
      ∀ nX M : ℕ, (nX : ℝ) ≤ x → (M : ℝ) ≤ x →
      allocatedComparisonDimension m pnum ≤ (x + C) ^ C ∧
        ((nX + m * M : ℕ) : ℝ) ≤ (x + C) ^ C := by
  classical
  choose ex hex hb using fun j : Fin (s + 1) => exists_endpointDimension_local_budget j.val
  let C := 2 + ∑ j, ex j
  refine ⟨C, by dsimp only [C]; omega, ?_⟩
  intro m hm x pnum hx hnum nX M hnX hM
  let j : Fin (s + 1) := ⟨m, by omega⟩
  have hsum : ex j ≤ ∑ i, ex i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have heC : ex j ≤ C := by dsimp only [C]; omega
  have hCReal : (2 : ℝ) ≤ C := Nat.cast_le.mpr ((hex j).trans heC)
  have hpow : (x + ex j) ^ ex j ≤ (x + C) ^ C :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr heC)) _).trans
      (pow_le_pow_right₀ (by linarith only [hx, hCReal]) heC)
  have h := hb j hx hnum nX M hnX hM
  exact ⟨h.1.trans hpow, h.2.trans hpow⟩

noncomputable def preparedNestedEndpointDimensionExponent (s : ℕ) : ℕ :=
  (exists_endpointDimension_uniform_budget s).choose

theorem preparedNestedEndpointDimensionExponent_two_le (s : ℕ) :
    2 ≤ preparedNestedEndpointDimensionExponent s :=
  (exists_endpointDimension_uniform_budget s).choose_spec.1

theorem preparedNestedEndpointDimension_bounds
    (s m : ℕ) (hm : m ≤ s) (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth outer inner : ℕ) {Bstruct pnum : ℝ}
    (hA : preparedNestedEndpointDimensionExponent s ≤ A)
    (houter : 1 ≤ outer) (hB : 0 ≤ Bstruct) (hnum : pnum ∈ Set.Icc 0 Bstruct)
    (nX M : ℕ) (hnX : (nX : ℝ) ≤ Bstruct) (hM : (M : ℝ) ≤ Bstruct) :
    allocatedComparisonDimension m pnum ≤ preparedFiniteForwardParameter A constants inner
      (candidateNestedForwardSeed A constants innerDepth outer Bstruct) ∧
    ((nX + m * M : ℕ) : ℝ) ≤ preparedFiniteForwardParameter A constants inner
      (candidateNestedForwardSeed A constants innerDepth outer Bstruct) := by
  have hAtwo := (preparedNestedEndpointDimensionExponent_two_le s).trans hA
  have hlocal := (exists_endpointDimension_uniform_budget s).choose_spec.2 m hm
    hB hnum nX M hnX hM
  have hwork := preparedFiniteForward_shiftedPower_le_work A
    (preparedNestedEndpointDimensionExponent s) constants innerDepth hAtwo hA hB
  have hseed : preparedFiniteForwardWork A constants innerDepth Bstruct ≤
      candidateNestedForwardSeed A constants innerDepth outer Bstruct := by
    simpa only [candidateNestedForwardSeed_succ, candidateNestedForwardSeed_zero] using
      candidateNestedForwardSeed_monotone A constants innerDepth hAtwo hB houter
  have hparameter := le_preparedFiniteForwardParameter A constants inner
    (candidateNestedForwardSeed_nonneg A constants innerDepth outer hB)
  exact ⟨hlocal.1.trans (hwork.trans (hseed.trans hparameter)),
    hlocal.2.trans (hwork.trans (hseed.trans hparameter))⟩

end Erdos3.VectorPolynomial

end

end OAI
end

