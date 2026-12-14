import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D05

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticCurve.Supersingular.LegendreJ
section
noncomputable section
open Polynomial
namespace RamanujanPetersson
variable {K : Type*} [Field K]
def legendreJ (l : K) : K :=
  2 ^ 8 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)
def jAutIndex [DecidableEq K] (j : K) : ℕ :=
  if j = 0 then 3 else if j = 1728 then 2 else 1
theorem jAutIndex_pos [DecidableEq K] (j : K) : 0 < jAutIndex j := by
  unfold jAutIndex; split_ifs <;> norm_num
theorem legendre_j (l : K) [(WeierstrassCurve.legendre l).IsElliptic] :
    (WeierstrassCurve.legendre l).j = legendreJ l := by
  obtain ⟨-, -, hB, hAB⟩ := (TauCeti.isElliptic_freyCurve_iff (A := (1 : K)) (B := -l)).mp ‹_›
  have hl : l ≠ 0 := by simpa using hB.ne_zero
  have hl1 : l - 1 ≠ 0 := by
    intro e
    have := hAB.ne_zero
    apply this
    linear_combination -e
  have := TauCeti.freyCurve_j (1 : K) (-l)
  unfold legendreJ
  have e : (1 : K) + -l ≠ 0 := hAB.ne_zero
  change (TauCeti.freyCurve (1 : K) (-l)).j = _
  rw [this]
  field_simp
  ring
theorem legendreJ_one_sub (l : K) : legendreJ (1 - l) = legendreJ l := by
  unfold legendreJ
  congr 1 <;> ring
theorem legendreJ_inv (l : K) : legendreJ l⁻¹ = legendreJ l := by
  by_cases h0 : l = 0
  · simp [h0, legendreJ]
  by_cases h1 : l = 1
  · simp [h1, legendreJ]
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  unfold legendreJ
  field_simp
  ring
def legendreOrbit [DecidableEq K] (l : K) : Finset K :=
  {l, 1 - l, l⁻¹, (1 - l)⁻¹, l / (l - 1), (l - 1) / l}
theorem legendreJ_div_sub_one {l : K} (_h0 : l ≠ 0) (h1 : l ≠ 1) :
    legendreJ (l / (l - 1)) = legendreJ l := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  have h1'' : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have : l / (l - 1) = 1 - (1 - l)⁻¹ := by field_simp; ring
  rw [this, legendreJ_one_sub, legendreJ_inv, legendreJ_one_sub]
theorem legendreJ_sub_one_div {l : K} (h0 : l ≠ 0) :
    legendreJ ((l - 1) / l) = legendreJ l := by
  have : (l - 1) / l = 1 - l⁻¹ := by field_simp
  rw [this, legendreJ_one_sub, legendreJ_inv]
theorem legendre_poly_identity (l x : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    2 ^ 8 * (x ^ 2 - x + 1) ^ 3 - legendreJ l * (x ^ 2 * (x - 1) ^ 2) =
      2 ^ 8 * ((x - l) * (x - (1 - l)) * (x - l⁻¹) * (x - (1 - l)⁻¹) * (x - l / (l - 1)) *
        (x - (l - 1) / l)) := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  have h1'' : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold legendreJ
  field_simp
  ring
theorem legendreJ_eq_imp_mem_orbit [DecidableEq K] {l x : K} (h0 : l ≠ 0) (h1 : l ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (h2 : (2 : K) ≠ 0) (h : legendreJ x = legendreJ l) :
    x ∈ legendreOrbit l := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have key : 2 ^ 8 * (x ^ 2 - x + 1) ^ 3 - legendreJ l * (x ^ 2 * (x - 1) ^ 2) = 0 := by
    rw [← h]; unfold legendreJ; field_simp; ring
  rw [legendre_poly_identity l x h0 h1] at key
  have h256 : (2 : K) ^ 8 ≠ 0 := pow_ne_zero _ h2
  have := (mul_eq_zero.mp key).resolve_left h256
  simp only [mul_eq_zero, sub_eq_zero] at this
  unfold legendreOrbit
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem legendreJ_mem_orbit [DecidableEq K] {l x : K} (h0 : l ≠ 0) (h1 : l ≠ 1)
    (hx : x ∈ legendreOrbit l) : legendreJ x = legendreJ l := by
  unfold legendreOrbit at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact legendreJ_one_sub _
  · exact legendreJ_inv _
  · rw [legendreJ_inv, legendreJ_one_sub]
  · exact legendreJ_div_sub_one h0 h1
  · exact legendreJ_sub_one_div h0
theorem legendreJ_eq_zero_iff {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) (h2 : (2 : K) ≠ 0) :
    legendreJ l = 0 ↔ l ^ 2 - l + 1 = 0 := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  unfold legendreJ
  simp [h0, h1', h2, div_eq_zero_iff]
theorem legendreJ_eq_1728_iff {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) (h2 : (2 : K) ≠ 0) :
    legendreJ l = 1728 ↔ (l + 1) * (l - 2) * (2 * l - 1) = 0 := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  have h64 : (64 : K) ≠ 0 := by
    have : (64 : K) = 2 ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  unfold legendreJ
  rw [div_eq_iff (by positivity)]
  have e : 2 ^ 8 * (l ^ 2 - l + 1) ^ 3 - 1728 * (l ^ 2 * (l - 1) ^ 2) =
      64 * ((l + 1) * (l - 2) * (2 * l - 1)) ^ 2 := by ring
  constructor
  · intro h
    have : 64 * ((l + 1) * (l - 2) * (2 * l - 1)) ^ 2 = 0 := by rw [← e, h]; ring
    simpa [h64] using this
  · intro h
    have : 2 ^ 8 * (l ^ 2 - l + 1) ^ 3 - 1728 * (l ^ 2 * (l - 1) ^ 2) = 0 := by
      rw [e, h]; ring
    linear_combination this
theorem two_mul_two_inv_aux (h2 : (2 : K) ≠ 0) : (2 : K) * 2⁻¹ = 1 :=
  mul_inv_cancel₀ h2
theorem legendreOrbit_neg_one [DecidableEq K] (_h2 : (2 : K) ≠ 0) :
    legendreOrbit (-1 : K) = {-1, 2, 2⁻¹} := by
  have e1 : (1 : K) - -1 = 2 := by ring
  have e2 : (-1 : K)⁻¹ = -1 := by simp
  have e3 : (-1 : K) - 1 = -2 := by ring
  have e4 : (-1 : K) / -2 = 2⁻¹ := by rw [neg_div_neg_eq]; simp
  have e5 : (-2 : K) / -1 = 2 := by simp
  unfold legendreOrbit
  simp only [e1, e2, e3, e4, e5]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
theorem legendreOrbit_two [DecidableEq K] (_h2 : (2 : K) ≠ 0) :
    legendreOrbit (2 : K) = {-1, 2, 2⁻¹} := by
  have e1 : (1 : K) - 2 = -1 := by ring
  have e2 : (2 : K) - 1 = 1 := by ring
  unfold legendreOrbit
  simp only [e1, e2]
  simp only [inv_neg, inv_one, div_one, one_div]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
theorem legendreOrbit_two_inv [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    legendreOrbit (2⁻¹ : K) = {-1, 2, 2⁻¹} := by
  have h := mul_inv_cancel₀ h2
  have e1 : (1 : K) - 2⁻¹ = 2⁻¹ := by linear_combination -h
  have e2 : (2⁻¹ : K) - 1 = -2⁻¹ := by linear_combination h
  have e3 : (2⁻¹ : K) / -2⁻¹ = -1 := by
    rw [div_neg, div_self (inv_ne_zero h2)]
  have e4 : (-2⁻¹ : K) / 2⁻¹ = -1 := by
    rw [neg_div, div_self (inv_ne_zero h2)]
  unfold legendreOrbit
  simp only [e1, e2, e3, e4, inv_inv]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
theorem card_neg_one_two_inv [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (({-1, 2, 2⁻¹} : Finset K)).card = 3 := by
  have h := mul_inv_cancel₀ h2
  generalize (2 : K)⁻¹ = t at h ⊢
  refine Finset.card_eq_three.mpr ⟨-1, 2, t, ?_, ?_, ?_, rfl⟩
  · intro e; exact h3 (by linear_combination (-1) * e)
  · intro e; exact h3 (by linear_combination (-2) * e - h)
  · intro e; exact h3 (by linear_combination 2 * e + h)
theorem card_orbit_mul_jAutIndex [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {l : K}
    (h0 : l ≠ 0) (h1 : l ≠ 1) : (legendreOrbit l).card * jAutIndex (legendreJ l) = 6 := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  have h1'' : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h1728 : (1728 : K) ≠ 0 := by
    have : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  by_cases hA : l ^ 2 - l + 1 = 0
  · have hJ : legendreJ l = 0 := (legendreJ_eq_zero_iff h0 h1 h2).mpr hA
    have e1 : l⁻¹ = 1 - l := by
      field_simp; linear_combination hA
    have e2 : (1 - l)⁻¹ = l := by
      field_simp; linear_combination hA
    have e3 : l / (l - 1) = 1 - l := by
      field_simp; linear_combination hA
    have e4 : (l - 1) / l = l := by
      field_simp; first | linear_combination hA | linear_combination -hA
    have hne : l ≠ 1 - l := by
      intro e
      exact h3 (by linear_combination 4 * hA - (2 * l - 1) * e)
    have : legendreOrbit l = {l, 1 - l} := by
      unfold legendreOrbit
      rw [e1, e2, e3, e4]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this, Finset.card_pair hne, hJ]
    simp [jAutIndex]
  by_cases hB : (l + 1) * (l - 2) * (2 * l - 1) = 0
  · have hJ : legendreJ l = 1728 := (legendreJ_eq_1728_iff h0 h1 h2).mpr hB
    have hJ0 : legendreJ l ≠ 0 := fun e => hA ((legendreJ_eq_zero_iff h0 h1 h2).mp e)
    have hcard : (legendreOrbit l).card = 3 := by
      have key : legendreOrbit l = {-1, 2, 2⁻¹} := by
        rcases mul_eq_zero.mp hB with hB | hB
        · rcases mul_eq_zero.mp hB with hB | hB
          · have : l = -1 := by linear_combination hB
            rw [this]; exact legendreOrbit_neg_one h2
          · have : l = 2 := by linear_combination hB
            rw [this]; exact legendreOrbit_two h2
        · have : l = 2⁻¹ := by
            field_simp; linear_combination hB
          rw [this]; exact legendreOrbit_two_inv h2
      rw [key]; exact card_neg_one_two_inv h2 h3
    rw [hcard]
    unfold jAutIndex
    rw [ite_eq_right hJ0, ite_eq_left hJ]
  · have hJ0 : legendreJ l ≠ 0 := fun e => hA ((legendreJ_eq_zero_iff h0 h1 h2).mp e)
    have hJ1 : legendreJ l ≠ 1728 := fun e => hB ((legendreJ_eq_1728_iff h0 h1 h2).mp e)
    have hB1 : l + 1 ≠ 0 := fun e => hB (by rw [e]; ring)
    have hB2 : l - 2 ≠ 0 := fun e => hB (by rw [e]; ring)
    have hB3 : 2 * l - 1 ≠ 0 := fun e => hB (by rw [e]; ring)
    have hcard : (legendreOrbit l).card = 6 := by
      have hl :
          legendreOrbit l = [l, 1 - l, l⁻¹, (1 - l)⁻¹, l / (l - 1), (l - 1) / l].toFinset := by
        ext; simp [legendreOrbit]
      have nd : [l, 1 - l, l⁻¹, (1 - l)⁻¹, l / (l - 1), (l - 1) / l].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        all_goals
          intro h
          field_simp at h
          grind
      rw [hl, List.toFinset_card_of_nodup nd]
      rfl
    rw [hcard]
    unfold jAutIndex
    rw [ite_eq_right hJ0, ite_eq_right hJ1]
theorem legendreOrbit_filter [DecidableEq K] (h2 : (2 : K) ≠ 0) (R : Finset K) (h0 : (0 : K) ∉ R)
    (h1 : (1 : K) ∉ R) (hsub : ∀ l ∈ R, 1 - l ∈ R) (hinv : ∀ l ∈ R, l⁻¹ ∈ R) {l : K}
    (hl : l ∈ R) : R.filter (fun x => legendreJ x = legendreJ l) = legendreOrbit l := by
  have hl0 : l ≠ 0 := fun e => h0 (e ▸ hl)
  have hl1 : l ≠ 1 := fun e => h1 (e ▸ hl)
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hJ⟩
    exact legendreJ_eq_imp_mem_orbit hl0 hl1 (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx)) h2 hJ
  · intro hx
    refine ⟨?_, legendreJ_mem_orbit hl0 hl1 hx⟩
    have h1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
    have h1'' : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl1)
    unfold legendreOrbit at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have e1 : l / (l - 1) = 1 - (1 - l)⁻¹ := by field_simp; ring
    have e2 : (l - 1) / l = 1 - l⁻¹ := by field_simp
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hl
    · exact hsub _ hl
    · exact hinv _ hl
    · exact hinv _ (hsub _ hl)
    · rw [e1]; exact hsub _ (hinv _ (hsub _ hl))
    · rw [e2]; exact hsub _ (hinv _ hl)
theorem sum_inv_jAutIndex_image_legendreJ [IsAlgClosed K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (R : Finset K) (h0 : (0 : K) ∉ R) (h1 : (1 : K) ∉ R)
    (hsub : ∀ l ∈ R, 1 - l ∈ R) (hinv : ∀ l ∈ R, l⁻¹ ∈ R) :
    ∑ j ∈ R.image legendreJ, ((jAutIndex j : ℚ))⁻¹ = (R.card : ℚ) / 6 := by
  have hmaps : ∀ l ∈ R, legendreJ l ∈ R.image legendreJ := fun l hl =>
    Finset.mem_image_of_mem _ hl
  have := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 / 6 : ℚ))
  rw [Finset.sum_const, nsmul_eq_mul] at this
  calc ∑ j ∈ R.image legendreJ, ((jAutIndex j : ℚ))⁻¹
      = ∑ j ∈ R.image legendreJ, ∑ l ∈ R with legendreJ l = j, (1 / 6 : ℚ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        have hl0 : l ≠ 0 := fun e => h0 (e ▸ hl)
        have hl1 : l ≠ 1 := fun e => h1 (e ▸ hl)
        rw [legendreOrbit_filter h2 R h0 h1 hsub hinv hl, Finset.sum_const, nsmul_eq_mul]
        have hc := card_orbit_mul_jAutIndex h2 h3 hl0 hl1
        have hc' : ((legendreOrbit l).card : ℚ) * (jAutIndex (legendreJ l) : ℚ) = 6 := by
          exact_mod_cast hc
        have hp : (jAutIndex (legendreJ l) : ℚ) ≠ 0 := by
          exact_mod_cast (jAutIndex_pos (legendreJ l)).ne'
        field_simp
        linarith
    _ = (R.card : ℚ) / 6 := by rw [this]; ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.EllipticCurve.Supersingular.Basic
section
noncomputable section
open Polynomial
namespace RamanujanPetersson
def supersingularJ (p : ℕ) (K : Type*) [Field K] : Set K :=
  {j | ∀ (W : WeierstrassCurve K) [W.IsElliptic], W.j = j → W.hasseInvariant p = 0}
section Helpers
variable {K : Type*} [Field K]
theorem isElliptic_legendre {l : K} (h2 : (2 : K) ≠ 0) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    (WeierstrassCurve.legendre l).IsElliptic :=
  (TauCeti.isElliptic_freyCurve_iff_ne_zero h2 1 (-l)).mpr
    ⟨one_ne_zero, neg_ne_zero.mpr h0, by rwa [← sub_eq_add_neg, sub_ne_zero, Ne, eq_comm]⟩
theorem exists_legendreJ_eq [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (j : K) :
    ∃ l : K, l ≠ 0 ∧ l ≠ 1 ∧ legendreJ l = j := by
  set P : K[X] := C (2 ^ 8 : K) * (X ^ 2 - X + 1) ^ 3 - C j * (X ^ 2 * (X - 1) ^ 2) with hP
  have hdeg : P.degree ≠ 0 := by
    have h6 : P.coeff 6 ≠ 0 := by
      have : P.coeff 6 = 2 ^ 8 := by
        simp only [hP, coeff_sub, coeff_C_mul]
        have e1 : ((X ^ 2 - X + 1 : K[X]) ^ 3).coeff 6 = 1 := by
          have : ((X ^ 2 - X + 1 : K[X]) ^ 3) = X ^ 6 - 3 * X ^ 5 + 6 * X ^ 4 - 7 * X ^ 3
              + 6 * X ^ 2 - 3 * X + 1 := by ring
          rw [this]; simp [coeff_X, coeff_one, coeff_X_pow]
        have e2 : (X ^ 2 * (X - 1) ^ 2 : K[X]).coeff 6 = 0 := by
          have : (X ^ 2 * (X - 1) ^ 2 : K[X]) = X ^ 4 - 2 * X ^ 3 + X ^ 2 := by ring
          rw [this]; simp [coeff_X_pow]
        rw [e1, e2]; simp
      rw [this]; exact pow_ne_zero _ h2
    intro h
    have := Polynomial.le_degree_of_ne_zero h6
    rw [h] at this
    exact absurd this (by decide)
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root P hdeg
  simp only [IsRoot, hP, eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] at hl
  have h0 : l ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, zero_add,
      one_pow, mul_one, zero_sub, even_two, Even.neg_pow, mul_zero, sub_zero,
      pow_eq_zero_iff] at hl
    exact h2 (by simpa using hl)
  have h1 : l ≠ 1 := by
    rintro rfl
    simp only [one_pow, sub_self, zero_add, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, pow_eq_zero_iff] at hl
    exact h2 (by simpa using hl)
  refine ⟨l, h0, h1, ?_⟩
  have : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))
  unfold legendreJ
  rw [div_eq_iff this]
  linear_combination hl
variable {p : ℕ} [Fact p.Prime] [CharP K p]
theorem legendreJ_mem_supersingularJ_iff [IsAlgClosed K] (hp : p ≠ 2) {l : K} (h0 : l ≠ 0)
    (h1 : l ≠ 1) :
    legendreJ l ∈ supersingularJ p K ↔
      ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).eval l = 0 := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hne : ((-4 : K)) ^ ((p - 1) / 2) ≠ 0 := by
    refine pow_ne_zero _ (neg_ne_zero.mpr ?_)
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have := isElliptic_legendre h2 h0 h1
  constructor
  · intro h
    have := h _ (legendre_j l)
    rw [WeierstrassCurve.hasseInvariant_legendre hodd] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  · intro h W _ hW
    have hH : (WeierstrassCurve.legendre l).hasseInvariant p = 0 := by
      rw [WeierstrassCurve.hasseInvariant_legendre hodd, h, mul_zero]
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
      (E := W) (E' := WeierstrassCurve.legendre l) (by rw [hW, legendre_j])
    have := WeierstrassCurve.hasseInvariant_variableChange (p := p) W C
    rw [hC, hH] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (Units.ne_zero _))
end Helpers
theorem supersingularJ_eq_image_legendreJ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (K : Type*)
    [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] :
    supersingularJ p K =
      legendreJ ''
        ↑(((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).roots.toFinset) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have hne : ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h
    have := deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h] at this; simp at this
  ext j
  simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot]
  constructor
  · intro hj
    obtain ⟨l, h0, h1, rfl⟩ := exists_legendreJ_eq h2 j
    exact ⟨l, (legendreJ_mem_supersingularJ_iff hp h0 h1).mp hj, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have h0 : l ≠ 0 := by
      rintro rfl
      rw [deuringPolynomial_map_eval_zero] at hl; exact one_ne_zero hl
    have h1 : l ≠ 1 := by
      rintro rfl
      have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
      obtain ⟨m, rfl⟩ := hodd
      have hm : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hm] at hl
      exact deuringPolynomial_map_eval_one_ne_zero (K := K) m hl
    exact (legendreJ_mem_supersingularJ_iff hp h0 h1).mpr hl
theorem sum_inv_jAutIndex_supersingularJ (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (K : Type*)
    [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] (S : Finset K)
    (hS : ∀ j, j ∈ S ↔ j ∈ supersingularJ p K) :
    ∑ j ∈ S, ((jAutIndex j : ℚ))⁻¹ = ((p : ℚ) - 1) / 12 := by
  have hp2 : p ≠ 2 := by omega
  have hne0 : ∀ n : ℕ, 0 < n → n < p → (n : K) ≠ 0 := fun n hn hnp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    exact absurd (Nat.le_of_dvd hn h) (by omega)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast hne0 2 (by norm_num) (by omega)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hne0 3 (by norm_num) (by omega)
  have hne : ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h
    have := deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h] at this; simp at this
  set R := ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).roots.toFinset with hR
  have hmem : ∀ l,
      l ∈ R ↔ ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).eval l = 0 := by
    intro l; simp [hR, mem_roots hne]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h0 : ∀ l ∈ R, l ≠ 0 := by
    rintro l hl rfl
    rw [hmem, deuringPolynomial_map_eval_zero] at hl; exact one_ne_zero hl
  have h1 : ∀ l ∈ R, l ≠ 1 := by
    rintro l hl rfl
    rw [hmem] at hl
    obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm] at hl
    exact deuringPolynomial_map_eval_one_ne_zero (K := K) m hl
  have hss : ∀ l ∈ R, legendreJ l ∈ supersingularJ p K := fun l hl =>
    (legendreJ_mem_supersingularJ_iff hp2 (h0 l hl) (h1 l hl)).mpr ((hmem l).mp hl)
  have hsub : ∀ l ∈ R, 1 - l ∈ R := by
    intro l hl
    have a0 : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm (h1 l hl))
    have a1 : 1 - l ≠ 1 := fun h => h0 l hl (by linear_combination -h)
    rw [hmem, ← legendreJ_mem_supersingularJ_iff hp2 a0 a1, legendreJ_one_sub]
    exact hss l hl
  have hinv : ∀ l ∈ R, l⁻¹ ∈ R := by
    intro l hl
    have a0 : l⁻¹ ≠ 0 := inv_ne_zero (h0 l hl)
    have a1 : l⁻¹ ≠ 1 := fun h => h1 l hl (inv_eq_one.mp h)
    rw [hmem, ← legendreJ_mem_supersingularJ_iff hp2 a0 a1, legendreJ_inv]
    exact hss l hl
  have hSR : S = R.image legendreJ := by
    ext j
    rw [hS, supersingularJ_eq_image_legendreJ p hp2 K]
    simp [hR]
  have hcard : R.card = (p - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm, hR, hm]
    exact card_deuringPolynomial_rootSet (K := K) m
  rw [hSR, sum_inv_jAutIndex_image_legendreJ h2 h3 R (fun h => h0 _ h rfl)
    (fun h => h1 _ h rfl) hsub hinv, hcard]
  obtain ⟨m, rfl⟩ := hodd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  push_cast
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Hasse
section
section
namespace RamanujanPetersson.SS3
open Polynomial
theorem hasse_shortW_eq (p : ℕ) {K : Type*} [Field K] (a b : K) :
    (shortW a b).hasseInvariant p =
      (4 : K) ^ ((p - 1) / 2) * ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1) := by
  have h : (shortW a b).Ψ₂Sq = C 4 * (X ^ 3 + C a * X + C b) := by
    simp only [WeierstrassCurve.Ψ₂Sq, shortW, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    simp only [map_mul, map_add, map_ofNat, map_zero]
    ring_nf
    simp
  rw [WeierstrassCurve.hasseInvariant, h, mul_pow, ← C_pow, coeff_C_mul]
theorem jShort_mem_ssJSetHasse {F : Type*} [Field F] [Fintype F]
    (p n : ℕ) [hp : Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n)
    (hp2 : p ≠ 2) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hdvd : (p : ℤ) ∣ traceFrob (shortW a b))
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p] :
    jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K := by
  classical
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20)
    exact hp2 this
  have hell0 := shortW_isElliptic h2 a b h
  have hodd : Odd (Fintype.card F) := by
    rw [hcard]; exact (hp.out.odd_of_ne_two hp2).pow
  have hcast : ((traceFrob (shortW a b) : ℤ) : F) = 0 := (CharP.intCast_eq_zero_iff F p _).2 hdvd
  have hA := Ell.traceFrob_cast_eq_coeff hodd a b h
  rw [hcast] at hA
  have hH := coeff_p_sub_one_eq_zero p n hcard hn hp2 a b hA.symm
  set f : F →+* K := algebraMap F K with hf
  have hK : ((X ^ 3 + C (f a) * X + C (f b)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
    have e : (X ^ 3 + C (f a) * X + C (f b)) ^ ((p - 1) / 2) =
        ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).map f := by
      simp [Polynomial.map_pow]
    rw [e, coeff_map, hH, map_zero]
  have hW0 : (shortW (f a) (f b)).hasseInvariant p = 0 := by
    rw [hasse_shortW_eq, hK, mul_zero]
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have hxK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  have hell : (shortW (f a) (f b)).IsElliptic := shortW_isElliptic h2K _ _ hxK
  intro W hW hj
  have hj' : W.j = (shortW (f a) (f b)).j := by rw [hj, shortW_j]
  obtain ⟨C0, hC0⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W (shortW (f a) (f b)) hj'
  have := WeierstrassCurve.hasseInvariant_variableChange (p := p) W C0
  rw [hC0, hW0] at this
  have hu : ((C0.u⁻¹ : Kˣ) : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  exact (mul_eq_zero.1 this.symm).resolve_left hu
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.SS3Exist
section
section
namespace RamanujanPetersson.SS3
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [Fintype F] [DecidableEq F] in
theorem exists_model_of_j (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j : F) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = j := by
  classical
  have n27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have n4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have n1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have n108 : (108 : F) ≠ 0 := by
    have : (108 : F) = 2 ^ 2 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  by_cases hj0 : j = 0
  · refine ⟨(0, 1), by simpa using n27, ?_⟩
    simp [jShort, hj0]
  by_cases hj1 : j = 1728
  · refine ⟨(1, 0), by simpa using n4, ?_⟩
    simp only [jShort, hj1]
    rw [div_eq_iff (by simpa using n4)]
    norm_num
  have hd : (1728 : F) - j ≠ 0 := sub_ne_zero.2 (Ne.symm hj1)
  have hD : 4 * (3 * j * (1728 - j)) ^ 3 + 27 * (2 * j * (1728 - j) ^ 2) ^ 2 =
      108 * 1728 * (j ^ 2 * (1728 - j) ^ 3) := by ring
  refine ⟨(3 * j * (1728 - j), 2 * j * (1728 - j) ^ 2), ?_, ?_⟩
  · simp only
    rw [hD]
    exact mul_ne_zero (mul_ne_zero n108 n1728)
      (mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hd))
  · simp only [jShort]
    rw [hD]
    have : (108 : F) * 1728 * (j ^ 2 * (1728 - j) ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero n108 n1728) (mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hd))
    rw [div_eq_iff this]
    ring
omit [DecidableEq F] in
theorem dvd_trace_of_jShort_mem (p n : ℕ) [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n) (hp2 : p ≠ 2) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p]
    (hj : jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K) :
    (p : ℤ) ∣ traceFrob (shortW a b) := by
  classical
  have hp2' : p ≠ 2 := hp2
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have hfi : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff (algebraMap F K) hfi).2 h2
    rwa [map_ofNat (algebraMap F K) 2] at this
  have hxK : 4 * algebraMap F K a ^ 3 + 27 * algebraMap F K b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff (algebraMap F K) hfi).2 h
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat (algebraMap F K) 4,
      map_ofNat (algebraMap F K) 27] at this
  have hell : (shortW (algebraMap F K a) (algebraMap F K b)).IsElliptic :=
    shortW_isElliptic h2K _ _ hxK
  have hh := hj (shortW (algebraMap F K a) (algebraMap F K b)) (by rw [shortW_j])
  rw [hasse_shortW_eq] at hh
  have h4 : (4 : K) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ (by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2K)
  have hK := (mul_eq_zero.1 hh).resolve_left h4
  have e : (Polynomial.X ^ 3 + Polynomial.C (algebraMap F K a) * Polynomial.X +
      Polynomial.C (algebraMap F K b)) ^ ((p - 1) / 2) =
      ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2)).map
        (algebraMap F K) := by
    simp [Polynomial.map_pow]
  rw [e, Polynomial.coeff_map] at hK
  have hH : ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^
      ((p - 1) / 2)).coeff (p - 1) = 0 := hfi (by simpa using hK)
  have hodd : Odd (Fintype.card F) := by
    rw [hcard]; exact (hp.out.odd_of_ne_two hp2).pow
  have hA := Ell.traceFrob_cast_eq_coeff hodd a b h
  rw [coeff_q_eq_pow p n hcard hp2 a b, hH, zero_pow (by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp)] at hA
  exact (CharP.intCast_eq_zero_iff F p _).1 hA
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.SSj
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS3
theorem ss_j_pow {L : Type*} [Field L] (p : ℕ) [ExpChar L p] (hp : p.Prime)
    (W : WeierstrassCurve L) [W.IsElliptic] (hss : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set φ := mulByIntIsogenyOfNeZero W.toAffine hp0 with hφ
  have hdeg : φ.degree = p ^ 2 := by
    rw [hφ, degree_mulByIntIsogenyOfNeZero]; simp
  have hsep : φ.separableDegree = 1 :=
    (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one (p := p)
      (W := W)).1 hss
  have hins : φ.inseparableDegree = p ^ 2 := by
    have h := φ.separableDegree_mul_inseparableDegree
    rw [hsep, hdeg, one_mul] at h
    exact h
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have hχdeg : χ.degree = 1 := by
    have h := congrArg Isogeny.degree hχ
    rw [degree_comp, degree_iterateRelativeFrobeniusIsogeny, hdeg] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (h.trans (one_mul _).symm)
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  have h1 := WeierstrassCurve.variableChange_j (W := W.map (iterateFrobenius L p 2)) (C := C)
  have h2 : (C • W.map (iterateFrobenius L p 2)).j = W.j := by
    simp only [hC]
  rw [h2, WeierstrassCurve.map_j] at h1
  simpa [iterateFrobenius_def] using h1.symm
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.SSjRange
section
section
namespace RamanujanPetersson.SS3
open Polynomial
theorem ssJ_isAlgebraic (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : IsAlgebraic (ZMod p) j := by
  classical
  rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K] at hj
  obtain ⟨l, hl, rfl⟩ := hj
  have hl' : l ∈ (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset) := hl
  rw [Multiset.mem_toFinset] at hl'
  have hne :
      ((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h0
    have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h0] at this; simp at this
  have hroot := (Polynomial.mem_roots hne).1 hl'
  have hal : IsAlgebraic (ZMod p) l := by
    refine ⟨(RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom (ZMod p)),
      ?_, ?_⟩
    · intro h0
      have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := ZMod p) ((p - 1) / 2)
      rw [h0] at this; simp at this
    · have e : (Int.castRingHom K) = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, ← e]
      exact (Polynomial.IsRoot.def.1 hroot)
  unfold RamanujanPetersson.legendreJ
  let A := algebraicClosure (ZMod p) K
  have hlA : l ∈ A := (mem_algebraicClosure_iff).2 hal
  have : (2 : K) ^ 8 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) ∈ A := by
    refine div_mem (mul_mem (pow_mem (by
      have : (2 : K) = ((2 : ℕ) : K) := by norm_cast
      rw [this]; exact natCast_mem A 2) 8) (pow_mem (add_mem (sub_mem (pow_mem hlA 2) hlA)
        (one_mem A)) 3)) (mul_mem (pow_mem hlA 2) (pow_mem (sub_mem hlA (one_mem A)) 2))
  exact (mem_algebraicClosure_iff).1 this
theorem ssJ_pow (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : j ^ (p ^ 2) = j := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hal := ssJ_isAlgebraic p hp2 K j hj
  let L := IntermediateField.adjoin (ZMod p) ({j} : Set K)
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hal.isIntegral
  have : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card L p
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have h2 : (2 : L) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff L p 2).1 h20))
  have h3 : (3 : L) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff L p 3).1 h30))
  let jL : L := ⟨j, IntermediateField.mem_adjoin_simple_self (ZMod p) j⟩
  obtain ⟨⟨a, b⟩, hab, hj0⟩ := exists_model_of_j h2 h3 jL
  simp only at hab hj0
  have hjK : jShort (algebraMap L K a) (algebraMap L K b) = j := by
    rw [← jShort_map, hj0]; rfl
  have hdvd := dvd_trace_of_jShort_mem p m hm hm1 hp2 a b hab K (hjK ▸ hj)
  have hell : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hab
  have : ExpChar L p := ExpChar.prime hp.out
  have hss : (shortW a b).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have := ss_j_pow p hp.out (shortW a b) hss
  rw [shortW_j, hj0] at this
  have := congrArg (algebraMap L K) this
  simpa using this
theorem ssJ_mem_range {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hcard : Fintype.card F = p ^ n)
    (hn : Even n) (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p]
    [Algebra (ZMod p) K] (j : K) (hj : j ∈ RamanujanPetersson.supersingularJ p K) :
    j ∈ Set.range (algebraMap F K) := by
  classical
  have h := ssJ_pow p hp5 K j hj
  obtain ⟨k, hk⟩ := hn
  have key : ∀ i : ℕ, j ^ (p ^ 2) ^ i = j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h]
  apply mem_range_algebraMap_of_pow_card
  rw [hcard, hk, ← two_mul, pow_mul]
  exact key k
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SS.Factor
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS
variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]
theorem exists_dualFrobenius_eq_comp (hss : W.IsSupersingular p) :
    ∃ ι : TauCeti.Isogeny W.toAffine W.toAffine, ι.degree = 1 ∧
      ι.comp (frobeniusIsogeny W.toAffine) = dualFrobeniusIsogeny W.toAffine := by
  classical
  have hpi := (WeierstrassCurve.isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny p
    W.toAffine).1 hss
  obtain ⟨hp, f, hq⟩ : p.Prime ∧ ∃ f : ℕ, Nat.card F = p ^ f := by
    rcases expChar_is_prime_or_one F p with hp | rfl
    · have := (TauCeti.CompatE.expChar_prime_iff (R := F) hp).1 ‹ExpChar F p›
      let _ := Fintype.ofFinite F
      obtain ⟨f, -, hq⟩ := FiniteField.card F p
      exact ⟨hp, f, by rw [Nat.card_eq_fintype_card]; exact hq⟩
    · have := charZero_of_expChar_one' F
      have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
      exact (not_finite F).elim
  set π := frobeniusIsogeny W.toAffine
  set π' := dualFrobeniusIsogeny W.toAffine
  have hdK : Module.finrank π'.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_dualFrobeniusIsogeny, hq]
  have hdR : Module.finrank π.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_frobeniusIsogeny, hq]
  have : FiniteDimensional π'.fieldPullback.fieldRange W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdK]; exact pow_pos hp.pos _)
  have hle : π.fieldPullback.fieldRange ≤ π'.fieldPullback.fieldRange := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow
      π'.fieldPullback.fieldRange W.toAffine.FunctionField p hdK.le w
    have hw : π.fieldPullback w = w ^ p ^ f := by
      rw [fieldPullback_frobeniusIsogeny_apply, hq]
    change π.fieldPullback w ∈ _
    rw [hw, ← hy]
    exact y.2
  have heq : π.fieldPullback.fieldRange = π'.fieldPullback.fieldRange :=
    IntermediateField.eq_of_le_of_finrank_eq' hle (by rw [hdK, hdR])
  obtain ⟨ι, hι, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le π π').2 heq.ge
  refine ⟨ι, ?_, hι⟩
  have h := congrArg TauCeti.Isogeny.degree hι
  rw [degree_comp, degree_dualFrobeniusIsogeny, degree_frobeniusIsogeny] at h
  exact (Nat.mul_right_cancel Nat.card_pos (h.trans (one_mul _).symm))
end RamanujanPetersson.SS
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FrobFactor
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS
variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]
include p in
omit [W.IsElliptic] in
theorem exists_comp_frobenius_eq_of_purelyInseparable
    (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hpi : IsPurelyInseparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hdeg : φ.degree = Nat.card F) :
    ∃ ι : TauCeti.Isogeny W.toAffine W.toAffine, ι.degree = 1 ∧
      ι.comp (frobeniusIsogeny W.toAffine) = φ := by
  classical
  obtain ⟨hp, f, hq⟩ : p.Prime ∧ ∃ f : ℕ, Nat.card F = p ^ f := by
    rcases expChar_is_prime_or_one F p with hp | rfl
    · have := (TauCeti.CompatE.expChar_prime_iff (R := F) hp).1 ‹ExpChar F p›
      let _ := Fintype.ofFinite F
      obtain ⟨f, -, hq⟩ := FiniteField.card F p
      exact ⟨hp, f, by rw [Nat.card_eq_fintype_card]; exact hq⟩
    · have := charZero_of_expChar_one' F
      have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
      exact (not_finite F).elim
  set π := frobeniusIsogeny W.toAffine
  have hdK : Module.finrank φ.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, hdeg, hq]
  have hdR : Module.finrank π.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_frobeniusIsogeny, hq]
  have : FiniteDimensional φ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdK]; exact pow_pos hp.pos _)
  have hle : π.fieldPullback.fieldRange ≤ φ.fieldPullback.fieldRange := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow
      φ.fieldPullback.fieldRange W.toAffine.FunctionField p hdK.le w
    have hw : π.fieldPullback w = w ^ p ^ f := by
      rw [fieldPullback_frobeniusIsogeny_apply, hq]
    change π.fieldPullback w ∈ _
    rw [hw, ← hy]
    exact y.2
  have heq : π.fieldPullback.fieldRange = φ.fieldPullback.fieldRange :=
    IntermediateField.eq_of_le_of_finrank_eq' hle (by rw [hdK, hdR])
  obtain ⟨ι, hι, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le π φ).2 heq.ge
  refine ⟨ι, ?_, hι⟩
  have h := congrArg TauCeti.Isogeny.degree hι
  rw [degree_comp, hdeg, degree_frobeniusIsogeny] at h
  exact (Nat.mul_right_cancel Nat.card_pos (h.trans (one_mul _).symm))
end RamanujanPetersson.SS
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Generic
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS3
theorem scalar_charpoly {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] (c : ℤ)
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) = c • (1 : Hom W.toAffine W.toAffine)) :
    c * c - W.frobeniusTrace * c + (Nat.card F : ℤ) = 0 := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  rw [← Hom.mul_def, hπ, show Hom.id W.toAffine = (1 : Hom W.toAffine W.toAffine) from rfl] at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  have h0 :
      ((c * c - W.frobeniusTrace * c + (Nat.card F : ℤ) : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
    push_cast
    rw [h]
    abel
  exact_mod_cast h0
theorem trace_eq_pm_of_ss_generic {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (m : ℕ)
    (hm : m ≠ 0) (hcard : Fintype.card F = p ^ (2 * m)) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hdvd : (p : ℤ) ∣ traceFrob (shortW a b)) :
    traceFrob (shortW a b) = 2 * (p : ℤ) ^ m ∨ traceFrob (shortW a b) = -(2 * (p : ℤ) ^ m) := by
  classical
  have : (shortW a b).IsElliptic := shortW_isElliptic h2 a b h
  have : ExpChar F p := ExpChar.prime hp.out
  have : Finite F := inferInstance
  set W := shortW a b with hW
  have hss : W.IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have hne : ((p : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  set φ := mulByIntIsogenyOfNeZero W.toAffine hne with hφ
  have hsep : φ.separableDegree = 1 :=
    (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one
      (p := p) (W := W) hm).1 hss
  have hpi := (separableDegree_eq_one_iff_isPurelyInseparable φ).1 hsep
  have hdeg : φ.degree = Nat.card F := by
    rw [hφ, degree_mulByIntIsogenyOfNeZero, Nat.card_eq_fintype_card, hcard]
    rw [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul, mul_comm]
  obtain ⟨ι, hι1, hι⟩ := SS.exists_comp_frobenius_eq_of_purelyInseparable p W φ hpi hdeg
  set π : Hom W.toAffine W.toAffine := Hom.ofIsogeny (frobeniusIsogeny W.toAffine) with hπ
  set e : Hom W.toAffine W.toAffine := Hom.ofIsogeny ι with he
  have hep : e * π = ((p : ℤ) ^ m) • (1 : Hom W.toAffine W.toAffine) := by
    rw [he, hπ, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, hι, hφ]
    change Hom.ofIsogeny (mulByIntIsogeny _ _) = _
    rw [ofIsogeny_mulByIntIsogeny, Hom.one_def]
  have heu : IsUnit e := by
    rw [he, Hom.isUnit_iff_degree_eq_one, Hom.degree_ofIsogeny]; exact hι1
  have hgeA : 2 ≤ autCard (a, b) := by
    have : ({1, -1} : Finset Fˣ) ⊆
        Finset.univ.filter (fun u : Fˣ => scaleAB u (a, b) = (a, b)) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl
      · simp [scaleAB]
      · simp only [scaleAB, Prod.mk.injEq]
        exact ⟨by norm_num, by norm_num⟩
    have hne : (1 : Fˣ) ≠ -1 := by
      intro h1
      have := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at this
      apply h2
      linear_combination this
    have hc := Finset.card_le_card this
    rw [Finset.card_pair hne] at hc
    exact hc
  have hleA : autCard (a, b) ≤ 2 := by
    have := autCard_le (a, b) (Or.inl ha)
    simpa [ha, hb] using this
  have hcardU : Nat.card (Hom W.toAffine W.toAffine)ˣ = 2 := by
    rw [← autCard_eq_card_units h2 h3 (a, b) h]; omega
  have hunits : ∀ u : (Hom W.toAffine W.toAffine)ˣ, u = 1 ∨ u = -1 := by
    intro u
    have hfin : Finite (Hom W.toAffine W.toAffine)ˣ := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite (Hom W.toAffine W.toAffine)ˣ
    have h1 : (1 : (Hom W.toAffine W.toAffine)ˣ) ≠ -1 := by
      intro h1
      have := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at this
      rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two] at this
      exact two_ne_zero this
    by_contra hcon
    push Not at hcon
    have h3 : ({u, 1, -1} : Finset (Hom W.toAffine W.toAffine)ˣ).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨u, 1, -1, hcon.1, hcon.2, h1, rfl⟩
    have := Finset.card_le_univ ({u, 1, -1} : Finset (Hom W.toAffine W.toAffine)ˣ)
    rw [h3, ← Nat.card_eq_fintype_card, hcardU] at this
    omega
  obtain ⟨u, hu⟩ := heu
  set r : ℤ := (p : ℤ) ^ m with hr
  have hr0 : r ≠ 0 := hne
  have hcardr : (Nat.card F : ℤ) = r * r := by
    rw [Nat.card_eq_fintype_card, hcard, hr, ← pow_add, ← two_mul]; push_cast; ring
  have ht : traceFrob W = W.frobeniusTrace := traceFrob_eq_frobeniusTrace W
  rcases hunits u with rfl | rfl
  · have hπr : π = r • (1 : Hom W.toAffine W.toAffine) := by
      have := hep
      rw [← hu] at this
      simpa using this
    have h := scalar_charpoly W r hπr
    rw [hcardr, ← ht] at h
    left
    have : r * (2 * r - traceFrob W) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left hr0
    linear_combination -this
  · have hπr : π = (-r) • (1 : Hom W.toAffine W.toAffine) := by
      have := hep
      rw [← hu] at this
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at this
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.1 this
    have h := scalar_charpoly W (-r) hπr
    rw [hcardr, ← ht] at h
    right
    have : r * (2 * r + traceFrob W) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left hr0
    linear_combination this
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Twist
section
section
namespace RamanujanPetersson.SS3
theorem exists_quadratic_twist {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = jShort a b ∧
      traceFrob (shortW x.1 x.2) = -traceFrob (shortW a b) := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro h0
    apply h2
    have : ((2 : ℕ) : F) = 0 := by
      rw [← h0]; exact ringChar.Nat.cast_ringChar
    simpa using this
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hF
  have hd0 : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  have hD : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 = d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hD' : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 ≠ 0 := by
    rw [hD]; exact mul_ne_zero (pow_ne_zero _ hd0) h
  refine ⟨(d ^ 2 * a, d ^ 3 * b), hD', ?_, ?_⟩
  · simp only [jShort]
    rw [hD]
    have e : 6912 * (d ^ 2 * a) ^ 3 = d ^ 6 * (6912 * a ^ 3) := by ring
    rw [e, mul_div_mul_left _ _ (pow_ne_zero _ hd0)]
  · have : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).IsElliptic := shortW_isElliptic h2 a b h
    have : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve F).IsElliptic :=
      shortW_isElliptic h2 _ _ hD'
    exact traceFrob_twist_short hF a b d hd
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Special
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS3
theorem traceFrob_ext_of_trace_zero (p : ℕ) [hp : Fact p.Prime] (A B : ZMod p)
    (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (htr : traceFrob (shortW A B) = 0)
    (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E] (m : ℕ)
    (hE : Module.finrank (ZMod p) E = 2 * m) :
    traceFrob (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)) =
      2 * (-(p : ℤ)) ^ m := by
  classical
  have : (shortW A B).IsElliptic := shortW_isElliptic h2 A B hAB
  set W : WeierstrassCurve.Affine (ZMod p) := (shortW A B).toAffine with hW
  have h1 : W.frobeniusTrace = 0 := by
    rw [hW, ← traceFrob_eq_frobeniusTrace]; exact htr
  have hq : (Nat.card (ZMod p) : ℤ) = p := by simp
  have key : ∀ k : ℕ, W.frobeniusPowTrace (2 * k) = 2 * (-(p : ℤ)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := WeierstrassCurve.frobeniusPowTrace_add_two W (2 * k)
      rw [h1, hq, zero_mul, zero_sub, ih] at this
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, this, pow_succ]
      ring
  have hfin := WeierstrassCurve.frobeniusPowTrace_finrank W E
  rw [hE, key] at hfin
  have e : (shortW A B).map (algebraMap (ZMod p) E) =
      shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B) := by
    ext <;> simp [shortW]
  have : (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)).IsElliptic := by
    rw [← e]; infer_instance
  rw [traceFrob_eq_frobeniusTrace, hfin, ← e]
  rfl
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.ExistTrace
section
section
open TauCeti TauCeti.Isogeny
namespace RamanujanPetersson.SS3
theorem fix_sign {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (s : ℤ)
    (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (ht : traceFrob (shortW x.1 x.2) = 2 * s ∨ traceFrob (shortW x.1 x.2) = -(2 * s)) :
    ∃ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧ jShort y.1 y.2 = jShort x.1 x.2 ∧
      traceFrob (shortW y.1 y.2) = 2 * s := by
  classical
  rcases ht with ht | ht
  · exact ⟨x, hx, rfl, ht⟩
  · obtain ⟨y, hy, hyj, hyt⟩ := exists_quadratic_twist h2 x.1 x.2 hx
    exact ⟨y, hy, hyj, by rw [hyt, ht]; ring⟩
theorem trace_zero_of_ss_prime_field (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (A B : ZMod p)
    (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (K : Type*) [Field K] [IsAlgClosed K] [CharP K p]
    [Algebra (ZMod p) K]
    (hj : jShort (algebraMap (ZMod p) K A) (algebraMap (ZMod p) K B) ∈
      RamanujanPetersson.supersingularJ p K) :
    traceFrob (shortW A B) = 0 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hdvd := dvd_trace_of_jShort_mem (F := ZMod p) p 1 (by simp) le_rfl hp2 A B hAB K hj
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h20))
  have : (shortW A B).IsElliptic := shortW_isElliptic h2 A B hAB
  have : ExpChar (ZMod p) p := ExpChar.prime hp.out
  have hss : (shortW A B).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have := (WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero p (shortW A B)
    (by simp) hp5).1 hss
  rw [traceFrob_eq_frobeniusTrace]; exact this
theorem exists_model_with_trace {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (n : ℕ)
    (hcard : Fintype.card F = p ^ n) (hn : Even n) (hn1 : 1 ≤ n) (s : ℤ)
    (hq : (Fintype.card F : ℤ) = s ^ 2) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p]
    (hj : jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = jShort a b ∧
      traceFrob (shortW x.1 x.2) = 2 * s := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff F p 3).1 h30))
  obtain ⟨m, hm⟩ := hn
  have hm0 : m ≠ 0 := by omega
  have hcard2 : Fintype.card F = p ^ (2 * m) := by rw [hcard, hm]; ring_nf
  have hsr : s = (p : ℤ) ^ m ∨ s = -((p : ℤ) ^ m) := by
    have : s ^ 2 = ((p : ℤ) ^ m) ^ 2 := by
      rw [← hq, hcard2]; push_cast; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have htr : ∀ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 →
      (traceFrob (shortW x.1 x.2) = 2 * (p : ℤ) ^ m ∨
        traceFrob (shortW x.1 x.2) = -(2 * (p : ℤ) ^ m)) →
      ∃ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧ jShort y.1 y.2 = jShort x.1 x.2 ∧
        traceFrob (shortW y.1 y.2) = 2 * s := by
    intro x hx ht
    apply fix_sign h2 s x hx
    rcases hsr with rfl | rfl
    · exact ht
    · rcases ht with ht | ht
      · right; rw [ht]; ring
      · left; rw [ht]; ring
  have n3p : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 3).1 h30))
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h20))
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hfin : Module.finrank (ZMod p) F = 2 * m := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hcard2, ZMod.card] at this
    exact (Nat.pow_right_injective hp.out.two_le this).symm
  have hpm : ∀ x : F × F, (traceFrob (shortW x.1 x.2) = 2 * (-(p : ℤ)) ^ m) →
      (traceFrob (shortW x.1 x.2) = 2 * (p : ℤ) ^ m ∨
        traceFrob (shortW x.1 x.2) = -(2 * (p : ℤ) ^ m)) := by
    intro x hx
    rcases Nat.even_or_odd m with he | ho
    · left; rw [hx, he.neg_pow]
    · right; rw [hx, ho.neg_pow]; ring
  have n27F : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have n4F : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  by_cases ha : a = 0
  · have hj0 : jShort (algebraMap (ZMod p) K 0) (algebraMap (ZMod p) K 1) ∈
        RamanujanPetersson.supersingularJ p K := by
      have : jShort (algebraMap (ZMod p) K 0) (algebraMap (ZMod p) K 1) =
          jShort (algebraMap F K a) (algebraMap F K b) := by simp [jShort, ha]
      rw [this]; exact hj
    have hAB : 4 * (0 : ZMod p) ^ 3 + 27 * 1 ^ 2 ≠ 0 := by
      simp only [ne_eq]; norm_num
      intro h0
      have : (27 : ZMod p) = 3 ^ 3 := by norm_num
      rw [this] at h0
      exact pow_ne_zero 3 n3p h0
    have htr0 := trace_zero_of_ss_prime_field p hp5 0 1 hAB K hj0
    have hext := traceFrob_ext_of_trace_zero p 0 1 hAB h2p htr0 F m hfin
    simp only [map_zero, map_one] at hext
    obtain ⟨y, hy, hyj, hyt⟩ := htr (0, 1) (by simpa using n27F) (hpm (0, 1) hext)
    exact ⟨y, hy, by rw [hyj]; simp [jShort, ha], hyt⟩
  by_cases hb : b = 0
  · have hj0 : jShort (algebraMap (ZMod p) K 1) (algebraMap (ZMod p) K 0) ∈
        RamanujanPetersson.supersingularJ p K := by
      have : jShort (algebraMap (ZMod p) K 1) (algebraMap (ZMod p) K 0) =
          jShort (algebraMap F K a) (algebraMap F K b) := by
        have hfa : algebraMap F K a ≠ 0 := by simpa using ha
        have h4K : (4 : K) ≠ 0 := by
          have := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).2 n4F
          rwa [map_ofNat (algebraMap F K) 4] at this
        rw [hb, map_zero, map_zero, map_one, jShort_b_zero h4K _ (by simp), jShort_b_zero h4K _ hfa]
      rw [this]; exact hj
    have hAB : 4 * (1 : ZMod p) ^ 3 + 27 * 0 ^ 2 ≠ 0 := by
      norm_num
      intro h0
      have : (4 : ZMod p) = 2 ^ 2 := by norm_num
      rw [this] at h0
      exact pow_ne_zero 2 h2p h0
    have htr0 := trace_zero_of_ss_prime_field p hp5 1 0 hAB K hj0
    have hext := traceFrob_ext_of_trace_zero p 1 0 hAB h2p htr0 F m hfin
    simp only [map_zero, map_one] at hext
    obtain ⟨y, hy, hyj, hyt⟩ := htr (1, 0) (by simpa using n4F) (hpm (1, 0) hext)
    refine ⟨y, hy, ?_, hyt⟩
    rw [hyj, hb, jShort_b_zero n4F _ one_ne_zero, jShort_b_zero n4F _ ha]
  · have hdvd := dvd_trace_of_jShort_mem p n hcard hn1 hp2 a b h K hj
    have hgen := trace_eq_pm_of_ss_generic p h2 h3 m hm0 hcard2 a b ha hb h hdvd
    obtain ⟨y, hy, hyj, hyt⟩ := htr (a, b) h hgen
    exact ⟨y, hy, hyj, hyt⟩
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Mass
section
section
namespace RamanujanPetersson.SS3
open Finset
theorem sum_inv_autCard_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p n : ℕ) [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (hcard : Fintype.card F = p ^ n)
    (hn : 1 ≤ n) (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2) (hpd : (p : ℤ) ∣ 2 * s)
    (h12 : 12 ∣ Fintype.card F - 1) (X : Finset (F × F))
    (hX1 : ∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 2 * s)
    (hX2 : ∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) :
    ∑ x ∈ X, 1 / (autCard x : ℚ) ≤ ((p : ℚ) - 1) / 24 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff F p 3).1 h30)
    omega
  let K := AlgebraicClosure F
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have h3K : (3 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h3
    rwa [map_ofNat f 3] at this
  have hnsK : ∀ x ∈ X, 4 * f x.1 ^ 3 + 27 * f x.2 ^ 2 ≠ 0 := by
    intro x hx
    have := (map_ne_zero_iff f hfi).2 (hX1 x hx).1
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  let φ : F × F → K := fun x => jShort (f x.1) (f x.2)
  let S : Finset K :=
    (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset).image RamanujanPetersson.legendreJ
  have hS : ∀ j, j ∈ S ↔ j ∈ RamanujanPetersson.supersingularJ p K := by
    intro j
    rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K]
    simp [S]
  have hsum := RamanujanPetersson.sum_inv_jAutIndex_supersingularJ p hp5 K S hS
  have hmem : ∀ x ∈ X, φ x ∈ S := by
    intro x hx
    rw [hS]
    refine jShort_mem_ssJSetHasse p n hcard hn hp2 x.1 x.2 (hX1 x hx).1 ?_ K
    rw [(hX1 x hx).2]; exact hpd
  have hinj : Set.InjOn φ X := by
    intro x hx y hy hxy
    have hj := (jShort_eq_iff h2K h3K _ _ _ _ (hnsK x hx) (hnsK y hy)).1 hxy
    have hj' : x.1 ^ 3 * y.2 ^ 2 = y.1 ^ 3 * x.2 ^ 2 := by
      apply hfi
      simpa using hj
    obtain ⟨μ, hμ⟩ := exists_scaleAB_of_same_j h2 s hq x y (hX1 x hx).1 (hX1 y hy).1
      (hX1 x hx).2 (hX1 y hy).2 hj'
    exact hX2 x hx y hy μ hμ
  have hterm : ∀ x ∈ X,
      1 / (autCard x : ℚ) ≤ 1 / 2 * ((RamanujanPetersson.jAutIndex (φ x) : ℚ))⁻¹ := by
    intro x hx
    obtain ⟨a, b⟩ := x
    have hns := (hX1 (a, b) hx).1
    have hnK := hnsK (a, b) hx
    have hge := autCard_ge h12 (a, b)
    have hw : 2 * RamanujanPetersson.jAutIndex (φ (a, b)) =
        (if (a, b).1 = 0 then 6 else if (a, b).2 = 0 then 4 else 2) := by
      simp only [RamanujanPetersson.jAutIndex, φ]
      have n2 : (1728 : K) ≠ 0 := by
        have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
        rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2K) (pow_ne_zero _ h3K)
      by_cases ha : a = 0
      · have : jShort (f a) (f b) = 0 := (jShort_eq_zero_iff h2K h3K _ _ hnK).2 (by simp [ha])
        simp only [this]; simp [ha]
      · have hna : jShort (f a) (f b) ≠ 0 := fun h0 =>
          ha (hfi (by simpa using (jShort_eq_zero_iff h2K h3K _ _ hnK).1 h0))
        by_cases hb : b = 0
        · have : jShort (f a) (f b) = 1728 := (jShort_eq_1728_iff h2K h3K _ _ hnK).2 (by simp [hb])
          simp only [this]; simp [ha, hb, n2]
        · have hnb : jShort (f a) (f b) ≠ 1728 := fun h0 =>
            hb (hfi (by simpa using (jShort_eq_1728_iff h2K h3K _ _ hnK).1 h0))
          simp [hna, hnb, ha, hb]
    have hpos : (0 : ℚ) < 2 * RamanujanPetersson.jAutIndex (φ (a, b)) := by
      have := RamanujanPetersson.jAutIndex_pos (φ (a, b)); positivity
    have hle : ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) ≤ (autCard (a, b) : ℚ) := by
      rw [hw]; exact_mod_cast hge
    have : 1 / (autCard (a, b) : ℚ) ≤ 1 / ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hpos) hle
    calc 1 / (autCard (a, b) : ℚ)
        ≤ 1 / ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) := this
      _ = 1 / 2 * ((RamanujanPetersson.jAutIndex (φ (a, b)) : ℚ))⁻¹ := by push_cast; field_simp
  calc ∑ x ∈ X, 1 / (autCard x : ℚ)
      ≤ ∑ x ∈ X, 1 / 2 * ((RamanujanPetersson.jAutIndex (φ x) : ℚ))⁻¹ := Finset.sum_le_sum hterm
    _ = 1 / 2 * ∑ j ∈ X.image φ, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / 2 * ∑ j ∈ S, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
        intro j hj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
        exact hmem x hx
    _ = ((p : ℚ) - 1) / 24 := by rw [hsum]; ring
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Mass
section
section
namespace RamanujanPetersson
open Finset SS3
theorem two_mul_jAutIndex_eq {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (f : F →+* K) (h2K : (2 : K) ≠ 0) (h3K : (3 : K) ≠ 0) (a b : F)
    (hnK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0) :
    2 * RamanujanPetersson.jAutIndex (jShort (f a) (f b)) =
      (if a = 0 then 6 else if b = 0 then 4 else 2) := by
  have hfi : Function.Injective f := f.injective
  have n2 : (1728 : K) ≠ 0 := by
    have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2K) (pow_ne_zero _ h3K)
  simp only [RamanujanPetersson.jAutIndex]
  by_cases ha : a = 0
  · have : jShort (f a) (f b) = 0 := (jShort_eq_zero_iff h2K h3K _ _ hnK).2 (by simp [ha])
    simp only [this]; simp [ha]
  · have hna : jShort (f a) (f b) ≠ 0 := fun h0 =>
      ha (hfi (by simpa using (jShort_eq_zero_iff h2K h3K _ _ hnK).1 h0))
    by_cases hb : b = 0
    · have : jShort (f a) (f b) = 1728 := (jShort_eq_1728_iff h2K h3K _ _ hnK).2 (by simp [hb])
      simp only [this]; simp [ha, hb, n2]
    · have hnb : jShort (f a) (f b) ≠ 1728 := fun h0 =>
        hb (hfi (by simpa using (jShort_eq_1728_iff h2K h3K _ _ hnK).1 h0))
      simp [hna, hnb, ha, hb]
theorem traceCount_ge_of_sq_eq_four_mul (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 = 4 * (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p 0 ≤ (traceCount (GaloisField p n) t : ℚ) := by
  classical
  have hp : (p : ℕ).Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  obtain ⟨s, rfl⟩ : (2 : ℤ) ∣ t := by
    have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p : ℤ) ^ n, by rw [ht]; ring⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  have hs : s ^ 2 = (p : ℤ) ^ n := by nlinarith
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  have hq : (Fintype.card (GaloisField p n) : ℤ) = s ^ 2 := by rw [hcard, hs]; push_cast; rfl
  have hn_even : Even n := by
    have h1 : s.natAbs ^ 2 = p ^ n := by
      have := congrArg Int.natAbs hs
      simpa [Int.natAbs_pow] using this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (show s.natAbs ∣ p ^ n from
      h1 ▸ Dvd.intro_left _ (pow_two _).symm)
    rw [hk, ← pow_mul] at h1
    have := Nat.pow_right_injective hp.two_le h1
    exact ⟨k, by omega⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h20))
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h30))
  set F := GaloisField p n with hF
  let K := AlgebraicClosure F
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have h3K : (3 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h3
    rwa [map_ofNat f 3] at this
  let S : Finset K :=
    (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset).image RamanujanPetersson.legendreJ
  have hS : ∀ j, j ∈ S ↔ j ∈ RamanujanPetersson.supersingularJ p K := by
    intro j
    rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K]
    simp [S]
  have hsum := RamanujanPetersson.sum_inv_jAutIndex_supersingularJ p hp5 K S hS
  have key : ∀ j ∈ S, ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW x.1 x.2) = 2 * s ∧ jShort (f x.1) (f x.2) = j := by
    intro j hj
    have hjss := (hS j).1 hj
    obtain ⟨j0, rfl⟩ := ssJ_mem_range p hp5 n hcard hn_even K j hjss
    obtain ⟨⟨a, b⟩, hab, hj0⟩ := exists_model_of_j h2 h3 j0
    simp only at hab hj0
    have hjab : jShort (f a) (f b) = f j0 := by rw [← hj0, jShort_map]
    obtain ⟨x, hx, hxj, hxt⟩ := exists_model_with_trace p hp5 n hcard hn_even hn s hq a b hab K
      (hjab ▸ hjss)
    exact ⟨x, hx, hxt, by rw [← jShort_map, hxj, hj0]⟩
  choose! xj hxj1 hxj2 hxj3 using key
  let O : K → Finset (F × F) := fun j => Finset.univ.image (fun u : Fˣ => scaleAB u (xj j))
  let Sset : Finset (F × F) := Finset.univ.filter
    (fun x => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 2 * s)
  have hcnt : traceCount F (2 * s) = Sset.card := rfl
  have hsub : ∀ j ∈ S, O j ⊆ Sset := by
    intro j hj y hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(nonsing_scale u _).2 (hxj1 j hj),
      (traceFrob_scale h2 u _ (hxj1 j hj)).trans (hxj2 j hj)⟩
  have hjinv : ∀ j ∈ S, ∀ y ∈ O j, jShort (f y.1) (f y.2) = j := by
    intro j hj y hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [scaleAB, map_mul, map_pow]
    rw [jShort_scale _ _ _ (by simp), hxj3 j hj]
  have hdisj : (S : Set K).PairwiseDisjoint O := by
    intro j hj j' hj' hne
    refine Finset.disjoint_left.2 fun y hy hy' => hne ?_
    rw [← hjinv j hj y hy, ← hjinv j' hj' y hy']
  have hO : ∀ j ∈ S, ((O j).card : ℚ) * (autCard (xj j) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    intro j hj
    have := orbit_card_mul_autCard (xj j)
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have : (((O j).card * autCard (xj j) : ℕ) : ℚ) = ((Fintype.card F - 1 : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast [h1] at this
    exact this
  have haut : ∀ j ∈ S, (autCard (xj j) : ℚ) ≤ 2 * (RamanujanPetersson.jAutIndex j : ℚ) := by
    intro j hj
    have hns := hxj1 j hj
    have hnK : 4 * f (xj j).1 ^ 3 + 27 * f (xj j).2 ^ 2 ≠ 0 := by
      have := (map_ne_zero_iff f hfi).2 hns
      rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
    have hw := two_mul_jAutIndex_eq f h2K h3K (xj j).1 (xj j).2 hnK
    rw [hxj3 j hj] at hw
    have hle := autCard_le (xj j) (by
      by_contra hcon
      push Not at hcon
      apply hns
      rw [hcon.1, hcon.2]; ring)
    have : autCard (xj j) ≤ 2 * RamanujanPetersson.jAutIndex j := by rw [hw]; exact hle
    exact_mod_cast this
  have hOge : ∀ j ∈ S, ((Fintype.card F : ℚ) - 1) / 2 * ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ ≤
      ((O j).card : ℚ) := by
    intro j hj
    have hw : (0 : ℚ) < RamanujanPetersson.jAutIndex j := by
      exact_mod_cast RamanujanPetersson.jAutIndex_pos j
    have h := hO j hj
    have hcn : (0 : ℚ) ≤ ((O j).card : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_left (haut j hj) hcn
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < 2), inv_eq_one_div,
      mul_one_div, div_le_iff₀ hw]
    nlinarith
  have hSset : (∑ j ∈ S, (O j).card) ≤ Sset.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 hsub)
  have hHP : hurwitzP p 0 = ((p : ℚ) - 1) / 12 := by
    simp [hurwitzP, hurwitz]; ring
  rw [hcnt, hHP]
  have hqcast : (Fintype.card F : ℚ) = (p : ℚ) ^ n := by rw [hcard]; push_cast; rfl
  calc ((p : ℚ) ^ n - 1) / 2 * (((p : ℚ) - 1) / 12)
      = ((Fintype.card F : ℚ) - 1) / 2 * ∑ j ∈ S, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [hsum, hqcast]
    _ = ∑ j ∈ S, ((Fintype.card F : ℚ) - 1) / 2 * ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ S, ((O j).card : ℚ) := Finset.sum_le_sum hOge
    _ = ((∑ j ∈ S, (O j).card : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ (Sset.card : ℚ) := by exact_mod_cast hSset
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.BaseChange
section
section
namespace RamanujanPetersson
theorem traceFrob_baseChange_of_traceFrob_eq_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h0 : traceFrob (shortW a b) = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    traceFrob (shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b)) =
      if Odd n then 0 else 2 * (-(p : ℤ)) ^ (n / 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have := shortW_isElliptic h2 a b hab
  set W := shortW a b with hW
  have ht1 : W.frobeniusPowTrace 1 = 0 := by
    rw [WeierstrassCurve.frobeniusPowTrace_one, ← traceFrob_eq_frobeniusTrace]; exact h0
  have hrec : ∀ k, W.frobeniusPowTrace (k + 2) = -(p : ℤ) * W.frobeniusPowTrace k := by
    intro k
    rw [WeierstrassCurve.frobeniusPowTrace_add_two, ← traceFrob_eq_frobeniusTrace, h0]
    simp [ZMod.card]
  have hmain : ∀ j, W.frobeniusPowTrace (2 * j + 1) = 0 ∧
      W.frobeniusPowTrace (2 * j) = 2 * (-(p : ℤ)) ^ j := by
    intro j
    induction j with
    | zero => simp [ht1]
    | succ j ih =>
      refine ⟨?_, ?_⟩
      · rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, hrec, ih.1]; simp
      · rw [show 2 * (j + 1) = (2 * j) + 2 by ring, hrec, ih.2]; ring
  have hfr := WeierstrassCurve.frobeniusPowTrace_finrank W (GaloisField p n)
  rw [GaloisField.finrank p (by omega)] at hfr
  have h2E : (2 : GaloisField p n) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap (ZMod p) (GaloisField p n)).injective
    rw [map_ofNat, map_zero]; exact h
  have := shortW_isElliptic h2E (algebraMap (ZMod p) (GaloisField p n) a)
    (algebraMap (ZMod p) (GaloisField p n) b) (by
      intro h
      apply hab
      apply (algebraMap (ZMod p) (GaloisField p n)).injective
      rw [map_zero, map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat]
      exact h)
  have : traceFrob (shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b)) = W.frobeniusPowTrace n := by
    rw [hfr, traceFrob_eq_frobeniusTrace]
    have hc : shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b) = WeierstrassCurve.Affine.baseChange W
          (GaloisField p n) := by
      simp only [hW]
      ext <;> simp [shortW, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    simp only [hc]
  rw [this]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [ite_eq_right (by simp), (hmain j).2]
    congr 2; omega
  · rw [ite_eq_left ⟨j, rfl⟩, (hmain j).1]
end RamanujanPetersson
end
end
