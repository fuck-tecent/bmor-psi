import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TupleFrequencyCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Mathlib.Data.List.Forall2
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSamples

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SampledTupleAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

theorem prime_character_isPrimitive (p : ℕ) (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) : χ.IsPrimitive := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rcases (Nat.dvd_prime hp).mp χ.conductor_dvd_level with h | h
  · exact False.elim (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
  · exact h

noncomputable def sampledTupleAmplitude {I : Type*} [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (x : I → P) : ℂ :=
  let : ∀ i, NeZero (x i : ℕ) := fun i => ⟨(hP _ (x i).property).ne_zero⟩
  ∑ v ∈ tupleFrequencies (fun i => (x i : ℕ)) N,
    (Real.sqrt (X / (∏ i, (x i : ℕ))) : ℂ) *
      𝓕 ψ ((v : ℝ) * X / (∏ i, (x i : ℕ))) *
      tupleGraphPhase (fun i => (x i : ℕ)) (fun i => χ i (x i)) (fun i => t (x i)) v

theorem sampledTupleAmplitude_eq {I : Type*} [Fintype I] [Nonempty I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (hχ : ∀ i p, p ∈ P → χ i p ≠ 1) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X) (N : ℕ)
    (hsupp : ∀ u : ℝ, H < |u| → 𝓕 ψ u = 0)
    (x : I → P) (hx : Function.Injective x)
    (hcut : H * (∏ i, (x i : ℕ)) ≤ N * X) :
    characterTupleSum (fun i => (x i : ℕ)) χ t ψ X / (Real.sqrt X : ℂ) =
      sampledTupleAmplitude P hP χ t ψ X N x := by
  let : ∀ i, NeZero (x i : ℕ) := fun i => ⟨(hP _ (x i).property).ne_zero⟩
  let : NeZero (∏ i, (x i : ℕ)) := ⟨Finset.prod_ne_zero_iff.mpr
    (fun i _ => (hP _ (x i).property).ne_zero)⟩
  have hc : Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) := by
    intro i j hij
    apply (hP _ (x i).property).coprime_iff_not_dvd.mpr
    intro hd
    have he : (x i : ℕ) = (x j : ℕ) :=
      ((Nat.dvd_prime (hP _ (x j).property)).mp hd).resolve_left (hP _ (x i).property).ne_one
    exact hij (hx (Subtype.ext he))
  exact tuple_character_poisson_finite (fun i => (x i : ℕ))
    (fun i => (hP _ (x i).property).two_le) hc (fun i => χ i (x i))
    (fun i => prime_character_isPrimitive _ (hP _ (x i).property) _ (hχ i _ (x i).property))
    (fun i => t (x i)) ψ X H hX N hcut hsupp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCellGap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem spectatorStepGap_sub_one (BD Bz z r m : ℝ) :
    spectatorStepGap (BD - 1) Bz z r m = spectatorStepGap BD Bz z r m - r * m := by
  unfold spectatorStepGap
  ring


theorem moving_cell_diagonal_gap (BD Bz z r m J tail w b cb small cg ec es : ℝ)
    (hr : 0 ≤ r)
    (hbalance : r * w = r * (J + tail) - spectatorStepGap BD Bz z r m)
    (hupper : 4 * b ≤ w + ec)
    (hlower : r * (J + tail) - es * r ≤ small + r * (cb - 1))
    (hcost : 2 * cg + 1 + (ec + es) * r ≤ r * m) :
    2 * cg + 1 + (r * 4) * b - (small + r * (cb - 1)) ≤
      -spectatorStepGap (BD - 1) Bz z r m := by
  rw [spectatorStepGap_sub_one]
  have hu := mul_le_mul_of_nonneg_left hupper hr
  nlinarith only [hu, hlower, hbalance, hcost]

theorem eventual_moving_cell_error_budget (k : ℕ) (hk : 2 ≤ k) (ec es : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ cg : ℝ, cg ≤ (91 / 100 : ℝ) * L →
      2 * cg + 1 + (ec + es) * (2 ^ n : ℕ) ≤
        (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1 (ec + es))] with L hL n cg hcg
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : ec + es ≤ L := (le_max_right _ _).trans hL
  have hr : (1 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hkR 4
    norm_num at h
    exact h
  have hm := spectatorBulkCount_lower k L
  have hm4 : 4 * L ≤ (spectatorBulkCount k L : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hk4 (by linarith : 0 ≤ L)]
  have he := mul_le_mul_of_nonneg_right hLe (by linarith : (0 : ℝ) ≤ (2 ^ n : ℕ))
  have hrl : L ≤ (2 ^ n : ℕ) * L := le_mul_of_one_le_left (by linarith) hr
  have ht := mul_le_mul_of_nonneg_left hm4 (by linarith : (0 : ℝ) ≤ (2 ^ n : ℕ))
  nlinarith


theorem moving_linear_cell_error_budget (k n : ℕ) (C L cg ec es : ℝ)
    (hC : 0 ≤ C) (hk : 4 * C + 16 ≤ (k : ℝ) ^ 4) (hL : 1 ≤ L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L) (he : ec + es ≤ C * L) :
    2 * cg + 1 + (ec + es) * (2 ^ n : ℕ) ≤
      (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ) := by
  have hr : (1 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_lower k L
  have hkL := mul_le_mul_of_nonneg_right hk hL0
  have hCL := mul_nonneg hC hL0
  have hml : (C + 4) * L ≤ (spectatorBulkCount k L : ℝ) := by
    nlinarith only [hm, hkL, hCL, hL]
  have hem := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ (2 ^ n : ℕ))
  have hrL : L ≤ (2 ^ n : ℕ) * L := le_mul_of_one_le_left hL0 hr
  have htotal := mul_le_mul_of_nonneg_left hml
    (by linarith : (0 : ℝ) ≤ (2 ^ n : ℕ))
  nlinarith only [hcg, hL, hem, hrL, htotal]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationTargets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def movingCompensationTargets (J : ℝ) : List ℝ → List ℝ
  | [] => []
  | d :: ds =>
    let rest := movingCompensationTargets J ds
    (J + rest.sum - d) :: rest

noncomputable def movingCompensationTargetError : List ℝ → ℝ
  | [] => 0
  | d :: ds => 2 * movingCompensationTargetError ds + d

@[simp] theorem movingCompensationTargets_length (J : ℝ) (ds : List ℝ) :
    (movingCompensationTargets J ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [movingCompensationTargets, List.length_cons, ih]

theorem movingCompensationTargets_sum (J : ℝ) (ds : List ℝ) :
    J + (movingCompensationTargets J ds).sum =
      (2 : ℝ) ^ ds.length * J - movingCompensationTargetError ds := by
  induction ds with
  | nil => simp only [movingCompensationTargets, List.sum_nil, List.length_nil,
      pow_zero, one_mul, movingCompensationTargetError, sub_zero, add_zero]
  | cons d ds ih =>
    simp only [movingCompensationTargets, List.sum_cons, List.length_cons,
      movingCompensationTargetError, pow_succ]
    linarith

theorem movingCompensationTargets_first (J d : ℝ) (ds : List ℝ) :
    movingCompensationTargets J (d :: ds) =
      ((2 : ℝ) ^ ds.length * J - movingCompensationTargetError ds - d) ::
        movingCompensationTargets J ds := by
  simp only [movingCompensationTargets, movingCompensationTargets_sum]

theorem movingCompensationTargetError_bounds (B : ℝ) (ds : List ℝ)
    (h : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ B) :
    0 ≤ movingCompensationTargetError ds ∧
      movingCompensationTargetError ds ≤ ((2 : ℝ) ^ ds.length - 1) * B := by
  induction ds with
  | nil => simp only [movingCompensationTargetError, List.length_nil, pow_zero,
      sub_self, zero_mul, le_refl, and_self]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))
    simp only [movingCompensationTargetError, List.length_cons, pow_succ]
    constructor <;> linarith

theorem movingCompensationTargets_first_error (J d B : ℝ) (ds : List ℝ)
    (h : ∀ e ∈ d :: ds, 0 ≤ e ∧ e ≤ B) :
    |(J + (movingCompensationTargets J ds).sum - d) - (2 : ℝ) ^ ds.length * J| ≤
      (2 : ℝ) ^ ds.length * B := by
  have hd := h d (by simp)
  have ht := movingCompensationTargetError_bounds B ds
    (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))
  have hs := movingCompensationTargets_sum J ds
  rw [abs_of_nonpos (by linarith :
    J + (movingCompensationTargets J ds).sum - d - 2 ^ ds.length * J ≤ 0)]
  linarith

theorem movingCompensationTargets_balance (J gap r : ℝ) (hr : r ≠ 0) (ds : List ℝ) :
    r * (J + (movingCompensationTargets J ds).sum - gap / r) =
      r * (J + (movingCompensationTargets J ds).sum) - gap := by
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRoundedCellSums.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def movingSmallCellCenters (top compensation : List ℝ) : List ℝ :=
  top ++ compensation.flatMap (List.replicate 4)

theorem movingSmallCellCenters_length (top compensation : List ℝ) :
    (movingSmallCellCenters top compensation).length = top.length + 4 * compensation.length := by
  induction compensation with
  | nil => simp [movingSmallCellCenters]
  | cons c cs ih =>
    simp only [movingSmallCellCenters, List.flatMap_cons, List.length_append,
      List.length_replicate, List.length_cons] at *
    omega

theorem movingSmallCellCenters_sum (top compensation : List ℝ) :
    (movingSmallCellCenters top compensation).sum = top.sum + 4 * compensation.sum := by
  induction compensation with
  | nil => simp [movingSmallCellCenters]
  | cons c cs ih =>
    simp only [movingSmallCellCenters, List.flatMap_cons, List.sum_append,
      List.sum_replicate, List.sum_cons, nsmul_eq_mul] at *
    norm_num at *
    linarith

theorem movingCompensationCenters_error (E : ℝ) (centers targets : List ℝ)
    (h : List.Forall₂ (fun c w => |4 * c - w| ≤ 4 * E) centers targets) :
    |4 * centers.sum - targets.sum| ≤ 4 * E * centers.length := by
  induction h with
  | nil => simp
  | @cons c w cs ws hcw hrest ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |4 * (c + cs.sum) - (w + ws.sum)| =
          |(4 * c - w) + (4 * cs.sum - ws.sum)| := by congr 1; ring
      _ ≤ |4 * c - w| + |4 * cs.sum - ws.sum| := abs_add_le _ _
      _ ≤ 4 * E * ((cs.length : ℝ) + 1) := by linarith


theorem movingSmallCellCenters_lower (J cb E et : ℝ)
    (top centers targets : List ℝ)
    (htop : J - et ≤ top.sum + cb)
    (hcomp : List.Forall₂ (fun c w => |4 * c - w| ≤ 4 * E) centers targets) :
    J + targets.sum - (et + 4 * E * centers.length +
      (top.length + 4 * centers.length : ℕ) + 1) ≤
      ((movingSmallCellCenters top centers).map (fun c => c - 1)).sum + (cb - 1) := by
  have hc := (abs_le.mp (movingCompensationCenters_error E centers targets hcomp)).1
  have hmap (l : List ℝ) : (l.map (fun c => c - 1)).sum = l.sum - l.length := by
    induction l with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]; ring
  rw [hmap, movingSmallCellCenters_sum, movingSmallCellCenters_length]
  linarith

theorem movingSmallCellCenters_lower_of_le (J cb : ℝ)
    (top centers targets : List ℝ)
    (htop : J ≤ top.sum + cb)
    (hcomp : List.Forall₂ (fun c w => w ≤ 4 * c) centers targets) :
    J + targets.sum - ((top.length + 4 * centers.length : ℕ) + 1) ≤
      ((movingSmallCellCenters top centers).map (fun c => c - 1)).sum + (cb - 1) := by
  have hs : targets.sum ≤ 4 * centers.sum := by
    induction hcomp with
    | nil => simp
    | cons hcw hrest ih => simp only [List.sum_cons]; linarith
  have hmap (l : List ℝ) : (l.map (fun c => c - 1)).sum = l.sum - l.length := by
    induction l with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]; ring
  rw [hmap, movingSmallCellCenters_sum, movingSmallCellCenters_length]
  linarith


theorem moving_rounded_cell_diagonal_gap (k n : ℕ)
    (BD Bz C L J cb w b cg : ℝ) (top centers targets : List ℝ)
    (D : Finset ℤ)
    (hC : 0 ≤ C) (hk : 16 * C + 20 ≤ (k : ℝ) ^ 4)
    (hL : (top.length + 4 * centers.length : ℕ) + 9 ≤ L)
    (hD : (D.card : ℝ) ≤ C * L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L)
    (htop : J ≤ top.sum + cb)
    (hcomp : List.Forall₂ (fun c t => t ≤ 4 * c) centers targets)
    (hupper : 4 * b ≤ w + 4 * (D.card + 2))
    (hbalance : (2 ^ n : ℕ) * w = (2 ^ n : ℕ) * (J + targets.sum) -
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L)) :
    2 * cg + 1 + ((2 ^ n : ℕ) * 4) * b -
        ((2 ^ n : ℕ) * ((movingSmallCellCenters top centers).map (fun c => c - 1)).sum +
          (2 ^ n : ℕ) * (cb - 1)) ≤
      -spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
        (spectatorBulkCount k L) := by
  have hL1 : 1 ≤ L := by have h := Nat.cast_nonneg (α := ℝ) (top.length + 4 * centers.length); linarith
  have hr : (0 : ℝ) ≤ (2 ^ n : ℕ) := Nat.cast_nonneg _
  apply moving_cell_diagonal_gap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
    (spectatorBulkCount k L) J targets.sum w b cb
    ((2 ^ n : ℕ) * ((movingSmallCellCenters top centers).map (fun c => c - 1)).sum)
    cg (4 * (D.card + 2)) ((top.length + 4 * centers.length : ℕ) + 1)
    hr hbalance hupper
  · have h := mul_le_mul_of_nonneg_left
      (movingSmallCellCenters_lower_of_le J cb top centers targets htop hcomp) hr
    nlinarith only [h]
  · apply moving_linear_cell_error_budget k n (4 * C + 1) L cg
      (4 * (D.card + 2)) ((top.length + 4 * centers.length : ℕ) + 1)
      (by linarith) (by linarith) hL1 hcg
    nlinarith only [hL, hD]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCellChoice.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem integer_cell_center_avoiding (D : Finset ℤ) (T : ℝ) :
    ∃ c : ℤ, c ∉ D ∧ T ≤ (c : ℝ) ∧ (c : ℝ) ≤ T + D.card + 1 := by
  let a : ℤ := ⌈T⌉
  let S := (Finset.range (D.card + 1)).image (fun j : ℕ => a + (j : ℤ))
  have hcard : S.card = D.card + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro i j hij
      exact_mod_cast (add_left_cancel hij : (i : ℤ) = (j : ℤ))
  have hex : ∃ c ∈ S, c ∉ D := by
    by_contra! h
    have hsub : S ⊆ D := h
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc, hnot⟩ := hex
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  have hjR : (j : ℝ) ≤ D.card := by
    exact_mod_cast (show j ≤ D.card from Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨a + j, hnot, ?_, ?_⟩
  · push_cast
    exact (Int.le_ceil T).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  · push_cast
    have ha : (a : ℝ) < T + 1 := Int.ceil_lt_add_one T
    linarith

theorem nat_cell_center_avoiding (D : Finset ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ c : ℕ, c ∉ D ∧ T ≤ (c : ℝ) ∧ (c : ℝ) ≤ T + D.card + 1 := by
  let a := ⌈T⌉₊
  let S := (Finset.range (D.card + 1)).image (fun j => a + j)
  have hcard : S.card = D.card + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · exact fun _ _ hij => Nat.add_left_cancel hij
  have hex : ∃ c ∈ S, c ∉ D := by
    by_contra! h
    have hc := Finset.card_le_card (show S ⊆ D from h)
    omega
  obtain ⟨c, hc, hnot⟩ := hex
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  have hjR : (j : ℝ) ≤ D.card := by
    exact_mod_cast (show j ≤ D.card from Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨a + j, hnot, ?_, ?_⟩
  · push_cast
    exact (Nat.le_ceil T).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  · push_cast
    have ha : (a : ℝ) < T + 1 := Nat.ceil_lt_add_one hT
    linarith

theorem compensation_cell_center_avoiding (D : Finset ℤ) (w : ℝ) :
    ∃ c : ℤ, c ∉ D ∧ w ≤ 4 * (c : ℝ) ∧
      4 * ((c : ℝ) + 1) ≤ w + 4 * (D.card + 2) := by
  obtain ⟨c, hc, hlo, hhi⟩ := integer_cell_center_avoiding D (w / 4)
  refine ⟨c, hc, ?_, ?_⟩ <;> linarith


theorem protected_cell_center_avoiding (D : Finset ℤ) (J cb : ℝ) :
    ∃ c : ℤ, c ∉ D ∧ J ≤ 6 * (c : ℝ) + cb ∧
      6 * ((c : ℝ) + 1) + cb ≤ J + 6 * (D.card + 2) := by
  obtain ⟨c, hc, hlo, hhi⟩ := integer_cell_center_avoiding D ((J - cb) / 6)
  refine ⟨c, hc, ?_, ?_⟩ <;> linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem movingCompensationTargets_mem_bounds (J B : ℝ) (ds : List ℝ)
    (hJ : 0 ≤ J) (hB : 0 ≤ B) (hd : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ B) :
    ∀ w ∈ movingCompensationTargets J ds,
      J - 2 ^ ds.length * B ≤ w ∧ w ≤ 2 ^ ds.length * J := by
  induction ds with
  | nil => simp [movingCompensationTargets]
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have hds : ∀ e ∈ ds, 0 ≤ e ∧ e ≤ B := fun e he => hd e (by simp [he])
    have herror := movingCompensationTargetError_bounds B ds hds
    have hsum := movingCompensationTargets_sum J ds
    have hp : (1 : ℝ) ≤ 2 ^ ds.length := one_le_pow₀ (by norm_num)
    have hpJ := mul_le_mul_of_nonneg_right hp hJ
    have hpB : 0 ≤ (2 : ℝ) ^ ds.length * B := by positivity
    have hpJ0 : 0 ≤ (2 : ℝ) ^ ds.length * J := by positivity
    intro w hw
    simp only [movingCompensationTargets, List.mem_cons] at hw
    simp only [List.length_cons, pow_succ]
    rcases hw with rfl | hw
    · constructor <;> nlinarith only [hsum, herror.1, herror.2, hd0.1, hd0.2, hpJ, hpB, hpJ0]
    · obtain ⟨hl, hu⟩ := ih hds w hw
      constructor <;> nlinarith only [hl, hu, hpB, hpJ0]

theorem eventual_moving_compensation_range (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ (J : ℝ) (ds : List ℝ), ds.length ≤ k →
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) →
      (∀ d ∈ ds, 0 ≤ d ∧ d ≤ B * L) →
      ∀ w ∈ movingCompensationTargets J ds,
        Real.exp ((1 / 100 : ℝ) * L) ≤ w / 4 ∧
        w / 4 ≤ Real.exp ((105 / 10000 : ℝ) * L) := by
  let C := (2 : ℝ) ^ k * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht : Tendsto (fun L : ℝ => Real.exp ((5 / 10000 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [arithmetic_exponent_absorption 0 (1 / 100) 0 C 8 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ht.eventually (eventually_ge_atTop (8 * (2 : ℝ) ^ k)),
    eventually_ge_atTop (0 : ℝ)] with L hgap hratio hL
  intro J ds hlen hJlo hJhi hd w hw
  have hJ : 0 ≤ J := (by positivity : 0 ≤ 16 * Real.exp ((1 / 100 : ℝ) * L)).trans hJlo
  have hpow : (2 : ℝ) ^ ds.length ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hlen
  have hpowB := mul_le_mul_of_nonneg_right hpow (mul_nonneg hB hL)
  have hpowJ := mul_le_mul_of_nonneg_right hpow hJ
  obtain ⟨hl, hu⟩ := movingCompensationTargets_mem_bounds J (B * L) ds hJ (mul_nonneg hB hL) hd w hw
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hgap
  have hCL : 0 ≤ C * L := mul_nonneg hC hL
  have hcost : (2 : ℝ) ^ k * (B * L) ≤ 8 * Real.exp ((1 / 100 : ℝ) * L) := by
    dsimp only [C] at hgap hCL
    nlinarith only [hgap, hCL]
  constructor
  · nlinarith only [hl, hpowB, hcost, hJlo, Real.exp_nonneg ((1 / 100 : ℝ) * L)]
  · have hscale := mul_le_mul_of_nonneg_right hratio
      (Real.exp_nonneg ((1 / 100 : ℝ) * L))
    have heq : Real.exp ((5 / 10000 : ℝ) * L) * Real.exp ((1 / 100 : ℝ) * L) =
        Real.exp ((105 / 10000 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
    rw [heq] at hscale
    have hJbound := mul_le_mul_of_nonneg_left hJhi (by positivity : 0 ≤ (2 : ℝ) ^ k)
    nlinarith only [hu, hpowJ, hscale, hJbound]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationGapList.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

noncomputable def movingCompensationGaps (k : ℕ) (BD Bz L : ℝ) : List ℝ :=
  List.ofFn (fun i : Fin k =>
    spectatorStepGap BD Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L) /
      (2 : ℝ) ^ (i : ℕ))

noncomputable def movingCompensationGapRate (k : ℕ) (BD Bz : ℝ) : ℝ :=
  (BD + Bz * Real.log ((k : ℝ) ^ 4) + (2 / 5 : ℝ) * k * Real.log 2) * (k : ℝ) ^ 4

@[simp] theorem movingCompensationGaps_length (k : ℕ) (BD Bz L : ℝ) :
    (movingCompensationGaps k BD Bz L).length = k := by simp [movingCompensationGaps]

theorem movingCompensationGapRate_nonneg (k : ℕ) (hk : 0 < k)
    (BD Bz : ℝ) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    0 ≤ movingCompensationGapRate k BD Bz := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hzlog := Real.log_nonneg hz
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold movingCompensationGapRate
  positivity

theorem movingCompensationGaps_bounds (k : ℕ) (hk : 0 < k)
    (BD Bz L : ℝ) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) (hL : 0 ≤ L) :
    ∀ d ∈ movingCompensationGaps k BD Bz L,
      0 ≤ d ∧ d ≤ movingCompensationGapRate k BD Bz * L := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  have hr : (0 : ℝ) < 2 ^ (i : ℕ) := by positivity
  have heq : spectatorStepGap BD Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ (i : ℕ))
      (spectatorBulkCount k L) / (2 : ℝ) ^ (i : ℕ) =
      (BD + Bz * Real.log ((k : ℝ) ^ 4) +
        (2 / 5 : ℝ) * (i : ℕ) * Real.log 2) * (spectatorBulkCount k L : ℝ) := by
    unfold spectatorStepGap
    simp only [Real.log_pow]
    field_simp [hr.ne']
  rw [heq]
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  have hzlog := Real.log_nonneg hz
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hi : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.isLt.le
  have hc : 0 ≤ BD + Bz * Real.log ((k : ℝ) ^ 4) + (2 / 5 : ℝ) * (i : ℕ) * Real.log 2 := by positivity
  have hc' : BD + Bz * Real.log ((k : ℝ) ^ 4) + (2 / 5 : ℝ) * (i : ℕ) * Real.log 2 ≤
      BD + Bz * Real.log ((k : ℝ) ^ 4) + (2 / 5 : ℝ) * k * Real.log 2 := by
    nlinarith only [hi, h2log]
  refine ⟨mul_nonneg hc (Nat.cast_nonneg _), ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (spectatorBulkCount k L) (α := ℝ))
  have h2 := mul_le_mul_of_nonneg_left (spectatorBulkCount_upper k L hL)
    (hc.trans hc')
  dsimp [movingCompensationGapRate]
  nlinarith only [h1, h2]

theorem eventual_prescribed_compensation_range (k : ℕ) (hk : 0 < k)
    (BD Bz : ℝ) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ J : ℝ,
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) →
      ∀ w ∈ movingCompensationTargets J (movingCompensationGaps k BD Bz L),
        Real.exp ((1 / 100 : ℝ) * L) ≤ w / 4 ∧
        w / 4 ≤ Real.exp ((105 / 10000 : ℝ) * L) := by
  filter_upwards [eventual_moving_compensation_range k (movingCompensationGapRate k BD Bz)
      (movingCompensationGapRate_nonneg k hk BD Bz hBD hBz),
    eventually_ge_atTop (0 : ℝ)] with L htarget hL
  intro J hJlo hJhi
  exact htarget J (movingCompensationGaps k BD Bz L)
    (by simp) hJlo hJhi (movingCompensationGaps_bounds k hk BD Bz L hBD hBz hL)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingProtectedTarget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

noncomputable def movingProtectedTarget (k : ℕ) (logX G td totalGap : ℝ) : ℝ :=
  (logX - 2 * G - 2 * td + totalGap) / (2 : ℝ) ^ k


theorem movingProtectedTarget_bounds (k : ℕ) (hk : 2 ≤ k)
    (h G₀ G td totalGap : ℝ) (hh : 0 ≤ h)
    (hGlo : G₀ ≤ G) (hGhi : G ≤ G₀ + 12 * h)
    (herror : |totalGap - 2 * td| ≤ h) :
    16 * h ≤ movingProtectedTarget k (2 * G₀ + 2 ^ (k + 1) * (12 * h)) G td totalGap ∧
      movingProtectedTarget k (2 * G₀ + 2 ^ (k + 1) * (12 * h)) G td totalGap ≤ 32 * h := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hp4 : (4 : ℝ) ≤ 2 ^ k := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    norm_num at h
    exact h
  have hph := mul_le_mul_of_nonneg_right hp4 hh
  obtain ⟨herrlo, herrhi⟩ := abs_le.mp herror
  unfold movingProtectedTarget
  rw [le_div_iff₀ hp, div_le_iff₀ hp, pow_succ]
  constructor <;> nlinarith only [hGlo, hGhi, herrlo, herrhi, hph, hh]

theorem eventual_protected_target_error (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ totalGap td : ℝ,
      0 ≤ totalGap → totalGap ≤ C * L →
      0 ≤ td → td ≤ C * L * Real.exp ((1 / 1000 : ℝ) * L) →
      |totalGap - 2 * td| ≤ Real.exp ((1 / 100 : ℝ) * L) := by
  filter_upwards [arithmetic_exponent_absorption (1 / 1000) (1 / 100) 0 (2 * C) 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with L hrate
  intro totalGap td hgap0 hgap htd0 htd
  simp only [pow_one, one_mul, zero_mul, Real.exp_zero] at hrate
  rw [abs_le]
  constructor <;> nlinarith only [hgap0, hgap, htd0, htd, hrate]

theorem eventual_protected_cell_target_range :
    ∀ᶠ L : ℝ in atTop, ∀ J cb : ℝ,
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) →
      0 ≤ cb → cb ≤ J / 4 →
      Real.exp ((1 / 100 : ℝ) * L) ≤ (J - cb) / 6 ∧
      (J - cb) / 6 ≤ Real.exp ((105 / 10000 : ℝ) * L) := by
  have ht : Tendsto (fun L : ℝ => Real.exp ((5 / 10000 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (8 : ℝ))] with L hratio
  intro J cb hJlo hJhi hcb0 hcb
  have hs := mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg ((1 / 100 : ℝ) * L))
  have heq : Real.exp ((5 / 10000 : ℝ) * L) * Real.exp ((1 / 100 : ℝ) * L) =
      Real.exp ((105 / 10000 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
  rw [heq] at hs
  constructor <;> nlinarith only [hJlo, hJhi, hcb0, hcb, hs,
    Real.exp_nonneg ((1 / 100 : ℝ) * L)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTargetTotal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

theorem movingCompensationTargetError_ofFn (k : ℕ) (d : Fin k → ℝ) :
    movingCompensationTargetError (List.ofFn d) = ∑ i : Fin k, (2 : ℝ) ^ (i : ℕ) * d i := by
  induction k with
  | zero => simp [movingCompensationTargetError]
  | succ k ih =>
    rw [List.ofFn_succ, movingCompensationTargetError, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    calc
      _ = d 0 + ∑ i : Fin k, 2 * (2 ^ (i : ℕ) * d i.succ) := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem movingCompensationTargetError_gaps (k : ℕ) (BD Bz L : ℝ) :
    movingCompensationTargetError (movingCompensationGaps k BD Bz L) =
      ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ (i : ℕ))
        (spectatorBulkCount k L) := by
  unfold movingCompensationGaps
  rw [movingCompensationTargetError_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have hr : (2 : ℝ) ^ (i : ℕ) ≠ 0 := by positivity
  field_simp

theorem moving_protected_and_compensation_total (k : ℕ) (BD Bz L logX G td Δ₀ : ℝ) :
    let gaps := movingCompensationGaps k BD Bz L
    let J := movingProtectedTarget k logX G td
      (Δ₀ + ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
        ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L))
    2 * G + 2 * td + J + (movingCompensationTargets J gaps).sum = logX + Δ₀ := by
  intro gaps J
  have hs := movingCompensationTargets_sum J gaps
  have hlen : gaps.length = k := movingCompensationGaps_length k BD Bz L
  rw [hlen, movingCompensationTargetError_gaps] at hs
  have hJ : (2 : ℝ) ^ k * J = logX - 2 * G - 2 * td +
      (Δ₀ + ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
        ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L)) := by
    dsimp [J, movingProtectedTarget]
    field_simp
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalBulkAction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem MovingSlotReversal.naturalProduct_selected_bulk {B A : Type*}
    (value : A → ℕ) (n m : ℕ) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : B → A)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) :
    naturalProduct (value ∘ selectedBulkSample slot e y)
      (flattenMovingSlots n small ++ flattenMovingSlots n (bulkSlotLeaves n m slot)) =
    naturalProduct (value ∘ y)
      (flattenMovingSlots n small ++ flattenMovingSlots n (bulkSlotLeaves n m slot)) := by
  have hs : (flattenMovingSlots n small).map (selectedBulkSample slot e y) =
      (flattenMovingSlots n small).map y :=
    List.map_congr_left (fun i hi => selectedBulkSample_nonbulk slot e y i (hsmall i hi))
  have hb : (flattenMovingSlots n (bulkSlotLeaves n m slot)).map (selectedBulkSample slot e y) =
      (flattenMovingSlots n (bulkSlotLeaves n m (slot ∘ e.symm))).map y := by
    rw [← flattenMovingSlots_map, selectedBulkSample_bulk_leaves, flattenMovingSlots_map]
  unfold naturalProduct
  simp only [← List.map_map, List.map_append, List.prod_append]
  rw [hs, hb]
  exact congrArg (_ * ·) (((bulkSlotLeaves_perm_matching n m slot e).map y).map value).prod_eq

theorem movingExternalDiagonalWeight_selectedBulkSample {B A : Type*}
    (value : A → ℕ) (outside : List ℕ) (n m : ℕ)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : B → A)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (x z : ℝ) :
    movingExternalDiagonalWeight value outside small (bulkSlotLeaves n m slot)
      greg s φ Jleft Jright diagonal (selectedBulkSample slot e y) x z =
    movingExternalDiagonalWeight value outside small (bulkSlotLeaves n m slot)
      greg s φ Jleft Jright diagonal y x z := by
  unfold movingExternalDiagonalWeight
  rw [MovingSlotReversal.naturalProduct_selected_bulk value n m small slot e y hsmall]

theorem movingExternalDiagonalWeight_positive {B A : Type*} {n : ℕ}
    (value : A → ℕ) (outside : List ℕ) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (Jleft Jright : ℝ) (diagonal : Bool) (y : B → A) (x z : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧
      movingExternalDiagonalWeight value outside small bulk greg s φ Jleft Jright diagonal y x z = t := by
  have hc (a : ℝ) (J : ℝ) : 0 ≤ positiveLogCutoff φ J a := by
    unfold positiveLogCutoff
    split_ifs
    · exact hφ _
    · exact le_rfl
  unfold movingExternalDiagonalWeight giantOuterWeight
  let a := positiveLogCutoff φ Jleft (⌊Real.exp x⌋₊ : ℝ)
  let b := positiveLogCutoff φ Jright (⌊Real.exp z⌋₊ : ℝ)
  let c := if diagonal then Real.exp Jright / (⌊Real.exp z⌋₊ : ℝ) else 1
  refine ⟨a * b * c * ‖primeProductTransform greg
    (outside.prod * ⌊Real.exp x⌋₊ * ⌊Real.exp z⌋₊)
    (MovingSlotReversal.naturalProduct (value ∘ y)
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk)) s‖ ^ 2, ?_, ?_⟩
  · have ha : 0 ≤ a := hc _ _
    have hb : 0 ≤ b := hc _ _
    have hc' : 0 ≤ c := by dsimp [c]; split_ifs <;> positivity
    positivity
  · dsimp only [a, b, c]
    cases diagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> rfl

theorem movingFrequencyCoefficient_bulk_action {σ B : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n m : ℕ) (s : ℤ)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : B → σ) (XL XR : ℕ)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
      (treeLeafMap (List.map (selectedBulkSample slot e y)) n small)
      (treeLeafMap (List.map (selectedBulkSample slot e y)) n (bulkSlotLeaves n m slot)) XL XR =
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
      (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n (bulkSlotLeaves n m (slot ∘ e.symm))) XL XR := by
  rw [selectedBulkSample_small_leaves n small slot e y hsmall,
    selectedBulkSample_bulk_leaves]

theorem movingOriginalMatchedCorrelation_bulk_action {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : SchwartzMap ℝ ℂ) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) :
    let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
      (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    movingOriginalMatchedCorrelation q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small (movingPatternBulkLeaves n m slot e) greg
      Jleft Jright diagonal u v r w center =
    mixedExternalAverage ν (V n) u v r w center (fun s y x z =>
      (F s y x z * star (F s (selectedBulkSample slot e y) x z)) *
        movingExternalDiagonalWeight value outside small (bulkSlotLeaves n m slot)
          greg s φ Jleft Jright diagonal y x z) := by
  dsimp only
  simp only [mixedExternalAverage, movingOriginalMatchedCorrelation,
    movingPatternBulkLeaves, Bool.false_eq_true, ite_false, ite_true,
    movingFrequencyCoefficient_bulk_action value outside μ childBound pivotBound V
      _ φ G n m _ small slot e _ _ _ hsmall]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalSymmetrizedEnergy {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  mixedExternalAverage ν (V n) u v r w center (fun s y x z =>
    (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) *
      movingExternalDiagonalWeight value outside small (bulkSlotLeaves n m slot)
        greg s φ Jleft Jright diagonal y x z)

theorem movingOriginalSymmetrizedEnergy_bound {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (n m : ℕ) (hm : 1 ≤ m) (small : TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (hν : ∀ b a, 0 ≤ ν b a) (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center D E : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdiag : ‖movingOriginalDiagonalEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n small (bulkSlotLeaves n m slot) greg Jleft Jright diagonal u v r w center‖ ≤ D)
    (hgood : ∀ e : Equiv.Perm (TreeLeafIndex n × Fin m),
      4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex n) →
      ‖movingOriginalMatchedCorrelation q value outside μ ν childBound pivotBound V f g Dq S
        ψ X lo hi φ G n small (movingPatternBulkLeaves n m slot e) greg
        Jleft Jright diagonal u v r w center‖ ≤ E) :
    (movingOriginalSymmetrizedEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg Jleft Jright diagonal u v r w center).re ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) * D + E := by
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  let W := fun s y x z => movingExternalDiagonalWeight value outside small
    (bulkSlotLeaves n m slot) greg s φ Jleft Jright diagonal y x z
  have hW (s y x z) : 0 ≤ (W s y x z).re ∧ ((W s y x z).re : ℂ) = W s y x z := by
    obtain ⟨a, ha, heq⟩ := movingExternalDiagonalWeight_positive value outside small
      (bulkSlotLeaves n m slot) greg s φ hφ Jleft Jright diagonal y x z
    change W s y x z = (a : ℂ) at heq
    rw [heq]
    simpa only [Complex.ofReal_re] using And.intro ha (Eq.refl (a : ℂ))
  have hinv (e s y x z) : (W s (selectedBulkSample slot e y) x z).re = (W s y x z).re :=
    congrArg Complex.re (movingExternalDiagonalWeight_selectedBulkSample value outside n m
      small slot e y hsmall greg s φ Jleft Jright diagonal x z)
  have hd : (mixedExternalAverage ν (V n) u v r w center
      (fun s y x z => (‖F s y x z‖ ^ 2 : ℂ) * (W s y x z).re)).re ≤ D := by
    simp only [(hW _ _ _ _).2]
    exact (Complex.re_le_norm _).trans hdiag
  have hg (e : Equiv.Perm (TreeLeafIndex n × Fin m))
      (he : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex n)) :
      ‖mixedExternalAverage ν (V n) u v r w center
        (fun s y x z => (F s y x z * star (F s (selectedBulkSample slot e y) x z)) *
          (W s y x z).re)‖ ≤ E := by
    simp only [(hW _ _ _ _).2]
    rw [← movingOriginalMatchedCorrelation_bulk_action q value outside μ ν childBound pivotBound V
      f g Dq S ψ X lo hi φ G n m small slot e hsmall greg Jleft Jright diagonal u v r w center]
    exact hgood e he
  have h := mixedBulkSymmetrize_energy_bound n m hm slot ν hν hidentical (V n)
    u v r w center F (fun s y x z => (W s y x z).re) (fun s y x z => (hW s y x z).1)
    hinv D E hD hE hd hg
  simp only [(hW _ _ _ _).2] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingExternalRegularFactor {σ B : Type*} {n : ℕ}
    (value : σ → ℕ) (outside : List ℕ) (small bulk : TreeLeafTuple (List B) n)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (y : B → σ) (x z : ℝ) : ℂ :=
  primeProductTransform greg (outside.prod * ⌊Real.exp x⌋₊ * ⌊Real.exp z⌋₊)
    (MovingSlotReversal.naturalProduct (value ∘ y)
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk)) s

theorem giantOuterWeight_positive (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (Jleft Jright : ℝ) (diagonal : Bool) (L R : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ giantOuterWeight φ Jleft Jright diagonal L R = a := by
  have hc (x J : ℝ) : 0 ≤ positiveLogCutoff φ J x := by
    unfold positiveLogCutoff
    split_ifs
    · exact hφ _
    · exact le_rfl
  refine ⟨positiveLogCutoff φ Jleft L * positiveLogCutoff φ Jright R *
    (if diagonal then Real.exp Jright / R else 1), ?_, ?_⟩
  · have hratio : 0 ≤ (if diagonal then Real.exp Jright / R else 1) ∨ R ≤ 0 := by
      by_cases hR : 0 ≤ R
      · left; split_ifs <;> positivity
      · exact Or.inr (le_of_not_ge hR)
    rcases hratio with hratio | hR
    · exact mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) hratio
    · simp only [positiveLogCutoff, not_lt.mpr hR, ite_false, mul_zero, zero_mul]
      exact le_rfl
  · unfold giantOuterWeight
    cases diagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> rfl

noncomputable def movingOriginalStatistic {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) : ℂ :=
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  mixedExternalAverage ν (V n) u v r w center (fun s y x z =>
    (movingExternalRegularFactor value outside small (bulkSlotLeaves n m slot)
      greg s y x z * F s y x z) *
      giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)

theorem movingOriginalStatistic_cauchy {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (hν : ∀ b a, 0 ≤ ν b a) (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) :
    ‖movingOriginalStatistic q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg Jleft Jright diagonal u v r w center‖ ^ 2 ≤
    (mixedExternalAverage ν (V n) u v r w center (fun _ _ x z =>
      giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)).re *
    (movingOriginalSymmetrizedEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg Jleft Jright diagonal u v r w center).re := by
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  let H := movingExternalRegularFactor value outside small (bulkSlotLeaves n m slot) greg
  let W := fun (x z : ℝ) => giantOuterWeight φ Jleft Jright diagonal
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  have hW (x z : ℝ) : 0 ≤ (W x z).re ∧ ((W x z).re : ℂ) = W x z := by
    obtain ⟨a, ha, heq⟩ := giantOuterWeight_positive φ hφ Jleft Jright diagonal
      ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    change W x z = (a : ℂ) at heq
    rw [heq]
    simpa only [Complex.ofReal_re] using And.intro ha (Eq.refl (a : ℂ))
  have hH (e s y x z) : H s (selectedBulkSample slot e y) x z = H s y x z := by
    dsimp [H, movingExternalRegularFactor]
    rw [MovingSlotReversal.naturalProduct_selected_bulk value n m small slot e y hsmall]
  have hc := mixedBulkSymmetrize_statistic_cauchy n m slot ν hν hidentical (V n)
    u v r w center F H hH (fun x z => (W x z).re) (fun x z => (hW x z).1)
  simp only [(hW _ _).2] at hc
  exact hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def giantPairPhase (g : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (D H XL XR : ℕ) (s : ℤ) : ℂ :=
  (if favorable XL then complexUnitPhase
    (g XL ((s : ZMod XL) * ((D * XR * H : ℕ) : ZMod XL)⁻¹)) else 0) *
  (if favorable XR then complexUnitPhase
    (g XR ((s : ZMod XR) * ((D * XL * H : ℕ) : ZMod XR)⁻¹)) else 0)


noncomputable def movingGiantPhase {σ B : Type*} {n : ℕ}
    (value : σ → ℕ) (outside : List ℕ) (small bulk : TreeLeafTuple (List B) n)
    (g : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (s : ℤ) (y : B → σ) (x z : ℝ) : ℂ :=
  giantPairPhase g favorable outside.prod
    (MovingSlotReversal.naturalProduct (value ∘ y)
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk))
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ s

theorem movingGiantPhase_norm_le {σ B : Type*} {n : ℕ}
    (value : σ → ℕ) (outside : List ℕ) (small bulk : TreeLeafTuple (List B) n)
    (g : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (s : ℤ) (y : B → σ) (x z : ℝ) :
    ‖movingGiantPhase value outside small bulk g favorable s y x z‖ ≤ 1 := by
  unfold movingGiantPhase giantPairPhase
  rw [norm_mul]
  apply (mul_le_mul _ _ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  all_goals split_ifs <;> first | exact complexUnitPhase_norm_le _ | simp

theorem movingGiantPhase_selectedBulkSample {σ B : Type*} [Fintype B]
    (value : σ → ℕ) (outside : List ℕ) (n m : ℕ)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : B → σ)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (g : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (s : ℤ) (x z : ℝ) :
    movingGiantPhase value outside small (bulkSlotLeaves n m slot) g favorable s
      (selectedBulkSample slot e y) x z =
    movingGiantPhase value outside small (bulkSlotLeaves n m slot) g favorable s y x z := by
  unfold movingGiantPhase
  rw [MovingSlotReversal.naturalProduct_selected_bulk value n m small slot e y hsmall]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalPrimeStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalPrimeStatistic {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w : ℝ) : ℂ :=
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  primeExternalAverage ν (V n) u v r w (fun s y x z =>
    ((movingGiantPhase value outside small (bulkSlotLeaves n m slot)
      ggiant favorable s y x z * movingExternalRegularFactor value outside small (bulkSlotLeaves n m slot)
      greg s y x z) * F s y x z) *
      giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)

theorem movingOriginalPrimeStatistic_cauchy {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (hν : ∀ b a, 0 ≤ ν b a) (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v r w center : ℝ) :
    ‖movingOriginalPrimeStatistic q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg ggiant favorable Jleft Jright diagonal u v r w‖ ^ 2 ≤
    Real.exp (center - u) ^ 2 *
    (mixedExternalAverage ν (V n) u v r w center (fun _ _ x z =>
      giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)).re *
    (movingOriginalSymmetrizedEnergy q value outside μ ν childBound pivotBound V f g Dq S
      ψ X lo hi φ G n m small slot greg Jleft Jright diagonal u v r w center).re := by
  let F := fun s y x z => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small)
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  let H := movingExternalRegularFactor value outside small (bulkSlotLeaves n m slot) greg
  let P := movingGiantPhase value outside small (bulkSlotLeaves n m slot) ggiant favorable
  let W := fun (x z : ℝ) => giantOuterWeight φ Jleft Jright diagonal
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  have hW (x z : ℝ) : 0 ≤ (W x z).re ∧ ((W x z).re : ℂ) = W x z := by
    obtain ⟨a, ha, heq⟩ := giantOuterWeight_positive φ hφ Jleft Jright diagonal
      ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    change W x z = (a : ℂ) at heq
    rw [heq]
    simpa only [Complex.ofReal_re] using And.intro ha (Eq.refl (a : ℂ))
  have hH (e s y x z) : H s (selectedBulkSample slot e y) x z = H s y x z := by
    dsimp [H, movingExternalRegularFactor]
    rw [MovingSlotReversal.naturalProduct_selected_bulk value n m small slot e y hsmall]
  have hP (e s y x z) : P s (selectedBulkSample slot e y) x z = P s y x z := by
    exact movingGiantPhase_selectedBulkSample value outside n m small slot e y hsmall
      ggiant favorable s x z
  have hPnorm (s y x z) : ‖P s y x z‖ ≤ 1 :=
    movingGiantPhase_norm_le value outside small (bulkSlotLeaves n m slot) ggiant favorable s y x z
  have hc := primeExternalAverage_bounded_statistic_cauchy n m slot ν hν hidentical (V n)
    u v r w center F H P hH hP hPnorm (fun x z => (W x z).re) (fun x z => (hW x z).1)
  simp only [(hW _ _).2] at hc
  exact hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIndexedCellLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingCellLower (n : ℕ) (centers : List ℝ)
    (i : TreeLeafIndex n × Fin centers.length) : ℝ := centers.get i.2 - 1

theorem movingCellLower_sum (n : ℕ) (centers : List ℝ) :
    (∑ i, movingCellLower n centers i) =
      (2 ^ n : ℕ) * (centers.map (fun c => c - 1)).sum := by
  have hs : (∑ i : Fin centers.length, (centers.get i - 1)) =
      (centers.map (fun c => c - 1)).sum := by
    have he : List.ofFn (fun i : Fin centers.length => centers.get i - 1) =
        centers.map (fun c => c - 1) := by
      change List.ofFn ((fun c : ℝ => c - 1) ∘ centers.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    simpa only [List.sum_ofFn] using congrArg List.sum he
  simp only [movingCellLower, Fintype.sum_prod_type]
  change (∑ _j : TreeLeafIndex n, (∑ i : Fin centers.length, (centers.get i - 1))) = _
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, card_treeLeafIndex, nsmul_eq_mul]

theorem movingCellLower_prime_bound (n : ℕ) (centers : List ℝ)
    (i : TreeLeafIndex n × Fin centers.length) (q : ℕ)
    (h : centers.get i.2 ≤ Real.log (q : ℝ)) (hq : 0 < q) :
    Real.exp (movingCellLower n centers i) ≤ (q : ℝ) := by
  apply (Real.le_log_iff_exp_le (by exact_mod_cast hq)).mp
  dsimp only [movingCellLower]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedComplexityBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem ranged_word_complexity_le {V : Type*} {n : ℕ}
    (D D' : WordRangeDecoration V n) (B : ℕ) (b d m : ℝ)
    (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hB : (B : ℝ) ≤ b * (1 + m))
    (hD : (D.count : ℝ) ≤ d * (1 + m))
    (hD' : (D'.count : ℝ) ≤ d * (1 + m)) :
    (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1) : ℕ) : ℝ) ≤
      (((3 * 2 ^ n + 3 * (2 ^ n - 1) : ℕ) : ℝ) + 4 * d) *
        b ^ (n + 1) * (1 + m) ^ (n + 2) := by
  let c : ℝ := 3 * 2 ^ n + 3 * ((2 ^ n - 1 : ℕ) : ℝ)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have h1 : 1 ≤ 1 + m := by linarith
  have hpoly : (B : ℝ) ^ (n + 1) ≤ b ^ (n + 1) * (1 + m) ^ (n + 1) := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg B) hB (n + 1)
  have hcount : c + 2 * ((D.count : ℝ) + D'.count) ≤ (c + 4 * d) * (1 + m) := by
    nlinarith
  push_cast
  change (c + 2 * ((D.count : ℝ) + D'.count)) * (B : ℝ) ^ (n + 1) ≤ _
  calc
    _ ≤ ((c + 4 * d) * (1 + m)) * (b ^ (n + 1) * (1 + m) ^ (n + 1)) :=
      mul_le_mul hcount hpoly (by positivity) (by positivity)
    _ = _ := by rw [show n + 2 = n + 1 + 1 from rfl, pow_succ]; ring

theorem ranged_boolean_partition_le {V : Type*} {n : ℕ}
    (D D' : WordRangeDecoration V n) (B : ℕ) (K m : ℝ)
    (hcost : (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1) : ℕ) : ℝ) ≤
      K * (1 + m) ^ (n + 2)) :
    ((3 ^ (2 * ((((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1))) +
      ((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)))) : ℕ) : ℝ) ≤
      Real.exp ((4 * Real.log 3 * K) * (1 + m) ^ (n + 2)) := by
  let r := (3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)
  calc
    _ = Real.exp ((2 * (r + r) : ℕ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_cast
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 4 * Real.log 3 by positivity)
      change (2 * (r + r) : ℕ) * Real.log 3 ≤ _
      change (r : ℝ) ≤ _ at hcost
      change 4 * Real.log 3 * (r : ℝ) ≤ _ at hh
      push_cast
      nlinarith only [hh]

end Ostmann

end OAI

end
