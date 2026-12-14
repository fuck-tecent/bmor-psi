import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai13
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai21
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai22

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai23: 21 source units.
-/

namespace DyadicChowlaOai007

section MWalksColumnHarmonicSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j

noncomputable def columnReciprocalWeight {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : ℝ :=
  ∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹

lemma columnReciprocalWeight_nonneg {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : 0 ≤ columnReciprocalWeight w := by
  unfold columnReciprocalWeight
  positivity

theorem same_column_patterns_reciprocal_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (template : ColumnPrimeAssignment J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∏ j, primeHarmonicMass (P j) ^ (univ.image (template j)).card := by
  let C (j : Fin J) := univ.image (template j)
  let rep (j : Fin J) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : Fin J) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : Fin J) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) (j : Fin J) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : ColumnPrimeAssignment J R P) : (j : Fin J) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) :
      columnReciprocalWeight w = ∏ j, ∏ c : C j, ((encode w j c).val : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro j _
    have himage : univ.image (fun c : C j => w j (rep j c)) = univ.image (w j) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep j c, mem_univ _, rfl⟩
      · rintro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify j i, mem_univ _, (hconstant w hw j i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep j c).symm.trans (((hpattern w hw j _ _).mp hcd).trans (hrep j d))
  calc
    _ = ∑ z ∈ F.image encode, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl hweight
    _ ≤ ∑ z : (j : Fin J) → C j → P j, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, ((z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using sum_reciprocal_assignments (ι := C j) (P j)

theorem covered_column_patterns_reciprocal_sum {J R : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J R P))
    (decode : Code → Fin J → Fin R → Fin R → Bool) (A : ℝ) (M : ℕ)
    (hA : 1 ≤ A) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hlabels : ∀ w ∈ F, (∑ j, (univ.image (w j)).card) ≤ M)
    (hcover : ∀ w ∈ F, ∃ c, ∀ j i k, decode c j i k = decide (w j i = w j k)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤ (Fintype.card Code : ℝ) * A ^ M := by
  let fiber (c : Code) := F.filter (fun w => ∀ j i k, decode c j i k = decide (w j i = w j k))
  have hsum : (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∑ c, ∑ w ∈ fiber c, columnReciprocalWeight w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c, if ∀ j i k, decode c j i k = decide (w j i = w j k)
          then columnReciprocalWeight w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := hcover w hw
        exact le_trans (by simp only [ite_eq_left hc]; exact le_rfl)
          (single_le_sum (s := (univ : Finset Code))
            (f := fun d => if ∀ j i k, decode d j i k = decide (w j i = w j k)
              then columnReciprocalWeight w else 0)
            (fun d _ => ite_nonneg (columnReciprocalWeight_nonneg w) le_rfl) (mem_univ c))
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) : (∑ w ∈ fiber c, columnReciprocalWeight w) ≤ A ^ M := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ j i k, w j i = w j k ↔ v j i = v j k := by
        intro w hw j i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 j i k).symm.trans
          ((mem_filter.mp hv).2 j i k))
      apply (same_column_patterns_reciprocal_sum P (fiber c) v hp).trans
      calc
        _ ≤ ∏ j, A ^ (univ.image (v j)).card := by
          apply prod_le_prod₀
          · intro j _
            exact pow_nonneg (by unfold primeHarmonicMass; positivity) _
          · intro j _
            exact pow_le_pow_left₀ (by unfold primeHarmonicMass; positivity) (hmass j) _
        _ = A ^ (∑ j, (univ.image (v j)).card) := prod_pow_eq_pow_sum _ _ _
        _ ≤ A ^ M := pow_le_pow_right₀ hA (hlabels v (mem_filter.mp hv).1)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp)

end TwoPointCorrelations
end MWalksColumnHarmonicSum

section MBoundsCrudeColumnPatterns
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev CrudeColumnPatternCode (J R : ℕ) := Fin J → Fin R → Fin R

def decodeCrudeColumnPattern {J R : ℕ} (c : CrudeColumnPatternCode J R)
    (j : Fin J) (i k : Fin R) : Bool := decide (c j i = c j k)

theorem crude_column_pattern_cover {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    ∃ c : CrudeColumnPatternCode J R, ∀ j i k,
      decodeCrudeColumnPattern c j i k = decide (w j i = w j k) := by
  refine ⟨fun j => columnRepresentative (w j) ∅, ?_⟩
  intro j i k
  exact decide_eq_decide.mpr (columnRepresentative_eq_iff (w j) ∅ i k)

lemma card_crudeColumnPatternCode (J R : ℕ) :
    Fintype.card (CrudeColumnPatternCode J R) = R ^ (R * J) := by
  simp only [CrudeColumnPatternCode, Fintype.card_fun, Fintype.card_fin, pow_mul]

theorem crude_column_pattern_count_bound (J R : ℕ) (L C : ℝ)
    (hL : 0 < L) (hJ : (J : ℝ) ≤ C * Real.log L)
    (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeColumnPatternCode J R) : ℝ) ≤
      Real.exp (2 * C * R * (Real.log L) ^ 2) := by
  have hlog : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hR
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogL : 0 ≤ Real.log L := by
    have hp : (1 : ℝ) ≤ L ^ (2 : ℕ) := (by linarith : (1 : ℝ) ≤ R + 1).trans hR
    have hone : 1 ≤ L := by nlinarith
    exact Real.log_nonneg hone
  rw [card_crudeColumnPatternCode]
  push_cast
  calc
    _ ≤ ((R : ℝ) + 1) ^ (R * J) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = Real.exp (((R * J : ℕ) : ℝ) * Real.log ((R : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < R + 1)]
    _ ≤ Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * R * Real.log L by positivity)
      push_cast
      nlinarith

end TwoPointCorrelations
end MBoundsCrudeColumnPatterns

section MBoundsGoodColumnSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma twice_observed_labels_le_slots_add_singletons
    {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) :
    2 * (univ.image label).card ≤ Fintype.card τ + (singletonLabels label).card := by
  have hlocal (i : ι) :
      2 * (if 0 < (labelOccurrences label i).card then 1 else 0) ≤
        (labelOccurrences label i).card +
          (if (labelOccurrences label i).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hlocal i)
  rw [← mul_sum, sum_add_distrib, total_label_occurrences] at hs
  have hused : (∑ i : ι, if 0 < (labelOccurrences label i).card then (1 : ℕ) else 0) =
      (univ.image label).card := by
    have hi (i : ι) : 0 < (labelOccurrences label i).card ↔ i ∈ univ.image label := by
      rw [card_pos]
      simp [labelOccurrences, filter_nonempty_iff, mem_image]
    simp only [hi]
    simp
  have hsingle : (∑ i : ι, if (labelOccurrences label i).card = 1 then (1 : ℕ) else 0) =
      (singletonLabels label).card := by simp [singletonLabels, sum_boole]
  rwa [hused, hsingle] at hs

def columnSingletonCount {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : ℕ :=
  ∑ j, (singletonLabels (w j)).card

lemma column_observed_count {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    2 * (∑ j, (univ.image (w j)).card) ≤ J * R + columnSingletonCount w := by
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin J))) =>
    twice_observed_labels_le_slots_add_singletons (w j))
  simpa only [← mul_sum, sum_add_distrib, Fintype.card_fin, sum_const,
    card_univ, smul_eq_mul, columnSingletonCount] using hs

lemma good_column_observed_count {J k S : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J (2 * k) P) (hs : columnSingletonCount w ≤ 2 * S) :
    (∑ j, (univ.image (w j)).card) ≤ J * k + S := by
  have h := column_observed_count w
  nlinarith

theorem covered_good_column_sum {J k S : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J (2 * k) P))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (A : ℝ) (hA : 1 ≤ A) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ w ∈ F, columnSingletonCount w ≤ 2 * S)
    (hcover : ∀ w ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (w j i = w j l)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤ (Fintype.card Code : ℝ) * A ^ (J * k + S) :=
  covered_column_patterns_reciprocal_sum P F decode A (J * k + S) hA hmass
    (fun w hw => good_column_observed_count w (hsingle w hw)) hcover

theorem eventually_good_column_sum :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ, ∀ P : Fin J → Finset ℕ,
      ∀ F : Finset (ColumnPrimeAssignment J (2 * k) P), ∀ W : ℝ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ k → 1 ≤ W →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ w ∈ F, columnSingletonCount w ≤ 2 * S) →
      (∀ w ∈ F, ∃ c : BudgetColumnArrayCode J (4 * k) L,
        ∀ j i l, decodeBudgetColumnArray (show 2 * k ≤ 4 * k by omega) c j i l =
          decide (w j i = w j l)) →
      (∑ w ∈ F, columnReciprocalWeight w) ≤
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S) := by
  filter_upwards [eventually_budget_column_array_card] with L h
  intro J k S P F W hklo hkhi hk hW hmass hsingle hcover
  apply (covered_good_column_sum P F
    (decodeBudgetColumnArray (show 2 * k ≤ 4 * k by omega)) (2 * W)
    (by linarith) hmass hsingle hcover).trans
  apply mul_le_mul_of_nonneg_right
  · exact h k J (4 * k) hklo hkhi (by omega) le_rfl
  · positivity

end TwoPointCorrelations
end MBoundsGoodColumnSum

section MBoundsResidueCentering
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.average_congr_on_support {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {f g : A → ℝ} (h : ∀ x, μ.weight x ≠ 0 → f x = g x) :
    μ.average f = μ.average g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · rw [h x hx]

noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩

lemma forcedResidue_lt (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) :
    (forcedResidue B p hp hpB offset).val < p := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _

lemma divisor_test_iff_forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (offset : ℤ) (z : Fin B) (hz : z.val < p) :
    (p : ℤ) ∣ (z.val : ℤ) + offset ↔ z = forcedResidue B p hp hpB offset := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (p : ℤ) ∣ (z.val : ℤ) + offset ↔
      (z.val : ZMod p) = -(offset : ZMod p) :=
    residue_offset_divisibility (z.val : ZMod p) (z.val : ℤ) offset (by simp)
  rw [he]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hz, forcedResidue] using hv
  · intro h
    subst z
    exact ZMod.natCast_zmod_val _

theorem uniform_divisor_word_average {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R : ℝ) (G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  apply FiniteLaw.average_congr_on_support
  intro z hz
  have hs := (uniformResidueLaw_independent_support B p hp hpB z).mp hz
  have he (t : τ) := divisor_test_iff_forcedResidue B (p (label t)) (hp _) (hpB _)
    (offset t) (z (label t)) (hs (label t))
  simp only [he]

abbrev ColumnPrimeCoordinate {J : ℕ} (P : Fin J → Finset ℕ) := Σ j, P j

def tupleSlotLabel {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ColumnPrimeCoordinate P :=
  ⟨t.2, w t.2 t.1⟩

lemma familyCenter_word_product {J R B : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (offset : Fin R → ℤ)
    (z : ColumnPrimeCoordinate P → Fin B) :
    (∏ i, familyCenter (fun _ p => p.val)
      (fun j p => ((z ⟨j, p⟩).val : ℤ)) (fun j => w j i) (offset i)) =
      ∏ t : Fin R × Fin J,
        ((if ((tupleSlotLabel w t).2.val : ℤ) ∣
          ((z (tupleSlotLabel w t)).val : ℤ) + offset t.1 then (1 : ℝ) else 0) -
            ((tupleSlotLabel w t).2.val : ℝ)⁻¹) := by
  rw [Fintype.prod_prod_type]
  rfl

end TwoPointCorrelations
end MBoundsResidueCentering

section MBoundsDivisorWordMajorant
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniform_divisor_word_reciprocal_bound {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (base : ι → Fin B)
    (R H : ℝ) (hR : 0 ≤ R) (hH : 0 < H) (hpH : ∀ i, H ≤ p i)
    (G : (ι → Fin B) → ℝ) (hG : ∀ z, |G z| ≤ 1) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        R * (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
          (∑ i ∈ nonsingletonLabels label,
            extraReciprocalExponent (litOccurrences label (designationLit U) i).card
              (unlitOccurrences label (designationLit U) i).card) *
          2 ^ (singletonLabels label).card := by
  rw [uniform_divisor_word_average B p hp hpB label offset R G]
  apply (uniform_centered_word_crude_bound B p hp hpB label
    (fun t => forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)) base
    (fun t => forcedResidue_lt B (p (label t)) (hp _) (hpB _) (offset t)) R hR G hG).trans
  apply sum_le_sum
  intro U hU
  have hc := full_word_designated_reciprocal_bound label U (mem_powerset.mp hU) p H hH hpH
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hR)
      (show 0 ≤ (2 : ℝ) ^ (singletonLabels label).card by positivity)

lemma designation_card_le_twice_extra {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) :
    U.card ≤ 2 * ∑ i ∈ nonsingletonLabels label,
      extraReciprocalExponent (litOccurrences label (designationLit U) i).card
        (unlitOccurrences label (designationLit U) i).card := by
  have h := actual_unlit_le_twice_extra label (designationLit U)
  rw [← nonsingleton_unlit_card, designationLit_unlit label U hU] at h
  rw [← sum_coe_sort]
  exact h

end TwoPointCorrelations
end MBoundsDivisorWordMajorant

section MBoundsLitCommonOrigin
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem lit_consistency_common_origin {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (L : Finset τ) (label : τ → ι) (offset : τ → ℤ)
    (base : ι → Fin B)
    (hL : LitConsistent L label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t))) :
    ∃ n : ℤ, ∀ t ∈ L, (p (label t) : ℤ) ∣ n + offset t := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let target (t : τ) := forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t)
  let r (i : ι) : ZMod (p i) := ((litForcedTarget L label target base i).val : ZMod (p i))
  obtain ⟨n, hn⟩ := exists_common_integer_residue p hcop r
  refine ⟨n, ?_⟩
  intro t ht
  apply (residue_offset_divisibility (r (label t)) n (offset t) (hn _)).mpr
  change ((litForcedTarget L label target base (label t)).val : ZMod (p (label t))) = _
  rw [litForcedTarget_at L label target base hL t ht]
  exact ZMod.natCast_zmod_val _

end TwoPointCorrelations
end MBoundsLitCommonOrigin

section MWalksGoodWordWeightedSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma weighted_pair_sum_le {I Q : Type*} [DecidableEq I] [Fintype Q]
    (F : Finset (I × Q)) (b : I → ℝ) (weight : I → Q → ℝ) (K : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i q, 0 ≤ weight i q)
    (hK : ∀ i, (∑ q, weight i q) ≤ K) :
    (∑ a ∈ F, b a.1 * weight a.1 a.2) ≤ K * ∑ i ∈ F.image Prod.fst, b i := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.fst ha)
    (fun a : I × Q => b a.1 * weight a.1 a.2), mul_sum]
  apply sum_le_sum
  intro i _
  let S := F.filter (fun a => a.1 = i)
  have hinj : Set.InjOn (Prod.snd : I × Q → Q) S := by
    intro a ha c hc he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) he
  calc
    _ = ∑ q ∈ S.image Prod.snd, b i * weight i q := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ ∑ q : Q, b i * weight i q := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro q _ _
      exact mul_nonneg (hb i) (hw i q)
    _ = b i * ∑ q, weight i q := (mul_sum _ _ _).symm
    _ ≤ b i * K := mul_le_mul_of_nonneg_left (hK i) (hb i)
    _ = K * b i := mul_comm _ _

theorem covered_column_padding_sum {J R M : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J R P × Q))
    (decode : Code → Fin J → Fin R → Fin R → Bool)
    (weight : ColumnPrimeAssignment J R P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hlabels : ∀ a ∈ F, (∑ j, (univ.image (a.1 j)).card) ≤ M)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ M := by
  let fiber (c : Code) := F.filter (fun a =>
    ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l))
  have hsum : (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      ∑ c, ∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2 := by
    calc
      _ ≤ ∑ a ∈ F, ∑ c, if ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)
          then columnReciprocalWeight a.1 * weight a.1 a.2 else 0 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨c, hc⟩ := hcover a ha
        have hs := single_le_sum (s := (univ : Finset Code))
          (f := fun d => if ∀ j i l, decode d j i l = decide (a.1 j i = a.1 j l)
            then columnReciprocalWeight a.1 * weight a.1 a.2 else 0)
          (fun d _ => ite_nonneg (mul_nonneg (columnReciprocalWeight_nonneg _) (hw _ _)) le_rfl)
          (mem_univ c)
        simpa only [ite_eq_left hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) :
      (∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2) ≤ K * A ^ M := by
    apply (weighted_pair_sum_le (fiber c) columnReciprocalWeight weight K
      columnReciprocalWeight_nonneg hw hpad).trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hm : ∀ w ∈ (fiber c).image Prod.fst, (∑ j, (univ.image (w j)).card) ≤ M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact hlabels a (mem_filter.mp ha).1
    have hc : ∀ w ∈ (fiber c).image Prod.fst, ∃ _d : Unit,
        ∀ j i l, decode c j i l = decide (w j i = w j l) := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact ⟨(), (mem_filter.mp ha).2⟩
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
      covered_column_patterns_reciprocal_sum P ((fiber c).image Prod.fst)
        (fun (_ : Unit) => decode c) A M hA hmass hm hc
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, K * A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp [mul_assoc])

theorem covered_good_column_padding_sum {J k S : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J (2 * k) P × Q))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (weight : ColumnPrimeAssignment J (2 * k) P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ (J * k + S) :=
  covered_column_padding_sum P F decode weight A K hA hK hmass hw hpad
    (fun a ha => good_column_observed_count a.1 (hsingle a ha)) hcover

end TwoPointCorrelations
end MWalksGoodWordWeightedSum

section MBoundsGoodRetainedWordSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma paddingWordWeight_nonneg (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (hweight : ∀ i n q, 0 ≤ weight i n q)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) :
    0 ≤ paddingWordWeight Q weight next i n q := by
  induction m generalizing i n with
  | zero => exact zero_le_one
  | succ m ih =>
      exact mul_nonneg (hweight _ _ _) (ih _ _ (Fin.tail q))

noncomputable def retainedColumnPaddingWeight {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  paddingWordWeight Q
    (fun i n q => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q

theorem good_retained_word_sum {J k S : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (n : ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      retainedColumnPaddingWeight Q u eligible g L K extra next n a.1 a.2) ≤
        (Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S) := by
  apply covered_good_column_padding_sum P F decode
    (retainedColumnPaddingWeight Q u eligible g L K extra next n) A (K ^ (2 * k))
    hA (pow_nonneg hK _) hmass ?_ ?_ hsingle hcover
  · intro w q
    apply paddingWordWeight_nonneg
    intro i n q
    exact retainedPaddingAtom_nonneg Q u (eligible w i) g L K (extra w i) n q hL.le (hu q)
  · intro w
    exact retained_padding_word_sum_le Q u (eligible w) g L K (extra w) (next w)
      hL hK (fun q _ => hu q) (2 * k) 0 n

theorem eventually_good_retained_word_sum :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ, ∀ P : Fin J → Finset ℕ, ∀ Q : Finset ℕ,
      ∀ F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)),
      ∀ (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K W : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (n : ℤ),
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ k → 0 ≤ K → 1 ≤ W →
      (∀ q, 0 ≤ u q) → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S) →
      (∀ a ∈ F, ∃ c : BudgetColumnArrayCode J (4 * k) L,
        ∀ j i l, decodeBudgetColumnArray (show 2 * k ≤ 4 * k by omega) c j i l =
          decide (a.1 j i = a.1 j l)) →
      (∑ a ∈ F, columnReciprocalWeight a.1 *
        retainedColumnPaddingWeight Q u eligible g L K extra next n a.1 a.2) ≤
          Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_budget_column_array_card] with L hL hc
  intro J k S P Q F u eligible g K W extra next n hklo hkhi hk hK hW hu hmass hsingle hcover
  apply (good_retained_word_sum P Q F
    (decodeBudgetColumnArray (show 2 * k ≤ 4 * k by omega))
    u eligible g L K (2 * W) extra next n (by linarith) hK (by linarith)
    hu hmass hsingle hcover).trans
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right
      (hc k J (4 * k) hklo hkhi (by omega) le_rfl) (pow_nonneg hK _)
  · positivity

end TwoPointCorrelations
end MBoundsGoodRetainedWordSum

section MBoundsGoodMomentConstant
namespace TwoPointCorrelations

open Filter

private lemma positive_nat_power_exp (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

theorem eventually_good_moment_constant (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S) ≤
          (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) := by
  let C := 2 * Real.log 2 + Real.log (2 * W)
  have hWp : 0 < W := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by linarith))
  have hgrow := (tendsto_rpow_atTop (show 0 < (3 / 4 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2 * C))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgrow] with L hL hgrow
  intro J k S hJ hk hS
  have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkj : (k : ℝ) ≤ k * J := by nlinarith
  have hL2 : L ≤ 2 * (k : ℝ) := by linarith
  have hprod : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hCS : C * (S : ℝ) ≤ (k : ℝ) * J := by
    have hh := mul_le_mul_of_nonneg_left hgrow
      (Real.rpow_nonneg hL.le (1 / 4 : ℝ))
    rw [hprod] at hh
    have hs := mul_le_mul_of_nonneg_left hS hC
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (2 * W) = Real.log 2 + Real.log W :=
    Real.log_mul (by norm_num) hWp.ne'
  have hE : 108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
      64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W) ≤
      ((J * k : ℕ) : ℝ) * (300 + Real.log W) := by
    push_cast
    dsimp [C] at hCS
    rw [hlog] at hCS ⊢
    have h2 := mul_le_mul_of_nonneg_right hlog2
      (show 0 ≤ 5 * (k : ℝ) * J by positivity)
    nlinarith
  have hsq : (Real.exp 150 * Real.sqrt W) ^ 2 = Real.exp 300 * W := by
    rw [mul_pow, Real.sq_sqrt hWp.le, ← Real.exp_nat_mul]
    norm_num
  calc
    _ = Real.exp (108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
        64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W)) := by
      rw [positive_nat_power_exp 2 (by norm_num),
        positive_nat_power_exp (2 * W) (by positivity), ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (((J * k : ℕ) : ℝ) * (300 + Real.log W)) := Real.exp_le_exp.mpr hE
    _ = (Real.exp 300 * W) ^ (J * k) := by
      have he : Real.exp 300 * W = Real.exp (300 + Real.log W) := by
        rw [Real.exp_add, Real.exp_log hWp]
      rw [he, ← Real.exp_nat_mul]
    _ = (Real.exp 150 * Real.sqrt W) ^ (2 * (J * k)) := by
      exact ((pow_mul (Real.exp 150 * Real.sqrt W) 2 (J * k)).trans
        (congrArg (fun a : ℝ => a ^ (J * k)) hsq)).symm
    _ = _ := by congr 1; ring

theorem eventually_good_moment_with_padding (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ, ∀ K : ℝ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) ≤
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_good_moment_constant W hW] with L hc
  intro J k S K hJ hk hS hK
  have hh := mul_le_mul_of_nonneg_right (hc J k S hJ hk hS) (pow_nonneg hK (2 * k))
  calc
    _ = (Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S)) * K ^ (2 * k) := by ring
    _ ≤ (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) * K ^ (2 * k) := hh
    _ = _ := by
      symm
      rw [mul_pow, ← pow_mul, show J * (2 * k) = 2 * k * J by ring, mul_comm]

end TwoPointCorrelations
end MBoundsGoodMomentConstant

section MBoundsGoodTraceCost
namespace TwoPointCorrelations

open Filter

theorem eventually_good_trace_cost (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J k S : ℕ) (K M : ℝ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      M ≤ (2 : ℝ) ^ (2 * S) *
        ((Fintype.card (BudgetColumnArrayCode J (4 * k) L) : ℝ) *
          K ^ (2 * k) * (2 * W) ^ (J * k + S)) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) * M ≤
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_budget_column_array_card,
    eventually_good_moment_with_padding W hW] with L hL hcard hmoment
  intro J k S K M hJ hklo hkhi hS hK hM
  have hk : 1 ≤ k := by
    by_contra hn
    have hz : k = 0 := by omega
    subst k
    norm_num at hklo
    linarith
  have hc := hcard k J (4 * k) hklo hkhi (by omega) le_rfl
  have hb : M ≤ (2 : ℝ) ^ (2 * S) *
      (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S)) := by
    apply hM.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hK _)
  calc
    _ ≤ Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) *
        ((2 : ℝ) ^ (2 * S) *
          (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) := by
      rw [pow_add]
      ring
    _ ≤ _ := hmoment J k S K hJ hklo hS hK

end TwoPointCorrelations
end MBoundsGoodTraceCost

section MBoundsGoodWeightedDifferenceSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem good_weighted_difference_sum {α : Type*} [Fintype α]
    {J k S : ℕ} {Code : Type*} [Fintype Code]
    (μ : FiniteLaw α) (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A T : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (origin : α → ℤ)
    (weight delta : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → α → ℝ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hT : 0 ≤ T) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2)
    (hdelta : ∀ a ∈ F, ∀ x, |delta a x| ≤ T)
    (hcover : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → delta a x ≠ 0 →
      ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      μ.average (fun x => weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
  have hpoint (x : α) :
      (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
    let Fx := F.filter (fun a => weight a x ≠ 0 ∧ delta a x ≠ 0)
    have heq : (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) =
        ∑ a ∈ Fx, columnReciprocalWeight a.1 * (weight a x * |delta a x|) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · rcases not_and_or.mp ha with hw | hd
        · simp only [not_not] at hw
          rw [hw, zero_mul, mul_zero]
        · simp only [not_not] at hd
          rw [hd, abs_zero, mul_zero, mul_zero]
    rw [heq]
    calc
      _ ≤ ∑ a ∈ Fx, T * (columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) := by
        apply sum_le_sum
        intro a ha
        have haF := (mem_filter.mp ha).1
        have hb := mul_le_mul (hpad a haF x) (hdelta a haF x)
          (abs_nonneg _) (le_trans (hw a haF x) (hpad a haF x))
        calc
          _ ≤ columnReciprocalWeight a.1 *
              (retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 * T) :=
            mul_le_mul_of_nonneg_left hb (columnReciprocalWeight_nonneg _)
          _ = _ := by ring
      _ = T * ∑ a ∈ Fx, columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (good_retained_word_sum P Q Fx decode u eligible g L K A extra next (origin x)
          hL hK hA hu hmass (fun a ha => hsingle a (mem_filter.mp ha).1)
          (fun a ha => hcover a (mem_filter.mp ha).1 x
            (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)) hT
  calc
    _ = μ.average (fun x => ∑ a ∈ F,
        columnReciprocalWeight a.1 * (weight a x * |delta a x|)) := by
      simp only [FiniteLaw.average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := (μ.average_mono hpoint).trans_eq (μ.average_const _)

end TwoPointCorrelations
end MBoundsGoodWeightedDifferenceSum

section MBoundsTraceErrorAbsorption
namespace TwoPointCorrelations

open Filter

lemma eventually_trace_exceptional_cost :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) ≤ 1 := by
  have hgrow := (tendsto_rpow_atTop (show 0 < (1 / 100 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 110)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hgrow] with L hL hgrow
  have hLp : 0 < L := by linarith
  have hpower : L * L ^ (1 / 100 : ℝ) = L ^ (101 / 100 : ℝ) := by
    rw [show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num,
      Real.rpow_add hLp, Real.rpow_one]
  have hlarge : 110 * L ≤ L ^ (101 / 100 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hgrow hLp.le
    rw [hpower] at hb
    linarith
  have hs : Real.exp (-L ^ (21 / 20 : ℝ)) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hthree : (3 : ℝ) ≤ Real.exp (2 * L) := by
    apply le_trans (show (3 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (108 * L) * (Real.exp (-L ^ (101 / 100 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (Real.exp_pos _).le
    _ = 3 * Real.exp (108 * L - L ^ (101 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ 3 * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ Real.exp (2 * L) * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma trace_base_double_absorbs_one (J k : ℕ) (K W : ℝ)
    (hJ : 1 ≤ J) (hk : 1 ≤ k) (hK : 1 ≤ K) (hW : 1 ≤ W) :
    1 + (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) ≤
      (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  let b := Real.exp 150 * Real.sqrt W
  have hb : 1 ≤ b := by
    have he : (1 : ℝ) ≤ Real.exp 150 := Real.one_le_exp (by norm_num)
    have hw : (1 : ℝ) ≤ Real.sqrt W := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
    exact one_le_mul_of_one_le_of_one_le he hw
  have hA : 1 ≤ (K * b ^ J) ^ (2 * k) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hb))
  have ht : 2 ≤ (2 : ℝ) ^ (J * (2 * k)) := by
    have hn : 1 ≤ J * (2 * k) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hn
  calc
    _ = 1 + (K * b ^ J) ^ (2 * k) := rfl
    _ ≤ 2 * (K * b ^ J) ^ (2 * k) := by linarith
    _ ≤ 2 ^ (J * (2 * k)) * (K * b ^ J) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]
      congr 1
      dsimp [b]
      simp only [mul_pow]
      ring

theorem eventually_trace_absorption :
    ∀ᶠ L : ℝ in atTop, ∀ (J k : ℕ) (K W M : ℝ),
      1 ≤ J → 1 ≤ k → 1 ≤ K → 1 ≤ W →
      M ≤ Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) →
      M ≤ (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_trace_exceptional_cost] with L herr
  intro J k K W M hJ hk hK hW hM
  exact (hM.trans (add_le_add herr le_rfl)).trans (trace_base_double_absorbs_one J k K W hJ hk hK hW)

end TwoPointCorrelations
end MBoundsTraceErrorAbsorption

section MWalksManyUnlitCatalog
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_many_unlit_catalog {I : Type*} [Fintype I]
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (E : I → ℕ) (H : ℝ) (weight : I → ℝ),
      (∀ i, 0 ≤ weight i) →
      (∑ i, weight i) ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      (∀ i, L ^ (1 / 50 : ℝ) ≤ 2 * E i) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ i, weight i * (H⁻¹) ^ E i) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_decay C hC] with L hdecay
  intro E H weight hw hsum hE hH
  let scale := Real.exp (C * L * (Real.log L) ^ 2)
  let target := Real.exp (-L ^ (101 / 100 : ℝ))
  have hscale : 0 < scale := Real.exp_pos _
  have htarget : 0 ≤ target / scale := by positivity
  have hi (i : I) : (H⁻¹) ^ E i ≤ target / scale := by
    apply (le_div_iff₀ hscale).mpr
    simpa only [mul_comm] using hdecay (E i) H (hE i) hH
  calc
    _ ≤ ∑ i, weight i * (target / scale) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i))
    _ = (∑ i, weight i) * (target / scale) := (sum_mul _ _ _).symm
    _ ≤ scale * (target / scale) := mul_le_mul_of_nonneg_right hsum htarget
    _ = target := mul_div_cancel₀ _ hscale.ne'

theorem eventually_many_unlit_designations {I ι τ : Type*}
    [Fintype I] [Fintype ι] [Fintype τ] [DecidableEq ι]
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (label : I → τ → ι) (U : I → Finset τ)
      (H : ℝ) (weight : I → ℝ),
      (∀ i, U i ⊆ nonsingletonSlots (label i)) →
      (∀ i, L ^ (1 / 50 : ℝ) < (U i).card) →
      (∀ i, 0 ≤ weight i) →
      (∑ i, weight i) ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ i, weight i * (H⁻¹) ^
        (∑ a ∈ nonsingletonLabels (label i),
          extraReciprocalExponent (litOccurrences (label i) (designationLit (U i)) a).card
            (unlitOccurrences (label i) (designationLit (U i)) a).card)) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_catalog (I := I) C hC] with L h
  intro label U H weight hU hlarge hw hsum hH
  apply h _ H weight hw hsum ?_ hH
  intro i
  have he := designation_card_le_twice_extra (label i) (U i) (hU i)
  have he' : ((U i).card : ℝ) ≤ 2 *
      (∑ a ∈ nonsingletonLabels (label i),
        extraReciprocalExponent (litOccurrences (label i) (designationLit (U i)) a).card
          (unlitOccurrences (label i) (designationLit (U i)) a).card) := by exact_mod_cast he
  exact (hlarge i).le.trans he'

end TwoPointCorrelations
end MWalksManyUnlitCatalog

section MBoundsFiniteDesignationSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma designation_catalog_weight {I τ : Type*} [DecidableEq I] [Fintype τ]
    (F : Finset I) (allowed : I → Finset (Finset τ)) (weight : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∑ a ∈ F.sigma allowed, weight a.1) ≤
      (2 : ℝ) ^ Fintype.card τ * ∑ i ∈ F, weight i := by
  rw [sum_sigma]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hc : (allowed i).card ≤ 2 ^ Fintype.card τ := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  simp only [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i)

theorem eventually_many_unlit_finsets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Type) [DecidableEq I] (F : Finset I)
      (E : I → ℕ) (H : ℝ) (weight : I → ℝ),
      (∀ i ∈ F, 0 ≤ weight i) →
      (∑ i ∈ F, weight i) ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      (∀ i ∈ F, L ^ (1 / 50 : ℝ) ≤ 2 * E i) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ i ∈ F, weight i * (H⁻¹) ^ E i) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_decay C hC] with L hdecay
  intro I _ F E H weight hw hmass hE hH
  let scale := Real.exp (C * L * (Real.log L) ^ 2)
  let target := Real.exp (-L ^ (101 / 100 : ℝ))
  have hs : 0 < scale := Real.exp_pos _
  have hi (i) (hmem : i ∈ F) : (H⁻¹) ^ E i ≤ target / scale := by
    apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm] using hdecay (E i) H (hE i hmem) hH
  calc
    _ ≤ ∑ i ∈ F, weight i * (target / scale) :=
      sum_le_sum (fun i hmem => mul_le_mul_of_nonneg_left (hi i hmem) (hw i hmem))
    _ = (∑ i ∈ F, weight i) * (target / scale) := (sum_mul _ _ _).symm
    _ ≤ scale * (target / scale) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := mul_div_cancel₀ _ hs.ne'

end TwoPointCorrelations
end MBoundsFiniteDesignationSum

section MWalksManyUnlitNumericalWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def largeUnlitCatalog {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) :
    Finset (Σ _w : Fin R → SignedStep, Finset (Fin R × Fin J)) :=
  F.sigma (fun w => (nonsingletonSlots (label w)).powerset.filter
    (fun U => L ^ (1 / 50 : ℝ) < (U.card : ℝ)))

noncomputable def designationExtra {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) : ℕ :=
  ∑ a ∈ nonsingletonLabels label,
    extraReciprocalExponent (litOccurrences label (designationLit U) a).card
      (unlitOccurrences label (designationLit U) a).card

lemma twice_designationExtra {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) :
    U.card ≤ 2 * designationExtra label U :=
  designation_card_le_twice_extra label U hU

theorem eventually_many_unlit_numerical_words (C Couter Csingle : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Couter) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J T S : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ outer → outer ≤ Real.exp (Couter * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ a ∈ largeUnlitCatalog F label L,
        (crudeTraceWeight R S (fun i => (a.1 i).padding) L outer *
          ∏ p ∈ wordDivisorPrimeSupport (List.ofFn a.1), (p : ℝ)⁻¹) *
            (H⁻¹) ^ designationExtra (label a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  let K := Couter + Csingle + 408 + 14 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_many_unlit_finsets K hK] with L hL hlog hdecay
  intro R J T S ι _ _ P Q F label outer H hR hRscale hS hextpos hext hslots hT hRpoly
    hP hQ hactual ht hq htP hqQ hd hpad hH
  let weight (w : Fin R → SignedStep) :=
    crudeTraceWeight R S (fun i => (w i).padding) L outer *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹
  have hw (w : Fin R → SignedStep) : 0 ≤ weight w := by
    exact mul_nonneg
      (crudeTraceWeight_nonneg R S _ L outer (by linarith) hextpos) (by positivity)
  apply hdecay _ (largeUnlitCatalog F label L) (fun a => designationExtra (label a.1) a.2)
    H (fun a => weight a.1) (fun a _ => hw a.1) ?_ ?_ hH
  · apply (designation_catalog_weight F _ weight hw).trans
    have hbound := crude_trace_catalog_exp_bound R T (S + R * J) P Q F L C Couter Csingle
      outer hR hL hlog hRscale hC hCe hS hext hslots hT hRpoly hP hQ
      hactual ht hq htP hqQ hd hpad
    convert hbound using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp [weight, crudeTraceWeight]
    simp only [Fintype.card_prod, Fintype.card_fin, pow_add]
    ring
  · intro a ha
    have ha' := (mem_sigma.mp ha).2
    obtain ⟨hU, hlarge⟩ := mem_filter.mp ha'
    have hsub := mem_powerset.mp hU
    have he := twice_designationExtra (label a.1) a.2 hsub
    have he' : (a.2.card : ℝ) ≤ 2 * designationExtra (label a.1) a.2 := by exact_mod_cast he
    exact hlarge.le.trans he'

end TwoPointCorrelations
end MWalksManyUnlitNumericalWords

section MWalksProhibitedPrimeEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace PrimeWordEncoding

variable {R T : ℕ} {P Q : Finset ℕ}

def Prohibited (e : PrimeWordEncoding R T P Q) (h s J : ℕ)
    (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
  Function.Injective (fun z => (e.2.2.1 z).val) ∧
  ForwardProhibited h s supply e.decode ∧
  (∀ a ∈ e.decode, Squarefree a.tuple) ∧
  (∀ a ∈ e.decode, a.tuple.primeFactors.card = J) ∧
  (∀ p j, TuplePrimeAt e.decode p j → ¬p ∣ h ∧ ∀ a ∈ e.decode, ¬p ∣ a.padding)

theorem covers_prohibited (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hw : ForwardProhibited h s supply (List.ofFn w))
    (hJ : ∀ i, (w i).tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt (List.ofFn w) p j →
      ¬p ∣ h ∧ ∀ a ∈ List.ofFn w, ¬p ∣ a.padding) :
    ∃ e : PrimeWordEncoding R T P Q, e.Prohibited h s J supply ∧
      e.decode = List.ofFn w ∧
      e.weight = ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨e, he, hc, hi, hinj, hweight⟩ := covers w hT ht hq hP hQ hd
  refine ⟨e, ⟨hc, hi, hinj, ?_⟩, he, hweight⟩
  rw [he]
  refine ⟨hw, ?_, ?_, hsupport⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ht i
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hJ i

end PrimeWordEncoding

end TwoPointCorrelations
end MWalksProhibitedPrimeEncoding

section MBoundsEncodedBadSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem encoded_prohibited_sum_le (R T h s J : ℕ) (P Q : Finset ℕ)
    (supply : ℕ → ℕ → Prop)
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ e : PrimeWordEncoding R T P Q,
      if e.Prohibited h s J supply then e.weight else 0) ≤
      (∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        c.badReciprocalCost (primeHarmonicMass P) (primeHarmonicMass Q)) *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  rw [Fintype.sum_sigma]
  rw [sum_mul]
  apply sum_le_sum
  intro n _
  rw [Fintype.sum_sigma]
  rw [sum_mul]
  apply sum_le_sum
  intro c _
  rw [Fintype.sum_prod_type]
  by_cases hc : c.KindConsistent
  · by_cases hi : c.RowInjective
    · rw [sum_comm]
      let E (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) : Prop :=
        PrimeWordEncoding.Prohibited ⟨n, c, a, b⟩ h s J supply
      have hE : ∀ a b, E a b →
          let w := c.numericalWord (joinCoordinates c.tupleClasses
            (fun z => (a z).val) (fun z => (b z).val))
          Function.Injective (fun z => (a z).val) ∧
          ForwardProhibited h s supply w ∧
          (∀ t ∈ w, Squarefree t.tuple) ∧
          (∀ t ∈ w, t.tuple.primeFactors.card = J) ∧
          (∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ t ∈ w, ¬p ∣ t.padding) := by
        intro a b he
        exact he.2.2
      have hb := c.prohibited_fiber_reciprocal_bound hc hi P Q E hE
        hP hVP H B hH hB hlo hhi
      have heq : (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
          ∑ a : c.tupleClasses → P,
            if PrimeWordEncoding.Prohibited ⟨n, c, a, b⟩ h s J supply
              then PrimeWordEncoding.weight ⟨n, c, a, b⟩ else 0) =
          ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
            ∑ a : c.tupleClasses → P, if E a b then
              (∏ i, ((a i).val : ℝ)⁻¹) * ∏ j, ((b j).val : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        dsimp only [E, PrimeWordEncoding.weight]
        rw [reciprocal_product_join]
      rw [heq]
      exact hb
    · have he (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
          ¬PrimeWordEncoding.Prohibited ⟨n, c, a, b⟩ h s J supply := fun he => hi he.2.1
      simp only [he, ite_false, sum_const_zero]
      exact mul_nonneg (c.badReciprocalCost_nonneg
        (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))
        (by positivity)
  · have he (a : c.tupleClasses → P)
        (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
        ¬PrimeWordEncoding.Prohibited ⟨n, c, a, b⟩ h s J supply := fun he => hc he.1
    simp only [he, ite_false, sum_const_zero]
    exact mul_nonneg (c.badReciprocalCost_nonneg
      (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))
      (by positivity)

theorem bounded_encoded_prohibited_sum_le (T h s J : ℕ) (P Q : Finset ℕ)
    (supply : ℕ → ℕ → Prop)
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ R : Fin (s + 1), ∑ e : PrimeWordEncoding R.val T P Q,
      if e.Prohibited h s J supply then e.weight else 0) ≤
      badCatalogCost s T (primeHarmonicMass P) (primeHarmonicMass Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  unfold badCatalogCost
  rw [sum_mul]
  exact sum_le_sum (fun R _ => encoded_prohibited_sum_le R.val T h s J P Q supply
    hP hVP H B hH hB hlo hhi)

end TwoPointCorrelations
end MBoundsEncodedBadSum

section MWalksProhibitedCatalogEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma decodeStep_injective {pairs : Finset (ℕ × ℕ)} :
    Function.Injective (decodeStep (pairs := pairs)) := by
  intro a b h
  apply Prod.ext
  · exact congrArg SignedStep.forward h
  · apply Subtype.ext
    exact Prod.ext (congrArg SignedStep.tuple h) (congrArg SignedStep.padding h)

lemma decodeStepWord_injective {pairs : Finset (ℕ × ℕ)} {s : ℕ} :
    Function.Injective (decodeStepWord (pairs := pairs) (s := s)) := by
  rintro ⟨m, a⟩ ⟨n, b⟩ h
  have hm : m = n := by
    apply Fin.ext
    simpa only [decodeStepWord_length] using congrArg List.length h
  subst n
  have hab : a = b := by
    funext i
    apply decodeStep_injective
    exact congrFun (List.ofFn_injective h) i
  cases hab
  rfl

lemma prohibitedCatalog_decode_injective (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    Function.Injective (fun c : ProhibitedCatalog pairs h s => decodeStepWord c.val) := by
  intro a b hab
  exact Subtype.ext (decodeStepWord_injective hab)

theorem prohibitedCatalog_has_encoding (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ)
    (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h)
    (c : ProhibitedCatalog pairs h s) :
    ∃ e : PrimeWordEncoding c.val.1.val (s * (J + M)) P Q,
      e.Prohibited h s J (fun d q => (d, q) ∈ pairs) ∧
      e.decode = decodeStepWord c.val ∧
      e.weight = ∏ p ∈ wordDivisorPrimeSupport (decodeStepWord c.val), (p : ℝ)⁻¹ := by
  let w : Fin c.val.1.val → SignedStep := fun i => decodeStep (c.val.2 i)
  have hw (i : Fin c.val.1.val) : ((w i).tuple, (w i).padding) ∈ pairs :=
    (c.val.2 i).2.property
  have hpairs (a : SignedStep) (ha : a ∈ List.ofFn w) : (a.tuple, a.padding) ∈ pairs := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hw i
  have hT : Fintype.card (ActualPrimeSlot w) ≤ s * (J + M) := by
    apply (actualPrimeSlot_card_le w J M (fun i => (hJ _ (hw i)).le)
      (fun i => hM _ (hw i))).trans
    exact Nat.mul_le_mul_right (J + M) (Nat.le_of_lt_succ c.val.1.isLt)
  apply PrimeWordEncoding.covers_prohibited w hT
    (fun i => ht _ (hw i)) (fun i => hq _ (hw i))
    (fun i => hP _ (hw i)) (fun i => hQ _ (hw i))
    (fun i j => hd.mono (hP _ (hw i)) (hQ _ (hw j))) h s J _ c.property.1
    (fun i => hJ _ (hw i))
  intro p j hp
  obtain ⟨hpprime, a, ha, hpa⟩ := hp
  have hapairs := hpairs a (List.mem_of_getElem? ha)
  have hpP : p ∈ P := hP _ hapairs (hpprime.mem_primeFactors hpa (ht _ hapairs).ne_zero)
  refine ⟨hh p hpP, ?_⟩
  intro b hb hpb
  have hbpairs := hpairs b hb
  have hpQ : p ∈ Q := hQ _ hbpairs (hpprime.mem_primeFactors hpb (hq _ hbpairs).ne_zero)
  exact disjoint_left.mp hd hpP hpQ

theorem prohibitedCatalog_reciprocal_sum_le_encodings
    (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ) (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h) :
    (∑ c : ProhibitedCatalog pairs h s,
      ∏ p ∈ wordDivisorPrimeSupport (decodeStepWord c.val), (p : ℝ)⁻¹) ≤
      ∑ R : Fin (s + 1), ∑ e : PrimeWordEncoding R.val (s * (J + M)) P Q,
        if e.Prohibited h s J (fun d q => (d, q) ∈ pairs) then e.weight else 0 := by
  let F := (univ : Finset (ProhibitedCatalog pairs h s)).image (fun c => decodeStepWord c.val)
  let C := (R : Fin (s + 1)) × PrimeWordEncoding R.val (s * (J + M)) P Q
  let decode : C → List SignedStep := fun e => e.2.decode
  let weight (w : List SignedStep) : ℝ := ∏ p ∈ wordDivisorPrimeSupport w, (p : ℝ)⁻¹
  let cost (e : C) : ℝ :=
    if e.2.Prohibited h s J (fun d q => (d, q) ∈ pairs) then e.2.weight else 0
  have hsum : (∑ c : ProhibitedCatalog pairs h s, weight (decodeStepWord c.val)) =
      ∑ w ∈ F, weight w := by
    symm
    exact sum_image (fun a _ b _ hab => prohibitedCatalog_decode_injective pairs h s hab)
  have hcost (e : C) : 0 ≤ cost e := by
    dsimp only [cost]
    split_ifs
    · exact e.2.weight_nonneg
    · exact le_rfl
  have hcover (w : List SignedStep) (hw : w ∈ F) :
      ∃ e : C, decode e = w ∧ weight w ≤ cost e := by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hw
    obtain ⟨e, he, hdecode, hweight⟩ :=
      prohibitedCatalog_has_encoding pairs P Q h s J M ht hq hJ hM hP hQ hd hh c
    refine ⟨⟨c.val.1, e⟩, hdecode, ?_⟩
    dsimp only [cost, weight]
    rw [ite_eq_left he, hweight]
  rw [hsum]
  exact (finite_decoding_weight_bound F decode weight cost hcost hcover).trans_eq
    (Fintype.sum_sigma cost)

theorem prohibitedCatalog_reciprocal_bound
    (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ) (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h)
    (hprime : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ c : ProhibitedCatalog pairs h s,
      ∏ p ∈ wordDivisorPrimeSupport (decodeStepWord c.val), (p : ℝ)⁻¹) ≤
      badCatalogCost s (s * (J + M)) (primeHarmonicMass P) (primeHarmonicMass Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) :=
  (prohibitedCatalog_reciprocal_sum_le_encodings pairs P Q h s J M
    ht hq hJ hM hP hQ hd hh).trans
    (bounded_encoded_prohibited_sum_le (s * (J + M)) h s J P Q
      (fun d q => (d, q) ∈ pairs) hprime hVP H B hH hB hlo hhi)

end TwoPointCorrelations
end MWalksProhibitedCatalogEncoding

section MWalksProhibitedDensity
namespace TwoPointCorrelations

open Finset
open scoped Classical

structure ProhibitedPrimeFamily (h J M : ℕ) where
  P : Finset ℕ
  Q : Finset ℕ
  pairs : Finset (ℕ × ℕ)
  primeP : ∀ p ∈ P, p.Prime
  primeQ : ∀ p ∈ Q, p.Prime
  disjoint : Disjoint P Q
  excluded : ∀ p ∈ P, ¬p ∣ h
  tuple_squarefree : ∀ dq ∈ pairs, Squarefree dq.1
  padding_squarefree : ∀ dq ∈ pairs, Squarefree dq.2
  tuple_card : ∀ dq ∈ pairs, dq.1.primeFactors.card = J
  padding_card : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M
  tuple_pool : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P
  padding_pool : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q

namespace ProhibitedPrimeFamily

variable {h J M : ℕ} (F : ProhibitedPrimeFamily h J M)

lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp

lemma whole_squarefree (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)

lemma support_subset (s : ℕ) (c : ProhibitedCatalog F.pairs h s) :
    wordDivisorPrimeSupport (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hdq := c.property.1.2.2.1 a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hpa
  rcases hpa with hpa | hpa
  · exact mem_union_right _ (F.padding_pool _ hdq hpa)
  · exact mem_union_left _ (F.tuple_pool _ hdq hpa)

noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => uniformResidueLaw B p.val (F.prime p).pos (hB _ p.property))

def deletedEvent (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) : Prop :=
  ∃ c : ProhibitedCatalog F.pairs h s,
    ResiduePositiveWord (fun p : ↥(F.P ∪ F.Q) => p.val) h (decodeStepWord c.val)
      (fun p => ((x p).val : ZMod p.val))

lemma deletedEvent_iff (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    F.deletedEvent s B x ↔ ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs) n := by
  apply prohibited_residue_catalog_iff (fun p : ↥(F.P ∪ F.Q) => p.val) F.pairs h s _ n hn
    F.whole_squarefree
  intro c q hq
  exact ⟨⟨q, F.support_subset s c hq⟩, rfl⟩

theorem probability_bound (s B H : ℕ)
    (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B)
    (hVP : 1 ≤ primeHarmonicMass F.P) (hH : 0 < H) (hBone : 1 ≤ B)
    (hlo : ∀ p ∈ F.P, H ≤ p) :
    (F.residueLaw B hB).probability (F.deletedEvent s B) ≤
      badCatalogCost s (s * (J + M)) (primeHarmonicMass F.P) (primeHarmonicMass F.Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  have hc : ∀ c : ProhibitedCatalog F.pairs h s,
      ∀ q ∈ wordDivisorPrimeSupport (decodeStepWord c.val),
      ∃ p : ↥(F.P ∪ F.Q), p.val = q := by
    intro c q hq
    exact ⟨⟨q, F.support_subset s c hq⟩, rfl⟩
  exact (prohibited_residue_probability_le_catalog B (fun p : ↥(F.P ∪ F.Q) => p.val)
    Subtype.val_injective (fun p => (F.prime p).pos) (fun p => hB _ p.property)
    F.pairs h s hc).trans
      (prohibitedCatalog_reciprocal_bound F.pairs F.P F.Q h s J M
        F.tuple_squarefree F.padding_squarefree F.tuple_card F.padding_card
        F.tuple_pool F.padding_pool F.disjoint F.excluded F.primeP hVP
        H B hH hBone hlo (fun p hp => hB p (mem_union_left _ hp)))

end ProhibitedPrimeFamily

open Filter

theorem eventually_prohibited_density (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h s J M B H : ℕ) (F : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B),
      1 ≤ s → (s : ℝ) ≤ L ^ (1 / 10 : ℝ) →
      ((s * (J + M) : ℕ) : ℝ) ≤ C * s * Real.log L →
      1 ≤ primeHarmonicMass F.P →
      primeHarmonicMass F.P ≤ L ^ (2 : ℕ) → primeHarmonicMass F.Q ≤ L ^ (2 : ℕ) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → 1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ F.P, H ≤ p) →
      (F.residueLaw B hB).probability (F.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [eventually_badCatalog_decay C hC] with L hdecay
  intro h s J M B H F hB hs hsupper hslots hVP hPupper hQupper hH hBone hBupper hlo
  have hHpos : 0 < H := by
    exact_mod_cast (Real.exp_pos _).trans_le hH
  exact hdecay s (s * (J + M)) (primeHarmonicMass F.P) (primeHarmonicMass F.Q)
    H B ((F.residueLaw B hB).probability (F.deletedEvent s B)) hs hsupper hslots
    (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity)
    hPupper hQupper hH (by exact_mod_cast hBone) hBupper
    (F.probability_bound s B H hB hVP hHpos hBone hlo)

end TwoPointCorrelations
end MWalksProhibitedDensity

section MBoundsPrimeResidueLift
namespace TwoPointCorrelations.ProhibitedPrimeFamily

open Finset
open scoped Classical

theorem exists_residue_origin {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : ℤ, ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply exists_common_integer_residue (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))

noncomputable def residueOrigin {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℤ :=
  (data.exists_residue_origin x).choose

lemma residueOrigin_spec {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (data.residueOrigin x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.exists_residue_origin x).choose_spec p

lemma residueOrigin_divisibility {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : ℤ) :
    (p.val : ℤ) ∣ data.residueOrigin x + offset ↔
      (p.val : ℤ) ∣ (x p).val + offset := by
  exact (residue_offset_divisibility _ _ _ (data.residueOrigin_spec x p)).trans
    (residue_offset_divisibility ((x p).val : ZMod p.val) ((x p).val : ℤ) offset
      (by simp)).symm

noncomputable def residueValue {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (f : ℤ → ℝ) (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ := f (data.residueOrigin x)

theorem residueValue_eq_of_lift {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m)
    (x : ↥(data.P ∪ data.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(data.P ∪ data.Q), p.val ∈ data.Q →
      (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    data.residueValue f x = f n := by
  apply hf
  intro q hq
  let p : ↥(data.P ∪ data.Q) := ⟨q, mem_union_right _ hq⟩
  exact (data.residueOrigin_spec x p).trans (hn p hq).symm

theorem residueValue_independent_tuple {h J M B : ℕ} {τ : Type*} [Fintype τ]
    (data : ProhibitedPrimeFamily h J M) (label : τ → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue f x = data.residueValue f y := by
  apply hf
  intro q hq
  let p : ↥(data.P ∪ data.Q) := ⟨q, mem_union_right _ hq⟩
  have hp : p ∉ univ.image label := by
    intro hp
    exact disjoint_left.mp data.disjoint (hlabel p hp) hq
  rw [data.residueOrigin_spec x p, data.residueOrigin_spec y p, hxy p hp]

end TwoPointCorrelations.ProhibitedPrimeFamily
end MBoundsPrimeResidueLift

section MBoundsResidueLawUniform
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniformResidue_product_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (F : (∀ i, ZMod (p i)) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => F (fun i => (x i).val)) = uniformAverage F := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  rw [μ.average_fibers (fun x i => ((x i).val : ZMod (p i))) F]
  have hprob (y : ∀ i, ZMod (p i)) :
      μ.probability (fun x => (fun i => ((x i).val : ZMod (p i))) = y) =
        ∏ i, (p i : ℝ)⁻¹ := by
    have he : (fun x : ι → Fin B => (fun i => ((x i).val : ZMod (p i))) = y) =
        (fun x => ∀ i, ((x i).val : ZMod (p i)) = y i) := by
      funext x
      exact propext funext_iff
    rw [he]
    dsimp only [μ]
    rw [FiniteLaw.independent_probability_all
      (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
      (fun i (x : Fin B) => (x.val : ZMod (p i)) = y i)]
    apply prod_congr rfl
    intro i _
    exact uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i) (y i)
  simp only [hprob, uniformAverage, Fintype.card_pi, ZMod.card, Nat.cast_prod,
    div_eq_mul_inv, ← prod_inv_distrib, ← mul_sum]
  ring

local instance residuePrime_neZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩

theorem ProhibitedPrimeFamily.residue_average_uniform {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ p : ↥(data.P ∪ data.Q), ZMod p.val) → ℝ) :
    (data.residueLaw B hB).average (fun x => F (fun p => (x p).val)) = uniformAverage F := by
  exact uniformResidue_product_average B (fun p : ↥(data.P ∪ data.Q) => p.val)
    (fun p => (data.prime p).pos) (fun p => hB _ p.property) F

end TwoPointCorrelations
end MBoundsResidueLawUniform

end DyadicChowlaOai007
