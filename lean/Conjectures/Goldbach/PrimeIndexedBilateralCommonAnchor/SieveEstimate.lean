import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveWeights
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveModel
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveBoxes
import Mathlib

open Finset
open scoped Classical

namespace BilateralAnchor

/-- Separate avoidance of the shifted long forms from avoidance of each
step form at its own threshold. -/
theorem atom_empty (z : ℝ) (x : Fin 6 → ℤ) (b : Fin 20 → ℤ)
    (hb : ∀ j, b (atomIndex j) = 0) (F : Finset (Fin 20))
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) :
    ((atomPrimes z).filter fun p : ℕ => ∃ i ∈ atomRows F d p,
      (p : ℤ) ∣ (b i + ∑ k, boxCoeffs i k * x k)) = ∅ ↔
    ((∀ i ∈ F, ((atomPrimes z).filter fun p : ℕ => 3 < p ∧
      (p : ℤ) ∣ (b i + ∑ k, boxCoeffs i k * x k)) = ∅) ∧
     ∀ j : Fin 8, ((atomPrimes (d j)).filter fun p : ℕ => (p : ℤ) ∣ atomStep j x) = ∅) := by
  have hstep (j : Fin 8) :
      b (atomIndex j) + ∑ k, boxCoeffs (atomIndex j) k * x k = atomStep j x := by
    rw [hb, zero_add]
    rfl
  simp only [filter_eq_empty_iff]
  constructor
  · intro h
    constructor
    · rintro i hi p hp ⟨h3,he⟩
      exact h hp ⟨i, mem_union_left _ (by rwa [ite_eq_left h3]), he⟩
    · intro j p hp he
      obtain ⟨hprime,hp'⟩ := mem_atomPrimes.mp hp
      refine h (mem_atomPrimes.mpr ⟨hprime, hp'.trans (hd j)⟩) ⟨atomIndex j, ?_, ?_⟩
      · exact mem_union_right _ (mem_image.mpr
          ⟨j, mem_filter.mpr ⟨mem_univ j, hp'⟩, rfl⟩)
      · rwa [hstep]
  · rintro ⟨hF,hs⟩ p hp ⟨i,hi,he⟩
    rw [atomRows, mem_union] at hi
    rcases hi with hi|hi
    · split at hi
      next h3 => exact hF i hi hp ⟨h3, he⟩
      next => exact notMem_empty _ hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [hstep] at he
      exact hs j (mem_atomPrimes.mpr ⟨(mem_atomPrimes.mp hp).1, (mem_filter.mp hj).2⟩) he

private theorem atom_empty_ite {ι κ : Type*} [Fintype κ]
    {P : Prop} {Q : ι → Prop} {R : κ → Prop}
    [Decidable P] [DecidablePred Q] [DecidablePred R] {F : Finset ι}
    (h : P ↔ (∀ i ∈ F, Q i) ∧ (∀ j, R j)) :
    (if P then (1 : ℝ) else 0) =
      (∏ i ∈ F, if Q i then (1 : ℝ) else 0) * ∏ j, if R j then (1 : ℝ) else 0 := by
  by_cases hp : P
  · obtain ⟨hq,hr⟩ := h.mp hp
    rw [ite_eq_left hp, prod_eq_one (fun i hi => ite_eq_left (hq i hi)),
      prod_eq_one (fun j _ => ite_eq_left (hr j)), one_mul]
  · rw [ite_eq_right hp]
    by_cases hq : ∀ i ∈ F, Q i
    · have hn : ¬∀ j, R j := fun hr => hp (h.mpr ⟨hq,hr⟩)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]
    · obtain ⟨i,hi,hnot⟩ := not_forall₂.mp hq
      rw [prod_eq_zero hi (ite_eq_right hnot), zero_mul]

/-- Multiplicative form of the simultaneous avoidance indicator. -/
theorem atom_empty_prod (z : ℝ) (x : Fin 6 → ℤ) (b : Fin 20 → ℤ)
    (hb : ∀ j, b (atomIndex j) = 0) (F : Finset (Fin 20))
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) :
    (if ((atomPrimes z).filter fun p : ℕ => ∃ i ∈ atomRows F d p,
      (p : ℤ) ∣ (b i + ∑ k, boxCoeffs i k * x k)) = ∅ then (1 : ℝ) else 0) =
    (∏ i ∈ F, if ((atomPrimes z).filter fun p : ℕ => 3 < p ∧
      (p : ℤ) ∣ (b i + ∑ k, boxCoeffs i k * x k)) = ∅ then (1 : ℝ) else 0) *
    ∏ j : Fin 8, if ((atomPrimes (d j)).filter fun p : ℕ =>
      (p : ℤ) ∣ atomStep j x) = ∅ then (1 : ℝ) else 0 := by
  apply atom_empty_ite
  exact atom_empty z x b hb F d hd

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {Q : ℕ} [NeZero Q]

/-- Evaluation on the lattice recovers the original product of integer weights. -/
theorem atomLocalSum_eq (R z : ℝ) (n : ℕ) (hz : 50 ≤ z) (hR : z ≤ R)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (hQ : sievePrimes Q (atomPrimes R))
    (b : Fin 20 → ℤ) (hb : ∀ j, b (atomIndex j) = 0)
    (F : Finset (Fin 20)) (hF : ∀ i ∈ F, i.val < 12)
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) (K : Finset (Fin 6 → ℤ)) :
    atomLocalSum Q R z n b F (atomRows F d) K = atomIntSum R z n b F d K := by
  unfold atomLocalSum atomIntSum sieveSum atomSmallNorm
  rw [← atomWeight_norm R z n hz hR hn F hF d hd, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [atomFamily_int R z n hQ b F x,atomUnion_int (hQ.mono (atomPrimes_mono hR)) b _ x,
    atom_empty_prod z x b hb F d hd]
  simp only [atomWeight,atomStepWeight,prod_mul_distrib,prod_const]
  ring

theorem atom_card_twelve (F : Finset (Fin 20)) (hF : ∀ i ∈ F, i.val < 12) :
    F.card ≤ 12 := by
  have h : F.image Fin.val ⊆ range 12 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hF j hj)
  simpa only [card_image_of_injective _ Fin.val_injective,card_range] using card_le_card h

/-- Integer version of the finite-model estimate. The bulk factor depends on
the large-prime rows but is independent of all eight step thresholds. -/
theorem atomIntSum_estimate [MeasurableSpace (Fin 6 → ZMod Q)]
    [MeasurableSingletonClass (Fin 6 → ZMod Q)]
    (R z : ℝ) (n k : ℕ) (hk : Even k) (hz : 50 ≤ z) (hR : z ≤ R)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (hQ : sievePrimes Q (atomPrimes R))
    (b : Fin 20 → ℤ) (hb : ∀ j, b (atomIndex j) = 0)
    (F : Finset (Fin 20)) (hF : ∀ i ∈ F, i.val < 12)
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) (K : Finset (Fin 6 → ℤ)) (D : ℝ) (hD : 0 ≤ D)
    (hl : ∀ {w : (Fin 6 → ZMod Q) → ℝ} {c : ℝ}, sieveCost (Fin 6) Q w c →
      |sieveSum K w - K.card * sieveMean w| ≤ c * D) :
    |atomIntSum R z n b F d K - K.card *
      (atomBulk Q R z n b F * ∏ p ∈ atomPrimes z, atomDensity Q b p (atomRows F d p))| ≤
    atomRemainder R z k D K.card (Real.exp (20 + blockSieveError F.card)) := by
  rw [← atomLocalSum_eq R z n hz hR hn hQ b hb F hF d hd K]
  exact atomEstimate R z n k hk hz hR hQ b F (atom_card_twelve F hF) _
    (atomRows_small F d) K D hD hl

end BilateralAnchor

open Finset
namespace BilateralAnchor

noncomputable def atomPeak : ℝ :=
  ∑ m ∈ range 13, Real.exp (20 + blockSieveError m)

theorem atomPeak_nonneg : 0 ≤ atomPeak :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem atomPeak_bound {m : ℕ} (hm : m ≤ 12) :
    Real.exp (20 + blockSieveError m) ≤ atomPeak :=
  single_le_sum (f := fun j => Real.exp (20 + blockSieveError j))
    (fun _ _ => (Real.exp_pos _).le) (mem_range.mpr (by omega : m < 13))

noncomputable def atomLowPeak : ℝ := (2:ℝ)^(50*20) * Real.exp 20
noncomputable def atomConstant : ℝ := atomPeak * atomLowPeak

theorem atomConstant_nonneg : 0 ≤ atomConstant :=
  mul_nonneg atomPeak_nonneg (by unfold atomLowPeak; positivity)

/-- Alternating a family with a common bulk factor costs at most
one error per vertex set. -/
theorem atom_alternate (f g : Finset (Fin 8) → ℝ) (a b c r t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ c) (_ht : 0 ≤ t)
    (h : ∀ V, |f V - a * (b * g V)| ≤ r)
    (hg : |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1:ℝ)^V.card * g V| ≤ t) :
    |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1:ℝ)^V.card * f V| ≤
      a * (c * t) + 256 * r := by
  let S := (univ : Finset (Fin 8)).powerset
  have he : (∑ V ∈ S, (-1:ℝ)^V.card * f V) =
      a * (b * ∑ V ∈ S, (-1:ℝ)^V.card * g V) +
        ∑ V ∈ S, (-1:ℝ)^V.card * (f V - a * (b * g V)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hab hg (abs_nonneg _) (hb.trans hab)) ha
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _V ∈ S, r := by
        refine sum_le_sum fun V _ => ?_
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact h V
      _ = 256 * r := by norm_num [S,sum_const,card_powerset]

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

def atomAdmissible (K : Finset (Fin 6 → ℤ)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ {Q : ℕ} [NeZero Q] {w : (Fin 6 → ZMod Q) → ℝ} {c : ℝ},
    sieveCost (Fin 6) Q w c → |sieveSum K w - K.card * sieveMean w| ≤ c * D

theorem atom_modulus (R : ℝ) : ∃ Q : ℕ, Q ≠ 0 ∧ sievePrimes Q (atomPrimes R) := by
  refine ⟨∏ p ∈ atomPrimes R, p, prod_ne_zero_iff.mpr
    (fun p hp => (mem_atomPrimes.mp hp).1.ne_zero), fun p hp => ?_⟩
  exact ⟨(mem_atomPrimes.mp hp).1, dvd_prod_of_mem id hp⟩

theorem atomIntSum_upper (R z : ℝ) (n k : ℕ) (hk : Even k) (hz : 50 ≤ z) (hR : z ≤ R)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (b : Fin 20 → ℤ) (hb : ∀ j, b (atomIndex j) = 0)
    (F : Finset (Fin 20)) (hF : ∀ i ∈ F, i.val < 12)
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) (K : Finset (Fin 6 → ℤ))
    (D : ℝ) (hl : atomAdmissible K D) :
    atomIntSum R z n b F d K ≤ K.card * atomConstant +
      atomRemainder R z k D K.card (Real.exp (20 + blockSieveError F.card)) := by
  obtain ⟨Q,hQ,h⟩ := atom_modulus R
  let : NeZero Q := ⟨hQ⟩
  let : MeasurableSpace (Fin 6 → ZMod Q) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod Q) := ⟨fun _ => trivial⟩
  have hh := atomIntSum_estimate R z n k hk hz hR hn h b hb F hF d hd K D hl.1 hl.2
  have ha := atomBulk_bounds (h.mono (atomTailSet_sub (z := z) (n := n))) b F (by linarith) hz
  have ht := atomDensity_prod (h.mono (atomPrimes_mono hR)) b (atomRows F d)
  refine (sub_le_iff_le_add'.mp (abs_le.mp hh).2).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul (ha.2.trans (atomPeak_bound (atom_card_twelve _ hF))) ht.2 ht.1 atomPeak_nonneg)
      (Nat.cast_nonneg _)) le_rfl

theorem atomRows_empty : ∀ i ∈ cubeRows ∅, i.val < 12 := by
  simp [cubeRows]

noncomputable def atomVariable (P : ℕ) : ℝ :=
  atomConstant * ((256 * 1000 * Real.exp 20) / P)

theorem atomVariable_nonneg (P : ℕ) : 0 ≤ atomVariable P :=
  mul_nonneg atomConstant_nonneg (by positivity)

theorem atomIntSum_alternate (R z : ℝ) (P n k : ℕ) (hk : Even k)
    (hP : 50 < P) (hPz : (P:ℝ) ≤ z) (hR : z ≤ R) (hn : R ^ ((1/2 : ℝ)^n) ≤ z)
    (b : Fin 20 → ℤ) (hb : ∀ j, b (atomIndex j) = 0)
    (K : Finset (Fin 6 → ℤ)) (D : ℝ) (hl : atomAdmissible K D) :
    |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1:ℝ)^V.card *
      atomIntSum R z n b (cubeRows ∅) (atomChoice z P V) K| ≤
    K.card * atomVariable P + 256 * atomRemainder R z k D K.card
      (Real.exp (20 + blockSieveError (cubeRows ∅).card)) := by
  obtain ⟨Q,hQ,h⟩ := atom_modulus R
  let : NeZero Q := ⟨hQ⟩
  let : MeasurableSpace (Fin 6 → ZMod Q) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod Q) := ⟨fun _ => trivial⟩
  have hz : 50 ≤ z := (by exact_mod_cast hP.le : (50:ℝ) ≤ P).trans hPz
  have ha := atomBulk_bounds (h.mono (atomTailSet_sub (z := z) (n := n))) b (cubeRows ∅)
    (by linarith) hz
  have hh (V : Finset (Fin 8)) := atomIntSum_estimate R z n k hk hz hR hn h b hb
    _ atomRows_empty (atomChoice z P V) (fun j => by unfold atomChoice; split; exact le_rfl; exact hPz)
    K D hl.1 hl.2
  have ht := atomDensity_vary (h.mono (atomPrimes_mono hR)) b z P
    (fun p hp => (mem_atomPrimes.mp hp).2) hP hPz
  have he := atom_alternate _ _ _ _ _ _ _ (Nat.cast_nonneg _) ha.1
    (ha.2.trans (atomPeak_bound (atom_card_twelve _ atomRows_empty))) (by positivity) hh ht
  unfold atomVariable atomConstant atomLowPeak
  rw [mul_assoc atomPeak]
  exact he

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomLo (C H : ℕ) : ℤ := -((C+5 : ℕ) : ℤ) * H
def atomHi (C H : ℕ) : ℤ := ((C+5 : ℕ) : ℤ) * H
def atomL (C H : ℕ) := atomEdges 1 (atomLo C H)
def atomU (C H : ℕ) := atomEdges H (atomHi C H)

theorem atomJ_eq (C H : ℕ) :
    boxParamJ C H = Icc (atomLo C H) (atomHi C H) := rfl

theorem atomX_subset (C H : ℕ) : Icc (1 : ℤ) H ⊆ boxParamJ C H := by
  have hh : (H : ℤ) ≤ ((C+5 : ℕ) : ℤ) * H := by
    exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)
  intro x hx
  rw [boxParamJ, neg_mul, mem_Icc]
  rw [mem_Icc] at hx
  omega

theorem atomEdges_subset (C H : ℕ) :
    ∀ i, Icc (atomL C H i) (atomU C H i) ⊆ boxParamJ C H := by
  intro i
  fin_cases i
  · exact atomX_subset C H
  · exact atomX_subset C H
  all_goals exact Subset.rfl

theorem atomX_card (H : ℕ) : (Icc (1 : ℤ) H).card = H := by
  rw [Int.card_Icc]
  omega

theorem boxParamJ_lower (C H : ℕ) : H ≤ (boxParamJ C H).card :=
  (atomX_card H).symm.trans_le (card_le_card (atomX_subset C H))

theorem boxParamJ_card (C H : ℕ) : (boxParamJ C H).card = 2 * (C+5) * H + 1 := by
  rw [boxParamJ, Int.card_Icc, neg_mul, ← Nat.cast_mul, mul_assoc]
  omega

theorem boxParamJ_upper (C H : ℕ) (hH : 0 < H) :
    ((boxParamJ C H).card : ℝ) ≤ (2 * ((C : ℝ)+5) + 1) * H := by
  rw [boxParamJ_card]
  push_cast
  linarith only [show (1 : ℝ) ≤ H by exact_mod_cast hH]

/-- A single constant for the boundary error and the box volume. -/
noncomputable def atomSize (C : ℕ) : ℝ := 84 * (2 * ((C : ℝ)+5) + 1)^6

theorem atomSize_nonneg (C : ℕ) : 0 ≤ atomSize C := by
  unfold atomSize
  positivity

theorem atomSize_volume (C H : ℕ) (hH : 0 < H) :
    ((boxParamJ C H).card : ℝ)^6 ≤ atomSize C * (H : ℝ)^6 := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (boxParamJ_upper C H hH) 6).trans ?_
  rw [mul_pow, atomSize, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem atomSize_boundary (C H : ℕ) (hH : 0 < H) :
    84 * ((boxParamJ C H).card : ℝ)^5 ≤ atomSize C * (H : ℝ)^5 := by
  rw [atomSize, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (boxParamJ_upper C H hH) 5).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by decide)) (by positivity)

theorem atomSize_rect (C H : ℕ) (hH : 0 < H) :
    ((atomRect (atomL C H) (atomU C H)).card : ℝ) ≤ atomSize C * (H : ℝ)^6 := by
  refine le_trans ?_ (atomSize_volume C H hH)
  exact_mod_cast atomRect_card _ _ _ (atomEdges_subset C H)

theorem atomSize_region (C H : ℕ) (hH : 0 < H) (l u : ℤ) :
    ((atomRegion (atomL C H) (atomU C H) l u).card : ℝ) ≤ atomSize C * (H : ℝ)^6 := by
  refine le_trans ?_ (atomSize_volume C H hH)
  exact_mod_cast atomRegion_card _ _ l u _ (atomEdges_subset C H)

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomBoxL (C H : ℕ) := atomEdges 1 (-((C + 5 : ℕ) : ℤ) * H)

def atomBoxU (C H : ℕ) := atomEdges H (((C + 5 : ℕ) : ℤ) * H)

def atomMassBounds (R z : ℝ) (n C H : ℕ) (K : ℝ) : Prop :=
  ∀ (b : Fin 20 → ℤ) (F : Finset (Fin 20)), (∀ j, b (atomIndex j) = 0) →
    (∀ i ∈ F, i.val < 12) →
    atomIntSum R z n b F (fun _ => 0) (atomRect (atomBoxL C H) (atomBoxU C H)) ≤ K * (H : ℝ)^6

def atomCubeBound (R z : ℝ) (P n C H : ℕ) (l h : ℤ) (ε : ℝ) : Prop :=
  ∀ b : Fin 20 → ℤ, (∀ j, b (atomIndex j) = 0) →
    (∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card *
      atomIntSum R z n b (cubeRows ∅) (atomChoice z P V)
        (atomRegion (atomBoxL C H) (atomBoxU C H) l h)) ≤ ε * (H : ℝ)^6

theorem atomBoxJ_card (C H : ℕ) : H ≤ (boxParamJ C H).card := by
  have hh : (H : ℤ) ≤ ((C + 5 : ℕ) : ℤ) * H := by
    exact le_mul_of_one_le_left (by positivity) (by omega)
  rw [boxParamJ, Int.card_Icc, neg_mul]
  omega

/-- Remove the extra dimensions from the three mass estimates while keeping
the final alternating sum on the full six-dimensional region. -/
theorem atom_assemble (R z : ℝ) (P n C H : ℕ) (l h : ℤ) (K ε : ℝ)
    (hH : 0 < H) (hJ : H ≤ (boxParamJ C H).card) (hK : 0 ≤ K)
    (hmass : atomMassBounds R z n C H K) (hcube : atomCubeBound R z P n C H l h ε)
    (m s t : ℤ) :
    boxBounds C H (fun v => atomWeight R z n (m+v)) (fun v => atomWeight R z n (s+v))
      (fun v => atomWeight R z n (t+v))
      (fun v => if v ∈ Icc l h then atomStepWeight z v - atomStepWeight P v else 0) K ε := by
  let c := -((C + 5 : ℕ) : ℤ) * H
  let d := ((C + 5 : ℕ) : ℤ) * H
  have hx : (Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hj : (H : ℝ) ≤ (Icc c d).card := by exact_mod_cast hJ
  have hj' : 0 < ((Icc c d).card : ℝ) := hp.trans_le hj
  have hj₂ := pow_le_pow_left₀ hp.le hj 2
  have hj₃ := pow_le_pow_left₀ hp.le hj 3
  intro u _
  have hu : ∀ j, atomCubeShift m s t u (atomIndex j) = 0 :=
    fun j => atomCubeShift_step _ _ _ _ _ (by simp [atomIndex])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha := (atom_mass_left R z n m s t u 1 H c d).trans_le
      (hmass _ {0} hu (by decide))
    rw [hx] at ha
    apply le_of_mul_le_mul_right (ha.trans ?_) (mul_pos (pow_pos hp 2) (pow_pos hj' 2))
    calc
      _ = K * (H : ℝ)^2 * ((H : ℝ)^2 * (H : ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hj₂ (sq_nonneg _)) (by positivity)
  · have hb := (atom_mass_right R z n m s t u 1 H c d).trans_le
      (hmass _ {4,6} hu (by decide))
    apply le_of_mul_le_mul_right (hb.trans ?_) (pow_pos hj' 3)
    calc
      _ = K * (H : ℝ)^3 * (H : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj₃ (by positivity)
  · have hd := (atom_mass_centre R z n m s t u 1 H c d).trans_le
      (hmass _ {8,9,10,11} hu (by decide))
    apply le_of_mul_le_mul_right (hd.trans ?_) (pow_pos hj' 2)
    calc
      _ = K * (H : ℝ)^4 * (H : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj₂ (by positivity)
  · exact (atom_cube_box R z P n m s t u 1 H c d l h).trans_le (hcube _ hu)

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

noncomputable def atomMassConstant (C : ℕ) : ℝ := atomSize C * atomConstant + 1

set_option maxRecDepth 8192 in
theorem atomMassConstant_pos (C : ℕ) : 0 < atomMassConstant C := by
  unfold atomMassConstant
  exact add_pos_of_nonneg_of_pos (mul_nonneg (atomSize_nonneg C) atomConstant_nonneg) zero_lt_one

theorem atom_rect_admissible (C H : ℕ) :
    atomAdmissible (atomRect (atomBoxL C H) (atomBoxU C H))
      (84 * ((boxParamJ C H).card:ℝ)^5) :=
  ⟨by positivity,fun {_} _ {_ _} hw => atomRect_lattice _ _ _ (atomEdges_subset C H) hw⟩

theorem atom_region_admissible (C H : ℕ) (l u : ℤ) :
    atomAdmissible (atomRegion (atomBoxL C H) (atomBoxU C H) l u)
      (84 * ((boxParamJ C H).card:ℝ)^5) :=
  ⟨by positivity,fun {_} _ {_ _} hw => atomRegion_lattice _ _ _ _ _ (atomEdges_subset C H) hw⟩

theorem atomVariable_tendsto : Tendsto atomVariable atTop (𝓝 0) := by
  unfold atomVariable
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := atomConstant)).mul
      ((tendsto_const_nhds (x := 256 * 1000 * Real.exp 20)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem atom_mass_ready (C : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ n : ℕ, atomRadius H ^ ((1/2 : ℝ)^n) ≤ (atomCut H:ℝ) →
      atomMassBounds (atomRadius H) (atomCut H) n C H (atomMassConstant C) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),atom_cut_lt_radius,
    atom_cut_tendsto.eventually (eventually_ge_atTop 50),
    atom_remainder_cube (atomSize C) 1 (atomSize_nonneg C) zero_lt_one] with H hH hR hz hr
  intro n hn b F hb hF
  have h₁ := atomIntSum_upper (atomRadius H) (atomCut H) n (atomOrder H) (even_two_mul _)
    (by exact_mod_cast hz) hR.le hn b hb F hF (fun _ => 0) (fun _ => Nat.cast_nonneg _)
    _ _ (atom_rect_admissible C H)
  have hv := atomSize_rect C H hH
  have h₂ := hr F.card (atom_card_twelve _ hF) _ _ (by positivity)
    (atomSize_boundary C H hH) (Nat.cast_nonneg _) hv
  refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_right hv atomConstant_nonneg) h₂).trans_eq ?_)
  unfold atomMassConstant
  ring

set_option maxRecDepth 8192 in
theorem atom_cube_ready (C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ᶠ H : ℕ in atTop,
      ∀ n : ℕ, atomRadius H ^ ((1/2 : ℝ)^n) ≤ (atomCut H:ℝ) →
        ∀ l u : ℤ, atomCubeBound (atomRadius H) (atomCut H) P n C H l u ε := by
  have hs : Tendsto (fun P => atomSize C * atomVariable P) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := atomSize C)).mul atomVariable_tendsto
  filter_upwards [eventually_gt_atTop (50:ℕ),hs.eventually (gt_mem_nhds (half_pos he))]
    with P hP ht
  filter_upwards [eventually_gt_atTop (0:ℕ),atom_cut_lt_radius,
    atom_cut_tendsto.eventually (eventually_ge_atTop P),
    atom_remainder_cube (atomSize C) (ε/512) (atomSize_nonneg C) (by positivity)]
    with H hH hR hz hr
  intro n hn l u b hb
  have h₁ := atomIntSum_alternate (atomRadius H) (atomCut H) P n (atomOrder H)
    (even_two_mul _) hP (Nat.cast_le.mpr hz) hR.le hn b hb _ _ (atom_region_admissible C H l u)
  have hv := atomSize_region C H hH l u
  have h₂ := hr (cubeRows ∅).card (atom_card_twelve _ atomRows_empty)
    (84 * ((boxParamJ C H).card:ℝ)^5) _ (atom_region_admissible C H l u).1
    (atomSize_boundary C H hH) (Nat.cast_nonneg _) hv
  refine (le_abs_self _).trans (h₁.trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_right hv (atomVariable_nonneg P))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 256))).trans ?_
  calc
    _ = (atomSize C * atomVariable P) * (H:ℝ)^6 + (ε/2)*(H:ℝ)^6 := by ring
    _ ≤ ε/2 * (H:ℝ)^6 + (ε/2)*(H:ℝ)^6 :=
      by exact add_le_add (mul_le_mul_of_nonneg_right ht.le (by positivity)) le_rfl
    _ = _ := by ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomDelete (S : Finset ℤ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  if x ∈ S then 0 else f x

noncomputable def atomBilinear (s t : Finset ℤ) (f g h k : ℤ → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ v ∈ t, f (x-6*v) * g (x+6*v) * h x * k v

noncomputable def atomBad (s : Finset ℤ) (b σ : ℤ) (R : ℝ) : Finset ℤ :=
  s.filter fun x => 0 < b + σ*x ∧ ((b + σ*x : ℤ) : ℝ) ≤ R

/-- Any nonzero integer slope gives an injection into the positive integers up to R. -/
theorem atomBad_card (s : Finset ℤ) (b σ : ℤ) (R : ℝ) (hσ : σ ≠ 0) (hR : 0 ≤ R) :
    ((atomBad s b σ R).card : ℝ) ≤ R := by
  have h : (atomBad s b σ R).card ≤ (Icc (1 : ℤ) ⌊R⌋).card := by
    refine card_le_card_of_injOn (fun x => b + σ*x) ?_ ?_
    · intro x hx
      obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨hx₁, Int.le_floor.mpr hx₂⟩
    · intro x _ y _ he
      exact mul_left_cancel₀ hσ (add_left_cancel he)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Int.card_Icc, add_sub_cancel_right, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hR)]
  exact Int.floor_le _

/-- For a fixed step only the translates of the deleted sets can contribute
to the change. Overlaps do not incur an additional multiplicative loss. -/
private theorem atom_clip_step (s S T U : Finset ℤ) (f g h k : ℤ → ℝ)
    {M B : ℝ} (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hh : ∀ x, |h x| ≤ M) (hk : ∀ v, |k v| ≤ B) (v : ℤ) :
    |∑ x ∈ s, (f (x-6*v) * g (x+6*v) * h x * k v -
      atomDelete S f (x-6*v) * atomDelete T g (x+6*v) * atomDelete U h x * k v)| ≤
    ((S.card : ℝ) + T.card + U.card) * M^3 * B := by
  let D := (S.image fun x => x + 6*v) ∪ (T.image fun x => x - 6*v) ∪ U
  have hD (x : ℤ) : x ∈ D ↔ (x-6*v ∈ S ∨ x+6*v ∈ T) ∨ x ∈ U := by
    simp [D, sub_eq_add_neg, or_assoc]
  have hc : (s.filter fun x => x ∈ D).card ≤ S.card + T.card + U.card := by
    calc
      _ ≤ D.card := card_le_card fun x hx => (mem_filter.mp hx).2
      _ ≤ _ := (card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add card_image_le card_image_le)) _)
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have hb : 0 ≤ B := (abs_nonneg _).trans (hk v)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ s, if x ∈ D then M^3 * B else 0 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hd : x ∈ D
      · have hz : atomDelete S f (x-6*v) * atomDelete T g (x+6*v) * atomDelete U h x * k v = 0 := by
          rcases (hD x).mp hd with (hs|ht)|hu <;> simp [atomDelete, *]
        rw [hz, sub_zero, ite_eq_left hd, abs_mul, abs_mul, abs_mul, pow_succ, sq]
        exact mul_le_mul (mul_le_mul
          (mul_le_mul (hf _) (hg _) (abs_nonneg _) hm) (hh _) (abs_nonneg _)
            (mul_nonneg hm hm)) (hk _) (abs_nonneg _) (by positivity)
      · have hz := not_or.mp (mt (hD x).mpr hd)
        obtain ⟨hs,ht⟩ := not_or.mp hz.1
        simp [hd, atomDelete, hs, ht, hz.2]
    _ = ((s.filter fun x => x ∈ D).card : ℝ) * (M^3 * B) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc ((S.card : ℝ) + T.card + U.card)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Deleting exceptional positions in the three long coordinates costs
at most one copy of the uniform pointwise bound per affected pair. -/
theorem atom_clip (s t S T U : Finset ℤ) (f g h k : ℤ → ℝ)
    {M B : ℝ} (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hh : ∀ x, |h x| ≤ M) (hk : ∀ v, |k v| ≤ B) :
    |atomBilinear s t f g h k -
      atomBilinear s t (atomDelete S f) (atomDelete T g) (atomDelete U h) k| ≤
      (t.card : ℝ) * ((S.card : ℝ) + T.card + U.card) * M^3 * B := by
  unfold atomBilinear
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
    atom_clip_step s S T U f g h k hf hg hh hk v).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomDomain (C H : ℕ) : Finset ℤ :=
  Icc (-((C : ℤ) + 12) * H) (((C : ℤ) + 12) * H)

def atomTrim (C H : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  if x ∈ atomDomain C H then f x else 0

/-- The enlargement by twelve step lengths contains both wings and the centre. -/
theorem atomDomain_mem {C H : ℕ} {x v : ℤ}
    (hx : x ∈ Icc (-(C : ℤ)*H) ((C : ℤ)*H)) (hv : v ∈ Icc (H : ℤ) (2*(H : ℤ))) :
    x-6*v ∈ atomDomain C H ∧ x+6*v ∈ atomDomain C H ∧ x ∈ atomDomain C H := by
  simp only [atomDomain, mem_Icc, neg_mul, add_mul] at *
  omega

theorem atom_restrict (C H : ℕ) (s t : Finset ℤ)
    (hs : s ⊆ Icc (-(C : ℤ)*H) ((C : ℤ)*H)) (ht : t ⊆ Icc (H : ℤ) (2*(H : ℤ)))
    (f g h k : ℤ → ℝ) :
    atomBilinear s t f g h k =
      atomBilinear s t (atomTrim C H f) (atomTrim C H g) (atomTrim C H h) k := by
  unfold atomBilinear
  refine sum_congr rfl fun x hx => sum_congr rfl fun v hv => ?_
  obtain ⟨hl,hr,hc⟩ := atomDomain_mem (hs hx) (ht hv)
  simp only [atomTrim, ite_eq_left hl, ite_eq_left hr, ite_eq_left hc]

theorem atom_step_card {H : ℕ} {t : Finset ℤ} (ht : t ⊆ Ioc (H : ℤ) (2*(H : ℤ))) :
    t.card ≤ H := by
  refine (card_le_card ht).trans ?_
  rw [Int.card_Ioc]
  omega

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- The three weights may have a common loss A. Restricting the central
weight and the step test to the summation sets does not change the sum. -/
theorem atom_box_transfer (R z : ℝ) (P n C H : ℕ) (l u m s' t' : ℤ) (s : Finset ℤ)
    (hs : s ⊆ Icc (-(C : ℤ)*H) ((C : ℤ)*H))
    (ht : Icc l u ⊆ Icc (H : ℤ) (2*(H : ℤ))) (f g h : ℤ → ℝ) (A K ε δ : ℝ)
    (hA : 0 < A)
    (hf : ∀ v, |f v| ≤ A * atomWeight R z n (m+v))
    (hg : ∀ v, |g v| ≤ A * atomWeight R z n (s'+v))
    (hh : ∀ v, |h v| ≤ A * atomWeight R z n (t'+v))
    (hMass : atomMassBounds R z n C H K)
    (hCube : atomCubeBound R z P n C H l u ε)
    (hH : 0 < H) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : K^7 * ε ≤ δ^8) :
    |atomBilinear s (Icc l u) f g h (fun v => atomStepWeight z v - atomStepWeight P v)| ≤
      6 * δ * A^3 * (H : ℝ)^2 := by
  let F (v : ℤ) := f v / A
  let G (v : ℤ) := g v / A
  let D (v : ℤ) := if v ∈ s then h v / A else 0
  let k (v : ℤ) := if v ∈ Icc l u then atomStepWeight z v - atomStepWeight P v else 0
  have hdiv {x y : ℝ} (hxy : |x| ≤ A * y) : |x / A| ≤ y := by
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm y]
    exact hxy
  have hD (v : ℤ) : |D v| ≤ atomWeight R z n (t'+v) := by
    unfold D
    split
    · exact hdiv (hh v)
    · rw [abs_zero]
      exact atomWeight_nonneg _ _ _ _
  have hc (v : ℤ) (hv : D v ≠ 0) : v ∈ s := by
    by_contra hn
    exact hv (ite_eq_right hn)
  have hv (v : ℤ) (hvk : k v ≠ 0) : v ∈ Icc l u := by
    by_contra hn
    exact hvk (ite_eq_right hn)
  have hb := atom_assemble R z P n C H l u K ε hH (atomBoxJ_card C H) hK hMass hCube m s' t'
  have hbox : |atomBilinear s (Icc l u) F G D k| ≤ 6 * δ * (H : ℝ)^2 :=
    box_transfer C H hH s (Icc l u) hs ht F G D k _ _ _
      (fun v => hdiv (hf v)) (fun v => hdiv (hg v)) hD hc hv hε hδ hr hb
  have he : atomBilinear s (Icc l u) f g h (fun v => atomStepWeight z v - atomStepWeight P v) =
      A^3 * atomBilinear s (Icc l u) F G D k := by
    simp only [atomBilinear, mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun v hv' => ?_
    simp only [F, G, D, k, ite_eq_left hx, ite_eq_left hv']
    field_simp
  rw [he, abs_mul, abs_of_pos (pow_pos hA 3)]
  exact (mul_le_mul_of_nonneg_left hbox (pow_pos hA 3).le).trans_eq (by ring)

end BilateralAnchor

open Filter
open scoped Topology

namespace BilateralAnchor

private theorem atom_position_bound (C H : ℕ) (hH : C+12 ≤ H)
    (b σ x : ℤ) (hb : |b| ≤ (H : ℤ)^30) (hσ : σ = 1 ∨ σ = -1)
    (hx : |x| ≤ ((C : ℤ)+12)*H) :
    ((b+σ*x).toNat : ℝ) ≤ (H : ℝ)^32 := by
  have hc : (C : ℤ)+12 ≤ H := by exact_mod_cast hH
  have h1 : (1 : ℤ) ≤ H := by omega
  have h2 : (2 : ℤ) ≤ (H : ℤ)^2 := by nlinarith
  have hs : |σ*x| = |x| := by rcases hσ with rfl|rfl <;> simp
  have hxx : |x| ≤ (H : ℤ)^30 := by
    refine hx.trans ?_
    calc
      _ ≤ (H : ℤ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hpos : b+σ*x ≤ (H : ℤ)^32 := by
    calc
      _ ≤ |b| + |σ*x| := (le_abs_self _).trans (abs_add_le _ _)
      _ ≤ (H : ℤ)^30 * 2 := by rw [hs]; omega
      _ ≤ (H : ℤ)^30 * (H : ℤ)^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := (pow_add _ 30 2).symm
  have ht : ((b+σ*x).toNat : ℤ) ≤ (H : ℤ)^32 := by
    have : 0 ≤ (H : ℤ)^32 := by positivity
    omega
  exact_mod_cast ht

/-- The same integer sieve majorant works for both orientations of the form. -/
theorem atom_prime_cut (C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ b σ x : ℤ, |b| ≤ (H : ℤ)^30 → (σ = 1 ∨ σ = -1) →
      |x| ≤ ((C : ℤ)+12)*H →
      w (b+σ*x).toNat ≤ 32 * Real.log H ∧
      (atomRadius H < ((b+σ*x : ℤ) : ℝ) → ∀ n : ℕ,
        w (b+σ*x).toNat ≤ 960000 * atomWeight (atomRadius H) (atomCut H) n (σ*b+x)) := by
  filter_upwards [eventually_ge_atTop (C+12), atom_cut_tendsto.eventually_ge_atTop 6,
    atom_cut_lt_radius] with H hH h6 hr
  intro b σ x hb hσ hx
  have hR : 6 ≤ atomRadius H := (show (6 : ℝ) ≤ atomCut H by exact_mod_cast h6).trans hr.le
  have hlog (h : 0 < ((b+σ*x).toNat : ℝ)) :
      Real.log (b+σ*x).toNat ≤ 32 * Real.log H := by
    have ht := Real.log_le_log h (atom_position_bound C H hH b σ x hb hσ hx)
    rwa [Real.log_pow, Nat.cast_ofNat] at ht
  constructor
  · unfold w
    split
    · next hp => exact hlog (by exact_mod_cast hp.pos)
    · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  · intro hv n
    have hv0 : (0 : ℝ) < ((b+σ*x : ℤ) : ℝ) := by linarith
    have hv1 : 0 ≤ b+σ*x := by exact_mod_cast hv0.le
    have he : ((b+σ*x).toNat : ℝ) = ((b+σ*x : ℤ) : ℝ) :=
      by exact_mod_cast Int.toNat_of_nonneg hv1
    have hlog' := hlog (he.symm ▸ hv0)
    rw [he] at hlog'
    have h := atomWeight_dominates_height H (atomCut H) n (b+σ*x) 32 hR hr.le
      (by norm_num) hv hlog'
    have hsign : atomWeight (atomRadius H) (atomCut H) n (b+σ*x) =
        atomWeight (atomRadius H) (atomCut H) n (σ*b+x) := by
      rcases hσ with rfl|rfl
      · simp
      · rw [show (-1:ℤ)*b + x = -(b+(-1)*x) by ring, atomWeight_neg]
    rw [show (30000 : ℝ)*32 = 960000 by norm_num] at h
    exact h.trans_eq (congrArg (fun t : ℝ => 960000*t) hsign)

private theorem atomStepWeight_le (z : ℝ) (v : ℤ) (hz : 6 ≤ z) :
    atomStepWeight z v ≤ 60 * Real.log z := by
  unfold atomStepWeight
  split
  · rw [mul_one]
    exact (atomNorm_bounds z hz).2
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))

theorem atom_step_cut :
    ∀ᶠ H : ℕ in atTop, ∀ P : ℕ, 50 < P → (P : ℝ) ≤ atomCut H → ∀ v : ℤ,
      |atomStepWeight (atomCut H) v - atomStepWeight P v| ≤ 120 * Real.log H := by
  filter_upwards [eventually_ge_atTop 1, atom_cut_lt_radius] with H hH hr
  intro P hp hP v
  have hp' : (6 : ℝ) ≤ P := by exact_mod_cast (by omega : 6 ≤ P)
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcut : (atomCut H : ℝ) ≤ H := by
    refine hr.le.trans ?_
    simpa only [atomRadius, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/10000 : ℝ) ≤ 1)
  have hl := Real.log_le_log (by linarith : (0 : ℝ) < atomCut H) hcut
  have hl' := Real.log_le_log (by linarith : (0 : ℝ) < P) hP
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (atomStepWeight_nonneg _ _), abs_of_nonneg (atomStepWeight_nonneg _ _)]
  linarith [atomStepWeight_le _ v (hp'.trans hP), atomStepWeight_le P v hp']

theorem atom_small_prime_error :
    Tendsto (fun H : ℕ => (H : ℝ) * (3 * atomRadius H) * (32 * Real.log H)^3 *
      (120 * Real.log H) / (H : ℝ)^2) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1-1/10000)).tendsto_div_nhds_zero
  have ht := (h.comp tendsto_natCast_atTop_atTop).const_mul (3 * (32 : ℝ)^3 * 120)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  simp only [Function.comp_apply, atomRadius, Real.rpow_sub hp, Real.rpow_one]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

end BilateralAnchor
