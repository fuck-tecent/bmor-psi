import Mathlib
import Conjectures.ArxivProblems.OrderedTriples.Hinge
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

-- ===== M5Layers =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- **Old optimiser upper bound.** If the support of `p'` is inside the support of `p` and `d` is optimal
for `p`, then `E(p') − E(p) ≤ −Σ (p'_i − p_i) log d_i`.
Informal: `d` is feasible for `p'`, so `E(p') ≤ obj p' d`, and `E(p) = obj p d`. -/
theorem E_increment_upper (R : Fin N → Fin N → Prop) (p p' : Mass N) (_hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, 0 ≤ p' i) (hsupp : ∀ i, 0 < p' i → 0 < p i) (d : Fin N → ℝ)
    (hd : IsOptimizer R p d) :
    E R p' - E R p ≤ -∑ i, (p' i - p i) * Real.log (d i) := by
  obtain ⟨hdF, hdE⟩ := hd
  have hdF' : Feasible R p' d := by
    obtain ⟨h0, hpos, hch⟩ := hdF
    unfold Feasible
    exact ⟨h0, fun i hi => hpos i (hsupp i hi), hch⟩
  have h1 := E_le_obj R p' hp' d hdF'
  rw [← hdE]
  unfold obj at h1 ⊢
  have e : ∑ i, -(p' i * Real.log (d i)) - ∑ i, -(p i * Real.log (d i)) =
      -∑ i, (p' i - p i) * Real.log (d i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Gibbs step** for the unnormalised entropy: if `supp p ⊆ supp p'` then
`H(p') − H(p) ≥ Σ (p'_i − p_i) log(P'/p'_i)`.
Informal: `H` is concave and 1-homogeneous with gradient `log(P/p_i)`, so `H(p) ≤ ∇H(p')·p`, which is
Gibbs' inequality (relative entropy ≥ 0). -/
theorem H_increment_lower (p p' : Mass N) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsupp : ∀ i, 0 < p i → 0 < p' i) (hP : 0 < total p') :
    ∑ i ∈ univ.filter (fun i => 0 < p' i), (p' i - p i) * Real.log (total p' / p' i) ≤ H p' - H p := by
  set F := univ.filter (fun i => 0 < p' i)
  have hP0 : 0 ≤ total p := Finset.sum_nonneg fun i _ => hp i
  have hPne := hP.ne'
  have sumF : ∀ f : Fin N → ℝ, (∀ i, f i ≠ 0 → 0 < p' i) → ∑ i ∈ F, f i = ∑ i, f i := fun f hf =>
    Finset.sum_filter_of_ne fun i _ h => hf i h
  have pos_of_ne : ∀ i, p i ≠ 0 → 0 < p' i := fun i h => hsupp i (lt_of_le_of_ne (hp i) (Ne.symm h))
  have hSp : ∑ i ∈ F, p i = total p := sumF p pos_of_ne
  have hSplogp : ∑ i ∈ F, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) :=
    sumF _ fun i h => pos_of_ne i (fun h0 => h (by rw [h0, zero_mul]))
  have hSp' : ∑ i ∈ F, p' i = total p' := sumF p' fun i h => lt_of_le_of_ne (hp' i) (Ne.symm h)
  have hSp'logp' : ∑ i ∈ F, p' i * Real.log (p' i) = ∑ i, p' i * Real.log (p' i) :=
    sumF _ fun i h => lt_of_le_of_ne (hp' i) (fun h0 => h (by rw [← h0, zero_mul]))
  have hH' : H p' = ∑ i ∈ F, p' i * Real.log (total p' / p' i) := by
    have e : ∑ i ∈ F, p' i * Real.log (total p' / p' i) =
        (∑ i ∈ F, p' i) * Real.log (total p') - ∑ i ∈ F, p' i * Real.log (p' i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Real.log_div hPne (Finset.mem_filter.mp hi).2.ne']
        ring
    rw [e, hSp', hSp'logp']
    rfl
  have hpt : ∀ i ∈ F, p i * Real.log (total p) - p i * Real.log (p i) + p i - p' i * total p / total p' ≤
      p i * Real.log (total p' / p' i) := by
    intro i hi
    have hp'i : 0 < p' i := (Finset.mem_filter.mp hi).2
    rcases (hp i).eq_or_lt with h0 | hpi
    · have hnn : 0 ≤ p' i * total p / total p' := div_nonneg (mul_nonneg hp'i.le hP0) hP.le
      rw [← h0]
      nlinarith [hnn]
    · have hPpos : 0 < total p :=
        lt_of_lt_of_le hpi (Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i))
      have hpne := hpi.ne'
      have hp'ne := hp'i.ne'
      have hPpne := hPpos.ne'
      have hx : 0 < p i * total p' / (p' i * total p) := div_pos (mul_pos hpi hP) (mul_pos hp'i hPpos)
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      have e1 : Real.log (p i * total p' / (p' i * total p)) =
          Real.log (total p' / p' i) - Real.log (total p) + Real.log (p i) := by
        rw [Real.log_div (mul_pos hpi hP).ne' (mul_pos hp'i hPpos).ne', Real.log_mul hpne hPne,
          Real.log_mul hp'ne hPpne, Real.log_div hPne hp'ne]
        ring
      have e2 : p i * (1 - (p i * total p' / (p' i * total p))⁻¹) = p i - p' i * total p / total p' := by
        field_simp
      rw [e1] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
      rw [e2] at h2
      nlinarith [h2]
  have hsum := Finset.sum_le_sum hpt
  have hdiv : total p' * total p / total p' = total p := by
    field_simp
  have eL : ∑ i ∈ F, (p i * Real.log (total p) - p i * Real.log (p i) + p i - p' i * total p / total p') =
      H p := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hSp,
      hSplogp, ← Finset.sum_div, ← Finset.sum_mul, hSp', hdiv]
    unfold H
    ring
  have hHp : H p ≤ ∑ i ∈ F, p i * Real.log (total p' / p' i) := by
    rw [← eL]
    exact hsum
  have hsplit : ∑ i ∈ F, (p' i - p i) * Real.log (total p' / p' i) =
      ∑ i ∈ F, p' i * Real.log (total p' / p' i) - ∑ i ∈ F, p i * Real.log (total p' / p' i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, ← hH']
  linarith

/-- The law with the layers above `z` at full mass and layer `z` at `t` times its mass. -/
def layerLaw (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) : Mass N :=
  fun i => if z < cz (S i) then p i else if cz (S i) = z then t * p i else 0

/-- The masses of layer `z` alone. Note `H (layerMass S p z) = s H(θ)` for the unnormalised `H`. -/
def layerMass (S : Seq3 N) (p : Mass N) (z : ℕ) : Mass N :=
  fun i => if cz (S i) = z then p i else 0

/-- `D(p) = H(p) − E_A(p) − E_B(p)`. -/
def Dfun (S : Seq3 N) (p : Mass N) : ℝ := H p - E (ordA S).rel p - E (ordB S).rel p

/-- **New labels are common minima** (§6). With layers added in descending `z`, a label of the current
layer has no `A`- or `B`-predecessor in the current support.
Informal: if `j ≺_A i` then `j < i` and `x_i ≤ x_j`, so 2-increase forces `y` and `z` to increase from `j` to
`i`. But `z_j ≥ z_i` on the current support. Same for `B`. -/
theorem layer_commonMin (S : Seq3 N) (hS : TwoInc S) (p : Mass N) (_hp : ∀ i, 0 ≤ p i) (z : ℕ) (t : ℝ)
    (ht : 0 < t) (i : Fin N) (hi : cz (S i) = z) (hpi : 0 < p i) :
    IsCommonMin (ordA S).rel (ordB S).rel (layerLaw S p z t) i := by
  have hzj : ∀ j, 0 < layerLaw S p z t j → z ≤ cz (S j) := by
    intro j hj
    unfold layerLaw at hj
    split_ifs at hj with h1 h2
    · omega
    · omega
    · exact absurd hj (lt_irrefl 0)
  unfold IsCommonMin
  refine ⟨?_, fun j hj => ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · unfold layerLaw
    rw [if_neg (show ¬ z < cz (S i) by omega), if_pos hi]
    exact mul_pos ht hpi
  · have hA' : j < i ∧ cx (S i) ≤ cx (S j) := hA
    have hz := hzj j hj
    rcases hS j i hA'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hB' : j < i ∧ cy (S i) ≤ cy (S j) := hB
    have hz := hzj j hj
    rcases hS j i hB'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `A` and `B` are disjoint for a 2-increasing list (a pair in both would increase only in `z`). -/
theorem ordAB_disjoint (S : Seq3 N) (hS : TwoInc S) : Disjoint2 (ordA S) (ordB S) := by
  intro i j hAB
  have hA : i < j ∧ cx (S j) ≤ cx (S i) := hAB.1
  have hB : i < j ∧ cy (S j) ≤ cy (S i) := hAB.2
  rcases hS i j hA.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The complement of `A` is '`i < j` and `x_i < x_j`', which is transitive. Same for `B`. -/
theorem ordA_compl (S : Seq3 N) : HasOrderCompl (ordA S) := by
  intro i j k hij hjk
  have h1 : i < j ∧ ¬ (i < j ∧ cx (S j) ≤ cx (S i)) := hij
  have h2 : j < k ∧ ¬ (j < k ∧ cx (S k) ≤ cx (S j)) := hjk
  have a1 : cx (S i) < cx (S j) := by
    by_contra hc
    exact h1.2 ⟨h1.1, by omega⟩
  have a2 : cx (S j) < cx (S k) := by
    by_contra hc
    exact h2.2 ⟨h2.1, by omega⟩
  show i < k ∧ ¬ (i < k ∧ cx (S k) ≤ cx (S i))
  exact ⟨h1.1.trans h2.1, fun h => by omega⟩
theorem ordB_compl (S : Seq3 N) : HasOrderCompl (ordB S) := by
  intro i j k hij hjk
  have h1 : i < j ∧ ¬ (i < j ∧ cy (S j) ≤ cy (S i)) := hij
  have h2 : j < k ∧ ¬ (j < k ∧ cy (S k) ≤ cy (S j)) := hjk
  have a1 : cy (S i) < cy (S j) := by
    by_contra hc
    exact h1.2 ⟨h1.1, by omega⟩
  have a2 : cy (S j) < cy (S k) := by
    by_contra hc
    exact h2.2 ⟨h2.1, by omega⟩
  show i < k ∧ ¬ (i < k ∧ cy (S k) ≤ cy (S i))
  exact ⟨h1.1.trans h2.1, fun h => by omega⟩

lemma layerLaw_nonneg (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ layerLaw S p z t i := fun i => by
  unfold layerLaw
  split_ifs
  · exact hp i
  · exact mul_nonneg ht (hp i)
  · exact le_refl 0

lemma layerMass_nonneg (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) :
    ∀ i, 0 ≤ layerMass S p z i := fun i => by
  unfold layerMass
  split_ifs
  · exact hp i
  · exact le_refl 0

lemma layerLaw_diff (S : Seq3 N) (p : Mass N) (z : ℕ) (t t' : ℝ) (i : Fin N) :
    layerLaw S p z t' i - layerLaw S p z t i = (t' - t) * layerMass S p z i := by
  unfold layerLaw layerMass
  by_cases h1 : z < cz (S i)
  · have h2 : ¬ cz (S i) = z := by omega
    simp only [if_pos h1, if_neg h2]
    ring
  · by_cases h2 : cz (S i) = z
    · simp only [if_neg h1, if_pos h2]
      ring
    · simp only [if_neg h1, if_neg h2]
      ring

lemma layerLaw_layer (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) (i : Fin N) (hi : cz (S i) = z) :
    layerLaw S p z t i = t * layerMass S p z i := by
  unfold layerLaw layerMass
  have h1 : ¬ z < cz (S i) := by omega
  rw [if_neg h1, if_pos hi, if_pos hi]

lemma layerMass_ne (S : Seq3 N) (p : Mass N) (z : ℕ) (i : Fin N) (h : layerMass S p z i ≠ 0) :
    cz (S i) = z ∧ layerMass S p z i = p i := by
  unfold layerMass at h ⊢
  by_cases hi : cz (S i) = z
  · exact ⟨hi, if_pos hi⟩
  · rw [if_neg hi] at h
    exact absurd rfl h

lemma layerLaw_pos_of_pos (S : Seq3 N) (p : Mass N) (z : ℕ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 < t')
    (i : Fin N) (h : 0 < layerLaw S p z t i) : 0 < layerLaw S p z t' i := by
  unfold layerLaw at h ⊢
  by_cases h1 : z < cz (S i)
  · rw [if_pos h1] at h ⊢
    exact h
  · by_cases h2 : cz (S i) = z
    · rw [if_neg h1, if_pos h2] at h ⊢
      have hpi : 0 < p i := by
        by_contra hc
        push Not at hc
        nlinarith
      exact mul_pos ht' hpi
    · rw [if_neg h1, if_neg h2] at h
      exact absurd h (lt_irrefl 0)

lemma layerLaw_pos_of_mass (S : Seq3 N) (p : Mass N) (z : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin N)
    (h : 0 < layerMass S p z i) : 0 < layerLaw S p z t i := by
  obtain ⟨hi, -⟩ := layerMass_ne S p z i h.ne'
  rw [layerLaw_layer S p z t i hi]
  exact mul_pos ht h

lemma total_layerLaw (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) :
    total (layerLaw S p z t) = total (layerLaw S p z 0) + t * total (layerMass S p z) := by
  unfold total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := layerLaw_diff S p z 0 t i
  rw [sub_zero] at h
  linarith

/-- **Discrete layer step** (replaces the derivative bound of §6).
Informal: add `E_increment_upper` for `A` and `B` at `t` to `H_increment_lower` at `t' = r t`. For layer
labels, `log(P'/(t' s θ_i)) + log(u_i v_i)` with `Σ θ_i/(u_i v_i) ≤ P_t/(t s)` (statement (3) at `t`, via
`layer_commonMin`). Jensen gives `Σ θ log(u v) ≥ log(t s/P_t)`. Use `P_{t'} ≥ P_t` and `t'/t = r`. -/
theorem layer_step (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (z : ℕ) (hs : 0 < total (layerMass S p z)) (t r : ℝ) (ht : 0 < t) (hr : 1 < r)
    (_htr : r * t ≤ 1) :
    total (layerMass S p z) * (r * t - t) *
      (H (layerMass S p z) / total (layerMass S p z) - Real.log r) ≤
    Dfun S (layerLaw S p z (r * t)) - Dfun S (layerLaw S p z t) := by
  have hrt : 0 < r * t := mul_pos (by linarith) ht
  have hδ : 0 < r * t - t := by nlinarith
  have hsne := hs.ne'
  have hq0 := layerLaw_nonneg S p hp z ht.le
  have hq0' := layerLaw_nonneg S p hp z hrt.le
  have hm0 := layerMass_nonneg S p hp z
  have hP0 : 0 ≤ total (layerLaw S p z 0) :=
    Finset.sum_nonneg fun i _ => layerLaw_nonneg S p hp z (le_refl 0) i
  have hPt := total_layerLaw S p z t
  have hPrt := total_layerLaw S p z (r * t)
  have hPtpos : 0 < total (layerLaw S p z t) := by
    rw [hPt]
    linarith [mul_pos ht hs]
  have hPrtpos : 0 < total (layerLaw S p z (r * t)) := by
    rw [hPrt]
    linarith [mul_pos hrt hs]
  have hPle : total (layerLaw S p z t) ≤ total (layerLaw S p z (r * t)) := by
    rw [hPt, hPrt]
    linarith [mul_pos hδ hs]
  obtain ⟨u, hu⟩ := exists_optimizer (ordA S).rel (layerLaw S p z t) hq0
  obtain ⟨v, hv⟩ := exists_optimizer (ordB S).rel (layerLaw S p z t) hq0
  have hsupp : ∀ i, 0 < layerLaw S p z (r * t) i → 0 < layerLaw S p z t i :=
    fun i h => layerLaw_pos_of_pos S p z hrt.le ht i h
  have hsupp' : ∀ i, 0 < layerLaw S p z t i → 0 < layerLaw S p z (r * t) i :=
    fun i h => layerLaw_pos_of_pos S p z ht.le hrt i h
  have hEA := E_increment_upper (ordA S).rel _ _ hq0 hq0' hsupp u hu
  have hEB := E_increment_upper (ordB S).rel _ _ hq0 hq0' hsupp v hv
  have hH := H_increment_lower _ _ hq0 hq0' hsupp' hPrtpos
  have hCMI := hCM (ordA S) (ordB S) (ordAB_disjoint S hS) (ordA_compl S) (ordB_compl S)
    (layerLaw S p z t) u v hq0 hPtpos hu hv
  obtain ⟨⟨hu0, hupos, -⟩, -⟩ := hu
  obtain ⟨⟨hv0, hvpos, -⟩, -⟩ := hv
  have hpos_m : ∀ i, 0 < layerMass S p z i → 0 < u i ∧ 0 < v i := fun i h =>
    ⟨hupos i (layerLaw_pos_of_mass S p z ht i h), hvpos i (layerLaw_pos_of_mass S p z ht i h)⟩
  -- the E increments
  have eEA : ∑ i, (layerLaw S p z (r * t) i - layerLaw S p z t i) * Real.log (u i) =
      (r * t - t) * ∑ i, layerMass S p z i * Real.log (u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [layerLaw_diff]; ring
  have eEB : ∑ i, (layerLaw S p z (r * t) i - layerLaw S p z t i) * Real.log (v i) =
      (r * t - t) * ∑ i, layerMass S p z i * Real.log (v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [layerLaw_diff]; ring
  rw [eEA] at hEA
  rw [eEB] at hEB
  -- the H increment
  have hside : ∀ i ∈ (univ : Finset (Fin N)),
      (layerLaw S p z (r * t) i - layerLaw S p z t i) *
        Real.log (total (layerLaw S p z (r * t)) / layerLaw S p z (r * t) i) ≠ 0 →
      0 < layerLaw S p z (r * t) i := by
    intro i _ hne
    have h1 : layerLaw S p z (r * t) i - layerLaw S p z t i ≠ 0 := left_ne_zero_of_mul hne
    rw [layerLaw_diff] at h1
    have h2 : layerMass S p z i ≠ 0 := right_ne_zero_of_mul h1
    exact layerLaw_pos_of_mass S p z hrt i (lt_of_le_of_ne (hm0 i) (Ne.symm h2))
  have eH : ∑ i ∈ univ.filter (fun i => 0 < layerLaw S p z (r * t) i),
      (layerLaw S p z (r * t) i - layerLaw S p z t i) *
        Real.log (total (layerLaw S p z (r * t)) / layerLaw S p z (r * t) i) =
      (r * t - t) * ∑ i, layerMass S p z i * (Real.log (total (layerLaw S p z (r * t))) - Real.log r -
        Real.log t - Real.log (layerMass S p z i)) := by
    rw [Finset.sum_filter_of_ne hside, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [layerLaw_diff]
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0]
      ring
    · obtain ⟨hi, -⟩ := layerMass_ne S p z i hmi.ne'
      rw [layerLaw_layer S p z (r * t) i hi, Real.log_div hPrtpos.ne' (mul_pos hrt hmi).ne',
        Real.log_mul hrt.ne' hmi.ne', Real.log_mul (by linarith : r ≠ 0) ht.ne']
      ring
  have eB : ∑ i, layerMass S p z i * (Real.log (total (layerLaw S p z (r * t))) - Real.log r -
        Real.log t - Real.log (layerMass S p z i)) =
      total (layerMass S p z) * Real.log (total (layerLaw S p z (r * t))) -
        total (layerMass S p z) * Real.log r - total (layerMass S p z) * Real.log t -
        ∑ i, layerMass S p z i * Real.log (layerMass S p z i) := by
    unfold total
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [eH, eB] at hH
  -- Gibbs against the common-minimum inequality
  obtain ⟨c, hc⟩ : ∃ c, c = t * total (layerMass S p z) / total (layerLaw S p z t) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos ht hs) hPtpos
  have hG : ∀ i, layerMass S p z i - c * (layerMass S p z i / (u i * v i)) ≤
      layerMass S p z i * Real.log (u i) + layerMass S p z i * Real.log (v i) -
        layerMass S p z i * Real.log c := by
    intro i
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0]
      simp
    · obtain ⟨hui, hvi⟩ := hpos_m i hmi
      have hx : 0 < u i * v i / c := div_pos (mul_pos hui hvi) hcpos
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div, Real.log_div (mul_pos hui hvi).ne' hcpos.ne', Real.log_mul hui.ne' hvi.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hmi.le
      have e : layerMass S p z i * (1 - c / (u i * v i)) =
          layerMass S p z i - c * (layerMass S p z i / (u i * v i)) := by ring
      rw [e] at h2
      linarith
  have hGs := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hG i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hGs
  have hsumm : ∑ i, layerMass S p z i = total (layerMass S p z) := rfl
  rw [hsumm] at hGs
  have hCM2 : t * ∑ i, layerMass S p z i / (u i * v i) ≤ total (layerLaw S p z t) := by
    refine le_trans ?_ hCMI
    rw [Finset.mul_sum]
    have hside2 : ∀ i ∈ (univ : Finset (Fin N)), t * (layerMass S p z i / (u i * v i)) ≠ 0 →
        IsCommonMin (ordA S).rel (ordB S).rel (layerLaw S p z t) i := by
      intro i _ hne
      have h2 : layerMass S p z i ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
        simp
      obtain ⟨hi, hmp⟩ := layerMass_ne S p z i h2
      have hpi : 0 < p i := by
        rw [← hmp]
        exact lt_of_le_of_ne (hm0 i) (Ne.symm h2)
      exact layer_commonMin S hS p hp z t ht i hi hpi
    rw [← Finset.sum_filter_of_ne hside2]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0, zero_div, mul_zero]
      exact div_nonneg (hq0 i) (mul_nonneg (hu0 i) (hv0 i))
    · obtain ⟨hi, -⟩ := layerMass_ne S p z i hmi.ne'
      rw [layerLaw_layer S p z t i hi]
      exact le_of_eq (mul_div_assoc _ _ _).symm
  have hcA : c * ∑ i, layerMass S p z i / (u i * v i) ≤ total (layerMass S p z) := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ hPtpos]
    linarith [mul_le_mul_of_nonneg_left hCM2 hs.le]
  have hlogc : Real.log t + Real.log (total (layerMass S p z)) -
      Real.log (total (layerLaw S p z (r * t))) ≤ Real.log c := by
    rw [hc, Real.log_div (mul_pos ht hs).ne' hPtpos.ne', Real.log_mul ht.ne' hs.ne']
    have := Real.log_le_log hPtpos hPle
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlogc hs.le
  have hHm : H (layerMass S p z) = total (layerMass S p z) * Real.log (total (layerMass S p z)) -
      ∑ i, layerMass S p z i * Real.log (layerMass S p z i) := rfl
  have key0 : H (layerMass S p z) - total (layerMass S p z) * Real.log r ≤
      total (layerMass S p z) * Real.log (total (layerLaw S p z (r * t))) -
        total (layerMass S p z) * Real.log r - total (layerMass S p z) * Real.log t -
        ∑ i, layerMass S p z i * Real.log (layerMass S p z i) +
      ∑ i, layerMass S p z i * Real.log (u i) + ∑ i, layerMass S p z i * Real.log (v i) := by
    rw [hHm]
    linarith [hGs, hcA, h3]
  have key := mul_le_mul_of_nonneg_left key0 hδ.le
  have hw : total (layerMass S p z) * (H (layerMass S p z) / total (layerMass S p z)) =
      H (layerMass S p z) := by
    field_simp
  have eL : total (layerMass S p z) * (r * t - t) *
      (H (layerMass S p z) / total (layerMass S p z) - Real.log r) =
      (r * t - t) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) := by
    linear_combination (r * t - t) * hw
  unfold Dfun
  rw [eL]
  linarith [key, hEA, hEB, hH]

/-- **Endpoint bound** (§6, 'continuity at t = 0', made explicit).
Informal: give the new labels duration `t₀` and scale the old optimiser by `1 − t₀`. This is feasible,
since a chain contains at most one new label and it is minimal, and its objective is the right side. -/
theorem layer_endpoint (R : FwdOrder N) (S : Seq3 N) (hS : TwoInc S)
    (hR : R = ordA S ∨ R = ordB S) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) (t₀ : ℝ)
    (ht : 0 < t₀) (ht1 : t₀ < 1) :
    E R.rel (layerLaw S p z t₀) ≤ E R.rel (layerLaw S p z 0)
      - total (layerLaw S p z 0) * Real.log (1 - t₀)
      - t₀ * total (layerMass S p z) * Real.log t₀ := by
  have hq0 : ∀ i, 0 ≤ layerLaw S p z 0 i := fun i => by
    unfold layerLaw
    split_ifs
    · exact hp i
    · simp
    · exact le_refl 0
  have hq : ∀ i, 0 ≤ layerLaw S p z t₀ i := fun i => by
    unfold layerLaw
    split_ifs
    · exact hp i
    · exact mul_nonneg ht.le (hp i)
    · exact le_refl 0
  obtain ⟨d0, ⟨h0, hpos0, hch0⟩, hE⟩ := exists_optimizer R.rel (layerLaw S p z 0) hq0
  have ht1' : 0 < 1 - t₀ := by linarith
  set d : Fin N → ℝ := fun i => if z < cz (S i) then (1 - t₀) * d0 i else if cz (S i) = z then t₀ else 0
    with hd_def
  -- the new labels of a chain: at most one
  have hnew1 : ∀ s, IsQChain R.rel s → (s.filter (fun i => cz (S i) = z)).card ≤ 1 := by
    intro s hs
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hr := hs a ha'.1 b hb'.1 h
      rcases hR with rfl | rfl
      · have hr' : a < b ∧ cx (S b) ≤ cx (S a) := hr
        rcases hS a b h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hr' : a < b ∧ cy (S b) ≤ cy (S a) := hr
        rcases hS a b h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hr := hs b hb'.1 a ha'.1 h
      rcases hR with rfl | rfl
      · have hr' : b < a ∧ cx (S a) ≤ cx (S b) := hr
        rcases hS b a h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hr' : b < a ∧ cy (S a) ≤ cy (S b) := hr
        rcases hS b a h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hfeas : Feasible R.rel (layerLaw S p z t₀) d := by
    unfold Feasible
    refine ⟨fun i => ?_, fun i hi => ?_, fun s hs => ?_⟩
    · rw [hd_def]
      dsimp only
      split_ifs
      · exact mul_nonneg ht1'.le (h0 i)
      · exact ht.le
      · exact le_refl 0
    · rw [hd_def]
      dsimp only
      unfold layerLaw at hi
      split_ifs at hi ⊢ with h1 h2
      · exact mul_pos ht1' (hpos0 i (by unfold layerLaw; rw [if_pos h1]; exact hi))
      · exact ht
      · exact absurd hi (lt_irrefl 0)
    · have hdecomp : ∀ i, d i = (1 - t₀) * (if z < cz (S i) then d0 i else 0) +
          t₀ * (if cz (S i) = z then 1 else 0) := by
        intro i
        rw [hd_def]
        dsimp only
        by_cases h1 : z < cz (S i)
        · have h2 : ¬ cz (S i) = z := by omega
          rw [if_pos h1, if_pos h1, if_neg h2]
          ring
        · by_cases h2 : cz (S i) = z
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
            ring
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
            ring
      rw [Finset.sum_congr rfl (fun i _ => hdecomp i), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hold : ∑ i ∈ s, (if z < cz (S i) then d0 i else 0) ≤ 1 := by
        rw [← Finset.sum_filter]
        exact hch0 _ (by
          intro i hi j hj hij
          exact hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      have hnew : ∑ i ∈ s, (if cz (S i) = z then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hnew1 s hs
      have hX0 : 0 ≤ ∑ i ∈ s, (if z < cz (S i) then d0 i else 0) :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact h0 i
          · exact le_refl 0
      have hY0 : 0 ≤ ∑ i ∈ s, (if cz (S i) = z then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact zero_le_one
          · exact le_refl 0
      nlinarith [hold, hnew, ht, ht1', hX0, hY0]
  have key : ∀ i, -(layerLaw S p z t₀ i * Real.log (d i)) =
      -(layerLaw S p z 0 i * Real.log (d0 i)) - layerLaw S p z 0 i * Real.log (1 - t₀) -
        t₀ * (layerMass S p z i * Real.log t₀) := by
    intro i
    rw [hd_def]
    dsimp only
    unfold layerLaw layerMass
    by_cases h1 : z < cz (S i)
    · have h2 : ¬ cz (S i) = z := by omega
      simp only [if_pos h1, if_neg h2]
      rcases (hp i).eq_or_lt with h0' | hpi
      · rw [← h0']
        ring
      · have hd := hpos0 i (by unfold layerLaw; rw [if_pos h1]; exact hpi)
        rw [Real.log_mul ht1'.ne' hd.ne']
        ring
    · by_cases h2 : cz (S i) = z
      · simp only [if_neg h1, if_pos h2]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring
  have hobj : obj (layerLaw S p z t₀) d = obj (layerLaw S p z 0) d0 -
      (∑ i, layerLaw S p z 0 i) * Real.log (1 - t₀) - t₀ * ((∑ i, layerMass S p z i) * Real.log t₀) := by
    unfold obj
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  calc E R.rel (layerLaw S p z t₀) ≤ obj (layerLaw S p z t₀) d := E_le_obj _ _ hq d hfeas
    _ = obj (layerLaw S p z 0) d0 - (∑ i, layerLaw S p z 0 i) * Real.log (1 - t₀) -
        t₀ * ((∑ i, layerMass S p z i) * Real.log t₀) := hobj
    _ = E R.rel (layerLaw S p z 0) - total (layerLaw S p z 0) * Real.log (1 - t₀) -
        t₀ * total (layerMass S p z) * Real.log t₀ := by
      rw [hE]
      unfold total
      ring

/-- **Layer increment**: `D(full layer) ≥ D(old) + s H(θ)` (with unnormalised `H`, `s H(θ) = H(layerMass)`).
Informal: sum `layer_step` over `t_k = r^{k−K}` for `k < K`: `D(1) − D(t₀) ≥ s(1 − t₀)(H(θ) − log r)`.
Let `K → ∞` with `t₀` fixed (`log r = −log t₀ / K → 0`). Then use `layer_endpoint` for `A` and `B` and
continuity of `H` at `t₀ → 0`. -/
theorem layer_increment (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (z : ℕ) :
    Dfun S (layerLaw S p z 0) + H (layerMass S p z) ≤ Dfun S (layerLaw S p z 1) := by
  have hm0 := layerMass_nonneg S p hp z
  rcases (Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin N))) => hm0 i).eq_or_lt with hs0 | hs
  · -- empty layer: nothing changes
    have hz : ∀ i, layerMass S p z i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm0 j)).mp hs0.symm i (Finset.mem_univ i)
    have heq : layerLaw S p z 1 = layerLaw S p z 0 := by
      funext i
      have h := layerLaw_diff S p z 0 1 i
      rw [hz i, mul_zero] at h
      linarith
    have hH0 : H (layerMass S p z) = 0 := by
      unfold H total
      simp [hz]
    rw [heq, hH0, add_zero]
  have hs' : 0 < total (layerMass S p z) := hs
  have hsne := hs'.ne'
  have hP0 : 0 ≤ total (layerLaw S p z 0) :=
    Finset.sum_nonneg fun i _ => layerLaw_nonneg S p hp z (le_refl 0) i
  have hwm : total (layerMass S p z) * (H (layerMass S p z) / total (layerMass S p z)) =
      H (layerMass S p z) := by
    field_simp
  apply le_of_forall_pos_le_add
  intro ε hε
  -- constants
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * total (layerLaw S p z 0) + 4 * total (layerMass S p z) +
      |H (layerMass S p z)| + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]
    linarith [abs_nonneg (H (layerMass S p z))]
  -- the ratio r with s log r = ε/2
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (ε / (2 * total (layerMass S p z))) := ⟨_, rfl⟩
  have hx : 0 < ε / (2 * total (layerMass S p z)) := div_pos hε (by linarith)
  have hr1 : 1 < r := by
    rw [hr]
    linarith [Real.add_one_lt_exp hx.ne']
  have hlogr : total (layerMass S p z) * Real.log r = ε / 2 := by
    rw [hr, Real.log_exp, mul_div_assoc', mul_comm (total (layerMass S p z)) ε,
      mul_div_mul_right _ _ hsne]
  -- the start t₀ = r^(-K), small
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 2) ((ε / (2 * C)) ^ 2) := ⟨_, rfl⟩
  have hεC : 0 < ε / (2 * C) := div_pos hε (by linarith)
  have hηpos : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (pow_pos hεC 2)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt η⁻¹ hr1
  have hrK : 0 < r ^ K := pow_pos (by linarith) K
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = 1 / r ^ K := ⟨_, rfl⟩
  have ht0pos : 0 < t0 := by
    rw [ht0]
    exact div_pos one_pos hrK
  have ht0rK : t0 * r ^ K = 1 := by
    rw [ht0]
    exact one_div_mul_cancel hrK.ne'
  have ht0η : t0 < η := by
    have h1 : η * η⁻¹ < η * r ^ K := mul_lt_mul_of_pos_left hK hηpos
    rw [mul_inv_cancel₀ hηpos.ne'] at h1
    rw [ht0, div_lt_iff₀ hrK]
    linarith
  have ht0half : t0 ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le ht0η (by rw [hη]; exact min_le_left _ _))
  have ht0sq : t0 ≤ (ε / (2 * C)) ^ 2 :=
    le_of_lt (lt_of_lt_of_le ht0η (by rw [hη]; exact min_le_right _ _))
  -- (A) telescoping the discrete step from t₀ to 1
  have hstep : ∀ k, k < K →
      (t0 * r ^ (k + 1) - t0 * r ^ k) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) ≤
        Dfun S (layerLaw S p z (t0 * r ^ (k + 1))) - Dfun S (layerLaw S p z (t0 * r ^ k)) := by
    intro k hk
    have htk : 0 < t0 * r ^ k := mul_pos ht0pos (pow_pos (by linarith) k)
    have hpow : r ^ (k + 1) ≤ r ^ K := pow_le_pow_right₀ hr1.le (Nat.succ_le_of_lt hk)
    have hle : r * (t0 * r ^ k) ≤ 1 :=
      calc r * (t0 * r ^ k) = t0 * r ^ (k + 1) := by ring
        _ ≤ t0 * r ^ K := mul_le_mul_of_nonneg_left hpow ht0pos.le
        _ = 1 := ht0rK
    have h := layer_step hCM S hS p hp z hs' (t0 * r ^ k) r htk hr1 hle
    have e1 : r * (t0 * r ^ k) = t0 * r ^ (k + 1) := by ring
    rw [e1] at h
    have e2 : total (layerMass S p z) * (t0 * r ^ (k + 1) - t0 * r ^ k) *
        (H (layerMass S p z) / total (layerMass S p z) - Real.log r) =
        (t0 * r ^ (k + 1) - t0 * r ^ k) *
          (H (layerMass S p z) - total (layerMass S p z) * Real.log r) := by
      linear_combination (t0 * r ^ (k + 1) - t0 * r ^ k) * hwm
    linarith
  have htel : ∀ k, k ≤ K →
      (t0 * r ^ k - t0) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) ≤
        Dfun S (layerLaw S p z (t0 * r ^ k)) - Dfun S (layerLaw S p z t0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      linarith
  have hA := htel K (le_refl K)
  rw [ht0rK] at hA
  -- (B) from t₀ back to 0: endpoint bounds for E, monotonicity of H
  have ht01 : t0 < 1 := by linarith
  have hEA := layer_endpoint (ordA S) S hS (Or.inl rfl) p hp z t0 ht0pos ht01
  have hEB := layer_endpoint (ordB S) S hS (Or.inr rfl) p hp z t0 ht0pos ht01
  have hq0 := layerLaw_nonneg S p hp z (le_refl (0 : ℝ))
  have hqt := layerLaw_nonneg S p hp z ht0pos.le
  have hPt := total_layerLaw S p z t0
  have hPtpos : 0 < total (layerLaw S p z t0) := by
    rw [hPt]
    linarith [mul_pos ht0pos hs']
  have hHmono : H (layerLaw S p z 0) ≤ H (layerLaw S p z t0) := by
    have h := H_increment_lower _ _ hq0 hqt
      (fun i hi => layerLaw_pos_of_pos S p z (le_refl 0) ht0pos i hi) hPtpos
    have hnn : 0 ≤ ∑ i ∈ univ.filter (fun i => 0 < layerLaw S p z t0 i),
        (layerLaw S p z t0 i - layerLaw S p z 0 i) *
          Real.log (total (layerLaw S p z t0) / layerLaw S p z t0 i) := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hqi := (Finset.mem_filter.mp hi).2
      have hd : 0 ≤ layerLaw S p z t0 i - layerLaw S p z 0 i := by
        rw [layerLaw_diff, sub_zero]
        exact mul_nonneg ht0pos.le (hm0 i)
      have hle : layerLaw S p z t0 i ≤ total (layerLaw S p z t0) :=
        Finset.single_le_sum (f := layerLaw S p z t0) (fun j _ => hqt j) (Finset.mem_univ i)
      exact mul_nonneg hd (Real.log_nonneg ((one_le_div hqi).mpr hle))
    linarith
  -- (C) the two elementary limits, as explicit bounds
  have hlog1 : -2 * t0 ≤ Real.log (1 - t0) := by
    have hpos : 0 < 1 - t0 := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - t0)⁻¹ ≤ 1 + 2 * t0 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg ht0pos.le (by linarith : (0 : ℝ) ≤ 1 - 2 * t0)]
    linarith
  have hsq : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0pos
  have hss : Real.sqrt t0 * Real.sqrt t0 = t0 := Real.mul_self_sqrt ht0pos.le
  have hlogt : -2 * Real.sqrt t0 ≤ t0 * Real.log t0 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hsq
    rw [Real.log_sqrt ht0pos.le] at h1
    have h3 : t0 * (Real.sqrt t0)⁻¹ = Real.sqrt t0 := by
      rw [mul_inv_eq_iff_eq_mul₀ hsq.ne']
      exact hss.symm
    have h4 := mul_le_mul_of_nonneg_left h1 ht0pos.le
    linarith [h3, h4]
  have hsq1 : Real.sqrt t0 ≤ 1 := by
    have h := Real.sqrt_le_sqrt (by linarith : t0 ≤ 1)
    rwa [Real.sqrt_one] at h
  have ht0le : t0 ≤ Real.sqrt t0 := by nlinarith [hss, hsq1, hsq]
  have hsqε : Real.sqrt t0 ≤ ε / (2 * C) := by
    have h := Real.sqrt_le_sqrt ht0sq
    rwa [Real.sqrt_sq hεC.le] at h
  have hCsq : C * Real.sqrt t0 ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hsqε hCpos.le
    have e : C * (ε / (2 * C)) = ε / 2 := by
      rw [mul_div_assoc', mul_comm C ε, mul_div_mul_right _ _ hCpos.ne']
    linarith
  have hCexp : C * Real.sqrt t0 = 4 * total (layerLaw S p z 0) * Real.sqrt t0 +
      4 * total (layerMass S p z) * Real.sqrt t0 + |H (layerMass S p z)| * Real.sqrt t0 +
      Real.sqrt t0 := by
    rw [hC]
    ring
  -- (D) collect
  have b1 := mul_le_mul_of_nonneg_left hlog1 hP0
  have b2 := mul_le_mul_of_nonneg_left hlogt hs'.le
  have b3 := mul_le_mul_of_nonneg_left (le_abs_self (H (layerMass S p z))) ht0pos.le
  have b4 := mul_le_mul_of_nonneg_left ht0le hP0
  have b5 := mul_le_mul_of_nonneg_left ht0le (abs_nonneg (H (layerMass S p z)))
  have b6 : 0 ≤ t0 * (total (layerMass S p z) * Real.log r) := by
    rw [hlogr]
    positivity
  unfold Dfun at hA ⊢
  linarith [hA, hEA, hEB, hHmono, b1, b2, b3, b4, b5, b6, hCsq, hCexp, hlogr]

/-- **Equation (EAEB)**: `E_A(p) + E_B(p) ≤ H(Z)`.
Informal: sum `layer_increment` over the `z`-values in descending order. `D(0) = 0`, and the
layer-mass entropies sum to `H(p) − H(Z)` (chain rule for the unnormalised `H`). So `D(p) ≥ H(p) − H(Z)`. -/
theorem layers_total (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (ordA S).rel p + E (ordB S).rel p ≤ margH p (fun i => cz (S i)) := by
  -- a bound above every z-value
  obtain ⟨B, hB⟩ : ∃ B, B = (univ : Finset (Fin N)).sup (fun i => cz (S i)) + 1 := ⟨_, rfl⟩
  have hzB : ∀ i, cz (S i) < B := fun i => by
    rw [hB]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => cz (S i)) (Finset.mem_univ i))
  -- the zero law has D = 0
  have hE0 : ∀ R : Fin N → Fin N → Prop, E R (fun _ => 0) = 0 := fun R => by
    obtain ⟨d, hd⟩ := feasible_nonempty R (fun _ => (0 : ℝ))
    apply le_antisymm
    · have h := E_le_obj R (fun _ => (0 : ℝ)) (fun _ => le_refl 0) d hd
      have h0 : obj (fun _ => (0 : ℝ)) d = 0 := by
        unfold obj
        simp
      linarith
    · unfold E
      apply le_csInf ⟨obj (fun _ => (0 : ℝ)) d, Set.mem_image_of_mem _ hd⟩
      rintro _ ⟨d', hd', rfl⟩
      exact obj_nonneg R _ (fun _ => le_refl 0) d' hd'
  have hD0 : Dfun S (fun _ => (0 : ℝ)) = 0 := by
    unfold Dfun H total
    simp [hE0]
  -- the step between consecutive cut levels
  have hshift : ∀ z, layerLaw S p z 0 = layerLaw S p (z + 1) 1 := fun z => by
    funext i
    unfold layerLaw
    by_cases h1 : z + 1 < cz (S i)
    · have h2 : z < cz (S i) := by omega
      rw [if_pos h1, if_pos h2]
    · by_cases h2 : cz (S i) = z + 1
      · have h3 : z < cz (S i) := by omega
        rw [if_neg h1, if_pos h2, if_pos h3, one_mul]
      · rw [if_neg h1, if_neg h2]
        by_cases h3 : z < cz (S i)
        · omega
        · rw [if_neg h3]
          split_ifs <;> simp
  have htop : layerLaw S p B 1 = fun _ => 0 := by
    funext i
    unfold layerLaw
    have h1 : ¬ B < cz (S i) := by have := hzB i; omega
    have h2 : ¬ cz (S i) = B := by have := hzB i; omega
    rw [if_neg h1, if_neg h2]
  have hbot : layerLaw S p 0 1 = p := by
    funext i
    unfold layerLaw
    by_cases h1 : 0 < cz (S i)
    · rw [if_pos h1]
    · have h2 : cz (S i) = 0 := by omega
      rw [if_neg h1, if_pos h2, one_mul]
  -- downward induction over the cut level
  have hind : ∀ n z, z + n = B →
      ∑ w ∈ Finset.Ico z B, H (layerMass S p w) ≤ Dfun S (layerLaw S p z 1) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [Nat.add_zero] at hz
      subst hz
      rw [Finset.Ico_self, Finset.sum_empty, htop, hD0]
    | succ n ih =>
      intro z hz
      have hlt : z < B := by omega
      have h2 := ih (z + 1) (by omega)
      have h3 := layer_increment hCM S hS p hp z
      rw [hshift] at h3
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      linarith
  have hall := hind B 0 (by omega)
  rw [hbot] at hall
  -- chain rule: the layer entropies add up to H(p) − H(Z)
  have hmlog : ∀ w i, layerMass S p w i * Real.log (layerMass S p w i) =
      if cz (S i) = w then p i * Real.log (p i) else 0 := fun w i => by
    unfold layerMass
    split_ifs <;> simp
  have hsumlog : ∑ w ∈ Finset.range B, ∑ i, layerMass S p w i * Real.log (layerMass S p w i) =
      ∑ i, p i * Real.log (p i) := by
    simp only [hmlog]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (hzB i))]
  have hsw : ∀ w, total (layerMass S p w) = ∑ i ∈ univ.filter (fun i => cz (S i) = w), p i := fun w => by
    unfold total layerMass
    rw [Finset.sum_filter]
  have hsumS : ∑ w ∈ Finset.range B, total (layerMass S p w) * Real.log (total (layerMass S p w)) =
      -margH p (fun i => cz (S i)) := by
    unfold margH
    rw [neg_neg]
    simp only [hsw]
    symm
    apply Finset.sum_subset
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (hzB i)
    · intro w _ hw
      have h0 : ∑ i ∈ univ.filter (fun i => cz (S i) = w), p i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) hw
      rw [h0]
      simp
  have hHsum : ∑ w ∈ Finset.range B, H (layerMass S p w) =
      -margH p (fun i => cz (S i)) - ∑ i, p i * Real.log (p i) := by
    unfold H
    rw [Finset.sum_sub_distrib, hsumS, hsumlog]
  have hHp : H p = -∑ i, p i * Real.log (p i) := by
    unfold H
    rw [h1, Real.log_one, mul_zero, zero_sub]
  rw [← Finset.range_eq_Ico, hHsum] at hall
  unfold Dfun at hall
  linarith

end LohBlueprint

-- ===== M6Main =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

-- `ordAB_disjoint`, `ordA_compl` and `ordB_compl` now live in M5Layers (used by `layer_step`).

/-- `E_{Ā}(p) ≤ H(X)`: durations `Pr(X = x_i)` are `Ā`-feasible (an `Ā`-chain has distinct `x` values). -/
theorem E_complA_le (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (compl (ordA S).rel) p ≤ margH p (fun i => cx (S i)) := by
  set m : ℕ → ℝ := fun v => ∑ j ∈ univ.filter (fun j => cx (S j) = v), p j
  have hm0 : ∀ v, 0 ≤ m v := fun v => Finset.sum_nonneg fun j _ => hp j
  have hmi : ∀ i, p i ≤ m (cx (S i)) := fun i =>
    Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hfeas : Feasible (compl (ordA S).rel) p (fun i => m (cx (S i))) := by
    unfold Feasible
    refine ⟨fun i => hm0 _, fun i hi => lt_of_lt_of_le hi (hmi i), fun s hs => ?_⟩
    have hinj : Set.InjOn (fun i => cx (S i)) s := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : a < b ∧ ¬ (a < b ∧ cx (S b) ≤ cx (S a)) := hs a ha b hb h
        exact h'.2 ⟨h, le_of_eq hab.symm⟩
      · have h' : b < a ∧ ¬ (b < a ∧ cx (S a) ≤ cx (S b)) := hs b hb a ha h
        exact h'.2 ⟨h, le_of_eq hab⟩
    calc ∑ i ∈ s, m (cx (S i)) = ∑ v ∈ s.image (fun i => cx (S i)), m v := (Finset.sum_image hinj).symm
      _ ≤ ∑ v ∈ univ.image (fun i => cx (S i)), m v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.subset_univ s))
            (fun v _ _ => hm0 v)
      _ = total p := Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) p
      _ = 1 := h1
  have key : ∑ i, p i * Real.log (m (cx (S i))) =
      ∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := by
    calc ∑ i, p i * Real.log (m (cx (S i)))
        = ∑ v ∈ univ.image (fun i => cx (S i)),
            ∑ i ∈ univ.filter (fun i => cx (S i) = v), p i * Real.log (m (cx (S i))) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _).symm
      _ = ∑ v ∈ univ.image (fun i => cx (S i)),
            ∑ i ∈ univ.filter (fun i => cx (S i) = v), p i * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  have hobj : obj p (fun i => m (cx (S i))) =
      -∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := by
    unfold obj
    rw [Finset.sum_neg_distrib, key]
  calc E _ p ≤ obj p (fun i => m (cx (S i))) := E_le_obj _ p hp _ hfeas
    _ = -∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := hobj
    _ = margH p (fun i => cx (S i)) := rfl
/-- `E_{B̄}(p) ≤ H(Y)`. -/
theorem E_complB_le (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (compl (ordB S).rel) p ≤ margH p (fun i => cy (S i)) := by
  set m : ℕ → ℝ := fun v => ∑ j ∈ univ.filter (fun j => cy (S j) = v), p j
  have hm0 : ∀ v, 0 ≤ m v := fun v => Finset.sum_nonneg fun j _ => hp j
  have hmi : ∀ i, p i ≤ m (cy (S i)) := fun i =>
    Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hfeas : Feasible (compl (ordB S).rel) p (fun i => m (cy (S i))) := by
    unfold Feasible
    refine ⟨fun i => hm0 _, fun i hi => lt_of_lt_of_le hi (hmi i), fun s hs => ?_⟩
    have hinj : Set.InjOn (fun i => cy (S i)) s := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : a < b ∧ ¬ (a < b ∧ cy (S b) ≤ cy (S a)) := hs a ha b hb h
        exact h'.2 ⟨h, le_of_eq hab.symm⟩
      · have h' : b < a ∧ ¬ (b < a ∧ cy (S a) ≤ cy (S b)) := hs b hb a ha h
        exact h'.2 ⟨h, le_of_eq hab⟩
    calc ∑ i ∈ s, m (cy (S i)) = ∑ v ∈ s.image (fun i => cy (S i)), m v := (Finset.sum_image hinj).symm
      _ ≤ ∑ v ∈ univ.image (fun i => cy (S i)), m v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.subset_univ s))
            (fun v _ _ => hm0 v)
      _ = total p := Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) p
      _ = 1 := h1
  have key : ∑ i, p i * Real.log (m (cy (S i))) =
      ∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := by
    calc ∑ i, p i * Real.log (m (cy (S i)))
        = ∑ v ∈ univ.image (fun i => cy (S i)),
            ∑ i ∈ univ.filter (fun i => cy (S i) = v), p i * Real.log (m (cy (S i))) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _).symm
      _ = ∑ v ∈ univ.image (fun i => cy (S i)),
            ∑ i ∈ univ.filter (fun i => cy (S i) = v), p i * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  have hobj : obj p (fun i => m (cy (S i))) =
      -∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := by
    unfold obj
    rw [Finset.sum_neg_distrib, key]
  calc E _ p ≤ obj p (fun i => m (cy (S i))) := E_le_obj _ p hp _ hfeas
    _ = -∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := hobj
    _ = margH p (fun i => cy (S i)) := rfl

/-- **Conditional main inequality** (CKLMS and (3) as hypotheses).
Informal: `2H = (E_A + E_Ā) + (E_B + E_B̄) ≤ H(Z) + H(X) + H(Y)` by CKLMS, `layers_total` and `E_compl*_le`. -/
theorem entropy_ineq_of (hC : CKLMS N) (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S)
    (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) + margH p (fun i => cz (S i)) := by
  have hA := hC (ordA S) (ordA_compl S) p hp
  have hB := hC (ordB S) (ordB_compl S) p hp
  have hL := layers_total hCM S hS p hp h1
  have hX := E_complA_le S p hp h1
  have hY := E_complB_le S p hp h1
  linarith

/-- **Theorem 1, entropy form** (unconditional). -/
theorem entropy_ineq (S : Seq3 N) (hS : TwoInc S) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (h1 : total p = 1) :
    2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) + margH p (fun i => cz (S i)) :=
  entropy_ineq_of cklms (commonMinIneq N) S hS p hp h1

/-- `H(X) ≤ log(number of values)` for a probability law. **Proved** in `Q412.lean` (Gibbs, no Jensen). -/
theorem margH_le_log (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) (f : Fin N → ℕ) :
    margH p f ≤ Real.log (nvals f) :=
  margH_le_log_nvals p hp h1 f

/-- **Conditional box bound** (CKLMS and (3) as hypotheses).
Informal: uniform law (`N > 0`), `H = log N`, then `margH_le_log` and exponentiate. -/
theorem box_bound_of (hC : CKLMS N) (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) :
    N ^ 2 ≤ nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) * nvals (fun i => cz (S i)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have i0 : Fin N := ⟨0, hN⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set p : Mass N := fun _ => 1 / (N : ℝ) with hp
  have hp0 : ∀ i, 0 ≤ p i := fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have htot : total p = 1 := by
    unfold total
    rw [show ∑ i, p i = ∑ _i : Fin N, (1 / (N : ℝ)) from rfl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hNr.ne']
  have hH : H p = Real.log N := by
    unfold H
    rw [htot, Real.log_one, mul_zero, zero_sub,
      show ∑ i, p i * Real.log (p i) = ∑ _i : Fin N, (1 / (N : ℝ)) * Real.log (1 / N) from rfl,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hNr.ne', one_mul, one_div, Real.log_inv, neg_neg]
  have he := entropy_ineq_of hC hCM S hS p hp0 htot
  rw [hH] at he
  have hx := margH_le_log p hp0 htot (fun i => cx (S i))
  have hy := margH_le_log p hp0 htot (fun i => cy (S i))
  have hz := margH_le_log p hp0 htot (fun i => cz (S i))
  have pos : ∀ f : Fin N → ℕ, (0 : ℝ) < nvals f := fun f => by
    have : 0 < nvals f := by
      unfold nvals
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
    exact_mod_cast this
  have hxr := pos (fun i => cx (S i))
  have hyr := pos (fun i => cy (S i))
  have hzr := pos (fun i => cz (S i))
  have hlog : Real.log ((N : ℝ) ^ 2) ≤ Real.log ((nvals (fun i => cx (S i)) : ℝ) *
      (nvals (fun i => cy (S i)) : ℝ) * (nvals (fun i => cz (S i)) : ℝ)) := by
    rw [Real.log_pow, Real.log_mul (mul_pos hxr hyr).ne' hzr.ne', Real.log_mul hxr.ne' hyr.ne']
    push_cast
    linarith
  have hle := (Real.log_le_log_iff (pow_pos hNr 2) (mul_pos (mul_pos hxr hyr) hzr)).mp hlog
  exact_mod_cast hle

/-- **Theorem 1** (box form, unconditional): `N² ≤ abc`. -/
theorem box_bound (S : Seq3 N) (hS : TwoInc S) :
    N ^ 2 ≤ nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) * nvals (fun i => cz (S i)) :=
  box_bound_of cklms (commonMinIneq N) S hS


end LohBlueprint
