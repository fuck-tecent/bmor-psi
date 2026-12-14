import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.GraphData
import Conjectures.Goldbach.Ogp05DiskAll.Moment

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll. Band estimates based on Ogp00ElliottAll.Part01.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def goodDegree (n : G) : Prop := (actualPaddingDegree u.data.P n : ℝ) ≤ 6 * GaussDisk.W * u.J

theorem band_degree_sum (n : G) :
    ∑ i, actualPaddingDegree (u.P i) n ≤ actualPaddingDegree u.data.P n := by
  let D (i : Fin u.J) := (u.P i).filter fun p => p ∣ n
  have hd : ((univ : Finset (Fin u.J)):Set (Fin u.J)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (u.hdis i j hij.symm).mono (filter_subset ..) (filter_subset ..)
  change ∑ i, (D i).card ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact mem_filter.mpr ⟨u.hP i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

theorem value_injective (d : u.Label) : Function.Injective (fun i => (d i).val) := by
  intro i j he
  by_contra hij
  change (d i).val = (d j).val at he
  exact disjoint_left.mp (u.hdis i j (Ne.symm hij)) (d i).property (he.symm ▸ (d j).property)

theorem factors_tuple (d : u.Label) : (u.tuple d).primeFactors = univ.image (fun i => (d i).val) :=
  familyTuple_primeFactors (fun i (p : u.P i) => p.val)
    (fun i p => u.hprime i _ p.property) d (u.value_injective d)

theorem center_period (d q n : G) :
    center d (n + u.h * q * d) = center d n :=
  centeredTuple_padding_periodic _ _ _ (fun p hp => dvd_of_mem_primeFactors hp) _ _

theorem center_one (d n : G) : |center d n| ≤ 1 :=
  centeredTuple_abs_le_one _ (fun p hp => prime_of_mem_primeFactors hp) n

private theorem prod_le_mean_pow {J : ℕ} (z : Fin J → ℝ) {c : ℝ} (hc : 0 < c)
    (hz : ∀ i, 0 < z i) (hs : ∑ i, z i ≤ (J:ℝ)*c) : ∏ i, z i ≤ c^J := by
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hz i)) (pow_pos hc _)).mp
  rw [Real.log_prod (fun i _ => (hz i).ne'),Real.log_pow]
  have h := sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (div_pos (hz i) hc))
  simp only [fun i => Real.log_div (hz i).ne' hc.ne',sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_div] at h
  linarith only [h,(div_le_iff₀ hc).mpr hs]

theorem centered_abs_degree (n : G) (hn : u.goodDegree n) :
    ∑ d : u.Label, |center (u.tuple d) n| ≤ (8*GaussDisk.W)^u.J := by
  let a (p : G) := (if p ∣ n then (1:ℝ) else 0) + (gnorm p : ℝ)⁻¹
  let Z (i : Fin u.J) := (actualPaddingDegree (u.P i) n:ℝ) + primeHarmonicMass (u.P i)
  have he (i : Fin u.J) : ∑ p ∈ u.P i, a p = Z i := by
    dsimp only [a,Z]
    rw [sum_add_distrib,mass_eq]
    simp only [actualPaddingDegree,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have htot : ∑ i, Z i ≤ u.J*(8*GaussDisk.W) := by
    dsimp only [Z]
    rw [sum_add_distrib,← Nat.cast_sum]
    have H := sum_le_sum (s:=univ) (fun i _ => u.top i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have H' := le_trans (Nat.cast_le.mpr (u.band_degree_sum n)) hn
    linarith only [H',H]
  have hZ (i : Fin u.J) : 0 < Z i := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (zero_lt_one.trans_le (u.mass i))
  calc
    _ = ∑ x : u.Label, ∏ i, |(if (x i).val ∣ n then (1:ℝ) else 0) - (gnorm (x i).val : ℝ)⁻¹| := by
      apply sum_congr rfl
      intro x _
      rw [center,u.factors_tuple,centeredTuple,prod_image (u.value_injective x).injOn, Finset.abs_prod]
    _ ≤ ∑ x : u.Label, ∏ i, a (x i) := by
      apply sum_le_sum
      intro x _
      apply prod_le_prod₀ (fun i _ => abs_nonneg _)
      intro i _
      exact (abs_sub _ _).trans_eq (by simp [a,apply_ite abs])
    _ = ∏ i, Z i := by
      rw [← Fintype.prod_sum (fun (i : Fin u.J) (p : u.P i) => a p)]
      exact prod_congr rfl fun i _ => (sum_coe_sort (u.P i) a).trans (he i)
    _ ≤ _ := prod_le_mean_pow Z (by have := GaussDisk.W_pos; positivity) hZ htot

theorem centered_sq_degree (n : G) (hn : u.goodDegree n) :
    ∑ d : u.Label, |center (u.tuple d) n|^2 ≤ (8*GaussDisk.W)^u.J := by
  refine (sum_le_sum ?_).trans (u.centered_abs_degree n hn)
  intro d _
  rw [sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (center_one _ _)

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

abbrev Amplitude := G → G → ℂ
def PhaseBound (a : Amplitude) := ∀ d q, ‖a d q‖ ≤ 1

namespace ShiftGraph

variable {L : ℝ} (u : ShiftGraph L)

def edge (d q n m : G) : ℝ :=
  vertexIndicator u.keep n *
    directedIntegerEdge u.Q actualPaddingCoefficient (u.pair d) u.g (center d)
      L u.K u.degreeCut u.h d q n m * vertexIndicator u.keep m

def shifted (f : Bool) (d q n m : G) := if f then u.edge d q n m else u.edge d q m n

lemma shifted_eq (f : Bool) (d q n m : G) :
    u.shifted f d q n m =
      if m = n + (SignedStep.mk f d q).displacement u.h then
        u.weight ⟨f,d,q⟩ n else 0 := by
  cases f
  · simp only [shifted, Bool.false_eq_true, ite_false, edge, backward_edge_as_shift]
    split_ifs with he
    · rw [he]
      unfold weight maskedSignedIntegerWeight
      dsimp only
      ring
    · ring
  · simp only [shifted, ite_true, edge, forward_edge_as_shift]
    split_ifs with he
    · rw [he]
      rfl
    · ring

def edgePhase (a : Amplitude) (minus : Bool) (e : u.Letter) : ℂ :=
  let v := a (u.tuple e.1) e.2.1
  if e.2.2 then (if minus then Complex.I * v else v)
  else (if minus then -Complex.I * star v else star v)

lemma edgePhase_le {a : Amplitude} (ha : PhaseBound a) (minus : Bool) (e : u.Letter) :
    ‖u.edgePhase a minus e‖ ≤ 1 := by
  rcases e with ⟨d,q,b⟩
  cases b <;> cases minus <;>
    simpa [edgePhase, Complex.star_def, norm_mul] using ha (u.tuple d) q

def forward (a : Amplitude) (S : Finset G) (t : G) (d : u.Label) : Matrix S S ℂ :=
  fun i j => ∑ q ∈ u.Q, a (u.tuple d) q *
    (u.edge (u.tuple d) q (i.val+t) (j.val+t) : ℂ)

def part (a : Amplitude) (S : Finset G) (t : G) (minus : Bool)
    (d : u.Label) : Matrix S S ℂ :=
  if minus then minusPart (u.forward a S t d) else plusPart (u.forward a S t d)

theorem part_self (a : Amplitude) (S : Finset G) (t : G) (minus : Bool)
    (d : u.Label) : (u.part a S t minus d).IsHermitian := by
  cases minus
  · exact plusPart_isHermitian _
  · exact minusPart_isHermitian _

abbrev embed (S : Finset G) (x : u.Label × S) : u.Label × G := (x.1,x.2.val)

theorem embed_inj (S : Finset G) : Function.Injective (u.embed S) :=
  by
    intro i j he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Prod.ext h1 (Subtype.ext h2)

def nb (a : Amplitude) (S : Finset G) (t : G) (minus : Bool) :=
  u.lift (u.embed S) (u.edgePhase a minus) t

theorem letter_entry (S : Finset G) (t : G) (d : u.Label) (q : u.Q) (f : Bool)
    (i j : u.Label × S) :
    letterMatrix (u.embed S) (integerShiftNext u.Q u.tuple u.h)
      (translatedWeight u.Q u.tuple u.h (fun _ _ _ => True) u.weight t)
      (d,q,f) i j =
      if i.1 ≠ d ∧ d = j.1 then
        (u.shifted f (u.tuple d) q.val (i.2.val+t) (j.2.val+t) : ℂ) else 0 := by
  have ht : j.2.val + t = i.2.val + t + (SignedStep.mk f (u.tuple d) q).displacement u.h ↔
      i.2.val + (SignedStep.mk f (u.tuple d) q).displacement u.h = j.2.val := by
    rw [add_right_comm, add_left_inj, eq_comm]
  simp only [letterMatrix, embed, integerShiftNext, translatedWeight, physicalShiftWeight,
    shifted_eq, Prod.mk.injEq, and_true, ht]
  by_cases h₁ : i.1 = d <;> by_cases h₂ : d = j.1 <;>
    simp [h₁,h₂]
  split_ifs <;> simp

theorem part_entry (a : Amplitude) (S : Finset G) (t : G) (minus : Bool)
    (d : u.Label) (i j : S) :
    (∑ q : u.Q, ∑ f : Bool, u.edgePhase a minus (d,q,f) *
        (u.shifted f (u.tuple d) q.val (i.val+t) (j.val+t) : ℂ)) =
      u.part a S t minus d i j := by
  have hf (k l : S) : u.forward a S t d k l =
      ∑ q : u.Q, a (u.tuple d) q.val *
        (u.edge (u.tuple d) q.val (k.val+t) (l.val+t) : ℂ) :=
    (sum_coe_sort u.Q (fun q => a (u.tuple d) q *
      (u.edge (u.tuple d) q (k.val+t) (l.val+t) : ℂ))).symm
  cases minus <;>
    simp only [part, Bool.false_eq_true, ite_false, ite_true, plusPart, minusPart,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, hf, star_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  all_goals
    apply sum_congr rfl
    intro q _
    simp [edgePhase, shifted]
    <;> ring

theorem nb_entry (a : Amplitude) (S : Finset G) (t : G) (minus : Bool)
    (i j : u.Label × S) :
    u.nb a S t minus i j =
      if i.1 = j.1 then 0 else u.part a S t minus j.1 i.2 j.2 := by
  unfold nb lift
  rw [Fintype.sum_prod_type, Matrix.sum_apply, sum_eq_single j.1]
  · simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, letter_entry, and_true]
    by_cases he : i.1 = j.1
    · simp [he]
    · simp only [he, ne_eq, not_false_eq_true, ite_true, ite_false]
      exact u.part_entry _ _ _ _ _ _ _
  · intro d _ hd
    simp [Fintype.sum_prod_type, Matrix.sum_apply, letter_entry, hd]
  · simp

end ShiftGraph

end
end GaussTrace

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll. Schur estimates with arbitrary phases.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

theorem matrix_row_of_abs
    (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    {ι : Type*} [Fintype ι] (site : ι → G) (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (M : ι → ι → ℂ) (i : ι)
    (habs : ∀ j : ι, ‖M i j‖ ≤
      ∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|)) :
    ∑ j, ‖M i j‖ *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  calc
    _ ≤ ∑ j, (∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|)) *
        g (site j) / g (site i) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs j) (hg _).le) (hg _).le
    _ = ∑ q ∈ Q, ∑ j, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|) *
        g (site j) / g (site i) := by
      simp only [sum_mul, sum_div]
      rw [sum_comm]
    _ = ∑ q ∈ Q,
        ((∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| * g (site j) / g (site i)) +
          ∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)| * g (site j) / g (site i)) := by
      simp only [add_mul, add_div, sum_add_distrib]
    _ ≤ ∑ q ∈ Q, 2 * |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
      apply sum_le_sum
      intro q hq
      have hf := directedIntegerEdge_forward_row Q u eligible g center L K extra h d site hinj hL.le hu hg q hq i
      have hb := directedIntegerEdge_backward_row Q u eligible g center L K extra h d site hinj hL.le hu hg hperiod q hq i
      exact (add_le_add hf hb).trans_eq (by ring)
    _ = 2 * |center (site i)| * (∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra (site i) q) :=
      (mul_sum ..).symm
    _ ≤ 2 * |center (site i)| * K := mul_le_mul_of_nonneg_left
      (retainedPaddingAtom_sum_le Q u eligible g L K extra _ hL hK) (by positivity)
    _ = _ := by ring

open AllScalesEPSElliott.DirectedSpectral
namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

abbrev bare (d q n m : G) :=
  directedIntegerEdge u.Q actualPaddingCoefficient (u.pair d) u.g (center d)
    L u.K u.degreeCut u.h d q n m

lemma forward_le {a : Amplitude} (ha : PhaseBound a) (S : Finset G) (t : G)
    (d : u.Label) (i j : S) :
    ‖u.forward a S t d i j‖ ≤ ∑ q ∈ u.Q, |u.bare (u.tuple d) q (i.val+t) (j.val+t)| := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (abs_nonneg _) (ha _ _)).trans
  unfold edge vertexIndicator bare
  split_ifs <;> simp

lemma part_le {a : Amplitude} (ha : PhaseBound a) (S : Finset G) (t : G)
    (minus : Bool) (d : u.Label) (i j : S) :
    ‖u.part a S t minus d i j‖ ≤ ∑ q ∈ u.Q,
      (|u.bare (u.tuple d) q (i.val+t) (j.val+t)| + |u.bare (u.tuple d) q (j.val+t) (i.val+t)|) := by
  rw [sum_add_distrib]
  apply le_trans _ (add_le_add (u.forward_le ha S t d i j) (u.forward_le ha S t d j i))
  cases minus
  · simp only [part, Bool.false_eq_true, ite_false, plusPart, Matrix.add_apply,
      Matrix.conjTranspose_apply]
    simpa only [norm_star] using norm_add_le (u.forward a S t d i j) (star (u.forward a S t d j i))
  · simp only [part, ite_true, minusPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_I, one_mul, Matrix.conjTranspose_apply]
    simpa only [norm_star] using norm_sub_le (u.forward a S t d i j) (star (u.forward a S t d j i))

lemma bare_zero (d q i j : G) (hne : center d i ≠ center d j) : u.bare d q i j = 0 := by
  unfold bare directedIntegerEdge
  split_ifs with he
  · exact False.elim (hne (by rw [he.2.1, u.center_period]))
  · rfl

abbrev radius (d : u.Label) (n : G) := 2*u.K*|center (u.tuple d) n|

theorem level {a : Amplitude} (ha : PhaseBound a) (S : Finset G) (t : G) (minus : Bool)
    (d : u.Label) (i j : S) (he : u.part a S t minus d i j ≠ 0) :
    u.radius d (i.val+t) = u.radius d (j.val+t) := by
  suffices hh : center (u.tuple d) (i.val+t) = center (u.tuple d) (j.val+t) by
    rw [radius, radius, hh]
  by_contra hn
  have hb := (norm_pos_iff.mpr he).trans_le (u.part_le ha S t minus d i j)
  simp only [u.bare_zero _ _ _ _ hn, u.bare_zero _ _ _ _ (Ne.symm hn), abs_zero, add_zero, sum_const_zero, lt_self_iff_false] at hb

theorem row (hL : 0 < L) {a : Amplitude} (ha : PhaseBound a) (S : Finset G)
    (t : G) (minus : Bool) (d : u.Label) (i : S) :
    ∑ j, ‖u.part a S t minus d i j‖ * u.g (j.val+t) ≤ u.radius d (i.val+t) * u.g (i.val+t) := by
  rw [← div_le_iff₀ (actualPaddingVertex_pos _ _), sum_div]
  exact matrix_row_of_abs u.Q actualPaddingCoefficient (u.pair (u.tuple d)) u.g
    (center (u.tuple d)) L u.K u.degreeCut u.h (u.tuple d) (fun j : S => j.val+t)
    (fun _ _ he => Subtype.ext (add_right_cancel he)) hL (zero_le_one.trans (cap_one _))
    (fun q _ => actualPaddingCoefficient_nonneg q) (actualPaddingVertex_pos _)
    (fun q _ n => u.center_period _ q n) (u.part a S t minus d) i (u.part_le ha S t minus d i)

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

open scoped NNReal

theorem lifted_pos (J : ℕ) : 0 < liftedBase J := by
  have hk := zero_lt_one.trans_le (cap_one J)
  have := GaussDisk.W_pos
  unfold liftedBase
  positivity

def threshold (J : ℕ) : ℝ≥0 :=
  ⟨exp 200 * (exp 400 * liftedBase J), by have := lifted_pos J; positivity⟩

lemma threshold_pos (J : ℕ) : 0 < (threshold J : ℝ) := by
  change 0 < exp 200 * (exp 400 * liftedBase J)
  have := lifted_pos J
  positivity

lemma threshold_eq (J : ℕ) : (threshold J : ℝ) = exp 600 * liftedBase J := by
  change exp 200 * (exp 400 * liftedBase J) = _
  rw [← mul_assoc, ← exp_add]
  norm_num

lemma two_cap (J : ℕ) : 2 * paddingCap J ≤ (threshold J : ℝ) := by
  rw [threshold_eq, liftedBase]
  have h1 : 2 ≤ exp 600 := by linarith [Real.add_one_le_exp 600]
  have h2 := one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num : (0:ℝ) ≤ 200))
    (one_le_sqrt.mpr GaussDisk.W_one)
  exact mul_le_mul h1 (le_mul_of_one_le_right (zero_le_one.trans (cap_one J))
    (one_le_pow₀ h2)) (zero_le_one.trans (cap_one J)) (exp_pos _).le

lemma threshold_sq (J : ℕ) :
    (2 * paddingCap J)^2 * (8 * GaussDisk.W)^J ≤ (threshold J : ℝ)^2 := by
  have hw := GaussDisk.W_pos
  have hk := zero_lt_one.trans_le (cap_one J)
  have h1 : 2 ≤ exp 600 := by linarith [Real.add_one_le_exp 600]
  have h2 : 8 ≤ exp 200 ^ 2 := by rw [← exp_nat_mul]; norm_num; linarith [Real.add_one_le_exp 400]
  rw [threshold_eq, liftedBase, ← mul_assoc, mul_pow (exp 600 * paddingCap J), pow_right_comm,
    mul_pow (exp 200), sq_sqrt hw.le]
  gcongr

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def exceptional (a : Amplitude) (S : Finset G) (t : G) (minus : Bool) : Prop :=
  ∃ z : ℂ, (threshold u.J : ℝ) ≤ ‖z‖ ∧ ∃ v, v ≠ 0 ∧ (u.nb a S t minus).mulVec v = z • v

def bad (a : Amplitude) (S : Finset G) (t : G) : Prop :=
  u.exceptional a S t false ∨ u.exceptional a S t true

lemma bad_sum (hl : 1000 ≤ L) (X : ℝ) (hx : 0 ≤ X) (a : Amplitude) (S : Finset G)
    (minus : Bool)
    (hm : uniformAverage (fun t : GaussDisk.disk X =>
      hsSquared (u.nb a S t.val minus ^ ⌊L⌋₊)) ≤ (exp 400 * liftedBase u.J) ^ (2 * ⌊L⌋₊)) :
    (((univ : Finset ↥(GaussDisk.disk X)).filter
      (fun t => u.exceptional a S t.val minus)).card : ℝ) ≤
        exp (-(200*L)) * (GaussDisk.disk X).card := by
  let I := ↥(GaussDisk.disk X)
  have hN : 0 < ((GaussDisk.disk X).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, GaussDisk.mem_disk.mpr (GaussDisk.N_zero.le.trans hx)⟩
  let R := exp 400 * liftedBase u.J
  have hp : 0 < R := mul_pos (exp_pos _) (lifted_pos _)
  have ht := large_eigenvalue_origins (univ : Finset I)
    (fun _ => ((GaussDisk.disk X).card : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun t => u.nb a S t.val minus) ⌊L⌋₊ (threshold u.J) (R ^ (2 * ⌊L⌋₊))
    (threshold_pos _) (by
      rw [← mul_sum, ← div_eq_inv_mul]
      simpa only [uniformAverage, Fintype.card_coe] using hm)
  rw [sum_const,nsmul_eq_mul,← div_pow] at ht
  have he : R / (threshold u.J : ℝ) = exp (-200) := by
    change R / (exp 200 * R) = _
    rw [exp_neg]
    field_simp
  rw [he, ← exp_nat_mul] at ht
  rw [← div_le_iff₀ hN, div_eq_mul_inv]
  apply ht.trans
  apply exp_le_exp.mpr
  push_cast
  linarith [Nat.lt_floor_add_one L]

theorem eventually_bad :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ (S : Finset G), (S.card : ℝ) ≤ exp (415 * L) → ∀ (a : Amplitude), PhaseBound a →
      (((univ : Finset ↥(GaussDisk.disk X)).filter (fun t => u.bad a S t.val)).card : ℝ) ≤
        2 * exp (-(200*L)) * (GaussDisk.disk X).card := by
  filter_upwards [eventually_moment, eventually_ge_atTop (1000:ℝ)] with L hm hl
  intro u X hx S hs a ha
  have hv : (Fintype.card (u.Label × S) : ℝ) ≤ exp (418 * L) := by
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    exact (mul_le_mul (u.card_label hl) hs (by positivity) (exp_pos _).le).trans_eq
      (by rw [← exp_add,show 3*L+415*L = 418*L by ring])
  have H (minus : Bool) := u.bad_sum hl X ((exp_pos _).le.trans hx) a S minus
    (hm u X hx _ (u.embed S) (u.embed_inj S) hv _ (u.edgePhase_le ha minus))
  have hfilter : (univ : Finset ↥(GaussDisk.disk X)).filter (fun t => u.bad a S t.val) =
      (univ.filter fun t : GaussDisk.disk X => u.exceptional a S t.val false) ∪
      (univ.filter fun t : GaussDisk.disk X => u.exceptional a S t.val true) := by
    ext
    rw [mem_filter, mem_union, mem_filter, mem_filter]
    simp only [mem_univ, true_and, bad]
  rw [hfilter, mul_assoc, two_mul]
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  exact add_le_add (H false) (H true)

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real WithLp
open scoped Classical
noncomputable section

/- The testing argument follows Ogp00ElliottAll.Part02 for complex phases. -/
namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def sites (S : Finset G) (t : G) := (univ : Finset ↥S).filter fun i =>
  u.goodDegree (i.val+t) ∧ u.degreeCut (i.val+t)

def op (a : Amplitude) (S : Finset G) (t : G) (minus : Bool) (d : u.Label) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (u.part a S t minus d)

def compression (a : Amplitude) (S : Finset G) (t : G) (minus : Bool) :=
  cutoffOp (u.sites S t) * (∑ d, u.op a S t minus d) * cutoffOp (u.sites S t)

theorem compression_bound (hL : 0 < L) {a : Amplitude} (ha : PhaseBound a) (S : Finset G)
    (t : G) (minus : Bool) (hgood : ¬ u.exceptional a S t minus) :
    ‖u.compression a S t minus‖ ≤ 3 * (threshold u.J : ℝ) := by
  have hk := zero_lt_one.trans_le (cap_one u.J)
  refine matrix_compression_of_rows _ _ (u.nb a S t minus) (threshold u.J)
    (u.nb_entry a S t minus) ?_ (u.part_self a S t minus)
    (fun i => u.g (i.val+t)) (fun d i => u.radius d (i.val+t))
    (fun _ => actualPaddingVertex_pos _ _) ?_ ?_ (u.level ha S t minus) (u.row hL ha S t minus) ?_
  · intro z v hv he
    exact le_of_lt (lt_of_not_ge fun hz => hgood ⟨z,hz,v,hv,he⟩)
  · intro d i
    unfold radius K
    positivity
  · intro d i
    exact (mul_le_of_le_one_right (show 0 ≤ 2*u.K by unfold K; positivity)
      (center_one _ _)).trans (two_cap _)
  · intro i hi
    simp only [radius, mul_pow (2*u.K), ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (u.centered_sq_degree _ (mem_filter.mp hi).2.1)
      (sq_nonneg _)).trans (threshold_sq _)

def test (S : Finset G) (t : G) (f : G → ℂ) : EuclideanSpace ℂ ↥S := toLp 2 fun i =>
  if i ∈ u.sites S t then (u.g (i.val+t) : ℂ) * f (i.val+t) else 0

theorem test_fixed (S : Finset G) (t : G) (f : G → ℂ) :
    cutoffOp (u.sites S t) (u.test S t f) = u.test S t f := by
  apply ofLp_injective
  funext i
  change (cutoffOp _ _ i) = _
  rw [cutoffOp_apply]
  by_cases h : i ∈ u.sites S t <;> simp [h,test]

def formOp (a : Amplitude) (S : Finset G) (t : G) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (∑ d, u.forward a S t d)

private theorem split_forward (a : Amplitude) (S : Finset G) (t : G) :
    u.formOp a S t = (1/2 : ℂ) • ((∑ d, u.op a S t false d) -
      Complex.I • ∑ d, u.op a S t true d) := by
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S)
  have h := congrArg Φ (reconstruct_directed (∑ d, u.forward a S t d))
  simp only [op,← map_sum,part,Bool.false_eq_true, ↓reduceIte,plusPart,minusPart,
    ← Finset.smul_sum, sum_add_distrib, sum_sub_distrib]
  simp only [plusPart,minusPart, Matrix.conjTranspose_sum,map_smul, map_sub] at h
  simpa only [formOp, Φ, map_smul, map_sub] using h

private theorem test_compress (a : Amplitude) (S : Finset G) (t : G) (minus : Bool)
    (f g : G → ℂ) :
    inner ℂ (u.test S t f) (u.compression a S t minus (u.test S t g)) =
    inner ℂ (u.test S t f) ((∑ d, u.op a S t minus d) (u.test S t g)) := by
  simp only [compression, mul_apply_eq_comp, u.test_fixed]
  have he := (cutoffOp_projection (u.sites S t)).isSelfAdjoint.isSymmetric
    (u.test S t f) ((∑ d, u.op a S t minus d) (u.test S t g))
  exact he.symm.trans (congrArg (fun x => inner ℂ x _) (u.test_fixed S t f))

def form (a : Amplitude) (S : Finset G) (t : G) (f g : G → ℂ) :=
  inner ℂ (u.test S t (fun n => star (f n))) (u.formOp a S t (u.test S t g))

theorem good_test (hL : 0 < L) {a : Amplitude} (ha : PhaseBound a) (S : Finset G)
    (f g : G → ℂ) {X : ℝ} (s : Finset ↥(GaussDisk.disk X))
    (hok : ∀ t ∈ s, ¬u.bad a S t.val) :
    ‖∑ t ∈ s, u.form a S t.val f g‖ ≤
      (3 * (threshold u.J : ℝ)) * (sqrt (∑ t ∈ s, ‖u.test S t.val (fun n => star (f n))‖ ^ 2) *
        sqrt (∑ t ∈ s, ‖u.test S t.val g‖^2)) := by
  let F (minus : Bool) := ∑ t ∈ s, inner ℂ (u.test S t.val (fun n => star (f n)))
    (u.compression a S t.val minus (u.test S t.val g))
  have hexc (t) (ht : t ∈ s) (minus) : ¬u.exceptional a S t.val minus := by
    cases minus
    · exact fun h => hok t ht (Or.inl h)
    · exact fun h => hok t ht (Or.inr h)
  have bound minus := two_vector_block_test s (fun t => u.compression a S t.val minus)
    (fun t => u.test S t.val (fun n => star (f n))) (fun t => u.test S t.val g)
    (show 0 ≤ 3 * (threshold u.J : ℝ) by positivity)
    (fun t ht => u.compression_bound hL ha S t.val minus (hexc t ht minus))
  have heq : (∑ t ∈ s, u.form a S t.val f g) = (1/2 : ℂ) * (F false - Complex.I * F true) := by
    simp only [form, F, u.test_compress, mul_sub, mul_sum, ← sum_sub_distrib, u.split_forward,
      smul_apply, sub_apply, inner_smul_right, inner_sub_right]
  rw [heq,norm_mul]
  have hs := norm_sub_le (F false) (Complex.I * F true)
  rw [norm_mul,Complex.norm_I,one_mul] at hs
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  linarith only [hs,show ‖F false‖ ≤ _ from bound false,show ‖F true‖ ≤ _ from bound true]

end ShiftGraph
