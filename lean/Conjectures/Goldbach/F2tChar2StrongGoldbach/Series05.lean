import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27a1FrobSplitAndMobiusFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2ABinPackAndRankinFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series02
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Subspaces
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

-- Adapted for this bundle from SuperPolyChar2.Part63EulerRelative. See entry for licenses and changes.
section Part63EulerRelative
namespace SuperPolyChar2.Part63.EulerRelative

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def survive (Q : ℝ) (hit : Prop) : ℝ :=
  1 - (if hit then 1 else 2) / Q

set_option maxHeartbeats 4000000 in
def sigma (Q : ℝ) (hit : Prop) : ℝ :=
  if hit then Q / (Q - 1) else 1 - 1 / (Q - 1) ^ 2

set_option maxHeartbeats 4000000 in
def allowed (Q : ℝ) (hit : Prop) : Prop :=
  2 ≤ Q ∧ (Q = 2 → hit)

set_option maxHeartbeats 4000000 in
theorem survive_count {k : Type*} [Field k] [Fintype k] (a b : k) :
    ((univ \ ({a, b} : Finset k)).card : ℝ) / Fintype.card k =
      survive (Fintype.card k) (a = b) := by
  have hc := Fintype.one_lt_card (α := k)
  have hpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast (Fintype.card_pos (α := k))
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  by_cases hab : a = b
  · rw [hab, pair_eq_singleton, card_singleton, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, survive, ite_true]
    field_simp
  · rw [card_pair hab, Nat.cast_sub (by omega)]
    simp only [Nat.cast_ofNat, survive, ite_eq_right hab]
    field_simp

set_option maxHeartbeats 4000000 in
theorem survive_eq {Q : ℝ} (hQ : 2 ≤ Q) (hit : Prop) :
    survive Q hit = (1 - 1 / Q) ^ 2 * sigma Q hit := by
  have h : 0 < Q := by linarith
  have h' : 0 < Q - 1 := by linarith
  unfold survive sigma
  split <;> field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem survive_pos_iff {Q : ℝ} (hQ : 2 ≤ Q) (hit : Prop) :
    0 < survive Q hit ↔ allowed Q hit := by
  have h : 0 < Q := by linarith
  rw [survive, sub_pos, div_lt_iff₀ h, one_mul]
  by_cases hh : hit
  · rw [ite_eq_left hh]
    exact iff_of_true (by linarith) ⟨hQ, fun _ => hh⟩
  · rw [ite_eq_right hh]
    exact ⟨fun hlt => ⟨hQ, fun heq => (hlt.ne' heq).elim⟩,
      fun ha => lt_of_le_of_ne hQ (fun heq => hh (ha.2 heq.symm))⟩

set_option maxHeartbeats 4000000 in
theorem sigma_pos {Q : ℝ} {hit : Prop} (ha : allowed Q hit) : 0 < sigma Q hit := by
  have h := (survive_pos_iff ha.1 hit).mpr ha
  rw [survive_eq ha.1] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

set_option maxHeartbeats 4000000 in
def loss (Q : ℝ) : ℝ := if 2 < Q then 1 / (Q - 1) ^ 2 else 0

set_option maxHeartbeats 4000000 in
theorem loss_nonneg (Q : ℝ) : 0 ≤ loss Q := by
  unfold loss
  split <;> positivity

set_option maxHeartbeats 4000000 in
theorem loss_lt_one (Q : ℝ) : loss Q < 1 := by
  unfold loss
  split
  · rename_i hQ
    have hp : 0 < Q - 1 := by linarith
    exact (div_lt_one (sq_pos_of_pos hp)).mpr (by nlinarith [sq_nonneg (Q - 2)])
  · norm_num

set_option maxHeartbeats 4000000 in
theorem one_sub_loss_le {Q : ℝ} {hit : Prop} (ha : allowed Q hit) :
    1 - loss Q ≤ sigma Q hit := by
  have hQ := ha.1
  by_cases hh : hit
  · rw [sigma, ite_eq_left hh]
    exact le_trans (sub_le_self _ (loss_nonneg Q))
      ((le_div_iff₀ (show 0 < Q - 1 by linarith)).mpr (by linarith))
  · have hgt : 2 < Q := lt_of_le_of_ne hQ (fun h => hh (ha.2 h.symm))
    rw [loss, ite_eq_left hgt, sigma, ite_eq_right hh]

section Finite

variable {ι : Type*} {Q : ι → ℝ} {H : ι → Prop} {s t : Finset ι}

set_option maxHeartbeats 4000000 in
theorem prod_survive (ha : ∀ p ∈ s, allowed (Q p) (H p)) :
    (∏ p ∈ s, survive (Q p) (H p)) =
      (∏ p ∈ s, (1 - 1 / Q p) ^ 2) * ∏ p ∈ s, sigma (Q p) (H p) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => survive_eq (ha p hp).1 _)

set_option maxHeartbeats 4000000 in
theorem prod_sigma_lower (ha : ∀ p ∈ s, allowed (Q p) (H p)) :
    1 - ∑ p ∈ s, loss (Q p) ≤ ∏ p ∈ s, sigma (Q p) (H p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ i ∈ s, allowed (Q i) (H i) :=
      fun i hi => ha i (mem_insert_of_mem hi)
    rw [sum_insert hp, prod_insert hp]
    calc
      _ ≤ (1 - loss (Q p)) * (1 - ∑ i ∈ s, loss (Q i)) := by
        have hsum := sum_nonneg (s := s) (fun i _ => loss_nonneg (Q i))
        nlinarith only [mul_nonneg (loss_nonneg (Q p)) hsum]
      _ ≤ (1 - loss (Q p)) * ∏ i ∈ s, sigma (Q i) (H i) :=
        mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr (loss_lt_one _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_sub_loss_le (ha p (mem_insert_self _ _)))
        (prod_nonneg (fun i hi => (sigma_pos (hs i hi)).le))

set_option maxHeartbeats 4000000 in
theorem prod_sigma_le_of_complement [DecidableEq ι]
    (hst : s ⊆ t) (ha : ∀ p ∈ s, allowed (Q p) (H p))
    {c : ℝ} (hc : 0 < c) (hcomp : c ≤ ∏ p ∈ t \ s, sigma (Q p) (H p)) :
    (∏ p ∈ s, sigma (Q p) (H p)) ≤ (∏ p ∈ t, sigma (Q p) (H p)) / c := by
  rw [le_div_iff₀' hc]
  exact (mul_le_mul_of_nonneg_right hcomp
    (prod_nonneg (fun i hi => (sigma_pos (ha i hi)).le))).trans_eq (prod_sdiff hst)

set_option maxHeartbeats 4000000 in
theorem prod_sigma_le_of_loss [DecidableEq ι]
    (hst : s ⊆ t) (ha : ∀ p ∈ t, allowed (Q p) (H p))
    (hl : (∑ p ∈ t \ s, loss (Q p)) < 1) :
    (∏ p ∈ s, sigma (Q p) (H p)) ≤ (∏ p ∈ t, sigma (Q p) (H p)) /
      (1 - ∑ p ∈ t \ s, loss (Q p)) :=
  prod_sigma_le_of_complement hst (fun p hp => ha p (hst hp)) (sub_pos.mpr hl)
    (prod_sigma_lower (fun p hp => ha p (mem_sdiff.mp hp).1))

set_option maxHeartbeats 4000000 in
private theorem relax_aux {A B : ι → ℝ}
    (ha : ∀ p ∈ s, 1 / 2 ≤ A p) (hb : ∀ p ∈ s, 0 ≤ B p) :
    (1 - 2 * ∑ p ∈ s, B p) * (∏ p ∈ s, (A p + B p)) ≤ ∏ p ∈ s, A p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ha' : ∀ i ∈ s, 1 / 2 ≤ A i := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, 0 ≤ B i := fun i hi => hb i (mem_insert_of_mem hi)
    have hap := ha p (mem_insert_self _ _)
    have hbp := hb p (mem_insert_self _ _)
    have hstep : (1 - 2 * (B p + ∑ i ∈ s, B i)) * (A p + B p) ≤
        A p * (1 - 2 * ∑ i ∈ s, B i) := by
      nlinarith only [sq_nonneg (B p), mul_nonneg hbp (sum_nonneg hb'),
        mul_nonneg hbp (sub_nonneg.mpr hap)]
    have hn : 0 ≤ ∏ i ∈ s, (A i + B i) :=
      prod_nonneg fun i hi => add_nonneg (le_trans (by norm_num) (ha' i hi)) (hb' i hi)
    rw [sum_insert hp, prod_insert hp, prod_insert hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hn).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih ha' hb') (by linarith))

set_option maxHeartbeats 4000000 in
theorem prod_relax_le_two {A B : ι → ℝ}
    (ha : ∀ p ∈ s, 1 / 2 ≤ A p) (hb : ∀ p ∈ s, 0 ≤ B p)
    (hbudget : (∑ p ∈ s, B p) ≤ 1 / 4) :
    (∏ p ∈ s, (A p + B p)) ≤ 2 * ∏ p ∈ s, A p := by
  have hn : 0 ≤ ∏ i ∈ s, (A i + B i) :=
    prod_nonneg fun i hi => add_nonneg (le_trans (by norm_num) (ha i hi)) (hb i hi)
  have h := (mul_le_mul_of_nonneg_right
    (show 1 / 2 ≤ 1 - 2 * ∑ p ∈ s, B p by linarith) hn).trans (relax_aux ha hb)
  linarith only [h]

end Finite

set_option maxHeartbeats 4000000 in
private def layer (k : ℕ) : ℝ :=
  if 2 ≤ k then (16 / 9) / 2 ^ k else 0

set_option maxHeartbeats 4000000 in
private theorem layer_sum (n : ℕ) :
    (∑ k ∈ range (n + 2), layer k) = 8 / 9 * (1 - 1 / (2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num [layer, sum_range_succ]
  | succ n ih =>
    rw [show n.succ + 2 = (n + 2) + 1 by omega, sum_range_succ, ih,
      layer, ite_eq_left (by omega : 2 ≤ n + 2), pow_add, pow_succ]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
private theorem layer_cost (k : ℕ) : (2 : ℝ) ^ k * loss (2 ^ k) ≤ layer k := by
  by_cases hk : 2 ≤ k
  · have h : 4 ≤ (2 : ℝ) ^ k := by
      exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    rw [layer, ite_eq_left hk, loss, ite_eq_left (by linarith : (2 : ℝ) < 2 ^ k)]
    have hp : 0 < (2 : ℝ) ^ k - 1 := by linarith
    field_simp
    nlinarith only [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ k - 4)
      (by linarith : 0 ≤ 7 * (2 : ℝ) ^ k - 4)]
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [layer, loss]

section Polynomials

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def size (P : K[X]) : ℝ := (qK K : ℝ) ^ P.natDegree

set_option maxHeartbeats 4000000 in
private theorem size_eq (P : K[X]) :
    size P = (2 : ℝ) ^ (rankK K * P.natDegree) := by
  rw [size, qK_eq_two_pow_rankK, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

set_option maxHeartbeats 4000000 in
private theorem layer_card (S : Finset K[X]) (hm : ∀ P ∈ S, P.Monic) (k : ℕ) :
    (S.filter fun P => rankK K * P.natDegree = k).card ≤ 2 ^ k := by
  let T := S.filter fun P => rankK K * P.natDegree = k
  by_cases ht : T.Nonempty
  · obtain ⟨A, hA⟩ := ht
    have he := (mem_filter.mp hA).2
    have hsub : T ⊆ univ.image (fun Y : MonicDegK K A.natDegree => Y.val) := by
      intro P hP
      obtain ⟨hp, hdeg⟩ := mem_filter.mp hP
      have heq := Nat.eq_of_mul_eq_mul_left (one_le_rankK (K := K)) (hdeg.trans he.symm)
      exact mem_image.mpr ⟨⟨P, hm P hp, heq⟩, mem_univ _, rfl⟩
    apply (card_le_card hsub).trans
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK,
      qK_eq_two_pow_rankK, ← pow_mul, he]
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)).le.trans (Nat.zero_le _)

set_option maxHeartbeats 4000000 in
theorem loss_sum_le (S : Finset K[X]) (hm : ∀ P ∈ S, P.Monic) :
    (∑ P ∈ S, loss (size P)) ≤ 8 / 9 := by
  let e := fun P : K[X] => rankK K * P.natDegree
  let n := S.sup e
  have hmap : ∀ P ∈ S, e P ∈ range (n + 2) := by
    intro P hp
    have hle : e P ≤ n := le_sup hp
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ range (n + 2), layer k := by
      apply sum_le_sum
      intro k _
      rw [sum_congr rfl (g := fun _ => loss (2 ^ k)) (fun P hp => by
        rw [size_eq, show rankK K * P.natDegree = k from (mem_filter.mp hp).2]),
        sum_const, nsmul_eq_mul]
      have hc : ((S.filter fun P => e P = k).card : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast layer_card S hm k
      exact (mul_le_mul_of_nonneg_right hc (loss_nonneg _)).trans (layer_cost k)
    _ ≤ _ := by
      rw [layer_sum]
      nlinarith only [show 0 ≤ 1 / (2 : ℝ) ^ n by positivity]

variable {S T : Finset K[X]} {h : K[X]}

set_option maxHeartbeats 4000000 in
theorem hit_at_two {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (hadm : qK K = 2 → X * (X + 1) ∣ h) (hn : qK K ^ P.natDegree = 2) :
    P ∣ h := by
  have hd : 1 ≤ P.natDegree := hi.natDegree_pos
  have hq : qK K = 2 := by
    have he := Nat.pow_le_pow_right (qK_pos (K := K)) hd
    rw [pow_one, hn] at he
    exact le_antisymm he two_le_qK
  have heq : P.natDegree = 1 := by
    rw [hq] at hn
    by_contra hne
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2 ≤ P.natDegree)
    rw [hn] at hle
    norm_num at hle
  have hu : ({0, 1} : Finset K) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_pair zero_ne_one]
    exact hq.le
  have hc : P.coeff 0 ∈ ({0, 1} : Finset K) := by rw [hu]; exact mem_univ _
  apply dvd_trans _ (hadm hq)
  rw [hm.eq_X_add_C heq]
  rcases mem_insert.mp hc with hc | hc
  · rw [hc, C_0, add_zero]
    exact dvd_mul_right _ _
  · rw [mem_singleton.mp hc, C_1]
    exact dvd_mul_left _ _

set_option maxHeartbeats 4000000 in
theorem allowed_of_irreducible {P : K[X]} (hp : Irreducible P)
    (hh : qK K ^ P.natDegree = 2 → P ∣ h) : allowed (size P) (P ∣ h) := by
  have hq : 2 ≤ qK K ^ P.natDegree := by
    have he := Nat.pow_le_pow_right (qK_pos (K := K)) hp.natDegree_pos
    exact two_le_qK.trans (by simpa using he)
  unfold size
  exact ⟨by exact_mod_cast hq, fun he => hh (by exact_mod_cast he)⟩

set_option maxHeartbeats 4000000 in
theorem prod_sigma_ge_ninth (hm : ∀ P ∈ S, P.Monic)
    (ha : ∀ P ∈ S, allowed (size P) (P ∣ h)) :
    (1 : ℝ) / 9 ≤ ∏ P ∈ S, sigma (size P) (P ∣ h) := by
  exact le_trans (by linarith only [loss_sum_le S hm]) (prod_sigma_lower ha)

set_option maxHeartbeats 4000000 in
theorem prod_sigma_le_nine (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (ha : ∀ P ∈ T, allowed (size P) (P ∣ h)) :
    (∏ P ∈ S, sigma (size P) (P ∣ h)) ≤ 9 * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have hc : (1 : ℝ) / 9 ≤ ∏ P ∈ T \ S, sigma (size P) (P ∣ h) :=
    prod_sigma_ge_ninth (fun P hp => hm P (mem_sdiff.mp hp).1)
      (fun P hp => ha P (mem_sdiff.mp hp).1)
  have hh := prod_sigma_le_of_complement hst (fun P hp => ha P (hst hp))
    (by norm_num : (0 : ℝ) < 1 / 9) hc
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem prod_survive_le_nine (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P)
    (hh : ∀ P ∈ T, qK K ^ P.natDegree = 2 → P ∣ h) :
    (∏ P ∈ S, survive (size P) (P ∣ h)) ≤
      (∏ P ∈ S, (1 - 1 / size P) ^ 2) * (9 * ∏ P ∈ T, sigma (size P) (P ∣ h)) := by
  have ha := fun P hp => allowed_of_irreducible (hi P hp) (hh P hp)
  rw [prod_survive (fun P hp => ha P (hst hp))]
  exact mul_le_mul_of_nonneg_left (prod_sigma_le_nine hst hm ha)
    (prod_nonneg (fun _ _ => sq_nonneg _))

set_option maxHeartbeats 4000000 in
theorem prod_relaxed_survive_le (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P)
    (hadm : qK K = 2 → X * (X + 1) ∣ h)
    (hq : ∀ P ∈ S, 4 ≤ size P) {B : K[X] → ℝ}
    (hb : ∀ P ∈ S, 0 ≤ B P) (hbudget : (∑ P ∈ S, B P) ≤ 1 / 4) :
    (∏ P ∈ S, (survive (size P) (P ∣ h) + B P)) ≤
      18 * (∏ P ∈ S, (1 - 1 / size P) ^ 2) * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have ha : ∀ P ∈ S, 1 / 2 ≤ survive (size P) (P ∣ h) := by
    intro P hp
    have hP := hq P hp
    rw [survive, le_sub_comm, div_le_iff₀ (by linarith : 0 < size P)]
    split <;> linarith
  refine (prod_relax_le_two ha hb hbudget).trans ?_
  have hh := fun P hp => hit_at_two (hm P hp) (hi P hp) hadm
  exact (mul_le_mul_of_nonneg_left (prod_survive_le_nine hst hm hi hh)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
def bump (h : K[X]) (a : ℝ) (P : K[X]) : ℝ :=
  if P ∣ h then 0 else a * P.natDegree / size P

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bump_nonneg (h P : K[X]) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ bump h a P := by
  unfold bump size
  split <;> positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem survive_add_bump (h P : K[X]) (a : ℝ) :
    survive (size P) (P ∣ h) + bump h a P =
      1 - (if P ∣ h then 1 else 2 - a * P.natDegree) / size P := by
  by_cases hp : P ∣ h
  · simp [survive, bump, hp]
  · simp only [survive, bump, ite_eq_right hp]
    ring

set_option maxHeartbeats 4000000 in
theorem sum_bump_le (h : K[X]) {a : ℝ} {z : ℕ} (ha : 0 ≤ a)
    (hm : ∀ P ∈ S, P.Monic) (hi : ∀ P ∈ S, Irreducible P)
    (hz : ∀ P ∈ S, P.natDegree ≤ z) :
    (∑ P ∈ S, bump h a P) ≤ a * z := by
  have hmap : ∀ P ∈ S, P.natDegree ∈ Icc 1 z :=
    fun P hp => mem_Icc.mpr ⟨(hi P hp).natDegree_pos, hz P hp⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _d ∈ Icc 1 z, a := by
      apply sum_le_sum
      intro d hd
      let U := S.filter fun P => P.natDegree = d
      have hs : U ⊆ monicIrredFinsetK K d := by
        intro P hp
        obtain ⟨hP, he⟩ := mem_filter.mp hp
        exact mem_monicIrredFinsetK.mpr ⟨hm P hP, he, hi P hP⟩
      have hc : (d : ℝ) * U.card ≤ (qK K : ℝ) ^ d := by
        have hc' : U.card ≤ Iq K d := card_le_card hs
        exact_mod_cast (Nat.mul_le_mul_left d hc').trans
          (Iq_upper_bound (K := K) (mem_Icc.mp hd).1)
      have hq : 0 < (qK K : ℝ) := by exact_mod_cast (qK_pos (K := K))
      calc
        _ ≤ ∑ _P ∈ U, a * d / (qK K : ℝ) ^ d := by
          apply sum_le_sum
          intro P hp
          rw [bump, size, (mem_filter.mp hp).2]
          split
          · positivity
          · exact le_rfl
        _ = a * (d * (U.card : ℝ)) / (qK K : ℝ) ^ d := by
          rw [sum_const, nsmul_eq_mul]
          ring
        _ ≤ a := (div_le_iff₀ (pow_pos hq _)).mpr (mul_le_mul_of_nonneg_left hc ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

set_option maxHeartbeats 4000000 in
theorem prod_moving_sieve_le (hst : S ⊆ T) (hm : ∀ P ∈ T, P.Monic)
    (hi : ∀ P ∈ T, Irreducible P) (hadm : qK K = 2 → X * (X + 1) ∣ h)
    {z : ℕ} (hdeg : ∀ P ∈ S, 2 ≤ P.natDegree ∧ P.natDegree ≤ z)
    {a : ℝ} (ha : 0 ≤ a) (haz : a * z ≤ 1 / 4) :
    (∏ P ∈ S, (1 - (if P ∣ h then 1 else 2 - a * P.natDegree) / size P)) ≤
      18 * (∏ P ∈ S, (1 - 1 / size P) ^ 2) * ∏ P ∈ T, sigma (size P) (P ∣ h) := by
  have hq : ∀ P ∈ S, 4 ≤ size P := by
    intro P hp
    have hb : 4 ≤ qK K ^ P.natDegree := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ qK K ^ 2 := Nat.pow_le_pow_left two_le_qK _
        _ ≤ _ := Nat.pow_le_pow_right qK_pos (hdeg P hp).1
    unfold size
    exact_mod_cast hb
  have hsum := sum_bump_le (S := S) h ha (fun P hp => hm P (hst hp))
    (fun P hp => hi P (hst hp)) (fun P hp => (hdeg P hp).2)
  have hbound := prod_relaxed_survive_le hst hm hi hadm hq
    (fun P _ => bump_nonneg h P ha) (hsum.trans haz)
  simpa only [survive_add_bump] using hbound

end Polynomials

end
end SuperPolyChar2.Part63.EulerRelative

end Part63EulerRelative

-- Adapted for this bundle from SuperPolyChar2.Part43aPrimeComposition. See entry for licenses and changes.
section Part43aPrimeComposition
namespace SuperPolyChar2.Part43a

open Polynomial GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical

set_option maxHeartbeats 4000000 in
private theorem quadratic_trace {E : Type*} [Field E] [Fintype E] [CharP E 2] (a : E) :
    Irreducible (X^2 + X - C a : E[X]) ↔ trK a ≠ 0 := by
  let p : E[X] := X^2 + X - C a
  have hd : p.natDegree = 2 := by
    unfold p
    compute_degree!
  have hn : p ≠ 0 := by intro h; simp [h] at hd
  change Irreducible p ↔ ¬trK a = 0
  rw [Char2Chowla.Part18b2.artin_schreier_surj_ker_tr trK trK_sq trK_ne_zero a]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hn]
  simp [p, IsRoot, sub_eq_zero]

set_option maxHeartbeats 4000000 in
theorem prime_comp_iff_nextCoeff {Q : (Polynomial (ZMod 2))} (hm : Q.Monic) (hi : Irreducible Q) :
    Irreducible (Q.comp (X^2 + X)) ↔ Q.nextCoeff ≠ 0 := by
  let : Fact (Irreducible Q) := ⟨hi⟩
  let :=  (AdjoinRoot.powerBasis hi.ne_zero).finite
  let : CharP (AdjoinRoot Q) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 Q hi
  let : Fintype (AdjoinRoot Q) := GoldbachF2tExp2CorrAux.Part27a3A.fintypeAdjoinRootK Q
  have ht : trK (AdjoinRoot.root Q) = Q.nextCoeff := by
    have h := (AdjoinRoot.powerBasis hi.ne_zero).trace_gen_eq_nextCoeff_minpoly
    rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm, AdjoinRoot.powerBasis_gen,
      CharTwo.neg_eq] at h
    convert! h using 1
    unfold trK
    rw [show ZMod.algebra (AdjoinRoot Q) 2 = (inferInstance : Algebra (ZMod 2) (AdjoinRoot Q))
      from Subsingleton.elim _ _]
    rfl
  rw [irreducible_comp_iff, and_iff_right hi, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, quadratic_trace, ht]

set_option maxHeartbeats 4000000 in
theorem prime_degree_le_comp_factor {Q P : (Polynomial (ZMod 2))} (hm : Q.Monic) (hi : Irreducible Q)
    (hp : Irreducible P) (hd : P ∣ Q.comp (X^2+X)) : Q.natDegree ≤ P.natDegree := by
  let : Fact (Irreducible P) := ⟨hp⟩
  let := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let a : AdjoinRoot P := aeval (AdjoinRoot.root P) (X^2+X : (Polynomial (ZMod 2)))
  have hz : aeval a Q = 0 := by
    change aeval (aeval (AdjoinRoot.root P) (X^2+X : (Polynomial (ZMod 2)))) Q = 0
    rw [← aeval_comp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  rw [minpoly.eq_of_irreducible_of_monic hi hz hm]
  exact (minpoly.natDegree_le a).trans_eq (AdjoinRoot.powerBasis hp.ne_zero).finrank

set_option maxHeartbeats 4000000 in
theorem prime_comp_factor_count_two {Q : (Polynomial (ZMod 2))} (hm : Q.Monic) (hi : Irreducible Q)
    (htr : Q.nextCoeff = 0) :
    (UniqueFactorizationMonoid.normalizedFactors (Q.comp (X^2+X))).card = 2 := by
  classical
  let L : (Polynomial (ZMod 2)) := X^2 + X
  let F := Q.comp L
  let S := UniqueFactorizationMonoid.normalizedFactors F
  have hL : L.natDegree = 2 := by unfold L; compute_degree!
  have hLm : L.Monic := (monic_X.pow 2).add_of_left (by simp)
  have hFm : F.Monic := hm.comp hLm (by omega)
  have hFdeg : F.natDegree = Q.natDegree * 2 := by simp [F, natDegree_comp, hL]
  have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have hlo : S.card * Q.natDegree ≤ F.natDegree := by
    have hh : ∀ x ∈ S.map natDegree, Q.natDegree ≤ x := by
      intro x hx
      obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
      exact prime_degree_le_comp_factor hm hi
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have hbound := Multiset.card_nsmul_le_sum hh
    rw [Multiset.card_map, nsmul_eq_mul] at hbound
    have hsum : (S.map natDegree).sum = F.natDegree := sum_natDegree_normalizedFactors F
    exact hbound.trans_eq hsum
  have hne : S.card ≠ 0 := by
    intro h
    rw [h, zero_mul] at hlo
    have hz := Multiset.card_eq_zero.mp h
    have hs : (S.map natDegree).sum = F.natDegree := sum_natDegree_normalizedFactors F
    simp [hz] at hs
    omega
  have hno : S.card ≠ 1 := by
    intro h
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp h
    have hp : P ∈ S := by simp [hP]
    have hir := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hp
    have hf : Associated S.prod F := UniqueFactorizationMonoid.prod_normalizedFactors hFm.ne_zero
    simp [hP] at hf
    have hbad : ¬Irreducible F := by
      change ¬Irreducible (Q.comp (X^2+X))
      simp [prime_comp_iff_nextCoeff hm hi, htr]
    exact hbad (hf.irreducible_iff.mp hir)
  change S.card = 2
  have hle : S.card ≤ 2 := by
    exact Nat.le_of_mul_le_mul_right (by simpa [hFdeg, Nat.mul_comm Q.natDegree 2] using hlo) hpos
  omega

end SuperPolyChar2.Part43a

end Part43aPrimeComposition

-- Adapted for this bundle from SuperPolyChar2.Part56KloostermanCurve. See entry for licenses and changes.
section Part56KloostermanCurve
namespace SuperPolyChar2.Part56KloostermanCurve
open Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def ellipticCount (c : K) : ℕ :=
  1 + ∑ u : K, ((univ : Finset K).filter (fun v=> v^2+u*v=u^3+c)).card

set_option maxHeartbeats 4000000 in
def kloosterman (a b : K) : ℤ :=
  ∑ x : {x : K // x≠0}, signZ2 (trK (a*x.val+b/x.val))

set_option maxHeartbeats 4000000 in
theorem as_fibre_card (t : K) :
    ((univ : Finset K).filter (fun y=> y^2+y=t)).card =
      if trK t=0 then 2 else 0 := by
  have H := Char2Chowla.Part18b2.artin_schreier_surj_ker_tr trK trK_sq trK_ne_zero t
  by_cases z : trK t=0
  · obtain ⟨w,hw⟩ := H.mp z
    have E : (univ.filter (fun y : K=> y^2+y=t))={w,w+1} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,←hw]
      constructor
      · intro h
        have e : (y+w)*(y+w+1)=0 := by
          have H' : (y+w)*(y+w+1)=(y^2+y)+(w^2+w) := by
            have two : (2:K)=0 := CharP.cast_eq_zero K 2
            linear_combination (y*w)*two
          rw [H',h,CharTwo.add_self_eq_zero]
        rcases mul_eq_zero.mp e with e|e
        · left
          have r : y= -w := eq_neg_of_add_eq_zero_left e
          simpa only [CharTwo.neg_eq] using r
        · right
          have r : y= -(w+1) := eq_neg_of_add_eq_zero_left (by rwa [←add_assoc])
          simpa only [CharTwo.neg_eq] using r
      · rintro (rfl|rfl)
        · rfl
        · rw [CharTwo.add_sq]
          have one : (1:K)^2=1 := by simp
          rw [one]
          calc _ = w^2+w+((1:K)+1) := by ring
            _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
    have hne : w≠w+1 := by
      intro h
      have e : (0:K)=1 := add_left_cancel (by simpa only [add_zero] using h : w+0=w+1)
      exact zero_ne_one e
    rw [ite_eq_left z,E,card_insert_of_notMem (by simpa only [mem_singleton] using hne),card_singleton]
  · have E : (univ.filter (fun y : K=> y^2+y=t))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact z (H.mpr ⟨y,(mem_filter.mp hy).2⟩)
    simp [z,E]

set_option maxHeartbeats 4000000 in
def scaled_fibre_equiv (c u : K) (hu : u≠0) :
    {y : K // y^2+y=u+c/u} ≃ {v : K // v^2+u*v=u^3+c^2} := by
  have uc : u^2*(c/u)=u*c := by field_simp
  have F (y : K) : (u*y+c)^2+u*(u*y+c) =
      u^2*(y^2+y)+u*c+c^2 := by
    rw [CharTwo.add_sq,mul_pow]
    ring
  have iff' (y : K) : (u*y+c)^2+u*(u*y+c)=u^3+c^2 ↔ y^2+y=u+c/u := by
    rw [F]
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 hu)
      simp only [mul_add,uc]
      linear_combination h - u*c*(CharP.cast_eq_zero K 2)
    · intro h
      rw [h,mul_add,uc]
      linear_combination u*c*(CharP.cast_eq_zero K 2)
  refine ⟨fun y=>⟨u*y.val+c,(iff' y.val).mpr y.property⟩,
    fun v=>⟨(v.val+c)/u,?_⟩,?_ ,?_⟩
  · apply (iff' _).mp
    have E : u*((v.val+c)/u)+c=v.val := by
      rw [mul_div_cancel₀ _ hu,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simpa only [E] using v.property
  · intro y
    apply Subtype.ext
    change (u*y.val+c+c)/u=y.val
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact mul_div_cancel_left₀ _ hu
  · intro v
    apply Subtype.ext
    change u*((v.val+c)/u)+c=v.val
    rw [mul_div_cancel₀ _ hu,add_assoc,CharTwo.add_self_eq_zero,add_zero]

set_option maxHeartbeats 4000000 in
theorem hasse_degree_discriminant (t q : ℤ)
    (quad : ∀ m n : ℤ, 0≤ m^2+t*m*n+q*n^2) : t^2≤4*q := by
  have h := quad (-t) 2
  nlinarith only [h]

set_option maxHeartbeats 4000000 in
private def cube_fibre_square_equiv (u c : K) :
    {v : K // v^2+u*v=u^3+c} ≃ {v : K // v^2+(frobEquivK u)*v=(frobEquivK u)^3+frobEquivK c} := by
  let e : K ≃+* K := frobEquivK
  apply Equiv.subtypeEquiv e.toEquiv
  intro v
  change v^2+u*v=u^3+c ↔ (e v)^2+e u*e v=(e u)^3+e c
  constructor
  · intro h
    exact (by simpa only [map_add,map_mul,map_pow] using congrArg e h)
  · intro h
    apply e.injective
    simpa only [map_add,map_mul,map_pow] using h

set_option maxHeartbeats 4000000 in
theorem elliptic_frobenius (c : K) : ellipticCount (frobEquivK c)=ellipticCount c := by
  unfold ellipticCount
  congr 1
  symm
  apply Fintype.sum_equiv (frobEquivK (K:=K)).toEquiv
  intro u
  change ((univ : Finset K).filter (fun v=> v^2+u*v=u^3+c)).card =
    ((univ : Finset K).filter (fun v=> v^2+frobEquivK u*v=(frobEquivK u)^3+frobEquivK c)).card
  simpa only [Fintype.card_subtype] using Fintype.card_congr (cube_fibre_square_equiv u c)

set_option maxHeartbeats 4000000 in
private theorem as_fibre_int (t : K) :
    (((univ : Finset K).filter (fun y=> y^2+y=t)).card:ℤ)= 1+signZ2 (trK t) := by
  rw [as_fibre_card]
  rcases (by decide : ∀ v : ZMod 2, v=0 ∨ v=1) (trK t) with h|h
  · simp [h,signZ2_zero]
  · simp [h,signZ2_one]

set_option maxHeartbeats 4000000 in
theorem normalized_kloosterman_point_error (c : K) :
    kloosterman 1 c = (ellipticCount c:ℤ) - Fintype.card K - 1 := by
  have ez : (frobEquivK c)=c^2 := rfl
  rw [←elliptic_frobenius c,ez]
  let cnt (u : K) := ((univ : Finset K).filter (fun v=> v^2+u*v=u^3+c^2)).card
  have f0 : cnt 0=1 := by
    have E : (univ.filter (fun v : K=> v^2+(0:K)*v=(0:K)^3+c^2))={c} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,zero_mul,add_zero,zero_pow (by decide : (3:ℕ)≠0),
        zero_add,mem_singleton]
      exact ⟨fun h=>(frobEquivK (K:=K)).injective (show frobEquivK v=frobEquivK c from h),
        fun h=> h ▸ rfl⟩
    change (univ.filter _).card=_
    rw [E,card_singleton]
  have f1 (u : K) (hu : u≠0) : (cnt u:ℤ)=1+signZ2 (trK (u+c/u)) := by
    have D := Fintype.card_congr (scaled_fibre_equiv c u hu)
    change Fintype.card {y : K // y^2+y=u+c/u} =
      Fintype.card {v : K // v^2+u*v=u^3+c^2} at D
    simp only [Fintype.card_subtype] at D
    change (cnt u:ℤ) = _
    rw [show cnt u=(univ.filter (fun y : K=> y^2+y=u+c/u)).card from D.symm]
    exact as_fibre_int _
  change (∑ x : {x : K // x≠0},signZ2 (trK (1*x.val+c/x.val))) =
    ((1+∑ u : K,cnt u:ℕ):ℤ)-Fintype.card K-1
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum,←sum_erase_add univ _ (mem_univ (0:K)),f0,Nat.cast_one]
  rw [Finset.sum_subtype (p:=fun u : K=> u≠0) (univ.erase 0) (fun u=> by simp)
    (fun u=> (cnt u:ℤ))]
  simp only [one_mul]
  have S : (∑ u : {x : K // x≠0}, (cnt u.val:ℤ)) =
      ∑ u : {x : K // x≠0}, (1+signZ2 (trK (u.val+c/u.val))) := by
    apply sum_congr rfl
    intro u _
    exact f1 u.val u.property
  rw [S,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have C : Fintype.card {u : K // u≠0}=Fintype.card K-1 := by
    rw [Fintype.card_subtype]
    have E : univ.filter (fun u : K=> u≠0)=univ.erase 0 := by ext u; simp
    rw [E,card_erase_of_mem (mem_univ _),card_univ]
  have cardpos : 1≤ Fintype.card K := by exact Fintype.card_pos
  rw [card_univ,C,Nat.cast_sub cardpos,Nat.cast_one]
  ring

set_option maxHeartbeats 4000000 in
theorem scale_kloosterman {a : K} (ha : a≠0) (b : K) :
    kloosterman a b=kloosterman 1 (a*b) := by
  unfold kloosterman
  let e : {x : K // x≠0} ≃ {x : K // x≠0} :=
    ⟨fun x=>⟨a*x.val,mul_ne_zero ha x.property⟩,
      fun u=>⟨u.val/a,div_ne_zero u.property ha⟩,
      fun x=> Subtype.ext (mul_div_cancel_left₀ _ ha),
      fun u=> Subtype.ext (mul_div_cancel₀ _ ha)⟩
  apply Fintype.sum_equiv e
  intro x
  change signZ2 (trK (a*x.val+b/x.val)) =
    signZ2 (trK (1*(a*x.val)+(a*b)/(a*x.val)))
  rw [one_mul,mul_div_mul_left _ _ ha]

set_option maxHeartbeats 4000000 in
theorem kloosterman_point_error {a : K} (ha : a≠0) (b : K) :
    kloosterman a b=(ellipticCount (a*b):ℤ)-Fintype.card K-1 := by
  rw [scale_kloosterman ha,normalized_kloosterman_point_error]

end
end SuperPolyChar2.Part56KloostermanCurve

end Part56KloostermanCurve

-- Adapted for this bundle from SuperPolyChar2.Part56DegreeInterface. See entry for licenses and changes.
section Part56DegreeInterface
namespace SuperPolyChar2.Part56DegreeInterface
open Part56KloostermanCurve

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem kloosterman_bound_of_degree_form {a : K} (ha : a≠0) (b : K)
    (degree : ℤ→ℤ→ℤ) (nn : ∀ m n, 0≤ degree m n)
    (formula : ∀ m n : ℤ, degree m n=m^2+
      ((Fintype.card K:ℤ)+1-(ellipticCount (a*b):ℤ))*m*n+(Fintype.card K:ℤ)*n^2) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  let t : ℤ := (Fintype.card K:ℤ)+1-(ellipticCount (a*b):ℤ)
  have quad (m n : ℤ) : 0≤ m^2+t*m*n+(Fintype.card K:ℤ)*n^2 := by
    rw [←formula]
    exact nn m n
  have bound : t^2≤4*(Fintype.card K:ℤ) :=
    hasse_degree_discriminant t _ quad
  have E : kloosterman a b= -t := by
    rw [kloosterman_point_error ha]
    dsimp [t]
    ring
  have R : (kloosterman a b:ℝ)^2≤4*(Fintype.card K:ℝ) := by
    rw [E,Int.cast_neg,neg_sq]
    exact_mod_cast bound
  rw [←Real.sqrt_sq_eq_abs]
  apply (Real.sqrt_le_sqrt R).trans_eq
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

end SuperPolyChar2.Part56DegreeInterface

end Part56DegreeInterface

-- Adapted for this bundle from SuperPolyChar2.Part56DegreeParallelogram. See entry for licenses and changes.
section Part56DegreeParallelogram
namespace SuperPolyChar2.Part56DegreeParallelogram

set_option maxHeartbeats 4000000 in
private theorem natural_quadratic (f : ℤ → ℤ) (c : ℤ)
    (step : ∀ i : ℤ, f (i+1)+f (i-1)=2*f i+2*c) (n : ℕ) :
    f n = c*(n:ℤ)^2+(f 1-f 0-c)*n+f 0 := by
  let g (i : ℤ) := c*i^2+(f 1-f 0-c)*i+f 0
  have gst (i : ℤ) : g (i+1)+g (i-1)=2*g i+2*c := by dsimp [g]; ring
  have H (k : ℕ) : f k=g k ∧ f ((k:ℤ)+1)=g ((k:ℤ)+1) := by
    induction k with
    | zero => constructor <;> simp [g]
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2,?_⟩
      have a := step ((k:ℤ)+1)
      have b := gst ((k:ℤ)+1)
      rw [add_sub_cancel_right,ih.1,ih.2] at a
      rw [add_sub_cancel_right] at b
      linarith
  exact (H n).1

set_option maxHeartbeats 4000000 in
theorem integer_quadratic (f : ℤ → ℤ) (c : ℤ)
    (step : ∀ i : ℤ, f (i+1)+f (i-1)=2*f i+2*c) (n : ℤ) :
    f n = c*n^2+(f 1-f 0-c)*n+f 0 := by
  obtain ⟨j,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · exact natural_quadratic f c step j
  · have rev (i : ℤ) :
      f (-(i+1))+f (-(i-1))=2*f (-i)+2*c := by
      rw [show -(i+1)=(-i)-1 by ring, show -(i-1)=(-i)+1 by ring,add_comm]
      exact step (-i)
    have H := natural_quadratic (fun i => f (-i)) c rev j
    rw [neg_zero] at H
    have e : f (-1)=2*f 0+2*c-f 1 := by
      have L := step 0
      norm_num only [zero_add,zero_sub] at L
      omega
    rw [e] at H
    rw [H]
    ring

set_option maxHeartbeats 4000000 in
theorem degree_form_of_steps (D : ℤ → ℤ → ℤ) (q N : ℤ)
    (d0 : D 0 0=0) (d1 : D 1 0=1) (dq : D 0 1=q) (dm : D 1 (-1)=N)
    (row : ∀ m n : ℤ, D (m+1) n + D (m-1) n = 2*D m n+2)
    (col : ∀ m n : ℤ, D m (n+1) + D m (n-1) = 2*D m n+2*q) :
    ∀ m n : ℤ, D m n=m^2+(q+1-N)*m*n+q*n^2 := by
  have B (m : ℤ) : D m 0=m^2 := by
    have h := integer_quadratic (fun m => D m 0) 1
      (by simpa using fun i => row i 0) m
    simpa [d0,d1] using h
  have t : D 1 1=2+2*q-N := by
    have h := col 1 0
    norm_num only [zero_add,zero_sub,d1,dm] at h
    omega
  have C (m : ℤ) : D m 1=m^2+(q+1-N)*m+q := by
    have h := integer_quadratic (fun m => D m 1) 1
      (by simpa using fun i => row i 1) m
    rw [h,dq,t]
    ring
  intro m n
  have h := integer_quadratic (D m) q (col m) n
  rw [h,B,C]
  ring

open Part56KloostermanCurve in

set_option maxHeartbeats 4000000 in
theorem kloosterman_bound_of_degree_steps {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {a : K} (ha : a≠0) (b : K) (D : ℤ → ℤ → ℤ) (nn : ∀ m n, 0≤ D m n)
    (d0 : D 0 0=0) (d1 : D 1 0=1) (dq : D 0 1=Fintype.card K)
    (dm : D 1 (-1)=ellipticCount (a*b))
    (row : ∀ m n : ℤ, D (m+1) n+D (m-1) n=2*D m n+2)
    (col : ∀ m n : ℤ, D m (n+1)+D m (n-1)=2*D m n+2*(Fintype.card K:ℤ)) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) :=
  Part56DegreeInterface.kloosterman_bound_of_degree_form ha b D nn
    (degree_form_of_steps D _ _ d0 d1 dq dm row col)

end SuperPolyChar2.Part56DegreeParallelogram

end Part56DegreeParallelogram

-- Adapted for this bundle from SuperPolyChar2.Part56CanonicalKummer. See entry for licenses and changes.
section Part56CanonicalKummer
namespace SuperPolyChar2.Part56CanonicalKummer
open Polynomial Part56NativeKummerPrimitive Part56NativeKummerScalar
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def pair : Option (RatFunc K) → K[X] × K[X]
  | none => (1,0)
  | some f => (f.num, f.denom)

set_option maxHeartbeats 4000000 in
theorem pair_isCoprime (x : Option (RatFunc K)) : IsCoprime (pair x).1 (pair x).2 := by
  cases x with
  | none => exact ⟨1,0,by simp [pair]⟩
  | some f => exact RatFunc.isCoprime_num_denom f

set_option maxHeartbeats 4000000 in
theorem affine_pair_denom_ne_zero (f : RatFunc K) : (pair (some f)).2 ≠ 0 :=
  RatFunc.denom_ne_zero f

set_option maxHeartbeats 4000000 in
theorem affine_pair_value (f : RatFunc K) :
    algebraMap K[X] (RatFunc K) (pair (some f)).1 /
      algebraMap K[X] (RatFunc K) (pair (some f)).2 = f :=
  RatFunc.num_div_denom f

set_option maxHeartbeats 4000000 in
def degree (x : Option (RatFunc K)) : ℕ := pairDegree (pair x).1 (pair x).2

set_option maxHeartbeats 4000000 in
@[simp] theorem degree_infty : degree (none : Option (RatFunc K)) = 0 := by
  simp [degree,pair,pairDegree]

set_option maxHeartbeats 4000000 in
theorem degree_affine (f : RatFunc K) : degree (some f) =
    max f.num.natDegree f.denom.natDegree := rfl

set_option maxHeartbeats 4000000 in
theorem degree_polynomial (f : K[X]) :
    degree (some (algebraMap K[X] (RatFunc K) f)) = f.natDegree := by
  simp [degree_affine,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]

set_option maxHeartbeats 4000000 in
theorem degree_power_X (n : ℕ) :
    degree (some ((algebraMap K[X] (RatFunc K) X)^n)) = n := by
  have E : (algebraMap K[X] (RatFunc K) X)^n = algebraMap K[X] (RatFunc K) (X^n) := (map_pow _ _ _).symm
  rw [E,degree_polynomial,natDegree_pow,natDegree_X,mul_one]

variable [CharP K 2] {L : Type*} [Field L] [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
theorem degree_add_sub (c : K) (hc : c≠0) [(ordinaryCurve c).IsElliptic]
    (x y p m : Option (RatFunc K)) (s : L) (s0 : s≠0)
    (eq : ∀ i,
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
        (output (ordinaryCurve c) (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2) i)) =
      s*algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
        (symPair (pair p).1 (pair p).2 (pair m).1 (pair m).2 i))) :
    degree p + degree m = 2*(degree x + degree y) :=
  baseField_parallelogram_of_projective_identity c hc _ _ _ _ _ _ _ _
    (pair_isCoprime x) (pair_isCoprime y) (pair_isCoprime p) (pair_isCoprime m) s s0 eq

end
end SuperPolyChar2.Part56CanonicalKummer

end Part56CanonicalKummer

-- Adapted for this bundle from SuperPolyChar2.Part56PointKummer. See entry for licenses and changes.
section Part56PointKummer
namespace SuperPolyChar2.Part56PointKummer
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open Part56NativeKummerPrimitive Part56CanonicalKummer
open scoped Classical WeierstrassCurve
noncomputable section
variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
abbrev liftPoly : K[X] →+* L :=
  (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))

set_option maxHeartbeats 4000000 in
abbrev targetCurve (c : K) : WeierstrassCurve L :=
  ordinaryCurve (liftPoly (C c))

set_option maxHeartbeats 4000000 in
def Represents (c : K) (x : Option (RatFunc K)) (P : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c)) : Prop :=
  ∃ a : L, a ≠ 0 ∧
    liftPoly (pair x).1 = a*P.xRep 0 ∧
    liftPoly (pair x).2 = a*P.xRep 1

omit [CharP K 2] [CharP L 2] in
set_option maxHeartbeats 4000000 in
private theorem lift_symPair (c : K) (x y : Option (RatFunc K))
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c)) (a b : L)
    (p₀ : liftPoly (pair x).1 = a*P.xRep 0)
    (p₁ : liftPoly (pair x).2 = a*P.xRep 1)
    (q₀ : liftPoly (pair y).1 = b*Q.xRep 0)
    (q₁ : liftPoly (pair y).2 = b*Q.xRep 1) (i : Fin 3) :
    liftPoly (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2 i) =
      (a*b)*P.sym2x Q i := by
  fin_cases i
  · change liftPoly ((pair x).1*(pair y).1) = (a*b)*P.sym2x Q 0
    rw [map_mul,p₀,q₀,Point.sym2x_eq]
    change (a*P.xRep 0)*(b*Q.xRep 0) = (a*b)*(P.xRep 0*Q.xRep 0)
    ring
  · change liftPoly ((pair x).1*(pair y).2+(pair x).2*(pair y).1) = (a*b)*P.sym2x Q 1
    rw [map_add,map_mul,map_mul,p₀,q₁,p₁,q₀,Point.sym2x_eq]
    change _ = (a*b)*(P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0)
    ring
  · change liftPoly ((pair x).2*(pair y).2) = (a*b)*P.sym2x Q 2
    rw [map_mul,p₁,q₁,Point.sym2x_eq]
    change _ = (a*b)*(P.xRep 1*Q.xRep 1)
    ring

set_option maxHeartbeats 4000000 in
private theorem lift_output (c : K) (v : Fin 3 → K[X]) (x : Fin 3 → L)
    (a : L) (hv : ∀ i, liftPoly (v i)=a*x i) (i : Fin 3) :
    liftPoly (output (ordinaryCurve c) v i) =
      a^2*((targetCurve (L:=L) c).addSubMap i).eval x := by
  rw [ordinary_output]
  have two : (2:L)=0 := CharP.cast_eq_zero _ 2
  have four : (4:L)=0 := by linear_combination 2*two

  have H := hv
  change ∀ i, (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) (v i)) = a*x i at H
  fin_cases i <;> simp [targetCurve,ordinaryCurve,WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,
    two,four,H,CharTwo.neg_eq,sub_eq_add_neg] <;> ring

set_option maxHeartbeats 4000000 in
theorem degree_of_actual_point_add_sub (c : K) (hc : c ≠ 0)
    [(ordinaryCurve c).IsElliptic] [(targetCurve (L:=L) c).IsElliptic]
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) c))
    (x y plus minus : Option (RatFunc K))
    (hP : Represents c x P) (hQ : Represents c y Q)
    (hp : Represents c plus (P+Q)) (hm : Represents c minus (P-Q)) :
    degree plus + degree minus = 2*(degree x + degree y) := by
  obtain ⟨a,an,a₀,a₁⟩ := hP
  obtain ⟨b,bn,b₀,b₁⟩ := hQ
  obtain ⟨p,pn,p₀,p₁⟩ := hp
  obtain ⟨m,mn,m₀,m₁⟩ := hm
  obtain ⟨t,tn,H⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  let s := (a*b)^2*t/(p*m)
  have sn : s≠0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero an bn)) tn)
    (mul_ne_zero pn mn)
  apply degree_add_sub c hc x y plus minus s sn
  intro i
  change liftPoly (output (ordinaryCurve c) (symPair (pair x).1 (pair x).2 (pair y).1 (pair y).2) i) =
    s * liftPoly (symPair (pair plus).1 (pair plus).2 (pair minus).1 (pair minus).2 i)
  rw [lift_output c _ _ (a*b) (lift_symPair c x y P Q a b a₀ a₁ b₀ b₁),
    lift_symPair c plus minus (P+Q) (P-Q) p m p₀ p₁ m₀ m₁]
  have E := congrFun H i
  change t*((P+Q).sym2x (P-Q) i) = _ at E
  rw [←E]
  unfold s
  field_simp [pn,mn]

end
end SuperPolyChar2.Part56PointKummer

end Part56PointKummer

-- Adapted for this bundle from SuperPolyChar2.Part56NativeDegreePointCount. See entry for licenses and changes.
section Part56NativeDegreePointCount
namespace SuperPolyChar2.Part56NativeDegreePointCount

open Finset GoldbachF2tExp2CorrAux.Part27a1 Part56KloostermanCurve
open Part56NativeDegreeAggregate Part56NativeInfinity
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def fibre (a c : K) : ℕ :=
  (univ.filter (fun y : K => y^2+a*y=a^3+c)).card

set_option maxHeartbeats 4000000 in
theorem zero_fibre (c : K) : fibre 0 c = 1 := by
  let b := (frobEquivK (K:=K)).symm c
  have b2 : b^2 = c := (frobEquivK (K:=K)).apply_symm_apply c
  have E : (univ.filter (fun y : K=> y^2+(0:K)*y=(0:K)^3+c))={b} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,zero_mul,add_zero,zero_pow (by decide:(3:ℕ)≠0),
      zero_add,mem_singleton,←b2]
    exact ⟨fun h => (frobEquivK (K:=K)).injective (show frobEquivK y=frobEquivK b from h), fun h => h ▸ rfl⟩
  rw [fibre,E,card_singleton]

set_option maxHeartbeats 4000000 in
theorem nonzero_fibre (a c : K) (ha : a ≠ 0) :
    fibre a c = if trK (a+c/a^2)=0 then 2 else 0 := by
  let t := a+c/a^2
  have eq (z : K) : (a*z)^2+a*(a*z)=a^3+c ↔ z^2+z=t := by
    have f : a^2*t = a^3+c := by dsimp [t]; field_simp
    have g : (a*z)^2+a*(a*z)=a^2*(z^2+z) := by ring
    rw [g,←f,mul_right_inj' (pow_ne_zero 2 ha)]
  have E : {z : K // z^2+z=t} ≃ {y : K // y^2+a*y=a^3+c} :=
    { toFun := fun z => ⟨a*z.val,(eq _).mpr z.property⟩
      invFun := fun y => ⟨y.val/a,(eq _).mp (by
        have H : a*(y.val/a)=y.val := by field_simp
        rw [H]
        exact y.property)⟩
      left_inv := fun z => Subtype.ext (by field_simp)
      right_inv := fun y => Subtype.ext (by field_simp) }
  have h := Fintype.card_congr E
  simp only [Fintype.card_subtype] at h
  rw [fibre,←h,as_fibre_card]

set_option maxHeartbeats 4000000 in
theorem trace_test (r : ℕ) (hq : Fintype.card K=2^(r+1)) (x : K) :
    (∑ i ∈ range (r+1), x^(2^i))=1 ↔ trK x=1 := by
  have Q : Fintype.card K=2^rankK K := qK_eq_two_pow_rankK
  have R : rankK K=r+1 := (pow_right_injective₀ (by decide : (0:ℕ) < 2)
    (by decide : (2:ℕ) ≠ 1)) (Q.symm.trans hq)
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  rw [←R,←algebraMap_trK_eq_sum_pow,←map_one (algebraMap (ZMod 2) K)]
  exact (FaithfulSMul.algebraMap_injective (ZMod 2) K).eq_iff

set_option maxHeartbeats 4000000 in
theorem cancellation_plus_fibre (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) (a : K) :
    cancelMass c r a + fibre a c = 2 := by
  by_cases a0 : a=0
  · subst a
    simp [cancelMass,zero_fibre]
  · rw [cancelMass,ite_eq_right a0,trace_test r hq,nonzero_fibre a c a0]
    rcases (by decide : ∀ t : ZMod 2,t=0 ∨ t=1) (trK (a+c/a^2)) with h|h <;> simp [h]

set_option maxHeartbeats 4000000 in
theorem projective_degree_eq_ellipticCount (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    max (frobRational c r).num.natDegree (frobRational c r).denom.natDegree =
      ellipticCount c := by
  have H : (∑ a : K, cancelMass c r a)+(∑ a : K, fibre a c)=2*Fintype.card K := by
    rw [←sum_add_distrib]
    simp only [cancellation_plus_fibre c r hq,sum_const,card_univ,nsmul_eq_mul,Nat.mul_comm]
    rfl
  rw [projective_degree_formula c hc r hq]
  change 2*Fintype.card K - (∑ a : K, cancelMass c r a) + 1 = 1+∑ a : K, fibre a c
  omega

end SuperPolyChar2.Part56NativeDegreePointCount

end Part56NativeDegreePointCount

-- Adapted for this bundle from SuperPolyChar2.Part56GenericDegreeAssembly. See entry for licenses and changes.
section Part56GenericDegreeAssembly
namespace SuperPolyChar2.Part56GenericDegreeAssembly
open Polynomial
open Part56KloostermanCurve Part56NativeDegreeAggregate Part56NativeDegreePointCount
open Part56NativeKummerPrimitive Part56CanonicalKummer Part56PointKummer
open scoped Classical WeierstrassCurve
noncomputable section

variable {K L : Type*} [Field K] [Fintype K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
theorem sharp_bound_of_generic_coordinates
    {a b : K} (ha : a≠0) (hb : b≠0) (r : ℕ) (hq : Fintype.card K=2^(r+1))
    [(ordinaryCurve (a*b)).IsElliptic] [(targetCurve (L:=L) (a*b)).IsElliptic]
    (P Q : WeierstrassCurve.Affine.Point (targetCurve (L:=L) (a*b)))
    (x : ℤ → ℤ → Option (RatFunc K))
    (rep : ∀ m n : ℤ, Represents (a*b) (x m n) (m • P+n • Q))
    (x₀ : x 0 0 = none)
    (x₁ : x 1 0 = some (algebraMap K[X] (RatFunc K) X))
    (xπ : x 0 1 = some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ)))
    (xι : x 1 (-1) = some (frobRational (a*b) r)) :
    |(kloosterman a b:ℝ)| ≤ 2*Real.sqrt (Fintype.card K:ℝ) := by
  let D (m n : ℤ) : ℤ := degree (x m n)
  have nn (m n : ℤ) : 0≤ D m n := by unfold D; positivity
  have d0 : D 0 0=0 := by simp [D,x₀]
  have d1 : D 1 0=1 := by simp only [D,x₁,degree_polynomial,natDegree_X,Nat.cast_one]
  have dπ : D 0 1=Fintype.card K := by
    unfold D
    rw [xπ,degree_power_X,hq]
  have dι : D 1 (-1)=ellipticCount (a*b) := by
    unfold D
    rw [xι,degree_affine,projective_degree_eq_ellipticCount (a*b) (mul_ne_zero ha hb) r hq]
  have row (m n : ℤ) : D (m+1) n + D (m-1) n = 2*D m n+2 := by
    have hplus : Represents (a*b) (x (m+1) n) ((m • P+n • Q)+P) := by
      rw [show (m • P+n • Q)+P=(m+1) • P+n • Q by rw [add_zsmul,one_zsmul]; abel]
      exact rep (m+1) n
    have hminus : Represents (a*b) (x (m-1) n) ((m • P+n • Q)-P) := by
      rw [show (m • P+n • Q)-P=(m-1) • P+n • Q by rw [sub_zsmul,one_zsmul]; abel]
      exact rep (m-1) n
    have B := degree_of_actual_point_add_sub (a*b) (mul_ne_zero ha hb)
      (m • P+n • Q) P (x m n) (x 1 0) (x (m+1) n) (x (m-1) n)
      (rep m n) (by simpa using rep 1 0) hplus hminus
    have C : D (m+1) n + D (m-1) n = 2*(D m n+D 1 0) := by unfold D; exact_mod_cast B
    omega
  have col (m n : ℤ) : D m (n+1) + D m (n-1) = 2*D m n+2*(Fintype.card K:ℤ) := by
    have hplus : Represents (a*b) (x m (n+1)) ((m • P+n • Q)+Q) := by
      rw [show (m • P+n • Q)+Q=m • P+(n+1) • Q by rw [add_zsmul,one_zsmul]; abel]
      exact rep m (n+1)
    have hminus : Represents (a*b) (x m (n-1)) ((m • P+n • Q)-Q) := by
      rw [show (m • P+n • Q)-Q=m • P+(n-1) • Q by rw [sub_zsmul,one_zsmul]; abel]
      exact rep m (n-1)
    have B := degree_of_actual_point_add_sub (a*b) (mul_ne_zero ha hb)
      (m • P+n • Q) Q (x m n) (x 0 1) (x m (n+1)) (x m (n-1))
      (rep m n) (by simpa using rep 0 1) hplus hminus
    have C : D m (n+1) + D m (n-1) = 2*(D m n+D 0 1) := by unfold D; exact_mod_cast B
    omega
  exact Part56DegreeParallelogram.kloosterman_bound_of_degree_steps ha b D nn d0 d1 dπ dι row col

end
end SuperPolyChar2.Part56GenericDegreeAssembly

end Part56GenericDegreeAssembly

-- Adapted for this bundle from SuperPolyChar2.Part56KummerRepresentation. See entry for licenses and changes.
section Part56KummerRepresentation
namespace SuperPolyChar2.Part56PointKummer
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open Part56CanonicalKummer
open scoped Classical WeierstrassCurve
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
theorem represents_at_infinity (c : K) (P : Point (targetCurve (L:=L) c))
    (h0 : P.xRep 0=1) (h1 : P.xRep 1=0) :
    Represents c none P := by
  exact ⟨1,one_ne_zero,by simp [pair,h0],by simp [pair,h1]⟩

set_option maxHeartbeats 4000000 in
theorem represents_affine (c : K) (P : Point (targetCurve (L:=L) c))
    (f : RatFunc K) (h0 : P.xRep 0=algebraMap (RatFunc K) L f) (h1 : P.xRep 1=1) :
    Represents c (some f) P := by
  let den : L := liftPoly f.denom
  have dn : den≠0 := by
    simpa [den,liftPoly] using (algebraMap (RatFunc K) L).injective.ne
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
  refine ⟨den,dn,?_,by simp [pair,den,h1]⟩
  change liftPoly f.num = den*P.xRep 0
  rw [h0,mul_comm]
  apply (div_eq_iff dn).mp
  have H := congrArg (algebraMap (RatFunc K) L) (RatFunc.num_div_denom f)
  change (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) f.num) /
    (algebraMap (RatFunc K) L) ((algebraMap K[X] (RatFunc K)) f.denom) =
    (algebraMap (RatFunc K) L) f
  simpa only [map_div₀] using H

set_option maxHeartbeats 4000000 in
theorem exists_representation (c : K) (P : Point (targetCurve (L:=L) c))
    (h : ∃ f : RatFunc K, algebraMap (RatFunc K) L f=P.xRep 0) :
    ∃ x : Option (RatFunc K), Represents c x P := by
  cases P with
  | zero => exact ⟨none,represents_at_infinity c _ rfl rfl⟩
  | some x y hp =>
    obtain ⟨f,hf⟩ := h
    exact ⟨some f,represents_affine c _ f hf.symm rfl⟩

end
end SuperPolyChar2.Part56PointKummer

end Part56KummerRepresentation

-- Adapted for this bundle from SuperPolyChar2.Part56NativeHasse. See entry for licenses and changes.
section Part56NativeHasse
namespace SuperPolyChar2.Part56NativeHasse
open Polynomial WeierstrassCurve
open Part56KloostermanCurve Part56NativeKummerPrimitive Part56NativeASField
open Part56NativeASInvolution Part56NativeGenericGroup Part56NativeGenericBaseDegree
open Part56PointKummer Part56GenericDegreeAssembly Part56NativeDegreeAggregate
open scoped Classical WeierstrassCurve
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem ordinary_discriminant (c : K) : (ordinaryCurve c).Δ=c := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero _ 2
  have h4 : (4:K)=0 := by linear_combination 2*h2
  simp [ordinaryCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,h2,h4,CharTwo.neg_eq,sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
private def transportPoint {L : Type*} [Field L] {W W' : WeierstrassCurve L}
    (e : W=W') : WeierstrassCurve.Affine.Point W ≃+ WeierstrassCurve.Affine.Point W' := by
  cases e
  exact AddEquiv.refl _

set_option maxHeartbeats 4000000 in
private theorem transport_xRep {L : Type*} [Field L] {W W' : WeierstrassCurve L}
    (e : W=W') (P : WeierstrassCurve.Affine.Point W) (i : Fin 2) :
    (transportPoint e P).xRep i=P.xRep i := by
  cases e
  rfl

set_option maxHeartbeats 4000000 in
theorem sharp_nonzero (r : ℕ) (hq : Fintype.card K=2^(r+1))
    {a b : K} (ha : a≠0) (hb : b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  let c := a*b
  let L := Extension c
  let E : RatFunc K →+* L := algebraMap (RatFunc K) L
  have hc : c≠0 := mul_ne_zero ha hb
  let : (ordinaryCurve c).IsElliptic := ⟨by rw [ordinary_discriminant]; exact isUnit_iff_ne_zero.mpr hc⟩
  let : (targetCurve (L:=L) c).IsElliptic := by
    change (ordinaryCurve _).IsElliptic
    exact ⟨by rw [ordinary_discriminant]
              exact isUnit_iff_ne_zero.mpr (by
                change E (RatFunc.C c) ≠ 0
                intro hzero
                apply hc
                apply RatFunc.C_injective
                simpa using E.injective (hzero.trans E.map_zero.symm))⟩
  let x : L := abscissa (K:=K)
  let z : L := ordinate c
  have hx : x≠0 := abscissa_ne_zero (K:=K)
  have eqx : x=E RatFunc.X := abscissa_eq
  have hz : z^2+z=x+algebraMap K L c/x^2 := by
    have H := root_relation c
    change z^2+z=E (rhs c) at H
    rw [H,eqx]
    unfold rhs
    rw [map_add,map_div₀,map_pow]
    rfl
  let P₀ := genericPoint c x z hx hz
  let Q₀ := act c (relativeFrob (r+1) hq) P₀
  have curve_e : ordinaryOver (L:=L) c = targetCurve (L:=L) c := by
    have h_c : liftPoly (C c) = algebraMap K L c := by
      simp [liftPoly,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C,
        ←IsScalarTower.algebraMap_apply K (RatFunc K) L]
    ext <;> simp [ordinaryOver,targetCurve,ordinaryCurve,WeierstrassCurve.baseChange,
      WeierstrassCurve.map,h_c]
  let T := transportPoint curve_e
  let P := T P₀
  let Q := T Q₀
  have transport_comb (m n : ℤ) : m • P+n • Q=T (m • P₀+n • Q₀) := by
    simp [P,Q]
  have coords_comb (m n : ℤ) (i : Fin 2) :
      (m • P+n • Q).xRep i=(m • P₀+n • Q₀).xRep i := by
    rw [transport_comb]
    exact transport_xRep curve_e _ _
  let σ : L →ₐ[K] L := (conjugation c).toAlgHom.restrictScalars K
  have σx : σ x=x := by rw [eqx]; exact (conjugation c).commutes _
  have σz : σ z=z+1 := conjugation_ordinate c
  have all (m n : ℤ) : ∃ v : Option (RatFunc K), Represents c v (m • P+n • Q) := by
    apply exists_representation
    rw [coords_comb]
    apply (conjugation_fixed_iff c _).mp
    exact generic_xRep_fixed c σ (r+1) hq x z hx hz σx σz m n 0
  have e0 : Represents c none ((0:ℤ) • P+(0:ℤ) • Q) := by
    rw [zero_zsmul,zero_zsmul,zero_add]
    exact represents_at_infinity c _ rfl rfl
  have e1 : Represents c (some (algebraMap K[X] (RatFunc K) X)) ((1:ℤ) • P+(0:ℤ) • Q) := by
    rw [one_zsmul,zero_zsmul,add_zero]
    apply represents_affine c _ _
    · rw [show P=T P₀ from rfl,show (T P₀).xRep 0=P₀.xRep 0 from transport_xRep curve_e _ _]
      rfl
    · exact (transport_xRep curve_e P₀ 1).trans rfl
  have eπ : Represents c (some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ))) ((0:ℤ) • P+(1:ℤ) • Q) := by
    rw [zero_zsmul,one_zsmul,zero_add]
    have H := frobenius_genericPoint_xRep c (r+1) hq x z hx hz
    apply represents_affine c _ _
    · have A := congrFun H 0
      change Q₀.xRep 0 = x^(2^(r+1)) at A
      change (T Q₀).xRep 0 = _
      rw [show (T Q₀).xRep 0=Q₀.xRep 0 from transport_xRep curve_e _ _,A,map_pow]
      rfl
    · exact (transport_xRep curve_e Q₀ 1).trans (congrFun H 1)
  have eι : Represents c (some (frobRational c r)) ((1:ℤ) • P+(-1:ℤ) • Q) := by
    rw [one_zsmul,neg_zsmul,one_zsmul,←sub_eq_add_neg]
    have H := generic_sub_frob_xRep c r hq z hz
    have join : P-Q=T (P₀-Q₀) := by simp [P,Q]
    apply represents_affine c _ _
    · rw [join]
      exact (transport_xRep curve_e (P₀-Q₀) 0).trans (congrFun H 0)
    · rw [join]
      exact (transport_xRep curve_e (P₀-Q₀) 1).trans (congrFun H 1)
  let C (m n : ℤ) : Option (RatFunc K) :=
    if m=0 ∧ n=0 then none
    else if m=1 ∧ n=0 then some (algebraMap K[X] (RatFunc K) X)
    else if m=0 ∧ n=1 then some ((algebraMap K[X] (RatFunc K) X)^(2^(r+1) : ℕ))
    else if m=1 ∧ n=(-1:ℤ) then some (frobRational c r)
    else Classical.choose (all m n)
  have rep (m n : ℤ) : Represents c (C m n) (m • P+n • Q) := by
    by_cases h : m=0 ∧ n=0
    · obtain ⟨rfl,rfl⟩ := h; simpa [C] using e0
    by_cases j : m=1 ∧ n=0
    · obtain ⟨rfl,rfl⟩ := j; simpa [C] using e1
    by_cases k : m=0 ∧ n=1
    · obtain ⟨rfl,rfl⟩ := k; simpa [C] using eπ
    by_cases l : m=1 ∧ n=(-1:ℤ)
    · obtain ⟨rfl,rfl⟩ := l; simpa [C] using eι
    simpa [C,h,j,k,l] using Classical.choose_spec (all m n)
  exact sharp_bound_of_generic_coordinates ha hb r hq P Q C rep
    (by simp [C]) (by simp [C]) (by simp [C]) (by norm_num [C,c])

end
end SuperPolyChar2.Part56NativeHasse

end Part56NativeHasse

-- Adapted for this bundle from SuperPolyChar2.Part56NativeHasseSharp. See entry for licenses and changes.
section Part56NativeHasseSharp
namespace SuperPolyChar2.Part56NativeHasse
open Part56KloostermanCurve
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem sharp {a b : K} (ha : a≠0) (hb : b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  obtain ⟨n,_,hn⟩ := FiniteField.card K 2
  have h : ((n:ℕ)-1)+1=(n:ℕ) := Nat.sub_add_cancel n.pos
  exact sharp_nonzero ((n:ℕ)-1) (by rw [h]; exact hn) ha hb

end SuperPolyChar2.Part56NativeHasse

end Part56NativeHasseSharp

-- Adapted for this bundle from SuperPolyChar2.Part56KloostermanDegenerate. See entry for licenses and changes.
section Part56KloostermanDegenerate
namespace SuperPolyChar2.Part56KloostermanDegenerate
open Finset GoldbachF2tExp2CorrAux.Part1 GoldbachF2tExp2CorrAux.Part27a1
open Part56KloostermanCurve
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem full_linear_zero (a : K) (ha : a≠0) :
    (∑ x : K, signZ2 (trK (a*x)))=0 := by
  obtain ⟨y,hy⟩ := trK_ne_zero (K:=K)
  have yt : trK y=1 := by
    rcases (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) (trK y) with h|h
    · exact (hy h).elim
    · exact h
  let s := a⁻¹*y
  have S : a*s=y := by dsimp [s]; rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
  have H (x : K) : signZ2 (trK (a*(s+x))) = -signZ2 (trK (a*x)) := by
    rw [mul_add,S,map_add,signZ2_add,yt,signZ2_one,neg_one_mul]
  have E := Fintype.sum_equiv (Equiv.addLeft s) (fun x => -signZ2 (trK (a*x)))
    (fun x => signZ2 (trK (a*x))) (fun x => (H x).symm)
  simp only [sum_neg_distrib] at E
  omega

set_option maxHeartbeats 4000000 in
theorem kloosterman_right_zero (a : K) (ha : a≠0) : kloosterman a 0 = -1 := by
  unfold kloosterman
  simp only [zero_div,add_zero]
  rw [←Finset.sum_subtype ((univ : Finset K).erase 0) (fun x : K => by simp)
    (fun x => signZ2 (trK (a*x)))]
  have S := (univ : Finset K).sum_erase_add (fun x => signZ2 (trK (a*x))) (mem_univ 0)
  simp only [mul_zero,map_zero,signZ2_zero,full_linear_zero a ha] at S
  omega

set_option maxHeartbeats 4000000 in
theorem kloosterman_left_zero (b : K) (hb : b≠0) : kloosterman 0 b = -1 := by
  have E : kloosterman 0 b = kloosterman b 0 := by
    unfold kloosterman
    let inv : {x : K // x≠0} ≃ {x : K // x≠0} :=
      ⟨fun x => ⟨x.val⁻¹,inv_ne_zero x.property⟩,fun x => ⟨x.val⁻¹,inv_ne_zero x.property⟩,
        (fun x => Subtype.ext (inv_inv x.val)),fun x => Subtype.ext (inv_inv x.val)⟩
    refine Fintype.sum_equiv inv _ _ ?_
    intro x
    change signZ2 (trK (0*x.val+b/x.val)) = signZ2 (trK (b*x.val⁻¹+0/x.val⁻¹))
    simp [div_eq_mul_inv]
  rw [E,kloosterman_right_zero b hb]

set_option maxHeartbeats 4000000 in
theorem kloosterman_both_zero : kloosterman (0:K) 0 = (Fintype.card K:ℤ)-1 := by
  unfold kloosterman
  simp only [zero_mul,zero_div,add_zero,map_zero,signZ2_zero]
  rw [←Finset.sum_subtype ((univ : Finset K).erase 0) (fun x : K => by simp)
    (fun _ => (1:ℤ))]
  have S := (univ : Finset K).sum_erase_add (fun _ => (1:ℤ)) (mem_univ 0)
  simpa using eq_sub_of_add_eq S

set_option maxHeartbeats 4000000 in
theorem sharp_or_one_zero {a b : K} (h : a≠0 ∨ b≠0) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  have Q : (1:ℝ)≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have H : (1:ℝ)≤2*Real.sqrt (Fintype.card K:ℝ) := by
    have v := Real.sqrt_le_sqrt Q
    rw [Real.sqrt_one] at v
    linarith only [v]
  rcases eq_or_ne a 0 with rfl|ha
  · rw [kloosterman_left_zero b (h.resolve_left (by simp))]
    simpa using H
  rcases eq_or_ne b 0 with rfl|hb
  · rw [kloosterman_right_zero a ha]
    simpa using H
  · exact Part56NativeHasse.sharp ha hb

end
end SuperPolyChar2.Part56KloostermanDegenerate

end Part56KloostermanDegenerate

-- Adapted for this bundle from SuperPolyChar2.Part64LowTopBox. See entry for licenses and changes.
section Part64LowTopBox
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open SuperPolyChar2.Part39a
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def goldbachLowTopEquiv (ℓ : ℕ) : K×degreeLT K ℓ ≃ degreeLT K (ℓ+1) where
  toFun p := ⟨C p.1*X^ℓ+p.2.val, Polynomial.mem_degreeLT.mpr (by
    have ht : (C p.1*X^ℓ : K[X]).degree < ((ℓ+1:ℕ):WithBot ℕ) :=
      (degree_C_mul_X_pow_le ℓ p.1).trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
    have hd : p.2.val.degree < ((ℓ+1:ℕ):WithBot ℕ) :=
      (Polynomial.mem_degreeLT.mp p.2.2).trans_le (by exact_mod_cast Nat.le_succ ℓ)
    exact (degree_add_le ..).trans_lt (max_lt ht hd))⟩
  invFun F := ⟨F.val.coeff ℓ,⟨F.val-C (F.val.coeff ℓ)*X^ℓ, Polynomial.mem_degreeLT.mpr (by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    by_cases he : j=ℓ
    · subst j
      simp
    have hf := (degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp F.2) j (by omega)
    simp [hf,he])⟩⟩
  left_inv := by
    rintro ⟨t,x⟩
    have hx := (degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp x.2) ℓ le_rfl
    have hc : (C t*X^ℓ+x.val).coeff ℓ=t := by simp [hx]
    apply Prod.ext
    · exact hc
    · apply Subtype.ext
      change C t*X^ℓ+x.val-C ((C t*X^ℓ+x.val).coeff ℓ)*X^ℓ=x.val
      rw [hc]
      ring
  right_inv := by
    intro F
    apply Subtype.ext
    change C (F.val.coeff ℓ)*X^ℓ+(F.val-C (F.val.coeff ℓ)*X^ℓ)=F.val
    ring

variable [Fintype K]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_wAvg_eq_expect {ℓ : ℕ} (f : degreeLT K ℓ → ℝ) :
    wAvg f = 𝔼 x, f x := by
  rw [wAvg,expect_eq_sum_div_card,card_univ]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_top_average {ℓ : ℕ} (f : K[X] → ℝ) {B : ℝ}
    (hB : ∀ t : K, |wAvg (fun x : degreeLT K ℓ => f (C t*X^ℓ+x.val))|≤ B) :
    |wAvg (fun x : degreeLT K (ℓ+1) => f x.val)|≤ B := by
  have hEq : (𝔼 x : degreeLT K (ℓ+1), f x.val) =
      𝔼 t : K, 𝔼 y : degreeLT K ℓ, f (C t*X^ℓ+y.val) := by
    calc
      _ = 𝔼 p : K×degreeLT K ℓ, f (C p.1*X^ℓ+p.2.val) := by
        symm
        exact Fintype.expect_equiv (goldbachLowTopEquiv ℓ) _ _ (fun _ => rfl)
      _ = _ := by rw [← univ_product_univ,expect_product]
  rw [goldbachLow_wAvg_eq_expect,hEq]
  refine (abs_expect_le _ _).trans ?_
  rw [←expect_const (s := (univ:Finset K)) ⟨0,mem_univ _⟩ B]
  apply expect_le_expect
  intro t _
  rw [←goldbachLow_wAvg_eq_expect]
  exact hB t

end
end SuperPolyChar2.Part64

end Part64LowTopBox

-- Adapted for this bundle from SuperPolyChar2.Part63MovingSingular. See entry for licenses and changes.
section Part63MovingSingular
namespace SuperPolyChar2.Part63
open Filter Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def movingPrimePrefix (K : Type*) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (range (d+1)).biUnion (monicIrredFinsetK K)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem mem_movingPrimePrefix {d : ℕ} {P : K[X]} :
    P ∈ movingPrimePrefix K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d := by
  unfold movingPrimePrefix
  rw [mem_biUnion]
  constructor
  · rintro ⟨e,he,hP⟩
    obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact ⟨pm,pi,pd.le.trans (Nat.lt_succ_iff.mp (mem_range.mp he))⟩
  · rintro ⟨pm,pi,pd⟩
    exact ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_of_le pd),
      mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩⟩

set_option maxHeartbeats 4000000 in
def movingPrefixProduct (d : ℕ) (h : K[X]) : ℝ :=
  ∏ P ∈ movingPrimePrefix K d, sigma (size P) (P ∣ h)

set_option maxHeartbeats 4000000 in
def movingSingular (h : K[X]) : ℝ :=
  ⨅ k : ℕ, movingPrefixProduct (h.natDegree+k) h

set_option maxHeartbeats 4000000 in
theorem movingPrefixProduct_ge_ninth (d : ℕ) {h : K[X]}
    (hadm : qK K = 2 → X*(X+1) ∣ h) : (1:ℝ)/9 ≤ movingPrefixProduct d h := by
  apply prod_sigma_ge_ninth (fun P hP => (mem_movingPrimePrefix.mp hP).1)
  intro P hP
  obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp hP
  exact allowed_of_irreducible pi (hit_at_two pm pi hadm)

set_option maxHeartbeats 4000000 in
theorem movingSingular_ge_ninth {h : K[X]}
    (hadm : qK K = 2 → X*(X+1) ∣ h) : (1:ℝ)/9 ≤ movingSingular h :=
  le_ciInf fun k => movingPrefixProduct_ge_ninth (h.natDegree+k) hadm

set_option maxHeartbeats 4000000 in
theorem movingPrefixProduct_antitone_after {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) :
    Antitone (fun k => movingPrefixProduct (h.natDegree+k) h) := by
  intro a b hab
  let A := movingPrimePrefix K (h.natDegree+a)
  let B := movingPrimePrefix K (h.natDegree+b)
  have hs : A ⊆ B := by
    intro P hP
    obtain ⟨hm,hi,hd⟩ := mem_movingPrimePrefix.mp hP
    exact mem_movingPrimePrefix.mpr ⟨hm,hi,hd.trans (Nat.add_le_add_left hab _)⟩
  have htail : (∏ P ∈ B \ A, sigma (size P) (P∣h)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro P hP
      obtain ⟨hm,hi,_⟩ := mem_movingPrimePrefix.mp (mem_sdiff.mp hP).1
      exact (sigma_pos (allowed_of_irreducible hi (hit_at_two hm hi hadm))).le
    · intro P hP
      obtain ⟨hm,hi,_⟩ := mem_movingPrimePrefix.mp (mem_sdiff.mp hP).1
      have hmiss : ¬ P ∣ h := fun hp =>
        (mem_sdiff.mp hP).2 (mem_movingPrimePrefix.mpr
          ⟨hm,hi,(natDegree_le_of_dvd hp h0).trans (Nat.le_add_right ..)⟩)
      rw [sigma,ite_eq_right hmiss]
      exact sub_le_self _ (by positivity)
  change (∏ P ∈ B, sigma (size P) (P∣h)) ≤ movingPrefixProduct (h.natDegree+a) h
  rw [← Finset.prod_sdiff hs, mul_comm]
  exact mul_le_of_le_one_right ((by norm_num : 0 ≤ (1:ℝ)/9).trans
    (movingPrefixProduct_ge_ninth _ hadm)) htail

set_option maxHeartbeats 4000000 in
theorem movingPrefixProduct_tendsto {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) :
    Tendsto (fun d => movingPrefixProduct d h) atTop (𝓝 (movingSingular h)) := by
  let d := h.natDegree
  have bd : BddBelow (Set.range (fun k : ℕ => movingPrefixProduct (d+k) h)) := by
    refine ⟨(1:ℝ)/9, ?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := hx
    rw [← hk]
    exact movingPrefixProduct_ge_ninth (d+k) hadm
  have H : Tendsto (fun k => movingPrefixProduct (d+k) h) atTop (𝓝 (movingSingular h)) :=
    tendsto_atTop_ciInf (movingPrefixProduct_antitone_after h0 hadm) bd
  have shift : Tendsto (fun n : ℕ => n-d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+d)] with n hn
    omega
  apply (H.comp shift).congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  change movingPrefixProduct (d+(n-d)) h= movingPrefixProduct n h
  rw [Nat.add_sub_of_le hn]

end
end SuperPolyChar2.Part63

end Part63MovingSingular

-- Adapted for this bundle from SuperPolyChar2.Part63S85AxisCornerContract. See entry for licenses and changes.
section Part63S85AxisCornerContract
namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def lowDiagonalWitnessSet (S : Finset K[X]) (D M : K[X]) : Finset K[X] :=
  S.filter (fun P => ¬ P ∣ D*M)

set_option maxHeartbeats 4000000 in
def longAxisWitnessSet (S : Finset K[X]) (D M h : K[X]) : Finset K[X] :=
  (lowDiagonalWitnessSet S D M).filter (fun P => ¬ P ∣ h)

set_option maxHeartbeats 4000000 in
theorem mem_lowDiagonalWitnessSet {S : Finset K[X]} {D M P : K[X]} :
    P ∈ lowDiagonalWitnessSet S D M ↔ P ∈ S ∧ ¬ P ∣ D*M := by
  rw [lowDiagonalWitnessSet, mem_filter]

set_option maxHeartbeats 4000000 in
theorem mem_longAxisWitnessSet {S : Finset K[X]} {D M h P : K[X]} :
    P ∈ longAxisWitnessSet S D M h ↔ P ∈ S ∧ ¬ P ∣ D*M ∧ ¬ P ∣ h := by
  rw [longAxisWitnessSet, mem_filter, mem_lowDiagonalWitnessSet, and_assoc]

set_option maxHeartbeats 4000000 in
theorem lowDiagonalWitnessExists (S : Finset K[X]) (D M : K[X]) (r : ℕ)
    (hDM : D * M ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = r)
    (hlarge : (D*M).natDegree < S.card * r) :
    (lowDiagonalWitnessSet S D M).Nonempty := by
  obtain ⟨P,hP,hd⟩ := witnessExistsAvoidingTarget S (D*M) r hDM hS hlarge
  exact ⟨P,mem_lowDiagonalWitnessSet.mpr ⟨hP,hd⟩⟩

set_option maxHeartbeats 4000000 in
theorem moving_corner_truncation_budget {i j n t g : ℕ}
    (hi : 1000*i ≤ 501*n) (hj : 1000*j ≤ 501*n)
    (ht : 2000*t ≤ n) (hg : g ≤ i+j+t-n+2) :
    400*g ≤ n+800 := by omega

set_option maxHeartbeats 4000000 in
theorem moving_reciprocal_corner_budget {u v j n t g : ℕ} (hn : 100 ≤ n)
    (hi : 499*n ≤ 1000*(u+v)) (hi' : 1000*(u+v) ≤ 501*n)
    (hj : 499*n ≤ 1000*j) (hj' : 1000*j ≤ 501*n)
    (hu : u+v ≤ 4*u) (hv : u+v ≤ 4*v)
    (ht : 2000*t ≤ n) (hg : g ≤ u+v+j+t-n+2) :
    25*j+3*n ≤ 25*(v+2*u) ∧ 3*n ≤ 25*v ∧ v+g < j ∧ u+g < j :=
  reciprocal_corner_budget hn hi hi' hj hj' hu hv
    (moving_corner_truncation_budget hi' hj' ht hg)

end
end SuperPolyChar2.Part63

end Part63S85AxisCornerContract

-- Adapted for this bundle from SuperPolyChar2.Part63S85FrozenModulus. See entry for licenses and changes.
section Part63S85FrozenModulus
namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {ι : Type*}

set_option maxHeartbeats 4000000 in
def axisFreezeBase (S : Finset ι) (C : ι → K[X]) : K[X] :=
  X^2 * ∏ i ∈ S, (C i)^2

set_option maxHeartbeats 4000000 in
def s85FrozenModulus (S : Finset ι) (C : ι → K[X]) (E₀ E₁ : K[X]) : K[X] :=
  lcm (lcm (axisFreezeBase S C) E₀) E₁

set_option maxHeartbeats 4000000 in
theorem axisFreezeBase_monic (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) : (axisFreezeBase S C).Monic := by
  unfold axisFreezeBase
  exact (monic_X.pow 2).mul
    (monic_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2))

set_option maxHeartbeats 4000000 in
theorem axisFreezeBase_natDegree (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) :
    (axisFreezeBase S C).natDegree = 2 + 2 * ∑ i ∈ S, (C i).natDegree := by
  unfold axisFreezeBase
  have hp := monic_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2)
  rw [natDegree_mul ((monic_X : (X : K[X]).Monic).pow 2).ne_zero hp.ne_zero,
    natDegree_pow, natDegree_X, mul_one,
    natDegree_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2)]
  simp_rw [natDegree_pow, ← mul_sum]

set_option maxHeartbeats 4000000 in
theorem s85FrozenModulus_natDegree (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) {E₀ E₁ : K[X]} (h₀ : E₀ ≠ 0) (h₁ : E₁ ≠ 0) :
    (s85FrozenModulus S C E₀ E₁).natDegree ≤
      2 + 2 * (∑ i ∈ S, (C i).natDegree) + E₀.natDegree + E₁.natDegree := by
  let A := axisFreezeBase S C
  let B := lcm A E₀
  have ha : A ≠ 0 := (axisFreezeBase_monic S C hm).ne_zero
  have hb : B ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero ha h₀) (lcm_dvd_mul A E₀)
  have hB := natDegree_le_of_dvd (lcm_dvd_mul A E₀) (mul_ne_zero ha h₀)
  rw [natDegree_mul ha h₀] at hB
  calc
    (s85FrozenModulus S C E₀ E₁).natDegree ≤ (B * E₁).natDegree :=
      natDegree_le_of_dvd (lcm_dvd_mul B E₁) (mul_ne_zero hb h₁)
    _ = B.natDegree + E₁.natDegree := natDegree_mul hb h₁
    _ ≤ _ := by
      change B.natDegree ≤ A.natDegree + E₀.natDegree at hB
      have hA : A.natDegree = 2 + 2 * ∑ i ∈ S, (C i).natDegree := axisFreezeBase_natDegree S C hm
      omega

end
end SuperPolyChar2.Part63

end Part63S85FrozenModulus

