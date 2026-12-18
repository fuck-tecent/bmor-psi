import Conjectures.BenGreen.LogarithmicDilate.Estimates
-- Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eeefc60e52ede1e3bcc4dcddb76817fb013dc793/proofs/Green32.green_32.variants.log_regime.lean
-- Formal statement and definitions: Copyright 2026 The Formal Conjectures Authors.
-- Original proof by @deetilya, https://github.com/lefttosolve2/open-math-agents/pull/292086
-- Split and ported to 4.36.0 for Green 32 (logarithmic variant).
namespace OMA.Green32LogRegime
open Finset Filter Asymptotics
open scoped Pointwise Topology
noncomputable section
-- Keep large finite sums symbolic until the cutoff is needed.
def truncIndex : ℕ := Classical.choose (show ∃ k : ℕ, k = Schedule.K from ⟨_, rfl⟩)

lemma truncIndex_eq : truncIndex = Schedule.K :=
  Classical.choose_spec (show ∃ k : ℕ, k = Schedule.K from ⟨_, rfl⟩)

section Endgame

variable {p : ℕ} [Fact p.Prime]

def outsideLoss (V I : Finset (ZMod p)) (X : ℝ) (y d : ZMod p) :=
  ∑ a ∈ V \ I, bump 0 X (a * d - y)

lemma outsideLoss_mean (w : ZMod p → ℝ) (T : ℕ) (V I : Finset (ZMod p)) (X : ℝ) (y : ZMod p) :
    mean (copies w T) (fun u ↦ outsideLoss V I X y (total T u)) =
      ∑ a ∈ V \ I, trial w T (fun x ↦ bump 0 X (x - y)) a := by
  simp only [mean, outsideLoss, trial, mul_sum, sum_div]
  exact sum_comm

set_option maxHeartbeats 600000 in
lemma Pins.escape (P : Pins p) (hp : 2 < p) {A V : Finset (ZMod p)}
    (I : Finset (ZMod p)) {H X R U M : ℝ} {T i : ℕ}
    (ht : Tracks A V (P.cert R) H i) (hT : 1 ≤ T)
    (hx : 0 ≤ X) (hX : (p : ℝ) ≤ X * A.card) (hn : 0 < A.card)
    (hr : 0 ≤ R) (hu : 0 < U)
    (hD : P.s.card * (R * (U * p)) ≤ X)
    (hi : i * (P.s.card * (R * (U * p))) ≤ 40 * X)
    {y : ZMod p} (hy : clear H X y)
    (hcost : 1 / (p * Real.exp (-P.cost)) + T * P.cost / U ^ 2 +
      (∑ a ∈ V \ I, trial P.law T (fun x ↦ bump 0 X (x - y)) a) < Real.exp (-1200) / 2)
    (hvoid : Real.exp (-1200) / 2 <
      ∑ j ∈ outcomes I T, if j.2.card = 0 then
        OMA.Green32LogRegime.law I P.law T (fun x ↦ bump M X (x - y)) j else 0) :
    ∃ d, d ≠ 0 ∧ Avoids A d y := by
  let W := copies P.law T
  let z := fun d : ZMod p ↦ if d = 0 then (1 : ℝ) else 0
  let g := charge P.s P.b P.m
  let f := fun d ↦ z d + g d / U ^ 2 + outsideLoss V I X y d
  have hz (d) : 0 ≤ z d := by unfold z; split <;> norm_num
  have hg (d) : 0 ≤ g d / U ^ 2 := div_nonneg (charge_nonneg _ _ _ _) (sq_nonneg _)
  have ho (d) : 0 ≤ outsideLoss V I X y d := sum_nonneg fun _ _ ↦ (bump_range _ _ _).1
  refine escape_of_void A I P.law P.pinned T M X y f
    (fun d ↦ add_nonneg (add_nonneg (hz d) (hg d)) (ho d)) ?_ ?_
  · intro d hd hv
    unfold f at hd
    refine ⟨?_, ht.avoids hx hX hn (by positivity) hD hi ?_ hy ?_⟩
    · intro he
      have : z d = 1 := if_pos he
      linarith [hg d, ho d]
    · intro a ha
      have hcharge : g d ≤ U ^ 2 := (div_le_one (by positivity : 0 < U ^ 2)).mp
        (by linarith [hz d, ho d])
      exact Cert.displacement ha (fun j hj ↦ zero_le_one.trans (P.valid j hj)) hr hu.le hcharge
    · intro a ha
      by_cases h : a ∈ I
      · exact hv a h
      by_contra! he
      have hh : bump 0 X (a * d - y) ≤ outsideLoss V I X y d :=
        single_le_sum (f := fun b ↦ bump 0 X (b * d - y))
          (fun _ _ ↦ (bump_range _ _ _).1) (mem_sdiff.mpr ⟨ha, h⟩)
      rw [bump, if_pos he] at hh
      linarith [hz d, hg d]
  · have hpart := P.part hp
    have hz' : mean W (fun u ↦ z (total T u)) ≤ 1 / (p * Real.exp (-P.cost)) :=
      (zero_atom P.pinned hT).trans (one_div_le_one_div_of_le (by positivity) hpart)
    have hg' : mean W (fun u ↦ g (total T u)) ≤ T * P.cost :=
      (charge_copies P.pinned P.s P.b P.m T).trans
        (mul_le_mul_of_nonneg_left (charge_mean _ _ _ hpart) (Nat.cast_nonneg _))
    refine lt_of_le_of_lt ?_ (hcost.trans hvoid)
    refine le_trans ?_ (add_le_add (add_le_add hz' (div_le_div_of_nonneg_right hg' (sq_nonneg U)))
      (outsideLoss_mean P.law T V I X y).le)
    unfold f W mean
    simp only [mul_add, sum_add_distrib, add_div, ← mul_div_assoc, ← sum_div]
    rw [div_right_comm]

end Endgame

namespace Schedule

lemma vanishing_power {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

set_option maxHeartbeats 900000 in
lemma edge_limit (k : ℕ) {a b : ℝ} (ha : 0 < a) (hs : k * a < b / 4)
    {E : ℕ → ℝ} (he : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ (-(b / 2)) *
      momentCap k ((n : ℝ) ^ a) (1200 ^ (k * 2) + E n))) atTop (𝓝 0) := by
  have hneg : -(b / 2) + a * ((k * 2 : ℕ) : ℝ) < 0 := by push_cast; linarith
  have h1 := (vanishing_power hneg).mul
    (((vanishing_power (neg_neg_of_pos ha)).add_const 1).pow (k * 2))
  let g := fun n : ℕ ↦ (2 * ((k * 2 : ℕ) : ℝ)) ^ (k * 2) +
    2 ^ (k * 2) * (k * 2).factorial * (1200 ^ (k * 2) + E n)
  have hg : Tendsto g atTop (𝓝 ((2 * ((k * 2 : ℕ) : ℝ)) ^ (k * 2) +
      2 ^ (k * 2) * (k * 2).factorial * (1200 ^ (k * 2) + (0 : ℝ)))) :=
    ((he.const_add _).const_mul _).const_add _
  have ht := (h1.mul hg).sqrt
  rw [zero_mul, zero_mul, Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.sqrt ((n : ℝ) ^ (-(b / 2) + a * ((k * 2 : ℕ) : ℝ)) *
    ((n : ℝ) ^ (-a) + 1) ^ (k * 2) * g n) = _
  rw [Real.rpow_add hn', Real.rpow_mul_natCast hn'.le,
    mul_assoc ((n : ℝ) ^ (-(b / 2))) _ (((n : ℝ) ^ (-a) + 1) ^ (k * 2)), ← mul_pow,
    mul_add ((n : ℝ) ^ a) _ 1, ← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero, mul_one, mul_assoc]
  rfl

set_option maxHeartbeats 900000 in
lemma void_budget {b : ℝ} (hb : 0 < b) (E : ℕ → ℕ → ℝ)
    (he : ∀ k ≤ r, Tendsto (fun n ↦ E n k) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ range (truncIndex + 1), (E n k +
      (Real.sqrt ((n : ℝ) ^ (-(b / 2)) * momentCap k ((n : ℝ) ^ Δ b)
        (1200 ^ (k * 2) + E n (k * 2))) +
       Real.sqrt ((n : ℝ) ^ (-(γ b / 2)) * momentCap k ((n : ℝ) ^ κ b)
        (1200 ^ (k * 2) + E n (k * 2)))))) < Real.exp (-1200) / 4 := by
  let f := fun k n : ℕ ↦ E n k +
      (Real.sqrt ((n : ℝ) ^ (-(b / 2)) * momentCap k ((n : ℝ) ^ Δ b)
        (1200 ^ (k * 2) + E n (k * 2))) +
       Real.sqrt ((n : ℝ) ^ (-(γ b / 2)) * momentCap k ((n : ℝ) ^ κ b)
        (1200 ^ (k * 2) + E n (k * 2))))
  have ht (k : ℕ) (hk : k ∈ range (truncIndex + 1)) : Tendsto (f k) atTop (𝓝 0) := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [truncIndex_eq] at hk'
    have hkr : k * 2 ≤ r := by unfold r; omega
    obtain ⟨_, _, _, _, hκ, hΔ⟩ := exponents_pos hb
    obtain ⟨_, _, _, hs, ht⟩ := moment_slack hb
    have h1 := edge_limit k hΔ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hΔ.le).trans_lt hs)
      (he _ hkr)
    have h2 := edge_limit k hκ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hκ.le).trans_lt ht)
      (he _ hkr)
    simpa only [f, zero_add] using (he k (by omega)).add (h1.add h2)
  have h := tendsto_finsetSum (range (truncIndex + 1)) ht
  simp only [sum_const_zero] at h
  have hu := h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1200) / 4))
  exact hu

end Schedule

namespace Schedule

lemma exp_decay (s : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * Real.exp (-((n : ℝ) ^ a))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / a) 1 one_pos).comp
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ht.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.rpow_mul (Nat.cast_nonneg n),
    mul_div_cancel₀ s ha.ne', neg_one_mul]

def error (b : ℝ) (n k : ℕ) := tupleError ((n : ℝ) ^ (-δ b))
  (5220 * (n : ℝ) ^ η b) (20 * M n b * Real.exp (-((n : ℝ) ^ (2 * η b))))
  n ((n : ℝ) ^ (3 * η b)) ((n : ℝ) ^ (-(b / 2))) k

set_option maxHeartbeats 600000 in
lemma error_limit {b : ℝ} (hb : 0 < b) (k : ℕ) (hk : k ≤ r) :
    Tendsto (fun n ↦ error b n k) atTop (𝓝 0) := by
  obtain ⟨_, hd, he, _⟩ := exponents_pos hb
  have hsl : -δ b * (1 / 2) + η b * k + 3 * η b * k < 0 := by
    linarith [(moment_slack hb).1, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he.le]
  have h1 := ((vanishing_power hsl).mul
    (((vanishing_power (neg_neg_of_pos hd)).const_mul 2 |>.const_add 1).pow k)).const_mul
      (4 * (k : ℝ) * 5220 ^ k)
  have h2 := (exp_decay ((k : ℝ) + (1 + η b)) (show 0 < 2 * η b by positivity)).const_mul
    (2 * (k : ℝ) * 20)
  have h3 := (vanishing_power (by linarith : -(b / 2) < 0)).const_mul ((k : ℝ) ^ 2 * 1201 ^ k)
  have ht := (h1.add h2).add h3
  simp only [zero_mul, mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [error, tupleError, M, Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
  rw [Real.rpow_add hn' (-δ b * (1 / 2) + η b * k),
    Real.rpow_add hn' (-δ b * (1 / 2)), Real.rpow_mul_natCast hn'.le,
    Real.rpow_mul_natCast hn'.le, Real.rpow_add hn' (k : ℝ), Real.rpow_natCast]
  simp only [mul_pow]
  ring

lemma scheduled_void_budget {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ range (truncIndex + 1), (error b n k +
      (Real.sqrt ((n : ℝ) ^ (-(b / 2)) * momentCap k ((n : ℝ) ^ Δ b)
        (1200 ^ (k * 2) + error b n (k * 2))) +
       Real.sqrt ((n : ℝ) ^ (-(γ b / 2)) * momentCap k ((n : ℝ) ^ κ b)
        (1200 ^ (k * 2) + error b n (k * 2)))))) < Real.exp (-1200) / 4 :=
  void_budget hb (error b) (error_limit hb)

end Schedule

section EdgeEvents

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def edgeScore (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop)
    (w : ZMod p → ℝ) (T : ℕ) (f : ZMod p → ℝ) :=
  ∑ a ∈ A, ∑ b ∈ A with b ≠ a ∧ G b a, trialSet w T f {b, a}

lemma trialSet_nonneg (hw : Pinned (ZMod p) w) (T : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x) (I : Finset (ZMod p)) : 0 ≤ trialSet w T f I :=
  div_nonneg (sum_nonneg fun d _ ↦ mul_nonneg ((hw.copies_law T).pos d).le
    (prod_nonneg fun _ _ ↦ hf _)) (mass_pos (hw.copies_law T).pos).le

lemma edgeScore_nonneg (hw : Pinned (ZMod p) w) (T : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) :
    0 ≤ edgeScore A G w T f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ trialSet_nonneg hw T hf _

lemma law_all (A : Finset (ZMod p)) (w : ZMod p → ℝ) (T : ℕ) (f : ZMod p → ℝ)
    {I : Finset (ZMod p)} (hi : I ⊆ A) :
    (∑ i ∈ outcomes A T, if I ⊆ i.2 then law A w T f i else 0) = trialSet w T f I := by
  rw [outcomes, sum_product, trialSet, mean, sum_div]
  apply sum_congr rfl
  intro d _
  simp only [law, ← mul_ite_zero, ← mul_sum, coin_all _ hi]
  rw [div_mul_eq_mul_div]

set_option maxHeartbeats 900000 in
lemma event_le_score (hw : Pinned (ZMod p) w) (T : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {A I : Finset (ZMod p)} (hi : I ⊆ A)
    (G : ZMod p → ZMod p → Prop)
    (s : Finset ((Fin T → ZMod p) × Finset (ZMod p))) (hsub : s ⊆ outcomes I T)
    (he : ∀ i ∈ s, ¬ Separated G i.2) :
    ∑ i ∈ s, law I w T f i ≤ edgeScore A G w T f := by
  let W := law I w T f
  let F := fun i : (Fin T → ZMod p) × Finset (ZMod p) ↦
    ∑ a ∈ I, ∑ b ∈ I with b ≠ a ∧ G b a, if ({b, a} : Finset _) ⊆ i.2 then W i else 0
  have hw' (i) (hi' : i ∈ outcomes I T) : 0 ≤ W i := law_nonneg hw I T hf i hi'
  have hnn (i) (hi' : i ∈ outcomes I T) (a b : ZMod p) :
      0 ≤ if ({b, a} : Finset _) ⊆ i.2 then W i else 0 := by
    split <;> first | exact hw' i hi' | exact le_rfl
  calc
    _ ≤ ∑ i ∈ s, F i := by
      apply sum_le_sum
      intro i h
      have hh := he i h
      unfold Separated at hh
      push Not at hh
      obtain ⟨b, hb, a, ha, hne, hg⟩ := hh
      have hI := mem_powerset.mp (mem_product.mp (hsub h)).2
      have hm : ({b, a} : Finset _) ⊆ i.2 := insert_subset hb (singleton_subset_iff.mpr ha)
      unfold F
      refine le_trans ?_ (single_le_sum (fun a _ ↦
        sum_nonneg fun b _ ↦ hnn i (hsub h) a b) (hI ha))
      have hc := single_le_sum (s := I.filter fun b ↦ b ≠ a ∧ G b a)
        (fun b _ ↦ hnn i (hsub h) a b) (mem_filter.mpr ⟨hI hb, hne, hg⟩)
      rwa [if_pos hm] at hc
    _ ≤ ∑ i ∈ outcomes I T, F i := sum_le_sum_of_subset_of_nonneg hsub fun i hi' _ ↦
      sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hnn i hi' a b
    _ = edgeScore I G w T f := by
      unfold F edgeScore
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      exact sum_congr rfl fun b hb ↦ law_all I w T f
        (insert_subset (mem_filter.mp hb).1 (singleton_subset_iff.mpr ha))
    _ ≤ _ := by
      unfold edgeScore
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi fun _ _ _ ↦
        sum_nonneg fun _ _ ↦ trialSet_nonneg hw T (fun x ↦ (hf x).1) _)
      exact sum_le_sum fun _ _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hi)
        (fun _ _ _ ↦ trialSet_nonneg hw T (fun x ↦ (hf x).1) _)

set_option maxHeartbeats 900000 in
lemma edge_average (hw : Pinned (ZMod p) w) (T : ℕ)
    (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) {M N X R D Q : ℝ}
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hx : 1 ≤ X) (hp : M ≤ p) (hp' : N ≤ p)
    (hcut : R * N ≤ M / 100) (hscale : N * (320 * X) ≤ p) (hq : 0 ≤ Q)
    (hd : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hedge : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → G b a → q w M T (b - a) ≤ Q) :
    (∑ y : ZMod p, edgeScore A G w T (fun x ↦ bump M X (x - y))) ≤
      A.card * (D * (321 * X * Real.exp 32 * (800 * M / N * Q + 2 * Real.exp (1 - R)))) := by
  unfold edgeScore
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := A)]
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd a ha) (by positivity))
  rw [← nsmul_eq_mul, ← sum_const (s := A.filter fun b ↦ b ≠ a ∧ G b a)]
  apply sum_le_sum
  intro b hb
  obtain ⟨hb, hne, hg⟩ := mem_filter.mp hb
  have hba : b ∉ ({a} : Finset _) := by simpa using hne
  simp only [trialSet, prod_insert hba, prod_singleton]
  refine (pair_average hw T b a N (bump M X) (fun x ↦ (bump_range _ _ _).1)
    (bump_overlap M (by linarith) hscale)).trans ?_
  have hcomp := (q_compare hw hm hn hp hp' hcut T (b - a)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hedge a ha b hb hne hg)
      (by positivity : 0 ≤ 800 * M / N)) le_rfl)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (bump_mass M hx) (Real.exp_pos _).le)
    hcomp (q_gt_zero hw hn _ _).le (by positivity)

end EdgeEvents

section ScoreTransfer

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

set_option maxHeartbeats 800000 in
lemma void_from_scores (hw : Pinned (ZMod p) w) (T : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {A I : Finset (ZMod p)} (hi : I ⊆ A)
    (G W S : ZMod p → ZMod p → Prop) (hs : ∀ a b, G a b → G b a)
    (hcover : ∀ a b, G a b → W a b ∨ S a b)
    {P Q D d x : ℝ} (hp : edgeScore A W w T f ≤ P) (hq : edgeScore A S w T f ≤ Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hfull : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hsmall : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ S b a).card : ℝ) ≤ d)
    (hx : 0 ≤ x) (hx' : x ≤ 1200) (E : ℕ → ℝ)
    (hind : ∀ k ≤ Schedule.r,
      |(∑ i ∈ outcomes I T, law I w T f i * indepCount G i.2 k) - x ^ k / k.factorial| ≤ E k)
    (hbudget : (∑ k ∈ range (truncIndex + 1), (E k +
      (Real.sqrt (P * momentCap k D (1200 ^ (k * 2) + E (k * 2))) +
       Real.sqrt (Q * momentCap k d (1200 ^ (k * 2) + E (k * 2)))))) < Real.exp (-1200) / 4) :
    Real.exp (-1200) / 2 < ∑ i ∈ outcomes I T, if i.2.card = 0 then law I w T f i else 0 := by
  let s := outcomes I T
  let weak := s.filter fun i ↦ ¬ Separated W i.2
  let strong := s.filter fun i ↦ Separated W i.2 ∧ ¬ Separated S i.2
  have hwk : weak ⊆ s := filter_subset _ _
  have hst : strong ⊆ s := filter_subset _ _
  have hwa := (event_le_score hw T hf hi W weak hwk (fun _ h ↦ (mem_filter.mp h).2)).trans hp
  have hsa := (event_le_score hw T hf hi S strong hst (fun _ h ↦ (mem_filter.mp h).2.2)).trans hq
  refine void_from_independent s (law I w T f) (law_nonneg hw I T hf) (law_mass hw I T f)
    Prod.snd G hs weak strong hwk hst ?_ hwa hsa hD hd ?_ ?_ hx hx' E hind truncIndex truncIndex_eq hbudget
  · intro i h hn hm
    have hw' : Separated W i.2 := Classical.byContradiction fun h' ↦ hn (mem_filter.mpr ⟨h, h'⟩)
    have hs' : Separated S i.2 := Classical.byContradiction fun h' ↦ hm (mem_filter.mpr ⟨h, hw', h'⟩)
    intro a ha b hb hne hg
    exact (hcover a b hg).elim (hw' a ha b hb hne) (hs' a ha b hb hne)
  · intro i h a ha
    have hsub := (mem_powerset.mp (mem_product.mp (hwk h)).2).trans hi
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))).trans (hfull a (hsub ha))
  · intro i h a ha
    have hsub := (mem_powerset.mp (mem_product.mp (hst h)).2).trans hi
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hsmall a (hsub ha))
    intro b hb
    obtain ⟨hb, hne, hg⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hsub hb, hne, (hcover b a hg).resolve_left
      ((mem_filter.mp h).2.1 b hb a ha hne)⟩

end ScoreTransfer

section CenterAssembly

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def live (A : Finset (ZMod p)) (B : ZMod p → Finset (ZMod p)) (y : ZMod p) :=
  A.filter fun a ↦ y ∈ active (B a)

set_option maxHeartbeats 900000 in
lemma outside_average (hw : Pinned (ZMod p) w) (T : ℕ)
    {A V : Finset (ZMod p)} (ha : A ⊆ V) (B : ZMod p → Finset (ZMod p))
    (hn : ∀ a ∈ A, (B a).Nonempty)
    {e X : ℝ} (hx : 1 ≤ X)
    (hs : ∀ a ∈ A, ∀ h ∈ B a, 1 - e ≤ phi w (h * a) ^ T)
    (hsmall : ∀ a ∈ A, ∀ h ∈ B a, 64 * (lengthZ h * (160 * X)) ≤ p) :
    (∑ y : ZMod p, ∑ a ∈ V \ live A B y, trial w T (fun x ↦ bump 0 X (x - y)) a) ≤
      (V \ A).card * (321 * X) + A.card * (4 * e * (321 * X)) := by
  let f := fun y a : ZMod p ↦ trial w T (fun x ↦ bump 0 X (x - y)) a
  have he (y : ZMod p) :
      (∑ a ∈ V \ live A B y, f y a) =
      (∑ a ∈ V \ A, f y a) + ∑ a ∈ A, if y ∈ active (B a) then 0 else f y a := by
    have h1 := sum_sdiff (f := f y) (show live A B y ⊆ V from (filter_subset _ _).trans ha)
    have h2 := sum_sdiff (f := f y) ha
    have h3 := sum_filter_add_sum_filter_not A (fun a ↦ y ∈ active (B a)) (f y)
    simp only [sum_filter, ite_not] at h3
    unfold live at h1
    conv_lhs at h1 => rhs; rw [sum_filter]
    unfold live
    linarith
  change (∑ y, ∑ a ∈ V \ live A B y, f y a) ≤ _
  simp_rw [he]
  rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := A)]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul, ← sum_const (s := V \ A)]
    exact sum_le_sum fun a _ ↦ (sum_trials hw T a (bump 0 X)).trans_le (bump_mass 0 hx)
  · rw [← nsmul_eq_mul, ← sum_const (s := A)]
    exact sum_le_sum fun a ha' ↦ inactive_average hw T a (B a) (hn a ha') hx
      (hs a ha') (hsmall a ha')

set_option maxHeartbeats 800000 in
lemma good_center [Fact p.Prime] (hw : Pinned (ZMod p) w) (T : ℕ)
    {A V : Finset (ZMod p)} (ha : A ⊆ V) (B : ZMod p → Finset (ZMod p))
    (W S : ZMod p → ZMod p → Prop) {H X M e U Q P R E : ℝ}
    (hH : 1 ≤ H) (hp : H < p) (hx : 1 ≤ X) (hm : 1 ≤ M)
    (hu : 0 ≤ U) (hq : 0 < Q) (hP : 0 < P) (hR : 0 < R) (hE : 0 < E)
    (hn : ∀ a ∈ A, (B a).Nonempty) (hcard : ∀ a ∈ A, q w M T a ≤ U * (B a).card)
    (hs : ∀ a ∈ A, ∀ h ∈ B a, 1 - e ≤ phi w (h * a) ^ T)
    (hsmall : ∀ a ∈ A, ∀ h ∈ B a, 64 * (lengthZ h * (160 * X)) ≤ p)
    (hclear : H * (202 * H * X + 1) ≤ (p : ℝ) / 10)
    (hsize : A.card * (321 * X) ≤ (p : ℝ) / 3 * 1200)
    (hactive : A.card * (U * (4 * p)) ≤ (p : ℝ) / 10 * Q)
    (hout : (V \ A).card * (321 * X) + A.card * (4 * e * (321 * X)) ≤ (p : ℝ) / 10 * E)
    (hwk : (∑ y, edgeScore A W w T (fun x ↦ bump M X (x - y))) ≤ (p : ℝ) / 10 * P)
    (hst : (∑ y, edgeScore A S w T (fun x ↦ bump M X (x - y))) ≤ (p : ℝ) / 10 * R) :
    ∃ y : ZMod p, clear H X y ∧
      (∑ a ∈ live A B y, trial w T (fun x ↦ bump M X (x - y)) a) ≤ 1200 ∧
      (∑ a ∈ live A B y, q w M T a) ≤ Q ∧
      edgeScore A W w T (fun x ↦ bump M X (x - y)) ≤ P ∧
      edgeScore A S w T (fun x ↦ bump M X (x - y)) ≤ R ∧
      (∑ a ∈ V \ live A B y, trial w T (fun x ↦ bump 0 X (x - y)) a) ≤ E := by
  have htrial (N : ℝ) (y a : ZMod p) : 0 ≤ trial w T (fun x ↦ bump N X (x - y)) a :=
    (trial_range hw T (fun _ ↦ bump_range _ _ _) a).1
  have hsum : (∑ y, ∑ a ∈ live A B y, trial w T (fun x ↦ bump M X (x - y)) a) ≤
      (p : ℝ) / 3 * 1200 := by
    refine le_trans ?_ hsize
    calc
      _ ≤ ∑ y : ZMod p, ∑ a ∈ A, trial w T (fun x ↦ bump M X (x - y)) a :=
        sum_le_sum fun y _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun a _ _ ↦ htrial M y a)
      _ ≤ _ := by
        rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := A)]
        exact sum_le_sum fun a _ ↦ (sum_trials hw T a (bump M X)).trans_le (bump_mass M hx)
  have h1 := CenterCost.average (by norm_num : (0 : ℝ) < 1200)
    (fun y ↦ sum_nonneg fun a _ ↦ htrial M y a) hsum
  have h2 := CenterCost.average hq (fun _ ↦ sum_nonneg fun a _ ↦ (q_gt_zero hw hm T a).le)
    ((active_average A B (q w M T) hu hn hcard).trans hactive)
  have h3 := CenterCost.average hP (fun _ ↦ edgeScore_nonneg hw T
    (fun _ ↦ (bump_range _ _ _).1) A W) hwk
  have h4 := CenterCost.average hR (fun _ ↦ edgeScore_nonneg hw T
    (fun _ ↦ (bump_range _ _ _).1) A S) hst
  have h5 := CenterCost.average hE (fun y ↦ sum_nonneg fun a _ ↦ htrial 0 y a)
    ((outside_average hw T ha B hn hx hs hsmall).trans hout)
  exact select_center hH hp (by linarith : 0 ≤ X) h1 h2 h3 h4 h5 (by linarith)

end CenterAssembly

section Preparation

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {w : ZMod p → ℝ}

omit [Fact p.Prime] in
lemma trim_degree (A : Finset (ZMod p)) (N : ZMod p → Finset (ZMod p))
    {k D E : ℝ} (hd : 0 < D) (hb : ∀ a ∈ A, ((N a).card : ℝ) ≤ k)
    (hc : 2 * A.card * k ≤ E * D) :
    ∃ I ⊆ A, ((A \ I).card : ℝ) ≤ E ∧
      ∀ a ∈ I, ((I.filter fun b ↦ b ≠ a ∧ (a ∈ N b ∨ b ∈ N a)).card : ℝ) ≤ D := by
  let f := fun a ↦ ((A.filter fun b ↦ b ∈ N a ∨ a ∈ N b).card : ℝ)
  let I := A.filter fun a ↦ f a ≤ D
  have hi : I ⊆ A := filter_subset _ _
  refine ⟨I, hi, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hd
    rw [← nsmul_eq_mul, ← sum_const (s := A \ I)]
    refine le_trans ?_ ((degree_budget A N hb).trans hc)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset : A \ I ⊆ A)
      (fun _ _ _ ↦ Nat.cast_nonneg _))
    apply sum_le_sum
    intro a ha
    exact le_of_not_ge fun h ↦ (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  · intro a ha
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (show f a ≤ D from (mem_filter.mp ha).2)
    intro b hb
    exact mem_filter.mpr ⟨hi (mem_filter.mp hb).1, (mem_filter.mp hb).2.2.symm⟩

omit [Fact p.Prime] in
lemma trim_sets {V I D J F : Finset (ZMod p)} {E : ℝ}
    (hI : ((V \ I).card : ℝ) ≤ 3 * E) (hd : (D.card : ℝ) ≤ E)
    (hJ : (((I \ D) \ J).card : ℝ) ≤ E) (hf : (F.card : ℝ) ≤ E) :
    ((V \ (J \ F)).card : ℝ) ≤ 6 * E := by
  have hsub : V \ (J \ F) ⊆ (V \ I) ∪ D ∪ ((I \ D) \ J) ∪ F := by
    intro a ha
    obtain ⟨hv, hn⟩ := mem_sdiff.mp ha
    by_cases hf' : a ∈ F
    · exact mem_union_right _ hf'
    apply mem_union_left
    by_cases hi' : a ∈ I
    · by_cases hd' : a ∈ D
      · exact mem_union_left _ (mem_union_right _ hd')
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi', hd'⟩,
        fun hj ↦ hn (mem_sdiff.mpr ⟨hj, hf'⟩)⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv, hi'⟩))
  have hcard : (V \ (J \ F)).card ≤ (V \ I).card + D.card + ((I \ D) \ J).card + F.card := by
    apply (card_le_card hsub).trans
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)
  have hcast : ((V \ (J \ F)).card : ℝ) ≤
      ((V \ I).card : ℝ) + D.card + ((I \ D) \ J).card + F.card := by exact_mod_cast hcard
  linarith

set_option maxHeartbeats 800000 in
lemma terminal_graph (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    {V I D : Finset (ZMod p)} (hi : I ⊆ V) {M m E L d τ σ H e : ℝ} (T : ℕ → ℕ)
    (J r k : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) (he : 0 ≤ e) (he' : e ≤ 1)
    (hI : ((V \ I).card : ℝ) ≤ 3 * E) (hd : (D.card : ℝ) ≤ E)
    (hreg : ∀ a ∈ V, a ∉ D → RegularAt w V m M T J r k e a)
    (hq : ∀ a ∈ I, q w M (T 0) a < τ ∧ ((neighbors V (q w M (T 0)) τ a).card : ℝ) < H)
    (hsep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → q w M (T 0) (a - b) < σ)
    (hden : ∀ j < J, r * (M ^ 2 * (T j * (40 / m))) ≤ e / 3)
    (hL : 0 < L) (hdegree : 2 * V.card * ((k * r : ℕ) : ℝ) ≤ E * L)
    (hT : ∀ j, T j ≤ T (j + 1)) (hδ : 0 < d)
    (hbudget : V.card * Real.log (20 * M) < J * (E * d)) :
    ∃ j < J, ∃ A ⊆ V, ((V \ A).card : ℝ) ≤ 6 * E ∧
      (∀ a ∈ A, q w M (T j) a ≤ τ ∧ Real.exp (-d) * q w M (T j) a ≤ q w M (T (j + 1)) a) ∧
      ∃ G W S : ZMod p → ZMod p → Prop,
        (∀ a b, G a b → G b a) ∧ (∀ a b, G a b → W a b ∨ S a b) ∧
        (∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ L) ∧
        (∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ W b a).card : ℝ) ≤ L) ∧
        (∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ S b a).card : ℝ) ≤ H) ∧
        (∀ a ∈ A, ∀ b ∈ A, b ≠ a → W b a → q w M (T j) (b - a) ≤ τ) ∧
        (∀ a ∈ A, ∀ b ∈ A, b ≠ a → S b a → q w M (T j) (b - a) ≤ σ) ∧
        (∀ a ∈ A, ∀ U ⊆ A, U.card < r → a ∉ U → (∀ b ∈ U, ¬ G a b) →
          joint w M (T j) (insert a U) ≤ (1 + 2 * e) * q w M (T j) a * joint w M (T j) U) := by
  have hi' : I \ D ⊆ V := sdiff_subset.trans hi
  obtain ⟨N, hn, hdec⟩ := regular_neighborhoods ho hw V (I \ D) hi' hm M T J r k he he' hden
    (fun a ha ↦ hreg a (hi' ha) (mem_sdiff.mp ha).2)
  have hdeg := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi')) (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg (α := ℝ) (k * r))).trans hdegree
  obtain ⟨U, hu, hU, hlow⟩ := trim_degree (I \ D) N hL
    (fun a ha ↦ Nat.cast_le.mpr (hn a ha).1) hdeg
  obtain ⟨j, hj, F, _, hf, hscale⟩ := choose_scale hw V hM T hT J hδ hbudget
  let A := U \ F
  have hau : A ⊆ U := sdiff_subset
  have hai : A ⊆ I := (hau.trans hu).trans sdiff_subset
  have hav := hai.trans hi
  have htime (a) : q w M (T j) a ≤ q w M (T 0) a :=
    q_time hw.even hw.test hw.pos M (monotone_nat_of_le_succ hT (Nat.zero_le j)) a
  obtain ⟨G, hG⟩ : ∃ G : ZMod p → ZMod p → Prop, ∀ a b, G a b ↔ b ∈ N a ∨ a ∈ N b :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ZMod p → ZMod p → Prop, ∀ a b,
      W a b ↔ G a b ∧ q w M (T 0) (a - b) < τ := ⟨_, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ZMod p → ZMod p → Prop, ∀ a b,
      S a b ↔ τ ≤ q w M (T 0) (a - b) := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hfull (a) (ha : a ∈ A) : ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ L :=
    by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hlow a (hau ha))
      intro b hb
      obtain ⟨hb, hn, hg⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hau hb, hn, (hG _ _).mp hg⟩
  refine ⟨j, hj, A, hav, trim_sets hI hd hU hf, ?_, G, W, S, fun _ _ h ↦ (hG _ _).mpr ((hG _ _).mp h).symm,
    ?_, hfull, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha ↦ ⟨(htime a).trans (hq a (hai ha)).1.le, hscale a (hav ha) (mem_sdiff.mp ha).2⟩
  · intro a b h
    exact (lt_or_ge (q w M (T 0) (a - b)) τ).imp (fun h' ↦ (hW _ _).mpr ⟨h, h'⟩) (hS _ _).mpr
  · intro a ha
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hfull a ha)
    intro b hb
    obtain ⟨hb, hne, h⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb, hne, ((hW _ _).mp h).1⟩
  · intro a ha
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hq a (hai ha)).2.le
    intro b hb
    obtain ⟨hb, hne, h⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨hav hb, hne.symm, ?_⟩
    rw [← neg_sub b a, q_even]
    exact (hS _ _).mp h
  · exact fun _ _ _ _ _ h ↦ (htime _).trans ((hW _ _).mp h).2.le
  · exact fun a ha b hb hne _ ↦ (htime _).trans (hsep b (hai hb) a (hai ha) hne).le
  · intro a ha B hB hk hnot hdis
    exact hdec j hj a (hu (hau ha)) B (hB.trans (hau.trans hu)) hk.le hnot
      (fun b hb h ↦ hdis b hb ((hG _ _).mpr (Or.inl h)))

end Preparation

section Terminal

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {w : ZMod p → ℝ}

set_option maxHeartbeats 900000 in
lemma supports_for_scale (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (A : Finset (ZMod p)) (T n : ℕ) {M R D e d U X : ℝ}
    (hm : 1 ≤ M) (hp : M ≤ p) (hr : 0 ≤ R) (hd : 0 < D) (he : e ≤ 1)
    (hX : 0 ≤ X) (hx : 64 * (D * (160 * X)) ≤ p)
    (ht : (1 - e) ^ n + 2 * Real.exp (1 - R) ≤ Real.exp (-d) * (1 / (20 * M)) / 2)
    (hU : 16 * (2 * (R * M) / D + 1) ≤ M * Real.exp (-d) * U)
    (hscale : ∀ a ∈ A, Real.exp (-d) * q w M T a ≤ q w M (T * n) a) :
    ∃ B : ZMod p → Finset (ZMod p), (∀ a ∈ A, (B a).Nonempty) ∧
      (∀ a ∈ A, q w M T a ≤ U * (B a).card) ∧
      (∀ a ∈ A, ∀ h ∈ B a, 1 - 4 * e ≤ phi w (h * a) ^ T) ∧
      (∀ a ∈ A, ∀ h ∈ B a, 64 * (lengthZ h * (160 * X)) ≤ p) := by
  have hex (a : ZMod p) (ha : a ∈ A) := active_support ho hw hm hp hr hd T n a he
    (mul_pos (Real.exp_pos (-d)) (q_gt_zero hw hm T a))
    (ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (q_bounds hw hm T a).1 (Real.exp_pos _).le) (by norm_num))) (hscale a ha)
  choose! B hB using hex
  have hcard (a) (ha : a ∈ A) : q w M T a ≤ U * (B a).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < M * Real.exp (-d))
    linarith only [(hB a ha).1, mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α := ℝ) (B a).card)]
  refine ⟨B, ?_, hcard, fun a ha h hh ↦ ((hB a ha).2 h hh).2, ?_⟩
  · intro a ha
    apply nonempty_of_ne_empty
    intro h
    have hh := hcard a ha
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hh
    exact (q_gt_zero hw hm T a).not_ge hh
  · intro a ha h hh
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((hB a ha).2 h hh).1 (by positivity : 0 ≤ 160 * X))
        (by norm_num : (0 : ℝ) ≤ 64)).trans hx

set_option maxHeartbeats 900000 in
lemma neighbor_mass (hw : Pinned (ZMod p) w) (T : ℕ) (y : ZMod p)
    {A I : Finset (ZMod p)} (hi : I ⊆ A)
    (G : ZMod p → ZMod p → Prop) {M L X D τ B : ℝ}
    (hm : 1 ≤ M) (hx : 1 ≤ X) (hL : 261 * X * (20 * M) ≤ L * p)
    (hl : 0 ≤ L) (ht : 0 ≤ τ)
    (hq : ∀ a ∈ A, q w M T a ≤ τ)
    (hd : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hb : (D + 1) * (L * τ + 20 * M * Real.exp (-((M * X / p) ^ 2))) ≤ B) :
    ∀ b ∈ I, (∑ a ∈ I with a = b ∨ G a b, trial w T (fun x ↦ bump M X (x - y)) a) ≤ B := by
  intro b hbi
  let S := A.filter fun a ↦ a ≠ b ∧ G a b
  have hsub : (I.filter fun a ↦ a = b ∨ G a b) ⊆ insert b S := by
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hne ↦
      mem_filter.mpr ⟨hi ha, hne, h.resolve_left hne⟩)
  have hc : ((I.filter fun a ↦ a = b ∨ G a b).card : ℝ) ≤ D + 1 := by
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hle
    rw [Nat.cast_add, Nat.cast_one] at hc'
    exact hc'.trans (add_le_add (hd b (hi hbi)) le_rfl)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ L * τ + 20 * M * Real.exp (-((M * X / p) ^ 2)))).trans hb)
  rw [← nsmul_eq_mul, ← sum_const (s := I.filter fun a ↦ a = b ∨ G a b)]
  exact sum_le_sum fun a ha ↦ (bump_trial_bound hw T a y hm hx hL).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hq a (hi (mem_filter.mp ha).1)) hl) le_rfl)

def momentBudget (P Q D d : ℝ) (E : ℕ → ℝ) : Prop :=
  (∑ k ∈ range (truncIndex + 1), (E k +
      (Real.sqrt (P * momentCap k D (1200 ^ (k * 2) + E (k * 2))) +
       Real.sqrt (Q * momentCap k d (1200 ^ (k * 2) + E (k * 2)))))) < Real.exp (-1200) / 4

set_option maxHeartbeats 1000000 in
lemma terminal_void (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (T : ℕ) (y : ZMod p) {A I : Finset (ZMod p)} (hi : I ⊆ A)
    (G W S : ZMod p → ZMod p → Prop) (hs : ∀ a b, G a b → G b a)
    (hcover : ∀ a b, G a b → W a b ∨ S a b)
    {M L e X τ D d P Q B N U : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X)
    (hL : 261 * X * (20 * M) ≤ L * p) (hl : 0 ≤ L) (he : 0 ≤ e) (he' : e ≤ 1)
    (hD : 0 ≤ D) (hd : 0 ≤ d) (ht : 0 ≤ τ) (hB : 0 ≤ B)
    (hN : (A.card : ℝ) ≤ N) (hq : ∀ a ∈ A, q w M (T * 2) a ≤ τ)
    (hdec : ∀ a ∈ A, ∀ J ⊆ A, J.card < Schedule.r → a ∉ J → (∀ b ∈ J, ¬ G a b) →
      joint w M (T * 2) (insert a J) ≤ (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) J)
    (hfull : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hsmall : ∀ a ∈ A, ((A.filter fun b ↦ b ≠ a ∧ S b a).card : ℝ) ≤ d)
    (hb : (D + 1) * (L * τ + 20 * M * Real.exp (-((M * X / p) ^ 2))) ≤ B)
    (hbudget : momentBudget P Q D d (tupleError e L
      (20 * M * Real.exp (-((M * X / p) ^ 2))) N U B))
    (hmean : (∑ a ∈ I, trial w (T * 2) (fun x ↦ bump M X (x - y)) a) ≤ 1200)
    (hactive : ∑ a ∈ I, q w M (T * 2) a ≤ U)
    (hwk : edgeScore A W w (T * 2) (fun x ↦ bump M X (x - y)) ≤ P)
    (hst : edgeScore A S w (T * 2) (fun x ↦ bump M X (x - y)) ≤ Q) :
    Real.exp (-1200) / 2 < ∑ i ∈ outcomes I (T * 2), if i.2.card = 0 then
      law I w (T * 2) (fun x ↦ bump M X (x - y)) i else 0 := by
  let f := fun x ↦ bump M X (x - y)
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := bump_range _ _ _
  have h0 : 0 ≤ ∑ a ∈ I, trial w (T * 2) f a :=
    sum_nonneg fun a _ ↦ (trial_range hw _ hf a).1
  have hnei := neighbor_mass hw (T * 2) y hi G hm hx hL hl ht hq hfull hb
  have hind := bump_moments ho hw T y hm hx hL hl he he' I G hs
    (fun a ha J hj ↦ hdec a (hi ha) J (hj.trans hi)) hactive
    ((Nat.cast_le.mpr (card_le_card hi)).trans hN) hB hnei hmean
  exact void_from_scores hw _ hf hi G W S hs hcover hwk hst hD hd hfull hsmall
    h0 hmean _ hind hbudget

end Terminal

section FinishStage

open scoped Classical

/-- Scalar inequalities needed after graph reduction. The parameter H controls
the removed representatives, and U controls the active weight at each vertex. -/
structure FinishBounds (n p : ℕ) (M X H E τ σ D d L e β R A U N Q P S B Y : ℝ) : Prop where
  hm : 1 ≤ M
  hp : M ≤ p
  hx : 1 ≤ X
  hH : 1 ≤ H
  hH' : H < p
  ht : 0 ≤ τ
  hs : 0 ≤ σ
  hD : 0 ≤ D
  hd : 0 ≤ d
  hl : 0 ≤ L
  he : 0 ≤ e
  he' : e ≤ 1
  hr : 0 ≤ R
  ha : 0 < A
  hu : 0 ≤ U
  hn : 1 ≤ N
  hn' : N ≤ p
  hq : 0 < Q
  hP : 0 < P
  hS : 0 < S
  hB : 0 ≤ B
  hY : 0 < Y
  kernel : R * N ≤ M / 100
  overlap : N * (320 * X) ≤ p
  near : 64 * (A * (160 * X)) ≤ p
  tail : (1 - R⁻¹) ^ n + 2 * Real.exp (1 - R) ≤ Real.exp (-β) * (1 / (20 * M)) / 2
  wave : R⁻¹ ≤ 1
  support : 16 * (2 * (R * M) / A + 1) ≤ M * Real.exp (-β) * U
  rational : H * (202 * H * X + 1) ≤ (p : ℝ) / 10
  first : n * (321 * X) ≤ (p : ℝ) / 3 * 1200
  active : n * (U * (4 * p)) ≤ (p : ℝ) / 10 * Q
  outside : 6 * E * (321 * X) + n * (4 * (4 * R⁻¹) * (321 * X)) ≤ (p : ℝ) / 10 * Y
  weak : n * (D * (321 * X * Real.exp 32 * (800 * M / N * τ + 2 * Real.exp (1 - R)))) ≤
    (p : ℝ) / 10 * P
  strong : n * (d * (321 * X * Real.exp 32 * (800 * M / N * σ + 2 * Real.exp (1 - R)))) ≤
    (p : ℝ) / 10 * S
  domination : 261 * X * (20 * M) ≤ L * p
  neighbors : (D + 1) * (L * τ + 20 * M * Real.exp (-((M * X / p) ^ 2))) ≤ B
  moments : momentBudget P S D d (tupleError e L (20 * M * Real.exp (-((M * X / p) ^ 2))) n Q B)

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1600000 in
lemma finish_stage {n i t : ℕ} {M X H E τ σ D d L e β R A U N Q P S B Y : ℝ}
    (h : FinishBounds n p M X H E τ σ D d L e β R A U N Q P S B Y)
    (hp : 2 < p) (pins : Pins p) {Z V I : Finset (ZMod p)}
    (hz : Z.card = n) (hn : 0 < n) (hX : (p : ℝ) ≤ X * n) (hT : 1 ≤ t * 2)
    {ρ u : ℝ} (hr : 0 ≤ ρ) (hu : 0 < u) (ht : Tracks Z V (pins.cert ρ) H i)
    (hdisp : pins.s.card * (ρ * (u * p)) ≤ X)
    (hpath : i * (pins.s.card * (ρ * (u * p))) ≤ 40 * X)
    (hcost : 1 / (p * Real.exp (-pins.cost)) + (↑(t * 2 : ℕ) : ℝ) * pins.cost / u ^ 2 +
      Y < Real.exp (-1200) / 2)
    (hiv : I ⊆ V) (hsize : (I.card : ℝ) ≤ n) (hmiss : ((V \ I).card : ℝ) ≤ 6 * E)
    (hmode : ∀ a ∈ I, q pins.law M (t * 2) a ≤ τ ∧
      Real.exp (-β) * q pins.law M (t * 2) a ≤ q pins.law M (t * 2 * n) a)
    (G W F : ZMod p → ZMod p → Prop) (hs : ∀ a b, G a b → G b a)
    (hcover : ∀ a b, G a b → W a b ∨ F a b)
    (hg : ∀ a ∈ I, ((I.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hw : ∀ a ∈ I, ((I.filter fun b ↦ b ≠ a ∧ W b a).card : ℝ) ≤ D)
    (hf : ∀ a ∈ I, ((I.filter fun b ↦ b ≠ a ∧ F b a).card : ℝ) ≤ d)
    (hwq : ∀ a ∈ I, ∀ b ∈ I, b ≠ a → W b a → q pins.law M (t * 2) (b - a) ≤ τ)
    (hfq : ∀ a ∈ I, ∀ b ∈ I, b ≠ a → F b a → q pins.law M (t * 2) (b - a) ≤ σ)
    (hdec : ∀ a ∈ I, ∀ J ⊆ I, J.card < Schedule.r → a ∉ J → (∀ b ∈ J, ¬ G a b) →
      joint pins.law M (t * 2) (insert a J) ≤ (1 + 2 * e) * q pins.law M (t * 2) a *
        joint pins.law M (t * 2) J) :
    ∃ d y, d ≠ 0 ∧ Avoids Z d y := by
  have ho : OddGroup (ZMod p) := odd_zmod hp
  have hm := h.hm
  have hx := h.hx
  have hr' := h.hr
  have hd := h.hd
  have hD := h.hD
  have hN := h.hn
  have hτ := h.ht
  have hσ := h.hs
  have hU := h.hu
  obtain ⟨C, hne, hc, hφ, hsmall⟩ := supports_for_scale ho pins.pinned I (t * 2) n hm h.hp
    h.hr h.ha h.wave (zero_le_one.trans hx) h.near h.tail h.support (fun a ha ↦ (hmode a ha).2)
  have hweak := edge_average pins.pinned (t * 2) I W hm hN hx h.hp h.hn' h.kernel h.overlap
    hτ hw hwq
  have hstrong := edge_average pins.pinned (t * 2) I F hm hN hx h.hp h.hn' h.kernel h.overlap
    hσ hf hfq
  obtain ⟨y, hy, hmean, hactive, hwk, hst, hout⟩ :=
    good_center pins.pinned (t * 2) hiv C W F h.hH h.hH' hx hm hU h.hq h.hP h.hS h.hY
      hne hc hφ hsmall h.rational
      ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans h.first)
      ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans h.active)
      ((add_le_add (mul_le_mul_of_nonneg_right hmiss (by positivity))
        (mul_le_mul_of_nonneg_right hsize (by positivity))).trans h.outside)
      (hweak.trans ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans h.weak))
      (hstrong.trans ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans h.strong))
  have hvoid := terminal_void ho pins.pinned t y (show live I C y ⊆ I from filter_subset _ _)
    G W F hs hcover hm hx h.domination h.hl h.he h.he' hD hd hτ h.hB hsize
    (fun a ha ↦ (hmode a ha).1) hdec hg hf h.neighbors h.moments hmean hactive hwk hst
  obtain ⟨d', hd', ha⟩ := pins.escape hp (live I C y) ht hT (zero_le_one.trans hx)
    (by rwa [hz]) (by rwa [hz]) hr hu hdisp hpath hy
    (lt_of_le_of_lt (add_le_add le_rfl hout) hcost) hvoid
  exact ⟨d', y, hd', ha⟩

end FinishStage

namespace Schedule

/- The remaining estimates are uniform in the prime once n² ≤ p. Each strict
exponent inequality absorbs a fixed constant. We use this separately at each
stage, then intersect the finitely many eventual conditions. -/

lemma scale_lt {a b C D : ℝ} (hab : a < b) (hc : 0 < C) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a < D * (n : ℝ) ^ b := by
  filter_upwards [eventually_gt_atTop 0, eventual_power hab (show 0 < D / (2 * C) by positivity)]
    with n hn h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  linarith only [h, show 0 < D * (n : ℝ) ^ b by positivity]

lemma decay_bound {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (1 - (n : ℝ) ^ a) < (n : ℝ) ^ b := by
  filter_upwards [eventually_gt_atTop 0, (exp_decay (-b) ha).eventually
    (gt_mem_nhds (Real.exp_pos (-1)))] with n hn h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn0.le, inv_mul_lt_iff₀ (by positivity)] at h
  rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.exp_neg 1, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h
  linarith only [h]

lemma miss_bound {t R : ℝ} {k : ℕ} (ht : t ≤ 1) (h : R ≤ (k : ℝ) * t) :
    (1 - t) ^ k ≤ Real.exp (-R) := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ht) h1 k).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

def loss : ℝ := Real.exp (-1200) / 8

lemma loss_pos : 0 < loss := by unfold loss; positivity

lemma tiny : 6 * ε * 321 < loss / 20 := by
  unfold ε loss
  have hh : (400000 : ℝ) < Real.exp 1800 := by
    rw [show (1800 : ℝ) = 2 * 900 by norm_num, two_mul, Real.exp_add]
    nlinarith [Real.add_one_le_exp 900]
  rw [show (-1200 : ℝ) = -3000 + 1800 by norm_num, Real.exp_add]
  linarith only [mul_lt_mul_of_pos_left hh (Real.exp_pos (-3000)), Real.exp_pos (-3000)]

set_option maxHeartbeats 900000 in
lemma edge_budget {b a c : ℝ} (he : 0 < η b) (ha : a + η b < c / 2)
    (hc : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
    n * ((n : ℝ) ^ a * (321 * ((p : ℝ) / n) * Real.exp 32 *
      (800 * M n b / (n / 320 : ℝ) * (n : ℝ) ^ (-c) + 2 * Real.exp (1 - (n : ℝ) ^ η b)))) ≤
      (p : ℝ) / 10 * (n : ℝ) ^ (-(c / 2)) := by
  filter_upwards [eventually_ge_atTop 320,
    scale_lt (show (a + η b + -c : ℝ) < -(c / 2) by linarith)
      (show (0 : ℝ) < 2000000000 * Real.exp 32 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (a + (-10) : ℝ) < -(c / 2) by linarith)
      (show (0 : ℝ) < 20000 * Real.exp 32 by positivity) (show (0 : ℝ) < 1 by positivity),
    decay_bound he (-10)] with n hn h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Real.rpow_add hn0, one_mul] at h1 h2
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h4 := mul_lt_mul_of_pos_left h3 (show 0 < (n : ℝ) ^ a * Real.exp 32 by positivity)
  rw [M, Real.rpow_add hn0, Real.rpow_one]
  field_simp
  linarith only [h1, h2, h4, show 0 < (n : ℝ) ^ (-(c / 2)) by positivity]

def H (n : ℕ) := (n : ℝ) ^ (1 / 40 : ℝ)

/-- The grid length is p/n. The frequency cutoff is n^η and the comparison
kernel has width n/320. The active weight budget n^(3η) leaves room for the
two powers of n^η lost in the short-block construction. -/
def Ready (n p : ℕ) (b : ℝ) := FinishBounds n p (M n b) (p / n) (H n) (ε * n)
  ((n : ℝ) ^ (-b)) ((n : ℝ) ^ (-γ b)) ((n : ℝ) ^ Δ b) ((n : ℝ) ^ κ b)
  (5220 * (n : ℝ) ^ η b) ((n : ℝ) ^ (-δ b)) (η b * Real.log n) ((n : ℝ) ^ η b)
  (n / 10240) ((n : ℝ) ^ (3 * η b) / (40 * n)) (n / 320) ((n : ℝ) ^ (3 * η b))
  ((n : ℝ) ^ (-(b / 2))) ((n : ℝ) ^ (-(γ b / 2))) ((n : ℝ) ^ (-(b / 2))) loss

set_option maxHeartbeats 2400000 in
lemma ready {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (n : ℝ) ^ 2 ≤ p → Ready n p b := by
  obtain ⟨_, hd, he, hg, hk, hD⟩ := exponents_pos hb
  obtain ⟨_, hd1, hd2, _⟩ := moment_slack hb
  have hy := loss_pos
  have hg' : γ b < b := (cost_slack hb).2.2.2.2.2.1
  have hh : η b < γ b := (cost_slack hb).2.2.2.2.2.2
  filter_upwards [eventually_ge_atTop 320,
    scale_lt (show (η b + η b : ℝ) < 1 by linarith)
      (show (0 : ℝ) < 1 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (1 + η b + η b + (-10) : ℝ) < 0 by linarith)
      (show (0 : ℝ) < 120 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (η b + η b : ℝ) < 3 * η b by linarith)
      (show (0 : ℝ) < 20000000 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (1 / 40 + 1 / 40 : ℝ) < 1 by linarith)
      (show (0 : ℝ) < 2100 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (0 : ℝ) < η b by linarith)
      (show (0 : ℝ) < 110000 by positivity) (show (0 : ℝ) < loss by positivity),
    scale_lt (show (Δ b + η b + -b : ℝ) < -(b / 2) by linarith)
      (show (0 : ℝ) < 22000 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (Δ b + (1 + η b) + (-10) : ℝ) < -(b / 2) by linarith)
      (show (0 : ℝ) < 100 by positivity) (show (0 : ℝ) < 1 by positivity),
    decay_bound he (-10), decay_bound (show 0 < 2 * η b by positivity) (-10),
    edge_budget he hd1 (by linarith), edge_budget he hd2 (by linarith),
    scheduled_void_budget hb] with n hn hr ht hs hH ho hnx hne ht1 ht2 hw hs' hv
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Real.rpow_add hn0, Real.rpow_zero, Real.rpow_one, one_mul] at hr ht hs hH ho hnx hne
  intro p hp
  have hn' : (320 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (n : ℝ) ≤ p := by nlinarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hp' : 0 < p := by exact_mod_cast hp0
  have hx : 1 ≤ (p : ℝ) / n := (one_le_div hn0).mpr hnp
  have hH1 : 1 ≤ H n := Real.one_le_rpow hn1 (by norm_num)
  have hHn : H n < n := by unfold H at hH1 ⊢; nlinarith only [hH1, hH]
  have hm : M n b ≤ p := le_trans (by
    rw [M, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hp
  have hr1 := Real.one_le_rpow hn1 he.le
  have hm1 : 1 ≤ M n b := Real.one_le_rpow hn1 (by linarith)
  have hwave : ((n : ℝ) ^ η b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have heq : Real.exp (-(η b * Real.log n)) = ((n : ℝ) ^ η b)⁻¹ := by
    rw [Real.exp_neg, Real.rpow_def_of_pos hn0, mul_comm]
  have hscale : (M n b * (p / n) / p) ^ 2 = (n : ℝ) ^ (2 * η b) := by
    rw [M, Real.rpow_add hn0, Real.rpow_one, two_mul, Real.rpow_add hn0]
    field_simp
  refine ⟨hm1, hm, hx, hH1, hHn.trans_le hnp, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith), by positivity, by positivity,
    by positivity, by linarith, by linarith, by positivity, by positivity, by positivity,
    by positivity, hy, ?_, ?_, ?_, ?_, hwave, ?_, ?_, ?_, ?_, ?_, hw p hp', hs' p hp',
    ?_, ?_, ?_⟩
  · rw [M, Real.rpow_add hn0, Real.rpow_one]
    linarith only [mul_pos hn0 (show 0 < (n : ℝ) ^ η b by positivity)]
  · field_simp
    linarith
  · field_simp
    linarith
  · have ht0 := miss_bound hwave (R := (n : ℝ) ^ η b) (k := n)
      (by rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hr.le)
    have ht3 : Real.exp (-((n : ℝ) ^ η b)) < (n : ℝ) ^ (-10 : ℝ) :=
      lt_trans (Real.exp_lt_exp.mpr (by linarith)) ht1
    refine le_trans (show _ ≤ 3 * (n : ℝ) ^ (-10 : ℝ) by linarith only [ht0, ht1, ht3]) ?_
    rw [heq, M, Real.rpow_add hn0, Real.rpow_one]
    field_simp
    linarith only [ht]
  · rw [heq, M, Real.rpow_add hn0, Real.rpow_one]
    field_simp
    nlinarith only [hs, hr1]
  · have haux : H n * (202 * H n + 1) ≤ (n : ℝ) / 10 := by
      unfold H at hH1 ⊢
      nlinarith only [hH, hH1]
    have haux' := mul_le_mul_of_nonneg_right haux (show 0 ≤ (p : ℝ) / n by positivity)
    rw [show (n : ℝ) / 10 * (p / n) = p / 10 by field_simp] at haux'
    nlinarith only [haux', mul_le_mul_of_nonneg_left hx (zero_le_one.trans hH1)]
  · field_simp
    norm_num
  · field_simp
    norm_num
  · field_simp
    linarith only [ho, mul_lt_mul_of_pos_right tiny (show 0 < (n : ℝ) ^ η b by positivity)]
  · rw [M, Real.rpow_add hn0, Real.rpow_one]
    field_simp
    norm_num
  · rw [hscale]
    have haux : Real.exp (-((n : ℝ) ^ (2 * η b))) ≤ (n : ℝ) ^ (-10 : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith)).trans ht2.le
    refine (mul_le_mul_of_nonneg_right (show (n : ℝ) ^ Δ b + 1 ≤ 2 * (n : ℝ) ^ Δ b by
      linarith only [Real.one_le_rpow hn1 hD.le]) (by unfold M; positivity)).trans ?_
    rw [M, Real.rpow_add hn0, Real.rpow_one]
    linarith only [hnx, hne, show 0 < (n : ℝ) ^ (-(b / 2)) by positivity, mul_le_mul_of_nonneg_left haux
      (show 0 ≤ (n : ℝ) ^ Δ b * n * (n : ℝ) ^ η b by positivity)]
  · rw [hscale]
    exact hv

/- Regularization samples at rate n^(-α). Its pin budget is n^(1-α/2).
The exponent 3α/4 in the gain rate lies strictly between the cost and
profit constraints. -/
def samples (n : ℕ) (b : ℝ) : ℕ := ⌈2 * (n : ℝ) ^ (α b * r)⌉₊
def gainRate (n : ℕ) (b : ℝ) := (n : ℝ) ^ (3 * α b / 4)
def batch (n : ℕ) (b : ℝ) := (n : ℝ) ^ (1 - α b / 2)
def weight (n z : ℕ) := (n : ℝ) ^ (10 + z + 10)

structure Sampling (n : ℕ) (b : ℝ) : Prop where
  ht : (n : ℝ) ^ (-α b) ≤ 1
  hk : 2 / ((n : ℝ) ^ (-α b)) ^ r ≤ samples n b
  profit : gainRate n b * (n * (n : ℝ) ^ (-α b)) <
    ε * n * (Real.log (1 + (n : ℝ) ^ (-δ b)) / 2)
  cost : n * (J b * Real.log (20 * M n b)) ≤ gainRate n b * batch n b
  degree : 2 * n * ((samples n b * r : ℕ) : ℝ) ≤ ε * n * (n : ℝ) ^ Δ b
  scale : n * Real.log (20 * M n b) < J b * (ε * n * (η b * Real.log n))

set_option maxHeartbeats 1000000 in
lemma sampling {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) :
    ∀ᶠ n : ℕ in atTop, Sampling n b := by
  obtain ⟨ha, hd, he, hg, _, _⟩ := exponents_pos hb
  have hε := ε_pos
  have hj := J_bound hb
  have hj' : 0 < (J b : ℝ) := pos_of_mul_pos_left (by linarith : 0 < J b * (ε * η b))
    (by positivity)
  have hs : α b * r < Δ b := by unfold Δ; linarith [show 0 < (r : ℝ) * α b by unfold r K; positivity]
  have hd' : δ b < α b / 4 := by unfold δ; linarith
  have he' : η b ≤ 1 := by linarith [(cost_slack hb).2.2.2.2.2.1, (cost_slack hb).2.2.2.2.2.2]
  filter_upwards [eventually_ge_atTop 320,
    scale_lt (show (3 * α b / 4 + -α b : ℝ) < -δ b by linarith)
      (show (0 : ℝ) < 4 by positivity) (show (0 : ℝ) < ε by positivity),
    scale_lt (show (α b * r : ℝ) < Δ b by exact hs)
      (show (0 : ℝ) < 6 * (r : ℝ) by unfold r K; positivity) (show (0 : ℝ) < ε by positivity),
    eventual_log_power (show (1 : ℝ) < 3 * α b / 4 + (1 - α b / 2) by linarith)
      (show (0 : ℝ) < 1 / (3 * J b) by positivity)] with n hn hp hk hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Real.rpow_add hn0] at hp hk
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  have hlog := Real.log_pos (show (1 : ℝ) < n by linarith)
  have hlog' : Real.log (20 * M n b) ≤ 3 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by unfold M; positivity), M, Real.log_rpow hn0]
    linarith only [Real.log_le_log (by norm_num) hn20, mul_le_mul_of_nonneg_right he' hlog.le]
  refine ⟨Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hn0.le, neg_mul, Real.rpow_neg hn0.le, div_inv_eq_mul]
    exact Nat.le_ceil _
  · have he0 : 0 < (n : ℝ) ^ (-δ b) := by positivity
    have he1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hd.le)
    have hl : (n : ℝ) ^ (-δ b) / 2 ≤ Real.log (1 + (n : ℝ) ^ (-δ b)) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg he0.le)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    unfold gainRate
    linarith only [mul_lt_mul_of_pos_right hp hn0, mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ε * n by positivity)]
  · rw [Real.rpow_one, Real.rpow_add hn0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc
    unfold gainRate batch
    linarith only [hc, mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (n : ℝ) * J b by positivity)]
  · have hs' : (samples n b : ℝ) ≤ 3 * (n : ℝ) ^ (α b * r) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * (n : ℝ) ^ (α b * r) by positivity)
      unfold samples
      linarith only [h, Real.one_le_rpow hn1 (show 0 ≤ α b * r by positivity)]
    rw [Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_right hk hn0,
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ (n : ℝ) * r by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hlog' hn0.le,
      mul_le_mul_of_nonneg_right hj (mul_pos hn0 hlog).le, mul_pos hn0 hlog]

lemma time_le {n z j : ℕ} (hn : 1 ≤ n) (hj : j ≤ z) :
    (T n j : ℝ) ≤ 2 * (n : ℝ) ^ (10 + z) := by
  rw [T, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.add_le_add_left hj 10)) (by norm_num)

lemma denominator {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) {z : ℕ} (hz : J b ≤ z) :
    ∀ᶠ n : ℕ in atTop, ∀ j < J b, (r : ℝ) * (M n b ^ 2 * (T n j * (40 / weight n z))) ≤
      (n : ℝ) ^ (-δ b) / 3 := by
  have hs : η b < 1 ∧ δ b < 1 := by
    norm_num [η, δ, α, r, K]
    constructor <;> linarith
  filter_upwards [eventually_ge_atTop 1, scale_lt
    (show (1 + η b) + (1 + η b) < -δ b + (10 : ℕ) by push_cast; linarith [hs.1, hs.2])
    (show (0 : ℝ) < 240 * r by unfold r K; positivity) one_pos] with n hn h
  intro j hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := time_le hn (hj.le.trans hz)
  simp only [Real.rpow_add hn0, Real.rpow_natCast, Real.rpow_one, one_mul] at h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by unfold weight; positivity)) (sq_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [weight, pow_add _ (10 + z), M, Real.rpow_add hn0, Real.rpow_one]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  linarith only [h]

def sampleRate (n : ℕ) (b : ℝ) := (n : ℝ) ^ (-(3 * κ b / 4))
def anchorCap (n : ℕ) (b : ℝ) := (n : ℝ) ^ (1 - κ b / 2)

set_option maxHeartbeats 900000 in
lemma anchors_budget {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, sampleRate n b ≤ 1 ∧
      (∀ k : ℕ, (n : ℝ) ^ κ b ≤ k → (1 - sampleRate n b) ^ k ≤ (n : ℝ) ^ (-10 : ℝ)) ∧
      n * (n : ℝ) ^ (-10 : ℝ) + (anchorCap n b)⁻¹ * (n * sampleRate n b) < 1 := by
  have hk := (exponents_pos hb).2.2.2.2.1
  filter_upwards [eventually_ge_atTop 320,
    scale_lt (show (1 + (-10) : ℝ) < 0 by linarith)
      (show (0 : ℝ) < 2 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (1 + -(3 * κ b / 4) : ℝ) < 1 - κ b / 2 by linarith)
      (show (0 : ℝ) < 2 by positivity) (show (0 : ℝ) < 1 by positivity),
    decay_bound (show 0 < κ b / 4 by positivity) (-10)] with n hn h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Real.rpow_add hn0, Real.rpow_zero, Real.rpow_one, one_mul] at h1 h2
  have ht : sampleRate n b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  refine ⟨ht, ?_, ?_⟩
  · intro k h
    refine (miss_bound ht (R := (n : ℝ) ^ (κ b / 4)) ?_).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans h3.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by unfold sampleRate; positivity))
    rw [sampleRate, ← Real.rpow_add hn0, show κ b + -(3 * κ b / 4) = κ b / 4 by ring]
  · have hh : (anchorCap n b)⁻¹ * (n * sampleRate n b) < 1 / 2 := by
      rw [inv_mul_lt_iff₀ (by unfold anchorCap; positivity), anchorCap, sampleRate]
      linarith only [h2]
    linarith only [h1, hh]

structure Multiple (n : ℕ) (b c a : ℝ) : Prop where
  tail : (1 - 1 / 8 : ℝ) ^ T n 0 + 2 * Real.exp (1 - (n : ℝ) ^ η b) ≤
    (n : ℝ) ^ (-c) / 2
  count : 16 * (2 * ((n : ℝ) ^ η b * M n b) / (n : ℝ) ^ a + 1) < M n b * (n : ℝ) ^ (-c)

set_option maxHeartbeats 900000 in
lemma multiple {b c a : ℝ} (he : 0 < η b) (he' : η b < 1)
    (hc : c < 1) (ha : c + η b < a) :
    ∀ᶠ n : ℕ in atTop, Multiple n b c a := by
  filter_upwards [eventually_ge_atTop 320,
    scale_lt (show (-10 : ℝ) < -c by linarith)
      (show (0 : ℝ) < 6 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (η b + (1 + η b) : ℝ) < (1 + η b) + -c + a by linarith)
      (show (0 : ℝ) < 64 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (a : ℝ) < (1 + η b) + -c + a by linarith)
      (show (0 : ℝ) < 32 by positivity) (show (0 : ℝ) < 1 by positivity),
    scale_lt (show (η b : ℝ) < 1 by linarith)
      (show (0 : ℝ) < 8 by positivity) (show (0 : ℝ) < 1 by positivity),
    decay_bound he (-10)] with n hn h1 h2 h3 h4 h5
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Real.rpow_add hn0, Real.rpow_one, one_mul] at h1 h2 h3 h4
  have ht : (n : ℝ) ≤ T n 0 := by
    exact_mod_cast (show n ≤ T n 0 by
      have h := Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 10 + 0 by omega)
      rw [pow_one] at h
      unfold T
      omega)
  constructor
  · have h0 := miss_bound (by norm_num : (1 / 8 : ℝ) ≤ 1)
      (R := (n : ℝ) ^ η b) (k := T n 0) (by linarith only [ht, h4])
    have h6 : Real.exp (-((n : ℝ) ^ η b)) < (n : ℝ) ^ (-10 : ℝ) :=
      lt_trans (Real.exp_lt_exp.mpr (by linarith)) h5
    linarith only [h1, h0, h5, h6]
  · rw [M, Real.rpow_add hn0, Real.rpow_one]
    field_simp
    linarith only [h2, h3]

/-- Each stage pays at most three such fractions of n, for regularization,
amplification and fresh anchors. -/
def unitCost : ℝ := 1 / (100 * ((stages : ℝ) + 1))

lemma unit_pos : 0 < unitCost := by unfold unitCost; positivity

lemma small_cost {i n : ℕ} (hi : i < stages) :
    3 * i * unitCost * n + unitCost * n ≤ (n : ℝ) / 22 := by
  have hh : (i : ℝ) ≤ stages := Nat.cast_le.mpr hi.le
  unfold unitCost
  have h := Nat.cast_nonneg (α := ℝ) n
  have h' := Nat.cast_nonneg (α := ℝ) stages
  rw [← add_mul, ← add_one_mul, show (3 * (i : ℝ) + 1) * (1 / (100 * ((stages : ℝ) + 1))) =
    (3 * (i : ℝ) + 1) / (100 * ((stages : ℝ) + 1)) by ring, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hh h]

lemma prime_size :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → (n : ℝ) ≤ 11 * Real.log p → (n : ℝ) ^ 2 ≤ p := by
  filter_upwards [eventually_ge_atTop 1, eventual_log_power (show (0 : ℝ) < 1 by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 22)] with n hn h
  intro p hp hlog
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_zero, Real.rpow_one] at h
  rw [← Real.log_le_log_iff (by positivity) hp0, Real.log_pow]
  push_cast
  linarith

lemma force_bound :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, x ≤ 2 * n → y ≤ n / 22 →
    x * (2 * Real.exp (1 - (n : ℝ) ^ 2)) < Real.exp (-y) * (1 / 2) := by
  filter_upwards [eventually_ge_atTop 10, decay_bound one_pos (-10),
    scale_lt (by norm_num : (1 : ℝ) + -10 < 0) (by norm_num : (0 : ℝ) < 8) one_pos]
    with n hn h h'
  intro x y hx hy
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.rpow_one] at h
  rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_zero] at h'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
  rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  have he : Real.exp (1 - (n : ℝ) ^ 2) * Real.exp y < (n : ℝ) ^ (-10 : ℝ) := by
    rw [← Real.exp_add]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith)) h
  linarith only [h', mul_lt_mul_of_pos_left he hn0]

/-- Squaring the regularization weight gives a common inverse radius for
all stages. This allows certificates to pass from one stage to the next. -/
def depth (z : ℕ) := (10 + z + 10) * 2

set_option maxHeartbeats 900000 in
lemma displacement {n z i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) {x : ℝ} (hx : x ≤ 2 * n)
    {p : ℕ} (hp : (n : ℝ) ≤ p) :
    x * (radius n (depth z) * (weight n z * p)) ≤ (p : ℝ) / n ∧
    i * (x * (radius n (depth z) * (weight n z * p))) ≤ 40 * ((p : ℝ) / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hw : 2 * (n : ℝ) ^ 3 ≤ weight n z := by
    refine le_trans (show 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 by
      nlinarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (n : ℝ) ^ 3 by positivity)]) ?_
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by omega : 4 ≤ 10 + z + 10)
  have hw0 : 0 < weight n z := by unfold weight; positivity
  rw [radius, depth, pow_mul, ← show weight n z = (n : ℝ) ^ (10 + z + 10) from rfl]
  constructor
  · field_simp
    nlinarith only [hw, mul_le_mul_of_nonneg_right hx hn0.le,
      mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))]
  · field_simp
    linarith only [hw, hw0, mul_le_mul_of_nonneg_right hx
      (show 0 ≤ (i : ℝ) * n by positivity), mul_le_mul_of_nonneg_right hi' (sq_nonneg (n : ℝ))]

set_option maxHeartbeats 900000 in
lemma escape_cost (z : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → (n : ℝ) ≤ 11 * Real.log p →
    ∀ c : ℝ, c ≤ n / 22 → ∀ j ≤ z,
    1 / (p * Real.exp (-c)) + (T n j : ℝ) * c / weight n z ^ 2 + loss < Real.exp (-1200) / 2 := by
  have hy := loss_pos
  filter_upwards [eventually_ge_atTop 100000,
    scale_lt (by norm_num : (0 : ℝ) < 1) one_pos hy] with n hn h
  intro p hp hlog c hc j hj
  have hn' : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_zero, Real.rpow_one, one_mul] at h
  have h1 : 1 / (p * Real.exp (-c)) ≤ loss := by
    rw [← Real.exp_log hp0, ← Real.exp_add, one_div, ← Real.exp_neg, loss]
    have hh := Real.exp_le_exp.mpr (show -(Real.log p + -c) ≤ -1200 + -10 by linarith)
    rw [Real.exp_add (-1200), Real.exp_neg 10] at hh
    refine hh.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      (by linarith [Real.add_one_le_exp 10])
  have h2 : (T n j : ℝ) * c / weight n z ^ 2 ≤ 1 / (n : ℝ) := by
    have hw0 : 0 < weight n z := by unfold weight; positivity
    have hw : (n : ℝ) ^ 2 ≤ weight n z :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by omega : 2 ≤ 10 + z + 10)
    have ht : (T n j : ℝ) ≤ 2 * weight n z :=
      (time_le (by omega) hj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by omega : 10 + z ≤ 10 + z + 10))
        (by norm_num))
    rw [div_le_div_iff₀ (by positivity) hn0]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (T n j : ℝ) * n by positivity),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (n : ℝ)), mul_le_mul_of_nonneg_right hw hw0.le,
      sq_nonneg (weight n z)]
  have h3 := h2.trans_lt ((div_lt_iff₀ hn0).mpr h)
  unfold loss at *
  linarith only [h1, h3, hy]

def limit (n : ℕ) (b : ℝ) := (n : ℝ) ^ (1 - b)
def cut (n : ℕ) (b : ℝ) := ⌊(n : ℝ) ^ (2 * γ b)⌋₊

structure Parameters (n z : ℕ) (b : ℝ) : Prop where
  size : limit n b ≤ batch n b
  size' : batch n b ≤ n
  cut_le : cut n b ≤ n
  H_le : H n ≤ n
  next : 2 * batch n b + anchorCap n b ≤ limit n (κ b / 100)
  fresh : batch n b * Real.log (20 * weight n z) ≤ unitCost * n
  amplify : 2 * batch n b * Real.log (factor n (cut n b) (depth z)) ≤ unitCost * n
  anchor : anchorCap n b * Real.log (20 * (n : ℝ) ^ (depth z + 1)) ≤ unitCost * n
  sample : Sampling n b
  den : ∀ j < J b, (r : ℝ) * (M n b ^ 2 * (T n j * (40 / weight n z))) ≤
      (n : ℝ) ^ (-δ b) / 3
  rate : sampleRate n b ≤ 1
  miss : ∀ k : ℕ, (n : ℝ) ^ κ b ≤ k → (1 - sampleRate n b) ^ k ≤ (n : ℝ) ^ (-10 : ℝ)
  budget : n * (n : ℝ) ^ (-10 : ℝ) + (anchorCap n b)⁻¹ * (n * sampleRate n b) < 1
  large : Multiple n b b (1 / 40)
  small : Multiple n b (γ b) (2 * γ b)
  ready : ∀ p : ℕ, (n : ℝ) ^ 2 ≤ p → Ready n p b

set_option maxHeartbeats 900000 in
lemma parameters (i z : ℕ) (hz : J (β i) ≤ z) :
    ∀ᶠ n : ℕ in atTop, Parameters n z (β i) := by
  generalize h : β i = b at hz ⊢
  have hh := beta_bounds i
  rw [h] at hh
  obtain ⟨hb, hb'⟩ := hh
  obtain ⟨ha, _, he, hg, hk, _⟩ := exponents_pos hb
  have hg' : γ b < b := (cost_slack hb).2.2.2.2.2.1
  have he' : η b < γ b := (cost_slack hb).2.2.2.2.2.2
  have he1 : η b < 1 := by linarith
  filter_upwards [eventually_ge_atTop 1, next_size hb, fresh_cost (half_pos ha) unit_pos
    (10 + z + 10), amplification_cost hb unit_pos (depth z), fresh_cost (half_pos hk) unit_pos
    (depth z + 1), sampling hb hb', denominator hb hb' hz, anchors_budget hb,
    multiple he he1 (by linarith : b < 1) (by linarith : b + η b < 1 / 40),
    multiple he he1 (by linarith : γ b < 1) (by linarith : γ b + η b < 2 * γ b),
    ready hb hb'] with n hn hnxt hf ham hac hs hden hu h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (cut n b : ℝ) ≤ (n : ℝ) ^ (2 * γ b) := Nat.floor_le (by positivity)
  have hlin {a : ℝ} (h : a ≤ 1) : (n : ℝ) ^ a ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn1 h).trans_eq (Real.rpow_one _)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn1 ?_, hlin (by linarith),
    Nat.cast_le.mp (hd.trans (hlin (by linarith))), hlin (by norm_num),
    hnxt, hf, ham _ hd, hac, hs, hden, hu.1, hu.2.1, hu.2.2, h1, h2, h3⟩
  norm_num [α, r, K]
  linarith

structure Conditions (n p z : ℕ) : Prop where
  hn : 2 ≤ n
  hs : stages ≤ n
  hp : 2 < p
  hp' : n < p
  hp2 : (n : ℝ) ^ 2 ≤ p
  force : ∀ x y : ℝ, x ≤ 2 * n → y ≤ n / 22 →
    x * (2 * Real.exp (1 - (n : ℝ) ^ 2)) < Real.exp (-y) * (1 / 2)
  escape : ∀ c : ℝ, c ≤ n / 22 → ∀ j ≤ z,
    1 / (p * Real.exp (-c)) + (T n j : ℝ) * c / weight n z ^ 2 + loss < Real.exp (-1200) / 2

variable {n p z i : ℕ} [Fact p.Prime]

lemma certify {b c a : ℝ} (h : Conditions n p z) (P : Pins p)
    (hc : P.cost ≤ (n : ℝ) / 22) (hs : (P.s.card : ℝ) ≤ 2 * n)
    (hM : 1 ≤ M n b) (hp : M n b ≤ p) (hm : Multiple n b c a)
    (u : ZMod p) (hu : (n : ℝ) ^ (-c) ≤ q P.law (M n b) (T n 0) u) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ (n : ℝ) ^ a ∧ P.cert ((n : ℝ) ^ 2) ((k : ZMod p) * u) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  obtain ⟨k, hk, hk', hh⟩ := small_multiple (odd_zmod h.hp) P.pinned hM hp
    (R := (n : ℝ) ^ η b) (D := (n : ℝ) ^ a) (by positivity) (by positivity)
    (T n 0) u hm.tail hm.count hu
  exact ⟨k, hk, hk', P.force h.hp (h.force _ _ hs hc) _ hh⟩

set_option maxHeartbeats 1800000 in
lemma terminal {b : ℝ} (hb : 0 < b) (hz : J b ≤ z) (h : Conditions n p z)
    (hpar : Parameters n z b) (hi : i < stages)
    (P : Pins p) (hcost : P.cost ≤ (n : ℝ) / 22) (hsize : (P.s.card : ℝ) ≤ 2 * n)
    {A V I D : Finset (ZMod p)} (hA : A.card = n) (hv : (V.card : ℝ) ≤ n)
    (ht : Tracks A V (P.cert (radius n (depth z))) (H n) i)
    (hd : (D.card : ℝ) ≤ ε * n)
    (hreg : ∀ a ∈ V, a ∉ D → RegularAt P.law V (weight n z) (M n b) (T n)
      (J b) r (samples n b) ((n : ℝ) ^ (-δ b)) a)
    (hi' : I ⊆ V) (hI : ((V \ I).card : ℝ) ≤ 3 * (ε * n))
    (hq : ∀ a ∈ I, q P.law (M n b) (T n 0) a < (n : ℝ) ^ (-b) ∧
      ((neighbors V (q P.law (M n b) (T n 0)) ((n : ℝ) ^ (-b)) a).card : ℝ) < (n : ℝ) ^ κ b)
    (hsep : ∀ a ∈ I, ∀ u ∈ I, a ≠ u → q P.law (M n b) (T n 0) (a - u) < (n : ℝ) ^ (-γ b)) :
    ∃ d y, d ≠ 0 ∧ Avoids A d y := by
  have hn := h.hn
  have hn0 : 0 < n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (0 : ℝ) < n := by linarith
  have hnp : (n : ℝ) ≤ p := Nat.cast_le.mpr h.hp'.le
  have hf := hpar.ready p h.hp2
  unfold Ready at hf
  have hw : 1 ≤ weight n z := one_le_pow₀ hn'
  have hM := hf.hm
  have hT (j) : T n j ≤ T n (j + 1) := by
    rw [T_succ]
    exact Nat.le_mul_of_pos_left _ hn0
  have hlog : 0 ≤ Real.log (20 * M n b) := Real.log_nonneg (by linarith)
  have he := (exponents_pos hb).2.2.1
  obtain ⟨j, hj, F, hF, hmiss, hmode, G, W', S', hsym, hcov, hg, hw', hs, hwt, hst, hdec⟩ :=
    terminal_graph (odd_zmod h.hp) P.pinned hi' (T n) (J b) r (samples n b) hw hM
      hf.he hf.he' hI hd hreg hq hsep hpar.den
      (show 0 < (n : ℝ) ^ Δ b by positivity)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2))
        (Nat.cast_nonneg _)).trans hpar.sample.degree) hT
      (mul_pos he (Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)))
      ((mul_le_mul_of_nonneg_right hv hlog).trans_lt hpar.sample.scale)
  have htime : T n j = n ^ (10 + j) * 2 := Nat.mul_comm _ _
  rw [T_succ, Nat.mul_comm n (T n j), htime] at hmode
  rw [htime] at hwt hst hdec
  have hc := h.escape _ hcost j (hj.le.trans hz)
  rw [htime] at hc
  have hds := displacement (z := z) hn (hi.le.trans h.hs) hsize hnp
  exact finish_stage hf h.hp P hA hn0 (div_mul_cancel₀ _ hnR.ne').symm.le
    (show 1 ≤ n ^ (10 + j) * 2 from Nat.succ_le_iff.mpr (by positivity)) (by unfold radius; positivity)
    (by linarith : 0 < weight n z) ht hds.1 hds.2 hc hF
    ((Nat.cast_le.mpr (card_le_card hF)).trans hv) hmiss hmode G W' S' hsym hcov
    hg hw' hs hwt hst hdec

/-- A stage retains representatives, a pin family, and paths tracking each
original point. Both pin count and cost are bounded before regularization. -/
def state (n z : ℕ) (A : Finset (ZMod p)) (i : ℕ) (v : Finset (ZMod p) × Pins p) : Prop :=
  (v.1.card : ℝ) ≤ n ∧ (v.2.s.card : ℝ) ≤ limit n (β i) ∧
  v.2.cost ≤ 3 * i * unitCost * n ∧ Tracks A v.1 (v.2.cert (radius n (depth z))) (H n) i

set_option maxHeartbeats 2400000 in
lemma step (h : Conditions n p z) (hi : i < stages) (hz : J (β i) ≤ z)
    (hpar : Parameters n z (β i)) {A : Finset (ZMod p)} (hA : A.card = n)
    (v : Finset (ZMod p) × Pins p) (hv : state n z A i v)
    (hno : ¬ ∃ d y, d ≠ 0 ∧ Avoids A d y) :
    ∃ v', state n z A (i + 1) v' ∧ (v'.1.card : ℝ) + ε * n ≤ v.1.card := by
  let b := β i
  have hb : 0 < b := (beta_bounds i).1
  obtain ⟨V, P⟩ := v
  change (V.card : ℝ) ≤ n ∧ (P.s.card : ℝ) ≤ limit n b ∧ P.cost ≤ 3 * i * unitCost * n ∧
    Tracks A V (P.cert (radius n (depth z))) (H n) i at hv
  obtain ⟨hV, hP, hc, ht⟩ := hv
  have hn := h.hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : 1 ≤ weight n z := one_le_pow₀ hn1
  have hf := hpar.ready p h.hp2
  unfold Ready at hf
  have hm := hf.hm
  have hjm : 0 ≤ (J b : ℝ) * Real.log (20 * M n b) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  obtain ⟨hfac, hr, hr', hscale, hW⟩ :=
    amplify_scale (by omega : 1 ≤ n) hpar.cut_le (depth z)
  have hc' : 0 < gainRate n b := by unfold gainRate; positivity
  obtain ⟨Q, hQ, hQc, hkeep, D, _, hd, hreg⟩ := P.regularized (odd_zmod h.hp)
    V hw hm (T n) (J b) r (samples n b)
    (by positivity : 0 < (n : ℝ) ^ (-α b)) hpar.sample.ht hpar.sample.hk hf.he hc' hr
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (by positivity)) hc'.le).trans_lt
      hpar.sample.profit)
    ((mul_le_mul_of_nonneg_right hV hjm).trans hpar.sample.cost)
  have htr : Tracks A V (Q.cert (radius n (depth z))) (H n) i := by
    intro x hx
    obtain ⟨y, hy, hv' | ⟨k, hk, hk', hcert⟩⟩ := ht x hx
    · exact ⟨y, hy.mono hkeep, Or.inl hv'⟩
    · exact ⟨y, hy.mono hkeep, Or.inr ⟨k, hk, hk', hkeep _ hcert⟩⟩
  have hcnt : (Q.s.card : ℝ) ≤ 2 * batch n b := by
    linarith only [hQ, hP.trans hpar.size]
  have hcnt' : (Q.s.card : ℝ) ≤ 2 * n := by linarith only [hcnt, hpar.size']
  have hcost := hQc.trans (add_le_add hc hpar.fresh)
  have hcost' := hcost.trans (small_cost hi)
  have ha : 0 < (anchorCap n b)⁻¹ := by unfold anchorCap; positivity
  have hrate : 0 < sampleRate n b := by unfold sampleRate; positivity
  have hbudget := (add_le_add (mul_le_mul_of_nonneg_right hV
      (by positivity : 0 ≤ (n : ℝ) ^ (-10 : ℝ)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hrate.le) ha.le)).trans_lt hpar.budget
  have hw' : 1 ≤ (n : ℝ) ^ (depth z + 1) := one_le_pow₀ hn1
  have hsmall (a : ZMod p) (hqa : (n : ℝ) ^ (-γ b) ≤ q Q.law (M n b) (T n 0) a) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ cut n b ∧ Q.cert ((n : ℝ) ^ 2) ((k : ZMod p) * a) := by
    obtain ⟨k, hk, hk', hq⟩ := certify h Q hcost' hcnt' hm hf.hp hpar.small a hqa
    exact ⟨k, hk, Nat.le_floor hk', hq⟩
  rcases Q.reduce A V i (hpar.cut_le.trans_lt h.hp') hfac hw' hr hr' hscale
    (hpar.H_le.trans hW) htr (q Q.law (M n b) (T n 0)) (q_even _ _ _)
    ((n : ℝ) ^ (-b)) ((n : ℝ) ^ (-γ b)) ((n : ℝ) ^ κ b) (ε * n)
    hrate hpar.rate ha (by positivity) hpar.miss hbudget
    (certify h Q hcost' hcnt' hm hf.hp hpar.large) hsmall with
    ⟨I, hi', hmiss, hq, hsep⟩ | ⟨I, hi', hred, U, hu, htrack⟩
  · exact (hno (terminal hb hz h hpar hi Q hcost' hcnt' hA hV htr hd hreg hi' hmiss hq hsep)).elim
  have hU := (inv_mul_lt_iff₀ (by unfold anchorCap; positivity)).mp hu
  rw [mul_one] at hU
  refine ⟨(I, (Q.amplify (cut n b) (factor n (cut n b) (depth z)) hfac).append U id _
    hw'), ⟨(Nat.cast_le.mpr (card_le_card hi')).trans hV, ?_, ?_, htrack⟩, hred⟩
  · simp only [Pins.append, Pins.amplify, card_disjSum, Nat.cast_add, β]
    exact (add_le_add hcnt hU.le).trans hpar.next
  · dsimp only
    rw [Pins.cost_append, Pins.cost_amplify, Nat.cast_succ]
    have h1 := (mul_le_mul_of_nonneg_right hcnt (Real.log_nonneg hfac)).trans hpar.amplify
    have h2 := (mul_le_mul_of_nonneg_right hU.le
      (Real.log_nonneg (by linarith : 1 ≤ 20 * (n : ℝ) ^ (depth z + 1)))).trans hpar.anchor
    linarith only [hcost, h1, h2]

/-- Choose a uniform bound on the scale indices before fixing n. Each
nonterminal step removes at least εn representatives. -/
lemma finite_avoidance : FiniteAvoidance := by
  let z := (range stages).sup (fun i ↦ J (β i))
  have hz (i) (hi : i < stages) : J (β i) ≤ z := Finset.le_sup (f := fun i ↦ J (β i))
    (mem_range.mpr hi)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range stages, Parameters n z (β i) :=
    (eventually_all_finset _).mpr fun i hi ↦ parameters i z (hz i (mem_range.mp hi))
  unfold FiniteAvoidance
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop stages, prime_size, force_bound,
    escape_cost z, hall] with n hn hs hp2 hforce hesc hpar
  intro p hp hlog A hA
  let _ : Fact p.Prime := ⟨hp⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpn := hp2 p hp.pos hlog
  have hnp : n < p := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Nat.cast_lt.mp (show (n : ℝ) < p by nlinarith)
  have h : Conditions n p z := ⟨hn, hs, by omega, hnp, hpn, hforce, hesc p hp.pos hlog⟩
  have hstart : state n z A 0 (A, Pins.start p) := by
    refine ⟨by simp [hA], ?_, ?_, tracks_start _ _ _⟩
    · simp only [Pins.start, card_empty, Nat.cast_zero, limit]
      positivity
    · simp [Pins.start, Pins.cost]
  obtain ⟨_, _, _, _, hd⟩ := stage_descent
    (fun v : Finset (ZMod p) × Pins p ↦ (v.1.card : ℝ)) (state n z A)
    (fun _ _ ↦ ∃ d y, d ≠ 0 ∧ Avoids A d y) hn0 _ hstart hstart.1
    (fun i hi ↦ step h hi (hz i hi) (hpar i (mem_range.mpr hi)) hA)
    (fun _ ↦ Nat.cast_nonneg _)
  exact hd


end Schedule

end

end OMA.Green32LogRegime

open Filter in
open scoped Pointwise in


theorem Conjectures.BenGreen.LogarithmicDilate : (by
  classical
  exact
    ∀ w : ℕ → ℝ, Asymptotics.IsEquivalent Filter.atTop w (fun p => 10 * Real.log p) → ∀ᶠ p : ℕ in Filter.atTop, p.Prime → 100 < w p ∧ w p < p ∧ ∀ A : Finset (ZMod p), A.card = ⌊w p⌋₊ → ∃ c : (ZMod p)ˣ, ∃ x : ZMod p, ∀ i : ℕ, i < ⌊100*(p : ℝ)/w p⌋₊ → ∀ a ∈ A, x+i ≠ (c : ZMod p)*a) := by
  intro w hw
  have gap := OMA.Green32LogRegime.of_finite_avoidance
    OMA.Green32LogRegime.Schedule.finite_avoidance w hw
  filter_upwards [gap] with p hp
  intro hprime
  obtain ⟨h1,h2,h3⟩ := hp hprime
  refine ⟨h1,h2,?_⟩
  intro A ha
  obtain ⟨c,x,hx⟩ := h3 A ha
  refine ⟨c,x,?_⟩
  intro i hi a hmem heq
  apply hx i hi
  exact Finset.mem_smul_finset.mpr ⟨a,hmem,heq.symm⟩
