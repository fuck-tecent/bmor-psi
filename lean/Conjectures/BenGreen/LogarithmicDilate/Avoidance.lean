import Conjectures.BenGreen.LogarithmicDilate.Characters
-- Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eeefc60e52ede1e3bcc4dcddb76817fb013dc793/proofs/Green32.green_32.variants.log_regime.lean
-- Formal statement and definitions: Copyright 2026 The Formal Conjectures Authors.
-- Split and ported to 4.36.0 for Green 32 (logarithmic variant).
namespace OMA.Green32LogRegime
open Finset Filter Asymptotics
open scoped Pointwise Topology
noncomputable section
section Sampling

variable {α : Type*} [DecidableEq α] {A B : Finset α}

def coin (A : Finset α) (d : α → ℝ) (U : Finset α) : ℝ :=
  (∏ a ∈ U, d a) * ∏ a ∈ A \ U, (1 - d a)

lemma coin_nonneg {d : α → ℝ} (hd : ∀ a ∈ A, 0 ≤ d a ∧ d a ≤ 1)
    {U : Finset α} (hU : U ⊆ A) : 0 ≤ coin A d U :=
  mul_nonneg (prod_nonneg fun a ha ↦ (hd a (hU ha)).1)
    (prod_nonneg fun a ha ↦ sub_nonneg.mpr (hd a (mem_sdiff.mp ha).1).2)

lemma coin_all (d : α → ℝ) (hB : B ⊆ A) :
    ∑ U ∈ A.powerset, (if B ⊆ U then coin A d U else 0) = ∏ a ∈ B, d a := by
  let g := fun a ↦ if a ∈ B then (0 : ℝ) else 1 - d a
  have hprod : ∏ a ∈ A, (d a + g a) = ∏ a ∈ B, d a := by
    rw [← prod_sdiff hB]
    have h₁ : ∏ a ∈ A \ B, (d a + g a) = 1 := prod_eq_one fun a ha ↦ by
      simp [g, (mem_sdiff.mp ha).2]
    rw [h₁, one_mul]
    exact prod_congr rfl fun a ha ↦ by simp [g, ha]
  rw [← hprod, Finset.prod_add]
  apply sum_congr rfl
  intro U _
  by_cases h : B ⊆ U
  · rw [if_pos h, coin]
    congr 1
    exact prod_congr rfl fun a ha ↦ (if_neg (fun hb ↦ (mem_sdiff.mp ha).2 (h hb))).symm
  rw [if_neg h]
  obtain ⟨a, ha, hu⟩ := not_subset.mp h
  rw [prod_eq_zero (mem_sdiff.mpr ⟨hB ha, hu⟩) (by simp [g, ha] : g a = 0), mul_zero]

lemma coin_mass (A : Finset α) (d : α → ℝ) :
    ∑ U ∈ A.powerset, coin A d U = 1 := by
  simpa using coin_all d (empty_subset A)

lemma coin_size (A : Finset α) (d : α → ℝ) :
    ∑ U ∈ A.powerset, coin A d U * U.card = ∑ a ∈ A, d a := by
  calc
    _ = ∑ U ∈ A.powerset, ∑ a ∈ A, if {a} ⊆ U then coin A d U else 0 := by
      apply sum_congr rfl
      intro U hu
      have he : A.filter (fun a ↦ ({a} : Finset α) ⊆ U) = U := by
        ext a
        simp only [mem_filter, singleton_subset_iff]
        exact ⟨fun h ↦ h.2, fun ha ↦ ⟨mem_powerset.mp hu ha, ha⟩⟩
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a ha ↦ by rw [coin_all d (singleton_subset_iff.mpr ha), prod_singleton]

/-- Centered, normalized indicator for sampling all members of a witness. -/
def fluct (t : ℝ) (B U : Finset α) : ℝ :=
  (if B ⊆ U then 1 / t ^ B.card else 0) - 1

lemma fluct_cov {t : ℝ} (ht : 0 < t) {C : Finset α} (hB : B ⊆ A) (hC : C ⊆ A) :
    ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * (fluct t B U * fluct t C U) =
      t ^ (B ∪ C).card / (t ^ B.card * t ^ C.card) - 1 := by
  let w := coin A (fun _ ↦ t)
  have he (D : Finset α) (hD : D ⊆ A) :
      ∑ U ∈ A.powerset, (if D ⊆ U then w U else 0) = t ^ D.card := by
    simpa [w] using coin_all (fun _ ↦ t) hD
  have hx (U : Finset α) : w U * (fluct t B U * fluct t C U) =
      (if B ∪ C ⊆ U then w U else 0) / (t ^ B.card * t ^ C.card) -
      (if B ⊆ U then w U else 0) / t ^ B.card -
      (if C ⊆ U then w U else 0) / t ^ C.card + w U := by
    simp only [fluct, union_subset_iff]
    by_cases hb : B ⊆ U <;> by_cases hc : C ⊆ U <;> simp [hb, hc] <;> ring
  change ∑ U ∈ A.powerset, w U * (fluct t B U * fluct t C U) = _
  simp_rw [hx, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [he _ (union_subset hB hC), he _ hB, he _ hC, div_self (by positivity),
    div_self (by positivity), show ∑ U ∈ A.powerset, w U = 1 from coin_mass _ _]
  ring

lemma fluct_orthogonal {t : ℝ} (ht : 0 < t) {C : Finset α} (hB : B ⊆ A) (hC : C ⊆ A)
    (h : Disjoint B C) :
    ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * (fluct t B U * fluct t C U) = 0 := by
  rw [fluct_cov ht hB hC, card_union_of_disjoint h, pow_add, div_self (by positivity), sub_self]

lemma fluct_variance {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hB : B ⊆ A) {r : ℕ} (hr : B.card ≤ r) :
    ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * (fluct t B U * fluct t B U) ≤ 1 / t ^ r := by
  rw [fluct_cov ht hB hB, union_idempotent, div_mul_eq_div_div, div_self (by positivity)]
  exact (sub_le_self _ one_pos.le).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one ht.le ht' hr))


/-- Greedily choose disjoint witnesses. The function X is the sum of their
centered indicators. The last invariant permits the next disjoint choice. -/
lemma pack_fluct {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (H : Finset α → Prop)
    (r k : ℕ) (hbad : ∀ N ⊆ A, N.card ≤ k * r →
      ∃ B ⊆ A, B.card ≤ r ∧ Disjoint B N ∧ H B) :
    ∃ N ⊆ A, N.card ≤ k * r ∧ ∃ X : Finset α → ℝ,
      (∀ U ⊆ A, (∀ B ⊆ U, ¬ H B) → X U = -(k : ℝ)) ∧
      (∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * (X U * X U)) ≤ k * (1 / t ^ r) ∧
      ∀ C ⊆ A, Disjoint C N →
        ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * (X U * fluct t C U) = 0 := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp, fun _ ↦ 0, by simp⟩
  | succ k ih =>
    obtain ⟨N, hN, hn, X, hX, hv, hc⟩ := ih fun D hD hd ↦
      hbad D hD (hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    obtain ⟨B, hB, hb, hd, hh⟩ := hbad N hN (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    refine ⟨N ∪ B, union_subset hN hB,
      (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega), fun U ↦ X U + fluct t B U,
      ?_, ?_, ?_⟩
    · intro U hU hu
      change X U + fluct t B U = _
      rw [hX U hU hu, fluct, if_neg (fun h ↦ hu B h hh), Nat.cast_succ]
      ring
    · have he (x y z : ℝ) : x * ((y + z) * (y + z)) =
          x * (y * y) + 2 * (x * (y * z)) + x * (z * z) := by ring
      simp_rw [he, sum_add_distrib, ← mul_sum, hc B hB hd, Nat.cast_succ]
      linarith [fluct_variance ht ht' hB hb]
    · intro C hC hdis
      obtain ⟨hcN, hcB⟩ := disjoint_union_right.mp hdis
      simp only [add_mul, mul_add, sum_add_distrib]
      rw [hc C hC hcN, fluct_orthogonal ht hB hC hcB.symm, add_zero]

set_option maxHeartbeats 900000 in
lemma witness_hit {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (H : Finset α → Prop)
    (r k : ℕ) (hk : 2 / t ^ r ≤ k) (hbad : ∀ N ⊆ A, N.card ≤ k * r →
      ∃ B ⊆ A, B.card ≤ r ∧ Disjoint B N ∧ H B)
    (F : Finset α → ℝ) (hf : ∀ U ⊆ A, 0 ≤ F U)
    {g : ℝ} (hg : 0 ≤ g) (hhit : ∀ U ⊆ A, ∀ B ⊆ U, H B → g ≤ F U) :
    g / 2 ≤ ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * F U := by
  classical
  obtain ⟨_, _, _, X, hX, hv, _⟩ := pack_fluct ht ht' H r k hbad
  let w := coin A (fun _ ↦ t)
  have hk' : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have h (U : Finset α) (hU : U ∈ A.powerset) :
      w U * ((k : ℝ) ^ 2 * g) ≤
      (k : ℝ) ^ 2 * (w U * F U) + g * (w U * (X U * X U)) := by
    have hs := mem_powerset.mp hU
    have hw : 0 ≤ w U := coin_nonneg (fun _ _ ↦ ⟨ht.le, ht'⟩) hs
    by_cases hx : ∃ B ⊆ U, H B
    · obtain ⟨B, hb, hh⟩ := hx
      linarith [mul_le_mul_of_nonneg_left (hhit U hs B hb hh) (mul_nonneg (sq_nonneg (k : ℝ)) hw),
        mul_nonneg hg (mul_nonneg hw (sq_nonneg (X U)))]
    · push Not at hx
      rw [hX U hs hx]
      linarith [mul_nonneg (sq_nonneg (k : ℝ)) (mul_nonneg hw (hf U hs))]
  have hs := sum_le_sum h
  rw [← sum_mul, show ∑ U ∈ A.powerset, w U = 1 from coin_mass _ _, one_mul,
    sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hc : 2 * (1 / t ^ r) ≤ k := by rwa [← mul_div_assoc, mul_one]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk')
  dsimp [w] at hs
  linarith [mul_le_mul_of_nonneg_left hv hg,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hg hk'.le)]


set_option maxHeartbeats 900000 in
lemma profitable_subset {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (F : α → Finset α → ℝ) (hF : ∀ a ∈ A, ∀ U ⊆ A, 0 ≤ F a U)
    {D : Finset α} (hD : D ⊆ A) {c g : ℝ}
    (hgain : ∀ a ∈ D, g ≤ ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * F a U) :
    ∃ U ⊆ A, D.card * g - c * (A.card * t) ≤ (∑ a ∈ A, F a U) - c * U.card := by
  let w := coin A (fun _ ↦ t)
  have hw (U : Finset α) (hu : U ∈ A.powerset) : 0 ≤ w U :=
    coin_nonneg (fun _ _ ↦ ⟨ht.le, ht'⟩) (mem_powerset.mp hu)
  have hs : D.card * g ≤ ∑ U ∈ A.powerset, w U * (∑ a ∈ A, F a U) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := D)]
    refine (sum_le_sum hgain).trans (sum_le_sum_of_subset_of_nonneg hD ?_)
    exact fun a ha _ ↦ sum_nonneg fun U hu ↦ mul_nonneg (hw U hu) (hF a ha U (mem_powerset.mp hu))
  have hm : ∑ U ∈ A.powerset, w U * U.card = A.card * t := by
    simpa [w] using coin_size A (fun _ ↦ t)
  by_contra! h
  have hlt : (∑ U ∈ A.powerset, w U * (∑ a ∈ A, F a U)) -
      c * (∑ U ∈ A.powerset, w U * U.card) <
      (∑ U ∈ A.powerset, w U) * (D.card * g - c * (A.card * t)) := by
    rw [mul_sum, ← sum_sub_distrib, sum_mul]
    have hex : ∃ U ∈ A.powerset, 0 < w U := by
      by_contra! hn
      have hn' := sum_nonpos hn
      rw [show ∑ U ∈ A.powerset, w U = 1 from coin_mass _ _] at hn'
      exact one_pos.not_ge hn'
    obtain ⟨U, hu, hp⟩ := hex
    apply sum_lt_sum
    · intro V hv
      linarith [mul_le_mul_of_nonneg_left (h V (mem_powerset.mp hv)).le (hw V hv)]
    · exact ⟨U, hu, by linarith [mul_lt_mul_of_pos_left (h U (mem_powerset.mp hu)) hp]⟩
  rw [hm, show ∑ U ∈ A.powerset, w U = 1 from coin_mass _ _, one_mul] at hlt
  linarith

end Sampling

section Regularization

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def augment (w : ZMod p → ℝ) (m : ℝ) (U : Finset (ZMod p)) : ZMod p → ℝ :=
  fun x ↦ w x * bundle U m x

lemma augment_mono (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (m M : ℝ) (T : ℕ) (a : ZMod p) {B U : Finset (ZMod p)} (h : B ⊆ U) :
    q (augment w m B) M T a ≤ q (augment w m U) M T a := by
  have hb := hw.mul (pinned_bundle B m)
  have hv := pinned_bundle (U \ B) m
  have he : augment w m U = fun x ↦ w x * bundle B m x * bundle (U \ B) m x := by
    ext x
    simp only [augment, bundle, mul_assoc, mul_comm (∏ b ∈ B, pin (freq b) (m ^ 2) x)
      (∏ b ∈ U \ B, pin (freq b) (m ^ 2) x), prod_sdiff h]
  rw [he]
  exact q_pin ho hb.even hv.even hb.pos hv.pos hb.test hb.mirror hv.test _ _ _

def gain (w : ZMod p → ℝ) (m M : ℝ) (T : ℕ → ℕ) (J : ℕ)
    (a : ZMod p) (U : Finset (ZMod p)) :=
  ∑ j ∈ range J, (Real.log (q (augment w m U) M (T j) a) - Real.log (q w M (T j) a))

def RegularAt (w : ZMod p → ℝ) (A : Finset (ZMod p)) (m M : ℝ) (T : ℕ → ℕ)
    (J r k : ℕ) (e : ℝ) (a : ZMod p) : Prop :=
  ∃ N ⊆ A, N.card ≤ k * r ∧ ∀ B ⊆ A, B.card ≤ r → Disjoint B N →
    ∀ j < J, q (augment w m B) M (T j) a ≤ (1 + e) * q w M (T j) a

lemma q_gt_zero (hw : Pinned (ZMod p) w) {M : ℝ} (hM : 1 ≤ M) (T : ℕ) (a : ZMod p) :
    0 < q w M T a := by
  have : 0 < M := by linarith
  exact lt_of_lt_of_le (by positivity) (q_bounds hw hM T a).1

lemma gain_term (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (m : ℝ) {M : ℝ} (hM : 1 ≤ M) (T : ℕ) (a : ZMod p) (U : Finset (ZMod p)) :
    0 ≤ Real.log (q (augment w m U) M T a) - Real.log (q w M T a) := by
  have hv := pinned_bundle U m
  exact sub_nonneg.mpr (Real.log_le_log (q_gt_zero hw hM T a)
    (q_pin ho hw.even hv.even hw.pos hv.pos hw.test hw.mirror hv.test _ _ _))

set_option maxHeartbeats 900000 in
lemma irregular_gain (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (A : Finset (ZMod p)) (m : ℝ) {M : ℝ} (hM : 1 ≤ M)
    (T : ℕ → ℕ) (J r k : ℕ) {t e : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : 2 / t ^ r ≤ k) (he : 0 ≤ e) (a : ZMod p)
    (ha : ¬ RegularAt w A m M T J r k e a) :
    Real.log (1 + e) / 2 ≤
      ∑ U ∈ A.powerset, coin A (fun _ ↦ t) U * gain w m M T J a U := by
  let H := fun B ↦ ∃ j < J, (1 + e) * q w M (T j) a < q (augment w m B) M (T j) a
  have hb : ∀ N ⊆ A, N.card ≤ k * r → ∃ B ⊆ A, B.card ≤ r ∧ Disjoint B N ∧ H B := by
    unfold RegularAt at ha
    push Not at ha
    exact ha
  refine witness_hit ht ht' H r k hk hb _ (fun U _ ↦
    sum_nonneg fun j _ ↦ gain_term ho hw m hM (T j) a U) (Real.log_nonneg (by linarith)) ?_
  intro U _ B hB hh
  obtain ⟨j, hj, hx⟩ := hh
  refine le_trans ?_ (single_le_sum (f := fun i ↦ Real.log (q (augment w m U) M (T i) a) -
    Real.log (q w M (T i) a)) (fun i _ ↦ gain_term ho hw m hM (T i) a U) (mem_range.mpr hj))
  have hq := q_gt_zero hw hM (T j) a
  rw [le_sub_iff_add_le, ← Real.log_mul (by positivity) hq.ne']
  exact Real.log_le_log (by positivity) (hx.le.trans (augment_mono ho hw m M (T j) a hB))

inductive Added (A : Finset (ZMod p)) (m : ℝ) (w : ZMod p → ℝ) : ℕ → (ZMod p → ℝ) → Prop
  | start : Added A m w 0 w
  | more {l : ℕ} {v : ZMod p → ℝ} {U : Finset (ZMod p)} (h : Added A m w l v) (hu : U ⊆ A) :
      Added A m w (l + U.card) (augment v m U)

lemma Added.pinned {A : Finset (ZMod p)} {m : ℝ} {l : ℕ} {v : ZMod p → ℝ}
    (h : Added A m w l v) (hw : Pinned (ZMod p) w) : Pinned (ZMod p) v := by
  induction h with
  | start => exact hw
  | more _ _ ih => exact ih.mul (pinned_bundle _ _)

def energy (A : Finset (ZMod p)) (M : ℝ) (T : ℕ → ℕ) (J : ℕ) (w : ZMod p → ℝ) :=
  ∑ a ∈ A, ∑ j ∈ range J, Real.log (q w M (T j) a)

lemma energy_range (hw : Pinned (ZMod p) w) (A : Finset (ZMod p)) {M : ℝ} (hM : 1 ≤ M)
    (T : ℕ → ℕ) (J : ℕ) :
    -(A.card * (J * Real.log (20 * M))) ≤ energy A M T J w ∧ energy A M T J w ≤ 0 := by
  have hm : 0 < M := by linarith
  constructor
  · have hx : ∑ _a ∈ A, ∑ _j ∈ range J, -Real.log (20 * M) ≤ energy A M T J w := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro j _
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) (q_bounds hw hM (T j) a).1
    simpa [nsmul_eq_mul] using hx
  · exact sum_nonpos fun a _ ↦ sum_nonpos fun j _ ↦
      Real.log_nonpos (q_gt_zero hw hM _ _).le (q_bounds hw hM (T j) a).2

/-- Penalizing the number of sampled pins lets us pick a deterministic round
by averaging. We never need to construct a product space of whole runs. -/
lemma regularize (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (A : Finset (ZMod p)) (m : ℝ) {M : ℝ} (hM : 1 ≤ M)
    (T : ℕ → ℕ) (J r k : ℕ) {t e c E L : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : 2 / t ^ r ≤ k) (he : 0 ≤ e) (hc : 0 < c)
    (hprofit : c * (A.card * t) < E * (Real.log (1 + e) / 2))
    (hcost : A.card * (J * Real.log (20 * M)) ≤ c * L) :
    ∃ l : ℕ, (l : ℝ) ≤ L ∧ ∃ v, Added A m w l v ∧
      ∃ D ⊆ A, (D.card : ℝ) ≤ E ∧ ∀ a ∈ A, a ∉ D → RegularAt v A m M T J r k e a := by
  classical
  let P := energy A M T J
  let g := E * (Real.log (1 + e) / 2) - c * (A.card * t)
  have hg : 0 < g := sub_pos.mpr hprofit
  by_contra h
  have steps (i : ℕ) : ∃ l : ℕ, ∃ v, Added A m w l v ∧
      P w + i * g + c * l ≤ P v := by
    induction i with
    | zero => exact ⟨0, w, Added.start, by simp⟩
    | succ i ih =>
      obtain ⟨l, v, hv, hi⟩ := ih
      have hv' := hv.pinned hw
      have hl : (l : ℝ) ≤ L := by
        apply le_of_mul_le_mul_left _ hc
        have hp : P v ≤ 0 := (energy_range hv' A hM T J).2
        have hp' : -(A.card * (J * Real.log (20 * M))) ≤ P w := (energy_range hw A hM T J).1
        linarith [mul_nonneg (Nat.cast_nonneg i) hg.le]
      let D := A.filter fun a ↦ ¬ RegularAt v A m M T J r k e a
      have hD : E < D.card := by
        by_contra! hsmall
        exact h ⟨l, hl, v, hv, D, filter_subset _ _, hsmall, fun a ha hd ↦
          Classical.byContradiction fun hn ↦ hd (mem_filter.mpr ⟨ha, hn⟩)⟩
      obtain ⟨U, hu, hstep⟩ := profitable_subset (c := c) ht ht' (gain v m M T J)
        (fun a _ U _ ↦ sum_nonneg fun j _ ↦ gain_term ho hv' m hM (T j) a U)
        (show D ⊆ A from filter_subset _ _) (fun a ha ↦
          irregular_gain ho hv' A m hM T J r k ht ht' hk he a (mem_filter.mp ha).2)
      have hp : (∑ a ∈ A, gain v m M T J a U) = P (augment v m U) - P v := by
        simp only [gain, P, energy, sum_sub_distrib]
      rw [hp] at hstep
      refine ⟨l + U.card, _, hv.more hu, ?_⟩
      push_cast
      have hge := mul_le_mul_of_nonneg_right hD.le
        (show 0 ≤ Real.log (1 + e) / 2 from div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
      dsimp [g] at hi ⊢
      linarith
  obtain ⟨i, hi⟩ := exists_nat_gt (-P w / g)
  obtain ⟨l, v, hv, hstep⟩ := steps i
  have hp : P v ≤ 0 := (energy_range (hv.pinned hw) A hM T J).2
  linarith [(div_lt_iff₀ hg).mp hi, mul_nonneg hc.le (Nat.cast_nonneg l)]

end Regularization

section JointSpectrum

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

lemma joint_spectrum (hw : Pinned (ZMod p) w) (M : ℝ) (T : ℕ) (S : Finset (ZMod p)) :
    joint w M T S = ∑ v : ZMod p, coeff (bundle S M) v * phi w v ^ T := by
  have he (d : Fin T → ZMod p) : bundle S M (total T d) =
      ∑ v : ZMod p, coeff (bundle S M) v * C ((freq v).compAddMonoidHom (total T)) d :=
    (cosine_inversion (pinned_bundle S M).even (total T d)).symm
  unfold joint phi
  simp_rw [he, ← copies_transform hw.even _ T]
  unfold mean
  simp only [mul_sum, sum_div, ← mul_div_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun h _ ↦ sum_congr rfl fun d _ ↦ by ring

lemma joint_insert_spectrum (hw : Pinned (ZMod p) w) (M : ℝ) (T : ℕ) (S : Finset (ZMod p))
    (a : ZMod p) (ha : a ∉ S) :
    joint w M T (insert a S) =
    ∑ h : ZMod p, ∑ v : ZMod p,
      coeff (kernel M) h * coeff (bundle S M) v * phi w (h * a + v) ^ T := by
  have he : bundle (insert a S) M = fun x ↦ pin (freq a) (M ^ 2) x * bundle S M x := by
    ext x
    exact prod_insert ha
  rw [joint_spectrum hw, he]
  simp_rw [coeff_pin, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (h * a))
  intro v
  simp

lemma phi_neg (w : ZMod p → ℝ) (a : ZMod p) : phi w (-a) = phi w a := by
  simp only [phi, mean, C, freq, AddChar.mulShift_apply, neg_mul, AddChar.map_neg_eq_conj,
    Complex.conj_re]

/-- The second index is the sum of all Fourier frequencies of S.
This form avoids an enumeration of S and is stable under convolution. -/
lemma joint_replica (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (M : ℝ) (T : ℕ) (S : Finset (ZMod p)) (a : ZMod p) (ha : a ∉ S)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : joint w M (T * 2) (insert a S) ≤
      (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) S) :
    (∑ h : ZMod p, ∑ v : ZMod p, coeff (kernel M) h * coeff (bundle S M) v *
      |phi w (h * a + v) ^ (T * 2) - phi w (h * a) ^ (T * 2) * phi w v ^ (T * 2)|) ≤
      4 * Real.sqrt e * (q w M (T * 2) a * joint w M (T * 2) S) := by
  let W := fun i : ZMod p × ZMod p ↦ coeff (kernel M) i.1 * coeff (bundle S M) i.2
  let X := fun i : ZMod p × ZMod p ↦ phi w (i.1 * a + i.2) ^ T
  let Y := fun i : ZMod p × ZMod p ↦ phi w (i.1 * a) ^ T * phi w i.2 ^ T
  have hW (i) : 0 ≤ W i := mul_nonneg (kernel_coeff_nonneg _ _)
    (coeff_nonneg (pinned_bundle S M).test _)
  have hY (i) : 0 ≤ Y i := mul_nonneg (pow_nonneg (phi_mem hw _).1 _)
    (pow_nonneg (phi_mem hw _).1 _)
  have hx : (∑ i, W i * X i ^ 2) = joint w M (T * 2) (insert a S) := by
    simp only [Fintype.sum_prod_type, joint_insert_spectrum hw M (T * 2) S a ha, W, X, pow_mul]
  have hy : (∑ i, W i * Y i ^ 2) = q w M (T * 2) a * joint w M (T * 2) S := by
    rw [q_spectrum hw.even, joint_spectrum hw, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro h _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    simp only [W, Y, phi, pow_mul]
    ring
  let σ := Equiv.prodCongr (Equiv.refl (ZMod p)) (Equiv.neg (ZMod p))
  have hmix := mixed_of_symmetry W X Y σ hW hY
    (by intro i; simp [σ, W, coeff_neg])
    (by intro i; simp [σ, Y, phi_neg])
    (by intro i; simpa [X, Y, σ, sub_eq_add_neg] using phi_pair ho hw T (i.1 * a) i.2)
  have h := replica_bound W X Y hW he he' hmix (by rw [hx, hy, ← mul_assoc]; exact hd)
  rw [hy, Fintype.sum_prod_type] at h
  simpa only [W, X, Y, mul_pow, pow_mul] using h

end JointSpectrum

section CertificateTransport

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {b : ι → ZMod p} {m : ι → ℝ} {R : ℝ} {u : ZMod p}

/-- Rescale the square roots of all old weights before attaching anchors.
Taking h = 1 transports an existing certificate through the same change. -/
lemma Cert.transport {L h : ℕ} (hu : Cert s b m R ((h : ZMod p) * u))
    (hL : (L : ZMod p) ≠ 0) (hd : h ∣ L) (hm : ∀ i ∈ s, 0 ≤ m i)
    {F R' : ℝ} (hscale : L * R ≤ R' * F) :
    Cert s (fun i ↦ b i / (L : ZMod p)) (fun i ↦ F * m i) R' u := by
  obtain ⟨c, hc, he⟩ := hu
  let j := L / h
  have hj : j * h = L := Nat.div_mul_cancel hd
  have hj' : (j : ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L h
  refine ⟨fun i ↦ (j : ℤ) * c i, ?_, ?_⟩
  · intro i hi
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (L : ℝ) * |(c i : ℝ)| := mul_le_mul_of_nonneg_right hj' (abs_nonneg _)
      _ ≤ L * (R * m i) := mul_le_mul_of_nonneg_left (hc i hi) (Nat.cast_nonneg _)
      _ ≤ R' * (F * m i) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hscale (hm i hi)
  · simp only [Int.cast_mul, Int.cast_natCast, ← mul_div_assoc, mul_assoc, ← sum_div,
      ← mul_sum, he]
    rw [← mul_assoc, ← Nat.cast_mul, hj, mul_div_cancel_left₀ _ hL]

lemma Cert.factorial {d h : ℕ} (hu : Cert s b m R ((h : ZMod p) * u))
    (hh : 1 ≤ h) (hd : h ≤ d) (hp : d < p) (hm : ∀ i ∈ s, 0 ≤ m i)
    {F R' : ℝ} (hscale : d.factorial * R ≤ R' * F) :
    Cert s (fun i ↦ b i / (d.factorial : ZMod p)) (fun i ↦ F * m i) R' u :=
  hu.transport ((IsUnit.natCast_factorial_iff_of_charP p).mpr hp).ne_zero
    (Nat.dvd_factorial hh hd) hm hscale

lemma Cert.preserve {L : ℕ} (hu : Cert s b m R u) (hL : (L : ZMod p) ≠ 0)
    (hm : ∀ i ∈ s, 0 ≤ m i) {F R' : ℝ} (hscale : L * R ≤ R' * F) :
    Cert s (fun i ↦ b i / (L : ZMod p)) (fun i ↦ F * m i) R' u :=
  Cert.transport (h := 1) (by simpa using hu) hL (one_dvd _) hm hscale

end CertificateTransport

section ScaleSelection

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

set_option maxHeartbeats 900000 in
lemma choose_scale (hw : Pinned (ZMod p) w) (A : Finset (ZMod p))
    {M : ℝ} (hM : 1 ≤ M) (T : ℕ → ℕ) (hT : ∀ j, T j ≤ T (j + 1)) (J : ℕ)
    {E d : ℝ} (hd : 0 < d) (hbudget : A.card * Real.log (20 * M) < J * (E * d)) :
    ∃ j < J, ∃ D ⊆ A, (D.card : ℝ) ≤ E ∧
      ∀ a ∈ A, a ∉ D → Real.exp (-d) * q w M (T j) a ≤ q w M (T (j + 1)) a := by
  let f := fun (a : ZMod p) j ↦ Real.log (q w M (T j) a)
  have h (a : ZMod p) : ∑ j ∈ range J, (f a j - f a (j + 1)) ≤ Real.log (20 * M) := by
    have hs := sum_range_sub (f a) J
    have hm : 0 < M := by linarith
    have h₁ : f a 0 ≤ 0 := Real.log_nonpos (q_gt_zero hw hM _ _).le (q_bounds hw hM _ _).2
    have h₂ : -Real.log (20 * M) ≤ f a J := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) (q_bounds hw hM _ _).1
    rw [sum_sub_distrib] at hs ⊢
    linarith
  have ht := sum_le_sum (s := A) fun a _ ↦ h a
  rw [sum_const, nsmul_eq_mul, sum_comm] at ht
  have hc : (∑ j ∈ range J, ∑ a ∈ A, (f a j - f a (j + 1))) <
      ∑ _j ∈ range J, E * d := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact ht.trans_lt hbudget
  obtain ⟨j, hj, hj'⟩ := exists_lt_of_sum_lt hc
  let D := A.filter fun a ↦ d < f a j - f a (j + 1)
  have hsub : D ⊆ A := filter_subset _ _
  refine ⟨j, mem_range.mp hj, D, hsub, ?_, ?_⟩
  · have hx : ∑ _a ∈ D, d ≤ ∑ a ∈ A, (f a j - f a (j + 1)) := by
      refine (sum_le_sum (s := D) (g := fun a ↦ f a j - f a (j + 1))
        (fun a ha ↦ (mem_filter.mp ha).2.le)).trans ?_
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro a _ _
      exact sub_nonneg.mpr (Real.log_le_log (q_gt_zero hw hM _ _)
        (q_time hw.even hw.test hw.pos M (hT j) a))
    rw [sum_const, nsmul_eq_mul] at hx
    exact (le_of_mul_le_mul_right (hx.trans hj'.le) hd)
  intro a ha hn
  have hh : f a j - f a (j + 1) ≤ d := le_of_not_gt fun h' ↦ hn (mem_filter.mpr ⟨ha, h'⟩)
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (q_gt_zero hw hM _ _))
    (q_gt_zero hw hM _ _), Real.log_mul (Real.exp_pos _).ne' (q_gt_zero hw hM _ _).ne',
    Real.log_exp]
  dsimp [f] at hh
  linarith

end ScaleSelection

/- Part 7. Finite graph selections for the reduction steps. -/

section Selections

variable {α : Type*} [DecidableEq α] {A B : Finset α}

lemma coin_none (d : α → ℝ) (hB : B ⊆ A) :
    ∑ U ∈ A.powerset, (if Disjoint B U then coin A d U else 0) =
      ∏ a ∈ B, (1 - d a) := by
  let f := fun a ↦ if a ∈ B then (0 : ℝ) else d a
  have hprod : ∏ a ∈ A, (f a + (1 - d a)) = ∏ a ∈ B, (1 - d a) := by
    rw [← prod_sdiff hB]
    have h₁ : ∏ a ∈ A \ B, (f a + (1 - d a)) = 1 := prod_eq_one fun a ha ↦ by
      simp [f, (mem_sdiff.mp ha).2]
    rw [h₁, one_mul]
    exact prod_congr rfl fun a ha ↦ by simp [f, ha]
  rw [← hprod, Finset.prod_add]
  apply sum_congr rfl
  intro U _
  by_cases h : Disjoint B U
  · rw [if_pos h, coin]
    congr 1
    exact prod_congr rfl fun a ha ↦ (if_neg (fun hb ↦ disjoint_left.mp h hb ha)).symm
  rw [if_neg h]
  obtain ⟨a, ha, hu⟩ := not_disjoint_iff.mp h
  rw [prod_eq_zero hu (by simp [f, ha] : f a = 0), zero_mul]

/-- A small set of anchors simultaneously hitting all specified neighborhoods. -/
lemma anchors (H : Finset α) (hH : H ⊆ A) (N : α → Finset α)
    (hN : ∀ a ∈ H, N a ⊆ A) {t c z : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hc : 0 < c) (hz : ∀ a ∈ H, (1 - t) ^ (N a).card ≤ z)
    (hbudget : H.card * z + c * (A.card * t) < 1) :
    ∃ U ⊆ A, c * U.card < 1 ∧ ∀ a ∈ H, ∃ b ∈ U, b ∈ N a := by
  let F := fun a (U : Finset α) ↦ if a ∈ H ∧ ¬ Disjoint (N a) U then (1 : ℝ) else 0
  have hF (a : α) (_ : a ∈ A) (U : Finset α) (_ : U ⊆ A) : 0 ≤ F a U := by
    simp only [F]
    split <;> norm_num
  let w := coin A (fun _ ↦ t)
  have hgain (a : α) (ha : a ∈ H) :
      1 - z ≤ ∑ U ∈ A.powerset, w U * F a U := by
    have he (U : Finset α) : w U * F a U =
        w U - (if Disjoint (N a) U then w U else 0) := by
      by_cases h : Disjoint (N a) U <;> simp [F, ha, h]
    simp_rw [he, sum_sub_distrib]
    dsimp [w]
    rw [coin_mass, coin_none _ (hN a ha), prod_const]
    exact sub_le_sub_left (hz a ha) 1
  obtain ⟨U, hu, hu'⟩ := profitable_subset (c := c) ht ht' F hF hH hgain
  let S := H.filter fun a ↦ ¬ Disjoint (N a) U
  have he : (∑ a ∈ A, F a U) = S.card := by
    have hf : A.filter (fun a ↦ a ∈ H ∧ ¬ Disjoint (N a) U) = S := by
      ext a
      simp only [S, mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hH h.1, h⟩⟩
    simp only [F, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one]
  rw [he] at hu'
  have hs : S ⊆ H := filter_subset _ _
  have hle : (S.card : ℝ) ≤ H.card := by exact_mod_cast card_le_card hs
  refine ⟨U, hu, by linarith, ?_⟩
  have hlt : (H.card : ℝ) < S.card + 1 := by linarith [mul_nonneg hc.le (Nat.cast_nonneg U.card)]
  have hlt' : H.card < S.card + 1 := by exact_mod_cast hlt
  have heq := eq_of_subset_of_card_le hs (by omega)
  intro a ha
  have hm : a ∈ S := by rwa [heq]
  obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.mp (mem_filter.mp hm).2
  exact ⟨b, hb', hb⟩

/-- For merging we can use a maximal separated set directly. Each discarded
vertex has a surviving neighbor, so no path needs more than one new step. -/
lemma separated_cover (A : Finset α) (G : α → α → Prop)
    (hs : ∀ a b, G a b → G b a) :
    ∃ I ⊆ A, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G a b) ∧
      ∀ a ∈ A, a ∉ I → ∃ b ∈ I, G a b := by
  classical
  let P := fun I : Finset α ↦ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G a b
  let W := A.powerset.filter P
  have hn : W.Nonempty := ⟨∅, by simp [W, P]⟩
  obtain ⟨I, hi, hmax⟩ := exists_max_image W Finset.card hn
  obtain ⟨hiA, hI⟩ := mem_filter.mp hi
  refine ⟨I, mem_powerset.mp hiA, hI, ?_⟩
  intro a ha hn
  by_contra! h
  have hp : P (insert a I) := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
    · exact (huv (hu'.trans hv'.symm)).elim
    · rw [hu']
      exact h v hv'
    · rw [hv']
      exact fun he ↦ h u hu' (hs _ _ he)
    · exact hI u hu' v hv' huv
  have hi' := hmax (insert a I) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha (mem_powerset.mp hiA)), hp⟩)
  rw [card_insert_of_notMem hn] at hi'
  omega

set_option maxHeartbeats 900000 in
lemma degree_budget (A : Finset α) (N : α → Finset α) {b : ℝ}
    (hb : ∀ a ∈ A, ((N a).card : ℝ) ≤ b) :
    (∑ a ∈ A, ((A.filter fun x ↦ x ∈ N a ∨ a ∈ N x).card : ℝ)) ≤
      2 * A.card * b := by
  let F := fun a x ↦ if x ∈ N a then (1 : ℝ) else 0
  have hs : (∑ a ∈ A, ∑ x ∈ A, F a x) ≤ A.card * b := by
    rw [← nsmul_eq_mul, ← sum_const (s := A)]
    apply sum_le_sum
    intro a ha
    simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (Nat.cast_le.mpr (card_le_card (show A.filter (fun x ↦ x ∈ N a) ⊆ N a from
      fun _ hx ↦ (mem_filter.mp hx).2))) (hb a ha)
  calc
    _ ≤ ∑ a ∈ A, ∑ x ∈ A, (F a x + F x a) := by
      apply sum_le_sum
      intro a _
      rw [← mul_one (((A.filter fun x ↦ x ∈ N a ∨ a ∈ N x).card : ℝ)),
        ← nsmul_eq_mul, ← sum_const, sum_filter]
      apply sum_le_sum
      intro x _
      simp only [F]
      by_cases h : x ∈ N a <;> by_cases h' : a ∈ N x <;> norm_num [h, h']
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      have he : (∑ a ∈ A, ∑ x ∈ A, F x a) = ∑ x ∈ A, ∑ a ∈ A, F x a := sum_comm
      rw [he]
      linarith

end Selections

section Tracking

variable {p : ℕ}

inductive Path (C : ZMod p → Prop) : ℕ → ZMod p → ZMod p → Prop
  | stay (i : ℕ) (x : ZMod p) : Path C i x x
  | step {i : ℕ} {x y z : ZMod p} (h : Path C i x y) (hc : C (y - z)) :
      Path C (i + 1) x z

variable {C C' : ZMod p → Prop} {A U V : Finset (ZMod p)} {i : ℕ} {x y : ZMod p}

lemma Path.mono (h : Path C i x y) (hc : ∀ z, C z → C' z) : Path C' i x y := by
  induction h with
  | stay => exact .stay _ _
  | step _ h' ih => exact .step ih (hc _ h')

lemma Path.weaken (h : Path C i x y) : Path C (i + 1) x y := by
  induction h with
  | stay => exact .stay _ _
  | step _ h' ih => exact .step ih h'

lemma Path.bound (h : Path C i x y) (f : ZMod p → ℝ) (h0 : f 0 = 0)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ z, C z → f z ≤ d) : f (x - y) ≤ i * d := by
  induction h with
  | stay => rw [sub_self, h0]; positivity
  | @step i x y z _ hz ih =>
    rw [show x - z = x - y + (y - z) by abel, Nat.cast_succ]
    linarith [hadd (x - y) (y - z), hc _ hz]

def Tracks (A U : Finset (ZMod p)) (C : ZMod p → Prop) (H : ℝ) (i : ℕ) : Prop :=
  ∀ x ∈ A, ∃ y, Path C i x y ∧
    (y ∈ U ∨ ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ H ∧ C ((h : ZMod p) * y))

lemma tracks_start (A : Finset (ZMod p)) (C : ZMod p → Prop) (H : ℝ) : Tracks A A C H 0 :=
  fun x hx ↦ ⟨x, .stay _ _, Or.inl hx⟩

lemma Tracks.advance {H : ℝ} (h : Tracks A U C H i) (hc : ∀ z, C z → C' z)
    (hmove : ∀ y ∈ U, y ∉ V →
      (∃ z ∈ V, C' (y - z)) ∨ ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ H ∧ C' ((k : ZMod p) * y)) :
    Tracks A V C' H (i + 1) := by
  intro x hx
  obtain ⟨y, hy, hu | ⟨k, hk, hk', hz⟩⟩ := h x hx
  · by_cases hv : y ∈ V
    · exact ⟨y, (hy.mono hc).weaken, Or.inl hv⟩
    rcases hmove y hu hv with ⟨z, hv', hz⟩ | ht
    · exact ⟨z, (hy.mono hc).step hz, Or.inl hv'⟩
    · exact ⟨y, (hy.mono hc).weaken, Or.inr ht⟩
  · exact ⟨y, (hy.mono hc).weaken, Or.inr ⟨k, hk, hk', hc _ hz⟩⟩

/-- Iteration only uses the real decrease, allowing arbitrary state data at each stage. -/
lemma stage_descent {σ : Type*} (size : σ → ℝ) (ok done : ℕ → σ → Prop)
    {n : ℝ} (hn : 0 < n) (s : σ) (hs : ok 0 s) (hsize : size s ≤ n)
    (hstep : ∀ i < Schedule.stages, ∀ v, ok i v → ¬ done i v →
      ∃ v', ok (i + 1) v' ∧ size v' + Schedule.ε * n ≤ size v)
    (hpos : ∀ v, 0 ≤ size v) :
    ∃ i < Schedule.stages, ∃ v, ok i v ∧ done i v := by
  by_contra! h
  have aux (i : ℕ) (hi : i ≤ Schedule.stages) :
      ∃ v, ok i v ∧ size v + i * (Schedule.ε * n) ≤ n := by
    induction i with
    | zero => exact ⟨s, hs, by simpa using hsize⟩
    | succ i ih =>
      obtain ⟨v, hv, hv'⟩ := ih (by omega)
      obtain ⟨v', hh, hh'⟩ := hstep i hi v hv (h i hi v hv)
      refine ⟨v', hh, ?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨v, _, hv⟩ := aux Schedule.stages le_rfl
  linarith [hpos v, mul_lt_mul_of_pos_right Schedule.stages_bound hn]

end Tracking

section Dichotomy

variable {p : ℕ}

lemma q_even [NeZero p] (w : ZMod p → ℝ) (M : ℝ) (T : ℕ) (u : ZMod p) :
    q w M T (-u) = q w M T u := by simp only [q, neg_mul, kernel_even]

def neighbors (A : Finset (ZMod p)) (Q : ZMod p → ℝ) (τ : ℝ) (a : ZMod p) :=
  A.filter fun b ↦ a ≠ b ∧ τ ≤ Q (a - b)

/-- The three reduction choices, or a separated terminal set with bounded
strong degree. Thresholds and budgets stay explicit for schedule substitution. -/
lemma stage_dichotomy (A : Finset (ZMod p)) (Q : ZMod p → ℝ) (hQ : ∀ u, Q (-u) = Q u)
    (τ σ D E : ℝ) {t c z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c)
    (hz : 0 ≤ z) (hmiss : ∀ k : ℕ, D ≤ k → (1 - t) ^ k ≤ z)
    (hbudget : A.card * z + c * (A.card * t) < 1) :
    (∃ B ⊆ A, E ≤ B.card ∧ ∀ a ∈ B, τ ≤ Q a) ∨
    (∃ B ⊆ A, E ≤ B.card ∧ ∃ U ⊆ A, c * U.card < 1 ∧
      ∀ a ∈ B, ∃ b ∈ U, τ ≤ Q (a - b)) ∨
    (∃ I ⊆ A, E ≤ (A \ I).card ∧ ∀ a ∈ A, a ∉ I → ∃ b ∈ I, σ ≤ Q (a - b)) ∨
    (∃ I ⊆ A, ((A \ I).card : ℝ) ≤ 3 * E ∧
      (∀ a ∈ I, Q a < τ ∧ ((neighbors A Q τ a).card : ℝ) < D) ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Q (a - b) < σ) := by
  let B := A.filter fun a ↦ τ ≤ Q a
  by_cases hb : E ≤ B.card
  · exact Or.inl ⟨B, filter_subset _ _, hb, fun _ h ↦ (mem_filter.mp h).2⟩
  right
  let H := A.filter fun a ↦ D ≤ ((neighbors A Q τ a).card : ℝ)
  have hH : H ⊆ A := filter_subset _ _
  by_cases hh : E ≤ H.card
  · have hle : (H.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hH
    obtain ⟨U, hu, hsize, hhit⟩ := anchors H hH (neighbors A Q τ)
      (fun _ _ ↦ filter_subset _ _) ht ht' hc (z := z)
      (fun _ h ↦ hmiss _ (mem_filter.mp h).2)
      (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hle hz) le_rfl) hbudget)
    left
    refine ⟨H, hH, hh, U, hu, hsize, ?_⟩
    intro a ha
    obtain ⟨b, hu', hn⟩ := hhit a ha
    exact ⟨b, hu', (mem_filter.mp hn).2.2⟩
  right
  have hs (a b : ZMod p) (h : σ ≤ Q (a - b)) : σ ≤ Q (b - a) := by
    rwa [← neg_sub a b, hQ]
  obtain ⟨I, hi, hsep, hcov⟩ := separated_cover A (fun a b ↦ σ ≤ Q (a - b)) hs
  by_cases hi' : E ≤ (A \ I).card
  · exact Or.inl ⟨I, hi, hi', hcov⟩
  right
  let V := I \ (B ∪ H)
  have hv : V ⊆ A := sdiff_subset.trans hi
  refine ⟨V, hv, ?_, ?_, ?_⟩
  · have hsub : A \ V ⊆ (A \ I) ∪ (B ∪ H) := by
      intro a ha
      obtain ⟨ha', hn⟩ := mem_sdiff.mp ha
      by_cases h : a ∈ B ∪ H
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha', fun he ↦ hn (mem_sdiff.mpr ⟨he, h⟩)⟩))
    have hnat := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl (card_union_le B H)))
    have hr : ((A \ V).card : ℝ) ≤ (A \ I).card + ((B.card : ℝ) + H.card) := by exact_mod_cast hnat
    linarith
  · intro a ha
    have hn := (mem_sdiff.mp ha).2
    exact ⟨lt_of_not_ge fun h ↦ hn (mem_union.mpr (.inl (mem_filter.mpr ⟨hv ha, h⟩))),
      lt_of_not_ge fun h ↦ hn (mem_union.mpr (.inr (mem_filter.mpr ⟨hv ha, h⟩)))⟩
  · intro a ha b hb' hab
    exact lt_of_not_ge (hsep a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb').1 hab)

end Dichotomy

section PinExtension

variable {p : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {b : ι → ZMod p} {a : κ → ZMod p} {m : ι → ℝ} {n : κ → ℝ} {R : ℝ} {u v : ZMod p}

lemma Cert.combine (hu : Cert s b m R u) (hv : Cert t a n R v) :
    Cert (s.disjSum t) (Sum.elim b a) (Sum.elim m n) R (u + v) := by
  obtain ⟨c, hc, he⟩ := hu
  obtain ⟨d, hd, hf⟩ := hv
  refine ⟨Sum.elim c d, ?_, ?_⟩
  · rintro (i | j) h
    · exact hc i (inl_mem_disjSum.mp h)
    · exact hd j (inr_mem_disjSum.mp h)
  · simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, he, hf]

lemma Cert.extend (hu : Cert s b m R u) (t : Finset κ) (a : κ → ZMod p) (n : κ → ℝ)
    (hn : ∀ i ∈ t, 0 ≤ R * n i) :
    Cert (s.disjSum t) (Sum.elim b a) (Sum.elim m n) R u := by
  have hz : Cert t a n R 0 := ⟨fun _ ↦ 0, by simpa using hn, by simp⟩
  simpa using hu.combine hz

lemma Cert.anchor {x y : ZMod p} {h : ℕ} (hu : Cert s b m R ((h : ZMod p) * (x - y)))
    {U : Finset (ZMod p)} (hy : y ∈ U) {W : ℝ} (hW : (h : ℝ) ≤ R * W) :
    Cert (s.disjSum U) (Sum.elim b id) (Sum.elim m (fun _ ↦ W)) R ((h : ZMod p) * x) := by
  have hcert : Cert U id (fun _ ↦ W) R ((h : ZMod p) * y) := by
    refine ⟨fun z ↦ if z = y then (h : ℤ) else 0, ?_, ?_⟩
    · intro z _
      by_cases hz : z = y
      · simpa [hz] using hW
      · simpa [hz] using (Nat.cast_nonneg h).trans hW
    · simp [ite_mul, hy]
  simpa only [mul_sub, sub_add_cancel] using hu.combine hcert

variable [NeZero p]

lemma density_disjSum (s : Finset ι) (t : Finset κ) (b : ι → ZMod p) (a : κ → ZMod p)
    (m : ι → ℝ) (n : κ → ℝ) (x : ZMod p) :
    density (s.disjSum t) (Sum.elim b a) (Sum.elim m n) x = density s b m x * density t a n x := by
  simp only [density, prod_disjSum, Sum.elim_inl, Sum.elim_inr]

lemma Added.factor {A : Finset (ZMod p)} {W : ℝ} {l : ℕ} {w v : ZMod p → ℝ}
    (h : Added A W w l v) :
    ∃ (ι : Type) (s : Finset ι) (b : ι → ZMod p), s.card = l ∧
      (∀ i ∈ s, b i ∈ A) ∧ v = fun x ↦ w x * density s b (fun _ ↦ W) x := by
  induction h with
  | start => exact ⟨ZMod p, ∅, id, by simp [density]⟩
  | @more l v U h hu ih =>
    obtain ⟨ι, s, b, hs, hb, rfl⟩ := ih
    refine ⟨ι ⊕ ZMod p, s.disjSum U, Sum.elim b id, by rw [card_disjSum, hs], ?_, ?_⟩
    · rintro (i | y) hy
      · exact hb i (inl_mem_disjSum.mp hy)
      · exact hu (inr_mem_disjSum.mp hy)
    · ext x
      simp only [augment, density, bundle, prod_disjSum, Sum.elim_inl, Sum.elim_inr, id_eq, mul_assoc]

end PinExtension

/- Part 8. Active regions on the finite grid. It suffices to threshold the
real part of the polynomial, so no complex-valued probability is needed. -/

section ActiveRegions

variable {p : ℕ} [NeZero p]

def wave (B : Finset (ZMod p)) (y : ZMod p) := ∑ h ∈ B, C (freq h) y

def active (B : Finset (ZMod p)) := univ.filter fun y ↦ (B.card : ℝ) ≤ 2 * wave B y

set_option maxHeartbeats 900000 in
lemma wave_square (B : Finset (ZMod p)) :
    ∑ y, wave B y ^ 2 ≤ B.card * (p : ℝ) := by
  have hx (u : ZMod p) :
      (∑ v ∈ B, ∑ y : ZMod p, C (freq u) y * C (freq v) y) ≤ p := by
    have he (v : ZMod p) :
        (∑ y, C (freq u) y * C (freq v) y) =
        ((if v = -u then (p : ℝ) else 0) + (if v = u then (p : ℝ) else 0)) / 2 := by
      simp_rw [freq_swap u, freq_swap v, cos_ortho]
      rw [add_comm u v]
      simp only [add_eq_zero_iff_eq_neg, sub_eq_zero, eq_comm (a := u) (b := v)]
    simp_rw [he]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun _ _ _ ↦ by split_ifs <;> positivity)) ?_
    rw [← sum_div, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
    exact le_of_eq (by ring)
  simp only [wave, sq, sum_mul, mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := B)]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  simpa only [mul_comm] using hx u

lemma active_card (B : Finset (ZMod p)) (hn : B.Nonempty) :
    ((active B).card : ℝ) * B.card ≤ 4 * (p : ℝ) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have h : (∑ _y ∈ active B, (B.card : ℝ) ^ 2) ≤ 4 * ∑ y, wave B y ^ 2 := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (active B))
      (fun _ _ _ ↦ by positivity))
    apply sum_le_sum
    intro y hy
    have hle := pow_le_pow_left₀ hb.le (mem_filter.mp hy).2 2
    linarith
  rw [sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hb
  linarith [wave_square B]

lemma wave_mean {w : ZMod p → ℝ} (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p)
    (B : Finset (ZMod p)) {e : ℝ} (hs : ∀ h ∈ B, 1 - e ≤ phi w (h * a) ^ T) :
    B.card * (1 - e) ≤ mean (copies w T) (fun d ↦ wave B (a * total T d)) := by
  have he (d : Fin T → ZMod p) : wave B (a * total T d) =
      ∑ h ∈ B, C ((freq (h * a)).compAddMonoidHom (total T)) d := by
    simp only [wave, C, freq, AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply, mul_assoc]
  rw [← nsmul_eq_mul, ← sum_const (s := B)]
  refine (sum_le_sum hs).trans_eq ?_
  unfold phi
  simp_rw [he, ← copies_transform hw.even _ T]
  simp only [mean, mul_sum, sum_div]
  exact sum_comm

lemma small_phase (h : ZMod p) (z : ℤ)
    (hz : 64 * (|(h.valMinAbs : ℝ)| * |(z : ℝ)|) ≤ p) :
    ‖ZMod.stdAddChar (h * (z : ZMod p)) - 1‖ ≤ 1 / 4 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have he : h * (z : ZMod p) = ((h.valMinAbs * z : ℤ) : ZMod p) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  rw [he, ZMod.stdAddChar_coe]
  have hl : ‖2 * (Real.pi : ℂ) * Complex.I * ((h.valMinAbs * z : ℤ) : ℂ) / (p : ℂ)‖ ≤ 1 / 8 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Int.cast_mul, norm_mul, Complex.norm_intCast,
      Complex.norm_intCast, Complex.norm_natCast, Complex.norm_two, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right Real.pi_le_four
      (mul_nonneg (abs_nonneg (h.valMinAbs : ℝ)) (abs_nonneg (z : ℝ)))]
  exact (Complex.norm_exp_sub_one_le (hl.trans (by norm_num))).trans (by linarith)

lemma nearby_active (B : Finset (ZMod p)) (x : ZMod p) (z : ℤ)
    (hz : ∀ h ∈ B, 64 * (|(h.valMinAbs : ℝ)| * |(z : ℝ)|) ≤ p)
    (hx : 3 * B.card ≤ 4 * wave B x) : x + (z : ZMod p) ∈ active B := by
  have hs : wave B x - wave B (x + (z : ZMod p)) ≤ ∑ _h ∈ B, (1 / 4 : ℝ) := by
    rw [wave, wave, ← sum_sub_distrib]
    apply sum_le_sum
    intro h hh
    let u := ZMod.stdAddChar (h * x)
    let v := ZMod.stdAddChar (h * (z : ZMod p))
    have he : ‖u * v - u‖ ≤ 1 / 4 := by
      rw [show u * v - u = u * (v - 1) by ring, norm_mul, show ‖u‖ = 1 from AddChar.norm_apply _ _, one_mul]
      exact small_phase h z (hz h hh)
    have hr := (Complex.abs_re_le_norm (u * v - u)).trans he
    rw [Complex.sub_re, abs_le] at hr
    simp only [C, freq, AddChar.mulShift_apply, AddChar.map_add_eq_mul]
    change u.re - (u * v).re ≤ _
    linarith [hr.1]
  rw [sum_const, nsmul_eq_mul] at hs
  exact mem_filter.mpr ⟨mem_univ _, by linarith⟩

end ActiveRegions

section Void

lemma odd_sieve (K : ℕ) (hk : Odd K) (z : ℕ) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * z.choose k) ≤ if z = 0 then 1 else 0 := by
  cases z with
  | zero =>
    rw [sum_range_succ']
    simp [Nat.choose_zero_succ]
  | succ z =>
    have h : (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (z + 1).choose k) =
        (-1 : ℝ) ^ K * z.choose K := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (m := K) (n := z))
    rw [h, hk.neg_one_pow, if_neg (Nat.succ_ne_zero z)]
    rw [neg_one_mul]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- Compare the tail at -x against the positive series at 3x. This avoids
evaluating a large factorial, even at the final fixed truncation order. -/
lemma poisson_tail (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (∑ k ∈ range N, (-x) ^ k / k.factorial) ≤ Real.exp (3 * x - N) := by
  have hseries (y : ℝ) : HasSum (fun k : ℕ ↦ y ^ k / k.factorial) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have h₁ := ((hasSum_nat_add_iff' N).mpr (hseries (-x))).mul_left (Real.exp N)
  have h₂ := (hasSum_nat_add_iff' N).mpr (hseries (3 * x))
  have he := hasSum_le (f := fun k : ℕ ↦ Real.exp N * ((-x) ^ (k + N) / (k + N).factorial))
    (g := fun k : ℕ ↦ (3 * x) ^ (k + N) / (k + N).factorial)
    (fun k ↦ by
      rw [← mul_div_assoc, mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hb : Real.exp N ≤ 3 ^ (k + N) := by
        rw [show Real.exp N = Real.exp 1 ^ N by rw [← Real.exp_nat_mul, mul_one]]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le N).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hh : (-x) ^ (k + N) ≤ x ^ (k + N) := by
        simpa [abs_pow, abs_of_nonneg hx] using le_abs_self ((-x) ^ (k + N))
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))) h₁ h₂
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact he.trans (sub_le_self _ (sum_nonneg fun _ _ ↦ by positivity))

lemma poisson_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1200) :
    3 / 4 * Real.exp (-1200) ≤
      ∑ k ∈ range (Schedule.K + 1), (-1 : ℝ) ^ k * (x ^ k / k.factorial) := by
  have h := poisson_tail (Schedule.K + 1) hx
  have he (k : ℕ) : (-x) ^ k / k.factorial = (-1 : ℝ) ^ k * (x ^ k / k.factorial) := by
    rw [← mul_div_assoc, ← mul_pow, neg_one_mul]
  simp_rw [he] at h
  have hn : ((Schedule.K + 1 : ℕ) : ℝ) = 10002 := by norm_num [Schedule.K]
  have ht : 4 * Real.exp (3 * x - ((Schedule.K + 1 : ℕ) : ℝ)) ≤ Real.exp (-1200) := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp 3 by
      linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  linarith [Real.exp_le_exp.mpr (show -1200 ≤ -x by linarith)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
lemma void_probability {ι : Type*} (s : Finset ι) (w : ι → ℝ) (Z : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) (hodd : Odd K)
    (hlow : 3 / 4 * Real.exp (-1200) ≤
      ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (x ^ k / k.factorial))
    (hm : (∑ k ∈ range (K + 1),
      |(∑ i ∈ s, w i * (Z i).choose k) - x ^ k / k.factorial|) < Real.exp (-1200) / 4) :
    Real.exp (-1200) / 2 < ∑ i ∈ s, if Z i = 0 then w i else 0 := by
  let N := K + 1
  let f := fun k : ℕ ↦ ∑ i ∈ s, w i * (Z i).choose k
  have h₁ : (∑ k ∈ range N, (-1 : ℝ) ^ k * f k) ≤ ∑ i ∈ s, if Z i = 0 then w i else 0 := by
    simp only [f, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (odd_sieve _ hodd (Z i)) (hw i hi)
    simpa only [N, mul_sum, mul_ite, mul_one, mul_zero, mul_left_comm (w i)] using hh
  have h₂ : (∑ k ∈ range N, (-1 : ℝ) ^ k * (x ^ k / k.factorial)) -
      (∑ k ∈ range N, (-1 : ℝ) ^ k * f k) ≤
      ∑ k ∈ range N, |f k - x ^ k / k.factorial| := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    rw [← mul_sub]
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
  dsimp [N, f] at h₁ h₂
  linarith [hlow]

end Void

section IndependentCounts

open scoped Classical

variable {α : Type*}

def Separated (G : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G a b

def indepCount (G : α → α → Prop) (S : Finset α) (k : ℕ) : ℕ :=
  ((S.powersetCard k).filter (Separated G)).card

lemma indep_le (G : α → α → Prop) (S : Finset α) (k : ℕ) :
    indepCount G S k ≤ S.card.choose k := by
  rw [← card_powersetCard]
  exact card_filter_le _ _

lemma indep_lower {G : α → α → Prop} {S I : Finset α} (hi : I ⊆ S)
    (hsep : Separated G I) (k : ℕ) : I.card.choose k ≤ indepCount G S k := by
  rw [← card_powersetCard]
  apply card_le_card
  intro B hb
  obtain ⟨hs, hk⟩ := mem_powersetCard.mp hb
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans hi, hk⟩,
    fun a ha b hb' ↦ hsep a (hs ha) b (hs hb')⟩

lemma indep_eq {G : α → α → Prop} {S : Finset α} (hs : Separated G S) (k : ℕ) :
    indepCount G S k = S.card.choose k :=
  le_antisymm (indep_le _ _ _) (indep_lower (Subset.refl _) hs k)

variable [DecidableEq α]

set_option maxHeartbeats 900000 in
lemma greedy_count (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    (S : Finset α) {D : ℝ}
    (hd : ∀ a ∈ S, ((S.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D) :
    ∃ I ⊆ S, Separated G I ∧ (S.card : ℝ) ≤ (1 + D) * I.card := by
  obtain ⟨I, hi, hsep, hcov⟩ := separated_cover S G hs
  let N := fun a ↦ insert a (S.filter fun b ↦ b ≠ a ∧ G b a)
  have hsub : S ⊆ I.biUnion N := by
    intro a ha
    by_cases h : a ∈ I
    · exact mem_biUnion.mpr ⟨a, h, mem_insert_self ..⟩
    obtain ⟨b, hb, he⟩ := hcov a ha h
    exact mem_biUnion.mpr ⟨b, hb, mem_insert_of_mem (mem_filter.mpr
      ⟨ha, fun hab ↦ h (hab.symm ▸ hb), he⟩)⟩
  refine ⟨I, hi, hsep, ?_⟩
  have hle : S.card ≤ ∑ a ∈ I, (N a).card := (card_le_card hsub).trans card_biUnion_le
  have hh : (S.card : ℝ) ≤ ∑ a ∈ I, ((N a).card : ℝ) := by exact_mod_cast hle
  refine hh.trans ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const (s := I)]
  apply sum_le_sum
  intro a ha
  have he : a ∉ S.filter fun b ↦ b ≠ a ∧ G b a := by simp
  dsimp [N]
  rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
  linarith [hd a (hi ha)]

omit [DecidableEq α] in
lemma power_by_choose (u r : ℕ) :
    (u : ℝ) ^ r ≤ (2 * (r : ℝ)) ^ r + 2 ^ r * r.factorial * (u.choose r : ℝ) := by
  by_cases h : u ≤ 2 * r
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg u) (by exact_mod_cast h : (u : ℝ) ≤ 2 * r) r).trans
      (le_add_of_nonneg_right (by positivity))
  have hle : (u : ℝ) ≤ 2 * ((u + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show u ≤ 2 * (u + 1 - r) by omega)
  have hc := (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
    (Nat.pow_le_choose (α := ℝ) r u)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg u) hle r).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ r)).trans
    (by rw [mul_assoc, mul_comm (r.factorial : ℝ)]; exact le_add_of_nonneg_left (by positivity))

/-- The same inequality applies with the full degree or the strong degree,
because only the graph induced on the retained set enters the hypothesis. -/
lemma greedy_moment (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    (S : Finset α) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ a ∈ S, ((S.filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D) (k : ℕ) :
    (S.card.choose k : ℝ) ^ 2 ≤ (1 + D) ^ (k * 2) *
      ((2 * ((k * 2 : ℕ) : ℝ)) ^ (k * 2) +
        2 ^ (k * 2) * (k * 2).factorial * (indepCount G S (k * 2) : ℝ)) := by
  obtain ⟨I, hi, hsep, hsize⟩ := greedy_count G hs S hd
  have hle : (S.card.choose k : ℝ) ≤ (S.card : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_pow S.card k
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2).trans ?_
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize (k * 2)).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((power_by_choose I.card (k * 2)).trans ?_) (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (indep_lower hi hsep _)) (by positivity))

end IndependentCounts

section MomentTransfer

variable {ι : Type*} {α : Type*}

/-- On an event of small mass, a second moment controls the first moment. -/
lemma rare_sum (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {P M : ℝ} (hp : ∑ i ∈ s, w i ≤ P) (hm : ∑ i ∈ s, w i * f i ^ 2 ≤ M) :
    ∑ i ∈ s, w i * f i ≤ Real.sqrt (P * M) := by
  have hp' := (sum_nonneg hw).trans hp
  have hf : 0 ≤ ∑ i ∈ s, w i * f i ^ 2 := sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul hp hm hf hp')
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)) fun i _ ↦ le_of_eq (by ring)

set_option maxHeartbeats 900000 in
lemma edge_transfer (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (S : ι → Finset α) (G : α → α → Prop) (k : ℕ)
    (weak strong : Finset ι) (hwk : weak ⊆ s) (hst : strong ⊆ s)
    (hgood : ∀ i ∈ s, i ∉ weak → i ∉ strong → Separated G (S i))
    {P Q M N : ℝ} (hp : ∑ i ∈ weak, w i ≤ P) (hq : ∑ i ∈ strong, w i ≤ Q)
    (hm : ∑ i ∈ weak, w i * ((S i).card.choose k : ℝ) ^ 2 ≤ M)
    (hn : ∑ i ∈ strong, w i * ((S i).card.choose k : ℝ) ^ 2 ≤ N) :
    (∑ i ∈ s, w i * (S i).card.choose k) - (∑ i ∈ s, w i * indepCount G (S i) k) ≤
      Real.sqrt (P * M) + Real.sqrt (Q * N) := by
  classical
  let f := fun i ↦ ((S i).card.choose k : ℝ)
  have hw' := rare_sum weak w f (fun i hi ↦ hw i (hwk hi)) hp hm
  have hs' := rare_sum strong w f (fun i hi ↦ hw i (hst hi)) hq hn
  refine le_trans ?_ (add_le_add hw' hs')
  rw [← sum_sub_distrib]
  have ha (u : Finset ι) (hu : u ⊆ s) :
      (∑ i ∈ u, w i * f i) = ∑ i ∈ s, if i ∈ u then w i * f i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu]
  rw [ha weak hwk, ha strong hst, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hI := mul_nonneg (hw i hi) (Nat.cast_nonneg (α := ℝ) (indepCount G (S i) k))
  have hf := mul_nonneg (hw i hi) (Nat.cast_nonneg (α := ℝ) ((S i).card.choose k))
  dsimp [f]
  split_ifs with h₁ h₂ h₃
  · linarith
  · linarith
  · linarith
  · rw [indep_eq (hgood i hi h₁ h₃), sub_self, add_zero]

end MomentTransfer

section IndependentMoments

open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Factorial moment identity for a single thinning, before averaging the dilation. -/
lemma thin_moment (A : Finset α) (G : α → α → Prop) (d : α → ℝ) (k : ℕ) :
    (∑ U ∈ A.powerset, coin A d U * indepCount G U k) =
    ∑ I ∈ (A.powersetCard k).filter (Separated G), ∏ a ∈ I, d a := by
  let F := fun S : Finset α ↦ (S.powersetCard k).filter (Separated G)
  have he (U : Finset α) (hu : U ∈ A.powerset) :
      coin A d U * indepCount G U k =
      ∑ I ∈ F A, if I ⊆ U then coin A d U else 0 := by
    have hf : (F A).filter (fun I ↦ I ⊆ U) = F U := by
      ext I
      simp only [F, mem_filter, mem_powersetCard]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩,
        fun h ↦ ⟨⟨⟨h.1.1.trans (mem_powerset.mp hu), h.1.2⟩, h.2⟩, h.1.1⟩⟩
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun I hi ↦ coin_all d (mem_powersetCard.mp (mem_filter.mp hi).1).1

end IndependentMoments

section IndependentJoint

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

/-- Iteration of the one-vertex estimate over an arbitrary independent set. -/
lemma independent_joint_bound (hw : Pinned (ZMod p) w) (M : ℝ) (T : ℕ)
    (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) (r : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hdec : ∀ a ∈ A, ∀ S ⊆ A, S.card < r → a ∉ S → (∀ b ∈ S, ¬ G a b) →
      joint w M T (insert a S) ≤ (1 + 2 * e) * q w M T a * joint w M T S)
    (I : Finset (ZMod p)) (hi : I ⊆ A) (hs : Separated G I) (hk : I.card ≤ r) :
    joint w M T I ≤ (1 + 2 * e) ^ I.card * ∏ a ∈ I, q w M T a := by
  induction I using Finset.induction_on with
  | empty =>
    have hm := mass_pos (hw.copies_law T).pos
    simp [joint, bundle, mean, hm.ne']
  | @insert a I ha ih =>
    obtain ⟨haA, hi'⟩ := insert_subset_iff.mp hi
    rw [card_insert_of_notMem ha] at hk
    have hs' : Separated G I := fun b hb c hc ↦
      hs b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)
    have hq : 0 < q w M T a := (hw.copies_law T).mean_pos
      ((pinned_pin (freq a) (sq_nonneg M)).pull (total T))
    have hg := hdec a haA I hi' hk ha fun b hb ↦
      hs a (mem_insert_self ..) b (mem_insert_of_mem hb) (fun heq ↦ ha (heq.symm ▸ hb))
    refine hg.trans ((mul_le_mul_of_nonneg_left (ih hi' hs' (by omega))
      (show 0 ≤ (1 + 2 * e) * q w M T a by positivity)).trans_eq ?_)
    rw [card_insert_of_notMem ha, prod_insert ha, pow_succ]
    ring

set_option maxHeartbeats 900000 in
lemma regular_neighborhoods [Fact p.Prime] (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (A V : Finset (ZMod p)) (hV : V ⊆ A) {m : ℝ} (hm : 1 ≤ m) (M : ℝ)
    (T : ℕ → ℕ) (J r k : ℕ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hbudget : ∀ j < J, r * (M ^ 2 * (T j * (40 / m))) ≤ e / 3)
    (hreg : ∀ a ∈ V, RegularAt w A m M T J r k e a) :
    ∃ N : ZMod p → Finset (ZMod p), (∀ a ∈ V, (N a).card ≤ k * r ∧ a ∉ N a) ∧
      ∀ j < J, ∀ a ∈ V, ∀ S ⊆ V, S.card ≤ r → a ∉ S → (∀ b ∈ S, b ∉ N a) →
        joint w M (T j) (insert a S) ≤ (1 + 2 * e) * q w M (T j) a * joint w M (T j) S := by
  unfold RegularAt at hreg
  choose! N hN using hreg
  refine ⟨fun a ↦ (N a).erase a, ?_, ?_⟩
  · intro a ha
    exact ⟨(card_le_card (erase_subset a (N a))).trans (hN a ha).2.1, notMem_erase _ _⟩
  intro j hj a ha S hs hr hnot hdis
  have hd : Disjoint S (N a) := by
    apply disjoint_left.mpr
    intro b hb hn
    exact hdis b hb (mem_erase.mpr ⟨ne_of_mem_of_not_mem hb hnot, hn⟩)
  have hm' : 0 < m := by linarith
  exact joint_decouple ho hw hm M _ S a hnot he he'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)).trans (hbudget j hj))
    ((hN a ha).2.2 S (hs.trans hV) hr hd j hj)

end IndependentJoint

section EdgeKernels

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

/-- Comparison for a wider spatial kernel. The factor 800 uses the proved
upper bound 8/N and the central lower bound 1/(100M). -/
lemma q_compare (hw : Pinned (ZMod p) w) {M N R : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hp : M ≤ p) (hp' : N ≤ p) (hcut : R * N ≤ M / 100) (T : ℕ) (a : ZMod p) :
    q w N T a ≤ (800 * M / N) * q w M T a + 2 * Real.exp (1 - R) := by
  have hm : 0 < M := by linarith
  have hn : 0 < N := by linarith
  rw [q_spectrum hw.even, q_spectrum hw.even, mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (kernel_tail (p := p) hN R))
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  have hphi : 0 ≤ phi w (h * a) ^ T := pow_nonneg (phi_mem hw _).1 _
  have hphi' : phi w (h * a) ^ T ≤ 1 := pow_le_one₀ (phi_mem hw _).1 (phi_mem hw _).2
  split_ifs with hf
  · exact (mul_le_of_le_one_right (kernel_coeff_nonneg N h) hphi').trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (mul_nonneg (kernel_coeff_nonneg M h) hphi)))
  rw [add_zero, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hphi
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith [kernel_max hn hp' h, kernel_central hM hp h ((le_of_not_gt hf).trans hcut)]

/-- A pair of shifted tests can overlap only on differences where the
wider kernel is bounded below. Average over centers before the samples. -/
lemma pair_average (hw : Pinned (ZMod p) w) (T : ℕ) (a b : ZMod p) (N : ℝ)
    (f : ZMod p → ℝ) (hf : ∀ z, 0 ≤ f z) {C₀ : ℝ}
    (hoverlap : ∀ x y, f y ≤ C₀ * kernel N (x - y) ∨ f x = 0) :
    ∑ y : ZMod p, mean (copies w T) (fun d ↦
      f (a * total T d - y) * f (b * total T d - y)) ≤
      (∑ y, f y) * C₀ * q w N T (a - b) := by
  have h (d : Fin T → ZMod p) :
      ∑ y : ZMod p, f (a * total T d - y) * f (b * total T d - y) ≤
      (∑ y, f y) * C₀ * kernel N ((a - b) * total T d) := by
    have he : ∑ y, f (a * total T d - y) = ∑ y, f y :=
      Fintype.sum_equiv (Equiv.subLeft (a * total T d)) _ _ fun _ ↦ rfl
    rw [← he, mul_assoc, sum_mul]
    apply sum_le_sum
    intro y _
    rcases hoverlap (a * total T d - y) (b * total T d - y) with hh | hh
    · rw [sub_sub_sub_cancel_right, ← sub_mul] at hh
      exact mul_le_mul_of_nonneg_left hh (hf _)
    · rw [hh, zero_mul, zero_mul]
  unfold q mean
  rw [← sum_div, ← mul_div_assoc, sum_comm, mul_sum]
  apply div_le_div_of_nonneg_right _ (mass_pos (hw.copies_law T).pos).le
  apply sum_le_sum
  intro d _
  rw [← mul_sum, mul_left_comm ((∑ y, f y) * C₀)]
  exact mul_le_mul_of_nonneg_left (h d) ((hw.copies_law T).pos d).le

end EdgeKernels

/- The finite avoidance statement and its conversion to the exact target. -/

def Avoids {p : ℕ} (A : Finset (ZMod p)) (d y : ZMod p) : Prop :=
  ∀ a ∈ A, ∀ z : ℤ, |(z : ℝ)| * A.card ≤ 60 * (p : ℝ) → d * a ≠ y + (z : ZMod p)

def FiniteAvoidance : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → (n : ℝ) ≤ 11 * Real.log p →
    ∀ A : Finset (ZMod p), A.card = n → ∃ d y : ZMod p, d ≠ 0 ∧ Avoids A d y

set_option maxHeartbeats 900000 in
lemma gap_of_avoids {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {d y : ZMod p} (hd : d ≠ 0) (h : Avoids A d y)
    {w : ℝ} (hw : 0 < w) (hc : (A.card : ℝ) ≤ w) :
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) ⌊100 * (p : ℝ) / w⌋₊ := by
  let L := ⌊100 * (p : ℝ) / w⌋₊
  refine ⟨Units.mk0 d hd, y - ↑(L / 2 : ℕ), ?_⟩
  intro i hi hmem
  change i < L at hi
  obtain ⟨a, ha, he⟩ := mem_smul_finset.mp hmem
  change d * a = y - ↑(L / 2 : ℕ) + (i : ZMod p) at he
  refine h a ha ((i : ℤ) - ↑(L / 2 : ℕ)) ?_ ?_
  · have hz : 2 * |((i : ℤ) - ↑(L / 2 : ℕ) : ℤ)| ≤ (L : ℤ) := by
      rw [abs_eq_max_neg]
      omega
    have hz' : 2 * |(((i : ℤ) - ↑(L / 2 : ℕ) : ℤ) : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hz
    have hL : (L : ℝ) * w ≤ 100 * (p : ℝ) :=
      (le_div_iff₀ hw).mp (Nat.floor_le (by positivity))
    have hb := mul_le_mul hz' hc (Nat.cast_nonneg _) (Nat.cast_nonneg L)
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, he]
    abel

lemma log_window {ω : ℕ → ℝ} (hω : ω ~[atTop] (fun p ↦ 10 * Real.log p)) :
    Tendsto ω atTop atTop ∧
      ∀ᶠ p : ℕ in atTop, 100 < ω p ∧ ω p < p ∧ ω p ≤ 11 * Real.log p := by
  have ht : Tendsto (fun p : ℕ ↦ 10 * Real.log p) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hw := hω.tendsto_atTop_iff.mpr ht
  have hr := (isEquivalent_iff_tendsto_one
    ((ht.eventually (eventually_gt_atTop 0)).mono fun _ hx ↦ ne_of_gt hx)).mp hω
  refine ⟨hw, ?_⟩
  filter_upwards [hw.eventually (eventually_gt_atTop 100),
    ht.eventually (eventually_gt_atTop 0), hr.eventually (gt_mem_nhds (show (1 : ℝ) < 11 / 10 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 12 by norm_num))] with p hp hlog hrat hsmall
  change 0 < 10 * Real.log p at hlog
  change ω p / (10 * Real.log p) < 11 / 10 at hrat
  change ‖Real.log p‖ ≤ 1 / 12 * ‖(p : ℝ)‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] at hsmall
  have hu : ω p ≤ 11 * Real.log p := by linarith [(div_lt_iff₀ hlog).mp hrat]
  exact ⟨hp, by linarith [le_abs_self (Real.log p)], hu⟩

theorem of_finite_avoidance (h : FiniteAvoidance) :
    ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p ↦ 10 * Real.log p) → Green32.HasLargeGapDilate ω := by
  intro ω hω
  obtain ⟨ht, hw⟩ := log_window hω
  have hn : Tendsto (fun p ↦ ⌊ω p⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  unfold Green32.HasLargeGapDilate
  filter_upwards [hw, hn.eventually h] with p hp hav
  intro hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro A hA
  have hwpos : 0 < ω p := lt_trans (by norm_num) hp.1
  have hc := Nat.floor_le hwpos.le
  obtain ⟨d, y, hd, hy⟩ := hav p hprime (hc.trans hp.2.2) A hA
  exact gap_of_avoids hd hy hwpos (by rwa [hA])

end

end OMA.Green32LogRegime
