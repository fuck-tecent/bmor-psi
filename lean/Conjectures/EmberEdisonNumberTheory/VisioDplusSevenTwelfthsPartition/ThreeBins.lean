import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas. Adapted imports and added an entry using list permutations.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/DPlusSevenTwelfths.lean
-/

namespace SieveParity.DPlusSevenTwelfths

 

 
def InDPlus (D : ℝ) (t : List ℝ) : Prop :=
  t.Pairwise (· ≥ ·) ∧ (∀ x ∈ t, 0 ≤ x) ∧ t.sum ≤ D ∧
  ∀ (m : ℕ) (_hm : 2 * m < t.length), (t.take (2 * m)).sum + 3 * t[2 * m] ≤ D

 
def InVersionBPolytope (ν d1 d2 d3 : ℝ) : Prop :=
  let θ_RP : ℝ := 7 / 64; let θ_L : ℝ := 7 / 32
  0 ≤ d1 ∧ 0 ≤ d2 ∧ 0 ≤ d3 ∧ d1 ≤ ν ∧ 2 * ν + d2 + 2 * d3 ≤ 1 ∧
  2 * θ_RP * (2 * ν + 2 * d3 - d2) + (2 * ν + 5 * d2 + 2 * d3) ≤ 2 ∧
  2 * θ_L * (ν + d3 - d2) + (2 * ν + 5 * d2 + 2 * d3) ≤ 2

 
inductive ThreePart : List ℝ → ℝ → ℝ → ℝ → Prop
  | nil : ThreePart [] 0 0 0
  | bin1 {x : ℝ} {xs : List ℝ} {d1 d2 d3 : ℝ} : ThreePart xs d1 d2 d3 → ThreePart (x :: xs) (x + d1) d2 d3
  | bin2 {x : ℝ} {xs : List ℝ} {d1 d2 d3 : ℝ} : ThreePart xs d1 d2 d3 → ThreePart (x :: xs) d1 (x + d2) d3
  | bin3 {x : ℝ} {xs : List ℝ} {d1 d2 d3 : ℝ} : ThreePart xs d1 d2 d3 → ThreePart (x :: xs) d1 d2 (x + d3)

abbrev IsThreePartition := ThreePart

 
def InBox (ν d1 d2 d3 : ℝ) : Prop :=
  d1 ≤ ν ∧ d2 ≤ 37 / 150 ∧ d3 ≤ 5 / 12 - ν ∧
  ((d2 ≤ 1 / 6 ∧ d3 ≤ 101 / 300 - ν) ∨ (1 / 6 ≤ d2 ∧ d3 ≤ 7 / 12 - ν - d2) ∨
   (101 / 300 - ν ≤ d3 ∧ d2 ≤ 7 / 12 - ν - d3))

private lemma ThreePart.sum_eq {t : List ℝ} {d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) : d1 + d2 + d3 = t.sum := by
  induction h with | nil => simp | bin1 _ ih | bin2 _ ih | bin3 _ ih => simp only [List.sum_cons]; linarith
private lemma ThreePart.nonneg {t : List ℝ} {d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) (ht : ∀ x ∈ t, 0 ≤ x) :
    0 ≤ d1 ∧ 0 ≤ d2 ∧ 0 ≤ d3 := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | @bin1 x xs _ _ _ _ ih | @bin2 x xs _ _ _ _ ih | @bin3 x xs _ _ _ _ ih =>
    have hx := ht x (by simp); have ⟨h1, h2, h3⟩ := ih fun y hy => ht y (by simp [hy])
    exact ⟨by linarith, by linarith, by linarith⟩
private lemma ThreePart.swap23 {t : List ℝ} {d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) : ThreePart t d1 d3 d2 := by
  induction h with
  | nil => exact .nil | bin1 _ ih => exact .bin1 ih | bin2 _ ih => exact .bin3 ih | bin3 _ ih => exact .bin2 ih
private lemma ThreePart.append {t u : List ℝ} {a1 a2 a3 b1 b2 b3 : ℝ}
    (ht : ThreePart t a1 a2 a3) (hu : ThreePart u b1 b2 b3) : ThreePart (t ++ u) (a1 + b1) (a2 + b2) (a3 + b3) := by
  induction ht with
  | nil => simpa using hu
  | bin1 _ ih => simpa [add_assoc] using ThreePart.bin1 ih
  | bin2 _ ih => simpa [add_assoc] using ThreePart.bin2 ih
  | bin3 _ ih => simpa [add_assoc] using ThreePart.bin3 ih
private lemma ThreePart.snoc1 {t : List ℝ} {x d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) :
    ThreePart (t ++ [x]) (d1 + x) d2 d3 := by simpa using h.append (.bin1 .nil)
private lemma ThreePart.snoc2 {t : List ℝ} {x d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) :
    ThreePart (t ++ [x]) d1 (d2 + x) d3 := by simpa using h.append (.bin2 .nil)
private lemma ThreePart.snoc3 {t : List ℝ} {x d1 d2 d3 : ℝ} (h : ThreePart t d1 d2 d3) :
    ThreePart (t ++ [x]) d1 d2 (d3 + x) := by simpa using h.append (.bin3 .nil)
private lemma ThreePart.replicate_counts {x : ℝ} :
    ∀ {k : ℕ} {d1 d2 d3 : ℝ}, ThreePart (List.replicate k x) d1 d2 d3 →
      ∃ n1 n2 n3 : ℕ, n1 + n2 + n3 = k ∧ d1 = n1 * x ∧ d2 = n2 * x ∧ d3 = n3 * x
  | 0, _, _, _, h => by cases h; exact ⟨0, 0, 0, rfl, by simp, by simp, by simp⟩
  | k + 1, _, _, _, h => by
    rw [List.replicate_succ] at h; cases h with
    | bin1 h' => obtain ⟨n1, n2, n3, hs, rfl, rfl, rfl⟩ := ThreePart.replicate_counts h'
                 exact ⟨n1 + 1, n2, n3, by omega, by push_cast; ring, rfl, rfl⟩
    | bin2 h' => obtain ⟨n1, n2, n3, hs, rfl, rfl, rfl⟩ := ThreePart.replicate_counts h'
                 exact ⟨n1, n2 + 1, n3, by omega, rfl, by push_cast; ring, rfl⟩
    | bin3 h' => obtain ⟨n1, n2, n3, hs, rfl, rfl, rfl⟩ := ThreePart.replicate_counts h'
                 exact ⟨n1, n2, n3 + 1, by omega, rfl, rfl, by push_cast; ring⟩
private lemma ThreePart.append_replicate_zero_inv {t : List ℝ} {k : ℕ} {d1 d2 d3 : ℝ}
    (h : ThreePart (t ++ List.replicate k (0 : ℝ)) d1 d2 d3) : ThreePart t d1 d2 d3 := by
  induction t generalizing d1 d2 d3 with
  | nil => obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := ThreePart.replicate_counts (by simpa using h); simpa using ThreePart.nil
  | cons x xs ih =>
    simp only [List.cons_append] at h
    cases h with | bin1 h' => exact .bin1 (ih h') | bin2 h' => exact .bin2 (ih h') | bin3 h' => exact .bin3 (ih h')

 

private lemma inDPlus_ge_of_le {D : ℝ} {t : List ℝ} (ht : InDPlus D t)
    {i j : ℕ} (hi : i < t.length) (hj : j < t.length) (hij : i ≤ j) : t[j] ≤ t[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact ht.1.rel_getElem_of_lt hi hj hlt
 
theorem inDPlus_two_factor_bound {D : ℝ} {t : List ℝ} (ht : InDPlus D t)
    (k : ℕ) (hk : k < t.length) : (t.take k).sum + 2 * t[k] ≤ D := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h3 := ht.2.2.2 m hk; have hnn := ht.2.1 _ (List.getElem_mem hk); linarith
  · have h2m : 2 * m < t.length := by omega
    have h3 := ht.2.2.2 m h2m; have hle := inDPlus_ge_of_le ht h2m hk (by omega)
    have htake : (t.take (2 * m + 1)).sum = (t.take (2 * m)).sum + t[2 * m] := by
      rw [List.take_succ_eq_append_getElem h2m, List.sum_append, List.sum_singleton]
    linarith
 
theorem inDPlus_seventh_prime_bound {D : ℝ} {t : List ℝ} (ht : InDPlus D t)
    (k : ℕ) (hk6 : 6 ≤ k) (hk : k < t.length) : 9 * t[k] ≤ D := by
  have h6 : 6 < t.length := by omega
  have h3 : (t.take 6).sum + (3 : ℝ) * t[6] ≤ D := by simpa using ht.2.2.2 3 (by omega)
  have htk := inDPlus_ge_of_le ht h6 hk hk6
  have hstep : ∀ j : ℕ, j ≤ 6 → (j : ℝ) * t[6] ≤ (t.take j).sum := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have hjl : j < t.length := by omega
      rw [List.take_succ_eq_append_getElem hjl, List.sum_append, List.sum_singleton]
      have hge := inDPlus_ge_of_le ht hjl h6 (by omega); have hprev := ih (by omega)
      push_cast; linarith
  have hsum : (6 : ℝ) * t[6] ≤ (t.take 6).sum := by simpa using hstep 6 le_rfl
  linarith
private lemma inDPlus_take {D : ℝ} {t : List ℝ} (ht : InDPlus D t) (n : ℕ) : InDPlus D (t.take n) := by
  refine ⟨ht.1.take, fun x hx => ht.2.1 x (List.mem_of_mem_take hx), ?_, ?_⟩
  · have hdrop : 0 ≤ (t.drop n).sum := List.sum_nonneg fun x hx => ht.2.1 x (List.mem_of_mem_drop hx)
    have hsp : (t.take n).sum + (t.drop n).sum = t.sum := by rw [← List.sum_append, List.take_append_drop]
    linarith [ht.2.2.1]
  · intro m hm; rw [List.length_take] at hm
    have h2m_t : 2 * m < t.length := lt_of_lt_of_le hm (Nat.min_le_right _ _)
    have h2m_n : 2 * m < n := lt_of_lt_of_le hm (Nat.min_le_left _ _)
    rw [List.take_take, Nat.min_eq_left h2m_n.le, List.getElem_take]; exact ht.2.2.2 m h2m_t
private lemma inDPlus_pad_zero {D : ℝ} {t : List ℝ} (ht : InDPlus D t) (k : ℕ) :
    InDPlus D (t ++ List.replicate k (0 : ℝ)) := by
  refine ⟨List.pairwise_append.mpr ⟨ht.1, List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun a ha b hb => by rw [(List.mem_replicate.mp hb).2]; exact ht.2.1 a ha⟩,
    fun x hx => (List.mem_append.mp hx).elim (ht.2.1 x) fun h => by rw [(List.mem_replicate.mp h).2],
    by rw [List.sum_append, List.sum_replicate, smul_zero, add_zero]; exact ht.2.2.1, ?_⟩
  intro m hm
  by_cases hlt : 2 * m < t.length
  · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]; exact ht.2.2.2 m hlt
  · have hge : t.length ≤ 2 * m := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge, List.getElem_replicate, List.take_append, List.take_of_length_le hge,
      List.sum_append, List.take_replicate, List.sum_replicate, smul_zero, add_zero]; linarith [ht.2.2.1]

 

 
theorem dplus_greedy_two_bin_closure {D : ℝ} {t : List ℝ} (ht : InDPlus D t)
    {j : ℕ} (hj : j ≤ t.length) {d1 d2 d3 C1 C3 : ℝ} (hp : ThreePart (t.take j) d1 d2 d3)
    (_hd1 : 0 ≤ d1) (_hd2 : 0 ≤ d2) (_hd3 : 0 ≤ d3) (h1 : d1 ≤ C1) (h3 : d3 ≤ C3) (hcap : C1 + C3 = D - d2) :
    ∃ d1' d3', ThreePart t d1' d2 d3' ∧ d1 ≤ d1' ∧ d1' ≤ C1 ∧ d3 ≤ d3' ∧ d3' ≤ C3 := by
  suffices ∀ r : ℕ, ∀ (k : ℕ) (_hk : k ≤ t.length), t.length - k = r →
      ∀ {a1 a3 : ℝ}, ThreePart (t.take k) a1 d2 a3 → a1 ≤ C1 → a3 ≤ C3 →
        ∃ d1' d3', ThreePart t d1' d2 d3' ∧ a1 ≤ d1' ∧ d1' ≤ C1 ∧ a3 ≤ d3' ∧ d3' ≤ C3 from
    this (t.length - j) j hj rfl hp h1 h3
  intro r; induction r with
  | zero =>
    intro k hk hdiff a1 a3 hpk ha1 ha3
    have hkeq : k = t.length := by omega
    rw [hkeq, List.take_length] at hpk; exact ⟨a1, a3, hpk, le_rfl, ha1, le_rfl, ha3⟩
  | succ r ih =>
    intro k hk hdiff a1 a3 hpk ha1 ha3
    have hklt : k < t.length := by omega
    have hx_nn := ht.2.1 _ (List.getElem_mem hklt); have h2f := inDPlus_two_factor_bound ht k hklt; have hsum := hpk.sum_eq
    by_cases hfit1 : a1 + t[k] ≤ C1
    · obtain ⟨d1', d3', hp', hle1, hC1, hle3, hC3⟩ :=
        ih (k + 1) (by omega) (by omega) (by rw [List.take_succ_eq_append_getElem hklt]; exact hpk.snoc1) hfit1 ha3
      exact ⟨d1', d3', hp', by linarith, hC1, hle3, hC3⟩
    · obtain ⟨d1', d3', hp', hle1, hC1, hle3, hC3⟩ :=
        ih (k + 1) (by omega) (by omega) (by rw [List.take_succ_eq_append_getElem hklt]; exact hpk.snoc3) ha1 (by linarith)
      exact ⟨d1', d3', hp', hle1, hC1, by linarith, hC3⟩

 
theorem dplus_greedy_two_bin_closure_c12 {D : ℝ} {t : List ℝ} (ht : InDPlus D t)
    {j : ℕ} (hj : j ≤ t.length) {d1 d2 d3 C1 C2 : ℝ} (hp : ThreePart (t.take j) d1 d2 d3)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (h1 : d1 ≤ C1) (h2 : d2 ≤ C2) (hcap : C1 + C2 = D - d3) :
    ∃ d1' d2', ThreePart t d1' d2' d3 ∧ d1 ≤ d1' ∧ d1' ≤ C1 ∧ d2 ≤ d2' ∧ d2' ≤ C2 := by
  obtain ⟨d1', d2', hp', hle1, hC1, hle2, hC2⟩ :=
    dplus_greedy_two_bin_closure ht hj hp.swap23 hd1 hd3 hd2 h1 h2 hcap
  exact ⟨d1', d2', hp'.swap23, hle1, hC1, hle2, hC2⟩

 

 
theorem dplus_box_polytope_soundness {ν d1 d2 d3 : ℝ}
    (_hν0 : 0 ≤ ν) (_hν1 : ν ≤ 1 / 3) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hd1_le : d1 ≤ ν) (_hsum : d1 + d2 + d3 ≤ 7 / 12)
    (hbox : (d2 ≤ 1 / 6 ∧ d3 ≤ 101 / 300 - ν) ∨ (1 / 6 ≤ d2 ∧ d2 ≤ 37 / 150 ∧ d3 ≤ 7 / 12 - ν - d2) ∨
            (101 / 300 - ν ≤ d3 ∧ d3 ≤ 5 / 12 - ν ∧ d2 ≤ 7 / 12 - ν - d3)) :
    InVersionBPolytope ν d1 d2 d3 := by
  rcases hbox with ⟨h2, h3⟩ | ⟨h2l, h2u, h3⟩ | ⟨h3l, h3u, h2⟩ <;>
    exact ⟨hd1, hd2, hd3, hd1_le, by linarith, by linarith, by linarith⟩

private lemma inBox_of_sum_le {ν d1 d2 d3 : ℝ}
    (h1 : d1 ≤ ν) (h2 : d2 ≤ 37 / 150) (h3 : d3 ≤ 5 / 12 - ν) (hsum : d2 + d3 + ν ≤ 7 / 12) :
    InBox ν d1 d2 d3 := by
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hb2 : 1 / 6 ≤ d2
  · exact Or.inr (Or.inl ⟨hb2, by linarith⟩)
  · by_cases hb3 : 101 / 300 - ν ≤ d3
    · exact Or.inr (Or.inr ⟨hb3, by linarith⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩

private lemma inBox_to_polytope {ν d1 d2 d3 : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hsum : d1 + d2 + d3 ≤ 7 / 12) (hb : InBox ν d1 d2 d3) : InVersionBPolytope ν d1 d2 d3 := by
  obtain ⟨h1, h2u, h3u, h | ⟨h2l, h3⟩ | ⟨h3l, h2⟩⟩ := hb
  · exact dplus_box_polytope_soundness hν0 hν1 hd1 hd2 hd3 h1 hsum (Or.inl h)
  · exact dplus_box_polytope_soundness hν0 hν1 hd1 hd2 hd3 h1 hsum (Or.inr (Or.inl ⟨h2l, h2u, h3⟩))
  · exact dplus_box_polytope_soundness hν0 hν1 hd1 hd2 hd3 h1 hsum (Or.inr (Or.inr ⟨h3l, h3u, h2⟩))

private lemma dplus_small_tail_box_closure {t : List ℝ} (ht : InDPlus (7 / 12) t)
    {ν : ℝ} {j : ℕ} (hj : j ≤ t.length)
    (hsmall : ∀ k, j ≤ k → (hk : k < t.length) → t[k] ≤ 2 / 25)
    {d1 d2 d3 : ℝ} (hp : ThreePart (t.take j) d1 d2 d3) (hb : InBox ν d1 d2 d3) :
    ∃ d1' d2' d3', ThreePart t d1' d2' d3' ∧ InBox ν d1' d2' d3' := by
  suffices ∀ r : ℕ, ∀ (k : ℕ) (_hk : k ≤ t.length), j ≤ k → t.length - k = r →
      ∀ {a1 a2 a3 : ℝ}, ThreePart (t.take k) a1 a2 a3 → InBox ν a1 a2 a3 →
        ∃ d1' d2' d3', ThreePart t d1' d2' d3' ∧ InBox ν d1' d2' d3' from
    this (t.length - j) j hj le_rfl rfl hp hb
  intro r; induction r with
  | zero =>
    intro k hk _ hdiff a1 a2 a3 hpk hbk
    have hkeq : k = t.length := by omega
    rw [hkeq, List.take_length] at hpk; exact ⟨a1, a2, a3, hpk, hbk⟩
  | succ r ih =>
    intro k hk hjk hdiff a1 a2 a3 hpk hbk
    have ⟨ha1_nn, ha2_nn, ha3_nn⟩ := hpk.nonneg fun x hx => ht.2.1 x (List.mem_of_mem_take hx)
    obtain ⟨ha1, ha2u, ha3u, ⟨ha2b, ha3b⟩ | ⟨ha2l, ha3⟩ | ⟨ha3l, ha2⟩⟩ := hbk
    · have hklt : k < t.length := by omega
      have hxk := hsmall k hjk hklt; have h2f := inDPlus_two_factor_bound ht k hklt; have hsum := hpk.sum_eq
      by_cases hfit1 : a1 + t[k] ≤ ν
      · exact ih (k + 1) (by omega) (by omega) (by omega)
          (by rw [List.take_succ_eq_append_getElem hklt]; exact hpk.snoc1) ⟨hfit1, ha2u, ha3u, Or.inl ⟨ha2b, ha3b⟩⟩
      · exact ih (k + 1) (by omega) (by omega) (by omega)
          (by rw [List.take_succ_eq_append_getElem hklt]; exact hpk.snoc2)
          (inBox_of_sum_le ha1 (by linarith) ha3u (by linarith))
    · obtain ⟨d1', d3', hpt, _, hC1, _, hC3⟩ :=
        dplus_greedy_two_bin_closure ht hk hpk ha1_nn ha2_nn ha3_nn ha1 ha3 (by ring)
      exact ⟨d1', a2, d3', hpt, hC1, ha2u, by linarith, Or.inr (Or.inl ⟨ha2l, hC3⟩)⟩
    · obtain ⟨d1', d2', hpt, _, hC1, _, hC2⟩ :=
        dplus_greedy_two_bin_closure_c12 ht hk hpk ha1_nn ha2_nn ha3_nn ha1 ha2 (by ring)
      exact ⟨d1', d2', a3, hpt, hC1, by linarith, ha3u, Or.inr (Or.inr ⟨ha3l, hC2⟩)⟩

 
theorem dplus_case2_loop_closure {t : List ℝ} (ht : InDPlus (7 / 12) t)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) {j : ℕ} (hj6 : 6 ≤ j) (hj : j ≤ t.length)
    {d1 d2 d3 : ℝ} (hp : ThreePart (t.take j) d1 d2 d3)
    (h1 : d1 ≤ ν) (h2 : d2 ≤ 37 / 150) (h3 : d3 ≤ 5 / 12 - ν)
    (hdisj : (d2 ≤ 1 / 6 ∧ d3 ≤ 101 / 300 - ν) ∨ (1 / 6 ≤ d2 ∧ d3 ≤ 7 / 12 - ν - d2) ∨
             (101 / 300 - ν ≤ d3 ∧ d2 ≤ 7 / 12 - ν - d3)) :
    ∃ d1' d2' d3', ThreePart t d1' d2' d3' ∧ InVersionBPolytope ν d1' d2' d3' := by
  have hsmall : ∀ k, j ≤ k → (hk : k < t.length) → t[k] ≤ 2 / 25 := fun k hjk hk => by
    have := inDPlus_seventh_prime_bound ht k (by omega) hk; linarith
  obtain ⟨d1', d2', d3', hpt, hbt⟩ := dplus_small_tail_box_closure ht hj hsmall hp ⟨h1, h2, h3, hdisj⟩
  have ⟨hd1, hd2, hd3⟩ := hpt.nonneg ht.2.1
  exact ⟨d1', d2', d3', hpt, inBox_to_polytope hν0 hν1 hd1 hd2 hd3 (by linarith [hpt.sum_eq, ht.2.2.1]) hbt⟩

 

private lemma dplus_even_step_box {t : List ℝ} (ht : InDPlus (7 / 12) t)
    {ν : ℝ} {m : ℕ} (hm : 2 * m < t.length) {d1 d2 d3 : ℝ}
    (hp : ThreePart (t.take (2 * m)) d1 d2 d3) (hb : InBox ν d1 d2 d3) :
    ∃ d1' d2' d3', ThreePart (t.take (2 * m + 1)) d1' d2' d3' ∧ InBox ν d1' d2' d3' := by
  have h3 := ht.2.2.2 m hm; have h2f := inDPlus_two_factor_bound ht (2 * m) hm; have hsum := hp.sum_eq
  obtain ⟨h1, h2u, h3u, ⟨h2b, h3b⟩ | ⟨h2l, h3b⟩ | ⟨h3l, h2b⟩⟩ := hb
  · by_cases hf1 : d1 + t[2 * m] ≤ ν
    · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc1, hf1, h2u, h3u, Or.inl ⟨h2b, h3b⟩⟩
    · by_cases hf2 : d2 + t[2 * m] ≤ 37 / 150
      · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc2, inBox_of_sum_le h1 hf2 h3u (by linarith)⟩
      · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc3, inBox_of_sum_le h1 h2u (by linarith) (by linarith)⟩
  · by_cases hf1 : d1 + t[2 * m] ≤ ν
    · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc1, hf1, h2u, h3u, Or.inr (Or.inl ⟨h2l, h3b⟩)⟩
    · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc3, h1, h2u, by linarith, Or.inr (Or.inl ⟨h2l, by linarith⟩)⟩
  · by_cases hf1 : d1 + t[2 * m] ≤ ν
    · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc1, hf1, h2u, h3u, Or.inr (Or.inr ⟨h3l, h2b⟩)⟩
    · exact ⟨_, _, _, by rw [List.take_succ_eq_append_getElem hm]; exact hp.snoc2, h1, by linarith, h3u, Or.inr (Or.inr ⟨h3l, by linarith⟩)⟩

private lemma dplus_first_three_box {t : List ℝ} (ht : InDPlus (7 / 12) t) (hlen : 3 ≤ t.length)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) :
    ∃ d1 d2 d3, ThreePart (t.take 3) d1 d2 d3 ∧ InBox ν d1 d2 d3 := by
  open ThreePart in
  have htake2 : ∃ d1 d2 d3, ThreePart (t.take 2) d1 d2 d3 ∧ InBox ν d1 d2 d3 := by
    have h0 : 0 < t.length := by omega
    have h1 : 1 < t.length := by omega
    have htk1 : t.take 1 = [t[0]] := by rw [List.take_succ_eq_append_getElem h0]; rfl
    have htk2 : t.take 2 = [t[0], t[1]] := by rw [List.take_succ_eq_append_getElem h1, htk1]; rfl
    have h3_0 : 3 * t[0] ≤ 7 / 12 := by simpa using ht.2.2.2 0 h0
    have h2_1 : t[0] + 2 * t[1] ≤ 7 / 12 := by simpa [htk1] using inDPlus_two_factor_bound ht 1 h1
    have ht0_ge := inDPlus_ge_of_le ht h0 h1 (by omega)
    rw [htk2]
    by_cases hf0 : t[0] ≤ ν
    · by_cases hf1 : t[0] + t[1] ≤ ν
      · exact ⟨_, _, _, by simpa using bin1 (bin1 nil), hf1, by norm_num, by linarith, Or.inl ⟨by norm_num, by linarith⟩⟩
      · exact ⟨_, _, _, by simpa using bin1 (bin2 nil), inBox_of_sum_le hf0 (by linarith) (by linarith) (by linarith)⟩
    · by_cases hbig0 : 1 / 6 ≤ t[0]
      · by_cases hf1 : t[1] ≤ ν
        · exact ⟨_, _, _, by simpa using bin2 (bin1 nil), inBox_of_sum_le hf1 (by linarith) (by linarith) (by linarith)⟩
        · exact ⟨_, _, _, by simpa using bin2 (bin3 nil), inBox_of_sum_le hν0 (by linarith) (by linarith) (by linarith)⟩
      · by_cases hf1 : t[1] ≤ ν
        · exact ⟨_, _, _, by simpa using bin2 (bin1 nil), hf1, by linarith, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
        · by_cases hf2 : t[0] + t[1] ≤ 37 / 150
          · exact ⟨_, _, _, by simpa using bin2 (bin2 nil), inBox_of_sum_le hν0 hf2 (by linarith) (by linarith)⟩
          · exact ⟨_, _, _, by simpa using bin2 (bin3 nil), inBox_of_sum_le hν0 (by linarith) (by linarith) (by linarith)⟩
  obtain ⟨d1, d2, d3, hp2, hb2⟩ := htake2; exact dplus_even_step_box ht (m := 1) (by omega) hp2 hb2

 
private lemma dplus_four_large_box {t0 t1 t2 t3 ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) (h01 : t1 ≤ t0) (h12 : t2 ≤ t1) (h23 : t3 ≤ t2)
    (h3g : 2 / 25 < t3) (hc0 : 3 * t0 ≤ 7 / 12) (hc2 : t0 + t1 + 3 * t2 ≤ 7 / 12) :
    ∃ d1 d2 d3, ThreePart [t0, t1, t2, t3] d1 d2 d3 ∧ InBox ν d1 d2 d3 := by
  open ThreePart in
  have mk : ∀ {a b c : ℝ}, ThreePart [t0, t1, t2, t3] a b c → a ≤ ν → b ≤ 37 / 150 → c ≤ 5 / 12 - ν →
      b + c + ν ≤ 7 / 12 → ∃ d1 d2 d3, ThreePart [t0, t1, t2, t3] d1 d2 d3 ∧ InBox ν d1 d2 d3 :=
    fun hp h1 h2 h3 hs => ⟨_, _, _, hp, inBox_of_sum_le h1 h2 h3 hs⟩
  by_cases h1 : t0 + t1 + t2 + t3 ≤ ν
  · exact mk (by simpa [add_assoc] using bin1 (bin1 (bin1 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h2 : t1 + t2 + t3 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin1 (bin1 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h3 : t0 + t1 ≤ ν
  · exact mk (by simpa [add_assoc] using bin1 (bin1 (bin2 (bin2 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h4 : t2 + t3 ≤ ν
  · by_cases h4a : t0 + t3 ≤ ν
    · exact mk (by simpa [add_assoc] using bin1 (bin2 (bin3 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases h4b : t1 + t2 ≤ ν
    · exact mk (by simpa [add_assoc] using bin2 (bin1 (bin1 (bin3 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases h4c : t1 + t3 ≤ ν
    · exact mk (by simpa [add_assoc] using bin2 (bin1 (bin3 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases h4d : t0 + t1 + ν ≤ 7 / 12
    · exact mk (by simpa [add_assoc] using bin2 (bin3 (bin1 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact mk (by simpa [add_assoc] using bin1 (bin2 (bin3 (bin3 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h5 : t0 ≤ ν
  · exact mk (by simpa [add_assoc] using bin1 (bin3 (bin2 (bin2 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h6 : t3 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin3 (bin3 (bin1 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h7 : t0 ≤ 1 / 6
  · exact mk (by simpa [add_assoc] using bin3 (bin3 (bin2 (bin2 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact mk (by simpa [add_assoc] using bin2 (bin3 (bin3 (bin3 nil)))) (by linarith) (by linarith) (by linarith) (by linarith)

 
private lemma dplus_six_large_box {t0 t1 t2 t3 t4 t5 ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) (h01 : t1 ≤ t0) (h12 : t2 ≤ t1) (h23 : t3 ≤ t2)
    (h34 : t4 ≤ t3) (h45 : t5 ≤ t4) (h5g : 2 / 25 < t5) (hc4 : t0 + t1 + t2 + t3 + 3 * t4 ≤ 7 / 12) :
    ∃ d1 d2 d3, ThreePart [t0, t1, t2, t3, t4, t5] d1 d2 d3 ∧ InBox ν d1 d2 d3 := by
  open ThreePart in
  have mk : ∀ {a b c : ℝ}, ThreePart [t0, t1, t2, t3, t4, t5] a b c → a ≤ ν → b ≤ 37 / 150 → c ≤ 5 / 12 - ν →
      b + c + ν ≤ 7 / 12 → ∃ d1 d2 d3, ThreePart [t0, t1, t2, t3, t4, t5] d1 d2 d3 ∧ InBox ν d1 d2 d3 :=
    fun hp h1 h2 h3 hs => ⟨_, _, _, hp, inBox_of_sum_le h1 h2 h3 hs⟩
  by_cases h1 : t2 + t3 + t4 + t5 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin2 (bin1 (bin1 (bin1 (bin1 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h2 : t0 + t1 + t2 ≤ ν
  · exact mk (by simpa [add_assoc] using bin1 (bin1 (bin1 (bin2 (bin2 (bin3 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h3 : t3 + t4 + t5 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin2 (bin3 (bin1 (bin1 (bin1 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h4 : t0 + t1 ≤ ν
  · exact mk (by simpa [add_assoc] using bin1 (bin1 (bin2 (bin2 (bin3 (bin3 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h5 : t4 + t5 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin2 (bin3 (bin3 (bin1 (bin1 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h6 : t5 ≤ ν
  · exact mk (by simpa [add_assoc] using bin2 (bin2 (bin3 (bin3 (bin3 (bin1 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact mk (by simpa [add_assoc] using bin2 (bin2 (bin3 (bin3 (bin3 (bin3 nil)))))) (by linarith) (by linarith) (by linarith) (by linarith)

 
theorem dplus_lemma53_first_six_primes {t : List ℝ} (ht : InDPlus (7 / 12) t)
    (hlen : t.length ≤ 6) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) :
    ∃ d1 d2 d3, ThreePart t d1 d2 d3 ∧ d1 ≤ ν ∧ d2 ≤ 37 / 150 ∧ d3 ≤ 5 / 12 - ν ∧
      ((d2 ≤ 1 / 6 ∧ d3 ≤ 101 / 300 - ν) ∨ (1 / 6 ≤ d2 ∧ d3 ≤ 7 / 12 - ν - d2) ∨
       (101 / 300 - ν ≤ d3 ∧ d2 ≤ 7 / 12 - ν - d3)) := by
  let u : List ℝ := t ++ List.replicate (6 - t.length) (0 : ℝ)
  have hu : InDPlus (7 / 12) u := inDPlus_pad_zero ht (6 - t.length)
  have hulen : u.length = 6 := by simp [u]; omega
  suffices ∃ d1 d2 d3, ThreePart u d1 d2 d3 ∧ InBox ν d1 d2 d3 by
    obtain ⟨d1, d2, d3, hpu, hbu⟩ := this; exact ⟨d1, d2, d3, ThreePart.append_replicate_zero_inv hpu, hbu⟩
  match hu_eq : u with
  | [t0, t1, t2, t3, t4, t5] =>
    have h01 : t1 ≤ t0 := inDPlus_ge_of_le hu (i := 0) (j := 1) (by simp) (by simp) (by omega)
    have h12 : t2 ≤ t1 := inDPlus_ge_of_le hu (i := 1) (j := 2) (by simp) (by simp) (by omega)
    have h23 : t3 ≤ t2 := inDPlus_ge_of_le hu (i := 2) (j := 3) (by simp) (by simp) (by omega)
    have h34 : t4 ≤ t3 := inDPlus_ge_of_le hu (i := 3) (j := 4) (by simp) (by simp) (by omega)
    have h45 : t5 ≤ t4 := inDPlus_ge_of_le hu (i := 4) (j := 5) (by simp) (by simp) (by omega)
    have hc0 : 3 * t0 ≤ 7 / 12 := by simpa using hu.2.2.2 0 (by simp)
    have hc2 : t0 + t1 + 3 * t2 ≤ 7 / 12 := by simpa [add_assoc] using hu.2.2.2 1 (by simp)
    have hc4 : t0 + t1 + t2 + t3 + 3 * t4 ≤ 7 / 12 := by simpa [add_assoc] using hu.2.2.2 2 (by simp)
    by_cases ht3 : t3 ≤ 2 / 25
    · obtain ⟨d1, d2, d3, hp3, hb3⟩ := dplus_first_three_box hu (by simp) hν0 hν1
      exact dplus_small_tail_box_closure hu (j := 3) (by simp)
        (fun k hk3 hkl => le_trans (inDPlus_ge_of_le hu (i := 3) (j := k) (by simp) hkl hk3) ht3) hp3 hb3
    · by_cases ht5 : t5 ≤ 2 / 25
      · obtain ⟨d1, d2, d3, hp4, hb4⟩ := dplus_four_large_box hν0 hν1 h01 h12 h23 (lt_of_not_ge ht3) hc0 hc2
        obtain ⟨d1', d2', d3', hp5, hb5⟩ := dplus_even_step_box hu (m := 2) (by simp) hp4 hb4
        exact dplus_small_tail_box_closure hu (j := 5) (by simp)
          (fun k hk5 hkl => le_trans (inDPlus_ge_of_le hu (i := 5) (j := k) (by simp) hkl hk5) ht5) hp5 hb5
      · exact dplus_six_large_box hν0 hν1 h01 h12 h23 h34 h45 (lt_of_not_ge ht5) hc4
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hulen

 


 
theorem dplus_7_12_full_arbitrary_length_theorem {t : List ℝ} (ht : InDPlus (7 / 12) t)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 3) :
    ∃ d1 d2 d3, ThreePart t d1 d2 d3 ∧ InVersionBPolytope ν d1 d2 d3 := by
  by_cases hlen : t.length ≤ 6
  · obtain ⟨d1, d2, d3, hp, h1, h2, h3, hdisj⟩ := dplus_lemma53_first_six_primes ht hlen hν0 hν1
    have ⟨hd1, hd2, hd3⟩ := hp.nonneg ht.2.1
    exact ⟨d1, d2, d3, hp, inBox_to_polytope hν0 hν1 hd1 hd2 hd3 (by linarith [hp.sum_eq, ht.2.2.1]) ⟨h1, h2, h3, hdisj⟩⟩
  · have hlen6 : 6 ≤ t.length := by omega
    obtain ⟨d1, d2, d3, hp, h1, h2, h3, hdisj⟩ :=
      dplus_lemma53_first_six_primes (inDPlus_take ht 6) (List.length_take_le 6 t) hν0 hν1
    exact dplus_case2_loop_closure ht hν0 hν1 le_rfl hlen6 hp h1 h2 h3 hdisj


 
theorem dplus_7_12_sharp_six_prime_obstruction {ε : ℝ} (hε : 0 < ε) :
    let D : ℝ := 7 / 12 + ε; let t : List ℝ := List.replicate 6 (D / 7)
    InDPlus D t ∧ ¬ ∃ d1 d2 d3, ThreePart t d1 d2 d3 ∧ 0 ≤ d1 ∧ d1 ≤ 1 / 3 ∧
      2 * (1 / 3 : ℝ) + d2 + 2 * d3 ≤ 1 ∧
      2 * ((7 : ℝ) / 64) * (2 * (1 / 3 : ℝ) + 2 * d3 - d2) + (2 * (1 / 3 : ℝ) + 5 * d2 + 2 * d3) ≤ 2 := by
  intro D t; have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    fun x hx => by rw [(List.mem_replicate.mp hx).2]; positivity, by simp [t, D]; linarith, ?_⟩, ?_⟩
  · intro m hm
    have hm_lt : m < 3 := by simp [t] at hm; omega
    rw [List.take_replicate, List.sum_replicate, List.getElem_replicate, show min (2 * m) 6 = 2 * m by omega, nsmul_eq_mul]
    have hm_r : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
    have hD7 : 0 < D / 7 := by positivity
    push_cast; nlinarith
  · rintro ⟨d1, d2, d3, hp, _, hd1_le, hdiag, hreg⟩
    obtain ⟨n1, n2, n3, hsum, rfl, rfl, rfl⟩ := ThreePart.replicate_counts hp
    have hx_gt : (1 / 12 : ℝ) < D / 7 := by dsimp [D]; linarith
    have hn1_le : n1 ≤ 3 := by
      by_contra hgt; have h4 : (4 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast (by omega : 4 ≤ n1)
      nlinarith
    have hn3_eq : n3 = 0 := by
      by_contra hne; have h4 : (4 : ℝ) ≤ (n2 : ℝ) + 2 * (n3 : ℝ) := by exact_mod_cast (by omega : 4 ≤ n2 + 2 * n3)
      nlinarith
    have hn2_ge : (3 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n2)
    have hd2_ge : (1 / 4 : ℝ) < (n2 : ℝ) * (D / 7) := by nlinarith
    rw [hn3_eq] at hreg; simp only [Nat.cast_zero, zero_mul] at hreg; linarith

end SieveParity.DPlusSevenTwelfths


namespace SieveParity.DPlusSevenTwelfths

private theorem ThreePart.toLists {t : List ℝ} {d₁ d₂ d₃ : ℝ} (h : ThreePart t d₁ d₂ d₃) :
    ∃ a b c : List ℝ, List.Perm t (a ++ b ++ c) ∧ a.sum = d₁ ∧ b.sum = d₂ ∧ c.sum = d₃ := by
  induction h with
  | nil => exact ⟨[], [], [], List.Perm.refl [], rfl, rfl, rfl⟩
  | @bin1 x _ _ _ _ _ ih =>
      obtain ⟨a, b, c, hp, ha, hb, hc⟩ := ih
      exact ⟨x :: a, b, c, hp.cons x, by simp [ha], hb, hc⟩
  | @bin2 x _ _ _ _ _ ih =>
      obtain ⟨a, b, c, hp, ha, hb, hc⟩ := ih
      have hx : List.Perm (a ++ x :: (b ++ c)) (x :: (a ++ b ++ c)) := by
        simpa only [List.append_assoc] using
          (List.perm_middle (a := x) (l₁ := a) (l₂ := b ++ c))
      refine ⟨a, x :: b, c, (hp.cons x).trans ?_, ha, by simp [hb], hc⟩
      simpa only [List.append_assoc, List.cons_append] using hx.symm
  | @bin3 x _ _ _ _ _ ih =>
      obtain ⟨a, b, c, hp, ha, hb, hc⟩ := ih
      have hx : List.Perm ((a ++ b) ++ x :: c) (x :: (a ++ b ++ c)) := List.perm_middle
      exact ⟨a, b, x :: c, (hp.cons x).trans hx.symm, ha, hb, by simp [hc]⟩

theorem dplus_seven_twelfths_partition_lists (t : List ℝ) (ht : InDPlus (7 / 12) t)
    (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1 / 3) :
    ∃ a b c : List ℝ, List.Perm t (a ++ b ++ c) ∧ InVersionBPolytope ν a.sum b.sum c.sum := by
  obtain ⟨d₁, d₂, d₃, hd, hpoly⟩ := dplus_7_12_full_arbitrary_length_theorem ht hν₀ hν₁
  obtain ⟨a, b, c, hp, rfl, rfl, rfl⟩ := hd.toLists
  exact ⟨a, b, c, hp, hpoly⟩

end SieveParity.DPlusSevenTwelfths
