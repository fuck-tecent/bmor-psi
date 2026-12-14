import Mathlib

theorem VaughanAux.dvd_pair (n d e : ℕ) (hn : n ≠ 0) :
    (d ∣ n ∧ n ≠ 0) ∧ (e ∣ n / d ∧ n / d ≠ 0) ↔ d * e ∣ n := by
  constructor
  · rintro ⟨⟨hd, -⟩, he, -⟩
    obtain ⟨k, rfl⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left k hd0] at he
    exact Nat.mul_dvd_mul_left d he
  · intro h
    obtain ⟨k, hk⟩ := h
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [zero_mul, zero_mul] at hk
      exact hn hk)
    have hnd : n / d = e * k := by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd0]
    refine ⟨⟨⟨e * k, by rw [hk, mul_assoc]⟩, hn⟩, ⟨k, hnd⟩, ?_⟩
    rw [hnd]
    intro h0
    apply hn
    rw [hk, mul_assoc, h0, mul_zero]

theorem VaughanAux.div_ne_zero (n a : ℕ) (hn : n ≠ 0) (ha : a ∣ n) : n / a ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ha)
    (Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hn))).ne'

theorem Conjectures.Goldbach.ExploreVaughanIdentityExactFiniteDecomposition : (letI := Classical.propDecidable;
∀ (U V n : ℕ) (Λ μ : ℕ → ℝ),
  1 ≤ U → 1 ≤ V → U < n →
  (∀ k : ℕ, 1 ≤ k → (∑ d ∈ k.divisors, μ d) = if k = 1 then 1 else 0) →
  let L : ℕ → ℝ := fun m => ∑ d ∈ m.divisors, Λ d;
  Λ n =
    (∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d)) -
    (∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a)) -
    (∑ m ∈ n.divisors.filter (fun m : ℕ => U < m ∧ V < n / m),
      Λ m * (∑ d ∈ (n / m).divisors.filter (fun d : ℕ => d ≤ V), μ d))) := by
  intro U V n Λ μ hU hV hUn hμ L
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have hnU : ¬ n ≤ U := by omega
  have hV1 : ¬ V < 1 := by omega
  have hμ1 : μ 1 = 1 := by
    have h := hμ 1 le_rfl
    rw [Nat.divisors_one, Finset.sum_singleton, if_pos rfl] at h
    exact h
  letI : (a : Prop) → Decidable a := Classical.propDecidable
  have hA : (∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d)) =
      ∑ e ∈ n.divisors, Λ e * ∑ d ∈ (n / e).divisors.filter (fun d : ℕ => d ≤ V), μ d := by
    simp only [L, Finset.mul_sum]
    refine (Finset.sum_comm' (t' := n.divisors)
      (s' := fun e => (n / e).divisors.filter (fun d : ℕ => d ≤ V)) ?_).trans
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_comm _ _)
    intro d e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have h1 := VaughanAux.dvd_pair n d e hn0
    have h2 := VaughanAux.dvd_pair n e d hn0
    rw [mul_comm e d] at h2
    constructor
    · rintro ⟨⟨hdn, hdV⟩, hen⟩
      obtain ⟨a, b⟩ := h2.mpr (h1.mp ⟨hdn, hen⟩)
      exact ⟨⟨b, hdV⟩, a⟩
    · rintro ⟨⟨hdn, hdV⟩, hen⟩
      obtain ⟨a, b⟩ := h1.mpr (h2.mp ⟨hen, hdn⟩)
      exact ⟨⟨a, hdV⟩, b⟩
  have hB : (∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V),
      Λ a * μ (c / a)) =
      ∑ e ∈ n.divisors.filter (fun e : ℕ => e ≤ U),
        Λ e * ∑ d ∈ (n / e).divisors.filter (fun d : ℕ => d ≤ V), μ d := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 / x.2⟩) (fun y _ => ⟨y.1 * y.2, y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨hcn, -⟩, ⟨hac, -⟩, haU, hcaV⟩ := h
      have han : a ∣ n := hac.trans hcn
      exact ⟨⟨⟨han, hn0⟩, haU⟩, ⟨Nat.div_dvd_div hac hcn, VaughanAux.div_ne_zero n a hn0 han⟩,
        hcaV⟩
    · rintro ⟨e, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨⟨hen, -⟩, heU⟩, ⟨hdne, hne0⟩, hdV⟩ := h
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos hen hnpos
      have hed : e * d ∣ n := (VaughanAux.dvd_pair n e d hn0).mp ⟨⟨hen, hn0⟩, hdne, hne0⟩
      refine ⟨⟨hed, hn0⟩, ⟨dvd_mul_right e d, (Nat.pos_of_dvd_of_pos hed hnpos).ne'⟩, heU, ?_⟩
      rw [Nat.mul_div_cancel_left d hepos]
      exact hdV
    · rintro ⟨c, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h
      exact Sigma.ext (Nat.mul_div_cancel' h.2.1.1) HEq.rfl
    · rintro ⟨e, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos h.1.1.1 hnpos
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left d hepos))
    · rintro ⟨c, a⟩ _
      rfl
  rw [hA, hB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem n (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)]
  · rw [Nat.div_self hnpos, if_neg hnU, if_neg (fun h => hV1 h.2), Nat.divisors_one,
      Finset.filter_singleton, if_pos hV, Finset.sum_singleton, hμ1]
    ring
  · intro e he hne
    have he' := Nat.mem_divisors.mp he
    split_ifs with h1 h2 h2
    · exact absurd h2.1 (not_lt.mpr h1)
    · ring
    · ring
    · have hUe : U < e := not_le.mp h1
      have hle : n / e ≤ V := not_lt.mp (fun h => h2 ⟨hUe, h⟩)
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos he'.1 hnpos
      have hk1 : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hnpos he'.1) hepos
      have hk_ne : n / e ≠ 1 := by
        intro h
        have hc := Nat.mul_div_cancel' he'.1
        rw [h, mul_one] at hc
        exact hne hc
      have hM0 : ∑ d ∈ (n / e).divisors.filter (fun d : ℕ => d ≤ V), μ d = 0 := by
        rw [Finset.filter_true_of_mem (fun d hd =>
            (Nat.le_of_dvd hk1 (Nat.dvd_of_mem_divisors hd)).trans hle),
          hμ (n / e) hk1, if_neg hk_ne]
      rw [hM0]
      ring
