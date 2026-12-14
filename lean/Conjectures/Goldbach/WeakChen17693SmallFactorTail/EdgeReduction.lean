import Mathlib

namespace WeakChen17693

open Finset
open scoped Classical

theorem semiprime_ordered_unique
    {r1 q1 r2 q2 : ℕ}
    (hr1 : r1.Prime) (_hq1 : q1.Prime) (h1 : r1 < q1)
    (hr2 : r2.Prime) (hq2 : q2.Prime) (h2 : r2 < q2)
    (heq : r1 * q1 = r2 * q2) :
    r1 = r2 ∧ q1 = q2 := by
  have hdvd : r1 ∣ r2 * q2 := ⟨q1, heq.symm⟩
  rcases hr1.dvd_mul.mp hdvd with h_r2 | h_q2
  · have h_eq_r : r1 = r2 := ((hr2.dvd_iff_eq hr1.ne_one).mp h_r2).symm
    subst h_eq_r
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hr1.pos heq⟩
  · have h_eq_q : q2 = r1 := (hq2.dvd_iff_eq hr1.ne_one).mp h_q2
    subst h_eq_q
    have hgt : r2 * q2 < q2 * q1 := by
      calc r2 * q2 < q2 * q2 := Nat.mul_lt_mul_of_pos_right h2 hr1.pos
        _ < q2 * q1 := Nat.mul_lt_mul_of_pos_left h1 hr1.pos
    omega

theorem card_square_complement_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun p => p.Prime ∧
      ∃ r : ℕ, r.Prime ∧ N = p + r * r)).card ≤ Nat.sqrt N + 1 := by
  let S := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ N = p + r * r)
  have hsub : S ⊆ (Finset.range (Nat.sqrt N + 1)).image (fun r => N - r * r) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2.2 with ⟨r, _, hN⟩
    refine Finset.mem_image.mpr ⟨r, ?_, ?_⟩
    · refine Finset.mem_range.mpr ?_
      have hr2 : r * r ≤ N := by omega
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hr2)
    · omega
  calc S.card
      ≤ ((Finset.range (Nat.sqrt N + 1)).image (fun r => N - r * r)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.sqrt N + 1)).card := Finset.card_image_le
    _ = Nat.sqrt N + 1 := Finset.card_range _

theorem noncoprime_semiprime_mem_primeFactors
    {N p r q : ℕ} (hN0 : N ≠ 0) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (heq : N = p + r * q) (hnc : ¬ Nat.Coprime (r * q) N) :
    p ∈ N.primeFactors := by
  have hnc_or : ¬ Nat.Coprime r N ∨ ¬ Nat.Coprime q N := by
    by_cases hrN : Nat.Coprime r N
    · right
      intro hqN
      exact hnc (hrN.mul_left hqN)
    · exact Or.inl hrN
  rcases hnc_or with hrN | hqN
  · have hr_dvd_N : r ∣ N := by
      by_contra hnd
      exact hrN (hr.coprime_iff_not_dvd.mpr hnd)
    have hr_dvd_N' : r ∣ p + r * q := heq ▸ hr_dvd_N
    have hr_dvd_p : r ∣ p := (Nat.dvd_add_iff_left (dvd_mul_right r q)).mpr hr_dvd_N'
    have hpr : p = r := (hp.dvd_iff_eq hr.ne_one).mp hr_dvd_p
    subst hpr
    exact Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_N, hN0⟩
  · have hq_dvd_N : q ∣ N := by
      by_contra hnd
      exact hqN (hq.coprime_iff_not_dvd.mpr hnd)
    have hq_dvd_N' : q ∣ p + r * q := heq ▸ hq_dvd_N
    have hq_dvd_p : q ∣ p := (Nat.dvd_add_iff_left (dvd_mul_left q r)).mpr hq_dvd_N'
    have hpq : p = q := (hp.dvd_iff_eq hq.ne_one).mp hq_dvd_p
    subst hpq
    exact Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_N, hN0⟩

theorem zmod_mul_ne_of_prime_gt
    {N p r q l : ℕ} (hp : p.Prime) (hl1 : 1 < l) (hlp : l < p) (heq : N = p + r * q) :
    (r : ZMod l) * (q : ZMod l) ≠ (N : ZMod l) := by
  intro hmod
  have hsub : ((r * q : ℕ) : ZMod l) = (N : ZMod l) := by
    push_cast
    exact hmod
  have hN_cast : (N : ZMod l) = (p : ZMod l) + ((r * q : ℕ) : ZMod l) := by
    rw [heq]
    push_cast
    ring
  have hp_zmod : (p : ZMod l) = 0 := by
    calc (p : ZMod l)
        = ((p : ZMod l) + ((r * q : ℕ) : ZMod l)) - ((r * q : ℕ) : ZMod l) := by ring
      _ = (N : ZMod l) - (N : ZMod l) := by rw [← hN_cast, hsub]
      _ = 0 := sub_self _
  have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp hp_zmod
  rcases hp.eq_one_or_self_of_dvd l hdvd with rfl | rfl <;> omega

end WeakChen17693
