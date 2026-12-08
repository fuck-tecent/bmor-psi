import Mathlib

namespace DyadicOddCharacterPairProjectionAux

lemma aux_star (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {u : ZMod N} (hu : IsUnit u) :
    star (χ u) = χ u⁻¹ := by
  rw [MulChar.star_apply', MulChar.inv_apply]
  congr 1
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]

lemma neg_eq_iff (N p q : ℕ) [NeZero N] (hp1 : 1 ≤ p) (hpN : p < N) (hq1 : 1 ≤ q) (hqN : q < N) :
    (-(q : ZMod N) = (p : ZMod N)) ↔ q = N - p := by
  constructor
  · intro h
    have h0 : ((p + q : ℕ) : ZMod N) = 0 := by push_cast; rw [← h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨c, hc⟩ := h0
    have hc1 : c < 2 := by
      by_contra hc2; push Not at hc2
      have : N * 2 ≤ N * c := Nat.mul_le_mul_left N hc2
      omega
    interval_cases c <;> omega
  · intro h
    subst h
    rw [Nat.cast_sub hpN.le, ZMod.natCast_self]; ring

end DyadicOddCharacterPairProjectionAux

open DyadicOddCharacterPairProjectionAux in
theorem Conjectures.Goldbach.DyadicOddCharacterPairProjectionV2 : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], (∃ k : ℕ, 1 ≤ k ∧ N = 2^k) →
      ∀ a b : ℕ → ℂ,
        let I := (Finset.Ico 1 N).filter Odd
        (∑ p ∈ I, a p * b (N-p)) =
          (∑ χ : DirichletCharacter ℂ N,
            (∑ p ∈ I, a p * χ (p : ZMod N)) *
            (∑ q ∈ I, b q * star (χ (-(q : ZMod N))))) / (N.totient : ℂ)) := by
  classical
  intro N _ hN a b I
  obtain ⟨k, hk, hNk⟩ := hN
  have hmem : ∀ p ∈ I, 1 ≤ p ∧ p < N ∧ Odd p := by
    intro p hp
    simp only [I, Finset.mem_filter, Finset.mem_Ico] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hunit : ∀ p ∈ I, IsUnit (p : ZMod N) := by
    intro p hp
    rw [ZMod.isUnit_iff_coprime, hNk]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (hmem p hp).2.2)
  have htot : (N.totient : ℂ) ≠ 0 := by
    have : 0 < N.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast this.ne'
  have key : ∀ p ∈ I, ∀ q ∈ I,
      (∑ χ : DirichletCharacter ℂ N, (a p * χ (p : ZMod N)) * (b q * star (χ (-(q : ZMod N))))) =
        if q = N - p then a p * b q * N.totient else 0 := by
    intro p hp q hq
    have hu : IsUnit (-(q : ZMod N)) := (hunit q hq).neg
    have : ∀ χ : DirichletCharacter ℂ N, (a p * χ (p : ZMod N)) * (b q * star (χ (-(q : ZMod N)))) =
        a p * b q * (χ (-(q : ZMod N))⁻¹ * χ (p : ZMod N)) := by
      intro χ; rw [aux_star N χ hu]; ring
    simp only [this, ← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    obtain ⟨hp1, hpN, _⟩ := hmem p hp
    obtain ⟨hq1, hqN, _⟩ := hmem q hq
    simp only [neg_eq_iff N p q hp1 hpN hq1 hqN]
    split_ifs <;> ring
  have hNp : ∀ p ∈ I, N - p ∈ I := by
    intro p hp
    obtain ⟨hp1, hpN, hpo⟩ := hmem p hp
    simp only [I, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hNe : Even N := by rw [hNk]; exact (Nat.even_pow' (by omega)).mpr even_two
    exact Nat.Even.sub_odd hpN.le hNe hpo
  rw [eq_div_iff htot]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun q hq => key p hp q hq)]
  rw [Finset.sum_ite_eq' I (N - p), if_pos (hNp p hp)]
