import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LargeSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Number of primes in (P1, P2] coprime to q. -/
def coprimePrimeCount (P₁ P₂ q : ℕ) : ℕ :=
  ((Finset.Icc (P₁ + 1) P₂).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q)).card

/-- Number of prime pairs (p1, p2) in (P1, P2]^2 coprime to q with p2 = u * p1 mod q. -/
def primePairCount (P₁ P₂ q u : ℕ) : ℕ :=
  let Pset := (Finset.Icc (P₁ + 1) P₂).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q)
  ((Pset ×ˢ Pset).filter (fun pq => (pq.2 : ZMod q) = (u : ZMod q) * (pq.1 : ZMod q))).card

/-- Cardinality of DirichletCharacter ℂ q equals Nat.totient q for q >= 1. -/
private lemma card_dirichletChar_eq_totient {q : ℕ} [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
  have hsum := DirichletCharacter.sum_characters_eq ℂ (n := q) (1 : ZMod q)
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum
  exact_mod_cast hsum

/-- Parseval identity for primePairCount mod q over u in (range q).filter (Coprime · q). -/
lemma primePairCount_l2_identity (P₁ P₂ q : ℕ) (hq : 1 ≤ q) :
    (∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((primePairCount P₁ P₂ q u : ℝ) -
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2) =
      (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, χ (p : ZMod q)‖ ^ 4) := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
  let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _
  have hbij_u : (∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((primePairCount P₁ P₂ q u : ℝ) -
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2) =
      ∑ u : (ZMod q)ˣ,
        ((primePairCount P₁ P₂ q (u : ZMod q).val : ℝ) -
          ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt (u : ZMod q), (ZMod.isUnit_iff_coprime _ q).mp (by simp)⟩
    · intro u₁ _ u₂ _ h
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (u₁ : ZMod q), ← ZMod.natCast_zmod_val (u₂ : ZMod q), h]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
      refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
      simpa using ZMod.val_natCast_of_lt hr.1
    · intro _ _; rfl
  rw [hbij_u]
  set Pset := (Finset.Icc (P₁ + 1) P₂).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q)
  set S_χ : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, χ (p : ZMod q)
  have hS_eq : ∀ χ : DirichletCharacter ℂ q, S_χ χ = ∑ p ∈ Pset, χ (p : ZMod q) := by
    intro χ
    dsimp only [S_χ, Pset]
    have hfilt : (Finset.Icc (P₁ + 1) P₂).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q) =
        ((Finset.Icc (P₁ + 1) P₂).filter Nat.Prime).filter (fun p => Nat.Coprime p q) := by
      ext p; simp [and_assoc]
    symm
    rw [hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    by_cases hcp : Nat.Coprime p q
    · rw [if_pos hcp]
    · rw [if_neg hcp]
      exact (MulChar.map_nonunit χ (fun hu => hcp ((ZMod.isUnit_iff_coprime p q).mp hu))).symm
  have hS_one : S_χ 1 = (coprimePrimeCount P₁ P₂ q : ℂ) := by
    rw [hS_eq 1]
    have hconst : ∀ p ∈ Pset, (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1 := by
      intro p hp
      simp only [Pset, Finset.mem_filter] at hp
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr hp.2.2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hchar_norm1 : ∀ (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ),
      starRingEnd ℂ (χ (u : ZMod q)) = χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    intro χ u
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hunit_norm : ‖χ (u : ZMod q)‖ = 1 := by
      have hnp : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos_card : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hlt hnn hpos_card.ne'
        rw [one_pow] at this; linarith
      · have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hgt (by norm_num) hpos_card.ne'
        rw [one_pow] at this; linarith
    have hmul1 : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit_norm]; norm_num
    have hmul2 : χ (u : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hne0 : χ (u : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne0 (hmul1.trans hmul2.symm)
  have hfourier : ∀ u : (ZMod q)ˣ,
      ((primePairCount P₁ P₂ q (u : ZMod q).val : ℝ) -
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ) : ℂ) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have hN_eq : (primePairCount P₁ P₂ q (u : ZMod q).val : ℂ) =
        (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) := by
      have hphiC : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
      rw [one_div, eq_inv_mul_iff_mul_eq₀ hphiC]
      have hnorm_exp : ∀ χ : DirichletCharacter ℂ q,
          χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) =
            ∑ pq ∈ Pset ×ˢ Pset, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) *
              (χ (pq.2 : ZMod q) * starRingEnd ℂ (χ (pq.1 : ZMod q))) := by
        intro χ
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hS_eq χ, map_sum,
          Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p1 _
        rw [Finset.mul_sum]
      have hsum_swap : ∑ χ : DirichletCharacter ℂ q,
          χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) =
          ∑ pq ∈ Pset ×ˢ Pset, ∑ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (χ (pq.2 : ZMod q) * starRingEnd ℂ (χ (pq.1 : ZMod q))) := by
        rw [Finset.sum_congr rfl (fun χ _ => hnorm_exp χ), Finset.sum_comm]
      rw [hsum_swap]
      have hinner : ∀ pq ∈ Pset ×ˢ Pset,
          (∑ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (χ (pq.2 : ZMod q) * starRingEnd ℂ (χ (pq.1 : ZMod q)))) =
          if (pq.2 : ZMod q) = (u : ZMod q) * (pq.1 : ZMod q) then (Nat.totient q : ℂ) else 0 := by
        intro pq hpq
        simp only [Pset, Finset.mem_product, Finset.mem_filter] at hpq
        rcases (ZMod.isUnit_iff_coprime pq.1 q).mpr hpq.1.2.2 with ⟨v1, hv1⟩
        rcases (ZMod.isUnit_iff_coprime pq.2 q).mpr hpq.2.2.2 with ⟨v2, hv2⟩
        rw [← hv1, ← hv2]
        have hrew : ∀ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (χ (v2 : ZMod q) * starRingEnd ℂ (χ (v1 : ZMod q))) =
            χ ((u⁻¹ * v2 * v1⁻¹ : (ZMod q)ˣ) : ZMod q) := by
          intro χ
          rw [hchar_norm1 χ v1, ← map_mul, ← map_mul, Units.val_mul, Units.val_mul, mul_assoc]
        rw [Finset.sum_congr rfl (fun χ _ => hrew χ), DirichletCharacter.sum_characters_eq ℂ]
        have hiff : ((u⁻¹ * v2 * v1⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 ↔ (v2 : ZMod q) = (u : ZMod q) * (v1 : ZMod q) := by
          constructor
          · intro h
            have hu_eq : u⁻¹ * v2 * v1⁻¹ = 1 := Units.ext h
            have hv2_eq : v2 = u * v1 := by
              calc v2 = u * (u⁻¹ * v2 * v1⁻¹) * v1 := by group
                _ = u * 1 * v1 := by rw [hu_eq]
                _ = u * v1 := by group
            rw [hv2_eq, Units.val_mul]
          · intro h
            have hv2_eq : v2 = u * v1 := Units.ext (by rwa [Units.val_mul])
            rw [hv2_eq]; simp
        by_cases hc : (v2 : ZMod q) = (u : ZMod q) * (v1 : ZMod q)
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc),
              ite_eq_right_iff.mpr (fun h => absurd h hc)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      unfold primePairCount
      simp only [ZMod.natCast_zmod_val, mul_comm]; rfl
    have hsplit_one : (∑ χ : DirichletCharacter ℂ q,
        χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ)) =
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2 : ℂ) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) := by
      have herase : (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 =
          (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) := by
        ext χ; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), herase]
      congr 1
      rw [MulChar.one_apply (u⁻¹).isUnit, one_mul, hS_one, Complex.norm_natCast]
      push_cast; rfl
    push_cast
    rw [hN_eq, hsplit_one, mul_add]
    push_cast; ring
  have hC : ((∑ u : (ZMod q)ˣ,
      ((primePairCount P₁ P₂ q (u : ZMod q).val : ℝ) -
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2 : ℝ) : ℂ) =
      (((1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖S_χ χ‖ ^ 4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    set F_χ := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
    have hterm : ∀ u : (ZMod q)ˣ,
        ((((primePairCount P₁ P₂ q (u : ZMod q).val : ℝ) -
          ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2 : ℝ) : ℂ) =
        (1 / ((Nat.totient q : ℂ) ^ 2)) *
          ∑ χ₁ ∈ F_χ, ∑ χ₂ ∈ F_χ,
            (χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
              (((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ)) := by
      intro u
      set x : ℝ := (primePairCount P₁ P₂ q (u : ZMod q).val : ℝ) -
          ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)
      have hx2 : ((x ^ 2 : ℝ) : ℂ) = (x : ℂ) * starRingEnd ℂ (x : ℂ) := by
        rw [Complex.conj_ofReal]; push_cast; ring
      have hxf : (x : ℂ) = (1 / (Nat.totient q : ℂ)) *
          ∑ χ ∈ F_χ, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [x]
        have hf := hfourier u
        convert hf using 1
        push_cast; rfl
      rw [hx2, hxf]
      have hconj_phi : starRingEnd ℂ (1 / (Nat.totient q : ℂ)) = 1 / (Nat.totient q : ℂ) := by
        rw [map_div₀, map_one, map_natCast]
      rw [map_mul, hconj_phi, map_sum]
      calc (1 / (Nat.totient q : ℂ)) * (∑ χ₁ ∈ F_χ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ)) *
            ((1 / (Nat.totient q : ℂ)) * ∑ χ₂ ∈ F_χ, starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ)))
          = (1 / ((Nat.totient q : ℂ) ^ 2)) *
              ((∑ χ₁ ∈ F_χ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ)) *
                (∑ χ₂ ∈ F_χ, starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ))) := by
            have hcsum : ∑ χ₂ ∈ F_χ, starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ)) =
                ∑ χ₂ ∈ F_χ, starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ) := by
              apply Finset.sum_congr rfl; intro χ₂ _
              rw [map_mul, Complex.conj_ofReal]
            rw [hcsum]; ring
        _ = (1 / ((Nat.totient q : ℂ) ^ 2)) *
              ∑ χ₁ ∈ F_χ, ∑ χ₂ ∈ F_χ,
                (χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
                  (((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ)) := by
            rw [Finset.sum_mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro χ₁ _
            apply Finset.sum_congr rfl; intro χ₂ _; ring
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum, Finset.sum_comm]
    have hswap : (∑ χ₁ ∈ F_χ, ∑ u : (ZMod q)ˣ, ∑ χ₂ ∈ F_χ,
        (χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
          (((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ))) =
        ∑ χ₁ ∈ F_χ, ∑ χ₂ ∈ F_χ,
          (∑ u : (ZMod q)ˣ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
            (((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl; intro χ₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro χ₂ _
      rw [← Finset.sum_mul]
    rw [hswap]
    have horth : ∀ χ₁ ∈ F_χ, ∀ χ₂ ∈ F_χ,
        (∑ u : (ZMod q)ˣ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) =
        if χ₁ = χ₂ then (Nat.totient q : ℂ) else 0 := by
      intro χ₁ _ χ₂ _
      have hrew : (∑ u : (ZMod q)ˣ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) =
          ∑ x : ZMod q, (χ₁ * χ₂⁻¹) x := by
        have h1 : (∑ u : (ZMod q)ˣ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) =
            ∑ u : (ZMod q)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod q) := by
          refine Finset.sum_bij (fun u _ => u⁻¹) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => inv_injective h) (fun u _ => ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩) ?_
          intro u _
          rw [MulChar.mul_apply, hchar_norm1 χ₂ u⁻¹, inv_inv]
          congr 1
          have h1 : χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * χ₂ (u : ZMod q) = 1 := by
            rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          have h2 : χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * χ₂⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (u⁻¹).isUnit]
          have hne0 : χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
          exact mul_left_cancel₀ hne0 (h1.trans h2.symm)
        rw [h1]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q)))]
        · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
        · intro x _ hx
          have hnu : ¬ IsUnit x := fun ⟨u, hu⟩ => hx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
          exact MulChar.map_nonunit _ hnu
      rw [hrew]
      by_cases h12 : χ₁ = χ₂
      · subst h12
        rw [mul_inv_cancel, if_pos rfl]
        have hcard_u : ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x = (Fintype.card (ZMod q)ˣ : ℂ) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q)))]
          · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
            have hconst : ∀ u : (ZMod q)ˣ, (1 : DirichletCharacter ℂ q) (u : ZMod q) = 1 :=
              fun u => MulChar.one_apply u.isUnit
            rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
          · intro x _ hx
            have hnu : ¬ IsUnit x := fun ⟨u, hu⟩ => hx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
            exact MulChar.map_nonunit _ hnu
        rw [hcard_u, ZMod.card_units_eq_totient]
      · have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun h => h12 (mul_inv_eq_one.mp h)
        rw [MulChar.sum_eq_zero_of_ne_one hne1, if_neg h12]
    have hcollapse : (∑ χ₁ ∈ F_χ, ∑ χ₂ ∈ F_χ,
        (∑ u : (ZMod q)ˣ, χ₁ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (χ₂ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
          (((‖S_χ χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖S_χ χ₂‖ ^ 2 : ℝ) : ℂ))) =
        (Nat.totient q : ℂ) * ∑ χ₁ ∈ F_χ, ((‖S_χ χ₁‖ ^ 4 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro χ₁ hχ₁
      rw [Finset.sum_congr rfl (fun χ₂ hχ₂ => by rw [horth χ₁ hχ₁ χ₂ hχ₂])]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hχ₁, ↓reduceIte]
      push_cast; ring
    rw [hcollapse]
    have hphiC : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    push_cast
    field_simp
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- Difference between prime sum of χ mod q and its primitive character χ* mod conductor(χ). -/
lemma norm_prime_sum_sub_primitive_le {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q)
    (P₁ P₂ : ℕ) :
    ‖(∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, χ (p : ZMod q)) -
      (∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime,
        χ.primitiveCharacter (p : ZMod χ.conductor))‖ ≤ (Nat.log 2 q : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have hzero : ∀ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, Nat.Coprime p q →
      χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor) = 0 := by
    intro p _ hcp
    have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcp
    rcases hu with ⟨u, hu⟩
    have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
    have hval := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
      (DirichletCharacter.conductor_dvd_level χ) u
    rw [hch] at hval
    rw [← hu, hval, hu, ZMod.cast_natCast (DirichletCharacter.conductor_dvd_level χ), sub_self]
  set B := ((Finset.Icc (P₁ + 1) P₂).filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p q)
  have hsum_B : ∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime,
      (χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)) =
      ∑ p ∈ B, (χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)) := by
    symm; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p hp
    by_cases hcp : Nat.Coprime p q
    · rw [if_neg (not_not.mpr hcp), hzero p hp hcp]
    · rw [if_pos hcp]
  rw [hsum_B]
  have hB_sub : B ⊆ q.primeFactors := by
    intro p hp
    simp only [B, Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    refine ⟨hp.1.2, ?_, by omega⟩
    exact (hp.1.2.coprime_iff_not_dvd.not.mp hp.2) |> not_not.mp
  have hcard_B : B.card ≤ Nat.log 2 q := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod' (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    exact (Finset.card_le_card hB_sub).trans (Nat.le_log_of_pow_le (by norm_num) hpow)
  have hnorm_term : ∀ p ∈ B, ‖χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 := by
    intro p hp
    simp only [B, Finset.mem_filter] at hp
    have hnu : ¬ IsUnit (p : ZMod q) := fun hu => hp.2 ((ZMod.isUnit_iff_coprime p q).mp hu)
    rw [MulChar.map_nonunit χ hnu, zero_sub, norm_neg]
    by_cases hu' : IsUnit (p : ZMod χ.conductor)
    · rcases hu' with ⟨u, hu⟩
      have hqstar : 0 < χ.conductor := Nat.pos_of_dvd_of_pos (DirichletCharacter.conductor_dvd_level χ) (by omega)
      have : NeZero χ.conductor := ⟨hqstar.ne'⟩
      have hpow : (χ.primitiveCharacter (u : ZMod χ.conductor)) ^ Fintype.card (ZMod χ.conductor)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnp : ‖χ.primitiveCharacter (u : ZMod χ.conductor)‖ ^ Fintype.card (ZMod χ.conductor)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos_card : 0 < Fintype.card (ZMod χ.conductor)ˣ := Fintype.card_pos
      rw [← hu]
      by_contra hgt
      push_neg at hgt
      have : 1 ^ Fintype.card (ZMod χ.conductor)ˣ <
          ‖χ.primitiveCharacter (u : ZMod χ.conductor)‖ ^ Fintype.card (ZMod χ.conductor)ˣ :=
        pow_lt_pow_left₀ hgt (by norm_num) hpos_card.ne'
      rw [one_pow] at this; linarith
    · rw [MulChar.map_nonunit _ hu', norm_zero]; norm_num
  calc ‖∑ p ∈ B, (χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor))‖
      ≤ ∑ p ∈ B, ‖χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ B, (1 : ℝ) := Finset.sum_le_sum hnorm_term
    _ = (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (Nat.log 2 q : ℝ) := by exact_mod_cast hcard_B

/-- Large-conductor dyadic bound via multiplicative_large_sieve on prime products p1 * p2. -/
lemma dyadic_primitive_fourth_moment_le (P₁ P₂ R : ℕ) (hR : 1 ≤ R) (hP₁₂ : P₁ ≤ P₂) :
    (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, χ (p : ZMod q)‖ ^ 4)) ≤
      (1 / (R : ℝ)) * (4 * (P₂ : ℝ) ^ 2 + 16 * (R : ℝ) ^ 2 + 4) * (2 * (P₂ : ℝ) ^ 2) := by
  set Pset := (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime
  set r2 : ℕ → ℂ := fun k => (((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).card : ℂ)
  have hsq_eq : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      (∑ p ∈ Pset, χ (p : ZMod q)) ^ 2 =
        ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q) := by
    intro q χ
    rw [sq, Finset.sum_mul_sum,
      ← Finset.sum_product (f := fun pq : ℕ × ℕ => χ (pq.1 : ZMod q) * χ (pq.2 : ZMod q))]
    have hmap : ∀ pq ∈ Pset ×ˢ Pset, pq.1 * pq.2 ∈ Finset.Icc 1 (P₂ ^ 2) := by
      intro pq hpq
      simp only [Pset, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hpq
      simp only [Finset.mem_Icc]
      refine ⟨Nat.mul_pos hpq.1.2.pos hpq.2.2.pos, ?_⟩
      calc pq.1 * pq.2 ≤ P₂ * P₂ := Nat.mul_le_mul hpq.1.1.2 hpq.2.1.2
        _ = P₂ ^ 2 := by ring
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro k _
    have hconst : ∀ pq ∈ (Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k),
        χ (pq.1 : ZMod q) * χ (pq.2 : ZMod q) = χ (k : ZMod q) := by
      intro pq hpq
      simp only [Finset.mem_filter] at hpq
      rw [← map_mul, ← Nat.cast_mul, hpq.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hr2_le2 : ∀ k : ℕ, ‖r2 k‖ ≤ 2 := by
    intro k
    dsimp only [r2]
    rw [Complex.norm_natCast]
    have hcard : ((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).card ≤ 2 := by
      by_cases hne : ((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).Nonempty
      · rcases hne with ⟨⟨p₁, p₂⟩, hmem⟩
        have hsub : (Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k) ⊆ {(p₁, p₂), (p₂, p₁)} := by
          intro ⟨q₁, q₂⟩ hq
          simp only [Pset, Finset.mem_filter, Finset.mem_product] at hmem hq
          have heq : q₁ * q₂ = p₁ * p₂ := hq.2.trans hmem.2.symm
          have hdvd : q₁ ∣ p₁ * p₂ := ⟨q₂, heq.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases (hq.1.1.2.dvd_mul).mp hdvd with h1 | h2
          · have hq1 : q₁ = p₁ := (hmem.1.1.2.eq_one_or_self_of_dvd q₁ h1).resolve_left hq.1.1.2.ne_one
            have hq2 : q₂ = p₂ := Nat.eq_of_mul_eq_mul_left hmem.1.1.2.pos (hq1 ▸ heq)
            exact Or.inl ⟨hq1, hq2⟩
          · have hq1 : q₁ = p₂ := (hmem.1.2.2.eq_one_or_self_of_dvd q₁ h2).resolve_left hq.1.1.2.ne_one
            have hq2 : q₂ = p₁ := Nat.eq_of_mul_eq_mul_left hmem.1.2.2.pos (by linarith [hq1 ▸ heq])
            exact Or.inr ⟨hq1, hq2⟩
        calc ((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).card
            ≤ ({(p₁, p₂), (p₂, p₁)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    exact_mod_cast hcard
  have hr2_l2 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2 ≤ 2 * (P₂ : ℝ) ^ 2 := by
    have hsum_r2 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ = (Pset.card : ℝ) ^ 2 := by
      have hmap : ∀ pq ∈ Pset ×ˢ Pset, pq.1 * pq.2 ∈ Finset.Icc 1 (P₂ ^ 2) := by
        intro pq hpq
        simp only [Pset, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hpq
        simp only [Finset.mem_Icc]
        exact ⟨Nat.mul_pos hpq.1.2.pos hpq.2.2.pos, by nlinarith⟩
      have hcard_sum : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2),
          ((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).card = (Pset ×ˢ Pset).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
          rw [Finset.filter_true_of_mem hmap])
      have h1 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ =
          ((∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ((Pset ×ˢ Pset).filter (fun pq => pq.1 * pq.2 = k)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro k _
        dsimp only [r2]; exact Complex.norm_natCast _
      rw [h1, hcard_sum, Finset.card_product, Nat.cast_mul, sq]
    have hPcard : (Pset.card : ℝ) ≤ (P₂ : ℝ) := by
      have : Pset.card ≤ P₂ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    calc ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), 2 * ‖r2 k‖ := by
          apply Finset.sum_le_sum; intro k _
          have := hr2_le2 k
          have hnn : 0 ≤ ‖r2 k‖ := norm_nonneg _
          nlinarith
      _ = 2 * ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ := (Finset.mul_sum _ _ _).symm
      _ = 2 * (Pset.card : ℝ) ^ 2 := by rw [hsum_r2]
      _ ≤ 2 * (P₂ : ℝ) ^ 2 := by nlinarith
  have hls := multiplicative_large_sieve (Q := 2 * R) (by omega) 0 (P₂ ^ 2) r2
  simp only [zero_add] at hls
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hstep : (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4)) ≤
      (1 / (R : ℝ)) * ∑ q ∈ Finset.Icc 1 (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4)
        ≤ ∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (R : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2)) := by
          apply Finset.sum_le_sum; intro q hq
          simp only [Finset.mem_Icc] at hq
          have hnorm4 : ∀ χ : DirichletCharacter ℂ q,
              ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4 =
                ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2 := by
            intro χ
            rw [← hsq_eq q χ, norm_pow]; ring
          have hsum_eq : (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
                ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4) =
              (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
                ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2) := by
            let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _
            exact Finset.sum_congr rfl (fun χ _ => hnorm4 χ)
          rw [hsum_eq, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
          have hRq : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : R ≤ q)
          rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hphi_pos (mul_pos hphi_pos hR_pos)]
          nlinarith
      _ ≤ ∑ q ∈ Finset.Icc 1 (2 * R), (1 / (R : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
          · intro q _ _
            have hnn : 0 ≤ (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
                ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2) :=
              Finset.sum_nonneg (fun _ _ => sq_nonneg _)
            positivity
  have hconst_eq : (4 * ((P₂ ^ 2 : ℕ) : ℝ) + 4 * ((2 * R : ℕ) : ℝ) ^ 2 + 4) =
      4 * (P₂ : ℝ) ^ 2 + 16 * (R : ℝ) ^ 2 + 4 := by push_cast; ring
  calc (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4))
      ≤ (1 / (R : ℝ)) * ((4 * ((P₂ ^ 2 : ℕ) : ℝ) + 4 * ((2 * R : ℕ) : ℝ) ^ 2 + 4) *
          ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2) :=
        hstep.trans (mul_le_mul_of_nonneg_left hls (by positivity))
    _ = (1 / (R : ℝ)) * (4 * (P₂ : ℝ) ^ 2 + 16 * (R : ℝ) ^ 2 + 4) *
          ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2 := by rw [hconst_eq]; ring
    _ ≤ (1 / (R : ℝ)) * (4 * (P₂ : ℝ) ^ 2 + 16 * (R : ℝ) ^ 2 + 4) * (2 * (P₂ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hr2_l2 (by positivity)

/-- Main L2 equidistribution theorem for prime pairs p2 = u * p1 mod q up to q <= Q
    (Heath-Brown and Li 2017, Corollary 1 via GRH + Multiplicative Large Sieve). -/
theorem prime_pairs_l2_equidistribution :
    ∃ C_eq : ℝ, 0 < C_eq ∧ ∀ (P₁ P₂ Q₀ Q : ℕ), 1 ≤ P₁ → P₁ ≤ P₂ → 2 ≤ Q₀ → Q₀ ≤ Q →
      (∑ q ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
        ((primePairCount P₁ P₂ q u : ℝ) -
          ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2) ≤
        C_eq * (Real.log (Q : ℝ) + 1) *
          ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
            (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2 +
            (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) := by
  obtain ⟨C_ch, hCch_pos, hch⟩ := prime_char_sum_grh_bound
  refine ⟨max (32 * C_ch ^ 4) 10000, by positivity, fun P₁ P₂ Q₀ Q hP₁ hP₁₂ hQ₀ hQ₀Q => ?_⟩
  have hQ_ge2 : 2 ≤ Q := le_trans hQ₀ hQ₀Q
  set Pset := (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((primePairCount P₁ P₂ q u : ℝ) -
        ((coprimePrimeCount P₁ P₂ q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4) := by
    apply Finset.sum_congr rfl; intro q hq
    simp only [Finset.mem_Icc] at hq
    exact primePairCount_l2_identity P₁ P₂ q hq.1
  rw [hstep1]
  have h4_ineq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
    intro a b ha hb
    have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ 8 * a ^ 4 + 8 * b ^ 4 := h2
  have hlog2_le : ∀ q : ℕ, 1 ≤ q → (Nat.log 2 q : ℝ) ≤ 2 * (Real.log (q : ℝ) + 1) := by
    intro q hq
    have hpow : ((2 : ℝ) ^ (Nat.log 2 q)) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : 0 ≤ (Nat.log 2 q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsplit_prim : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4)) ≤
      8 * (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) +
      128 * (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4 := by
    have hper : ∀ q ∈ Finset.Icc 1 Q,
        (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4) ≤
        8 * ((1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) +
        128 * (Real.log (Q : ℝ) + 1) ^ 4 := by
      intro q hq
      simp only [Finset.mem_Icc] at hq
      have hq_pos : 0 < q := by omega
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
      let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _
      have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4 ≤
            8 * ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4 +
              128 * (Real.log (Q : ℝ) + 1) ^ 4 := by
        intro χ _
        have hdiff := norm_prime_sum_sub_primitive_le hq.1 χ P₁ P₂
        have htri : ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ≤
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ + (Nat.log 2 q : ℝ) := by
          have h1 := norm_add_le
            (∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor))
            ((∑ p ∈ Pset, χ (p : ZMod q)) - (∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)))
          have h2 : (∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)) +
              ((∑ p ∈ Pset, χ (p : ZMod q)) - (∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor))) =
              ∑ p ∈ Pset, χ (p : ZMod q) := by ring
          rw [h2] at h1
          linarith
        have hlogq_le : (Nat.log 2 q : ℝ) ≤ 2 * (Real.log (Q : ℝ) + 1) := by
          have h1 := hlog2_le q hq.1
          have h2 : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hq.2)
          linarith
        have h4 := h4_ineq ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖
          (2 * (Real.log (Q : ℝ) + 1)) (norm_nonneg _) (by
            have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
            positivity)
        have hle4 : ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4 ≤
            (‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ + 2 * (Real.log (Q : ℝ) + 1)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4
        calc ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4
            ≤ 8 * ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4 +
                8 * (2 * (Real.log (Q : ℝ) + 1)) ^ 4 := hle4.trans h4
          _ = 8 * ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4 +
                128 * (Real.log (Q : ℝ) + 1) ^ 4 := by ring
      have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).card : ℝ) ≤
          (Nat.totient q : ℝ) := by
        have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).card ≤
            Fintype.card (DirichletCharacter ℂ q) := by
          rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
        have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := card_dirichletChar_eq_totient
        exact_mod_cast (h2 ▸ h1)
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
      calc (1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4
          ≤ (1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              (8 * ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4 +
                128 * (Real.log (Q : ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = 8 * ((1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4) +
            (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).card : ℝ) /
              (Nat.totient q : ℝ) * (128 * (Real.log (Q : ℝ) + 1) ^ 4) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ 8 * ((1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4) +
            1 * (128 * (Real.log (Q : ℝ) + 1) ^ 4) := by
            have hratio : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).card : ℝ) /
                (Nat.totient q : ℝ) ≤ 1 := (div_le_one hphi_pos).mpr hcard_le
            have hmul := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ 128 * (Real.log (Q : ℝ) + 1) ^ 4)
            linarith
        _ = 8 * ((1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4) +
            128 * (Real.log (Q : ℝ) + 1) ^ 4 := by ring
    calc ∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (8 * ((1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) +
          128 * (Real.log (Q : ℝ) + 1) ^ 4) := Finset.sum_le_sum hper
      _ = 8 * (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) +
          ((Finset.Icc 1 Q).card : ℝ) * (128 * (Real.log (Q : ℝ) + 1) ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = 8 * (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) +
          128 * (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4 := by
          rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring
  have hcollect : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) ≤
      (4 * (Real.log (Q : ℝ) + 1)) *
        ∑ f ∈ Finset.Icc 2 Q, (1 / (Nat.totient f : ℝ)) *
          (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
            ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4) := by
    have hper_q_f : ∀ q ∈ Finset.Icc 1 Q,
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4) ≤
        ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f ∣ q),
          (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
            ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4) := by
      intro q hq
      simp only [Finset.mem_Icc] at hq
      let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _
      have hmap : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ.conductor ∈ (Finset.Icc 2 Q).filter (fun f => f ∣ q) := by
        intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hdvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
        have hpos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hle : χ.conductor ≤ q := Nat.le_of_dvd (by omega) hdvd
        have hne1 : χ.conductor ≠ 1 := by
          intro h1
          have hprim1 : χ.primitiveCharacter = 1 := by
            have : Subsingleton (ZMod χ.conductor) := h1 ▸ inferInstance
            ext x
            have hx1 : x = 1 := Units.ext (Subsingleton.elim (x : ZMod χ.conductor) 1)
            rw [hx1, Units.val_one, map_one, map_one]
          have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
          rw [hprim1, map_one] at hch
          exact hχ hch.symm
        exact ⟨⟨by omega, by omega⟩, hdvd⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_le_sum; intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      let : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _
      let : DecidableEq (DirichletCharacter ℂ f) := Classical.decEq _
      have hfdvd : f ∣ q := hf.2
      set g : DirichletCharacter ℂ q → DirichletCharacter ℂ f := fun χ =>
        if h : χ.conductor = f then h ▸ χ.primitiveCharacter else 1
      have hg_mem : ∀ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
          (fun χ => χ.conductor = f),
          g χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive) := by
        intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        dsimp only [g]
        rw [dif_pos hχ.2]
        have hpr := DirichletCharacter.primitiveCharacter_isPrimitive χ
        cases hχ.2; exact hpr
      have hg_inj : Set.InjOn g
          ((((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
            (fun χ => χ.conductor = f)) : Set (DirichletCharacter ℂ q)) := by
        intro χ₁ hχ₁ χ₂ hχ₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ₁ hχ₂
        dsimp only [g] at heq
        rw [dif_pos hχ₁.2, dif_pos hχ₂.2] at heq
        have h1 := (DirichletCharacter.changeLevel_primitiveCharacter χ₁).symm
        have h2 := (DirichletCharacter.changeLevel_primitiveCharacter χ₂).symm
        have hcast : DirichletCharacter.changeLevel hfdvd (hχ₁.2 ▸ χ₁.primitiveCharacter) =
            DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ₁) χ₁.primitiveCharacter := by
          cases hχ₁.2; rfl
        have hcast2 : DirichletCharacter.changeLevel hfdvd (hχ₂.2 ▸ χ₂.primitiveCharacter) =
            DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ₂) χ₂.primitiveCharacter := by
          cases hχ₂.2; rfl
        rw [h1, ← hcast, heq, hcast2, ← h2]
      have hval_eq : ∀ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
          (fun χ => χ.conductor = f),
          ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4 =
            ‖∑ p ∈ Pset, (g χ) (p : ZMod f)‖ ^ 4 := by
        intro χ hχ
        simp only [Finset.mem_filter] at hχ
        dsimp only [g]
        rw [dif_pos hχ.2]
        cases hχ.2; rfl
      calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
            (fun χ => χ.conductor = f),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4
          = ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
            (fun χ => χ.conductor = f),
            ‖∑ p ∈ Pset, (g χ) (p : ZMod f)‖ ^ 4 := Finset.sum_congr rfl hval_eq
        _ = ∑ ψ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
            (fun χ => χ.conductor = f)).image g,
            ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4 :=
            (Finset.sum_image (f := fun ψ : DirichletCharacter ℂ f => ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4)
              (fun a ha b hb h => hg_inj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
        _ ≤ ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
            ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro ψ hψ; rcases Finset.mem_image.mp hψ with ⟨χ, hχ, rfl⟩; exact hg_mem χ hχ
            · intro _ _ _; positivity
    set F_sum : ℕ → ℝ := fun f =>
      letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4
    calc ∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
          ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f ∣ q), F_sum f := by
          apply Finset.sum_le_sum; intro q hq
          exact mul_le_mul_of_nonneg_left (hper_q_f q hq) (by positivity)
      _ = ∑ f ∈ Finset.Icc 2 Q, F_sum f *
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ)) := by
          have h1 : ∀ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
              ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f ∣ q), F_sum f =
              ∑ f ∈ Finset.Icc 2 Q, if f ∣ q then (1 / (Nat.totient q : ℝ)) * F_sum f else 0 := by
            intro q _
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro f _
            by_cases h : f ∣ q <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro q _
          by_cases h : f ∣ q <;> simp [h, mul_comm]
      _ ≤ ∑ f ∈ Finset.Icc 2 Q, F_sum f * ((4 * (Real.log (Q : ℝ) + 1)) * (1 / (Nat.totient f : ℝ))) := by
          apply Finset.sum_le_sum; intro f hf
          simp only [Finset.mem_Icc] at hf
          apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => by positivity))
          have hmult : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ)) ≤
              (1 / (Nat.totient f : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 / (Nat.totient d : ℝ)) := by
            rw [Finset.mul_sum]
            have hbij : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ)) ≤
                ∑ d ∈ ((Finset.Icc 1 Q).filter (fun q => f ∣ q)).image (fun q => q / f),
                  (1 / (Nat.totient f : ℝ)) * (1 / (Nat.totient d : ℝ)) := by
              rw [Finset.sum_image]
              · apply Finset.sum_le_sum; intro q hq
                simp only [Finset.mem_filter, Finset.mem_Icc] at hq
                have hqf : f * (q / f) = q := Nat.mul_div_cancel' hq.2
                have htot : (Nat.totient f : ℝ) * (Nat.totient (q / f) : ℝ) ≤ (Nat.totient q : ℝ) := by
                  exact_mod_cast (hqf ▸ totient_mul_ge f (q / f))
                have hpf : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
                have hpd : (0 : ℝ) < (Nat.totient (q / f) : ℝ) := by
                  have : 0 < q / f := Nat.div_pos (Nat.le_of_dvd (by omega) hq.2) (by omega)
                  exact_mod_cast (Nat.totient_pos.mpr this)
                rw [one_div_mul_one_div]
                exact one_div_le_one_div_of_le (mul_pos hpf hpd) htot
              · intro q₁ hq₁ q₂ hq₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
                dsimp only at heq
                rw [← Nat.mul_div_cancel' hq₁.2, ← Nat.mul_div_cancel' hq₂.2, heq]
            refine hbij.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq.2) (by omega),
              (Nat.div_le_self q f).trans hq.1.2⟩
          have htot_sum := sum_inv_totient_le Q (by omega)
          calc ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ))
              ≤ (1 / (Nat.totient f : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 / (Nat.totient d : ℝ)) := hmult
            _ ≤ (1 / (Nat.totient f : ℝ)) * (4 * (Real.log (Q : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left htot_sum (by positivity)
            _ = (4 * (Real.log (Q : ℝ) + 1)) * (1 / (Nat.totient f : ℝ)) := by ring
      _ = (4 * (Real.log (Q : ℝ) + 1)) * ∑ f ∈ Finset.Icc 2 Q, (1 / (Nat.totient f : ℝ)) * F_sum f := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; ring
  set F_prim : ℕ → ℝ := fun f =>
    (1 / (Nat.totient f : ℝ)) *
      (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4)
  have hsplit_Q0 : ∑ f ∈ Finset.Icc 2 Q, F_prim f =
      (∑ f ∈ Finset.Icc 2 Q₀, F_prim f) + ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim f := by
    have hdisj : Disjoint (Finset.Icc 2 Q₀) (Finset.Icc (Q₀ + 1) Q) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [← Finset.sum_union hdisj]
    congr 1; ext f; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hsmall : ∑ f ∈ Finset.Icc 2 Q₀, F_prim f ≤
      C_ch ^ 4 * (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by
    have hper_f : ∀ f ∈ Finset.Icc 2 Q₀, F_prim f ≤
        C_ch ^ 4 * (Q₀ : ℝ) ^ 5 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by
      intro f hf
      simp only [Finset.mem_Icc] at hf
      have hf_pos : 0 < f := by omega
      have : NeZero f := ⟨hf_pos.ne'⟩
      have hphi_pos : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hf_pos)
      dsimp only [F_prim]
      let : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _
      have hterm : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4 ≤
            C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by
        intro ψ hψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        have hne1 : ψ ≠ 1 := by
          intro h1
          have hcond := hψ
          rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hcond
          omega
        have hb := hch f (by omega) ψ hne1 P₁ P₂ hP₁ hP₁₂
        have hf_le : (f : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hf.2
        have hlogf_le : Real.log (f : ℝ) + 1 ≤ Real.log (Q₀ : ℝ) + 1 := by
          have := Real.log_le_log (by positivity) hf_le; linarith
        have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₀))
        have hb2 : ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ≤
            C_ch * (Q₀ : ℝ) * (Real.log (Q₀ : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by
          calc ‖∑ p ∈ Pset, ψ (p : ZMod f)‖
              ≤ C_ch * (f : ℝ) * (Real.log (f : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := hb
            _ ≤ C_ch * (Q₀ : ℝ) * (Real.log (Q₀ : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by
              have h1 : C_ch * (f : ℝ) ≤ C_ch * (Q₀ : ℝ) := mul_le_mul_of_nonneg_left hf_le hCch_pos.le
              have h2 : C_ch * (f : ℝ) * (Real.log (f : ℝ) + 1) ≤ C_ch * (Q₀ : ℝ) * (Real.log (Q₀ : ℝ) + 1) :=
                mul_le_mul h1 hlogf_le (by
                  have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
                  positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
        have hpow4 := pow_le_pow_left₀ (norm_nonneg _) hb2 4
        have hP4 : ((P₂ : ℝ) ^ ((25 : ℝ) / 32)) ^ 4 = (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        calc ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4
            ≤ (C_ch * (Q₀ : ℝ) * (Real.log (Q₀ : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) ^ 4 := hpow4
          _ = C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * ((P₂ : ℝ) ^ ((25 : ℝ) / 32)) ^ 4 := by ring
          _ = C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by rw [hP4]
      have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive)).card : ℝ) ≤
          (Nat.totient f : ℝ) := by
        have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive)).card ≤
            Fintype.card (DirichletCharacter ℂ f) := by
          rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
        have h2 : Fintype.card (DirichletCharacter ℂ f) = Nat.totient f := card_dirichletChar_eq_totient
        exact_mod_cast (h2 ▸ h1)
      have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₀))
      have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₀)
      calc (1 / (Nat.totient f : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
              ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4
          ≤ (1 / (Nat.totient f : ℝ)) *
            ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
              (C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((((Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive)).card : ℝ) /
              (Nat.totient f : ℝ)) *
            (C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_right ((div_le_one hphi_pos).mpr hcard_le) (by positivity)
        _ ≤ (Q₀ : ℝ) * (C_ch ^ 4 * (Q₀ : ℝ) ^ 4 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_right hQ0_ge1 (by positivity)
        _ = C_ch ^ 4 * (Q₀ : ℝ) ^ 5 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by ring
    have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₀))
    calc ∑ f ∈ Finset.Icc 2 Q₀, F_prim f
        ≤ ∑ _f ∈ Finset.Icc 2 Q₀,
            (C_ch ^ 4 * (Q₀ : ℝ) ^ 5 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) :=
          Finset.sum_le_sum hper_f
      _ = ((Finset.Icc 2 Q₀).card : ℝ) *
            (C_ch ^ 4 * (Q₀ : ℝ) ^ 5 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q₀ : ℝ) * (C_ch ^ 4 * (Q₀ : ℝ) ^ 5 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Icc 2 Q₀).card ≤ Q₀ := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
      _ = C_ch ^ 4 * (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by ring
  have hlarge : ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim f ≤
      32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) + 128 * (Q : ℝ) * (P₂ : ℝ) ^ 2 := by
    by_cases hQeq : Q₀ = Q
    · subst hQeq
      have hemp : Finset.Icc (Q₀ + 1) Q₀ = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty]
      positivity
    have hQ0_lt : Q₀ < Q := by omega
    set K := Nat.log 2 (Q / Q₀) + 1
    have hcover : Finset.Icc (Q₀ + 1) Q ⊆
        (Finset.range K).biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))) := by
      intro f hf
      simp only [Finset.mem_Icc] at hf
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
      set j := Nat.log 2 ((f - 1) / Q₀)
      have hdiv_pos : 1 ≤ (f - 1) / Q₀ := Nat.div_pos (by omega) (by omega)
      have hj_le : j < K := by
        dsimp only [j, K]
        have h1 : (f - 1) / Q₀ ≤ Q / Q₀ := Nat.div_le_div_right (by omega)
        have h2 : Nat.log 2 ((f - 1) / Q₀) ≤ Nat.log 2 (Q / Q₀) := Nat.log_mono_right h1
        omega
      have hlo : 2 ^ j ≤ (f - 1) / Q₀ := Nat.pow_log_le_self 2 (by omega)
      have hhi : (f - 1) / Q₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      refine ⟨j, hj_le, ?_, ?_⟩
      · have : Q₀ * 2 ^ j ≤ Q₀ * ((f - 1) / Q₀) := Nat.mul_le_mul_left Q₀ hlo
        have : Q₀ * ((f - 1) / Q₀) ≤ f - 1 := Nat.mul_div_le (f - 1) Q₀
        omega
      · have h1 : f - 1 < Q₀ * 2 ^ (j + 1) := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < Q₀)).mp hhi
          linarith
        have h2 : Q₀ * 2 ^ (j + 1) = 2 * (Q₀ * 2 ^ j) := by rw [pow_succ]; ring
        omega
    have hbiUnion_le : ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim f ≤
        ∑ j ∈ Finset.range K, ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim f := by
      calc ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim f
          ≤ ∑ f ∈ (Finset.range K).biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))),
              F_prim f := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hcover
            intro f _ _; dsimp only [F_prim]
            have hnn : 0 ≤ (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4) := Finset.sum_nonneg (fun _ _ => by positivity)
            positivity
        _ ≤ ∑ j ∈ Finset.range K, ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim f := by
            have hbi : ∀ (S : Finset ℕ) (g : ℕ → Finset ℕ),
                (∀ x, 0 ≤ F_prim x) →
                ∑ x ∈ S.biUnion g, F_prim x ≤ ∑ j ∈ S, ∑ x ∈ g j, F_prim x := by
              intro S g hnn
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a T ha ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ha]
                have h1 : ∑ x ∈ g a ∪ T.biUnion g, F_prim x ≤
                    (∑ x ∈ g a, F_prim x) + ∑ x ∈ T.biUnion g, F_prim x := by
                  have h := Finset.sum_union_inter (s₁ := g a) (s₂ := T.biUnion g) (f := F_prim)
                  have hi : 0 ≤ ∑ x ∈ g a ∩ T.biUnion g, F_prim x :=
                    Finset.sum_nonneg (fun x _ => hnn x)
                  linarith
                linarith
            apply hbi
            intro f
            dsimp only [F_prim]
            have hnn : 0 ≤ (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                ‖∑ p ∈ Pset, ψ (p : ZMod f)‖ ^ 4) := Finset.sum_nonneg (fun _ _ => by positivity)
            positivity
    have hdyadic_each : ∀ j ∈ Finset.range K,
        ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim f ≤
          16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) +
            32 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) * (P₂ : ℝ) ^ 2 := by
      intro j _
      have hR1 : 1 ≤ Q₀ * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
      have hb := dyadic_primitive_fourth_moment_le P₁ P₂ (Q₀ * 2 ^ j) hR1 hP₁₂
      have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ P₂)
      have hR_pos : (0 : ℝ) < ((Q₀ * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hR1
      have hR_cast : ((Q₀ * 2 ^ j : ℕ) : ℝ) = (Q₀ : ℝ) * (2 : ℝ) ^ j := by push_cast; rfl
      refine hb.trans ?_
      rw [hR_cast]
      have h4le : (4 : ℝ) ≤ 4 * (P₂ : ℝ) ^ 2 := by nlinarith
      have hmain : (1 / ((Q₀ : ℝ) * (2 : ℝ) ^ j)) * (4 * (P₂ : ℝ) ^ 2 + 16 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) ^ 2 + 4) *
          (2 * (P₂ : ℝ) ^ 2) ≤
          (1 / ((Q₀ : ℝ) * (2 : ℝ) ^ j)) * (8 * (P₂ : ℝ) ^ 2 + 16 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) ^ 2) *
            (2 * (P₂ : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine hmain.trans ?_
      have hQ0_ne : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q₀ ≠ 0)
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      have heq : (1 / ((Q₀ : ℝ) * (2 : ℝ) ^ j)) * (8 * (P₂ : ℝ) ^ 2 + 16 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) ^ 2) *
          (2 * (P₂ : ℝ) ^ 2) =
          16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) +
            32 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) * (P₂ : ℝ) ^ 2 := by
        rw [one_div_pow]
        field_simp
        ring
      exact heq.le
    have hgeo1 : ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      have hrew : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
      linarith
    have hgeo2 : ∑ j ∈ Finset.range K, (2 : ℝ) ^ j ≤ 4 * ((Q : ℝ) / (Q₀ : ℝ)) := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have hpowK : (2 : ℝ) ^ K ≤ 2 * (2 * ((Q : ℝ) / (Q₀ : ℝ))) := by
        dsimp only [K]
        rw [pow_succ]
        have hlog_le : (2 : ℝ) ^ (Nat.log 2 (Q / Q₀)) ≤ ((Q / Q₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by
            have : 1 ≤ Q / Q₀ := Nat.div_pos (by omega) (by omega); omega)
        have hdiv_le : ((Q / Q₀ : ℕ) : ℝ) ≤ (Q : ℝ) / (Q₀ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < Q₀))]
          exact_mod_cast Nat.div_mul_le_self Q Q₀
        linarith
      linarith
    calc ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim f
        ≤ ∑ j ∈ Finset.range K, (16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) +
            32 * ((Q₀ : ℝ) * (2 : ℝ) ^ j) * (P₂ : ℝ) ^ 2) :=
          hbiUnion_le.trans (Finset.sum_le_sum hdyadic_each)
      _ = 16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) * (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) +
            32 * (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * (∑ j ∈ Finset.range K, (2 : ℝ) ^ j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) * 2 +
            32 * (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * (4 * ((Q : ℝ) / (Q₀ : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hgeo1 (by positivity : 0 ≤ 16 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)))
          have h2 := mul_le_mul_of_nonneg_left hgeo2 (by positivity : 0 ≤ 32 * (Q₀ : ℝ) * (P₂ : ℝ) ^ 2)
          linarith
      _ = 32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) + 128 * (Q : ℝ) * (P₂ : ℝ) ^ 2 := by
          have hQ0_ne : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q₀ ≠ 0)
          field_simp; ring
  have hlogQ_ge1 : (1 : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
    linarith
  have hM1 : 32 * C_ch ^ 4 ≤ max (32 * C_ch ^ 4) 10000 := le_max_left _ _
  have hM2 : (10000 : ℝ) ≤ max (32 * C_ch ^ 4) 10000 := le_max_right _ _
  have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₀))
  have hcomb : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ p ∈ Pset, χ (p : ZMod q)‖ ^ 4)) ≤
      32 * (Real.log (Q : ℝ) + 1) *
        (C_ch ^ 4 * (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
          32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) + 128 * (Q : ℝ) * (P₂ : ℝ) ^ 2) +
      128 * (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4 := by
    have h1 := hsplit_prim
    have h2 : ∑ f ∈ Finset.Icc 2 Q, F_prim f ≤
        C_ch ^ 4 * (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
          32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) + 128 * (Q : ℝ) * (P₂ : ℝ) ^ 2 := by
      rw [hsplit_Q0]; linarith
    have h3 : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ p ∈ Pset, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ^ 4)) ≤
        (4 * (Real.log (Q : ℝ) + 1)) *
          (C_ch ^ 4 * (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
            32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) + 128 * (Q : ℝ) * (P₂ : ℝ) ^ 2) :=
      hcollect.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith
  refine hcomb.trans ?_
  set M : ℝ := max (32 * C_ch ^ 4) 10000
  have hA_nn : 0 ≤ (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by positivity
  have hB_nn : 0 ≤ (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) := by positivity
  have hC_nn : 0 ≤ (Q : ℝ) * (P₂ : ℝ) ^ 2 := by positivity
  have hD_nn : 0 ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4 := by positivity
  have hL_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by linarith
  have h1 : 32 * (Real.log (Q : ℝ) + 1) * (C_ch ^ 4 * ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8))) ≤
      M * (Real.log (Q : ℝ) + 1) * ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)) := by
    have : 32 * C_ch ^ 4 ≤ M := hM1
    have hmul := mul_le_mul_of_nonneg_right this (mul_nonneg hL_nn hA_nn)
    linarith
  have h2 : 32 * (Real.log (Q : ℝ) + 1) * (32 * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ))) ≤
      M * (Real.log (Q : ℝ) + 1) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)) := by
    have : (1024 : ℝ) ≤ M := by linarith
    have hmul := mul_le_mul_of_nonneg_right this (mul_nonneg hL_nn hB_nn)
    linarith
  have h3 : 32 * (Real.log (Q : ℝ) + 1) * (128 * ((Q : ℝ) * (P₂ : ℝ) ^ 2)) ≤
      M * (Real.log (Q : ℝ) + 1) * ((Q : ℝ) * (P₂ : ℝ) ^ 2) := by
    have : (4096 : ℝ) ≤ M := by linarith
    have hmul := mul_le_mul_of_nonneg_right this (mul_nonneg hL_nn hC_nn)
    linarith
  have h4 : 128 * ((Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) ≤
      M * (Real.log (Q : ℝ) + 1) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) := by
    have h128 : (128 : ℝ) ≤ M * (Real.log (Q : ℝ) + 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h128 hD_nn
    linarith
  linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
