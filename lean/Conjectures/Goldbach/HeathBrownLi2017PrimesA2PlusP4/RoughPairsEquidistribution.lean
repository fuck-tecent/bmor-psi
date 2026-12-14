import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimePairsEquidistribution
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.FundamentalLemmaSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiBilinearCancellation
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Number of elements of A coprime to q. -/
def coprimeCard (A : Finset ℕ) (q : ℕ) : ℕ :=
  (A.filter (fun a => Nat.Coprime a q)).card

/-- Number of pairs (a, b) in A1 x A2 coprime to q with b = u * a (mod q). -/
def setPairCount (A₁ A₂ : Finset ℕ) (q u : ℕ) : ℕ :=
  let B₁ := A₁.filter (fun a => Nat.Coprime a q)
  let B₂ := A₂.filter (fun b => Nat.Coprime b q)
  ((B₁ ×ˢ B₂).filter (fun ab => (ab.2 : ZMod q) = (u : ZMod q) * (ab.1 : ZMod q))).card

/-- The z0-rough integers in (P1, P2]: integers with no prime factor < z0. -/
def roughInterval (P₁ P₂ z₀ : ℕ) : Finset ℕ :=
  (Finset.Icc (P₁ + 1) P₂).filter (fun b => ∀ p ∈ (Finset.range z₀).filter Nat.Prime, ¬ p ∣ b)

lemma mem_roughInterval_iff {P₁ P₂ z₀ b : ℕ} :
    b ∈ roughInterval P₁ P₂ z₀ ↔
      P₁ + 1 ≤ b ∧ b ≤ P₂ ∧ ∀ p : ℕ, Nat.Prime p → p < z₀ → ¬ p ∣ b := by
  unfold roughInterval
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun p hp hlt => h3 p ⟨hlt, hp⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun p ⟨hlt, hp⟩ => h3 p hp hlt⟩

/-- Parseval identity + AM-GM for pair counts of arbitrary sets A1, A2 mod q. -/
theorem setPairCount_l2_le_fourth_moments (A₁ A₂ : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) :
    (∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((setPairCount A₁ A₂ q u : ℝ) -
        ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)) ^ 2) ≤
      (1 / 2) * ((1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ a ∈ A₁, χ (a : ZMod q)‖ ^ 4)) +
      (1 / 2) * ((1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ b ∈ A₂, χ (b : ZMod q)‖ ^ 4)) := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
  let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _
  have hbij_u : (∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((setPairCount A₁ A₂ q u : ℝ) -
        ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)) ^ 2) =
      ∑ u : (ZMod q)ˣ,
        ((setPairCount A₁ A₂ q (u : ZMod q).val : ℝ) -
          ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)) ^ 2 := by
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
  set B₁ := A₁.filter (fun a => Nat.Coprime a q)
  set B₂ := A₂.filter (fun b => Nat.Coprime b q)
  set S₁ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ a ∈ A₁, χ (a : ZMod q)
  set S₂ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ b ∈ A₂, χ (b : ZMod q)
  have hS_filt : ∀ (A : Finset ℕ) (χ : DirichletCharacter ℂ q),
      ∑ a ∈ A, χ (a : ZMod q) = ∑ a ∈ A.filter (fun a => Nat.Coprime a q), χ (a : ZMod q) := by
    intro A χ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hcp : Nat.Coprime a q
    · rw [if_pos hcp]
    · rw [if_neg hcp]
      exact MulChar.map_nonunit χ (fun hu => hcp ((ZMod.isUnit_iff_coprime a q).mp hu))
  have hS_one : ∀ (A : Finset ℕ), ∑ a ∈ A, (1 : DirichletCharacter ℂ q) (a : ZMod q) =
      (coprimeCard A q : ℂ) := by
    intro A
    rw [hS_filt A 1]
    have hconst : ∀ a ∈ A.filter (fun a => Nat.Coprime a q),
        (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := by
      intro a ha
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2)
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
  -- Fourier expansion of setPairCount A1 A2 q u
  have hfourier : ∀ u : (ZMod q)ˣ,
      ((setPairCount A₁ A₂ q (u : ZMod q).val : ℝ) -
        ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ) : ℂ) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ)) := by
    intro u
    have hphiC : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    have hN_eq : (setPairCount A₁ A₂ q (u : ZMod q).val : ℂ) =
        (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ)) := by
      rw [one_div, eq_inv_mul_iff_mul_eq₀ hphiC]
      have hexp : ∀ χ : DirichletCharacter ℂ q,
          χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ)) =
            ∑ ab ∈ B₁ ×ˢ B₂, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) *
              (χ (ab.2 : ZMod q) * starRingEnd ℂ (χ (ab.1 : ZMod q))) := by
        intro χ
        dsimp only [S₁, S₂]
        rw [hS_filt A₁ χ, hS_filt A₂ χ, map_sum, Finset.sum_mul_sum, Finset.sum_product,
          Finset.mul_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun χ _ => hexp χ), Finset.sum_comm]
      have hinner : ∀ ab ∈ B₁ ×ˢ B₂,
          (∑ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (χ (ab.2 : ZMod q) * starRingEnd ℂ (χ (ab.1 : ZMod q)))) =
          if (ab.2 : ZMod q) = (u : ZMod q) * (ab.1 : ZMod q) then (Nat.totient q : ℂ) else 0 := by
        intro ab hab
        simp only [B₁, B₂, Finset.mem_product, Finset.mem_filter] at hab
        rcases (ZMod.isUnit_iff_coprime ab.1 q).mpr hab.1.2 with ⟨v1, hv1⟩
        rcases (ZMod.isUnit_iff_coprime ab.2 q).mpr hab.2.2 with ⟨v2, hv2⟩
        rw [← hv1, ← hv2]
        have hrew : ∀ χ : DirichletCharacter ℂ q,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (χ (v2 : ZMod q) * starRingEnd ℂ (χ (v1 : ZMod q))) =
            χ ((u⁻¹ * v2 * v1⁻¹ : (ZMod q)ˣ) : ZMod q) := by
          intro χ
          rw [hchar_norm1 χ v1, ← map_mul, ← map_mul, Units.val_mul, Units.val_mul, mul_assoc]
        rw [Finset.sum_congr rfl (fun χ _ => hrew χ), DirichletCharacter.sum_characters_eq ℂ]
        have hiff : ((u⁻¹ * v2 * v1⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 ↔
            (v2 : ZMod q) = (u : ZMod q) * (v1 : ZMod q) := by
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
      unfold setPairCount
      simp only [ZMod.natCast_zmod_val, mul_comm]; rfl
    have hsplit_one : (∑ χ : DirichletCharacter ℂ q,
        χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ))) =
        ((coprimeCard A₁ q : ℂ) * (coprimeCard A₂ q : ℂ)) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ q))
        (fun χ => χ ≠ 1)
        (fun χ => χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (S₂ χ * starRingEnd ℂ (S₁ χ)))).symm
      rw [hpart, add_comm]
      congr 1
      have hsing : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ ≠ 1) = {1} := by
        ext χ; simp
      rw [hsing, Finset.sum_singleton]
      have h1u : (1 : DirichletCharacter ℂ q) ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 :=
        MulChar.one_apply (Units.isUnit u⁻¹)
      rw [h1u, one_mul]
      dsimp only [S₁, S₂]
      rw [hS_one A₁, hS_one A₂, map_natCast, mul_comm]
    push_cast
    rw [hN_eq, hsplit_one, mul_add]
    ring
  -- Parseval: sum over u of |E(u)|^2 = (1/phi(q)) * sum_{chi != 1} |S2 chi|^2 * |S1 chi|^2
  have hparseval : (∑ u : (ZMod q)ˣ,
      ((setPairCount A₁ A₂ q (u : ZMod q).val : ℝ) -
        ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)) ^ 2) =
      (1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖S₁ χ‖ ^ 2 * ‖S₂ χ‖ ^ 2 := by
    set F := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
    set c : DirichletCharacter ℂ q → ℂ := fun χ => S₂ χ * starRingEnd ℂ (S₁ χ)
    have hnorm_eq : ∀ u : (ZMod q)ˣ,
        ((setPairCount A₁ A₂ q (u : ZMod q).val : ℝ) -
          ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)) ^ 2 =
        (1 / (Nat.totient q : ℝ) ^ 2) *
          Complex.re ((∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
            starRingEnd ℂ (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ)) := by
      intro u
      set x : ℝ := (setPairCount A₁ A₂ q (u : ZMod q).val : ℝ) -
        ((coprimeCard A₁ q : ℝ) * (coprimeCard A₂ q : ℝ)) / (Nat.totient q : ℝ)
      have hxC : (x : ℂ) = (1 / (Nat.totient q : ℂ)) *
          ∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ := by
        dsimp only [x]
        push_cast
        exact hfourier u
      have hsq : (x ^ 2 : ℝ) = Complex.re ((x : ℂ) * starRingEnd ℂ (x : ℂ)) := by
        rw [Complex.conj_ofReal]; simp [sq]
      rw [hsq, hxC, map_mul, map_div₀, map_one, Complex.conj_natCast]
      have hre : Complex.re (((1 / (Nat.totient q : ℂ)) *
            ∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
          ((1 / (Nat.totient q : ℂ)) *
            starRingEnd ℂ (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ))) =
          (1 / (Nat.totient q : ℝ) ^ 2) *
            Complex.re ((∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
              starRingEnd ℂ (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ)) := by
        have hfac : ((1 / (Nat.totient q : ℂ)) *
              ∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
            ((1 / (Nat.totient q : ℂ)) *
              starRingEnd ℂ (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ)) =
            (((1 / (Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ)) *
              ((∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
                starRingEnd ℂ (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ)) := by
          push_cast; ring
        rw [hfac, Complex.re_ofReal_mul]
      exact hre
    rw [Finset.sum_congr rfl (fun u _ => hnorm_eq u), ← Finset.mul_sum, ← Complex.re_sum]
    have horth : (∑ u : (ZMod q)ˣ,
        (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
          starRingEnd ℂ (∑ ψ ∈ F, ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c ψ)) =
        (Nat.totient q : ℂ) * ∑ χ ∈ F, ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ u : (ZMod q)ˣ,
          (∑ χ ∈ F, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c χ) *
            starRingEnd ℂ (∑ ψ ∈ F, ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c ψ) =
          ∑ χ ∈ F, ∑ ψ ∈ F,
            (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
              (c χ * starRingEnd ℂ (c ψ)) := by
        intro u
        rw [map_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro χ _
        apply Finset.sum_congr rfl; intro ψ _
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_comm]
      have hswap2 : ∀ χ ∈ F,
          (∑ u : (ZMod q)ˣ, ∑ ψ ∈ F,
            (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
              (c χ * starRingEnd ℂ (c ψ))) =
          ∑ ψ ∈ F, (∑ u : (ZMod q)ˣ,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
              (c χ * starRingEnd ℂ (c ψ)) := by
        intro χ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ψ _
        rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl hswap2]
      have horth_char : ∀ χ ∈ F, ∀ ψ ∈ F,
          (∑ u : (ZMod q)ˣ,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) =
          if χ = ψ then (Nat.totient q : ℂ) else 0 := by
        intro χ _ ψ _
        have hrew : ∀ u : (ZMod q)ˣ,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) =
            (χ * ψ⁻¹) ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
          intro u
          rw [hchar_norm1 ψ u⁻¹, inv_inv]
          have hinv : ψ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = ψ (u : ZMod q) := by
            have h1 : ψ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
              rw [← MulChar.mul_apply, inv_mul_cancel]; exact MulChar.one_apply (Units.isUnit u⁻¹)
            have h2 : ψ (u : ZMod q) * ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            have hne : ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
            exact mul_right_cancel₀ hne (h1.trans h2.symm)
          rw [MulChar.mul_apply, hinv]
        rw [Finset.sum_congr rfl (fun u _ => hrew u)]
        have hbij_inv : (∑ u : (ZMod q)ˣ, (χ * ψ⁻¹) ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) =
            ∑ u : (ZMod q)ˣ, (χ * ψ⁻¹) (u : ZMod q) := by
          refine Finset.sum_bij (fun u _ => u⁻¹) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => inv_injective h) (fun u _ => ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩)
            (fun _ _ => rfl)
        rw [hbij_inv]
        have hsum_all : (∑ u : (ZMod q)ˣ, (χ * ψ⁻¹) (u : ZMod q)) =
            ∑ x : ZMod q, (χ * ψ⁻¹) x := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ
              ((Finset.univ : Finset (ZMod q)ˣ).image (fun u : (ZMod q)ˣ => (u : ZMod q))))]
          · rw [Finset.sum_image (fun _ _ _ _ h => Units.ext h)]
          · intro x _ hx
            apply MulChar.map_nonunit
            intro hu
            apply hx
            exact Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, rfl⟩
        rw [hsum_all]
        by_cases hcp : χ = ψ
        · subst hcp
          rw [if_pos rfl, ← hsum_all, mul_inv_cancel]
          have hconst : ∀ u : (ZMod q)ˣ, (1 : DirichletCharacter ℂ q) (u : ZMod q) = 1 :=
            fun u => MulChar.one_apply (Units.isUnit u)
          rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
        · rw [if_neg hcp]
          have hne1 : χ * ψ⁻¹ ≠ 1 := by
            intro h1; apply hcp
            calc χ = (χ * ψ⁻¹) * ψ := by group
              _ = 1 * ψ := by rw [h1]
              _ = ψ := one_mul ψ
          exact MulChar.sum_eq_zero_of_ne_one hne1
      have hterm : ∀ χ ∈ F,
          (∑ ψ ∈ F, (∑ u : (ZMod q)ˣ,
            χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
              (c χ * starRingEnd ℂ (c ψ))) =
          (Nat.totient q : ℂ) * ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
        intro χ hχ
        have hrew2 : ∀ ψ ∈ F,
            (∑ u : (ZMod q)ˣ,
              χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * starRingEnd ℂ (ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) *
                (c χ * starRingEnd ℂ (c ψ)) =
            if ψ = χ then (Nat.totient q : ℂ) * (c χ * starRingEnd ℂ (c χ)) else 0 := by
          intro ψ hψ
          rw [horth_char χ hχ ψ hψ]
          by_cases h : ψ = χ
          · subst h; simp
          · have h' : χ ≠ ψ := fun he => h he.symm
            simp [h, h']
        rw [Finset.sum_congr rfl hrew2, Finset.sum_ite_eq', if_pos hχ,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [horth, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
    have hre_norm : ∀ χ ∈ F, Complex.re ((‖c χ‖ ^ 2 : ℝ) : ℂ) = ‖S₁ χ‖ ^ 2 * ‖S₂ χ‖ ^ 2 := by
      intro χ _
      rw [Complex.ofReal_re]
      dsimp only [c]
      rw [norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
    rw [Finset.sum_congr rfl hre_norm]
    have hphi_ne : (Nat.totient q : ℝ) ≠ 0 := hphi_pos.ne'
    field_simp
  rw [hparseval]
  have hamgm : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      ‖S₁ χ‖ ^ 2 * ‖S₂ χ‖ ^ 2) ≤
      (1 / 2) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖S₁ χ‖ ^ 4) +
      (1 / 2) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖S₂ χ‖ ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro χ _
    nlinarith [sq_nonneg (‖S₁ χ‖ ^ 2 - ‖S₂ χ‖ ^ 2)]
  calc (1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖S₁ χ‖ ^ 2 * ‖S₂ χ‖ ^ 2
      ≤ (1 / (Nat.totient q : ℝ)) *
        ((1 / 2) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖S₁ χ‖ ^ 4) +
        (1 / 2) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖S₂ χ‖ ^ 4)) := mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = _ := by ring

/-- Dyadic 4th moment bound over primitive characters for ANY subset A of Icc 1 P2,
    via multiplicative_large_sieve + divisor_card_le_rpow (parametric in eps > 0). -/
lemma general_set_fourth_moment_dyadic_large_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ls : ℝ, 0 < C_ls ∧ ∀ (P₂ R : ℕ) (A : Finset ℕ), 1 ≤ P₂ → 1 ≤ R → A ⊆ Finset.Icc 1 P₂ →
      (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4)) ≤
        C_ls * (P₂ : ℝ) ^ (2 * ε) * ((P₂ : ℝ) ^ 4 / (R : ℝ) + (R : ℝ) * (P₂ : ℝ) ^ 2) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε) hε
  refine ⟨24 * Cd, by positivity, fun P₂ R A hP₂ hR hA_sub => ?_⟩
  set r2 : ℕ → ℂ := fun k => (((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card : ℂ)
  have hsq_eq : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      (∑ a ∈ A, χ (a : ZMod q)) ^ 2 = ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q) := by
    intro q χ
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmap : ∀ ab ∈ A ×ˢ A, ab.1 * ab.2 ∈ Finset.Icc 1 (P₂ ^ 2) := by
      intro ab hab
      simp only [Finset.mem_product] at hab
      have h1 := Finset.mem_Icc.mp (hA_sub hab.1)
      have h2 := Finset.mem_Icc.mp (hA_sub hab.2)
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro k _
    have hconst : ∀ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k),
        χ (ab.1 : ZMod q) * χ (ab.2 : ZMod q) = χ (k : ZMod q) := by
      intro ab hab
      rw [← map_mul, ← Nat.cast_mul, (Finset.mem_filter.mp hab).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Pointwise bound: ‖r2 k‖ <= (Nat.divisors k).card <= Cd * (P2^2)^eps = Cd * P2^(2*eps)
  have hr2_le : ∀ k ∈ Finset.Icc 1 (P₂ ^ 2),
      ‖r2 k‖ ≤ Cd * (P₂ : ℝ) ^ (2 * ε) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hcard_le : ((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card ≤ (Nat.divisors k).card := by
      let f : ℕ × ℕ → ℕ := fun ab => ab.1
      have hf_mem : ∀ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k), f ab ∈ Nat.divisors k := by
        intro ab hab
        have hmul : ab.1 * ab.2 = k := (Finset.mem_filter.mp hab).2
        exact Nat.mem_divisors.mpr ⟨⟨ab.2, hmul.symm⟩, by omega⟩
      have hf_inj : Set.InjOn f (((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)) : Set (ℕ × ℕ)) := by
        intro ab₁ h₁ ab₂ h₂ heq
        have hm₁ : ab₁.1 * ab₁.2 = k := (Finset.mem_filter.mp h₁).2
        have hm₂ : ab₂.1 * ab₂.2 = k := (Finset.mem_filter.mp h₂).2
        have hpos : 0 < ab₁.1 := by
          have := (Finset.mem_Icc.mp (hA_sub (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1)).1
          omega
        dsimp only [f] at heq
        have h2 : ab₁.2 = ab₂.2 := by
          have : ab₁.1 * ab₁.2 = ab₁.1 * ab₂.2 := by rw [hm₁, ← hm₂, heq]
          exact Nat.eq_of_mul_eq_mul_left hpos this
        exact Prod.ext heq h2
      exact Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hnorm_eq : ‖r2 k‖ = (((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card : ℝ) := by
      dsimp only [r2]; exact Complex.norm_natCast _
    rw [hnorm_eq]
    have h1 : (((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card : ℝ) ≤ (Nat.divisors k).card := by
      exact_mod_cast hcard_le
    have h2 := hdiv k hk.1
    have hk_le : (k : ℝ) ^ ε ≤ ((P₂ ^ 2 : ℕ) : ℝ) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk.2) hε.le
    have hp2_pow : ((P₂ ^ 2 : ℕ) : ℝ) ^ ε = (P₂ : ℝ) ^ (2 * ε) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (P₂ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg P₂)]
      push_cast; rfl
    rw [hp2_pow] at hk_le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hk_le hCd_pos.le))
  have hr2_l2 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2 ≤
      Cd * (P₂ : ℝ) ^ (2 * ε) * (P₂ : ℝ) ^ 2 := by
    have hsum_r2 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ = (A.card : ℝ) ^ 2 := by
      have hmap : ∀ ab ∈ A ×ˢ A, ab.1 * ab.2 ∈ Finset.Icc 1 (P₂ ^ 2) := by
        intro ab hab
        simp only [Finset.mem_product] at hab
        have h1 := Finset.mem_Icc.mp (hA_sub hab.1)
        have h2 := Finset.mem_Icc.mp (hA_sub hab.2)
        exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
      have hcard_sum : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2),
          ((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card = (A ×ˢ A).card := by
        have h1 := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
      have h1 : ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ =
          ((∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ((A ×ˢ A).filter (fun ab => ab.1 * ab.2 = k)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro k _
        dsimp only [r2]; exact Complex.norm_natCast _
      rw [h1, hcard_sum, Finset.card_product, Nat.cast_mul, sq]
    have hA_card : (A.card : ℝ) ≤ (P₂ : ℝ) := by
      have h1 : A.card ≤ (Finset.Icc 1 P₂).card := Finset.card_le_card hA_sub
      rw [Nat.card_Icc] at h1
      have : A.card ≤ P₂ := by omega
      exact_mod_cast this
    calc ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), (Cd * (P₂ : ℝ) ^ (2 * ε)) * ‖r2 k‖ := by
          apply Finset.sum_le_sum; intro k hk
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hr2_le k hk) (norm_nonneg _)
      _ = (Cd * (P₂ : ℝ) ^ (2 * ε)) * ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ :=
          (Finset.mul_sum _ _ _).symm
      _ = (Cd * (P₂ : ℝ) ^ (2 * ε)) * (A.card : ℝ) ^ 2 := by rw [hsum_r2]
      _ ≤ (Cd * (P₂ : ℝ) ^ (2 * ε)) * (P₂ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hls := multiplicative_large_sieve (Q := 2 * R) (by omega) 0 (P₂ ^ 2) r2
  simp only [zero_add] at hls
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hstep : (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4)) ≤
      (1 / (R : ℝ)) * ∑ q ∈ Finset.Icc 1 (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4)
        ≤ ∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (R : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2)) := by
          apply Finset.sum_le_sum; intro q hq
          simp only [Finset.mem_Icc] at hq
          have hnorm4 : ∀ χ : DirichletCharacter ℂ q,
              ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4 =
                ‖∑ k ∈ Finset.Icc 1 (P₂ ^ 2), r2 k * χ (k : ZMod q)‖ ^ 2 := by
            intro χ; rw [← hsq_eq q χ, norm_pow]; ring
          have hsum_eq : (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
                ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4) =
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
  have hconst_le : 4 * ((P₂ ^ 2 : ℕ) : ℝ) + 4 * ((2 * R : ℕ) : ℝ) ^ 2 + 4 ≤
      24 * ((P₂ : ℝ) ^ 2 + (R : ℝ) ^ 2) := by
    have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hP₂
    push_cast
    nlinarith
  calc (∑ q ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ a ∈ A, χ (a : ZMod q)‖ ^ 4))
      ≤ (1 / (R : ℝ)) * ((4 * ((P₂ ^ 2 : ℕ) : ℝ) + 4 * ((2 * R : ℕ) : ℝ) ^ 2 + 4) *
          ∑ k ∈ Finset.Icc 1 (P₂ ^ 2), ‖r2 k‖ ^ 2) :=
        hstep.trans (mul_le_mul_of_nonneg_left hls (by positivity))
    _ ≤ (1 / (R : ℝ)) * ((24 * ((P₂ : ℝ) ^ 2 + (R : ℝ) ^ 2)) *
          (Cd * (P₂ : ℝ) ^ (2 * ε) * (P₂ : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hconst_le hr2_l2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = 24 * Cd * (P₂ : ℝ) ^ (2 * ε) * ((P₂ : ℝ) ^ 4 / (R : ℝ) + (R : ℝ) * (P₂ : ℝ) ^ 2) := by
        have hR_ne : (R : ℝ) ≠ 0 := hR_pos.ne'
        field_simp

/-- Trivial period bound: for any non-principal Dirichlet character mod f (f >= 2) and any
    interval [a, b], the character sum has norm <= f. -/
lemma char_sum_Icc_le_modulus {f : ℕ} (hf : 2 ≤ f) (χ : DirichletCharacter ℂ f) (hχ : χ ≠ 1)
    (a b : ℕ) :
    ‖∑ m ∈ Finset.Icc a b, χ (m : ZMod f)‖ ≤ (f : ℝ) := by
  have hf_pos : 0 < f := by omega
  have : NeZero f := ⟨hf_pos.ne'⟩
  -- Sum over any complete block [c, c + f - 1] is zero
  have hblock : ∀ c : ℕ, ∑ m ∈ Finset.range f, χ ((c + m : ℕ) : ZMod f) = 0 := by
    intro c
    have hbij : ∑ m ∈ Finset.range f, χ ((c + m : ℕ) : ZMod f) = ∑ x : ZMod f, χ x := by
      refine Finset.sum_bij (fun m _ => ((c + m : ℕ) : ZMod f))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
        have h1 : (m₁ : ZMod f) = (m₂ : ZMod f) := by
          push_cast at heq; exact add_left_cancel heq
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hm₁, ZMod.val_natCast_of_lt hm₂] at h2
        exact h2
      · intro x _
        set m := (x - (c : ZMod f)).val
        refine ⟨m, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        push_cast
        dsimp only [m]
        rw [ZMod.natCast_zmod_val]; ring
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  -- By strong induction on length L = b + 1 - a
  have hrange : ∀ (L c : ℕ), ‖∑ m ∈ Finset.range L, χ ((c + m : ℕ) : ZMod f)‖ ≤ (f : ℝ) := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro c
      by_cases hLf : L < f
      · calc ‖∑ m ∈ Finset.range L, χ ((c + m : ℕ) : ZMod f)‖
            ≤ ∑ m ∈ Finset.range L, ‖χ ((c + m : ℕ) : ZMod f)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.range L, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro m _
              by_cases hu : IsUnit (((c + m : ℕ) : ZMod f))
              · rcases hu with ⟨u, hu⟩
                rw [← hu]
                have hpow : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
                  rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                    Units.val_one, map_one, norm_one]
                have hpos : 0 < Fintype.card (ZMod f)ˣ := Fintype.card_pos
                by_contra hgt; push_neg at hgt
                have : 1 ^ Fintype.card (ZMod f)ˣ < ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ :=
                  pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
                rw [one_pow] at this; linarith
              · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
          _ = (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ ≤ (f : ℝ) := by exact_mod_cast hLf.le
      · have hge : f ≤ L := by omega
        have hsplit : ∑ m ∈ Finset.range L, χ ((c + m : ℕ) : ZMod f) =
            (∑ m ∈ Finset.range f, χ ((c + m : ℕ) : ZMod f)) +
            ∑ m ∈ Finset.range (L - f), χ (((c + f) + m : ℕ) : ZMod f) := by
          have hL : L = f + (L - f) := by omega
          conv_lhs => rw [hL]
          rw [Finset.sum_range_add]
          congr 1
          apply Finset.sum_congr rfl; intro m _
          rw [add_assoc]
        rw [hsplit, hblock c, zero_add]
        exact ih (L - f) (by omega) (c + f)
  by_cases hab : a ≤ b
  · have heq : ∑ m ∈ Finset.Icc a b, χ (m : ZMod f) =
        ∑ m ∈ Finset.range (b + 1 - a), χ ((a + m : ℕ) : ZMod f) := by
      symm
      refine Finset.sum_bij (fun m _ => a + m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm; simp only [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨m - a, Finset.mem_range.mpr (by omega), by omega⟩
    rw [heq]
    exact hrange (b + 1 - a) a
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

/-- Brun pure sieve bound for character sums over roughInterval P1 P2 z0:
    for any non-principal chi mod f (f >= 2) and any truncation parameter k,
    ‖sum_{b in roughInterval} chi(b)‖ <= P2 * (log z0 + 1)^(2k+1) / (2k+1)! + (f + z0) * z0^(2k). -/
theorem roughInterval_char_sum_bound {P₁ P₂ z₀ k f : ℕ} (hP₁₂ : P₁ ≤ P₂) (hz₀ : 2 ≤ z₀)
    (hf : 2 ≤ f) (χ : DirichletCharacter ℂ f) (hχ : χ ≠ 1) :
    ‖∑ b ∈ roughInterval P₁ P₂ z₀, χ (b : ZMod f)‖ ≤
      (P₂ : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) +
        ((f : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) := by
  set I := Finset.Icc (P₁ + 1) P₂
  set Pall := (Finset.range z₀).filter Nat.Prime
  set S : ℕ → Finset ℕ := fun b => Pall.filter (fun p => p ∣ b)
  -- Helper: b in roughInterval iff S b = empty
  have hrough_iff : ∀ b ∈ I, b ∈ roughInterval P₁ P₂ z₀ ↔ S b = ∅ := by
    intro b hb
    simp only [roughInterval, Finset.mem_filter, S, Finset.eq_empty_iff_forall_notMem, Pall]
    exact ⟨fun h p hp => h.2 p hp.1 hp.2, fun h => ⟨hb, fun p hp hdvd => h p ⟨hp, hdvd⟩⟩⟩
  -- Truncated Mobius weight w(b) = sum_{T subseteq S b, |T| <= 2k} (-1)^|T|
  set w : ℕ → ℝ := fun b =>
    ∑ T ∈ (S b).powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card
  set err : ℕ → ℝ := fun b => w b - (if b ∈ roughInterval P₁ P₂ z₀ then 1 else 0)
  have herr_bounds : ∀ b ∈ I,
      0 ≤ err b ∧ err b ≤ (((S b).powersetCard (2 * k + 1)).card : ℝ) := by
    intro b hb
    have hbrun := brun_pure_sieve_subset_bounds (S b) k
    have hite : (if b ∈ roughInterval P₁ P₂ z₀ then (1 : ℝ) else 0) =
        (if S b = ∅ then (1 : ℝ) else 0) := by
      by_cases h : b ∈ roughInterval P₁ P₂ z₀
      · rw [if_pos h, if_pos ((hrough_iff b hb).mp h)]
      · rw [if_neg h, if_neg (fun hs => h ((hrough_iff b hb).mpr hs))]
    dsimp only [err, w]
    rw [hite]
    constructor
    · linarith [hbrun.2]
    · have hdiff : (∑ T ∈ (S b).powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card) -
          (∑ T ∈ (S b).powerset.filter (fun T => T.card ≤ 2 * k + 1), (-1 : ℝ) ^ T.card) =
          (((S b).powersetCard (2 * k + 1)).card : ℝ) := by
        have hpart : (S b).powerset.filter (fun T => T.card ≤ 2 * k + 1) =
            ((S b).powerset.filter (fun T => T.card ≤ 2 * k)) ∪ (S b).powersetCard (2 * k + 1) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hc : T.card ≤ 2 * k
            · left; exact ⟨h1, hc⟩
            · right; exact ⟨h1, by omega⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
        have hdisj : Disjoint ((S b).powerset.filter (fun T => T.card ≤ 2 * k))
            ((S b).powersetCard (2 * k + 1)) := by
          rw [Finset.disjoint_left]; intro T h1 h2
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hodd : ∀ T ∈ (S b).powersetCard (2 * k + 1), (-1 : ℝ) ^ T.card = -1 := by
          intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2, pow_add, pow_mul]; norm_num
        rw [Finset.sum_congr rfl hodd, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith [hbrun.1]
  -- Split sum_{b in roughInterval} chi(b) = sum_{b in I} w(b) chi(b) - sum_{b in I} err(b) chi(b)
  have hsplit_sum : ∑ b ∈ roughInterval P₁ P₂ z₀, χ (b : ZMod f) =
      (∑ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f)) -
      (∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)) := by
    have hrough_sub : roughInterval P₁ P₂ z₀ =
        I.filter (fun b => b ∈ roughInterval P₁ P₂ z₀) := by
      ext b
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
    rw [hrough_sub, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    dsimp only [err]
    by_cases h : b ∈ roughInterval P₁ P₂ z₀ <;> simp [h] <;> ring
  rw [hsplit_sum]
  -- Helper: divisibility by product of primes in T subseteq Pall iff T subseteq S b
  have hprod_dvd_iff : ∀ (T : Finset ℕ), T ⊆ Pall → ∀ b : ℕ,
      (∏ p ∈ T, p) ∣ b ↔ T ⊆ S b := by
    intro T hT b
    have hprimes : ∀ p ∈ T, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hT hp)).2
    constructor
    · intro hdvd p hp
      exact Finset.mem_filter.mpr ⟨hT hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩
    · intro hsub
      clear hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hp_mem : p ∈ insert p s := Finset.mem_insert_self p s
        have hs_sub : s ⊆ S b := (Finset.subset_insert p s).trans hsub
        have hs_primes : ∀ q ∈ s, Nat.Prime q := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes (hprimes p hp_mem) (hs_primes q hq)).mpr (fun h => hp (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp (hsub hp_mem)).2 (ih hs_primes hs_sub)
  -- Helper: product of primes in T subseteq Pall is injective on T and bounded by z0^|T|
  have hprod_inj : ∀ r : ℕ,
      Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        ((Pall.powerset.filter (fun T => T.card ≤ r)) : Set (Finset ℕ)) := by
    intro r T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
    have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
    ext p
    have hmem : ∀ T : Finset ℕ, T ⊆ Pall → (p ∈ T ↔ Nat.Prime p ∧ p ∣ ∏ q ∈ T, q) := by
      intro T hT
      constructor
      · intro hp; exact ⟨(Finset.mem_filter.mp (hT hp)).2, Finset.dvd_prod_of_mem _ hp⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        have hq_p : Nat.Prime q := (Finset.mem_filter.mp (hT hq)).2
        rcases hq_p.eq_one_or_self_of_dvd p hpq with h1' | h2'
        · exact absurd h1' hp.ne_one
        · exact h2' ▸ hq
    rw [hmem T₁ h1, hmem T₂ h2, heq]
  have hprod_le : ∀ (T : Finset ℕ), T ⊆ Pall → 1 ≤ ∏ p ∈ T, p ∧ ∏ p ∈ T, p ≤ z₀ ^ T.card := by
    intro T hT
    constructor
    · exact Finset.one_le_prod' (fun p hp => (Finset.mem_filter.mp (hT hp)).2.one_le)
    · calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, z₀ :=
            Finset.prod_le_prod' (fun p hp => (Finset.mem_range.mp (Finset.mem_filter.mp (hT hp)).1).le)
        _ = z₀ ^ T.card := Finset.prod_const z₀
  -- Bound Part 1: ‖sum_{b in I} w(b) chi(b)‖ <= f * z0^(2k)
  have hpart1 : ‖∑ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f)‖ ≤ (f : ℝ) * (z₀ : ℝ) ^ (2 * k) := by
    have hswap : (∑ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f)) =
        ∑ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
          ((-1 : ℂ) ^ T.card) * ∑ b ∈ I.filter (fun b => (∏ p ∈ T, p) ∣ b), χ (b : ZMod f) := by
      have h1 : ∀ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f) =
          ∑ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
            if (∏ p ∈ T, p) ∣ b then ((-1 : ℂ) ^ T.card) * χ (b : ZMod f) else 0 := by
        intro b _
        dsimp only [w]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        have hsub_eq : (S b).powerset.filter (fun T => T.card ≤ 2 * k) =
            (Pall.powerset.filter (fun T => T.card ≤ 2 * k)).filter (fun T => (∏ p ∈ T, p) ∣ b) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hTS, hc⟩
            have hTP : T ⊆ Pall := hTS.trans (Finset.filter_subset _ _)
            exact ⟨⟨hTP, hc⟩, (hprod_dvd_iff T hTP b).mpr hTS⟩
          · rintro ⟨⟨hTP, hc⟩, hdvd⟩
            exact ⟨(hprod_dvd_iff T hTP b).mp hdvd, hc⟩
        rw [hsub_eq, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro T _
        by_cases hd : (∏ p ∈ T, p) ∣ b
        · simp [hd]
        · simp [hd]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hswap]
    have hper_T : ∀ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
        ‖((-1 : ℂ) ^ T.card) * ∑ b ∈ I.filter (fun b => (∏ p ∈ T, p) ∣ b), χ (b : ZMod f)‖ ≤
          (f : ℝ) := by
      intro T hT
      have hTP : T ⊆ Pall := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      set d := ∏ p ∈ T, p
      have hd_pos : 1 ≤ d := (hprod_le T hTP).1
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      -- Rewrite sum over b in I with d | b as chi(d) * sum_{m in Icc a_d b_d} chi(m)
      set a_d := (P₁ + 1 + d - 1) / d
      set b_d := P₂ / d
      have hbij : ∑ b ∈ I.filter (fun b => d ∣ b), χ (b : ZMod f) =
          χ (d : ZMod f) * ∑ m ∈ Finset.Icc a_d b_d, χ (m : ZMod f) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          simp only [Finset.mem_filter, I, Finset.mem_Icc]
          have hlo : P₁ + 1 ≤ d * m := by
            have hsub : P₁ + 1 + d - 1 = P₁ + d := by omega
            have h1 : (P₁ + d) / d * d ≤ m * d :=
              Nat.mul_le_mul_right d (by dsimp only [a_d] at hm; rw [← hsub]; exact hm.1)
            have h2 := Nat.div_add_mod (P₁ + d) d
            have h3 := Nat.mod_lt (P₁ + d) (by omega : 0 < d)
            nlinarith
          have hhi : d * m ≤ P₂ := by
            have h1 : d * m ≤ d * (P₂ / d) := Nat.mul_le_mul_left d hm.2
            exact h1.trans (Nat.mul_div_le P₂ d)
          exact ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
        · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
        · intro b hb
          simp only [Finset.mem_filter, I, Finset.mem_Icc] at hb
          rcases hb.2 with ⟨m, rfl⟩
          refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · dsimp only [a_d]
            have hmul_eq : (m + 1) * d = d * m + d := by ring
            have hlt : (P₁ + 1 + d - 1) / d < m + 1 :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega)
            omega
          · dsimp only [b_d]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        · intro m _; rw [Nat.cast_mul, map_mul]
      rw [hbij, norm_mul]
      have hchi_le1 : ‖χ (d : ZMod f)‖ ≤ 1 := by
        have : NeZero f := ⟨by omega⟩
        by_cases hu : IsUnit (d : ZMod f)
        · rcases hu with ⟨u, hu⟩
          rw [← hu]
          have hpow : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
            rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
              Units.val_one, map_one, norm_one]
          have hpos : 0 < Fintype.card (ZMod f)ˣ := Fintype.card_pos
          by_contra hgt; push_neg at hgt
          have : 1 ^ Fintype.card (ZMod f)ˣ < ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ :=
            pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
          rw [one_pow] at this; linarith
        · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
      calc ‖χ (d : ZMod f)‖ * ‖∑ m ∈ Finset.Icc a_d b_d, χ (m : ZMod f)‖
          ≤ 1 * (f : ℝ) := mul_le_mul hchi_le1 (char_sum_Icc_le_modulus hf χ hχ a_d b_d)
            (norm_nonneg _) (by norm_num)
        _ = (f : ℝ) := one_mul _
    have hcard_T : (Pall.powerset.filter (fun T => T.card ≤ 2 * k)).card ≤ z₀ ^ (2 * k) := by
      have hmaps : ∀ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
          (∏ p ∈ T, p) ∈ Finset.Icc 1 (z₀ ^ (2 * k)) := by
        intro T hT
        have hTP : T ⊆ Pall := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hle : T.card ≤ 2 * k := (Finset.mem_filter.mp hT).2
        have hp := hprod_le T hTP
        exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.trans (Nat.pow_le_pow_right (by omega) hle)⟩
      calc (Pall.powerset.filter (fun T => T.card ≤ 2 * k)).card
          ≤ (Finset.Icc 1 (z₀ ^ (2 * k))).card :=
            Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) hmaps (hprod_inj (2 * k))
        _ = z₀ ^ (2 * k) := by rw [Nat.card_Icc]; simp
    calc ‖∑ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
            ((-1 : ℂ) ^ T.card) * ∑ b ∈ I.filter (fun b => (∏ p ∈ T, p) ∣ b), χ (b : ZMod f)‖
        ≤ ∑ T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k),
            ‖((-1 : ℂ) ^ T.card) * ∑ b ∈ I.filter (fun b => (∏ p ∈ T, p) ∣ b), χ (b : ZMod f)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _T ∈ Pall.powerset.filter (fun T => T.card ≤ 2 * k), (f : ℝ) :=
          Finset.sum_le_sum hper_T
      _ = ((Pall.powerset.filter (fun T => T.card ≤ 2 * k)).card : ℝ) * (f : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((z₀ ^ (2 * k) : ℕ) : ℝ) * (f : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_T) (Nat.cast_nonneg f)
      _ = (f : ℝ) * (z₀ : ℝ) ^ (2 * k) := by push_cast; ring
  -- Bound Part 2: ‖sum_{b in I} err(b) chi(b)‖ <= P2 * (log z0 + 1)^(2k+1)/(2k+1)! + z0^(2k+1)
  have hpart2 : ‖∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)‖ ≤
      (P₂ : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) +
        (z₀ : ℝ) ^ (2 * k + 1) := by
    have hchi_le1 : ∀ b : ℕ, ‖χ (b : ZMod f)‖ ≤ 1 := by
      intro b
      have : NeZero f := ⟨by omega⟩
      by_cases hu : IsUnit (b : ZMod f)
      · rcases hu with ⟨u, hu⟩
        rw [← hu]
        have hpow : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
          rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
            Units.val_one, map_one, norm_one]
        have hpos : 0 < Fintype.card (ZMod f)ˣ := Fintype.card_pos
        by_contra hgt; push_neg at hgt
        have : 1 ^ Fintype.card (ZMod f)ˣ < ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ :=
          pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
        rw [one_pow] at this; linarith
      · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
    have hstep1 : ‖∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)‖ ≤
        ∑ T ∈ Pall.powersetCard (2 * k + 1),
          ((I.filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) := by
      calc ‖∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)‖
          ≤ ∑ b ∈ I, ‖((err b : ℝ) : ℂ) * χ (b : ZMod f)‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ I, (((S b).powersetCard (2 * k + 1)).card : ℝ) := by
            apply Finset.sum_le_sum; intro b hb
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (herr_bounds b hb).1]
            calc err b * ‖χ (b : ZMod f)‖ ≤ err b * 1 :=
                  mul_le_mul_of_nonneg_left (hchi_le1 b) (herr_bounds b hb).1
              _ = err b := mul_one _
              _ ≤ (((S b).powersetCard (2 * k + 1)).card : ℝ) := (herr_bounds b hb).2
        _ = ∑ T ∈ Pall.powersetCard (2 * k + 1),
              ((I.filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) := by
            have h1 : ∀ b ∈ I, (((S b).powersetCard (2 * k + 1)).card : ℝ) =
                ∑ T ∈ Pall.powersetCard (2 * k + 1),
                  if (∏ p ∈ T, p) ∣ b then (1 : ℝ) else 0 := by
              intro b _
              have hsub_eq : (S b).powersetCard (2 * k + 1) =
                  (Pall.powersetCard (2 * k + 1)).filter (fun T => (∏ p ∈ T, p) ∣ b) := by
                ext T
                simp only [Finset.mem_filter, Finset.mem_powersetCard]
                constructor
                · rintro ⟨hTS, hc⟩
                  have hTP : T ⊆ Pall := hTS.trans (Finset.filter_subset _ _)
                  exact ⟨⟨hTP, hc⟩, (hprod_dvd_iff T hTP b).mpr hTS⟩
                · rintro ⟨⟨hTP, hc⟩, hdvd⟩
                  exact ⟨(hprod_dvd_iff T hTP b).mp hdvd, hc⟩
              rw [hsub_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro T _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_mult : ∀ T ∈ Pall.powersetCard (2 * k + 1),
        ((I.filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) ≤
          (P₂ : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) + 1 := by
      intro T hT
      have hTP : T ⊆ Pall := (Finset.mem_powersetCard.mp hT).1
      set d := ∏ p ∈ T, p
      have hd_pos : 1 ≤ d := (hprod_le T hTP).1
      have hsub : I.filter (fun b => d ∣ b) ⊆ (Finset.Icc 1 (P₂ / d)).image (fun m => d * m) := by
        intro b hb
        simp only [Finset.mem_filter, I, Finset.mem_Icc] at hb
        rcases hb.2 with ⟨m, rfl⟩
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by nlinarith,
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
      have hc : (I.filter (fun b => d ∣ b)).card ≤ P₂ / d := by
        calc (I.filter (fun b => d ∣ b)).card
            ≤ ((Finset.Icc 1 (P₂ / d)).image (fun m => d * m)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (P₂ / d)).card := Finset.card_image_le
          _ = P₂ / d := by rw [Nat.card_Icc]; simp
      have hcast : ((I.filter (fun b => d ∣ b)).card : ℝ) ≤ (P₂ : ℝ) / (d : ℝ) := by
        have h1 : ((I.filter (fun b => d ∣ b)).card : ℝ) ≤ ((P₂ / d : ℕ) : ℝ) := by exact_mod_cast hc
        have h2 : ((P₂ / d : ℕ) : ℝ) ≤ (P₂ : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
          exact_mod_cast Nat.div_mul_le_self P₂ d
        exact h1.trans h2
      linarith
    -- Elementary multinomial inequality: sum_{T in Pall.powersetCard r} prod_{p in T} (1/p)
    -- <= (sum_{p in Pall} 1/p)^r / r!
    have hpow_sum : ∀ r : ℕ,
        (Nat.factorial r : ℝ) *
          (∑ T ∈ Pall.powersetCard r, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤
          (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep : (r + 1 : ℝ) *
            (∑ T ∈ Pall.powersetCard (r + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤
            (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) *
              (∑ U ∈ Pall.powersetCard r, (1 : ℝ) / ((∏ q ∈ U, q : ℕ) : ℝ)) := by
          -- Count each (r+1)-subset T by its (r+1) elements p in T, writing T = insert p (T.erase p)
          have hdouble : (r + 1 : ℝ) *
              (∑ T ∈ Pall.powersetCard (r + 1), (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) =
              ∑ T ∈ Pall.powersetCard (r + 1), ∑ p ∈ T,
                (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / ((∏ q ∈ T.erase p, q : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro T hT
            have hcardT : T.card = r + 1 := (Finset.mem_powersetCard.mp hT).2
            have hconst : ∀ p ∈ T, (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / ((∏ q ∈ T.erase p, q : ℕ) : ℝ)) =
                (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
              intro p hp
              rw [one_div_mul_one_div, ← Nat.cast_mul, Finset.mul_prod_erase T (fun q => q) hp]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardT, nsmul_eq_mul]
            push_cast; rfl
          rw [hdouble, Finset.sum_mul_sum]
          -- Inject {(T, p) : T in Pall.powersetCard (r+1), p in T} into Pall x Pall.powersetCard r
          -- via (T, p) |-> (p, T.erase p)
          set Dom := (Pall.powersetCard (r + 1)).sigma (fun T => T)
          have hdom : (∑ T ∈ Pall.powersetCard (r + 1), ∑ p ∈ T,
                (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / ((∏ q ∈ T.erase p, q : ℕ) : ℝ))) =
              ∑ x ∈ Dom, (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / ((∏ q ∈ x.1.erase x.2, q : ℕ) : ℝ)) :=
            (Finset.sum_sigma (Pall.powersetCard (r + 1)) (fun T => T)
              (fun x => (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / ((∏ q ∈ x.1.erase x.2, q : ℕ) : ℝ)))).symm
          rw [hdom, ← Finset.sum_product']
          let f : (Σ _T : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun x => (x.2, x.1.erase x.2)
          have hf_mem : ∀ x ∈ Dom, f x ∈ Pall ×ˢ Pall.powersetCard r := by
            intro x hx
            simp only [Dom, Finset.mem_sigma, Finset.mem_powersetCard] at hx
            simp only [f, Finset.mem_product, Finset.mem_powersetCard]
            exact ⟨hx.1.1 hx.2, (Finset.erase_subset _ _).trans hx.1.1,
              by rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega⟩
          have hf_inj : Set.InjOn f (Dom : Set (Σ _T : Finset ℕ, ℕ)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Dom, Finset.mem_sigma] at hx₁ hx₂
            have h2 : x₁.2 = x₂.2 := congrArg Prod.fst heq
            have h1 : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := congrArg Prod.snd heq
            have hT : x₁.1 = x₂.1 := by
              rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, h1, h2]
            exact Sigma.ext hT (heq_of_eq h2)
          have hsum_img : (∑ x ∈ Dom, (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / ((∏ q ∈ x.1.erase x.2, q : ℕ) : ℝ))) =
              ∑ y ∈ Dom.image f, (1 : ℝ) / (y.1 : ℝ) * ((1 : ℝ) / ((∏ q ∈ y.2, q : ℕ) : ℝ)) := by
            rw [Finset.sum_image hf_inj]
          rw [hsum_img]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact hf_mem x hx
          · intro _ _ _; positivity
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
        calc ((r : ℝ) + 1) * (Nat.factorial r : ℝ) *
              (∑ T ∈ Pall.powersetCard (r + 1), (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))
            = (Nat.factorial r : ℝ) *
                (((r : ℝ) + 1) * (∑ T ∈ Pall.powersetCard (r + 1), (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))) := by ring
          _ ≤ (Nat.factorial r : ℝ) *
                ((∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) *
                  (∑ U ∈ Pall.powersetCard r, (1 : ℝ) / ((∏ q ∈ U, q : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
          _ = (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) *
                ((Nat.factorial r : ℝ) *
                  (∑ U ∈ Pall.powersetCard r, (1 : ℝ) / ((∏ q ∈ U, q : ℕ) : ℝ))) := by ring
          _ ≤ (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) ^ r :=
              mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun _ _ => by positivity))
    have hsum_Pall : ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) ≤ Real.log (z₀ : ℝ) + 1 := by
      have hsub : Pall ⊆ Finset.Icc 1 z₀ := by
        intro p hp
        simp only [Pall, Finset.mem_filter, Finset.mem_range] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1.le⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (harmonic_sum_le_log_add_one (D := z₀) (by omega))
    have hcard_T2 : (Pall.powersetCard (2 * k + 1)).card ≤ z₀ ^ (2 * k + 1) := by
      have hmaps : ∀ T ∈ Pall.powersetCard (2 * k + 1),
          (∏ p ∈ T, p) ∈ Finset.Icc 1 (z₀ ^ (2 * k + 1)) := by
        intro T hT
        have hTP : T ⊆ Pall := (Finset.mem_powersetCard.mp hT).1
        have hcard : T.card = 2 * k + 1 := (Finset.mem_powersetCard.mp hT).2
        have hp := hprod_le T hTP
        exact Finset.mem_Icc.mpr ⟨hp.1, hcard ▸ hp.2⟩
      have hinj2 : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
          ((Pall.powersetCard (2 * k + 1)) : Set (Finset ℕ)) := by
        intro T₁ h₁ T₂ h₂ heq
        apply hprod_inj (2 * k + 1)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.mem_powersetCard.mp h₁).1, (Finset.mem_powersetCard.mp h₁).2.le⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.mem_powersetCard.mp h₂).1, (Finset.mem_powersetCard.mp h₂).2.le⟩
        · exact heq
      calc (Pall.powersetCard (2 * k + 1)).card
          ≤ (Finset.Icc 1 (z₀ ^ (2 * k + 1))).card :=
            Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) hmaps hinj2
        _ = z₀ ^ (2 * k + 1) := by rw [Nat.card_Icc]; simp
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * k + 1)
    have hsum_inv_T : ∑ T ∈ Pall.powersetCard (2 * k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) ≤
        (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      exact (hpow_sum (2 * k + 1)).trans (pow_le_pow_left₀
        (Finset.sum_nonneg (fun _ _ => by positivity)) hsum_Pall (2 * k + 1))
    calc ‖∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)‖
        ≤ ∑ T ∈ Pall.powersetCard (2 * k + 1),
            ((I.filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) := hstep1
      _ ≤ ∑ T ∈ Pall.powersetCard (2 * k + 1), ((P₂ : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum hcard_mult
      _ = (P₂ : ℝ) * (∑ T ∈ Pall.powersetCard (2 * k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
            ((Pall.powersetCard (2 * k + 1)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro T _; ring
      _ ≤ (P₂ : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) +
            (z₀ : ℝ) ^ (2 * k + 1) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_inv_T (Nat.cast_nonneg P₂)
          have h2 : ((Pall.powersetCard (2 * k + 1)).card : ℝ) ≤ (z₀ : ℝ) ^ (2 * k + 1) := by
            exact_mod_cast hcard_T2
          linarith
  calc ‖(∑ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f)) -
        (∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f))‖
      ≤ ‖∑ b ∈ I, ((w b : ℝ) : ℂ) * χ (b : ZMod f)‖ +
        ‖∑ b ∈ I, ((err b : ℝ) : ℂ) * χ (b : ZMod f)‖ := norm_sub_le _ _
    _ ≤ (f : ℝ) * (z₀ : ℝ) ^ (2 * k) +
        ((P₂ : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) +
          (z₀ : ℝ) ^ (2 * k + 1)) := add_le_add hpart1 hpart2
    _ = (P₂ : ℝ) * ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) +
        ((f : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) := by rw [pow_succ]; ring

/-- Helper: sum_{d in Icc 1 N} 1 / d^2 <= 2. -/
private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; norm_num
    · have h1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Telescoping bound: sum_{d=1}^N 1/d^2 <= 2 - 1/N
      have htel : ∀ M : ℕ, 1 ≤ M → ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ihm =>
          by_cases hm : m = 0
          · subst hm; norm_num
          · have hm1 : 1 ≤ m := by omega
            have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
              have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
                div_le_div_iff₀ (sq_pos_of_pos hm1_pos) (mul_pos hm_pos hm1_pos)]
              push_cast; nlinarith
            linarith [ihm hm1]
      have := htel (N + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
