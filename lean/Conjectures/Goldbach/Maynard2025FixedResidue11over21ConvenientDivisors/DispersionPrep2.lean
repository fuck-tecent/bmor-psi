import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep2Part2
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section
section BarbanDavenportHalberstam
lemma parseval_apWeightC (N : ℝ) (q : ℕ) [NeZero q] (α : ℕ → ℂ) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) =
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ dyadicIoc N, α n * χ (n : ZMod q)‖ ^ 2 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  set S := (dyadicIoc N).filter (fun n => Nat.Coprime n q)
  set B := (Finset.range q).filter (fun b => Nat.Coprime b q)

  have hchar_S : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ dyadicIoc N, α n * χ (n : ZMod q)) = ∑ n ∈ S, α n * χ (n : ZMod q) := by
    intro χ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      simp [hcop, MulChar.map_nonunit χ hnu]

  have hap_eq : ∀ b ∈ B,
      (∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n) =
        (∑ n ∈ S.filter (fun n => n % q = b), α n) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n) := by
    intro b hb
    obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
    have hb_lt' : b < q := Finset.mem_range.mp hb_lt
    unfold apWeightC apWeightR
    have hsplit : (∑ n ∈ dyadicIoc N, α n *
          (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ)) =
        (∑ n ∈ dyadicIoc N, if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ dyadicIoc N, if Nat.Coprime n q then α n else 0) := by
      have hterm : ∀ n ∈ dyadicIoc N,
          α n * (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ) =
          (if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
          ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n q then α n else 0) := by
        intro n _; split_ifs <;> push_cast <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨hdy, hdvd⟩
        have hmod : n % q = b := by
          rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
          have hb_mod : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt')
          have h1 : ((n % q : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← hdvd]
          exact_mod_cast h1
        have hcop : Nat.Coprime n q := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
          exact hb_cop.symm
        exact ⟨⟨hdy, hcop⟩, hmod⟩
      · rintro ⟨⟨hdy, _⟩, hmod⟩
        refine ⟨hdy, ?_⟩
        rw [← Int.modEq_iff_dvd, Int.ModEq]
        have hb_mod : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt')
        rw [hb_mod, ← hmod, Int.natCast_emod]
    · rw [← Finset.sum_filter]

  have hall : (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 : ℝ) =
      (q.totient : ℝ) * ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hc : ∀ (χ : DirichletCharacter ℂ q) (n : ℕ), n ∈ S →
        conj (χ (n : ZMod q)) = χ (n : ZMod q)⁻¹ := by
      intro χ n hn
      have hx : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2
      have h1 : χ (n : ZMod q) * χ (n : ZMod q)⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit _ hx, map_one]
      have hnorm1 : ‖χ (n : ZMod q)‖ = 1 := by
        have hle1 := χ.norm_le_one (n : ZMod q)
        have hle2 := χ.norm_le_one (n : ZMod q)⁻¹
        have hprod : ‖χ (n : ZMod q)‖ * ‖χ (n : ZMod q)⁻¹‖ = 1 := by rw [← norm_mul, h1, norm_one]
        nlinarith [norm_nonneg (χ (n : ZMod q)), norm_nonneg (χ (n : ZMod q)⁻¹)]
      have hne : χ (n : ZMod q) ≠ 0 := by intro hz; rw [hz, norm_zero] at hnorm1; norm_num at hnorm1
      have hconj : conj (χ (n : ZMod q)) * χ (n : ZMod q) = 1 := by
        rw [Complex.conj_mul', hnorm1]; norm_num
      exact mul_right_cancel₀ hne (hconj.trans (by rw [mul_comm, h1]))
    calc ((∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)
        = ∑ χ : DirichletCharacter ℂ q,
            conj (∑ n ∈ S, α n * χ (n : ZMod q)) * (∑ n ∈ S, α n * χ (n : ZMod q)) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro χ _
          simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      _ = ∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (α n₁) * α n₂ *
            (∑ χ : DirichletCharacter ℂ q, χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q)) := by
          have hexp : ∀ χ : DirichletCharacter ℂ q,
              conj (∑ n ∈ S, α n * χ (n : ZMod q)) * (∑ n ∈ S, α n * χ (n : ZMod q)) =
              ∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (α n₁) * α n₂ * (χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q)) := by
            intro χ
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n₁ hn₁
            rw [map_mul, hc χ n₁ hn₁, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n₂ _; ring
          simp_rw [hexp]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro n₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro n₂ _
          rw [← Finset.mul_sum]
      _ = ∑ n₁ ∈ S, ∑ n₂ ∈ S,
            if (n₁ : ZMod q) = (n₂ : ZMod q) then (q.totient : ℂ) * (conj (α n₁) * α n₂) else 0 := by
          apply Finset.sum_congr rfl; intro n₁ hn₁
          apply Finset.sum_congr rfl; intro n₂ _
          have hu1 : IsUnit (n₁ : ZMod q) := (ZMod.isUnit_iff_coprime n₁ q).mpr (Finset.mem_filter.mp hn₁).2
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu1 (n₂ : ZMod q)]
          split_ifs <;> ring
      _ = (q.totient : ℂ) * ∑ b ∈ B,
            conj (∑ n ∈ S.filter (fun n => n % q = b), α n) * (∑ n ∈ S.filter (fun n => n % q = b), α n) := by
          have hmaps : ∀ n ∈ S, n % q ∈ B := by
            intro n hn
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hqpos), ?_⟩
            have hcop := (Finset.mem_filter.mp hn).2
            rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
            have hrec := Nat.gcd_rec q n
            rw [Nat.gcd_comm q n] at hrec; omega
          have hfib : (∑ n₁ ∈ S, ∑ n₂ ∈ S,
                if (n₁ : ZMod q) = (n₂ : ZMod q) then (q.totient : ℂ) * (conj (α n₁) * α n₂) else 0) =
              (q.totient : ℂ) * ∑ n₁ ∈ S, conj (α n₁) * (∑ n₂ ∈ S.filter (fun n₂ => n₂ % q = n₁ % q), α n₂) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro n₂ _
            have hiff : ((n₁ : ZMod q) = (n₂ : ZMod q)) ↔ n₂ % q = n₁ % q := by
              rw [ZMod.natCast_eq_natCast_iff', eq_comm]
            simp only [hiff]
          rw [hfib]; congr 1
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl; intro b _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n₁ hn₁
          rw [(Finset.mem_filter.mp hn₁).2]
      _ = (((q.totient : ℝ) * ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; congr 1
          apply Finset.sum_congr rfl; intro b _
          simpa only [Complex.ofReal_pow] using Complex.conj_mul' _

  have h1_val : ‖∑ n ∈ S, α n * (1 : DirichletCharacter ℂ q) (n : ZMod q)‖ ^ 2 = ‖∑ n ∈ S, α n‖ ^ 2 := by
    congr 2
    apply Finset.sum_congr rfl; intro n hn
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2), mul_one]
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 : ℝ) =
      ‖∑ n ∈ S, α n‖ ^ 2 +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [← h0, h1_val]; congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl); ext χ; simp

  have hcardB : (B.card : ℝ) = (q.totient : ℝ) := by
    have hnat : B.card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    exact_mod_cast hnat
  have hsum_F : (∑ b ∈ B, ∑ n ∈ S.filter (fun n => n % q = b), α n) = ∑ n ∈ S, α n := by
    refine Finset.sum_fiberwise_of_maps_to (fun n hn => ?_) _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hqpos), ?_⟩
    have hcop := (Finset.mem_filter.mp hn).2
    rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
    have hrec := Nat.gcd_rec q n
    rw [Nat.gcd_comm q n] at hrec; omega
  have hvar : (q.totient : ℝ) *
        (∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) -
          ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)‖ ^ 2) =
      (q.totient : ℝ) * (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
        ‖∑ n ∈ S, α n‖ ^ 2 := by
    apply Complex.ofReal_injective
    set μ : ℂ := ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)
    have hsq_exp : ∀ b ∈ B,
        ((‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2 : ℝ) : ℂ) =
        ((‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) -
        conj (∑ n ∈ S.filter (fun n => n % q = b), α n) * μ -
        conj μ * (∑ n ∈ S.filter (fun n => n % q = b), α n) +
        ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      intro b _
      have h1 : ((‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2 : ℝ) : ℂ) =
          conj ((∑ n ∈ S.filter (fun n => n % q = b), α n) - μ) *
          ((∑ n ∈ S.filter (fun n => n % q = b), α n) - μ) := by
        simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      have h2 : ((‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) =
          conj (∑ n ∈ S.filter (fun n => n % q = b), α n) * (∑ n ∈ S.filter (fun n => n % q = b), α n) := by
        simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      have h3 : ((‖μ‖ ^ 2 : ℝ) : ℂ) = conj μ * μ := by
        simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      rw [h1, h2, h3, map_sub]; ring
    have hsum_exp : ((∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2 : ℝ) : ℂ) =
        ((∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) -
        conj (∑ n ∈ S, α n) * μ - conj μ * (∑ n ∈ S, α n) + (B.card : ℂ) * ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hsq_exp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hsum_F, Complex.ofReal_sum]
    have hμ_sq : ((‖μ‖ ^ 2 : ℝ) : ℂ) =
        ((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * (conj (∑ n ∈ S, α n) * (∑ n ∈ S, α n)) := by
      dsimp [μ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          one_div_pow, Complex.ofReal_mul]
      congr 1; simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
    have hconj_μ : conj μ = ((1 / (q.totient : ℝ) : ℝ) : ℂ) * conj (∑ n ∈ S, α n) := by
      dsimp [μ]; rw [map_mul, Complex.conj_ofReal]
    have hnormS : ((‖∑ n ∈ S, α n‖ ^ 2 : ℝ) : ℂ) = conj (∑ n ∈ S, α n) * (∑ n ∈ S, α n) := by
      simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
    have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    have hcardC : (B.card : ℂ) = (q.totient : ℂ) := by exact_mod_cast hcardB
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, hsum_exp, hμ_sq, hconj_μ, hcardC, hnormS]
    dsimp [μ]
    push_cast
    field_simp [hphiC]
    ring

  have hLHS_eq : (∑ b ∈ B, ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) =
      ∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)‖ ^ 2 :=
    Finset.sum_congr rfl (fun b hb => by rw [hap_eq b hb])
  have hRHS_eq : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ dyadicIoc N, α n * χ (n : ZMod q)‖ ^ 2) =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 :=
    Finset.sum_congr rfl (fun χ _ => by rw [hchar_S χ])
  rw [hLHS_eq, hRHS_eq]
  conv_rhs => rw [one_div]
  rw [eq_inv_mul_iff_mul_eq₀ hphi_pos.ne']
  linarith [hall, hsplit_chi, hvar]



lemma trivial_variance_bound {N : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hqN : (q : ℝ) ≤ N) (α : ℕ → ℂ) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
      (3 * N / (q : ℝ)) * ∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set S := (dyadicIoc N).filter (fun n => Nat.Coprime n q)
  set B := (Finset.range q).filter (fun b => Nat.Coprime b q)

  have hvar_le : (∑ b ∈ B, ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
      ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 := by
    have hparse := parseval_apWeightC N q α


    set μ : ℂ := ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)
    have hcardB : (B.card : ℝ) = (q.totient : ℝ) := by
      have hnat : B.card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
      exact_mod_cast hnat
    have hsum_F : (∑ b ∈ B, ∑ n ∈ S.filter (fun n => n % q = b), α n) = ∑ n ∈ S, α n := by
      refine Finset.sum_fiberwise_of_maps_to (fun n hn => ?_) _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
      have hcop := (Finset.mem_filter.mp hn).2
      rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
      have hrec := Nat.gcd_rec q n
      rw [Nat.gcd_comm q n] at hrec; omega
    have hap_eq : ∀ b ∈ B,
        (∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n) =
          (∑ n ∈ S.filter (fun n => n % q = b), α n) - μ := by
      intro b hb
      obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
      have hb_lt' : b < q := Finset.mem_range.mp hb_lt
      unfold apWeightC apWeightR
      have hterm : ∀ n ∈ dyadicIoc N,
          α n * (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ) =
          (if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
          ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n q then α n else 0) := by
        intro n _; split_ifs <;> push_cast <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [S, Finset.mem_filter]
        constructor
        · rintro ⟨hdy, hdvd⟩
          have hmod : n % q = b := by
            rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
            have hb_mod : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt')
            have h1 : ((n % q : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← hdvd]
            exact_mod_cast h1
          have hcop : Nat.Coprime n q := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
            exact hb_cop.symm
          exact ⟨⟨hdy, hcop⟩, hmod⟩
        · rintro ⟨⟨hdy, _⟩, hmod⟩
          refine ⟨hdy, ?_⟩
          rw [← Int.modEq_iff_dvd, Int.ModEq]
          have hb_mod : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt')
          rw [hb_mod, ← hmod, Int.natCast_emod]
      · rw [← Finset.sum_filter]
    have hident : (∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2) =
        (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
        ‖∑ n ∈ S, α n‖ ^ 2 / (q.totient : ℝ) := by
      apply Complex.ofReal_injective
      have hsq_exp : ∀ b ∈ B,
          ((‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2 : ℝ) : ℂ) =
          ((‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) -
          conj (∑ n ∈ S.filter (fun n => n % q = b), α n) * μ -
          conj μ * (∑ n ∈ S.filter (fun n => n % q = b), α n) + ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
        intro b _
        have h1 : ((‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2 : ℝ) : ℂ) =
            conj ((∑ n ∈ S.filter (fun n => n % q = b), α n) - μ) *
            ((∑ n ∈ S.filter (fun n => n % q = b), α n) - μ) := by
          simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
        have h2 : ((‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 : ℝ) : ℂ) =
            conj (∑ n ∈ S.filter (fun n => n % q = b), α n) * (∑ n ∈ S.filter (fun n => n % q = b), α n) := by
          simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
        have h3 : ((‖μ‖ ^ 2 : ℝ) : ℂ) = conj μ * μ := by
          simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
        rw [h1, h2, h3, map_sub]; ring
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hsq_exp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hsum_F]
      have hμ_sq : ((‖μ‖ ^ 2 : ℝ) : ℂ) =
          ((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * (conj (∑ n ∈ S, α n) * (∑ n ∈ S, α n)) := by
        dsimp [μ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            one_div_pow, Complex.ofReal_mul]
        congr 1; simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      have hconj_μ : conj μ = ((1 / (q.totient : ℝ) : ℝ) : ℂ) * conj (∑ n ∈ S, α n) := by
        dsimp [μ]; rw [map_mul, Complex.conj_ofReal]
      have hnormS : ((‖∑ n ∈ S, α n‖ ^ 2 : ℝ) : ℂ) = conj (∑ n ∈ S, α n) * (∑ n ∈ S, α n) := by
        simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
      have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
      have hcardC : (B.card : ℂ) = (q.totient : ℂ) := by exact_mod_cast hcardB
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, hμ_sq, hconj_μ, hcardC, hnormS]
      dsimp [μ]; push_cast; field_simp [hphiC]; ring
    rw [Finset.sum_congr rfl (fun b hb => by rw [hap_eq b hb]), hident]
    linarith [div_nonneg (sq_nonneg ‖∑ n ∈ S, α n‖) hphi_pos.le]

  have hcs_fib : ∀ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 ≤
      (3 * N / (q : ℝ)) * ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 := by
    intro b _
    have htri : ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 ≤
        (∑ n ∈ S.filter (fun n => n % q = b), (1 : ℝ) * ‖α n‖) ^ 2 := by
      have h1 : ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ≤
          ∑ n ∈ S.filter (fun n => n % q = b), (1 : ℝ) * ‖α n‖ := by
        simpa using norm_sum_le (S.filter (fun n => n % q = b)) α
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.filter (fun n => n % q = b))
      (fun _ => (1 : ℝ)) (fun n => ‖α n‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : S.filter (fun n => n % q = b) ⊆ (dyadicIoc N).filter (fun n => n % q = b) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard : (((S.filter (fun n => n % q = b)).card : ℝ)) ≤ 3 * N / (q : ℝ) :=
      (show (((S.filter (fun n => n % q = b)).card : ℝ)) ≤
        (((dyadicIoc N).filter (fun n => n % q = b)).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_ap_dyadicIoc_le hq1 hqN b)
    exact (htri.trans hcs).trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  calc (∑ b ∈ B, ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2)
      ≤ ∑ b ∈ B, (3 * N / (q : ℝ)) * ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 :=
        hvar_le.trans (Finset.sum_le_sum hcs_fib)
    _ = (3 * N / (q : ℝ)) * ∑ b ∈ B, ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (3 * N / (q : ℝ)) * ∑ n ∈ S, ‖α n‖ ^ 2 := by
        congr 1
        refine Finset.sum_fiberwise_of_maps_to (fun n hn => ?_) _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
        have hcop := (Finset.mem_filter.mp hn).2
        rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
        have hrec := Nat.gcd_rec q n
        rw [Nat.gcd_comm q n] at hrec; omega
    _ ≤ (3 * N / (q : ℝ)) * ∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
          (by have hN0 : 0 ≤ N := (Nat.cast_nonneg q).trans hqN; positivity)



lemma changeLevel_apply_nat {f q : ℕ} [NeZero f] [NeZero q] (hfdvd : f ∣ q)
    (ψ : DirichletCharacter ℂ f) (n : ℕ) :
    (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q) =
      if Nat.Coprime n (q / f) then ψ (n : ZMod f) else 0 := by
  have hmul : f * (q / f) = q := Nat.mul_div_cancel' hfdvd
  by_cases hcop_q : Nat.Coprime n q
  · have hcop_m : Nat.Coprime n (q / f) := by
      rw [← hmul] at hcop_q; exact hcop_q.coprime_mul_left_right
    split_ifs
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd (Nat.isCoprime_iff_coprime.mpr hcop_q)
  · have hnu_q : ¬ IsUnit (n : ZMod q) := fun hu => hcop_q ((ZMod.isUnit_iff_coprime n q).mp hu)
    rw [MulChar.map_nonunit _ hnu_q]
    by_cases hcop_m : Nat.Coprime n (q / f)
    · split_ifs
      have hnot_f : ¬ Nat.Coprime n f := fun hcop_f => hcop_q (by rw [← hmul]; exact hcop_f.mul_right hcop_m)
      have hnu_f : ¬ IsUnit (n : ZMod f) := fun hu => hnot_f ((ZMod.isUnit_iff_coprime n f).mp hu)
      exact (MulChar.map_nonunit ψ hnu_f).symm
    · simp only [hcop_m, ite_false]

private def bdhPrimSum (N : ℝ) (α : ℕ → ℂ) (f m : ℕ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ f,
    if ψ.IsPrimitive then
      ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ^ 2
    else 0

private lemma bdhPrimSum_nonneg (N : ℝ) (α : ℕ → ℂ) (f m : ℕ) : 0 ≤ bdhPrimSum N α f m :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

private lemma bdh_conductor_swap (N : ℝ) (Q : ℕ) (α : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q,
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
      ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m := by
  have hper_q : ∀ q ∈ Finset.Icc 1 Q,
      (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
        (1 / (q.totient : ℝ)) * ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), bdhPrimSum N α f (q / f) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : q ≠ 0 := by omega
    let : NeZero q := ⟨hq0⟩
    rw [parseval_apWeightC N q α]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmaps : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ.conductor ∈ q.divisors.filter (fun f => 2 ≤ f) := by
      intro χ hχ
      have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
      have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hne1c : χ.conductor ≠ 1 := by
        intro hc1; apply hne1
        have heq := χ.changeLevel_primitiveCharacter
        have hp1 : χ.primitiveCharacter = 1 := by
          have : Subsingleton (DirichletCharacter ℂ χ.conductor) := by rw [hc1]; infer_instance
          exact Subsingleton.elim _ _
        rw [← heq, hp1, map_one]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hq0⟩, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum; intro f hf
    have hfdvd : f ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
    have hf2 : 2 ≤ f := (Finset.mem_filter.mp hf).2
    have hf0 : f ≠ 0 := by omega
    let : NeZero f := ⟨hf0⟩
    let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).filter (fun χ => χ.conductor = f)
    let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
    have hsub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
      intro χ hχ
      have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
      let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
      have hψp : ψ.IsPrimitive := by subst hcf; exact χ.primitiveCharacter_isPrimitive
      have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by subst hcf; exact χ.changeLevel_primitiveCharacter
      exact Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψp⟩, hψeq⟩
    calc (∑ χ ∈ fib, ‖∑ n ∈ dyadicIoc N, α n * χ (n : ZMod q)‖ ^ 2)
        ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd), ‖∑ n ∈ dyadicIoc N, α n * χ (n : ZMod q)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ ψ ∈ primF, ‖∑ n ∈ dyadicIoc N, α n * (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q)‖ ^ 2 := by
          rw [Finset.sum_image]
          intro ψ₁ _ ψ₂ _ heq; exact DirichletCharacter.changeLevel_injective hfdvd heq
      _ = bdhPrimSum N α f (q / f) := by
          dsimp [bdhPrimSum, primF]; rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ψ _
          split_ifs
          · congr 2
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro n _
            rw [changeLevel_apply_nat hfdvd ψ n]
            split_ifs <;> ring
          · rfl
  calc (∑ q ∈ Finset.Icc 1 Q,
          ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) * ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), bdhPrimSum N α f (q / f) :=
        Finset.sum_le_sum hper_q
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ Finset.Icc 2 Q,
          if f ∣ q then (1 / (q.totient : ℝ)) * bdhPrimSum N α f (q / f) else 0 := by
        apply Finset.sum_le_sum; intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf
          have hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hf).2,
            (Nat.le_of_dvd (by omega) hdvd).trans hqQ⟩, hdvd⟩
        · intro _ _ _; exact mul_nonneg (by positivity) (bdhPrimSum_nonneg ..)
    _ = ∑ f ∈ Finset.Icc 2 Q, ∑ q ∈ Finset.Icc 1 Q,
          if f ∣ q then (1 / (q.totient : ℝ)) * bdhPrimSum N α f (q / f) else 0 := Finset.sum_comm
    _ ≤ ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m := by
        apply Finset.sum_le_sum; intro f hf
        have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
        have hbij : (∑ q ∈ Finset.Icc 1 Q, if f ∣ q then (1 / (q.totient : ℝ)) * bdhPrimSum N α f (q / f) else 0) =
            ∑ m ∈ Finset.Icc 1 (Q / f), (1 / ((f * m).totient : ℝ)) * bdhPrimSum N α f m := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun q _ => q / f) ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
            have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
            have hmul := Nat.mul_div_cancel' hdvd
            have hm1 : 1 ≤ q / f := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; omega)
            exact Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hqQ⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2, heq]
          · intro m hm
            obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm
            have hfmQ : f * m ≤ Q := (Nat.mul_le_mul_left f hmQ).trans (Nat.mul_div_le Q f)
            exact ⟨f * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hm1, hfmQ⟩,
              dvd_mul_right f m⟩, Nat.mul_div_cancel_left m (by omega)⟩
          · intro q hq; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2]
        rw [hbij, Finset.mul_sum]
        apply Finset.sum_le_sum; intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hphi_le : (1 : ℝ) / ((f * m).totient : ℝ) ≤ (1 / (f.totient : ℝ)) * (1 / (m.totient : ℝ)) := by
          rw [one_div_mul_one_div]
          have hden_pos : (0 : ℝ) < (f.totient : ℝ) * (m.totient : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr (by omega))
          apply one_div_le_one_div_of_le hden_pos
          exact_mod_cast ExceptionalModuli.totient_mul_ge f m
        have hmul := mul_le_mul_of_nonneg_right hphi_le (bdhPrimSum_nonneg N α f m)
        linarith only [hmul]

private lemma bdh_small_conductors
    {B₀ N C_F A₂ A_sw M_sw : ℝ} {C_SW : ℝ → ℝ} {Q F₀ : ℕ}
    (hB₀ : 1 ≤ B₀) (hN : 16 ≤ N) (hQ : 1 ≤ Q) (hAsw_gt1 : 1 < A_sw)
    (hC_le : C_SW A_sw ≤ M_sw) (hMsw_pos : 0 < M_sw)
    (hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 3 * Real.log N)
    (hF0_le : (F₀ : ℝ) ≤ 2 * (Real.log N) ^ C_F)
    (hexp : 3 * C_F + ((2 ^ (2 * ⌈B₀⌉₊) + 1 : ℕ) : ℝ) + A₂ ≤ 2 * A_sw)
    {α : ℕ → ℂ} (hsw : SiegelWalfiszAt B₀ C_SW N α) :
    (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
      (16 * M_sw ^ 2 * (3 : ℝ) ^ (2 ^ (2 * ⌈B₀⌉₊) + 1)) * N ^ 2 / (Real.log N) ^ A₂ := by
  let kB : ℕ := ⌈B₀⌉₊
  have hNpos : 0 < N := by linarith
  have hlogN_gt1 : 1 < Real.log N := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hH_sw : ∀ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), ∀ m ∈ Finset.Icc 1 (Q / f),
      bdhPrimSum N α f m ≤
        (f.totient : ℝ) ^ 3 * (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw) ^ 2 := by
    intro f hf m hm
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hf0 : f ≠ 0 := by omega
    let : NeZero f := ⟨hf0⟩
    have hpsi_bd : ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
        ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ≤
          (f.totient : ℝ) * (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw) := by
      intro ψ hψp
      have hψ_ne1 : ψ ≠ 1 := by
        intro h1
        have hc1 : ψ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
        have hcf : ψ.conductor = f := hψp
        omega
      let Bf := (Finset.range f).filter (fun b => Nat.Coprime b f)
      have hsum_psi_0 : (∑ b ∈ Bf, ψ (b : ZMod f)) = 0 := by
        have h0 : (∑ x : ZMod f, ψ x) = 0 := MulChar.sum_eq_zero_of_ne_one hψ_ne1
        rw [← h0]
        have hbij : (∑ x : ZMod f, ψ x) = ∑ b ∈ Finset.range f, ψ (b : ZMod f) := by
          rw [← Finset.sum_bij (fun (b : ℕ) _ => (b : ZMod f))]
          · intro b _; exact Finset.mem_univ _
          · intro a ha b hb heq
            have ha' : a < f := Finset.mem_range.mp ha
            have hb' : b < f := Finset.mem_range.mp hb
            have := congrArg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
          · intro x _
            exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
          · intro _ _; rfl
        rw [hbij, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hc : Nat.Coprime b f
        · simp [hc]
        · have hnu : ¬ IsUnit (b : ZMod f) := fun hu => hc ((ZMod.isUnit_iff_coprime b f).mp hu)
          simp [hc, MulChar.map_nonunit ψ hnu]
      have hrew_sum : (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
          ∑ b ∈ Bf, ψ (b : ZMod f) *
            (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * apWeightC (b : ℤ) f n) := by
        have hsub0 : (∑ b ∈ Bf, ψ (b : ZMod f) *
              (((1 / (f.totient : ℝ) : ℝ) : ℂ) *
                ∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => Nat.Coprime n f), α n)) = 0 := by
          rw [← Finset.sum_mul, hsum_psi_0, zero_mul]
        have hexp : ∀ b ∈ Bf,
            (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * apWeightC (b : ℤ) f n) =
            (∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => n % f = b), α n) -
            ((1 / (f.totient : ℝ) : ℝ) : ℂ) *
              (∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => Nat.Coprime n f), α n) := by
          intro b hb
          have hb_lt : b < f := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          unfold apWeightC apWeightR
          have ht : ∀ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m),
              α n * (((if (f : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
                (if Nat.Coprime n f then (1 : ℝ) / (f.totient : ℝ) else 0) : ℝ) : ℂ) =
              (if (f : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
              ((1 / (f.totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n f then α n else 0) := by
            intro n _; split_ifs <;> push_cast <;> ring
          rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          rw [← Int.modEq_iff_dvd, Int.ModEq]
          have hb_mod : (b : ℤ) % (f : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
          constructor
          · intro h; have : ((n % f : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← h]
            exact_mod_cast this
          · intro h; rw [hb_mod, ← h, Int.natCast_emod]
        conv_rhs =>
          rw [Finset.sum_congr rfl (fun b hb => by rw [hexp b hb, mul_sub]),
              Finset.sum_sub_distrib, hsub0, sub_zero]
        have h1 : (∑ b ∈ Bf, ψ (b : ZMod f) *
              ∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => n % f = b), α n) =
            ∑ b ∈ Bf, ∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => n % f = b),
              α n * ψ (n : ZMod f) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n hn
          have hmod : n % f = b := (Finset.mem_filter.mp hn).2
          have hcast : (n : ZMod f) = (b : ZMod f) := by rw [← hmod, ZMod.natCast_mod]
          rw [hcast, mul_comm]
        rw [h1]
        have hdrop : (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
            ∑ n ∈ ((dyadicIoc N).filter (fun n => Nat.Coprime n m)).filter (fun n => Nat.Coprime n f),
              α n * ψ (n : ZMod f) := by
          conv_rhs => rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro n _
          by_cases hc : Nat.Coprime n f
          · simp [hc]
          · have hnu : ¬ IsUnit (n : ZMod f) := fun hu => hc ((ZMod.isUnit_iff_coprime n f).mp hu)
            simp [hc, MulChar.map_nonunit ψ hnu]
        rw [hdrop]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % f) (t := Bf)]
        · apply Finset.sum_congr rfl; intro b hb
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n; simp only [Finset.mem_filter]
          have hbc : Nat.Coprime b f := (Finset.mem_filter.mp hb).2
          constructor
          · rintro ⟨⟨h1, _⟩, hmod⟩; exact ⟨h1, hmod⟩
          · rintro ⟨h1, hmod⟩
            have hnc : Nat.Coprime n f := by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]; exact hbc.symm
            exact ⟨⟨h1, hnc⟩, hmod⟩
        · intro n hn
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
          have hnc := (Finset.mem_filter.mp hn).2
          rw [Nat.coprime_iff_gcd_eq_one] at hnc ⊢
          have hrec := Nat.gcd_rec f n; rw [Nat.gcd_comm f n] at hrec; omega
      rw [hrew_sum]
      have hcardBf : (Bf.card : ℝ) = (f.totient : ℝ) := by
        have hnat : Bf.card = f.totient := by
          rw [Nat.totient_eq_card_coprime]
          apply congrArg Finset.card; ext b; simp only [Bf, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
        exact_mod_cast hnat
      calc ‖∑ b ∈ Bf, ψ (b : ZMod f) *
            (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * apWeightC (b : ℤ) f n)‖
          ≤ ∑ b ∈ Bf, ‖ψ (b : ZMod f)‖ *
              ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * apWeightC (b : ℤ) f n‖ :=
            (norm_sum_le ..).trans (Finset.sum_le_sum (fun _ _ => by rw [norm_mul]))
        _ ≤ ∑ _b ∈ Bf, (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw) := by
            apply Finset.sum_le_sum; intro b hb
            have hbc : Nat.Coprime f ((b : ℤ).natAbs) := by
              simpa using (Finset.mem_filter.mp hb).2.symm
            have hsw_b := hsw A_sw hAsw_gt1 m f hm1 (by omega) (b : ℤ) hbc
            have hmaxB : max B₀ 1 = B₀ := max_eq_left hB₀
            rw [hmaxB] at hsw_b
            have hsw_b' : ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * apWeightC (b : ℤ) f n‖ ≤
                M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw :=
              hsw_b.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hNpos.le) (by positivity))
                (Real.rpow_pos_of_pos hlogN_pos _).le)
            exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans (by rwa [one_mul])
        _ = (f.totient : ℝ) * (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardBf]
    have hcard_char : (Fintype.card (DirichletCharacter ℂ f) : ℝ) = (f.totient : ℝ) := by
      have : Fintype.card (DirichletCharacter ℂ f) = f.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact_mod_cast this
    calc bdhPrimSum N α f m
        ≤ ∑ _ψ : DirichletCharacter ℂ f,
            ((f.totient : ℝ) * (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw)) ^ 2 := by
          apply Finset.sum_le_sum; intro ψ _
          split_ifs with hp
          · exact pow_le_pow_left₀ (norm_nonneg _) (hpsi_bd ψ hp) 2
          · positivity
      _ = (f.totient : ℝ) ^ 3 * (M_sw * N * ((m.divisors.card : ℝ) ^ B₀) / (Real.log N) ^ A_sw) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char]; ring
  have hm_sum : (∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ)) ≤
      2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 1) :=
    (ExceptionalModuli.sum_divisors_pow_div_totient_le (2 * kB) Q hQ).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith)
          hlogQ_le _) (by norm_num))
  have hf_sum : (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (f.totient : ℝ) ^ 2) ≤ (F₀ : ℝ) ^ 3 := by
    have hsub : (Finset.Icc 2 Q).filter (· ≤ F₀) ⊆ Finset.Icc 1 F₀ := fun f hf =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega,
        (Finset.mem_filter.mp hf).2⟩
    calc (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (f.totient : ℝ) ^ 2)
        ≤ ∑ f ∈ Finset.Icc 1 F₀, (f.totient : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ _f ∈ Finset.Icc 1 F₀, (F₀ : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro f hf
          have hle : (f.totient : ℝ) ≤ (F₀ : ℝ) := by
            exact_mod_cast (Nat.totient_le f).trans (Finset.mem_Icc.mp hf).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
      _ = (F₀ : ℝ) ^ 3 := by simp [Finset.sum_const, nsmul_eq_mul, pow_succ']
  have htot_sw : (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
      (F₀ : ℝ) ^ 3 * (2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 1)) * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 := by
    calc (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
        ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (f.totient : ℝ) ^ 2 *
            ((M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
              ∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ)) := by
          apply Finset.sum_le_sum; intro f hf
          have hf2 : 2 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
          have hphi_f : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hinner : (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
              (f.totient : ℝ) ^ 3 * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
                ∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ) := by
            have hsub : Finset.Icc 1 (Q / f) ⊆ Finset.Icc 1 Q := Finset.Icc_subset_Icc_right (Nat.div_le_self Q f)
            calc (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
                ≤ ∑ m ∈ Finset.Icc 1 (Q / f), (f.totient : ℝ) ^ 3 * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
                    (((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ)) := by
                  apply Finset.sum_le_sum; intro m hm
                  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                  have htau_sq : ((m.divisors.card : ℝ) ^ B₀) ^ 2 ≤ (m.divisors.card : ℝ) ^ (2 * kB) := by
                    have hbase := divisors_rpow_le_pow_ceil hm1 (by linarith : 0 ≤ B₀)
                    calc ((m.divisors.card : ℝ) ^ B₀) ^ 2 ≤ ((m.divisors.card : ℝ) ^ kB) ^ 2 :=
                          pow_le_pow_left₀ (by positivity) hbase 2
                      _ = (m.divisors.card : ℝ) ^ (2 * kB) := by rw [← pow_mul, mul_comm]
                  have h1 := mul_le_mul_of_nonneg_left (hH_sw f hf m hm) (by positivity : 0 ≤ 1 / (m.totient : ℝ))
                  refine h1.trans ?_
                  have hrew : (1 / (m.totient : ℝ)) * ((f.totient : ℝ) ^ 3 *
                        (M_sw * N * (m.divisors.card : ℝ) ^ B₀ / (Real.log N) ^ A_sw) ^ 2) =
                      (f.totient : ℝ) ^ 3 * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
                        (((m.divisors.card : ℝ) ^ B₀) ^ 2 / (m.totient : ℝ)) := by ring
                  rw [hrew]
                  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htau_sq (Nat.cast_nonneg _)) (by positivity)
              _ = (f.totient : ℝ) ^ 3 * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
                    ∑ m ∈ Finset.Icc 1 (Q / f), ((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ) := (Finset.mul_sum ..).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 1 / (f.totient : ℝ))
          refine hmul.trans_eq ?_
          field_simp [hphi_f.ne']
      _ = (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (f.totient : ℝ) ^ 2) *
            ((M_sw * N / (Real.log N) ^ A_sw) ^ 2 *
              ∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) ^ (2 * kB)) / (m.totient : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ (F₀ : ℝ) ^ 3 * ((M_sw * N / (Real.log N) ^ A_sw) ^ 2 * (2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 1))) :=
          mul_le_mul hf_sum (mul_le_mul_of_nonneg_left hm_sum (by positivity)) (by positivity) (by positivity)
      _ = (F₀ : ℝ) ^ 3 * (2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 1)) * (M_sw * N / (Real.log N) ^ A_sw) ^ 2 := by ring
  have hF0_3 : (F₀ : ℝ) ^ 3 ≤ 8 * (Real.log N) ^ (3 * C_F) := by
    calc (F₀ : ℝ) ^ 3 ≤ (2 * (Real.log N) ^ C_F) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hF0_le 3
      _ = 8 * ((Real.log N) ^ C_F) ^ 3 := by ring
      _ = 8 * (Real.log N) ^ (3 * C_F) := by
          rw [← Real.rpow_natCast ((Real.log N) ^ C_F) 3, ← Real.rpow_mul hlogN_pos.le]
          congr 2; push_cast; ring
  have hexp_sw : (Real.log N) ^ (3 * C_F) * (Real.log N) ^ (2 ^ (2 * kB) + 1) / ((Real.log N) ^ A_sw) ^ 2 ≤
      1 / (Real.log N) ^ A₂ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hlogN_pos _)) (Real.rpow_pos_of_pos hlogN_pos _), one_mul]
    rw [← Real.rpow_natCast (Real.log N) (2 ^ (2 * kB) + 1),
        ← Real.rpow_natCast ((Real.log N) ^ A_sw) 2, ← Real.rpow_mul hlogN_pos.le,
        ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
    refine Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le ?_
    have h2 : A_sw * ((2 : ℕ) : ℝ) = 2 * A_sw := by push_cast; ring
    linarith only [hexp, h2]
  calc (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
      ≤ (8 * (Real.log N) ^ (3 * C_F)) * (2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 1)) *
          (M_sw * N / (Real.log N) ^ A_sw) ^ 2 :=
        htot_sw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF0_3 (by positivity)) (by positivity))
    _ = (16 * M_sw ^ 2 * (3 : ℝ) ^ (2 ^ (2 * kB) + 1)) * N ^ 2 *
          ((Real.log N) ^ (3 * C_F) * (Real.log N) ^ (2 ^ (2 * kB) + 1) / ((Real.log N) ^ A_sw) ^ 2) := by
        rw [mul_pow, div_pow, mul_pow]; ring
    _ ≤ (16 * M_sw ^ 2 * (3 : ℝ) ^ (2 ^ (2 * kB) + 1)) * N ^ 2 * (1 / (Real.log N) ^ A₂) :=
        mul_le_mul_of_nonneg_left hexp_sw (by positivity)
    _ = (16 * M_sw ^ 2 * (3 : ℝ) ^ (2 ^ (2 * kB) + 1)) * N ^ 2 / (Real.log N) ^ A₂ := by rw [mul_one_div]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu : (∑ x ∈ t i ∪ s.biUnion t, f x) ≤ (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
      linarith only [h, hnn]
    exact hu.trans (add_le_add le_rfl ih)

private lemma bdh_large_conductors
    {B₀ N C_F A₂ : ℝ} {Q F₀ : ℕ}
    (hB₀ : 1 ≤ B₀) (hN : 16 ≤ N) (hQ : 1 ≤ Q) (hQN : (Q : ℝ) ≤ N / (Real.log N) ^ C_F)
    (hCF_pos : 0 < C_F)
    (hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 3 * Real.log N)
    (hlog2N_fl : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ 3 * Real.log N)
    (hF0_ge2 : 2 ≤ F₀) (hF0_ge : (Real.log N) ^ C_F / 2 ≤ (F₀ : ℝ))
    (hexp : ((3 + (2 ^ (2 * ⌈B₀⌉₊) + 2) + (2 ^ (2 * ⌈B₀⌉₊ + 1) + 1) : ℕ) : ℝ) + A₂ ≤ C_F)
    {α : ℕ → ℂ} (hα : DivisorBounded B₀ α) :
    (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
      (2304 * (3 : ℝ) ^ (3 + (2 ^ (2 * ⌈B₀⌉₊) + 2) + (2 ^ (2 * ⌈B₀⌉₊ + 1) + 1))) *
        N ^ 2 / (Real.log N) ^ A₂ := by
  let kB : ℕ := ⌈B₀⌉₊
  have hNpos : 0 < N := by linarith
  have hlogN_gt1 : 1 < Real.log N := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hQ_le_N : (Q : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (Real.log N) ^ C_F := Real.one_le_rpow hlogN_gt1.le hCF_pos.le
    exact hQN.trans (div_le_self hNpos.le h1)
  have hQ_le_2N : Q ≤ ⌊2 * N⌋₊ := Nat.le_floor (by linarith)
  let S_d (d f : ℕ) (ψ : DirichletCharacter ℂ f) : ℝ :=
    ‖∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ ^ 2
  have hmob_cs : ∀ (f m : ℕ) [NeZero f], 1 ≤ m → ∀ ψ : DirichletCharacter ℂ f,
      ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ^ 2 ≤
        (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, S_d d f ψ := by
    intro f m _ hm1 ψ
    have hm0 : m ≠ 0 := by omega
    have hmu_div : ∀ k : ℕ, 1 ≤ k →
        (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) = if k = 1 then 1 else 0 := by
      intro k hk
      have hconv := congrArg (fun g : ArithmeticFunction ℤ => g k) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hconv
      have hsimp : (∑ d ∈ k.divisors,
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (k / d)) =
          ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
        apply Finset.sum_congr rfl; intro d hd
        have hne : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)))).ne'
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
      rw [hsimp, ArithmeticFunction.one_apply] at hconv; exact hconv
    have hmob_eq : (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
          (∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), α (d * k) * ψ (k : ZMod f)) := by
      have h1 : (∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
          ∑ n ∈ dyadicIoc N, (∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) *
            (α n * ψ (n : ZMod f)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _
        have hgcd : m.divisors.filter (fun d => d ∣ n) = (Nat.gcd n m).divisors := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          exact ⟨fun ⟨⟨hdm, _⟩, hdn⟩ => ⟨⟨hdn, hdm⟩, Nat.gcd_ne_zero_right hm0⟩,
            fun ⟨⟨hdn, hdm⟩, _⟩ => ⟨⟨hdm, hm0⟩, hdn⟩⟩
        rw [← Finset.sum_filter, hgcd]
        have hsum_mu : (∑ d ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius d : ℂ)) =
            if Nat.Coprime n m then 1 else 0 := by
          have h0 := hmu_div (Nat.gcd n m) (Nat.gcd_pos_of_pos_right n (by omega))
          have hcast : (∑ d ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius d : ℂ)) =
              ((∑ d ∈ (Nat.gcd n m).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by push_cast; rfl
          rw [hcast, h0]; unfold Nat.Coprime; split_ifs <;> simp
        rw [hsum_mu]; split_ifs <;> simp
      rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 (Nat.dvd_of_mem_divisors hd))
      have hfilt : (∑ x ∈ dyadicIoc N, (if d ∣ x then (ArithmeticFunction.moebius d : ℂ) else 0) * (α x * ψ (x : ZMod f))) =
          ∑ n ∈ (dyadicIoc N).filter (fun n => d ∣ n), (ArithmeticFunction.moebius d : ℂ) * (α n * ψ (n : ZMod f)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
      rw [hfilt]
      have hbij : (∑ n ∈ (dyadicIoc N).filter (fun n => d ∣ n),
            (ArithmeticFunction.moebius d : ℂ) * (α n * ψ (n : ZMod f))) =
          ∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d),
            (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) * (α (d * k) * ψ (k : ZMod f)) := by
        refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hdy, hdvd⟩ := Finset.mem_filter.mp hn
          obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hdy
          have hmul := Nat.mul_div_cancel' hdvd
          exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, hmul]; exact hgt),
            Nat.div_le_div_right hle⟩
        · intro a ha b hb heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, heq]
        · intro k hk
          obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hk
          have h1' : ⌊N⌋₊ < d * k := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hdpos).mp hgt
          have h2' : d * k ≤ ⌊2 * N⌋₊ := (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le ⌊2 * N⌋₊ d)
          exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1', h2'⟩, dvd_mul_right d k⟩,
            Nat.mul_div_cancel_left k hdpos⟩
        · intro n hn
          have hmul := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
          conv_lhs => rw [← hmul]
          rw [Nat.cast_mul, map_mul]; ring
      rw [hbij, ← Finset.mul_sum]
    rw [hmob_eq]
    have htri : ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
          (∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), α (d * k) * ψ (k : ZMod f))‖ ≤
        ∑ d ∈ m.divisors, (1 : ℝ) * ‖∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul, norm_mul, one_mul]
      have hmu_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · have h0 : ArithmeticFunction.moebius d = 0 := by rw [ArithmeticFunction.moebius]; simp [hsf]
          rw [h0]; simp
      have hprod : ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖ψ (d : ZMod f)‖ ≤ 1 :=
        (mul_le_mul hmu_le (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans (by rw [one_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq m.divisors (fun _ => (1 : ℝ))
      (fun d => ‖∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  let G (d f : ℕ) : ℝ :=
    ∑ ψ : DirichletCharacter ℂ f, if ψ.IsPrimitive then S_d d f ψ else 0
  have hG_nn : ∀ d f, 0 ≤ G d f := fun d f => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hH_le_G : ∀ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), ∀ m ∈ Finset.Icc 1 (Q / f),
      bdhPrimSum N α f m ≤ (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, G d f := by
    intro f hf m hm
    have hf0 : f ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega
    let : NeZero f := ⟨hf0⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    calc bdhPrimSum N α f m
        ≤ ∑ ψ : DirichletCharacter ℂ f,
            if ψ.IsPrimitive then (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, S_d d f ψ else 0 := by
          apply Finset.sum_le_sum; intro ψ _
          split_ifs
          · exact hmob_cs f m hm1 ψ
          · exact le_rfl
      _ = (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, G d f := by
          have h1 : (∑ ψ : DirichletCharacter ℂ f,
                if ψ.IsPrimitive then (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, S_d d f ψ else 0) =
              (m.divisors.card : ℝ) * ∑ ψ : DirichletCharacter ℂ f,
                ∑ d ∈ m.divisors, if ψ.IsPrimitive then S_d d f ψ else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ψ _
            split_ifs <;> simp [Finset.mul_sum]
          rw [h1, Finset.sum_comm]
  have hswap_d : (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
      (2 * (3 * Real.log N) ^ 3) *
        ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) *
          ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f := by
    have hm'_sum : (∑ m' ∈ Finset.Icc 1 Q, ((m'.divisors.card : ℝ) / (m'.totient : ℝ))) ≤
        2 * (3 * Real.log N) ^ 3 := by
      have h1 := ExceptionalModuli.sum_divisors_pow_div_totient_le 1 Q hQ
      simp only [pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith)
          hlogQ_le 3) (by norm_num))
    have hper_f : ∀ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀),
        (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
          (2 * (3 * Real.log N) ^ 3) *
            ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) * G d f := by
      intro f hf
      calc (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
          ≤ ∑ m ∈ Finset.Icc 1 Q, ((m.divisors.card : ℝ) / (m.totient : ℝ)) * ∑ d ∈ m.divisors, G d f := by
            refine (Finset.sum_le_sum (fun m hm => ?_)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self Q f))
                (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hG_nn _ _))))
            have h1 := mul_le_mul_of_nonneg_left (hH_le_G f hf m hm) (by positivity : 0 ≤ 1 / (m.totient : ℝ))
            refine h1.trans_eq ?_; ring
        _ ≤ ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
              if d ∣ m then ((m.divisors.card : ℝ) / (m.totient : ℝ)) * G d f else 0 := by
            apply Finset.sum_le_sum; intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmQ : m ≤ Q := (Finset.mem_Icc.mp hm).2
            rw [Finset.mul_sum, ← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              have hdvd := Nat.dvd_of_mem_divisors hd
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hdvd),
                 (Nat.le_of_dvd (by omega) hdvd).trans hmQ⟩, hdvd⟩
            · intro _ _ _; exact mul_nonneg (by positivity) (hG_nn _ _)
        _ = ∑ d ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 Q,
              if d ∣ m then ((m.divisors.card : ℝ) / (m.totient : ℝ)) * G d f else 0 := Finset.sum_comm
        _ ≤ (2 * (3 * Real.log N) ^ 3) *
              ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) * G d f := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hbij : (∑ m ∈ Finset.Icc 1 Q, if d ∣ m then ((m.divisors.card : ℝ) / (m.totient : ℝ)) * G d f else 0) =
                ∑ m' ∈ Finset.Icc 1 (Q / d), (((d * m').divisors.card : ℝ) / ((d * m').totient : ℝ)) * G d f := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
              · intro m hm
                obtain ⟨hmI, hdvd⟩ := Finset.mem_filter.mp hm
                have hmul := Nat.mul_div_cancel' hdvd
                have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
                exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; omega),
                  Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩
              · intro a ha b hb heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
                    ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, heq]
              · intro m' hm'
                obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm'
                exact ⟨d * m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.mul_pos hd1 hm1, (Nat.mul_le_mul_left d hmQ).trans (Nat.mul_div_le Q d)⟩,
                  dvd_mul_right d m'⟩, Nat.mul_div_cancel_left m' hd1⟩
              · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
            rw [hbij]
            have hsubm : (∑ m' ∈ Finset.Icc 1 (Q / d), (((d * m').divisors.card : ℝ) / ((d * m').totient : ℝ)) * G d f) ≤
                (∑ m' ∈ Finset.Icc 1 Q, ((m'.divisors.card : ℝ) / (m'.totient : ℝ))) *
                  (((d.divisors.card : ℝ) / (d.totient : ℝ)) * G d f) := by
              rw [Finset.sum_mul]
              refine (Finset.sum_le_sum (fun m' hm' => ?_)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self Q d))
                  (fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hG_nn d f))))
              have hm1 : 1 ≤ m' := (Finset.mem_Icc.mp hm').1
              have hnum : ((d * m').divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (m'.divisors.card : ℝ) := by
                exact_mod_cast card_divisors_mul_le hd1 hm1
              have hden : (0 : ℝ) < (d.totient : ℝ) * (m'.totient : ℝ) := by
                exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hd1) (Nat.totient_pos.mpr hm1)
              have hden_le : (d.totient : ℝ) * (m'.totient : ℝ) ≤ ((d * m').totient : ℝ) := by
                exact_mod_cast ExceptionalModuli.totient_mul_ge d m'
              have hfrac : ((d * m').divisors.card : ℝ) / ((d * m').totient : ℝ) ≤
                  ((m'.divisors.card : ℝ) / (m'.totient : ℝ)) * ((d.divisors.card : ℝ) / (d.totient : ℝ)) := by
                calc ((d * m').divisors.card : ℝ) / ((d * m').totient : ℝ)
                    ≤ ((d.divisors.card : ℝ) * (m'.divisors.card : ℝ)) / ((d * m').totient : ℝ) :=
                      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
                  _ ≤ ((d.divisors.card : ℝ) * (m'.divisors.card : ℝ)) / ((d.totient : ℝ) * (m'.totient : ℝ)) :=
                      div_le_div_of_nonneg_left (by positivity) hden hden_le
                  _ = ((m'.divisors.card : ℝ) / (m'.totient : ℝ)) * ((d.divisors.card : ℝ) / (d.totient : ℝ)) := by ring
              have h1 := mul_le_mul_of_nonneg_right hfrac (hG_nn d f)
              refine h1.trans_eq ?_; ring
            exact hsubm.trans (mul_le_mul_of_nonneg_right hm'_sum (mul_nonneg (by positivity) (hG_nn d f)))
    calc (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
        ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
            ((2 * (3 * Real.log N) ^ 3) *
              ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) * G d f) :=
          Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hper_f f hf) (by positivity))
      _ = (2 * (3 * Real.log N) ^ 3) *
            ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) *
              ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          apply Finset.sum_congr rfl; intro d _; ring
  have hls_per_d : ∀ d ∈ Finset.Icc 1 Q,
      (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f) ≤
        (12 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2)) * ((d.divisors.card : ℝ) ^ (2 * kB)) *
          (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 16 * (Q : ℝ) * N) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdQ : d ≤ Q := (Finset.mem_Icc.mp hd).2
    have hL2_d : (∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), ‖α (d * k)‖ ^ 2) ≤
        ((d.divisors.card : ℝ) ^ (2 * kB)) * ((2 * N / (d : ℝ)) * (3 * Real.log N) ^ (2 ^ (2 * kB))) := by
      have hXd1 : 1 ≤ ⌊2 * N⌋₊ / d := by
        have hd_le_2N : d ≤ ⌊2 * N⌋₊ := hdQ.trans hQ_le_2N
        exact Nat.div_pos hd_le_2N (by omega)
      have hsub : Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d) ⊆ Finset.Icc 1 (⌊2 * N⌋₊ / d) := fun k hk =>
        Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1), (Finset.mem_Ioc.mp hk).2⟩
      have h1 : (∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), ‖α (d * k)‖ ^ 2) ≤
          ((d.divisors.card : ℝ) ^ (2 * kB)) *
            ∑ k ∈ Finset.Icc 1 (⌊2 * N⌋₊ / d), ((k.divisors.card : ℝ) ^ (2 * kB)) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (fun k hk => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hsub hk)).1
        have hdk1 : 1 ≤ d * k := Nat.mul_pos hd1 hk1
        have hbase := (hα (d * k) hdk1).trans (divisors_rpow_le_pow_ceil hdk1 (by linarith))
        have hmul_div : ((d * k).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (k.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le hd1 hk1
        calc ‖α (d * k)‖ ^ 2 ≤ (((d * k).divisors.card : ℝ) ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
          _ = ((d * k).divisors.card : ℝ) ^ (2 * kB) := by rw [← pow_mul, mul_comm kB 2]
          _ ≤ ((d.divisors.card : ℝ) * (k.divisors.card : ℝ)) ^ (2 * kB) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hmul_div _
          _ = ((d.divisors.card : ℝ) ^ (2 * kB)) * ((k.divisors.card : ℝ) ^ (2 * kB)) := mul_pow ..
      have h2 := sum_divisors_pow_le_log (2 * kB) hXd1
      have hdiv_le : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd1)]
        exact (show ((⌊2 * N⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by
          exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ d).trans (Nat.floor_le (by positivity))
      have hlog_d : Real.log ((⌊2 * N⌋₊ / d : ℕ) : ℝ) + 1 ≤ 3 * Real.log N := by
        have hle : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast Nat.div_le_self ⌊2 * N⌋₊ d
        linarith only [Real.log_le_log (by exact_mod_cast hXd1) hle, hlog2N_fl]
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul hdiv_le
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log ((⌊2 * N⌋₊ / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hXd1); linarith)
          hlog_d _) (by positivity) (by positivity))) (by positivity))
    by_cases hFQ : Q ≤ F₀
    · have hemp : (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).2
        have := (Finset.mem_filter.mp hf).2; omega
      rw [hemp, Finset.sum_empty]; positivity
    · have hF0_lt_Q : F₀ < Q := not_le.mp hFQ
      let J := Nat.log 2 Q + 1
      have hcov : (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀) ⊆
          (Finset.range J).biUnion (fun j => Finset.Ioc (F₀ * 2 ^ j) (min (F₀ * 2 ^ (j + 1)) Q)) := by
        intro f hf
        have hfQ : f ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).2
        have hf_gt : F₀ < f := not_le.mp (Finset.mem_filter.mp hf).2
        set qf := (f - 1) / F₀
        have hqf1 : 1 ≤ qf := Nat.div_pos (by omega) (by omega)
        let j := Nat.log 2 qf
        have hj_lt : j < J := by
          have hle : qf ≤ Q := (Nat.div_le_self (f - 1) F₀).trans (by omega)
          have := Nat.log_mono_right (b := 2) hle
          dsimp [J, j]; omega
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨?_, le_min ?_ hfQ⟩⟩
        · have h1 : 2 ^ j ≤ qf := Nat.pow_log_le_self 2 (by omega)
          have h2 : F₀ * 2 ^ j ≤ F₀ * qf := Nat.mul_le_mul_left F₀ h1
          have h3 : F₀ * qf ≤ f - 1 := Nat.mul_div_le (f - 1) F₀
          omega
        · have h1 : qf < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) qf
          have h2 : (f - 1) < F₀ * (qf + 1) :=
            Nat.lt_mul_div_succ (f - 1) (show 0 < F₀ by omega)
          have h3 : qf + 1 ≤ 2 ^ (j + 1) := by omega
          have h4 : F₀ * (qf + 1) ≤ F₀ * 2 ^ (j + 1) := Nat.mul_le_mul_left F₀ h3
          omega
      have hshell_bd : ∀ j ∈ Finset.range J,
          (∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (min (F₀ * 2 ^ (j + 1)) Q), (1 / (f.totient : ℝ)) * G d f) ≤
          (6 * Real.log N / ((F₀ * 2 ^ j : ℕ) : ℝ)) *
            ((Real.pi * (2 * N / (d : ℝ)) + ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2) *
              (((d.divisors.card : ℝ) ^ (2 * kB)) * ((2 * N / (d : ℝ)) * (3 * Real.log N) ^ (2 ^ (2 * kB))))) := by
        intro j _
        set F_lo := F₀ * 2 ^ j
        set F_hi := min (F₀ * 2 ^ (j + 1)) Q
        have hFlo_pos : (0 : ℝ) < (F_lo : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
        have hphi_ub : ∀ f ∈ Finset.Ioc F_lo F_hi, (1 : ℝ) / (f.totient : ℝ) ≤ 6 * Real.log N / (F_lo : ℝ) := by
          intro f hf
          obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hf
          have hf1 : 1 ≤ f := by omega
          have hfQ : f ≤ Q := hle.trans (min_le_right _ _)
          have hdt := ExceptionalModuli.div_totient_le_two_mul_one_add_log f hf1
          have hlogf : 1 + Real.log (f : ℝ) ≤ 3 * Real.log N :=
            (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast (by omega : 0 < f) : (0 : ℝ) < (f : ℝ))
              (by exact_mod_cast hfQ : (f : ℝ) ≤ (Q : ℝ)))).trans hlogQ_le
          have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
          have h1 : (1 : ℝ) / (f.totient : ℝ) = ((f : ℝ) / (f.totient : ℝ)) / (f : ℝ) := by field_simp [hfpos.ne']
          rw [h1]
          calc ((f : ℝ) / (f.totient : ℝ)) / (f : ℝ)
              ≤ (6 * Real.log N) / (f : ℝ) := div_le_div_of_nonneg_right (by linarith only [hdt, hlogf]) hfpos.le
            _ ≤ (6 * Real.log N) / (F_lo : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hFlo_pos (by exact_mod_cast hgt.le)
        have hsub_ls : Finset.Ioc F_lo F_hi ⊆ Finset.Icc 1 F_hi := fun f hf =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hf).1; omega, (Finset.mem_Ioc.mp hf).2⟩
        have hls_raw := SwitchSqrt.mult_large_sieve_Ioc F_hi (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d)
          (Nat.div_le_div_right (Nat.floor_mono (by linarith))) (fun k => α (d * k))
        have hlen_le : (((⌊2 * N⌋₊ / d - ⌊N⌋₊ / d : ℕ) : ℝ)) ≤ 2 * N / (d : ℝ) := by
          have h1 : ⌊2 * N⌋₊ / d - ⌊N⌋₊ / d ≤ ⌊2 * N⌋₊ / d := Nat.sub_le _ _
          have h2 : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1)]
            exact (show ((⌊2 * N⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by
              exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ d).trans (Nat.floor_le (by positivity))
          exact (by exact_mod_cast h1 : ((⌊2 * N⌋₊ / d - ⌊N⌋₊ / d : ℕ) : ℝ) ≤ ((⌊2 * N⌋₊ / d : ℕ) : ℝ)).trans h2
        calc (∑ f ∈ Finset.Ioc F_lo F_hi, (1 / (f.totient : ℝ)) * G d f)
            ≤ ∑ f ∈ Finset.Ioc F_lo F_hi, (6 * Real.log N / (F_lo : ℝ)) * G d f :=
              Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_right (hphi_ub f hf) (hG_nn d f))
          _ = (6 * Real.log N / (F_lo : ℝ)) * ∑ f ∈ Finset.Ioc F_lo F_hi, G d f := (Finset.mul_sum ..).symm
          _ ≤ (6 * Real.log N / (F_lo : ℝ)) * ∑ f ∈ Finset.Icc 1 F_hi, G d f :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_ls (fun _ _ _ => hG_nn d _)) (by positivity)
          _ ≤ (6 * Real.log N / (F_lo : ℝ)) *
                ((Real.pi * ((⌊2 * N⌋₊ / d - ⌊N⌋₊ / d : ℕ) : ℝ) + (F_hi : ℝ) ^ 2) *
                  ∑ k ∈ Finset.Ioc (⌊N⌋₊ / d) (⌊2 * N⌋₊ / d), ‖α (d * k)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hls_raw (by positivity)
          _ ≤ (6 * Real.log N / (F_lo : ℝ)) *
                ((Real.pi * (2 * N / (d : ℝ)) + (F_hi : ℝ) ^ 2) *
                  (((d.divisors.card : ℝ) ^ (2 * kB)) * ((2 * N / (d : ℝ)) * (3 * Real.log N) ^ (2 ^ (2 * kB))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hL2_d
                (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
              exact add_le_add (mul_le_mul_of_nonneg_left hlen_le Real.pi_pos.le) le_rfl
      have hJ_le : (J : ℝ) ≤ 3 * Real.log N := by
        have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have h1 : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ Real.log (Q : ℝ) := by
          have := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at this
        have h2 : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
          have hnn : (0 : ℝ) ≤ (Nat.log 2 Q : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left (show (0.5 : ℝ) ≤ Real.log 2 by linarith only [hlog2]) hnn
          linarith only [hmul, h1]
        have h3 : Real.log (Q : ℝ) ≤ Real.log N := Real.log_le_log (by exact_mod_cast hQ) hQ_le_N
        dsimp [J]; push_cast; linarith only [h2, h3, hlogN_gt1]
      have hbi_le : (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f) ≤
          ∑ j ∈ Finset.range J, ∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (min (F₀ * 2 ^ (j + 1)) Q),
            (1 / (f.totient : ℝ)) * G d f := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => mul_nonneg (by positivity) (hG_nn d _))).trans ?_
        exact sum_biUnion_le_of_nonneg _ _ _ (fun _ => mul_nonneg (by positivity) (hG_nn d _))
      have hterm_j : ∀ j ∈ Finset.range J,
          (∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (min (F₀ * 2 ^ (j + 1)) Q), (1 / (f.totient : ℝ)) * G d f) ≤
          (6 * Real.log N) * (((d.divisors.card : ℝ) ^ (2 * kB)) * (3 * Real.log N) ^ (2 ^ (2 * kB))) *
            (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 4 * (Q : ℝ) * N) := by
        intro j hj
        have h1 := hshell_bd j hj
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hFlo_ge : (F₀ : ℝ) ≤ ((F₀ * 2 ^ j : ℕ) : ℝ) := by
          push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h2j_ge1
        have hFhi_sq : ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2 / ((F₀ * 2 ^ j : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
          have h1' : ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ≤ 2 * ((F₀ * 2 ^ j : ℕ) : ℝ) := by
            have : min (F₀ * 2 ^ (j + 1)) Q ≤ 2 * (F₀ * 2 ^ j) :=
              (min_le_left _ _).trans_eq (by rw [pow_succ]; ring)
            exact_mod_cast this
          have h2' : ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast min_le_right _ _
          have hpos : (0 : ℝ) < ((F₀ * 2 ^ j : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
          rw [div_le_iff₀ hpos, sq]
          have hmul := mul_le_mul h1' h2' (Nat.cast_nonneg _) (by positivity)
          refine hmul.trans_eq ?_; ring
        have hterm1 : (Real.pi * (2 * N / (d : ℝ))) * (2 * N / (d : ℝ)) / ((F₀ * 2 ^ j : ℕ) : ℝ) ≤
            4 * Real.pi * N ^ 2 / (F₀ : ℝ) := by
          have hdn : 2 * N / (d : ℝ) ≤ 2 * N := div_le_self (by positivity) hd_ge1
          have hnum : (Real.pi * (2 * N / (d : ℝ))) * (2 * N / (d : ℝ)) ≤ 4 * Real.pi * N ^ 2 := by
            have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hdn Real.pi_pos.le) hdn (by positivity) (by positivity)
            refine hmul.trans_eq ?_; ring
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < F₀)) hFlo_ge)
        have hterm2 : ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2 * (2 * N / (d : ℝ)) / ((F₀ * 2 ^ j : ℕ) : ℝ) ≤
            4 * (Q : ℝ) * N := by
          have hdn : 2 * N / (d : ℝ) ≤ 2 * N := div_le_self (by positivity) hd_ge1
          have hrew : ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2 * (2 * N / (d : ℝ)) / ((F₀ * 2 ^ j : ℕ) : ℝ) =
              (((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2 / ((F₀ * 2 ^ j : ℕ) : ℝ)) * (2 * N / (d : ℝ)) := by ring
          rw [hrew]
          have hmul := mul_le_mul hFhi_sq hdn (by positivity) (by positivity)
          refine hmul.trans_eq ?_; ring
        refine h1.trans ?_
        have hrew : (6 * Real.log N / ((F₀ * 2 ^ j : ℕ) : ℝ)) *
            ((Real.pi * (2 * N / (d : ℝ)) + ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2) *
              (((d.divisors.card : ℝ) ^ (2 * kB)) * ((2 * N / (d : ℝ)) * (3 * Real.log N) ^ (2 ^ (2 * kB))))) =
            (6 * Real.log N) * (((d.divisors.card : ℝ) ^ (2 * kB)) * (3 * Real.log N) ^ (2 ^ (2 * kB))) *
              ((Real.pi * (2 * N / (d : ℝ))) * (2 * N / (d : ℝ)) / ((F₀ * 2 ^ j : ℕ) : ℝ) +
                ((min (F₀ * 2 ^ (j + 1)) Q : ℕ) : ℝ) ^ 2 * (2 * N / (d : ℝ)) / ((F₀ * 2 ^ j : ℕ) : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      calc (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f)
          ≤ (J : ℝ) * ((6 * Real.log N) * (((d.divisors.card : ℝ) ^ (2 * kB)) * (3 * Real.log N) ^ (2 ^ (2 * kB))) *
              (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 4 * (Q : ℝ) * N)) := by
            exact hbi_le.trans ((Finset.sum_le_sum hterm_j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
        _ ≤ (3 * Real.log N) * ((6 * Real.log N) * (((d.divisors.card : ℝ) ^ (2 * kB)) * (3 * Real.log N) ^ (2 ^ (2 * kB))) *
              (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 4 * (Q : ℝ) * N)) :=
            mul_le_mul_of_nonneg_right hJ_le (by positivity)
        _ ≤ (12 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2)) * ((d.divisors.card : ℝ) ^ (2 * kB)) *
              (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 16 * (Q : ℝ) * N) := by
            have hpow2 : (3 * Real.log N) ^ (2 ^ (2 * kB) + 2) =
                (3 * Real.log N) ^ (2 ^ (2 * kB)) * (3 * Real.log N) ^ 2 := pow_add _ _ _
            rw [hpow2]
            have hQ4 : 4 * (Q : ℝ) * N ≤ 16 * (Q : ℝ) * N := by
              have hQN_nn : 0 ≤ (Q : ℝ) * N := by positivity
              linarith only [hQN_nn]
            have h6 : 3 * Real.log N * (6 * Real.log N) ≤ 12 * (3 * Real.log N) ^ 2 := by
              have hsq : 0 ≤ (Real.log N) ^ 2 := sq_nonneg _
              have hrew1 : 3 * Real.log N * (6 * Real.log N) = 18 * (Real.log N) ^ 2 := by ring
              have hrew2 : 12 * (3 * Real.log N) ^ 2 = 108 * (Real.log N) ^ 2 := by ring
              linarith only [hsq, hrew1, hrew2]
            have hstep := mul_le_mul (mul_le_mul_of_nonneg_right h6
              (by positivity : 0 ≤ ((d.divisors.card : ℝ) ^ (2 * kB)) * (3 * Real.log N) ^ (2 ^ (2 * kB))))
              (add_le_add_left hQ4 (4 * Real.pi * N ^ 2 / (F₀ : ℝ))) (by positivity) (by positivity)
            have hrewL : 3 * Real.log N * (6 * Real.log N * ((d.divisors.card : ℝ) ^ (2 * kB) * (3 * Real.log N) ^ (2 ^ (2 * kB))) *
                  (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 4 * (Q : ℝ) * N)) =
                (3 * Real.log N * (6 * Real.log N) * ((d.divisors.card : ℝ) ^ (2 * kB) * (3 * Real.log N) ^ (2 ^ (2 * kB)))) *
                  (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 4 * (Q : ℝ) * N) := by ring
            have hrewR : 12 * ((3 * Real.log N) ^ (2 ^ (2 * kB)) * (3 * Real.log N) ^ 2) * (d.divisors.card : ℝ) ^ (2 * kB) *
                  (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 16 * (Q : ℝ) * N) =
                (12 * (3 * Real.log N) ^ 2 * ((d.divisors.card : ℝ) ^ (2 * kB) * (3 * Real.log N) ^ (2 ^ (2 * kB)))) *
                  (4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 16 * (Q : ℝ) * N) := by ring
            linarith only [hstep, hrewL, hrewR]
  have hd_sum : (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ (2 * kB + 1)) / (d.totient : ℝ)) ≤
      2 * (3 * Real.log N) ^ (2 ^ (2 * kB + 1) + 1) :=
    (ExceptionalModuli.sum_divisors_pow_div_totient_le (2 * kB + 1) Q hQ).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith)
          hlogQ_le _) (by norm_num))
  have hmain_part : 4 * Real.pi * N ^ 2 / (F₀ : ℝ) + 16 * (Q : ℝ) * N ≤
      48 * N ^ 2 / (Real.log N) ^ C_F := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have ht1 : 4 * Real.pi * N ^ 2 / (F₀ : ℝ) ≤ 32 * N ^ 2 / (Real.log N) ^ C_F := by
      have hnum : 4 * Real.pi * N ^ 2 ≤ 16 * N ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hpi4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg N))
        linarith only [h1, show Real.pi * (4 * N ^ 2) = 4 * Real.pi * N ^ 2 by ring,
          show 4 * (4 * N ^ 2) = 16 * N ^ 2 by ring]
      calc 4 * Real.pi * N ^ 2 / (F₀ : ℝ)
          ≤ 16 * N ^ 2 / (F₀ : ℝ) := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
        _ ≤ 16 * N ^ 2 / ((Real.log N) ^ C_F / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hF0_ge
        _ = 32 * N ^ 2 / (Real.log N) ^ C_F := by ring
    have ht2 : 16 * (Q : ℝ) * N ≤ 16 * N ^ 2 / (Real.log N) ^ C_F := by
      have h1 := mul_le_mul_of_nonneg_right hQN (by positivity : 0 ≤ 16 * N)
      linarith only [h1, show (Q : ℝ) * (16 * N) = 16 * (Q : ℝ) * N by ring,
        show N / (Real.log N) ^ C_F * (16 * N) = 16 * N ^ 2 / (Real.log N) ^ C_F by ring]
    have hsum : 32 * N ^ 2 / (Real.log N) ^ C_F + 16 * N ^ 2 / (Real.log N) ^ C_F =
        48 * N ^ 2 / (Real.log N) ^ C_F := by ring
    linarith only [ht1, ht2, hsum]
  have hcomb_ls : (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
      (2 * (3 * Real.log N) ^ 3) * (12 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2)) *
        (2 * (3 * Real.log N) ^ (2 ^ (2 * kB + 1) + 1)) * (48 * N ^ 2 / (Real.log N) ^ C_F) := by
    refine hswap_d.trans ?_
    have hsum_d : (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) / (d.totient : ℝ)) *
          ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * G d f) ≤
        (12 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2)) * (48 * N ^ 2 / (Real.log N) ^ C_F) *
          ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ (2 * kB + 1)) / (d.totient : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro d hd
      have h1 := mul_le_mul_of_nonneg_left ((hls_per_d d hd).trans
        (mul_le_mul_of_nonneg_left hmain_part (by positivity)))
        (by positivity : 0 ≤ (d.divisors.card : ℝ) / (d.totient : ℝ))
      refine h1.trans_eq ?_
      rw [pow_succ']; ring
    have h2 := mul_le_mul_of_nonneg_left (hsum_d.trans (mul_le_mul_of_nonneg_left hd_sum (by positivity)))
      (by positivity : (0 : ℝ) ≤ 2 * (3 * Real.log N) ^ 3)
    refine h2.trans_eq ?_; ring
  let E_act : ℕ := 3 + (2 ^ (2 * kB) + 2) + (2 ^ (2 * kB + 1) + 1)
  have hexp_ls : (Real.log N) ^ E_act / (Real.log N) ^ C_F ≤ 1 / (Real.log N) ^ A₂ := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _) (Real.rpow_pos_of_pos hlogN_pos _), one_mul]
    rw [← Real.rpow_natCast (Real.log N) E_act, ← Real.rpow_add hlogN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le hexp
  have hrew_ls : (2 * (3 * Real.log N) ^ 3) * (12 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2)) *
        (2 * (3 * Real.log N) ^ (2 ^ (2 * kB + 1) + 1)) * (48 * N ^ 2 / (Real.log N) ^ C_F) =
      (2304 * (3 : ℝ) ^ E_act) * N ^ 2 * ((Real.log N) ^ E_act / (Real.log N) ^ C_F) := by
    dsimp [E_act]; rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_add]; ring
  rw [hrew_ls] at hcomb_ls
  calc (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m)
      ≤ (2304 * (3 : ℝ) ^ E_act) * N ^ 2 * (1 / (Real.log N) ^ A₂) :=
        hcomb_ls.trans (mul_le_mul_of_nonneg_left hexp_ls (by positivity))
    _ = (2304 * (3 : ℝ) ^ E_act) * N ^ 2 / (Real.log N) ^ A₂ := by rw [mul_one_div]





theorem barban_davenport_halberstam
    (B₀ A : ℝ) (C_SW : ℝ → ℝ) (hB₀ : 1 ≤ B₀) (hA : 0 < A) :
    ∃ C_bdh C_log : ℝ, 0 < C_bdh ∧ 0 < C_log ∧
      ∀ (N : ℝ), 16 ≤ N →
        ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N / (Real.log N) ^ C_log →
          ∀ (α : ℕ → ℂ),
            DivisorBounded B₀ α →
            SiegelWalfiszAt B₀ C_SW N α →
            ∑ q ∈ Finset.Icc 1 Q,
              ((q.divisors.card : ℝ) ^ B₀) *
                ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
                  ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2 ≤
              C_bdh * N ^ 2 / (Real.log N) ^ A := by
  let kB : ℕ := ⌈B₀⌉₊
  let E_triv : ℕ := 2 ^ (2 * kB) + 2 ^ (2 * kB) + 4
  let A₂ : ℝ := 2 * A + (E_triv : ℝ) + 4
  let E_ls : ℕ := 2 ^ (2 * kB + 1) + 2 ^ (2 * kB) + 20
  let C_F : ℝ := A₂ + (E_ls : ℝ) + 4
  let C_log : ℝ := C_F
  let A_sw : ℝ := 2 * C_F + A₂ / 2 + (2 ^ (2 * kB) : ℝ) + 10
  have hAsw_gt1 : 1 < A_sw := by
    dsimp [A_sw, C_F, A₂]
    linarith [show (0 : ℝ) < (2 ^ (2 * kB) : ℝ) by positivity, show (0 : ℝ) ≤ (E_ls : ℝ) by positivity,
      show (0 : ℝ) ≤ (E_triv : ℝ) by positivity]
  let M_sw : ℝ := max 1 |C_SW A_sw|
  have hlog2N : ∀ N : ℝ, 16 ≤ N → 1 + Real.log (2 * N) ≤ 3 * Real.log N := by
    intro N hN
    have hlogN_gt1 : 1 < Real.log N := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN)
    have hlog2 : Real.log 2 < 1 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      simpa using Real.log_lt_log (by norm_num) h1
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  obtain ⟨C_unw, hCunw_eq⟩ : ∃ c : ℝ, c = 1000 * M_sw ^ 2 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) := ⟨_, rfl⟩
  obtain ⟨C_tr, hCtr_eq⟩ : ∃ c : ℝ, c = 100 * (3 : ℝ) ^ (E_triv + 4) := ⟨_, rfl⟩
  obtain ⟨C_bdh, hCbdh_eq⟩ : ∃ c : ℝ, c = max 1 (C_unw + C_tr) := ⟨_, rfl⟩
  have hCunw_pos : 0 < C_unw := by rw [hCunw_eq]; positivity
  have hCtr_pos : 0 < C_tr := by rw [hCtr_eq]; positivity
  have hCbdh_pos : 0 < C_bdh := by rw [hCbdh_eq]; positivity
  refine ⟨C_bdh, C_log, hCbdh_pos, by positivity, ?_⟩
  intro N hN Q hQ hQN α hα hsw
  have hNpos : 0 < N := by linarith
  have hlogN_gt1 : 1 < Real.log N := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hQ_le_N : (Q : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (Real.log N) ^ C_log := Real.one_le_rpow hlogN_gt1.le (by positivity)
    exact hQN.trans (div_le_self hNpos.le h1)
  have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 3 * Real.log N := by
    have h1 : Real.log (Q : ℝ) ≤ Real.log (2 * N) := Real.log_le_log (by exact_mod_cast hQ) (by linarith)
    linarith [hlog2N N hN]
  have hlog2N_fl : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ 3 * Real.log N := by
    have h1 : Real.log (⌊2 * N⌋₊ : ℝ) ≤ Real.log (2 * N) :=
      Real.log_le_log (by exact_mod_cast h2N1) (Nat.floor_le (by positivity))
    linarith [hlog2N N hN]
  let V (q : ℕ) : ℝ :=
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2
  have hV_nn : ∀ q, 0 ≤ V q := fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)

  have hS1_bd : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q) ≤
      C_tr * N ^ 2 * (Real.log N) ^ E_triv := by
    have hα_l2 : (∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) ≤ (2 * N) * (3 * Real.log N) ^ (2 ^ (2 * kB)) := by
      have hsub := dyadicIoc_subset_Icc (by linarith : 1 ≤ N)
      have h1 : (∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ (2 * kB)) := by
        refine (Finset.sum_le_sum fun n hn => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
        have hbase := (hα n hn1).trans (divisors_rpow_le_pow_ceil hn1 (by linarith))
        calc ‖α n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
          _ = (n.divisors.card : ℝ) ^ (2 * kB) := by rw [← pow_mul, mul_comm]
      have h2 := sum_divisors_pow_le_log (2 * kB) h2N1
      exact h1.trans (h2.trans (mul_le_mul (Nat.floor_le (by positivity))
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * N⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2N1); linarith)
          hlog2N_fl _) (by positivity) (by positivity)))
    have htau_q : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) ≤
        (3 * Real.log N) ^ (2 ^ (2 * kB)) := by
      have h1 : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) ≤
          ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * kB)) / (q : ℝ) := by
        apply Finset.sum_le_sum; intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have htau1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hq1
        have h2B_le : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by
          have : B₀ ≤ (kB : ℝ) := Nat.le_ceil B₀
          push_cast; linarith
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le htau1 h2B_le
      exact h1.trans ((ExceptionalModuli.sum_divisors_pow_div_le (2 * kB) Q hQ).trans
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith)
          hlogQ_le _))
    calc (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q)
        ≤ ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) *
            ((3 * N / (q : ℝ)) * ∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqN' : (q : ℝ) ≤ N := (show (q : ℝ) ≤ (Q : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hQ_le_N
          exact mul_le_mul_of_nonneg_left (trivial_variance_bound hq1 hqN' α) (by positivity)
      _ = (3 * N * ∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) *
            (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ (3 * N * ((2 * N) * (3 * Real.log N) ^ (2 ^ (2 * kB)))) * (3 * Real.log N) ^ (2 ^ (2 * kB)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_l2 (by positivity)) htau_q
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 6 * N ^ 2 * (3 * Real.log N) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) := by rw [pow_add]; ring
      _ ≤ C_tr * N ^ 2 * (Real.log N) ^ E_triv := by
          rw [mul_pow]
          have h3 : (3 : ℝ) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) ≤ (3 : ℝ) ^ (E_triv + 4) :=
            pow_le_pow_right₀ (by norm_num) (by dsimp [E_triv]; omega)
          have hlog : (Real.log N) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) ≤ (Real.log N) ^ E_triv :=
            pow_le_pow_right₀ hlogN_gt1.le (by dsimp [E_triv]; omega)
          have h1 : 6 * (3 : ℝ) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) ≤ C_tr := by
            have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) := by positivity
            rw [hCtr_eq]; linarith only [h3, h3nn]
          have h2 := mul_le_mul h1 hlog (by positivity) (by positivity)
          have h3' := mul_le_mul_of_nonneg_right h2 (sq_nonneg N)
          have hrew1 : 6 * N ^ 2 * ((3 : ℝ) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) * (Real.log N) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB))) =
              6 * (3 : ℝ) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) * (Real.log N) ^ (2 ^ (2 * kB) + 2 ^ (2 * kB)) * N ^ 2 := by ring
          have hrew2 : C_tr * N ^ 2 * (Real.log N) ^ E_triv = C_tr * (Real.log N) ^ E_triv * N ^ 2 := by ring
          linarith only [h3', hrew1, hrew2]

  have hS2_bd : (∑ q ∈ Finset.Icc 1 Q, V q) ≤ C_unw * N ^ 2 / (Real.log N) ^ A₂ := by
    have hswap := bdh_conductor_swap N Q α
    set F₀ : ℕ := max 2 ⌊(Real.log N) ^ C_F⌋₊
    have hF0_ge2 : 2 ≤ F₀ := le_max_left 2 _
    have hF0_le : (F₀ : ℝ) ≤ 2 * (Real.log N) ^ C_F := by
      have hpow1 : (1 : ℝ) ≤ (Real.log N) ^ C_F := Real.one_le_rpow hlogN_gt1.le (by positivity)
      by_cases h : 2 ≤ ⌊(Real.log N) ^ C_F⌋₊
      · have : F₀ = ⌊(Real.log N) ^ C_F⌋₊ := max_eq_right h
        rw [this]; linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log N) ^ C_F)]
      · have : F₀ = 2 := max_eq_left (by omega)
        rw [this]; norm_num; linarith
    have hF0_ge : (Real.log N) ^ C_F / 2 ≤ (F₀ : ℝ) := by
      by_cases h : 2 ≤ ⌊(Real.log N) ^ C_F⌋₊
      · have hlt : (Real.log N) ^ C_F < (⌊(Real.log N) ^ C_F⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (2 : ℝ) ≤ (⌊(Real.log N) ^ C_F⌋₊ : ℝ) := by exact_mod_cast h
        have hF : (⌊(Real.log N) ^ C_F⌋₊ : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast le_max_right 2 _
        linarith
      · have hlt : (Real.log N) ^ C_F < 2 := by
          have : ⌊(Real.log N) ^ C_F⌋₊ < 2 := by omega
          have h1 := Nat.lt_floor_add_one ((Real.log N) ^ C_F)
          have h2 : (⌊(Real.log N) ^ C_F⌋₊ : ℝ) ≤ 1 := by exact_mod_cast (by omega : ⌊(Real.log N) ^ C_F⌋₊ ≤ 1)
          linarith
        have h2 : (2 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast hF0_ge2
        linarith
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 Q) (fun f => f ≤ F₀)] at hswap
    have hC_le : C_SW A_sw ≤ M_sw := (le_abs_self _).trans (le_max_right 1 _)
    have hMsw_pos : 0 < M_sw := by positivity
    have hsmall_raw := bdh_small_conductors (A₂ := A₂) hB₀ hN hQ hAsw_gt1 hC_le hMsw_pos hlogQ_le hF0_le
      (by
        have hCF_nn : 0 ≤ C_F := by positivity
        have h2k_nn : (0 : ℝ) ≤ (2 ^ (2 * kB) : ℝ) := by positivity
        dsimp [A_sw]; push_cast; linarith only [hCF_nn, h2k_nn])
      hsw
    have hsmall_f : (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
        (C_unw / 2) * N ^ 2 / (Real.log N) ^ A₂ := by
      refine hsmall_raw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg N))
        (Real.rpow_pos_of_pos hlogN_pos A₂).le)
      have h3p : (3 : ℝ) ^ (2 ^ (2 * kB) + 1) ≤ (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) := by
        have he1 : 2 ^ (2 * kB) + 1 ≤ E_ls + 2 ^ (2 * kB) + 20 :=
          calc 2 ^ (2 * kB) + 1 ≤ 2 ^ (2 * kB) + 20 := Nat.add_le_add_left (by decide) _
            _ ≤ E_ls + (2 ^ (2 * kB) + 20) := Nat.le_add_left _ _
            _ = E_ls + 2 ^ (2 * kB) + 20 := (add_assoc ..).symm
        exact pow_le_pow_right₀ (by norm_num) he1
      have h1 := mul_le_mul_of_nonneg_left h3p (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg M_sw))
      have hnn : 0 ≤ M_sw ^ 2 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) := by positivity
      rw [hCunw_eq]; linarith only [h1, hnn]
    have hlarge_raw := bdh_large_conductors (A₂ := A₂) hB₀ hN hQ hQN (by positivity) hlogQ_le hlog2N_fl hF0_ge2 hF0_ge
      (by
        have hnat : 3 + (2 ^ (2 * kB) + 2) + (2 ^ (2 * kB + 1) + 1) ≤ E_ls := by dsimp [E_ls]; omega
        have hcast : ((3 + (2 ^ (2 * kB) + 2) + (2 ^ (2 * kB + 1) + 1) : ℕ) : ℝ) ≤ (E_ls : ℝ) := by exact_mod_cast hnat
        dsimp [C_log, C_F]; linarith only [hcast])
      hα
    have hlarge_f : (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * bdhPrimSum N α f m) ≤
        (C_unw / 2) * N ^ 2 / (Real.log N) ^ A₂ := by
      refine hlarge_raw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg N))
        (Real.rpow_pos_of_pos hlogN_pos A₂).le)
      have hM1 : 1 ≤ M_sw ^ 2 := one_le_pow₀ (le_max_left 1 _)
      let E_act : ℕ := 3 + (2 ^ (2 * kB) + 2) + (2 ^ (2 * kB + 1) + 1)
      have h3_le : 2304 * (3 : ℝ) ^ E_act ≤ 500 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) := by
        have h2304 : (2304 : ℝ) ≤ 500 * (3 : ℝ) ^ 2 := by norm_num
        have he1 : E_act + 2 ≤ E_ls := by dsimp [E_act, E_ls]; omega
        have he : E_act + 2 ≤ E_ls + 2 ^ (2 * kB) + 20 :=
          he1.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        calc (2304 : ℝ) * (3 : ℝ) ^ E_act
            ≤ (500 * (3 : ℝ) ^ 2) * (3 : ℝ) ^ E_act := mul_le_mul_of_nonneg_right h2304 (by positivity)
          _ = 500 * (3 : ℝ) ^ (E_act + 2) := by rw [pow_add]; ring
          _ ≤ 500 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by norm_num)
      have hM_mul := le_mul_of_one_le_right (by positivity : 0 ≤ 500 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20)) hM1
      have hcomb : 2304 * (3 : ℝ) ^ E_act ≤ 500 * M_sw ^ 2 * (3 : ℝ) ^ (E_ls + 2 ^ (2 * kB) + 20) := by
        refine (h3_le.trans hM_mul).trans_eq ?_; ring
      rw [hCunw_eq]; linarith only [hcomb]
    have hsum_half : (C_unw / 2) * N ^ 2 / (Real.log N) ^ A₂ + (C_unw / 2) * N ^ 2 / (Real.log N) ^ A₂ =
        C_unw * N ^ 2 / (Real.log N) ^ A₂ := by ring
    linarith only [hswap, hsmall_f, hlarge_f, hsum_half]

  have hcs_final : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ B₀) * V q) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q) *
      (∑ q ∈ Finset.Icc 1 Q, V q) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
      (fun q => ((q.divisors.card : ℝ) ^ B₀) * Real.sqrt (V q))
      (fun q => Real.sqrt (V q))
    have hlhs : (∑ q ∈ Finset.Icc 1 Q, (((q.divisors.card : ℝ) ^ B₀) * Real.sqrt (V q)) * Real.sqrt (V q)) =
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ B₀) * V q := by
      apply Finset.sum_congr rfl; intro q _
      rw [mul_assoc, Real.mul_self_sqrt (hV_nn q)]
    have hrhs1 : (∑ q ∈ Finset.Icc 1 Q, (((q.divisors.card : ℝ) ^ B₀) * Real.sqrt (V q)) ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q := by
      apply Finset.sum_congr rfl; intro q _
      rw [mul_pow, Real.sq_sqrt (hV_nn q), ← Real.rpow_natCast ((q.divisors.card : ℝ) ^ B₀) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B₀]; push_cast; rfl
    have hrhs2 : (∑ q ∈ Finset.Icc 1 Q, (Real.sqrt (V q)) ^ 2) = ∑ q ∈ Finset.Icc 1 Q, V q := by
      apply Finset.sum_congr rfl; intro q _; exact Real.sq_sqrt (hV_nn q)
    rwa [hlhs, hrhs1, hrhs2] at h
  have hsq_final : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ B₀) * V q) ^ 2 ≤
      (C_bdh * N ^ 2 / (Real.log N) ^ A) ^ 2 := by
    have h1 := hcs_final.trans (mul_le_mul hS1_bd hS2_bd (Finset.sum_nonneg (fun _ _ => hV_nn _)) (by positivity))
    have hexp_fin : (Real.log N) ^ E_triv / (Real.log N) ^ A₂ ≤ 1 / ((Real.log N) ^ A) ^ 2 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _) (sq_pos_of_pos (Real.rpow_pos_of_pos hlogN_pos _)), one_mul]
      rw [← Real.rpow_natCast (Real.log N) E_triv, ← Real.rpow_natCast ((Real.log N) ^ A) 2,
          ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_add hlogN_pos]
      refine Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le ?_
      dsimp [A₂]; linarith
    have hC_prod : C_tr * C_unw ≤ C_bdh ^ 2 := by
      have h1' : C_tr ≤ C_bdh := by rw [hCbdh_eq]; exact (by linarith only [hCunw_pos] : C_tr ≤ C_unw + C_tr).trans (le_max_right 1 _)
      have h2' : C_unw ≤ C_bdh := by rw [hCbdh_eq]; exact (by linarith only [hCtr_pos] : C_unw ≤ C_unw + C_tr).trans (le_max_right 1 _)
      exact (mul_le_mul h1' h2' hCunw_pos.le hCbdh_pos.le).trans_eq (sq C_bdh).symm
    calc (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ B₀) * V q) ^ 2
        ≤ (C_tr * C_unw) * (N ^ 2) ^ 2 * ((Real.log N) ^ E_triv / (Real.log N) ^ A₂) := by
          refine h1.trans_eq ?_; ring
      _ ≤ C_bdh ^ 2 * (N ^ 2) ^ 2 * (1 / ((Real.log N) ^ A) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_prod (sq_nonneg _)) hexp_fin (by positivity) (by positivity)
      _ = (C_bdh * N ^ 2 / (Real.log N) ^ A) ^ 2 := by rw [div_pow, mul_pow]; ring
  exact le_of_sq_le_sq hsq_final (by positivity)

end BarbanDavenportHalberstam

end

end Conjectures.Goldbach.Maynard11over21
