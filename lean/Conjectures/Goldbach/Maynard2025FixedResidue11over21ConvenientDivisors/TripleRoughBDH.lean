import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBDHPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section
private lemma coprime_mod_of_coprime {n q : ℕ} (h : Nat.Coprime n q) : Nat.Coprime (n % q) q := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  have hrec := Nat.gcd_rec q n
  rw [Nat.gcd_comm q n] at hrec
  omega


lemma parseval_apWeightC_finset (I : Finset ℕ) (q : ℕ) [NeZero q] (α : ℕ → ℂ) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) =
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ I, α n * χ (n : ZMod q)‖ ^ 2 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  set S := I.filter (fun n => Nat.Coprime n q)
  set B := (Finset.range q).filter (fun b => Nat.Coprime b q)
  have hchar_S : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ I, α n * χ (n : ZMod q)) = ∑ n ∈ S, α n * χ (n : ZMod q) := by
    intro χ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      simp [hcop, MulChar.map_nonunit χ hnu]
  have hap_eq : ∀ b ∈ B,
      (∑ n ∈ I, α n * apWeightC (b : ℤ) q n) =
        (∑ n ∈ S.filter (fun n => n % q = b), α n) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n) := by
    intro b hb
    obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
    have hb_lt' : b < q := Finset.mem_range.mp hb_lt
    unfold apWeightC apWeightR
    have hsplit : (∑ n ∈ I, α n *
          (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ)) =
        (∑ n ∈ I, if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ I, if Nat.Coprime n q then α n else 0) := by
      have hterm : ∀ n ∈ I,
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
  have hmaps : ∀ n ∈ S, n % q ∈ B := fun n hn =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hqpos),
      coprime_mod_of_coprime (Finset.mem_filter.mp hn).2⟩
  have hall : (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2 : ℝ) =
      (q.totient : ℝ) * ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hc : ∀ (χ : DirichletCharacter ℂ q) (n : ℕ), n ∈ S →
        conj (χ (n : ZMod q)) = χ (n : ZMod q)⁻¹ := by
      intro χ n hn
      have hx : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2
      have h1 : χ (n : ZMod q) * χ (n : ZMod q)⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit _ hx, map_one]
      have hnorm : ‖χ (n : ZMod q)‖ = 1 := by
        obtain ⟨u, hu⟩ := hx
        have hpow : (χ (n : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        have hnp : ‖χ (n : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
      have h2 : conj (χ (n : ZMod q)) * χ (n : ZMod q) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
      calc conj (χ (n : ZMod q))
          = conj (χ (n : ZMod q)) * (χ (n : ZMod q) * χ (n : ZMod q)⁻¹) := by rw [h1, mul_one]
        _ = (conj (χ (n : ZMod q)) * χ (n : ZMod q)) * χ (n : ZMod q)⁻¹ := by ring
        _ = χ (n : ZMod q)⁻¹ := by rw [h2, one_mul]
    have hnormSq_eq : ∀ z : ℂ, (((‖z‖ : ℝ) : ℂ) ^ 2) = conj z * z := by
      intro z; rw [← Complex.ofReal_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hnormSq_eq]
    calc (∑ χ : DirichletCharacter ℂ q,
            conj (∑ n ∈ S, α n * χ (n : ZMod q)) * (∑ n ∈ S, α n * χ (n : ZMod q)))
        = ∑ χ : DirichletCharacter ℂ q, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
            (conj (α n₁) * α n₂) * (χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q)) := by
          apply Finset.sum_congr rfl; intro χ _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n₁ hn₁
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n₂ _
          rw [map_mul, hc χ n₁ hn₁]; ring
      _ = ∑ n₁ ∈ S, ∑ n₂ ∈ S, (conj (α n₁) * α n₂) *
            ∑ χ : DirichletCharacter ℂ q, χ (n₁ : ZMod q)⁻¹ * χ (n₂ : ZMod q) := by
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
            conj (∑ n ∈ S.filter (fun n => n % q = b), α n) *
              (∑ n ∈ S.filter (fun n => n % q = b), α n) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n₁ hn₁
          have hn1b : n₁ % q = b := (Finset.mem_filter.mp hn₁).2
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := S)]
          apply Finset.sum_congr rfl; intro n₂ _
          have hiff : (n₁ : ZMod q) = (n₂ : ZMod q) ↔ n₂ % q = b := by
            rw [ZMod.natCast_eq_natCast_iff', hn1b, eq_comm]
          simp only [hiff]
  have hcardB : (B.card : ℝ) = (q.totient : ℝ) := by
    have : B.card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    exact_mod_cast this
  have h1_sum : (∑ n ∈ S, α n * (1 : DirichletCharacter ℂ q) (n : ZMod q)) = ∑ n ∈ S, α n := by
    apply Finset.sum_congr rfl; intro n hn
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2
    rw [MulChar.one_apply hu, mul_one]
  have hnonprinc : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2) =
      (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2) -
        ‖∑ n ∈ S, α n‖ ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => ‖∑ n ∈ S, α n * χ (n : ZMod q)‖ ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    have herase : Finset.univ.erase (1 : DirichletCharacter ℂ q) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := by ext χ; simp
    rw [herase, h1_sum] at hsplit; linarith
  have hvar : (∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)‖ ^ 2) =
      (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
        (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by
    set μ : ℂ := ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)
    have hsum_fib : (∑ b ∈ B, ∑ n ∈ S.filter (fun n => n % q = b), α n) = ∑ n ∈ S, α n :=
      Finset.sum_fiberwise_of_maps_to hmaps α
    have hexp : ∀ z : ℂ, ‖z - μ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * conj μ).re + ‖μ‖ ^ 2 := by
      intro z
      have h1 := Complex.normSq_sub z μ
      have h2 : (z * conj μ).re = (conj z * μ).re := by
        have := Complex.conj_re (z * conj μ); simp only [map_mul, starRingEnd_self_apply] at this; linarith
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith [h1, h2]
    have hrew : (∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2) =
        (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
        2 * ((∑ n ∈ S, α n) * conj μ).re + (B.card : ℝ) * ‖μ‖ ^ 2 := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Complex.re_sum, ← Finset.sum_mul, hsum_fib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, hcardB]
    have hμ_norm : ‖μ‖ ^ 2 = (1 / (q.totient : ℝ)) ^ 2 * ‖∑ n ∈ S, α n‖ ^ 2 := by
      dsimp [μ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hcross : ((∑ n ∈ S, α n) * conj μ).re = (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by
      dsimp [μ]
      rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (∑ n ∈ S, α n), mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hμ_norm, hcross]; field_simp; ring
  have hlhs : (∑ b ∈ B, ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) =
      (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
        (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun b hb => by rw [hap_eq b hb])]
    exact hvar
  have hrhs : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ I, α n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 -
        ‖∑ n ∈ S, α n‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun χ _ => by rw [hchar_S χ]), hnonprinc, hall]
  rw [hlhs, hrhs]; field_simp

private def convPrimSum (I : Finset ℕ) (α : ℕ → ℂ) (f m : ℕ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ f,
    if ψ.IsPrimitive then
      ‖∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ^ 2
    else 0

private lemma convPrimSum_nonneg (I : Finset ℕ) (α : ℕ → ℂ) (f m : ℕ) :
    0 ≤ convPrimSum I α f m :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

private lemma bdh_conductor_swap_finset (I : Finset ℕ) (Q : ℕ) (α : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q,
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
      ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m := by
  have hper_q : ∀ q ∈ Finset.Icc 1 Q,
      (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
        (1 / (q.totient : ℝ)) * ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), convPrimSum I α f (q / f) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : q ≠ 0 := by omega
    let : NeZero q := ⟨hq0⟩
    rw [parseval_apWeightC_finset I q α]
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
    let : NeZero f := ⟨by omega⟩
    let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).filter (fun χ => χ.conductor = f)
    let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
    have hsub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
      intro χ hχ
      have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
      let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
      have hψp : ψ.IsPrimitive := by subst hcf; exact χ.primitiveCharacter_isPrimitive
      have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by subst hcf; exact χ.changeLevel_primitiveCharacter
      exact Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψp⟩, hψeq⟩
    calc (∑ χ ∈ fib, ‖∑ n ∈ I, α n * χ (n : ZMod q)‖ ^ 2)
        ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd), ‖∑ n ∈ I, α n * χ (n : ZMod q)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ ψ ∈ primF, ‖∑ n ∈ I, α n * (DirichletCharacter.changeLevel hfdvd ψ) (n : ZMod q)‖ ^ 2 := by
          rw [Finset.sum_image]
          intro ψ₁ _ ψ₂ _ heq; exact DirichletCharacter.changeLevel_injective hfdvd heq
      _ = convPrimSum I α f (q / f) := by
          dsimp [convPrimSum, primF]; rw [Finset.sum_filter]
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
            ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) * ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f), convPrimSum I α f (q / f) :=
        Finset.sum_le_sum hper_q
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ Finset.Icc 2 Q,
          if f ∣ q then (1 / (q.totient : ℝ)) * convPrimSum I α f (q / f) else 0 := by
        apply Finset.sum_le_sum; intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf
          have hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hf).2,
            (Nat.le_of_dvd (by omega) hdvd).trans hqQ⟩, hdvd⟩
        · intro _ _ _; exact mul_nonneg (by positivity) (convPrimSum_nonneg ..)
    _ = ∑ f ∈ Finset.Icc 2 Q, ∑ q ∈ Finset.Icc 1 Q,
          if f ∣ q then (1 / (q.totient : ℝ)) * convPrimSum I α f (q / f) else 0 := Finset.sum_comm
    _ ≤ ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m := by
        apply Finset.sum_le_sum; intro f hf
        have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
        have hbij : (∑ q ∈ Finset.Icc 1 Q, if f ∣ q then (1 / (q.totient : ℝ)) * convPrimSum I α f (q / f) else 0) =
            ∑ m ∈ Finset.Icc 1 (Q / f), (1 / ((f * m).totient : ℝ)) * convPrimSum I α f m := by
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
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hphi_le (convPrimSum_nonneg ..)

private lemma log_bound_8x {x Y : ℝ} (hx : 16 ≤ x) (hY1 : 1 ≤ Y) (hYx : Y ≤ 8 * x) :
    1 + Real.log Y ≤ 5 * Real.log x := by
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlog8 : Real.log 8 < 3 := by
    have h1 : (8 : ℝ) < Real.exp 3 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by decide)
      norm_num at hpow; linarith
    simpa using Real.log_lt_log (by norm_num) h1
  have hle : Real.log Y ≤ Real.log (8 * x) := Real.log_le_log (by linarith) hYx
  rw [Real.log_mul (by norm_num) (by linarith)] at hle
  linarith

private lemma trilinear_conv_bdh_triv
    {B₁ x K L : ℝ} {Q : ℕ} {α : ℕ → ℂ}
    (hB₁ : 1 ≤ B₁) (hx : 16 ≤ x) (hKL1 : 1 ≤ K * L) (hKLx : K * L ≤ 2 * x)
    (hQ : 1 ≤ Q) (hQ_le_KL : (Q : ℝ) ≤ K * L) (hα_db : DivisorBounded B₁ α) :
    (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) *
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
      (1000 * (5 : ℝ) ^ (2 ^ (2 * ⌈B₁⌉₊) + 2 ^ 2 + 8)) * (K * L) ^ 2 *
        (Real.log x) ^ (2 ^ (2 * ⌈B₁⌉₊) + 2 ^ 2 + 4) := by
  let kB1 : ℕ := ⌈B₁⌉₊
  have hKLpos : 0 < K * L := by linarith
  have h4KL_nn : 0 ≤ 4 * K * L := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
    have hle : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le h4KL_nn).trans (by linarith)
    linarith [log_bound_8x hx (by exact_mod_cast h4KL1) hle]
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 5 * Real.log x :=
    log_bound_8x hx (by exact_mod_cast hQ) (by linarith)
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  have hα_l2 : (∑ n ∈ I, ‖α n‖ ^ 2) ≤ (4 * K * L) * (5 * Real.log x) ^ (2 ^ (2 * kB1)) := by
    have hsub : I ⊆ Finset.Icc 1 ⌊4 * K * L⌋₊ := by
      intro n hn
      have h1 := (Finset.mem_Ioc.mp hn).1
      have h2 := (Finset.mem_Ioc.mp hn).2
      have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (∑ n ∈ I, ‖α n‖ ^ 2) ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * K * L⌋₊, ((n.divisors.card : ℝ) ^ (2 * kB1)) := by
      refine (Finset.sum_le_sum fun n hn => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
      have hbase := (hα_db n hn1).trans (divisors_rpow_le_pow_ceil hn1 (by linarith))
      calc ‖α n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ kB1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
        _ = (n.divisors.card : ℝ) ^ (2 * kB1) := by rw [← pow_mul, mul_comm]
    exact h1.trans ((sum_divisors_pow_le_log (2 * kB1) h4KL1).trans (mul_le_mul (Nat.floor_le h4KL_nn)
      (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊4 * K * L⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h4KL1); linarith)
        hlog4KL _) (by positivity) h4KL_nn))
  have htriv_V : ∀ q ∈ Finset.Icc 1 Q,
      (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
        (10 * K * L / (q : ℝ)) * ∑ n ∈ I, ‖α n‖ ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqKL : (q : ℝ) ≤ K * L := (show (q : ℝ) ≤ (Q : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hQ_le_KL
    let : NeZero q := ⟨by omega⟩
    set S := I.filter (fun n => Nat.Coprime n q)
    set B := (Finset.range q).filter (fun b => Nat.Coprime b q)
    have hmaps : ∀ n ∈ S, n % q ∈ B := fun n hn =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hq1),
        coprime_mod_of_coprime (Finset.mem_filter.mp hn).2⟩
    have hcardB : (B.card : ℝ) = (q.totient : ℝ) := by
      have : B.card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
      exact_mod_cast this
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hsub_eq : ∀ b ∈ B,
        (∑ n ∈ I, α n * apWeightC (b : ℤ) q n) =
          (∑ n ∈ S.filter (fun n => n % q = b), α n) -
          ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n) := by
      intro b hb
      obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
      have hb_lt' : b < q := Finset.mem_range.mp hb_lt
      unfold apWeightC apWeightR
      have hsp : (∑ n ∈ I, α n * (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ)) =
          (∑ n ∈ I, if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
          ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ I, if Nat.Coprime n q then α n else 0) := by
        have ht : ∀ n ∈ I,
            α n * (((if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
              (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) : ℝ) : ℂ) =
            (if (q : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then α n else 0) -
            ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (if Nat.Coprime n q then α n else 0) := by
          intro n _; split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsp]; congr 1
      · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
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
    have hvar_le : (∑ b ∈ B, ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2) ≤
        ∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 := by
      set μ : ℂ := ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (∑ n ∈ S, α n)
      have hsum_fib : (∑ b ∈ B, ∑ n ∈ S.filter (fun n => n % q = b), α n) = ∑ n ∈ S, α n :=
        Finset.sum_fiberwise_of_maps_to hmaps α
      have hexp : ∀ z : ℂ, ‖z - μ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * conj μ).re + ‖μ‖ ^ 2 := by
        intro z
        have h1 := Complex.normSq_sub z μ
        have h2 : (z * conj μ).re = (conj z * μ).re := by
          have := Complex.conj_re (z * conj μ); simp only [map_mul, starRingEnd_self_apply] at this; linarith
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        linarith [h1, h2]
      have hrew : (∑ b ∈ B, ‖(∑ n ∈ S.filter (fun n => n % q = b), α n) - μ‖ ^ 2) =
          (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2) -
          2 * ((∑ n ∈ S, α n) * conj μ).re + (B.card : ℝ) * ‖μ‖ ^ 2 := by
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Complex.re_sum, ← Finset.sum_mul, hsum_fib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun b hb => by rw [hsub_eq b hb]), hrew, hcardB]
      have hμ_norm : ‖μ‖ ^ 2 = (1 / (q.totient : ℝ)) ^ 2 * ‖∑ n ∈ S, α n‖ ^ 2 := by
        dsimp [μ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have hcross : ((∑ n ∈ S, α n) * conj μ).re = (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by
        dsimp [μ]; rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (∑ n ∈ S, α n), mul_assoc,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      rw [hμ_norm, hcross]
      have hnn : 0 ≤ (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by positivity
      have hrew2 : (q.totient : ℝ) * ((1 / (q.totient : ℝ)) ^ 2 * ‖∑ n ∈ S, α n‖ ^ 2) =
          (1 / (q.totient : ℝ)) * ‖∑ n ∈ S, α n‖ ^ 2 := by field_simp
      linarith
    refine hvar_le.trans ?_
    have hcs_each : ∀ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 ≤
        (10 * K * L / (q : ℝ)) * ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 := by
      intro b hb
      have hcs : ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2 ≤
          ((S.filter (fun n => n % q = b)).card : ℝ) * ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (sq_sum_le_card_mul_sum_sq (s := S.filter (fun n => n % q = b)) (f := fun n => ‖α n‖))
      have hcard_le : ((S.filter (fun n => n % q = b)).card : ℝ) ≤ 10 * K * L / (q : ℝ) := by
        have hsub : S.filter (fun n => n % q = b) ⊆
            (Finset.Icc 1 ⌊4 * K * L⌋₊).filter (fun n => (q : ℤ) ∣ ((n : ℤ) - (b : ℤ))) := by
          intro n hn
          obtain ⟨hnS, hmod⟩ := Finset.mem_filter.mp hn
          have hnI := (Finset.mem_filter.mp hnS).1
          have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by norm_cast)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hnI).1; omega,
            (Finset.mem_Ioc.mp hnI).2⟩, ?_⟩
          rw [← Int.modEq_iff_dvd, Int.ModEq]
          have hb_lt' : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          have hb_mod : (b : ℤ) % (q : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt')
          rw [hb_mod, ← hmod, Int.natCast_emod]
        have hc := (Finset.card_le_card hsub).trans (disp_card_ap_Icc_le ⌊4 * K * L⌋₊ q hq1 (b : ℤ))
        have hdiv : ((⌊4 * K * L⌋₊ / q : ℕ) : ℝ) ≤ 4 * K * L / (q : ℝ) := by
          rw [le_div_iff₀ hqpos]
          exact (by exact_mod_cast Nat.div_mul_le_self ⌊4 * K * L⌋₊ q :
            ((⌊4 * K * L⌋₊ / q : ℕ) : ℝ) * (q : ℝ) ≤ (⌊4 * K * L⌋₊ : ℝ)).trans (Nat.floor_le h4KL_nn)
        have h1le : (1 : ℝ) ≤ K * L / (q : ℝ) := (one_le_div hqpos).mpr hqKL
        calc ((S.filter (fun n => n % q = b)).card : ℝ)
            ≤ ((⌊4 * K * L⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          _ = ((⌊4 * K * L⌋₊ / q : ℕ) : ℝ) + 1 := by push_cast; rfl
          _ ≤ 4 * K * L / (q : ℝ) + K * L / (q : ℝ) := add_le_add hdiv h1le
          _ ≤ 10 * K * L / (q : ℝ) := by rw [← add_div]; gcongr; linarith
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc (∑ b ∈ B, ‖∑ n ∈ S.filter (fun n => n % q = b), α n‖ ^ 2)
        ≤ ∑ b ∈ B, (10 * K * L / (q : ℝ)) * ∑ n ∈ S.filter (fun n => n % q = b), ‖α n‖ ^ 2 := Finset.sum_le_sum hcs_each
      _ = (10 * K * L / (q : ℝ)) * ∑ n ∈ S, ‖α n‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
      _ ≤ (10 * K * L / (q : ℝ)) * ∑ n ∈ I, ‖α n‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
            (div_nonneg (by linarith) hqpos.le)
  have htau_q : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) / (q : ℝ)) ≤ (5 * Real.log x) ^ (2 ^ 2) :=
    (ExceptionalModuli.sum_divisors_pow_div_le 2 Q hQ).trans
      (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith) hlogQ _)
  calc (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) *
          ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) * ((10 * K * L / (q : ℝ)) * ∑ n ∈ I, ‖α n‖ ^ 2) :=
        Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (htriv_V q hq) (by positivity))
    _ = (10 * K * L * ∑ n ∈ I, ‖α n‖ ^ 2) * ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) / (q : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    _ ≤ (10 * K * L * ((4 * K * L) * (5 * Real.log x) ^ (2 ^ (2 * kB1)))) * (5 * Real.log x) ^ (2 ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα_l2 (by linarith)) htau_q
          (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg (by linarith) (mul_nonneg h4KL_nn (by positivity)))
    _ = (40 * (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2)) * (K * L) ^ 2 * (Real.log x) ^ (2 ^ (2 * kB1) + 2 ^ 2) := by
        rw [mul_pow, mul_pow, pow_add]; ring
    _ ≤ (1000 * (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 8)) * (K * L) ^ 2 * (Real.log x) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 4) := by
        have h5 : (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2) ≤ (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 8) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hlog : (Real.log x) ^ (2 ^ (2 * kB1) + 2 ^ 2) ≤ (Real.log x) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 4) :=
          pow_le_pow_right₀ hlogx_gt1.le (by omega)
        have h40 : 40 * (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2) ≤ 1000 * (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 8) := by
          have hnn : (0 : ℝ) ≤ (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2) := by positivity
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h40 (by positivity)) hlog (by positivity) (by positivity)

private lemma trilinear_conv_bdh_small
    {ε B₀ C_F A_sw A₂ M_sw x K L : ℝ} {Q F₀ : ℕ} {C_SW : ℝ → ℝ} {η lam : ℕ → ℂ}
    (hε : 0 < ε) (hB₀ : 1 ≤ B₀) (hAsw_gt1 : 1 < A_sw) (hC_le : C_SW A_sw ≤ M_sw) (hMsw : 0 < M_sw)
    (hx : 16 ≤ x) (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hKLx : K * L ≤ 2 * x)
    (hQ : 1 ≤ Q) (hQKL : (Q : ℝ) ≤ K * L) (hF0_le : (F₀ : ℝ) ≤ 2 * (Real.log x) ^ C_F)
    (hexp : 4 * C_F + ((2 ^ (2 * ⌈B₀⌉₊) + 1 : ℕ) : ℝ) + ((2 * 2 ^ ⌈B₀⌉₊ : ℕ) : ℝ) + A₂ ≤ 2 * A_sw)
    (hlam : DivisorBounded B₀ lam) (hsw : SiegelWalfiszAt B₀ C_SW K η) :
    (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) *
          convPrimSum (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) (convSeq K L η lam) f m) ≤
      (64 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 ^ (2 * ⌈B₀⌉₊) + 2 * 2 ^ ⌈B₀⌉₊ + 4)) *
        (K * L) ^ 2 / (Real.log x) ^ A₂ := by
  let kB : ℕ := ⌈B₀⌉₊
  have hx1 : 1 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hlogK_ge : ε * Real.log x ≤ Real.log K := by
    calc ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow (by linarith) ε).symm
      _ ≤ Real.log K := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) ε) hK
  have hlogK_pos : 0 < Real.log K := lt_of_lt_of_le (mul_pos hε hlogx_pos) hlogK_ge
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 5 * Real.log x := log_bound_8x hx (by exact_mod_cast hQ) (by linarith)
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set α : ℕ → ℂ := convSeq K L η lam
  have hlam_l1 : (∑ ℓ ∈ dyadicIoc L, ‖lam ℓ‖) ≤ (2 * L) * (5 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hL1
    have h2L1 : 1 ≤ ⌊2 * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hlog2L : Real.log (⌊2 * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
      have hle : (⌊2 * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by positivity)).trans (by nlinarith)
      linarith [log_bound_8x hx (by exact_mod_cast h2L1) hle]
    have h1 : (∑ ℓ ∈ dyadicIoc L, ‖lam ℓ‖) ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊2 * L⌋₊, ((ℓ.divisors.card : ℝ) ^ kB) :=
      (Finset.sum_le_sum fun ℓ hℓ => (hlam ℓ (Finset.mem_Icc.mp (hsub hℓ)).1).trans
        (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hℓ)).1 (by linarith))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    exact h1.trans ((sum_divisors_pow_le_log kB h2L1).trans (mul_le_mul (Nat.floor_le (by positivity))
      (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * L⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2L1); linarith)
        hlog2L _) (by positivity) (by positivity)))
  have hchar_factor : ∀ (f m : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
      (∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
        (∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ => Nat.Coprime ℓ m), lam ℓ * ψ (ℓ : ZMod f)) *
        (∑ k ∈ (dyadicIoc K).filter (fun k => Nat.Coprime k m), η k * ψ (k : ZMod f)) := by
    intro f m _ ψ
    rw [Finset.sum_filter]
    have h1 : (∑ n ∈ I, if Nat.Coprime n m then α n * ψ (n : ZMod f) else 0) =
        ∑ n ∈ I, α n * (if Nat.Coprime n m then ψ (n : ZMod f) else 0) := by
      apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
    rw [h1, convSeq_sum_eq (by linarith) (by linarith) η lam, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [Nat.coprime_mul_iff_left]
    by_cases hkm : k.Coprime m <;> by_cases hℓm : ℓ.Coprime m
    · simp only [eq_true hkm, eq_true hℓm, and_self, ↓reduceIte, Nat.cast_mul, map_mul]; ring
    · simp only [eq_true hkm, eq_false hℓm, and_false, ↓reduceIte, zero_mul, mul_zero]
    · simp only [eq_false hkm, eq_true hℓm, false_and, ↓reduceIte, mul_zero]
    · simp only [eq_false hkm, eq_false hℓm, and_self, ↓reduceIte, mul_zero]
  have hsw_char : ∀ (f m : ℕ) [NeZero f], 2 ≤ f → 1 ≤ m →
      ∀ (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive →
        ‖∑ k ∈ (dyadicIoc K).filter (fun k => Nat.Coprime k m), η k * ψ (k : ZMod f)‖ ≤
          (f.totient : ℝ) * (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw := by
    intro f m _ hf2 hm1 ψ hψp
    have hf1 : 1 ≤ f := by omega
    have hψne1 : ψ ≠ 1 := by
      intro h1
      have hc1 : ψ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
      have hcf : ψ.conductor = f := hψp
      omega
    set B := (Finset.range f).filter (fun b => Nat.Coprime b f)
    have hcardB : (B.card : ℝ) = (f.totient : ℝ) := by
      have : B.card = f.totient := by
        rw [Nat.totient_eq_card_coprime]
        apply congrArg Finset.card; ext b; simp only [B, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
      exact_mod_cast this
    have hsum_ψ : (∑ b ∈ B, ψ (b : ZMod f)) = 0 := by
      have hbij_u : (∑ b ∈ B, ψ (b : ZMod f)) = ∑ x : ZMod f, ψ x := by
        have h0 : (∑ x : ZMod f, ψ x) = ∑ x ∈ Finset.univ.filter (fun x : ZMod f => IsUnit x), ψ x := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro x _
          by_cases hu : IsUnit x
          · simp [hu]
          · simp [hu, MulChar.map_nonunit ψ hu]
        rw [h0]
        refine Finset.sum_bij (fun b _ => (b : ZMod f)) ?_ ?_ ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime b f).mpr (Finset.mem_filter.mp hb).2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
          have hmeq : b₁ % f = b₂ % f := (ZMod.natCast_eq_natCast_iff' b₁ b₂ f).mp heq
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmeq
        · intro x hx
          have hu := (Finset.mem_filter.mp hx).2
          refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
            ZMod.natCast_zmod_val x⟩
          exact (ZMod.isUnit_iff_coprime x.val f).mp (by rwa [ZMod.natCast_zmod_val])
        · intro _ _; rfl
      rw [hbij_u]
      exact MulChar.sum_eq_zero_of_ne_one hψne1
    set Km := (dyadicIoc K).filter (fun k => Nat.Coprime k m)
    have hdecomp : (∑ k ∈ Km, η k * ψ (k : ZMod f)) =
        ∑ b ∈ B, ψ (b : ZMod f) * ∑ k ∈ Km, η k * apWeightC (b : ℤ) f k := by
      have hterm : ∀ k ∈ Km, η k * ψ (k : ZMod f) =
          ∑ b ∈ B, ψ (b : ZMod f) * (η k * apWeightC (b : ℤ) f k) := by
        intro k _
        unfold apWeightC apWeightR
        have hsp : (∑ b ∈ B, ψ (b : ZMod f) * (η k *
              (((if (f : ℤ) ∣ ((k : ℤ) - (b : ℤ)) then (1 : ℝ) else 0) -
                (if Nat.Coprime k f then (1 : ℝ) / (f.totient : ℝ) else 0) : ℝ) : ℂ))) =
            (∑ b ∈ B, if (f : ℤ) ∣ ((k : ℤ) - (b : ℤ)) then ψ (b : ZMod f) * η k else 0) -
            (∑ b ∈ B, ψ (b : ZMod f)) * (η k * (((if Nat.Coprime k f then (1 : ℝ) / (f.totient : ℝ) else 0) : ℝ) : ℂ)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _; split_ifs <;> push_cast <;> ring
        rw [hsp, hsum_ψ, zero_mul, sub_zero]
        by_cases hkf : Nat.Coprime k f
        · have hbmem : k % f ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hf1), coprime_mod_of_coprime hkf⟩
          rw [Finset.sum_eq_single (k % f)]
          · have hdvd : (f : ℤ) ∣ ((k : ℤ) - ((k % f : ℕ) : ℤ)) := by
              rw [← Int.modEq_iff_dvd, Int.ModEq]
              have hlt : k % f < f := Nat.mod_lt k hf1
              rw [Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]
            simp only [hdvd, ↓reduceIte, ZMod.natCast_mod, mul_comm]
          · intro b hb hne
            have hndvd : ¬ ((f : ℤ) ∣ ((k : ℤ) - (b : ℤ))) := fun hdvd => by
              apply hne
              have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
              rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
              have hb_mod : (b : ℤ) % (f : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
              have h1 : ((k % f : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← hdvd]
              exact (Int.ofNat.inj h1).symm
            simp only [hndvd, ↓reduceIte]
          · intro hnot; exact False.elim (hnot hbmem)
        · have hnu : ¬ IsUnit (k : ZMod f) := fun hu => hkf ((ZMod.isUnit_iff_coprime k f).mp hu)
          rw [MulChar.map_nonunit ψ hnu, mul_zero]
          symm; apply Finset.sum_eq_zero; intro b hb
          have hndvd : ¬ ((f : ℤ) ∣ ((k : ℤ) - (b : ℤ))) := fun hdvd => by
            apply hkf
            have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            have hb_cop := (Finset.mem_filter.mp hb).2
            rw [← Int.modEq_iff_dvd, Int.ModEq] at hdvd
            have hb_mod : (b : ℤ) % (f : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb_lt)
            have h1 : ((k % f : ℕ) : ℤ) = (b : ℤ) := by rw [Int.natCast_emod, ← hb_mod, ← hdvd]
            have hmod : k % f = b := Int.ofNat.inj h1
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
            exact hb_cop.symm
          simp only [hndvd, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
    rw [hdecomp]
    have hmaxB : max B₀ 1 = B₀ := max_eq_left hB₀
    have hpow_logK : (Real.log K) ^ (-A_sw) ≤ (1 / ε) ^ A_sw / (Real.log x) ^ A_sw := by
      have h1 : (1 / ε) ^ A_sw = (ε ^ A_sw)⁻¹ := by rw [one_div, Real.inv_rpow hε.le]
      rw [Real.rpow_neg hlogK_pos.le, h1, div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.mul_rpow hε.le hlogx_pos.le]
      exact Real.rpow_le_rpow (by positivity) hlogK_ge (by linarith)
    calc ‖∑ b ∈ B, ψ (b : ZMod f) * ∑ k ∈ Km, η k * apWeightC (b : ℤ) f k‖
        ≤ ∑ b ∈ B, ‖ψ (b : ZMod f) * ∑ k ∈ Km, η k * apWeightC (b : ℤ) f k‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ B, (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw := by
          apply Finset.sum_le_sum; intro b hb
          have hb_cop : Nat.Coprime f ((b : ℤ).natAbs) := by simpa using (Finset.mem_filter.mp hb).2.symm
          rw [norm_mul]
          have hsw_b := hsw A_sw hAsw_gt1 m f hm1 hf1 (b : ℤ) hb_cop
          rw [hmaxB] at hsw_b
          calc ‖ψ (b : ZMod f)‖ * ‖∑ k ∈ Km, η k * apWeightC (b : ℤ) f k‖
              ≤ 1 * (C_SW A_sw * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log K) ^ A_sw) :=
                mul_le_mul (ψ.norm_le_one _) hsw_b (norm_nonneg _) zero_le_one
            _ = C_SW A_sw * K * ((m.divisors.card : ℝ) ^ B₀) * (Real.log K) ^ (-A_sw) := by
                rw [one_mul, Real.rpow_neg hlogK_pos.le, div_eq_mul_inv]
            _ ≤ M_sw * K * ((m.divisors.card : ℝ) ^ B₀) * ((1 / ε) ^ A_sw / (Real.log x) ^ A_sw) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity))
                  (by positivity)) hpow_logK (by positivity) (by positivity)
            _ = _ := by ring
      _ = (f.totient : ℝ) * (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardB]; ring
  have hper_fm : ∀ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), ∀ m ∈ Finset.Icc 1 (Q / f),
      convPrimSum I α f m ≤
        (f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB)) *
          (K * L) ^ 2 * ((m.divisors.card : ℝ) ^ (2 * B₀)) *
          ((Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2) := by
    intro f hf m hm
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    let : NeZero f := ⟨by omega⟩
    have hcard_char : (Fintype.card (DirichletCharacter ℂ f) : ℝ) = (f.totient : ℝ) := by
      have : Fintype.card (DirichletCharacter ℂ f) = f.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact_mod_cast this
    unfold convPrimSum
    calc (∑ ψ : DirichletCharacter ℂ f,
            if ψ.IsPrimitive then ‖∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ^ 2 else 0)
        ≤ ∑ _ψ : DirichletCharacter ℂ f,
            (((2 * L) * (5 * Real.log x) ^ (2 ^ kB)) *
              ((f.totient : ℝ) * (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw)) ^ 2 := by
          apply Finset.sum_le_sum; intro ψ _
          split_ifs with hψp
          · rw [hchar_factor f m ψ, norm_mul]
            refine pow_le_pow_left₀ (by positivity) (mul_le_mul ?_ (hsw_char f m hf2 hm1 ψ hψp)
              (norm_nonneg _) (by positivity)) 2
            calc ‖∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ => Nat.Coprime ℓ m), lam ℓ * ψ (ℓ : ZMod f)‖
                ≤ ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ => Nat.Coprime ℓ m), ‖lam ℓ * ψ (ℓ : ZMod f)‖ := norm_sum_le _ _
              _ ≤ ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ => Nat.Coprime ℓ m), ‖lam ℓ‖ :=
                  Finset.sum_le_sum fun ℓ _ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
              _ ≤ ∑ ℓ ∈ dyadicIoc L, ‖lam ℓ‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
              _ ≤ (2 * L) * (5 * Real.log x) ^ (2 ^ kB) := hlam_l1
          · positivity
      _ = (f.totient : ℝ) *
            (((2 * L) * (5 * Real.log x) ^ (2 ^ kB)) *
              ((f.totient : ℝ) * (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char]
      _ = (f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB)) *
            (K * L) ^ 2 * ((m.divisors.card : ℝ) ^ (2 * B₀)) *
            ((Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2) := by
          have hε2 : ((1 / ε) ^ A_sw) ^ 2 = (1 / ε) ^ (2 * A_sw) := by
            rw [← Real.rpow_natCast ((1 / ε) ^ A_sw) 2, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
          have hm2 : (((m.divisors.card : ℝ) ^ B₀)) ^ 2 = (m.divisors.card : ℝ) ^ (2 * B₀) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; push_cast; ring_nf
          have h5pow : ((5 * Real.log x) ^ (2 ^ kB)) ^ 2 =
              (5 : ℝ) ^ (2 * 2 ^ kB) * (Real.log x) ^ (2 * 2 ^ kB) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ kB) 2]
          calc (f.totient : ℝ) * (((2 * L) * (5 * Real.log x) ^ (2 ^ kB)) *
                  ((f.totient : ℝ) * (M_sw * (1 / ε) ^ A_sw) * K * ((m.divisors.card : ℝ) ^ B₀) / (Real.log x) ^ A_sw)) ^ 2
              = (f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * ((1 / ε) ^ A_sw) ^ 2 * ((5 * Real.log x) ^ (2 ^ kB)) ^ 2) *
                  (K * L) ^ 2 * (((m.divisors.card : ℝ) ^ B₀)) ^ 2 / ((Real.log x) ^ A_sw) ^ 2 := by ring
            _ = _ := by rw [hε2, hm2, h5pow]; ring
  have hm_sum : ∀ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀),
      (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * ((m.divisors.card : ℝ) ^ (2 * B₀))) ≤
        2 * (5 * Real.log x) ^ (2 ^ (2 * kB) + 1) := by
    intro f _
    by_cases hQf : 1 ≤ Q / f
    · have hlogQf : 1 + Real.log ((Q / f : ℕ) : ℝ) ≤ 5 * Real.log x :=
        (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hQf)
          (Nat.cast_le.mpr (Nat.div_le_self Q f)))).trans hlogQ
      have h2B : ⌈2 * B₀⌉₊ ≤ 2 * kB := Nat.ceil_le.mpr (by
        have : B₀ ≤ (kB : ℝ) := Nat.le_ceil B₀; push_cast; linarith)
      calc (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * ((m.divisors.card : ℝ) ^ (2 * B₀)))
          = ∑ m ∈ Finset.Icc 1 (Q / f), ((m.divisors.card : ℝ) ^ (2 * B₀)) / (m.totient : ℝ) := by
            apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ 2 * (1 + Real.log ((Q / f : ℕ) : ℝ)) ^ (2 ^ ⌈2 * B₀⌉₊ + 1) :=
            sum_divisors_rpow_div_totient_le (by linarith) hQf
        _ ≤ 2 * (5 * Real.log x) ^ (2 ^ ⌈2 * B₀⌉₊ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log ((Q / f : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hQf); linarith) hlogQf _) (by norm_num)
        _ ≤ 2 * (5 * Real.log x) ^ (2 ^ (2 * kB) + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h2B) 1)) (by norm_num)
    · have h0 : Q / f = 0 := Nat.eq_zero_of_not_pos (fun hpos => hQf hpos)
      rw [h0]; simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]; positivity
  have hf_sum16 : (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) * (f.totient : ℝ) ^ 3) ≤
      16 * (Real.log x) ^ (4 * C_F) := by
    have hsub : (Finset.Icc 2 Q).filter (· ≤ F₀) ⊆ Finset.Icc 1 F₀ := by
      intro f hf; exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega,
        (Finset.mem_filter.mp hf).2⟩
    calc (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) * (f.totient : ℝ) ^ 3)
        ≤ ∑ _f ∈ Finset.Icc 1 F₀, (F₀ : ℝ) ^ 3 := by
          refine (Finset.sum_le_sum fun f hf => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega
          have hphi_pos : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf1
          have hphi_le : (f.totient : ℝ) ≤ (F₀ : ℝ) := by
            exact_mod_cast (Nat.totient_le f).trans (Finset.mem_filter.mp hf).2
          have hphi1 : (1 : ℝ) ≤ (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf1
          have hrew : (1 / (f.totient : ℝ)) * (f.totient : ℝ) ^ 3 = (f.totient : ℝ) ^ 2 := by field_simp
          rw [hrew]
          calc (f.totient : ℝ) ^ 2 ≤ (f.totient : ℝ) ^ 3 := pow_le_pow_right₀ hphi1 (by decide)
            _ ≤ (F₀ : ℝ) ^ 3 := pow_le_pow_left₀ hphi_pos.le hphi_le 3
      _ = (F₀ : ℝ) ^ 4 := by simp [Nat.card_Icc]; ring
      _ ≤ (2 * (Real.log x) ^ C_F) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hF0_le 4
      _ = 16 * (Real.log x) ^ (4 * C_F) := by
          rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ C_F) 4, ← Real.rpow_mul hlogx_pos.le]
          norm_num; ring_nf
  have hexp_sw : (Real.log x) ^ (4 * C_F) * (Real.log x) ^ (2 ^ (2 * kB) + 1) *
        (Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2 ≤ 1 / (Real.log x) ^ A₂ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← Real.rpow_natCast (Real.log x) (2 ^ (2 * kB) + 1),
        ← Real.rpow_natCast (Real.log x) (2 * 2 ^ kB),
        ← Real.rpow_natCast ((Real.log x) ^ A_sw) 2,
        ← Real.rpow_mul hlogx_pos.le,
        ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
    apply Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le
    push_cast at hexp ⊢; linarith
  calc (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m)
      ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) *
          ((f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB)) *
            (K * L) ^ 2 * ((Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2) *
            (2 * (5 * Real.log x) ^ (2 ^ (2 * kB) + 1))) := by
        apply Finset.sum_le_sum; intro f hf
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m)
            ≤ ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) *
                ((f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB)) *
                  (K * L) ^ 2 * ((m.divisors.card : ℝ) ^ (2 * B₀)) *
                  ((Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2)) :=
              Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (hper_fm f hf m hm) (by positivity))
          _ = ((f.totient : ℝ) ^ 3 * (4 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB)) *
                (K * L) ^ 2 * ((Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2)) *
              (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * ((m.divisors.card : ℝ) ^ (2 * B₀))) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hm_sum f hf) (by positivity)
    _ = (∑ f ∈ (Finset.Icc 2 Q).filter (· ≤ F₀), (1 / (f.totient : ℝ)) * (f.totient : ℝ) ^ 3) *
          ((8 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1))) *
            (K * L) ^ 2 * ((Real.log x) ^ (2 ^ (2 * kB) + 1) * (Real.log x) ^ (2 * 2 ^ kB) /
              ((Real.log x) ^ A_sw) ^ 2)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _
        rw [mul_pow, pow_add]; ring
    _ ≤ (16 * (Real.log x) ^ (4 * C_F)) *
          ((8 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1))) *
            (K * L) ^ 2 * ((Real.log x) ^ (2 ^ (2 * kB) + 1) * (Real.log x) ^ (2 * 2 ^ kB) /
              ((Real.log x) ^ A_sw) ^ 2)) :=
        mul_le_mul_of_nonneg_right hf_sum16 (by positivity)
    _ = (128 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1))) *
          (K * L) ^ 2 * ((Real.log x) ^ (4 * C_F) * (Real.log x) ^ (2 ^ (2 * kB) + 1) *
            (Real.log x) ^ (2 * 2 ^ kB) / ((Real.log x) ^ A_sw) ^ 2) := by ring
    _ ≤ (128 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1))) *
          (K * L) ^ 2 * (1 / (Real.log x) ^ A₂) :=
        mul_le_mul_of_nonneg_left hexp_sw (by positivity)
    _ ≤ (64 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 ^ (2 * kB) + 2 * 2 ^ kB + 4)) *
          (K * L) ^ 2 / (Real.log x) ^ A₂ := by
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        have h5p : (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1)) * 2 ≤ (5 : ℝ) ^ (2 ^ (2 * kB) + 2 * 2 ^ kB + 4) := by
          have h1 : (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1)) * 5 ≤
              (5 : ℝ) ^ (2 ^ (2 * kB) + 2 * 2 ^ kB + 4) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hnn : (0 : ℝ) ≤ (5 : ℝ) ^ (2 * 2 ^ kB + (2 ^ (2 * kB) + 1)) := by positivity
          linarith
        have hfac : 0 ≤ M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) := by positivity
        nlinarith

private lemma trilinear_conv_bdh_large_dyadic
    {x K L : ℝ} {Q F₀ d : ℕ} {α : ℕ → ℂ}
    (hx : 16 ≤ x) (hKL1 : 1 ≤ K * L) (hKLx : K * L ≤ 2 * x)
    (hQ : 1 ≤ Q) (hQ_le_KL : (Q : ℝ) ≤ K * L) (hF0_ge2 : 2 ≤ F₀) (hd1 : 1 ≤ d) :
    (∑ f ∈ (Finset.Icc 2 (Q / d)).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ f,
          if ψ.IsPrimitive then ‖∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ ^ 2 else 0) ≤
      (100 * (5 * Real.log x) ^ 3) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) *
        (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := by
  have hKLpos : 0 < K * L := by linarith
  have h4KL_nn : 0 ≤ 4 * K * L := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 5 * Real.log x := log_bound_8x hx (by exact_mod_cast hQ) (by linarith)
  let T_d (f : ℕ) : ℝ := ∑ ψ : DirichletCharacter ℂ f,
    if ψ.IsPrimitive then ‖∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ ^ 2 else 0
  have hTd_nn : ∀ f, 0 ≤ T_d f := fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hinv_phi : ∀ f : ℕ, 1 ≤ f → f ≤ Q → (f : ℝ) / (f.totient : ℝ) ≤ 2 * (5 * Real.log x) ^ 2 := by
    intro f hf1 hfQ
    have hexp := totient_inv_mul_expand hf1 le_rfl
    simp only [mul_one, Nat.totient_one, Nat.cast_one, div_one, one_mul] at hexp
    rw [hexp]
    have hsub : f.divisors.filter (fun k => Squarefree k ∧ Nat.Coprime k 1) ⊆ Finset.Icc 1 Q := by
      intro k hk
      have hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hfQ⟩
    calc (∑ k ∈ f.divisors.filter (fun k => Squarefree k ∧ Nat.Coprime k 1), (1 : ℝ) / (k.totient : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ (0 : ℝ)) / (k.totient : ℝ) :=
          (Finset.sum_le_sum fun _ _ => by simp).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ 2 * (1 + Real.log (Q : ℝ)) ^ (2 ^ ⌈(0 : ℝ)⌉₊ + 1) := sum_divisors_rpow_div_totient_le le_rfl hQ
      _ = 2 * (1 + Real.log (Q : ℝ)) ^ 2 := by simp
      _ ≤ 2 * (5 * Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith) hlogQ 2) (by norm_num)
  by_cases hnonempty : F₀ < Q / d
  · set D₀ : ℕ := Q / d
    have hF0_pos : 1 ≤ F₀ := by omega
    have hK_dy : D₀ ≤ F₀ * 2 ^ (Nat.clog 2 D₀ + 1) := by
      have h1 : D₀ ≤ 2 ^ Nat.clog 2 D₀ := Nat.le_pow_clog (by decide) D₀
      have h2 : 2 ^ Nat.clog 2 D₀ ≤ 2 ^ (Nat.clog 2 D₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc D₀ ≤ 1 * 2 ^ (Nat.clog 2 D₀ + 1) := by rw [one_mul]; exact h1.trans h2
        _ ≤ F₀ * 2 ^ (Nat.clog 2 D₀ + 1) := Nat.mul_le_mul_right _ hF0_pos
    set J : ℕ := Nat.clog 2 D₀ + 1
    have hcov' : (Finset.Icc 2 D₀).filter (fun f => ¬ f ≤ F₀) ⊆
        (Finset.range J).biUnion (fun j => Finset.Ioc (F₀ * 2 ^ j) (min D₀ (F₀ * 2 ^ (j + 1)))) := by
      intro f hf
      have hfD : f ≤ D₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).2
      have hfgt : F₀ < f := Nat.lt_of_not_ge (Finset.mem_filter.mp hf).2
      have hex : ∃ j, f ≤ F₀ * 2 ^ (j + 1) := ⟨Nat.clog 2 D₀, hfD.trans hK_dy⟩
      let j := Nat.find hex
      have hj_hi : f ≤ F₀ * 2 ^ (j + 1) := Nat.find_spec hex
      have hj_lo : F₀ * 2 ^ j < f := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0, pow_zero, mul_one]; exact hfgt
        · have hlt := Nat.find_min hex (Nat.sub_lt hjpos Nat.one_pos)
          push Not at hlt; rwa [Nat.sub_add_cancel hjpos] at hlt
      have hj_lt : j < J := by
        by_contra hge; push Not at hge
        have h1 : F₀ * 2 ^ J ≤ F₀ * 2 ^ j := Nat.mul_le_mul_left F₀ (Nat.pow_le_pow_right (by decide) hge)
        have : f ≤ F₀ * 2 ^ J := hfD.trans hK_dy
        omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨hj_lo, le_min hfD hj_hi⟩⟩
    have hbi : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (g : ℕ → ℝ), (∀ z, 0 ≤ g z) →
        (∑ z ∈ s.biUnion t, g z) ≤ ∑ i ∈ s, ∑ z ∈ t i, g z := by
      intro s t g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hi]
        have hu : (∑ z ∈ t i ∪ s.biUnion t, g z) ≤ (∑ z ∈ t i, g z) + ∑ z ∈ s.biUnion t, g z := by
          have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
          have hnn : 0 ≤ ∑ z ∈ t i ∩ s.biUnion t, g z := Finset.sum_nonneg (fun z _ => hg z)
          linarith only [h, hnn]
        exact hu.trans (add_le_add le_rfl ih)
    have hbiU : (∑ f ∈ (Finset.Icc 2 D₀).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * T_d f) ≤
        ∑ j ∈ Finset.range J, ∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (min D₀ (F₀ * 2 ^ (j + 1))),
          (1 / (f.totient : ℝ)) * T_d f :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov' (fun _ _ _ => mul_nonneg (by positivity) (hTd_nn _))).trans
        (hbi _ _ _ (fun f => mul_nonneg (by positivity) (hTd_nn _)))
    have hblock : ∀ j ∈ Finset.range J,
        (∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) (min D₀ (F₀ * 2 ^ (j + 1))), (1 / (f.totient : ℝ)) * T_d f) ≤
          (2 * (5 * Real.log x) ^ 2) *
            (Real.pi * (4 * K * L / (d : ℝ)) / ((F₀ : ℝ) * (2 : ℝ) ^ j) +
              4 * (min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1)))) *
            (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := by
      intro j _
      set F_hi := min D₀ (F₀ * 2 ^ (j + 1))
      have h1 : (∑ f ∈ Finset.Ioc (F₀ * 2 ^ j) F_hi, (1 / (f.totient : ℝ)) * T_d f) ≤
          ((2 * (5 * Real.log x) ^ 2) / ((F₀ : ℝ) * (2 : ℝ) ^ j)) * ∑ f ∈ Finset.Icc 1 F_hi, T_d f := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun f hf => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun f hf => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hf).1; omega, (Finset.mem_Ioc.mp hf).2⟩)
            (fun _ _ _ => mul_nonneg (by positivity) (hTd_nn _)))
        have hfgt : F₀ * 2 ^ j < f := (Finset.mem_Ioc.mp hf).1
        have hfhi : f ≤ F_hi := (Finset.mem_Ioc.mp hf).2
        have hf1 : 1 ≤ f := by omega
        have hfQ : f ≤ Q := hfhi.trans ((min_le_left _ _).trans (Nat.div_le_self Q d))
        have hinv : (1 : ℝ) / (f.totient : ℝ) ≤ (2 * (5 * Real.log x) ^ 2) / ((F₀ : ℝ) * (2 : ℝ) ^ j) := by
          have hfp : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
          have hlo : (F₀ : ℝ) * (2 : ℝ) ^ j ≤ (f : ℝ) := by exact_mod_cast hfgt.le
          calc (1 : ℝ) / (f.totient : ℝ) = ((f : ℝ) / (f.totient : ℝ)) / (f : ℝ) := by field_simp
            _ ≤ (2 * (5 * Real.log x) ^ 2) / ((F₀ : ℝ) * (2 : ℝ) ^ j) :=
                div_le_div₀ (by positivity) (hinv_phi f hf1 hfQ) (by positivity) hlo
        exact mul_le_mul_of_nonneg_right hinv (hTd_nn _)
      refine h1.trans ?_
      have hls := SwitchSqrt.mult_large_sieve_Ioc F_hi (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d)
        (Nat.div_le_div_right (Nat.floor_mono (by linarith))) (fun k => α (d * k))
      have hlen : ((⌊4 * K * L⌋₊ / d - ⌊K * L⌋₊ / d : ℕ) : ℝ) ≤ 4 * K * L / (d : ℝ) := by
        calc ((⌊4 * K * L⌋₊ / d - ⌊K * L⌋₊ / d : ℕ) : ℝ)
            ≤ ((⌊4 * K * L⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ (⌊4 * K * L⌋₊ : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self _ d
          _ ≤ 4 * K * L / (d : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le h4KL_nn) hdpos.le
      have hFhi_sq : (F_hi : ℝ) ^ 2 / ((F₀ : ℝ) * (2 : ℝ) ^ j) ≤
          4 * (min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1))) := by
        have hFhi_le1 : (F_hi : ℝ) ≤ (F₀ : ℝ) * (2 : ℝ) ^ (j + 1) := by exact_mod_cast (min_le_right D₀ _)
        have hFhi_le2 : (F_hi : ℝ) ≤ min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1)) :=
          le_min (by exact_mod_cast min_le_left _ _) hFhi_le1
        rw [div_le_iff₀ (by positivity), sq]
        rw [pow_succ] at hFhi_le1
        have hmin_nn : 0 ≤ min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1)) := le_trans (Nat.cast_nonneg _) hFhi_le2
        have hprod : (F_hi : ℝ) * (F_hi : ℝ) ≤
            (min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1))) * ((F₀ : ℝ) * ((2 : ℝ) ^ j * 2)) :=
          mul_le_mul hFhi_le2 hFhi_le1 (Nat.cast_nonneg _) hmin_nn
        have hnn : 0 ≤ (min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1))) * ((F₀ : ℝ) * (2 : ℝ) ^ j) := by positivity
        linarith
      have hls' : (∑ f ∈ Finset.Icc 1 F_hi, T_d f) ≤
          (Real.pi * (4 * K * L / (d : ℝ)) + (F_hi : ℝ) ^ 2) *
            ∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2 :=
        hls.trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hlen Real.pi_pos.le) le_rfl)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc ((2 * (5 * Real.log x) ^ 2) / ((F₀ : ℝ) * (2 : ℝ) ^ j)) * ∑ f ∈ Finset.Icc 1 F_hi, T_d f
          ≤ ((2 * (5 * Real.log x) ^ 2) / ((F₀ : ℝ) * (2 : ℝ) ^ j)) *
              ((Real.pi * (4 * K * L / (d : ℝ)) + (F_hi : ℝ) ^ 2) *
                ∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hls' (by positivity)
        _ = (2 * (5 * Real.log x) ^ 2) *
              (Real.pi * (4 * K * L / (d : ℝ)) / ((F₀ : ℝ) * (2 : ℝ) ^ j) +
                (F_hi : ℝ) ^ 2 / ((F₀ : ℝ) * (2 : ℝ) ^ j)) *
              ∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hFhi_sq) (by positivity))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hJ_le : (J : ℝ) ≤ 5 * Real.log x := by
      have hD0_le : D₀ ≤ Q := Nat.div_le_self Q d
      have hclog_le : (Nat.clog 2 D₀ : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 + 1 := by
        by_cases hD1 : D₀ ≤ 1
        · have : Nat.clog 2 D₀ = 0 := by interval_cases D₀ <;> rfl
          rw [this]; norm_num
          have : (0 : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hQ)) (Real.log_pos (by norm_num)).le
          linarith
        · have hD2 : 1 < D₀ := by omega
          have hclog1 : 1 ≤ Nat.clog 2 D₀ := Nat.clog_pos (by decide) hD2
          have hlt : 2 ^ (Nat.clog 2 D₀ - 1) < D₀ := by
            by_contra hge; push Not at hge
            have hcl : Nat.clog 2 D₀ ≤ Nat.clog 2 D₀ - 1 :=
              (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
            omega
          have hltQ : 2 ^ (Nat.clog 2 D₀ - 1) < Q := lt_of_lt_of_le hlt hD0_le
          have hltR : ((2 : ℝ) ^ (Nat.clog 2 D₀ - 1)) < (Q : ℝ) := by exact_mod_cast hltQ
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 := Real.log_lt_log (by positivity) hltR
          rw [Real.log_pow, Nat.cast_sub hclog1, Nat.cast_one, sub_mul, one_mul] at h1
          have h2 : (Nat.clog 2 D₀ : ℝ) - 1 < Real.log (Q : ℝ) / Real.log 2 := by
            rw [lt_div_iff₀ hlog2_pos]; linarith
          linarith
      have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : Real.exp (1 / 2) < 2 := by
          have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        simpa using Real.log_lt_log (Real.exp_pos _) h1
      have hdiv_le : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
        have hnn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
      have hJeq : (J : ℝ) = (Nat.clog 2 D₀ : ℝ) + 1 := by dsimp [J]; push_cast; rfl
      have hlogQ_le2 : Real.log (Q : ℝ) ≤ Real.log x + 1 := by
        have h1 := Real.log_le_log (by exact_mod_cast hQ) (show (Q : ℝ) ≤ 2 * x by linarith)
        rw [Real.log_mul (by norm_num) (by linarith)] at h1
        have hlog2 : Real.log 2 < 1 := by
          simpa using Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
        linarith
      have hlogx_gt2 : 2 < Real.log x := by
        have h1 : Real.exp 2 < 16 := by
          have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
          linarith
        simpa using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hx)
      linarith
    have hgeom : (∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 2 := by
      have h1 : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (2 : ℝ) ^ j) = 2 - 1 / (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => simp; norm_num
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      cases J with
      | zero => simp
      | succ m =>
        rw [h1 m]
        linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m by positivity]
    refine hbiU.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range J, (2 * (5 * Real.log x) ^ 2) *
            (Real.pi * (4 * K * L / (d : ℝ)) / ((F₀ : ℝ) * (2 : ℝ) ^ j) +
              4 * (min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1)))) *
            (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := Finset.sum_le_sum hblock
      _ = (2 * (5 * Real.log x) ^ 2) *
            ((Real.pi * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)))) * (∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ j) +
              4 * ∑ j ∈ Finset.range J, min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1))) *
            (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2; rw [Finset.sum_add_distrib]; congr 1
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          · rw [Finset.mul_sum]
      _ ≤ (2 * (5 * Real.log x) ^ 2) *
            ((Real.pi * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)))) * 2 + 4 * ((J : ℝ) * (D₀ : ℝ))) *
            (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hgeom (mul_nonneg Real.pi_pos.le (div_nonneg h4KL_nn (by positivity))))
            (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          calc (∑ j ∈ Finset.range J, min (D₀ : ℝ) ((F₀ : ℝ) * (2 : ℝ) ^ (j + 1)))
              ≤ ∑ _j ∈ Finset.range J, (D₀ : ℝ) := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
            _ = (J : ℝ) * (D₀ : ℝ) := by simp
      _ ≤ (100 * (5 * Real.log x) ^ 3) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) *
            (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := by
          have hD0_le : (D₀ : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self Q d
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have h5log_ge1 : (1 : ℝ) ≤ 5 * Real.log x := by linarith
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hnn1 : 0 ≤ 4 * K * L / ((d : ℝ) * (F₀ : ℝ)) := div_nonneg h4KL_nn (by positivity)
          have h1 : (Real.pi * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)))) * 2 ≤
              8 * (5 * Real.log x) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ))) := by
            have hc : 2 * Real.pi ≤ 8 * (5 * Real.log x) := by linarith
            calc (Real.pi * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)))) * 2
                = (2 * Real.pi) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ))) := by ring
              _ ≤ (8 * (5 * Real.log x)) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_right hc hnn1
          have h2 : 4 * ((J : ℝ) * (D₀ : ℝ)) ≤ 8 * (5 * Real.log x) * ((Q : ℝ) / (d : ℝ)) := by
            have h3 := mul_le_mul hJ_le hD0_le (Nat.cast_nonneg _) (by positivity)
            have hnn2 : 0 ≤ (5 * Real.log x) * ((Q : ℝ) / (d : ℝ)) := by positivity
            linarith
          have h3 : (Real.pi * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)))) * 2 + 4 * ((J : ℝ) * (D₀ : ℝ)) ≤
              8 * (5 * Real.log x) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (5 * Real.log x) ^ 2 by positivity)
          have h5 : (2 * (5 * Real.log x) ^ 2) * (8 * (5 * Real.log x) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ))) =
              16 * (5 * Real.log x) ^ 3 * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) := by ring
          have h6 : 0 ≤ (5 * Real.log x) ^ 3 * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) :=
            mul_nonneg (by positivity) (add_nonneg hnn1 (by positivity))
          linarith
  · have hemp : (Finset.Icc 2 (Q / d)).filter (fun f => ¬ f ≤ F₀) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (div_nonneg h4KL_nn (by positivity)) (by positivity)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma trilinear_conv_bdh_large
    {B₁ C_F A₂ x K L : ℝ} {Q F₀ : ℕ} {α : ℕ → ℂ}
    (hB₁ : 1 ≤ B₁) (hx : 16 ≤ x) (hKL1 : 1 ≤ K * L) (hKLx : K * L ≤ 2 * x)
    (hQ : 1 ≤ Q) (hQKL : (Q : ℝ) ≤ K * L / (Real.log x) ^ C_F) (hCF : 0 < C_F)
    (hF0_ge2 : 2 ≤ F₀) (hF0_ge : (Real.log x) ^ C_F / 2 ≤ (F₀ : ℝ))
    (hexp : ((7 + 2 ^ (2 * ⌈B₁⌉₊) + 2 ^ (2 * ⌈B₁⌉₊ + 1) : ℕ) : ℝ) + A₂ ≤ C_F)
    (hα_db : DivisorBounded B₁ α) :
    (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) *
          convPrimSum (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) α f m) ≤
      (10000 * (5 : ℝ) ^ (2 ^ (2 * ⌈B₁⌉₊ + 1) + 2 ^ (2 * ⌈B₁⌉₊) + 24)) *
        (K * L) ^ 2 / (Real.log x) ^ A₂ := by
  let kB1 : ℕ := ⌈B₁⌉₊
  have hKLpos : 0 < K * L := by linarith
  have h4KL_nn : 0 ≤ 4 * K * L := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hQ_le_KL : (Q : ℝ) ≤ K * L :=
    hQKL.trans (div_le_self (by linarith) (Real.one_le_rpow hlogx_gt1.le hCF.le))
  have h4KL1 : 1 ≤ ⌊4 * K * L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hlog4KL : Real.log (⌊4 * K * L⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
    have hle : (⌊4 * K * L⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le h4KL_nn).trans (by linarith)
    linarith [log_bound_8x hx (by exact_mod_cast h4KL1) hle]
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 5 * Real.log x := log_bound_8x hx (by exact_mod_cast hQ) (by linarith)
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  let S_d (d f : ℕ) (ψ : DirichletCharacter ℂ f) : ℝ :=
    ‖∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ ^ 2
  have hmob_cs : ∀ (f m : ℕ) [NeZero f], 1 ≤ m → ∀ ψ : DirichletCharacter ℂ f,
      ‖∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)‖ ^ 2 ≤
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
    have hmob_eq : (∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
          (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)) := by
      have h1 : (∑ n ∈ I.filter (fun n => Nat.Coprime n m), α n * ψ (n : ZMod f)) =
          ∑ n ∈ I, (∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) *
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
      rw [h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
      have hfilter : (∑ n ∈ I, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) * (α n * ψ (n : ZMod f))) =
          ∑ n ∈ I.filter (fun n => d ∣ n), (ArithmeticFunction.moebius d : ℂ) * (α n * ψ (n : ZMod f)) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro n _; split_ifs <;> simp
      rw [hfilter, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hnI
        refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hle⟩
        by_contra hle'
        push Not at hle'
        have : n ≤ ⌊K * L⌋₊ := calc
          n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
          _ ≤ d * (⌊K * L⌋₊ / d) := Nat.mul_le_mul_left d hle'
          _ ≤ ⌊K * L⌋₊ := Nat.mul_div_le _ _
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
      · intro k hk
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hk
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
          Nat.mul_div_cancel_left k hdpos⟩
        · have : ⌊K * L⌋₊ / d + 1 ≤ k := hgt
          have h1 := Nat.lt_div_mul_add (a := ⌊K * L⌋₊) hdpos
          nlinarith
        · exact (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le _ _)
      · intro n hn
        have hdvd := (Finset.mem_filter.mp hn).2
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hpsi : ψ (n : ZMod f) = ψ (d : ZMod f) * ψ ((n / d) : ZMod f) := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
        rw [hpsi, hmul]; ring
    rw [hmob_eq]
    have htri : ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ (d : ZMod f) *
          (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f))‖ ≤
        ∑ d ∈ m.divisors, ‖∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul, norm_mul]
      have hmu_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      have h1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖ψ (d : ZMod f)‖ ≤ 1 :=
        (mul_le_mul hmu_le (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (sq_sum_le_card_mul_sum_sq (s := m.divisors)
        (f := fun d => ‖∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), α (d * k) * ψ (k : ZMod f)‖))
  let T_d (d f : ℕ) : ℝ := ∑ ψ : DirichletCharacter ℂ f, if ψ.IsPrimitive then S_d d f ψ else 0
  have hTd_nn : ∀ d f, 0 ≤ T_d d f := fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hstep1 : (∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m) ≤
      ∑ d ∈ Finset.Icc 1 Q,
        (((d.divisors.card : ℝ) / (d.totient : ℝ)) *
          (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ)))) *
        (∑ f ∈ (Finset.Icc 2 (Q / d)).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * T_d d f) := by
    have hinner : ∀ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀),
        (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m) ≤
          ∑ d ∈ Finset.Icc 1 (Q / f),
            ((d.divisors.card : ℝ) / (d.totient : ℝ)) *
              (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ))) * T_d d f := by
      intro f hf
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
      let : NeZero f := ⟨by omega⟩
      have h1 : (∑ m ∈ Finset.Icc 1 (Q / f), (1 / (m.totient : ℝ)) * convPrimSum I α f m) ≤
          ∑ m ∈ Finset.Icc 1 (Q / f), ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f := by
        apply Finset.sum_le_sum; intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hconv : convPrimSum I α f m ≤ (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, T_d d f := by
          unfold convPrimSum
          calc _ ≤ ∑ ψ : DirichletCharacter ℂ f,
                  if ψ.IsPrimitive then (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, S_d d f ψ else 0 :=
                Finset.sum_le_sum (fun ψ _ => by split_ifs <;> [exact hmob_cs f m hm1 ψ; exact le_rfl])
            _ = (m.divisors.card : ℝ) * ∑ ψ : DirichletCharacter ℂ f,
                  ∑ d ∈ m.divisors, if ψ.IsPrimitive then S_d d f ψ else 0 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ψ _
                split_ifs <;> simp [Finset.mul_sum]
            _ = (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, T_d d f := by congr 1; exact Finset.sum_comm
        calc (1 / (m.totient : ℝ)) * convPrimSum I α f m
            ≤ (1 / (m.totient : ℝ)) * ((m.divisors.card : ℝ) * ∑ d ∈ m.divisors, T_d d f) :=
              mul_le_mul_of_nonneg_left hconv (by positivity)
          _ = ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f := by
              rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      refine h1.trans ?_
      have hpad : (∑ m ∈ Finset.Icc 1 (Q / f), ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f) =
          ∑ d ∈ Finset.Icc 1 (Q / f), ∑ m ∈ (Finset.Icc 1 (Q / f)).filter (fun m => d ∣ m),
            ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f := by
        have hsub : ∀ m ∈ Finset.Icc 1 (Q / f), m.divisors = (Finset.Icc 1 (Q / f)).filter (fun d => d ∣ m) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmQ : m ≤ Q / f := (Finset.mem_Icc.mp hm).2
          ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hdm, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), (Nat.le_of_dvd (by omega) hdm).trans hmQ⟩, hdm⟩,
            fun ⟨_, hdm⟩ => ⟨hdm, by omega⟩⟩
        calc _ = ∑ m ∈ Finset.Icc 1 (Q / f), ∑ d ∈ Finset.Icc 1 (Q / f),
                if d ∣ m then ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f else 0 := by
              apply Finset.sum_congr rfl; intro m hm; rw [hsub m hm, Finset.sum_filter]
          _ = ∑ d ∈ Finset.Icc 1 (Q / f), ∑ m ∈ Finset.Icc 1 (Q / f),
                if d ∣ m then ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f else 0 := Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro d _; rw [← Finset.sum_filter]
      rw [hpad]
      apply Finset.sum_le_sum; intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hbij : (∑ m ∈ (Finset.Icc 1 (Q / f)).filter (fun m => d ∣ m),
            ((m.divisors.card : ℝ) / (m.totient : ℝ)) * T_d d f) =
          ∑ r ∈ Finset.Icc 1 ((Q / f) / d), (((d * r).divisors.card : ℝ) / ((d * r).totient : ℝ)) * T_d d f := by
        refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdm) hd1,
            Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, heq]
        · intro r hr
          obtain ⟨hr1, hrQ⟩ := Finset.mem_Icc.mp hr
          exact ⟨d * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hr1,
            (Nat.mul_le_mul_left d hrQ).trans (Nat.mul_div_le _ _)⟩, dvd_mul_right d r⟩,
            Nat.mul_div_cancel_left r hd1⟩
        · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
      rw [hbij, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hTd_nn ..)
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_div_right (Nat.div_le_self Q f))⟩)
        (fun _ _ _ => by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hnum : ((d * r).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le hd1 hr1
      have hden : (d.totient : ℝ) * (r.totient : ℝ) ≤ ((d * r).totient : ℝ) := by
        exact_mod_cast ExceptionalModuli.totient_mul_ge d r
      have hden_pos : (0 : ℝ) < (d.totient : ℝ) * (r.totient : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hd1) (Nat.totient_pos.mpr hr1)
      exact (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq (by ring)
    calc _ ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀),
            ∑ d ∈ Finset.Icc 1 Q,
              if d ≤ Q / f then
                (((d.divisors.card : ℝ) / (d.totient : ℝ)) *
                  (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ)))) *
                ((1 / (f.totient : ℝ)) * T_d d f)
              else 0 := by
          apply Finset.sum_le_sum; intro f hf
          have hsub : Finset.Icc 1 (Q / f) = (Finset.Icc 1 Q).filter (fun d => d ≤ Q / f) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Nat.div_le_self Q f; omega
          rw [← Finset.sum_filter, ← hsub]
          refine (mul_le_mul_of_nonneg_left (hinner f hf) (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ = ∑ d ∈ Finset.Icc 1 Q, ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => ¬ f ≤ F₀),
            if d ≤ Q / f then
              (((d.divisors.card : ℝ) / (d.totient : ℝ)) *
                (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ)))) *
              ((1 / (f.totient : ℝ)) * T_d d f)
            else 0 := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1; apply Finset.sum_congr ?_ (fun _ _ => rfl)
          ext f; simp only [Finset.mem_filter, Finset.mem_Icc]
          have hle_iff : ∀ {f : ℕ}, 2 ≤ f → (d ≤ Q / f ↔ f ≤ Q / d) := by
            intro f hf2
            constructor
            · intro h
              exact (Nat.le_div_iff_mul_le hd1).mpr ((mul_comm f d) ▸ ((Nat.le_div_iff_mul_le (by omega : 0 < f)).mp h))
            · intro h
              exact (Nat.le_div_iff_mul_le (by omega : 0 < f)).mpr ((mul_comm d f) ▸ ((Nat.le_div_iff_mul_le hd1).mp h))
          exact ⟨fun ⟨⟨⟨hf2, _⟩, hnf⟩, hdf⟩ => ⟨⟨hf2, (hle_iff hf2).mp hdf⟩, hnf⟩,
            fun ⟨⟨hf2, hfd⟩, hnf⟩ => ⟨⟨⟨hf2, hfd.trans (Nat.div_le_self Q d)⟩, hnf⟩, (hle_iff hf2).mpr hfd⟩⟩
  have hdyadic_d : ∀ d ∈ Finset.Icc 1 Q,
      (∑ f ∈ (Finset.Icc 2 (Q / d)).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * T_d d f) ≤
        (100 * (5 * Real.log x) ^ 3) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) *
          (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) := fun d hd =>
    trilinear_conv_bdh_large_dyadic hx hKL1 hKLx hQ hQ_le_KL hF0_ge2 (Finset.mem_Icc.mp hd).1
  have hr_bd : ∀ d ∈ Finset.Icc 1 Q,
      (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ))) ≤ 2 * (5 * Real.log x) ^ 3 := by
    intro d _
    by_cases hQd : 1 ≤ Q / d
    · have hlogQd : 1 + Real.log ((Q / d : ℕ) : ℝ) ≤ 5 * Real.log x :=
        (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hQd) (Nat.cast_le.mpr (Nat.div_le_self Q d)))).trans hlogQ
      calc (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ)))
          = ∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) ^ (1 : ℝ)) / (r.totient : ℝ) := by simp
        _ ≤ 2 * (1 + Real.log ((Q / d : ℕ) : ℝ)) ^ (2 ^ ⌈(1 : ℝ)⌉₊ + 1) := sum_divisors_rpow_div_totient_le zero_le_one hQd
        _ = 2 * (1 + Real.log ((Q / d : ℕ) : ℝ)) ^ 3 := by norm_num
        _ ≤ 2 * (5 * Real.log x) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log ((Q / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hQd); linarith) hlogQd 3) (by norm_num)
    · have h0 : Q / d = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hQd)
      rw [h0]; simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]; positivity
  have hl2_d : ∀ d ∈ Finset.Icc 1 Q,
      (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2) ≤
        ((d.divisors.card : ℝ) ^ (2 * kB1)) * (4 * K * L / (d : ℝ)) * (5 * Real.log x) ^ (2 ^ (2 * kB1)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    by_cases hX : 1 ≤ ⌊4 * K * L⌋₊ / d
    · have hsub : Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d) ⊆ Finset.Icc 1 (⌊4 * K * L⌋₊ / d) := by
        intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1),
          (Finset.mem_Ioc.mp hk).2⟩
      have hlogX : Real.log ((⌊4 * K * L⌋₊ / d : ℕ) : ℝ) + 1 ≤ 5 * Real.log x :=
        (add_le_add (Real.log_le_log (Nat.cast_pos.mpr hX) (Nat.cast_le.mpr (Nat.div_le_self _ d))) le_rfl).trans hlog4KL
      have hX_le : ((⌊4 * K * L⌋₊ / d : ℕ) : ℝ) ≤ 4 * K * L / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]
        exact (by exact_mod_cast Nat.div_mul_le_self _ d : ((⌊4 * K * L⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊4 * K * L⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      calc (∑ k ∈ Finset.Ioc (⌊K * L⌋₊ / d) (⌊4 * K * L⌋₊ / d), ‖α (d * k)‖ ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 (⌊4 * K * L⌋₊ / d), ((d.divisors.card : ℝ) ^ (2 * kB1)) * ((k.divisors.card : ℝ) ^ (2 * kB1)) := by
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hsub hk)).1
            have hbase := (hα_db (d * k) (Nat.mul_pos hd1 hk1)).trans (divisors_rpow_le_pow_ceil (Nat.mul_pos hd1 hk1) (by linarith))
            have hmul : ((d * k).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (k.divisors.card : ℝ) := by
              exact_mod_cast card_divisors_mul_le hd1 hk1
            calc ‖α (d * k)‖ ^ 2 ≤ (((d * k).divisors.card : ℝ) ^ kB1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
              _ = ((d * k).divisors.card : ℝ) ^ (2 * kB1) := by rw [← pow_mul, mul_comm kB1 2]
              _ ≤ ((d.divisors.card : ℝ) * (k.divisors.card : ℝ)) ^ (2 * kB1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hmul _
              _ = _ := mul_pow _ _ _
        _ = ((d.divisors.card : ℝ) ^ (2 * kB1)) * ∑ k ∈ Finset.Icc 1 (⌊4 * K * L⌋₊ / d), ((k.divisors.card : ℝ) ^ (2 * kB1)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((d.divisors.card : ℝ) ^ (2 * kB1)) * ((4 * K * L / (d : ℝ)) * (5 * Real.log x) ^ (2 ^ (2 * kB1))) :=
            mul_le_mul_of_nonneg_left ((sum_divisors_pow_le_log (2 * kB1) hX).trans (mul_le_mul hX_le
              (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log ((⌊4 * K * L⌋₊ / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hX); linarith) hlogX _)
              (by positivity) (by positivity))) (by positivity)
        _ = _ := by ring
    · have h0 : ⌊4 * K * L⌋₊ / d = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hX)
      rw [h0]; simp only [Finset.Ioc_eq_empty_of_le (Nat.zero_le _), Finset.sum_empty]; positivity
  have hd_sum : (∑ d ∈ Finset.Icc 1 Q,
        ((d.divisors.card : ℝ) ^ (2 * kB1 + 1)) / ((d.totient : ℝ) * (d : ℝ) ^ 2)) ≤
      2 * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 1) + 1) := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ (2 * kB1 + 1)) / (d.totient : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hdsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
          exact div_le_div_of_nonneg_left (by positivity) hphi_pos (le_mul_of_one_le_right hphi_pos.le hdsq)
      _ ≤ 2 * (1 + Real.log (Q : ℝ)) ^ (2 ^ (2 * kB1 + 1) + 1) :=
          ExceptionalModuli.sum_divisors_pow_div_totient_le (2 * kB1 + 1) Q hQ
      _ ≤ 2 * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 1) + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ); linarith) hlogQ _) (by norm_num)
  have hfactor_bd : 4 * K * L / (F₀ : ℝ) + (Q : ℝ) ≤ 9 * (K * L) / (Real.log x) ^ C_F := by
    have h1 : 4 * K * L / (F₀ : ℝ) ≤ 8 * (K * L) / (Real.log x) ^ C_F :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hF0_ge).trans_eq (by ring)
    calc 4 * K * L / (F₀ : ℝ) + (Q : ℝ)
        ≤ 8 * (K * L) / (Real.log x) ^ C_F + K * L / (Real.log x) ^ C_F := add_le_add h1 hQKL
      _ = 9 * (K * L) / (Real.log x) ^ C_F := by ring
  refine hstep1.trans ?_
  calc (∑ d ∈ Finset.Icc 1 Q,
          (((d.divisors.card : ℝ) / (d.totient : ℝ)) *
            (∑ r ∈ Finset.Icc 1 (Q / d), ((r.divisors.card : ℝ) / (r.totient : ℝ)))) *
          (∑ f ∈ (Finset.Icc 2 (Q / d)).filter (fun f => ¬ f ≤ F₀), (1 / (f.totient : ℝ)) * T_d d f))
      ≤ ∑ d ∈ Finset.Icc 1 Q,
          (((d.divisors.card : ℝ) / (d.totient : ℝ)) * (2 * (5 * Real.log x) ^ 3)) *
          ((100 * (5 * Real.log x) ^ 3) * (4 * K * L / ((d : ℝ) * (F₀ : ℝ)) + (Q : ℝ) / (d : ℝ)) *
            (((d.divisors.card : ℝ) ^ (2 * kB1)) * (4 * K * L / (d : ℝ)) * (5 * Real.log x) ^ (2 ^ (2 * kB1)))) := by
        apply Finset.sum_le_sum; intro d hd
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hr_bd d hd) (by positivity))
          ((hdyadic_d d hd).trans (mul_le_mul_of_nonneg_left (hl2_d d hd) (by positivity)))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hTd_nn ..)) (by positivity)
    _ = (800 * (5 * Real.log x) ^ (6 + 2 ^ (2 * kB1)) * (K * L) * (4 * K * L / (F₀ : ℝ) + (Q : ℝ))) *
          (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ (2 * kB1 + 1)) / ((d.totient : ℝ) * (d : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [pow_add, pow_succ]; ring
    _ ≤ (800 * (5 * Real.log x) ^ (6 + 2 ^ (2 * kB1)) * (K * L) * (9 * (K * L) / (Real.log x) ^ C_F)) *
          (2 * (5 * Real.log x) ^ (2 ^ (2 * kB1 + 1) + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfactor_bd (by positivity)) hd_sum
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (14400 * (5 : ℝ) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1))) * (K * L) ^ 2 *
          ((Real.log x) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1)) / (Real.log x) ^ C_F) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (10000 * (5 : ℝ) ^ (2 ^ (2 * kB1 + 1) + 2 ^ (2 * kB1) + 24)) * (K * L) ^ 2 / (Real.log x) ^ A₂ := by
        have h5_le : 14400 * (5 : ℝ) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1)) ≤
            10000 * (5 : ℝ) ^ (2 ^ (2 * kB1 + 1) + 2 ^ (2 * kB1) + 24) := by
          have h1 : (5 : ℝ) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1)) * 5 ≤
              (5 : ℝ) ^ (2 ^ (2 * kB1 + 1) + 2 ^ (2 * kB1) + 24) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hnn : (0 : ℝ) ≤ (5 : ℝ) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1)) := by positivity
          linarith
        have hlog_le : (Real.log x) ^ (7 + 2 ^ (2 * kB1) + 2 ^ (2 * kB1 + 1)) / (Real.log x) ^ C_F ≤
            1 / (Real.log x) ^ A₂ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
            ← Real.rpow_natCast (Real.log x), ← Real.rpow_add hlogx_pos]
          apply Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le
          push_cast at hexp ⊢; linarith
        exact (mul_le_mul (mul_le_mul_of_nonneg_right h5_le (by positivity)) hlog_le (by positivity) (by positivity)).trans_eq
          (mul_one_div _ _)



theorem trilinear_conv_bdh
    (ε A B₀ : ℝ) (C_SW : ℝ → ℝ) (hε : 0 < ε) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C_bdh C_log : ℝ, 0 < C_bdh ∧ 0 < C_log ∧
      ∀ (x K L : ℝ), 16 ≤ x → x ^ ε ≤ K → x ^ ε ≤ L → K * L ≤ 2 * x →
        ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ K * L / (Real.log x) ^ C_log →
          ∀ (η lam : ℕ → ℂ),
            DivisorBounded B₀ η →
            DivisorBounded B₀ lam →
            SiegelWalfiszAt B₀ C_SW K η →
            ∑ q ∈ Finset.Icc 1 Q,
              (q.divisors.card : ℝ) *
                ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
                  ‖∑ n ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
                      convSeq K L η lam n * apWeightC (b : ℤ) q n‖ ^ 2 ≤
              C_bdh * (K * L) ^ 2 / (Real.log x) ^ A := by
  let B₁ : ℝ := 2 * B₀ + 1
  let kB : ℕ := ⌈B₀⌉₊
  let kB1 : ℕ := ⌈B₁⌉₊
  let E_triv : ℕ := 2 ^ (2 * kB1) + 2 ^ 2 + 4
  let A₂ : ℝ := 2 * A + (E_triv : ℝ) + 4
  let E_ls : ℕ := 2 ^ (2 * kB1 + 1) + 2 ^ (2 * kB1) + 20
  let C_F : ℝ := A₂ + (E_ls : ℝ) + 4
  let C_log : ℝ := C_F
  let A_sw : ℝ := 2 * C_F + A₂ / 2 + (2 ^ (2 * kB) : ℝ) + (2 ^ kB : ℝ) + 10
  have hAsw_gt1 : 1 < A_sw := by
    dsimp [A_sw, C_F, A₂]
    linarith [show (0 : ℝ) < (2 ^ (2 * kB) : ℝ) by positivity,
      show (0 : ℝ) < (2 ^ kB : ℝ) by positivity,
      show (0 : ℝ) ≤ (E_ls : ℝ) by positivity,
      show (0 : ℝ) ≤ (E_triv : ℝ) by positivity]
  let M_sw : ℝ := max 1 |C_SW A_sw|
  let C_small_const : ℝ := 64 * M_sw ^ 2 * (1 / ε) ^ (2 * A_sw) * (5 : ℝ) ^ (2 ^ (2 * kB) + 2 * 2 ^ kB + 4)
  let C_large_const : ℝ := 10000 * (5 : ℝ) ^ (2 ^ (2 * kB1 + 1) + 2 ^ (2 * kB1) + 24)
  let C_unw : ℝ := C_small_const + C_large_const
  let C_tr : ℝ := 1000 * (5 : ℝ) ^ (2 ^ (2 * kB1) + 2 ^ 2 + 8)
  let C_bdh : ℝ := max 1 (C_unw + C_tr)
  refine ⟨C_bdh, C_log, by positivity, by positivity, ?_⟩
  intro x K L hx hK hL hKLx Q hQ hQKL η lam hη hlam hsw
  have hx1 : 1 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQ_le_KL : (Q : ℝ) ≤ K * L :=
    hQKL.trans (div_le_self (by positivity) (Real.one_le_rpow hlogx_gt1.le (by positivity)))
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set α : ℕ → ℂ := convSeq K L η lam
  have hα_db : DivisorBounded B₁ α := convSeq_divisorBounded hK1 hL1 (by linarith) hη hlam
  let V (q : ℕ) : ℝ :=
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ‖∑ n ∈ I, α n * apWeightC (b : ℤ) q n‖ ^ 2
  have hV_nn : ∀ q, 0 ≤ V q := fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS1_bd : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) * V q) ≤
      C_tr * (K * L) ^ 2 * (Real.log x) ^ E_triv :=
    trilinear_conv_bdh_triv (by dsimp [B₁]; linarith) hx hKL1 hKLx hQ hQ_le_KL hα_db
  have hS2_bd : (∑ q ∈ Finset.Icc 1 Q, V q) ≤ C_unw * (K * L) ^ 2 / (Real.log x) ^ A₂ := by
    have hswap := bdh_conductor_swap_finset I Q α
    set F₀ : ℕ := max 2 ⌊(Real.log x) ^ C_F⌋₊
    have hF0_ge2 : 2 ≤ F₀ := le_max_left 2 _
    have hF0_le : (F₀ : ℝ) ≤ 2 * (Real.log x) ^ C_F := by
      have hpow1 : (1 : ℝ) ≤ (Real.log x) ^ C_F := Real.one_le_rpow hlogx_gt1.le (by positivity)
      by_cases h : 2 ≤ ⌊(Real.log x) ^ C_F⌋₊
      · have heq : F₀ = ⌊(Real.log x) ^ C_F⌋₊ := max_eq_right h
        rw [heq]; linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log x) ^ C_F)]
      · have heq : F₀ = 2 := max_eq_left (by omega : ⌊(Real.log x) ^ C_F⌋₊ ≤ 2)
        rw [heq]; norm_num; linarith
    have hF0_ge : (Real.log x) ^ C_F / 2 ≤ (F₀ : ℝ) := by
      by_cases h : 2 ≤ ⌊(Real.log x) ^ C_F⌋₊
      · have hlt := Nat.lt_floor_add_one ((Real.log x) ^ C_F)
        have h1 : (2 : ℝ) ≤ (⌊(Real.log x) ^ C_F⌋₊ : ℝ) := by exact_mod_cast h
        have hF : (⌊(Real.log x) ^ C_F⌋₊ : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast le_max_right 2 _
        linarith
      · have hlt : (Real.log x) ^ C_F < 2 := by
          have : ⌊(Real.log x) ^ C_F⌋₊ ≤ 1 := by omega
          have h1 := Nat.lt_floor_add_one ((Real.log x) ^ C_F)
          have h2 : (⌊(Real.log x) ^ C_F⌋₊ : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
        have h2 : (2 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast hF0_ge2
        linarith
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 Q) (fun f => f ≤ F₀)] at hswap
    have hsmall := trilinear_conv_bdh_small (A₂ := A₂) hε hB₀ hAsw_gt1 ((le_abs_self _).trans (le_max_right 1 _))
      (by positivity) hx hK hL hKLx hQ hQ_le_KL hF0_le
      (by dsimp [A_sw, kB]; push_cast; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈B₀⌉₊) by positivity]) hlam hsw
    have hlarge := trilinear_conv_bdh_large (A₂ := A₂) (by dsimp [B₁]; linarith) hx hKL1 hKLx hQ hQKL
      (by positivity) hF0_ge2 hF0_ge (by dsimp [C_log, C_F, E_ls, kB1, B₁]; push_cast; linarith) hα_db
    calc (∑ q ∈ Finset.Icc 1 Q, V q)
        ≤ C_small_const * (K * L) ^ 2 / (Real.log x) ^ A₂ + C_large_const * (K * L) ^ 2 / (Real.log x) ^ A₂ :=
          hswap.trans (add_le_add hsmall hlarge)
      _ = C_unw * (K * L) ^ 2 / (Real.log x) ^ A₂ := by dsimp [C_unw]; ring
  have hcs : (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * V q) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) * V q) * (∑ q ∈ Finset.Icc 1 Q, V q) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
      (fun q => (q.divisors.card : ℝ) * Real.sqrt (V q)) (fun q => Real.sqrt (V q))
    have hl : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) * Real.sqrt (V q)) * Real.sqrt (V q)) =
        ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * V q := by
      apply Finset.sum_congr rfl; intro q _; rw [mul_assoc, Real.mul_self_sqrt (hV_nn q)]
    have hr1 : (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) * Real.sqrt (V q)) ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) * V q := by
      apply Finset.sum_congr rfl; intro q _; rw [mul_pow, Real.sq_sqrt (hV_nn q)]
    have hr2 : (∑ q ∈ Finset.Icc 1 Q, (Real.sqrt (V q)) ^ 2) = ∑ q ∈ Finset.Icc 1 Q, V q := by
      apply Finset.sum_congr rfl; intro q _; exact Real.sq_sqrt (hV_nn q)
    rwa [hl, hr1, hr2] at h1
  have hsq : (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * V q) ^ 2 ≤
      (C_bdh * (K * L) ^ 2 / (Real.log x) ^ A) ^ 2 := by
    have hC_prod : C_tr * C_unw ≤ C_bdh ^ 2 := by
      have h1 : C_tr ≤ C_bdh := (le_add_of_nonneg_left (by positivity : 0 ≤ C_unw)).trans (le_max_right 1 _)
      have h2 : C_unw ≤ C_bdh := (le_add_of_nonneg_right (by positivity : 0 ≤ C_tr)).trans (le_max_right 1 _)
      rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hlog_sq : (Real.log x) ^ E_triv / (Real.log x) ^ A₂ ≤ 1 / ((Real.log x) ^ A) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.rpow_natCast (Real.log x) E_triv,
        ← Real.rpow_natCast ((Real.log x) ^ A) 2,
        ← Real.rpow_mul hlogx_pos.le, ← Real.rpow_add hlogx_pos]
      apply Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le
      dsimp [A₂]; linarith
    calc (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * V q) ^ 2
        ≤ (C_tr * (K * L) ^ 2 * (Real.log x) ^ E_triv) * (C_unw * (K * L) ^ 2 / (Real.log x) ^ A₂) :=
          hcs.trans (mul_le_mul hS1_bd hS2_bd (Finset.sum_nonneg fun _ _ => hV_nn _) (by positivity))
      _ = (C_tr * C_unw) * ((K * L) ^ 2) ^ 2 * ((Real.log x) ^ E_triv / (Real.log x) ^ A₂) := by ring
      _ ≤ C_bdh ^ 2 * ((K * L) ^ 2) ^ 2 * (1 / ((Real.log x) ^ A) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_prod (by positivity)) hlog_sq (by positivity) (by positivity)
      _ = (C_bdh * (K * L) ^ 2 / (Real.log x) ^ A) ^ 2 := by rw [div_pow, mul_pow]; ring
  nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 Q) (f := fun q => (q.divisors.card : ℝ) * V q)
    (fun q _ => mul_nonneg (Nat.cast_nonneg _) (hV_nn q)),
    show 0 ≤ C_bdh * (K * L) ^ 2 / (Real.log x) ^ A by positivity]




def tripleE1 (a : ℤ) (Q E M K L : ℝ) (H₁ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / ((q : ℝ) * ((q * e).totient : ℝ)) : ℝ) : ℂ) *
        (∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ => Nat.Coprime n₂ (q * e)),
            star (α n₂)) *
        (∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
            α n₁ *
              ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)))


def tripleE2 (a : ℤ) (Q E M K L Δ : ℝ) (H₂ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
              ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * star (α n₂) *
              ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))

end

end Conjectures.Goldbach.Maynard11over21
