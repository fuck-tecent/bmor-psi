import Mathlib

namespace PostGrhGaussDualityPart1

private noncomputable def shiftedAddChar (q : ℕ) [NeZero q] (b : ℤ) : AddChar (ZMod q) ℂ :=
  (ZMod.stdAddChar (N := q)).mulShift (b : ZMod q)

private lemma shiftedAddChar_natCast (q : ℕ) [NeZero q] (b : ℤ) (n : ℕ) :
    shiftedAddChar q b (n : ZMod q) =
      Complex.exp (((2 * Real.pi * ((b : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  unfold shiftedAddChar
  rw [AddChar.mulShift_apply]
  have hcast : (b : ZMod q) * (n : ZMod q) = (((b * (n : ℤ)) : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma shiftedAddChar_ne_one {q : ℕ} [NeZero q] {b : ℤ} (hb : (b : ZMod q) ≠ 0) :
    shiftedAddChar q b ≠ 1 :=
  ZMod.isPrimitive_stdAddChar q hb

private lemma isPrimitive_shiftedAddChar {q : ℕ} [Fact q.Prime] {b : ℤ} (hb : (b : ZMod q) ≠ 0) :
    (shiftedAddChar q b).IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one (shiftedAddChar_ne_one hb)

private lemma norm_gaussSum_inv_one {q : ℕ} [Fact q.Prime] {b : ℤ} (hb : (b : ZMod q) ≠ 0) :
    ‖gaussSum (1 : DirichletCharacter ℂ q)⁻¹ (shiftedAddChar q b)‖ = 1 := by
  rw [inv_one, gaussSum_one_left (shiftedAddChar_ne_one hb)]
  simp

private lemma norm_gaussSum_inv_ne_one {q : ℕ} [Fact q.Prime] {b : ℤ} (hb : (b : ZMod q) ≠ 0)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖gaussSum χ⁻¹ (shiftedAddChar q b)‖ = Real.sqrt (q : ℝ) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim : (shiftedAddChar q b).IsPrimitive := isPrimitive_shiftedAddChar hb
  have hmul :
      gaussSum χ⁻¹ (shiftedAddChar q b) * star (gaussSum χ⁻¹ (shiftedAddChar q b)) = (q : ℂ) := by
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hχ' hprim, ZMod.card]
  have hsq : ‖gaussSum χ⁻¹ (shiftedAddChar q b)‖ ^ 2 = (q : ℝ) := by
    have h1 : ((‖gaussSum χ⁻¹ (shiftedAddChar q b)‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply, hmul]
    exact_mod_cast h1
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma shiftedAddChar_eq_sum_gaussSum
    {q : ℕ} [Fact q.Prime] (b : ℤ) {n : ℕ} (hn : (n : ZMod q) ≠ 0) :
    ((Nat.totient q : ℂ)⁻¹) *
      Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        gaussSum χ⁻¹ (shiftedAddChar q b) * χ (n : ZMod q)) =
      shiftedAddChar q b (n : ZMod q) := by
  classical
  have hsum :
      Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        gaussSum χ⁻¹ (shiftedAddChar q b) * χ (n : ZMod q)) =
      (Nat.totient q : ℂ) * shiftedAddChar q b (n : ZMod q) := by
    simp only [gaussSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r : ZMod q,
        Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
          χ⁻¹ r * shiftedAddChar q b r * χ (n : ZMod q)) =
        if r = (n : ZMod q) then (Nat.totient q : ℂ) * shiftedAddChar q b r else 0 := by
      intro r
      have hpull :
          Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
            χ⁻¹ r * shiftedAddChar q b r * χ (n : ZMod q)) =
          shiftedAddChar q b r *
            Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q => χ⁻¹ r * χ (n : ZMod q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        ring
      rw [hpull]
      by_cases hr : r = 0
      · subst hr
        have h0 : (0 : ZMod q) ≠ (n : ZMod q) := hn.symm
        simp [h0, MulChar.map_zero]
      · have hunit : IsUnit r := isUnit_iff_ne_zero.mpr hr
        have hinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ r = χ r⁻¹ :=
          fun χ => MulChar.inv_apply' χ r
        simp_rw [hinv]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q)]
        split_ifs <;> ring
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (n : ZMod q)]
    simp
  have htot : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Fact.out : q.Prime).pos).ne'
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ htot, one_mul]

private lemma bezout_split_primes {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hne : q₁ ≠ q₂) {a : ℤ} (hgcd : Int.gcd a (q₁ * q₂) = 1) :
    ∃ a₁ a₂ : ℤ,
      a = a₁ * (q₂ : ℤ) + a₂ * (q₁ : ℤ) ∧
      (a₁ : ZMod q₁) ≠ 0 ∧ (a₂ : ZMod q₂) ≠ 0 := by
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hbez : ((Nat.gcd q₁ q₂ : ℕ) : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ :=
    Nat.gcd_eq_gcd_ab q₁ q₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨a * Nat.gcdB q₁ q₂, a * Nat.gcdA q₁ q₂, ?_, ?_, ?_⟩
  · have h1 : a * ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) = a := by
      rw [← hbez, mul_one]
    linarith
  · intro h0
    have hdvd1 : (q₁ : ℤ) ∣ a * Nat.gcdB q₁ q₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hdvd_a : (q₁ : ℤ) ∣ a := by
      have h1 : a = (a * Nat.gcdB q₁ q₂) * (q₂ : ℤ) + (a * Nat.gcdA q₁ q₂) * (q₁ : ℤ) := by
        have h2 : a * ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) = a := by
          rw [← hbez, mul_one]
        linarith
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hdvd1 _) (dvd_mul_left _ _)
    have hdvd_nat : q₁ ∣ a.natAbs := Int.natCast_dvd.mp hdvd_a
    have hdvd_gcd : q₁ ∣ Int.gcd a (q₁ * q₂) :=
      Nat.dvd_gcd hdvd_nat (dvd_mul_right q₁ q₂)
    rw [hgcd] at hdvd_gcd
    exact hq₁.not_dvd_one hdvd_gcd
  · intro h0
    have hdvd2 : (q₂ : ℤ) ∣ a * Nat.gcdA q₁ q₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hdvd_a : (q₂ : ℤ) ∣ a := by
      have h1 : a = (a * Nat.gcdB q₁ q₂) * (q₂ : ℤ) + (a * Nat.gcdA q₁ q₂) * (q₁ : ℤ) := by
        have h2 : a * ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) = a := by
          rw [← hbez, mul_one]
        linarith
      rw [h1]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hdvd2 _)
    have hdvd_nat : q₂ ∣ a.natAbs := Int.natCast_dvd.mp hdvd_a
    have hdvd_gcd : q₂ ∣ Int.gcd a (q₁ * q₂) :=
      Nat.dvd_gcd hdvd_nat (dvd_mul_left q₂ q₁)
    rw [hgcd] at hdvd_gcd
    exact hq₂.not_dvd_one hdvd_gcd

theorem part1_gauss_duality :
    ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (x : ℕ) (a : ℤ) (f : ℕ → ℂ),
      Nat.Prime q₁ → Nat.Prime q₂ → 2 < q₁ → 2 < q₂ → q₁ ≠ q₂ → 1 ≤ x → Int.gcd a (q₁ * q₂) = 1 →
      let S_cop : ℂ := Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂))) (fun n => f n * Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I));
      let M_f : DirichletCharacter ℂ q₁ → DirichletCharacter ℂ q₂ → ℂ := fun χ₁ χ₂ => Finset.sum (Finset.Icc 1 x) (fun n => f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂));
      let C_f : DirichletCharacter ℂ q₂ → DirichletCharacter ℂ q₂ → ℂ := fun χ₂ χ₂' => Finset.sum (Finset.univ.filter (fun χ₁ : DirichletCharacter ℂ q₁ => χ₁ ≠ 1)) (fun χ₁ => M_f χ₁ χ₂ * star (M_f χ₁ χ₂'));
      let w₂ : DirichletCharacter ℂ q₂ → ℝ := fun χ₂ => if χ₂ = 1 then 1 else Real.sqrt (q₂ : ℝ);
      ‖S_cop‖ ≤ (1 / ((Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ))) * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => w₂ χ₂ * ‖M_f 1 χ₂‖) + Real.sqrt ((((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ) / (((Nat.totient q₁ : ℝ) ^ 2) * ((Nat.totient q₂ : ℝ) ^ 2))) * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ => w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖))) := by
  intro q₁ q₂ _ _ x a f hq₁ hq₂ h2₁ h2₂ hne hx hgcd S_cop M_f C_f w₂
  have : Fact q₁.Prime := ⟨hq₁⟩
  have : Fact q₂.Prime := ⟨hq₂⟩
  obtain ⟨a₁, a₂, ha_eq, ha₁_ne, ha₂_ne⟩ := bezout_split_primes hq₁ hq₂ hne hgcd
  let τ₁ : DirichletCharacter ℂ q₁ → ℂ := fun χ₁ => gaussSum χ₁⁻¹ (shiftedAddChar q₁ a₁)
  let τ₂ : DirichletCharacter ℂ q₂ → ℂ := fun χ₂ => gaussSum χ₂⁻¹ (shiftedAddChar q₂ a₂)
  let c : ℂ := (Nat.totient q₁ : ℂ)⁻¹ * (Nat.totient q₂ : ℂ)⁻¹
  let G : DirichletCharacter ℂ q₁ → ℂ :=
    fun χ₁ => Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * M_f χ₁ χ₂)
  let U₁ : Finset (DirichletCharacter ℂ q₁) :=
    Finset.univ.filter (fun χ₁ : DirichletCharacter ℂ q₁ => χ₁ ≠ 1)
  have hnorm_τ₁_one : ‖τ₁ 1‖ = 1 := norm_gaussSum_inv_one ha₁_ne
  have hnorm_τ₁_ne : ∀ χ₁ : DirichletCharacter ℂ q₁, χ₁ ≠ 1 → ‖τ₁ χ₁‖ = Real.sqrt (q₁ : ℝ) :=
    fun _ hχ => norm_gaussSum_inv_ne_one ha₁_ne hχ
  have hnorm_τ₂ : ∀ χ₂ : DirichletCharacter ℂ q₂, ‖τ₂ χ₂‖ = w₂ χ₂ := by
    intro χ₂
    dsimp only [w₂]
    split_ifs with hχ₂
    · subst hχ₂
      exact norm_gaussSum_inv_one ha₂_ne
    · exact norm_gaussSum_inv_ne_one ha₂_ne hχ₂
  have hexp_split : ∀ n : ℕ,
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        shiftedAddChar q₁ a₁ (n : ZMod q₁) * shiftedAddChar q₂ a₂ (n : ZMod q₂) := by
    intro n
    rw [shiftedAddChar_natCast, shiftedAddChar_natCast, ← Complex.exp_add]
    congr 1
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne_zero
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne_zero
    have ha_real : (a : ℝ) = (a₁ : ℝ) * (q₂ : ℝ) + (a₂ : ℝ) * (q₁ : ℝ) := by
      exact_mod_cast ha_eq
    have hfrac :
        (a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
        (a₁ : ℝ) * (n : ℝ) / (q₁ : ℝ) + (a₂ : ℝ) * (n : ℝ) / (q₂ : ℝ) := by
      rw [Nat.cast_mul, ha_real]
      field_simp [hq₁_ne, hq₂_ne]
    rw [hfrac]
    push_cast
    ring
  have hM_filter : ∀ (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
      M_f χ₁ χ₂ =
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂)))
          (fun n => f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂)) := by
    intro χ₁ χ₂
    dsimp only [M_f]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n _ hn_not => ?_)
    have hncop : ¬ Nat.Coprime n (q₁ * q₂) := by
      intro hcop
      exact hn_not (Finset.mem_filter.mpr ⟨‹_›, hcop⟩)
    rw [Nat.coprime_mul_iff_right] at hncop
    by_cases h1 : Nat.Coprime n q₁
    · have h2 : ¬ Nat.Coprime n q₂ := fun h2 => hncop ⟨h1, h2⟩
      have hdvd : q₂ ∣ n := by
        rw [Nat.coprime_comm, hq₂.coprime_iff_not_dvd, not_not] at h2
        exact h2
      have hz : (n : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff n q₂).mpr hdvd
      simp [hz, MulChar.map_zero]
    · have hdvd : q₁ ∣ n := by
        rw [Nat.coprime_comm, hq₁.coprime_iff_not_dvd, not_not] at h1
        exact h1
      have hz : (n : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff n q₁).mpr hdvd
      simp [hz, MulChar.map_zero]
  have hS_cop : S_cop = c * Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁) := by
    dsimp only [S_cop, G]
    have hrhs :
        c * Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
          τ₁ χ₁ * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * M_f χ₁ χ₂)) =
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂)))
          (fun n => f n *
            (((Nat.totient q₁ : ℂ)⁻¹ *
                Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * χ₁ (n : ZMod q₁))) *
              ((Nat.totient q₂ : ℂ)⁻¹ *
                Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * χ₂ (n : ZMod q₂))))) := by
      have hfactor : ∀ n : ℕ,
          f n *
            (((Nat.totient q₁ : ℂ)⁻¹ *
                Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * χ₁ (n : ZMod q₁))) *
              ((Nat.totient q₂ : ℂ)⁻¹ *
                Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * χ₂ (n : ZMod q₂)))) =
          Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
            Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              c * (τ₁ χ₁ * (τ₂ χ₂ * (f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂)))))) := by
        intro n
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
        dsimp only [c]
        ring
      calc c * Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
              τ₁ χ₁ * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * M_f χ₁ χ₂))
          = Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
              Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
                Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂))) (fun n =>
                  c * (τ₁ χ₁ * (τ₂ χ₂ * (f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂))))))) := by
            simp_rw [hM_filter, Finset.mul_sum]
        _ = Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
              Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂))) (fun n =>
                Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
                  c * (τ₁ χ₁ * (τ₂ χ₂ * (f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂))))))) := by
            refine Finset.sum_congr rfl (fun χ₁ _ => Finset.sum_comm)
        _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂))) (fun n =>
              Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ =>
                Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
                  c * (τ₁ χ₁ * (τ₂ χ₂ * (f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂))))))) :=
            Finset.sum_comm
        _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂)))
              (fun n => f n *
                (((Nat.totient q₁ : ℂ)⁻¹ *
                    Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * χ₁ (n : ZMod q₁))) *
                  ((Nat.totient q₂ : ℂ)⁻¹ *
                    Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => τ₂ χ₂ * χ₂ (n : ZMod q₂))))) := by
            refine Finset.sum_congr rfl (fun n _ => (hfactor n).symm)
    rw [hrhs]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hcop : Nat.Coprime n (q₁ * q₂) := (Finset.mem_filter.mp hn).2
    rw [Nat.coprime_mul_iff_right] at hcop
    have hn₁ : (n : ZMod q₁) ≠ 0 := by
      intro hz
      have hdvd : q₁ ∣ n := (ZMod.natCast_eq_zero_iff n q₁).mp hz
      have hndvd : ¬ q₁ ∣ n := hq₁.coprime_iff_not_dvd.mp hcop.1.symm
      exact hndvd hdvd
    have hn₂ : (n : ZMod q₂) ≠ 0 := by
      intro hz
      have hdvd : q₂ ∣ n := (ZMod.natCast_eq_zero_iff n q₂).mp hz
      have hndvd : ¬ q₂ ∣ n := hq₂.coprime_iff_not_dvd.mp hcop.2.symm
      exact hndvd hdvd
    rw [hexp_split n]
    rw [shiftedAddChar_eq_sum_gaussSum a₁ hn₁, shiftedAddChar_eq_sum_gaussSum a₂ hn₂]
  have hU₁_eq : U₁ = Finset.univ.erase (1 : DirichletCharacter ℂ q₁) := by
    ext χ
    simp [U₁]
  have hsplit :
      Finset.sum Finset.univ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁) =
      τ₁ 1 * G 1 + Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁) := by
    rw [hU₁_eq, Finset.add_sum_erase Finset.univ (fun χ₁ => τ₁ χ₁ * G χ₁) (Finset.mem_univ _)]
  have hnorm_c : ‖c‖ = 1 / ((Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ)) := by
    dsimp only [c]
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    ring
  have hterm1 :
      ‖c * (τ₁ 1 * G 1)‖ ≤
      (1 / ((Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ))) *
        Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => w₂ χ₂ * ‖M_f 1 χ₂‖) := by
    rw [norm_mul, hnorm_c, norm_mul, hnorm_τ₁_one, one_mul]
    have hG1 :
        ‖G 1‖ ≤ Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => w₂ χ₂ * ‖M_f 1 χ₂‖) := by
      calc ‖G 1‖
          ≤ Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => ‖τ₂ χ₂ * M_f 1 χ₂‖) :=
            norm_sum_le _ _
        _ = Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => w₂ χ₂ * ‖M_f 1 χ₂‖) := by
            refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
            rw [norm_mul, hnorm_τ₂ χ₂]
    exact mul_le_mul_of_nonneg_left hG1 (by positivity)
  have hterm2 :
      ‖c * Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ≤
      Real.sqrt ((((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ) /
        (((Nat.totient q₁ : ℝ) ^ 2) * ((Nat.totient q₂ : ℝ) ^ 2))) *
        Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
          Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ => w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖))) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_mul, mul_pow, hnorm_c]
    have hcs1 :
        ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ^ 2 ≤
        (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ ^ 2)) *
          (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖G χ₁‖ ^ 2)) := by
      have htri :
          ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ≤
          Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ * ‖G χ₁‖) := by
        calc ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖
            ≤ Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁ * G χ₁‖) :=
              norm_sum_le _ _
          _ = Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ * ‖G χ₁‖) := by
              refine Finset.sum_congr rfl (fun χ₁ _ => norm_mul _ _)
      have hsq_tri :
          ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ^ 2 ≤
          (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ * ‖G χ₁‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact le_trans hsq_tri (Finset.sum_mul_sq_le_sq_mul_sq U₁ (fun χ₁ => ‖τ₁ χ₁‖) (fun χ₁ => ‖G χ₁‖))
    have hsum_τ₁ :
        Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ ^ 2) =
        ((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ) := by
      have hcongr :
          Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ ^ 2) =
          Finset.sum U₁ (fun _ : DirichletCharacter ℂ q₁ => (q₁ : ℝ)) := by
        refine Finset.sum_congr rfl (fun χ₁ hχ₁ => ?_)
        have hne1 : χ₁ ≠ 1 := (Finset.mem_filter.mp hχ₁).2
        rw [hnorm_τ₁_ne χ₁ hne1, Real.sq_sqrt (Nat.cast_nonneg q₁)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_dir : Fintype.card (DirichletCharacter ℂ q₁) = Nat.totient q₁ := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₁
      have hU₁_card : U₁.card = Nat.totient q₁ - 1 := by
        rw [hU₁_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_dir]
      have htot_ge : 1 ≤ Nat.totient q₁ := Nat.succ_le_of_lt (Nat.totient_pos.mpr hq₁.pos)
      rw [hU₁_card, Nat.cast_sub htot_ge, Nat.cast_one]
    have hsum_G :
        Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖G χ₁‖ ^ 2) ≤
        Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
          Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
            w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖)) := by
      have hre :
          Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖G χ₁‖ ^ 2) =
          (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => G χ₁ * star (G χ₁))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hexpand :
          Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => G χ₁ * star (G χ₁)) =
          Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
            Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
              τ₂ χ₂ * star (τ₂ χ₂') * C_f χ₂ χ₂')) := by
        dsimp only [G, C_f]
        simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        trans Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
          Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
            Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ =>
              τ₂ χ₂ * M_f χ₁ χ₂ * (star (M_f χ₁ χ₂') * star (τ₂ χ₂')))))
        · refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
          refine Finset.sum_congr rfl (fun χ₂' _ => ?_)
          refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
          ring
      rw [hre, hexpand]
      calc (Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                τ₂ χ₂ * star (τ₂ χ₂') * C_f χ₂ χ₂'))).re
          ≤ ‖Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                τ₂ χ₂ * star (τ₂ χ₂') * C_f χ₂ χ₂'))‖ := Complex.re_le_norm _
        _ ≤ Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              ‖Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                τ₂ χ₂ * star (τ₂ χ₂') * C_f χ₂ χ₂')‖) := norm_sum_le _ _
        _ ≤ Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                ‖τ₂ χ₂ * star (τ₂ χ₂') * C_f χ₂ χ₂'‖)) := by
            refine Finset.sum_le_sum (fun χ₂ _ => norm_sum_le _ _)
        _ = Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
              Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖)) := by
            refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
            refine Finset.sum_congr rfl (fun χ₂' _ => ?_)
            rw [norm_mul, norm_mul, norm_star, hnorm_τ₂ χ₂, hnorm_τ₂ χ₂']
    have hnonneg_fac : 0 ≤ ((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ) := by
      rw [← hsum_τ₁]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hprod_le :
        ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ^ 2 ≤
        (((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ)) *
          Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
            Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
              w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖)) := by
      calc ‖Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => τ₁ χ₁ * G χ₁)‖ ^ 2
          ≤ (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖τ₁ χ₁‖ ^ 2)) *
              (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖G χ₁‖ ^ 2)) := hcs1
        _ = (((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ)) *
              (Finset.sum U₁ (fun χ₁ : DirichletCharacter ℂ q₁ => ‖G χ₁‖ ^ 2)) := by
            rw [hsum_τ₁]
        _ ≤ (((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ)) *
              Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ =>
                Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ =>
                  w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖)) :=
            mul_le_mul_of_nonneg_left hsum_G hnonneg_fac
    have hscaled :=
      mul_le_mul_of_nonneg_left hprod_le
        (sq_nonneg (1 / ((Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ))))
    refine le_trans hscaled (le_of_eq ?_)
    ring
  rw [hS_cop, hsplit, mul_add]
  exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)

end PostGrhGaussDualityPart1

namespace PostGrhGaussDualityPart2

private def pairSet (U : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => p.1 * p.2 ≤ U)

private def energySet (U : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U)).filter
    (fun t => t.1.1 * t.1.2 = t.2.1 * t.2.2)

private def factorMap (t : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let g := Nat.gcd t.1.1 t.2.1
  let u := t.1.1 / g
  let v := t.2.1 / g
  let h := t.1.2 / v
  ((g, u), (v, h))

private def reconMap (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((p.1.1 * p.1.2, p.2.1 * p.2.2), (p.1.1 * p.2.1, p.1.2 * p.2.2))

private lemma factorMap_spec {U : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ energySet U) :
    factorMap t ∈ pairSet U ×ˢ pairSet U ∧ reconMap (factorMap t) = t := by
  rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [energySet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
  rcases ht with ⟨⟨⟨⟨ha1, haU⟩, ⟨hb1, hbU⟩⟩, ⟨⟨hc1, hcU⟩, ⟨hd1, hdU⟩⟩⟩, habcd⟩
  set g := Nat.gcd a c with hg_def
  set u := a / g with hu_def
  set v := c / g with hv_def
  set h := b / v with hh_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c (by omega)
  have hgu : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hgv : g * v = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun hu0 => by rw [hu0, mul_zero] at hgu; omega)
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun hv0 => by rw [hv0, mul_zero] at hgv; omega)
  have hub_eq : u * b = v * d := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (u * b) = (g * u) * b := by ring
      _ = a * b := by rw [hgu]
      _ = c * d := habcd
      _ = (g * v) * d := by rw [hgv]
      _ = g * (v * d) := by ring
  have hvb : v ∣ b := by
    have hvdvd : v ∣ u * b := by
      rw [hub_eq]
      exact dvd_mul_right v d
    exact hcop.symm.dvd_of_dvd_mul_left hvdvd
  have hvh : v * h = b := Nat.mul_div_cancel' hvb
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (fun hh0 => by rw [hh0, mul_zero] at hvh; omega)
  have huh : u * h = d := by
    apply Nat.eq_of_mul_eq_mul_left hv_pos
    calc
      v * (u * h) = u * (v * h) := by ring
      _ = u * b := by rw [hvh]
      _ = v * d := hub_eq
  have hg_le : g ≤ U := by
    have h1 : g * 1 ≤ g * u := Nat.mul_le_mul_left g hu_pos
    omega
  have hu_le : u ≤ U := by
    have h1 : 1 * u ≤ g * u := Nat.mul_le_mul_right u hg_pos
    omega
  have hv_le : v ≤ U := by
    have h1 : v * 1 ≤ v * h := Nat.mul_le_mul_left v hh_pos
    omega
  have hh_le : h ≤ U := by
    have h1 : 1 * h ≤ v * h := Nat.mul_le_mul_right h hv_pos
    omega
  constructor
  · simp only [factorMap, pairSet, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨⟨hg_pos, hg_le⟩, ⟨hu_pos, hu_le⟩⟩, ?_⟩, ⟨⟨⟨hv_pos, hv_le⟩, ⟨hh_pos, hh_le⟩⟩, ?_⟩⟩
    · change g * u ≤ U
      omega
    · change v * h ≤ U
      omega
  · simp only [factorMap, reconMap]
    change ((g * u, v * h), (g * v, u * h)) = ((a, b), (c, d))
    rw [hgu, hvh, hgv, huh]

private lemma energySet_card_le (U : ℕ) : (energySet U).card ≤ (pairSet U).card ^ 2 := by
  have hcard : (energySet U).card ≤ (pairSet U ×ˢ pairSet U).card := by
    refine Finset.card_le_card_of_injOn factorMap (fun t ht => (factorMap_spec ht).1) ?_
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (factorMap_spec ht₁).2
    have h2 := (factorMap_spec ht₂).2
    rw [← h1, ← h2, heq]
  rw [Finset.card_product, ← sq] at hcard
  exact hcard

private lemma pairSet_card_le_sum (U : ℕ) :
    (pairSet U).card ≤ ∑ g ∈ Finset.Icc 1 U, U / g := by
  have h1 : (pairSet U).card =
      ∑ g ∈ Finset.Icc 1 U, ((Finset.Icc 1 U).filter (fun u => g * u ≤ U)).card := by
    rw [pairSet, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.card_filter]
  rw [h1]
  refine Finset.sum_le_sum (fun g hg => ?_)
  have hg_pos : 0 < g := by
    rw [Finset.mem_Icc] at hg
    omega
  have hsub : (Finset.Icc 1 U).filter (fun u => g * u ≤ U) ⊆ Finset.Icc 1 (U / g) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Finset.mem_Icc]
    refine ⟨hu.1.1, ?_⟩
    rw [Nat.le_div_iff_mul_le hg_pos, mul_comm]
    exact hu.2
  calc
    ((Finset.Icc 1 U).filter (fun u => g * u ≤ U)).card ≤ (Finset.Icc 1 (U / g)).card :=
      Finset.card_le_card hsub
    _ = U / g := by simp

private lemma pairSet_card_le_real (U : ℕ) :
    ((pairSet U).card : ℝ) ≤ (U : ℝ) * ∑ g ∈ Finset.Icc 1 U, (1 : ℝ) / (g : ℝ) := by
  calc
    ((pairSet U).card : ℝ) ≤ ((∑ g ∈ Finset.Icc 1 U, U / g : ℕ) : ℝ) := by
      exact_mod_cast pairSet_card_le_sum U
    _ = ∑ g ∈ Finset.Icc 1 U, ((U / g : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ g ∈ Finset.Icc 1 U, (U : ℝ) / (g : ℝ) := by
      refine Finset.sum_le_sum (fun g hg => ?_)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by
        rw [Finset.mem_Icc] at hg
        exact_mod_cast (by omega : 0 < g)
      rw [le_div_iff₀ hg_pos]
      exact_mod_cast Nat.div_mul_le_self U g
    _ = (U : ℝ) * ∑ g ∈ Finset.Icc 1 U, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      ring

private lemma harmonic_le_one_add_log (U : ℕ) (hU : 1 ≤ U) :
    ∑ u ∈ Finset.Icc 1 U, (1 : ℝ) / (u : ℝ) ≤ 1 + Real.log (U : ℝ) := by
  induction U, hU using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)] at hlog
      have hlhs : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

theorem part2_mult_energy :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ U : ℕ, 2 ≤ U →
      ((((Finset.Icc 1 U ×ˢ Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U)).filter (fun t => t.1.1 * t.1.2 = t.2.1 * t.2.2)).card : ℝ) ≤
        C_E * (U : ℝ) ^ 2 * (Real.log (U : ℝ)) ^ 3 := by
  refine ⟨18, by norm_num, fun U hU => ?_⟩
  have hcard : ((energySet U).card : ℝ) ≤ ((pairSet U).card : ℝ) ^ 2 := by
    exact_mod_cast energySet_card_le U
  have hP : ((pairSet U).card : ℝ) ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
    calc
      ((pairSet U).card : ℝ) ≤ (U : ℝ) * ∑ g ∈ Finset.Icc 1 U, (1 : ℝ) / (g : ℝ) :=
        pairSet_card_le_real U
      _ ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log U (by omega)) (by positivity)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (U : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hU)
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  have hL_nonneg : 0 ≤ Real.log (U : ℝ) := by linarith
  have h1L : 1 + Real.log (U : ℝ) ≤ 3 * Real.log (U : ℝ) := by linarith
  have h1L_sq : (1 + Real.log (U : ℝ)) ^ 2 ≤ 18 * (Real.log (U : ℝ)) ^ 3 := by
    have hsq : (1 + Real.log (U : ℝ)) ^ 2 ≤ (3 * Real.log (U : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1L 2
    have hcube : 9 * (Real.log (U : ℝ)) ^ 2 ≤ 18 * (Real.log (U : ℝ)) ^ 3 := by
      have hmul : 18 * (Real.log (U : ℝ)) ^ 2 * (1 / 2 : ℝ) ≤
          18 * (Real.log (U : ℝ)) ^ 2 * Real.log (U : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      linarith
    linarith
  have hP_sq : ((pairSet U).card : ℝ) ^ 2 ≤ ((U : ℝ) * (1 + Real.log (U : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hP 2
  change ((energySet U).card : ℝ) ≤ 18 * (U : ℝ) ^ 2 * (Real.log (U : ℝ)) ^ 3
  calc
    ((energySet U).card : ℝ) ≤ ((pairSet U).card : ℝ) ^ 2 := hcard
    _ ≤ ((U : ℝ) * (1 + Real.log (U : ℝ))) ^ 2 := hP_sq
    _ = (U : ℝ) ^ 2 * (1 + Real.log (U : ℝ)) ^ 2 := by ring
    _ ≤ (U : ℝ) ^ 2 * (18 * (Real.log (U : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_left h1L_sq (by positivity)
    _ = 18 * (U : ℝ) ^ 2 * (Real.log (U : ℝ)) ^ 3 := by ring

end PostGrhGaussDualityPart2

namespace PostGrhGaussDualityPart3

private lemma norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma op_norm_bilinear_le (s : Finset ℕ) (M : ℕ → ℕ → ℂ) (α₃ α₄ : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B)
    (hM : Finset.sum s (fun w => ‖Finset.sum s (fun u => M w u * α₄ u)‖ ^ 2) ≤
      B ^ 2 * Finset.sum s (fun u => ‖α₄ u‖ ^ 2)) :
    ‖Finset.sum s (fun w => α₃ w * Finset.sum s (fun u => M w u * α₄ u))‖ ≤
      B * Real.sqrt (Finset.sum s (fun w => ‖α₃ w‖ ^ 2)) *
        Real.sqrt (Finset.sum s (fun u => ‖α₄ u‖ ^ 2)) := by
  set A : ℝ := Finset.sum s (fun w => ‖α₃ w‖ ^ 2)
  set C : ℝ := Finset.sum s (fun u => ‖α₄ u‖ ^ 2)
  set L : ℝ := ‖Finset.sum s (fun w => α₃ w * Finset.sum s (fun u => M w u * α₄ u))‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := norm_nonneg _
  have hR : 0 ≤ B * Real.sqrt A * Real.sqrt C := by positivity
  have htri : L ≤ Finset.sum s (fun w => ‖α₃ w‖ * ‖Finset.sum s (fun u => M w u * α₄ u)‖) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    rw [norm_mul]
  have hcs :
      (Finset.sum s (fun w => ‖α₃ w‖ * ‖Finset.sum s (fun u => M w u * α₄ u)‖)) ^ 2 ≤
        A * Finset.sum s (fun w => ‖Finset.sum s (fun u => M w u * α₄ u)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun w => ‖α₃ w‖) (fun w => ‖Finset.sum s (fun u => M w u * α₄ u)‖)
  have hsq : L ^ 2 ≤ (B * Real.sqrt A * Real.sqrt C) ^ 2 := by
    have h1 : L ^ 2 ≤ (Finset.sum s (fun w => ‖α₃ w‖ * ‖Finset.sum s (fun u => M w u * α₄ u)‖)) ^ 2 :=
      pow_le_pow_left₀ hL htri 2
    have h2 : A * Finset.sum s (fun w => ‖Finset.sum s (fun u => M w u * α₄ u)‖ ^ 2) ≤ A * (B ^ 2 * C) :=
      mul_le_mul_of_nonneg_left hM hA
    have h3 : (B * Real.sqrt A * Real.sqrt C) ^ 2 = A * (B ^ 2 * C) := by
      calc
        (B * Real.sqrt A * Real.sqrt C) ^ 2 = B ^ 2 * (Real.sqrt A) ^ 2 * (Real.sqrt C) ^ 2 := by ring
        _ = B ^ 2 * A * C := by rw [Real.sq_sqrt hA, Real.sq_sqrt hC]
        _ = A * (B ^ 2 * C) := by ring
    linarith
  exact le_of_not_gt fun hlt => by nlinarith

private lemma schatten4_bound (s : Finset ℕ) (M : ℕ → ℕ → ℂ) (v : ℕ → ℂ) :
    (Finset.sum s (fun w => ‖Finset.sum s (fun u => M w u * v u)‖ ^ 2)) ^ 2 ≤
      (Finset.sum s (fun u₁ => Finset.sum s (fun u₂ =>
        ‖Finset.sum s (fun w => star (M w u₁) * M w u₂)‖ ^ 2))) *
      (Finset.sum s (fun u => ‖v u‖ ^ 2)) ^ 2 := by
  set S : ℝ := Finset.sum s (fun w => ‖Finset.sum s (fun u => M w u * v u)‖ ^ 2)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_eq :
      S = (Finset.sum s (fun u₁ => Finset.sum s (fun u₂ =>
        (star (v u₁) * v u₂) * Finset.sum s (fun w => star (M w u₁) * M w u₂)))).re := by
    have h1 : S = (Finset.sum s (fun w =>
        star (Finset.sum s (fun u => M w u * v u)) * Finset.sum s (fun u => M w u * v u))).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact norm_sq_eq_re_star_mul _
    rw [h1]
    congr 1
    simp_rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul]
    ring
  have hS_le :
      S ≤ Finset.sum (s ×ˢ s) (fun p =>
        ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖ * (‖v p.1‖ * ‖v p.2‖)) := by
    rw [hS_eq, Finset.sum_product]
    dsimp only
    refine le_trans (Complex.re_le_norm _) ?_
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun u₁ _ => ?_
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun u₂ _ => ?_
    rw [norm_mul, norm_mul, norm_star]
    ring_nf
    exact le_rfl
  have hsq :
      S ^ 2 ≤ (Finset.sum (s ×ˢ s) (fun p =>
        ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖ * (‖v p.1‖ * ‖v p.2‖))) ^ 2 :=
    pow_le_pow_left₀ hS_nonneg hS_le 2
  have hcs :
      (Finset.sum (s ×ˢ s) (fun p =>
        ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖ * (‖v p.1‖ * ‖v p.2‖))) ^ 2 ≤
      (Finset.sum (s ×ˢ s) (fun p => ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖ ^ 2)) *
      (Finset.sum (s ×ˢ s) (fun p => (‖v p.1‖ * ‖v p.2‖) ^ 2)) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
      (fun p => ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖)
      (fun p => ‖v p.1‖ * ‖v p.2‖)
  have hgram :
      Finset.sum (s ×ˢ s) (fun p => ‖Finset.sum s (fun w => star (M w p.1) * M w p.2)‖ ^ 2) =
      Finset.sum s (fun u₁ => Finset.sum s (fun u₂ =>
        ‖Finset.sum s (fun w => star (M w u₁) * M w u₂)‖ ^ 2)) := by
    rw [Finset.sum_product]
  have hv_sq :
      Finset.sum (s ×ˢ s) (fun p => (‖v p.1‖ * ‖v p.2‖) ^ 2) =
      (Finset.sum s (fun u => ‖v u‖ ^ 2)) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul]
    dsimp only
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    ring
  rw [hgram, hv_sq] at hcs
  exact le_trans hsq hcs

theorem part3_op_norm_schatten4 :
    ∀ (q U : ℕ) (a : ℤ) (α₁ α₂ α₃ α₄ : ℕ → ℂ) (B : ℝ), 2 ≤ q → 1 ≤ U → 0 ≤ B →
      let M : ℕ → ℕ → ℂ := fun w u => Finset.sum (Finset.Icc 1 U) (fun x => Finset.sum (Finset.Icc 1 U) (fun y => α₁ x * α₂ y * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((w * u * x * y : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)));
      (∀ v : ℕ → ℂ, Finset.sum (Finset.Icc 1 U) (fun w => ‖Finset.sum (Finset.Icc 1 U) (fun u => M w u * v u)‖ ^ 2) ≤ B ^ 2 * Finset.sum (Finset.Icc 1 U) (fun u => ‖v u‖ ^ 2)) →
      (‖Finset.sum (Finset.Icc 1 U) (fun x => Finset.sum (Finset.Icc 1 U) (fun y => Finset.sum (Finset.Icc 1 U) (fun w => Finset.sum (Finset.Icc 1 U) (fun u => α₁ x * α₂ y * α₃ w * α₄ u * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((x * y * w * u : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))))‖ ≤ B * Real.sqrt (Finset.sum (Finset.Icc 1 U) (fun w => ‖α₃ w‖ ^ 2)) * Real.sqrt (Finset.sum (Finset.Icc 1 U) (fun u => ‖α₄ u‖ ^ 2))) ∧
      (∀ v : ℕ → ℂ, (Finset.sum (Finset.Icc 1 U) (fun w => ‖Finset.sum (Finset.Icc 1 U) (fun u => M w u * v u)‖ ^ 2)) ^ 2 ≤ (Finset.sum (Finset.Icc 1 U) (fun u₁ => Finset.sum (Finset.Icc 1 U) (fun u₂ => ‖Finset.sum (Finset.Icc 1 U) (fun w => star (M w u₁) * M w u₂)‖ ^ 2))) * (Finset.sum (Finset.Icc 1 U) (fun u => ‖v u‖ ^ 2)) ^ 2) := by
  intro q U a α₁ α₂ α₃ α₄ B _hq _hU hB M hM
  constructor
  · have hsum :
        Finset.sum (Finset.Icc 1 U) (fun x => Finset.sum (Finset.Icc 1 U) (fun y => Finset.sum (Finset.Icc 1 U) (fun w => Finset.sum (Finset.Icc 1 U) (fun u => α₁ x * α₂ y * α₃ w * α₄ u * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((x * y * w * u : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))))) =
        Finset.sum (Finset.Icc 1 U) (fun w => α₃ w * Finset.sum (Finset.Icc 1 U) (fun u => M w u * α₄ u)) := by
      simp only [M, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext w
        arg 2; ext x
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext w
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hmul : x * y * w * u = w * u * x * y := by ring
      rw [hmul]
      ring
    rw [hsum]
    exact op_norm_bilinear_le (Finset.Icc 1 U) M α₃ α₄ B hB (hM α₄)
  · intro v
    exact schatten4_bound (Finset.Icc 1 U) M v

end PostGrhGaussDualityPart3

namespace PostGrhGaussDualityPart4

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma plancherel_dirichlet
    (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (f : ZMod q → ℂ) (hf0 : f 0 = 0) :
    Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
      ‖Finset.sum Finset.univ (fun a : ZMod q => f a * χ a)‖ ^ 2) =
      (q.totient : ℝ) * Finset.sum Finset.univ (fun a : ZMod q => ‖f a‖ ^ 2) := by
  have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        ((‖Finset.sum Finset.univ (fun a : ZMod q => f a * χ a)‖ ^ 2 : ℝ) : ℂ))
      = Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
          (Finset.sum Finset.univ (fun a : ZMod q => f a * χ a)) *
            star (Finset.sum Finset.univ (fun b : ZMod q => f b * χ b))) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        exact (complex_mul_star _).symm
    _ = Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
          Finset.sum Finset.univ (fun a : ZMod q =>
            Finset.sum Finset.univ (fun b : ZMod q =>
              f a * star (f b) * (χ b⁻¹ * χ a)))) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', MulChar.star_apply', MulChar.inv_apply']
        ring
    _ = Finset.sum Finset.univ (fun a : ZMod q =>
          Finset.sum Finset.univ (fun b : ZMod q =>
            f a * star (f b) *
              Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q => χ b⁻¹ * χ a))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = Finset.sum Finset.univ (fun a : ZMod q =>
          (q.totient : ℂ) * ((‖f a‖ ^ 2 : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = 0
        · subst ha
          simp [hf0]
        · have hinner :
              Finset.sum Finset.univ (fun b : ZMod q =>
                f a * star (f b) *
                  Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q => χ b⁻¹ * χ a)) =
              Finset.sum Finset.univ (fun b : ZMod q =>
                if b = a then (q.totient : ℂ) * (f a * star (f a)) else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : b = 0
            · subst hb
              have hba : (0 : ZMod q) ≠ a := Ne.symm ha
              simp [hf0, hba]
            · rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
                (isUnit_iff_ne_zero.mpr hb) a]
              by_cases hba : b = a
              · subst hba
                simp [mul_comm]
              · simp [hba]
          rw [hinner, Finset.sum_ite_eq' Finset.univ a]
          simp only [Finset.mem_univ, ite_true, complex_mul_star]
    _ = (q.totient : ℂ) * Finset.sum Finset.univ (fun a : ZMod q => ((‖f a‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]

private lemma autocorr_char_sum
    (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (h : ZMod q → ℂ) (hh0 : h 0 = 0)
    (χ : DirichletCharacter ℂ q) :
    Finset.sum Finset.univ (fun a : ZMod q =>
      (Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * a)))) * χ a) =
      ((‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ⁻¹ r)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← complex_mul_star, Finset.sum_mul]
  trans Finset.sum Finset.univ (fun r : ZMod q =>
    Finset.sum Finset.univ (fun a : ZMod q => h r * star (h (r * a)) * χ a))
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = 0
    · subst hr
      simp [hh0]
    · have hbij :
          Finset.sum Finset.univ (fun a : ZMod q => h r * star (h (r * a)) * χ a) =
          Finset.sum Finset.univ (fun s : ZMod q =>
            h r * star (h (r * (r⁻¹ * s))) * χ (r⁻¹ * s)) := by
        exact (Fintype.sum_equiv (Equiv.mulLeft₀ r hr).symm _ _ fun _ => rfl).symm
      rw [hbij, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_inv_cancel_left₀ hr, map_mul, ← MulChar.inv_apply' χ r, star_mul']
      have hχs : χ s = star (χ⁻¹ s) := by
        rw [← MulChar.star_apply', star_star]
      rw [hχs]
      ring

private lemma autocorr_l2_bound
    (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (C : ℝ) (h : ZMod q → ℂ)
    (hq : 2 < q) (hh0 : h 0 = 0)
    (hhL2 : Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2) ≤ C ^ 2 * (q : ℝ))
    (hH : ∀ χ : DirichletCharacter ℂ q,
      ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ≤ C ^ 2 * Real.sqrt (q : ℝ)) :
    Finset.sum Finset.univ (fun a : ZMod q =>
      ‖Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * a)))‖ ^ 2) ≤
      C ^ 6 * (q : ℝ) ^ 2 := by
  let g : ZMod q → ℂ := fun a => Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * a)))
  have hg0 : g 0 = 0 := by
    simp [g, hh0]
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h1 : (q.totient : ℝ) * Finset.sum Finset.univ (fun a : ZMod q => ‖g a‖ ^ 2) =
      Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 4) := by
    rw [← plancherel_dirichlet q g hg0]
    have hstep :
        Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
          ‖Finset.sum Finset.univ (fun a : ZMod q => g a * χ a)‖ ^ 2) =
        Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
          ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ⁻¹ r)‖ ^ 4) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [autocorr_char_sum q h hh0 χ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      ring
    rw [hstep]
    exact Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ q)) _ _ fun _ => rfl
  have h2 : Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 4) ≤
      (C ^ 4 * (q : ℝ)) * Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
        ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    have hsq : ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2 ≤ C ^ 4 * (q : ℝ) := by
      have hle := hH χ
      have hsq1 : ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2 ≤
          (C ^ 2 * Real.sqrt (q : ℝ)) ^ 2 := by
        nlinarith [norm_nonneg (Finset.sum Finset.univ (fun r : ZMod q => h r * χ r))]
      have hsq2 : (C ^ 2 * Real.sqrt (q : ℝ)) ^ 2 = C ^ 4 * (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
        ring
      linarith
    have hpow4 : ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 4 =
        ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2 *
          ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2 := by
      ring
    rw [hpow4]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h3 : (q.totient : ℝ) * Finset.sum Finset.univ (fun a : ZMod q => ‖g a‖ ^ 2) ≤
      (q.totient : ℝ) * (C ^ 6 * (q : ℝ) ^ 2) := by
    calc
      (q.totient : ℝ) * Finset.sum Finset.univ (fun a : ZMod q => ‖g a‖ ^ 2)
        = Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
            ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 4) := h1
      _ ≤ (C ^ 4 * (q : ℝ)) * Finset.sum Finset.univ (fun χ : DirichletCharacter ℂ q =>
            ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ^ 2) := h2
      _ = (C ^ 4 * (q : ℝ)) * ((q.totient : ℝ) *
            Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2)) := by
          rw [plancherel_dirichlet q h hh0]
      _ ≤ (C ^ 4 * (q : ℝ)) * ((q.totient : ℝ) * (C ^ 2 * (q : ℝ))) := by
          have hnonneg : 0 ≤ C ^ 4 * (q : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhL2 hphi_pos.le) hnonneg
      _ = (q.totient : ℝ) * (C ^ 6 * (q : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left h3 hphi_pos

theorem part4_mult_autocorr_l2 :
    ∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (U : ℕ) (C : ℝ) (h : ZMod q → ℂ),
      2 < q → 1 ≤ U → U ≤ q - 1 → 0 ≤ C → h 0 = 0 →
      Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2) ≤ C ^ 2 * (q : ℝ) →
      (∀ χ : DirichletCharacter ℂ q, ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ≤ C ^ 2 * Real.sqrt (q : ℝ)) →
      (U : ℝ) ^ 2 * Finset.sum (Finset.Icc 1 U) (fun u₁ => Finset.sum (Finset.Icc 1 U) (fun u₂ => ‖Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2)) ≤ (U : ℝ) ^ 3 * C ^ 6 * (q : ℝ) ^ 2 := by
  intro q _ _ U C h hq _ hUq _ hh0 hhL2 hH
  let g : ZMod q → ℂ := fun a => Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * a)))
  have hg_bound : Finset.sum Finset.univ (fun a : ZMod q => ‖g a‖ ^ 2) ≤ C ^ 6 * (q : ℝ) ^ 2 :=
    autocorr_l2_bound q C h hq hh0 hhL2 hH
  have hsum_bound :
      Finset.sum (Finset.Icc 1 U) (fun u₁ =>
        Finset.sum (Finset.Icc 1 U) (fun u₂ =>
          ‖Finset.sum Finset.univ (fun r : ZMod q =>
            h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2)) ≤
      (U : ℝ) * (C ^ 6 * (q : ℝ) ^ 2) := by
    have houter :
        Finset.sum (Finset.Icc 1 U) (fun u₁ =>
          Finset.sum (Finset.Icc 1 U) (fun u₂ =>
            ‖Finset.sum Finset.univ (fun r : ZMod q =>
              h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2)) ≤
        Finset.sum (Finset.Icc 1 U) (fun _ => C ^ 6 * (q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun u₁ hu₁ => ?_
      rw [Finset.mem_Icc] at hu₁
      have hu₁_ne : (u₁ : ZMod q) ≠ 0 := by
        intro hzero
        have hdvd : q ∣ u₁ := (ZMod.natCast_eq_zero_iff u₁ q).mp hzero
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
      let φ : ℕ → ZMod q := fun u₂ => (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹
      have hφ_inj : Set.InjOn φ (Finset.Icc 1 U : Set ℕ) := by
        intro u₂ hu₂ u₂' hu₂' heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hu₂ hu₂'
        have hinv : (u₂ : ZMod q)⁻¹ = (u₂' : ZMod q)⁻¹ := mul_left_cancel₀ hu₁_ne heq
        have hcast : (u₂ : ZMod q) = (u₂' : ZMod q) := inv_injective hinv
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact hval
      calc
        Finset.sum (Finset.Icc 1 U) (fun u₂ =>
            ‖Finset.sum Finset.univ (fun r : ZMod q =>
              h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2)
          = Finset.sum (Finset.Icc 1 U) (fun u₂ => ‖g (φ u₂)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun u₂ _ => ?_
            dsimp only [g, φ]
            congr 2
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_assoc]
        _ = Finset.sum ((Finset.Icc 1 U).image φ) (fun a => ‖g a‖ ^ 2) := by
            exact (Finset.sum_image (f := fun a => ‖g a‖ ^ 2) hφ_inj).symm
        _ ≤ Finset.sum Finset.univ (fun a : ZMod q => ‖g a‖ ^ 2) := by
            exact Finset.sum_le_univ_sum_of_nonneg (fun a => sq_nonneg _)
        _ ≤ C ^ 6 * (q : ℝ) ^ 2 := hg_bound
    calc
      Finset.sum (Finset.Icc 1 U) (fun u₁ =>
          Finset.sum (Finset.Icc 1 U) (fun u₂ =>
            ‖Finset.sum Finset.univ (fun r : ZMod q =>
              h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2))
        ≤ Finset.sum (Finset.Icc 1 U) (fun _ => C ^ 6 * (q : ℝ) ^ 2) := houter
      _ = ((Finset.Icc 1 U).card : ℝ) * (C ^ 6 * (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (U : ℝ) * (C ^ 6 * (q : ℝ) ^ 2) := by
          rw [Nat.card_Icc]
          simp
  calc
    (U : ℝ) ^ 2 * Finset.sum (Finset.Icc 1 U) (fun u₁ =>
        Finset.sum (Finset.Icc 1 U) (fun u₂ =>
          ‖Finset.sum Finset.univ (fun r : ZMod q =>
            h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2))
      ≤ (U : ℝ) ^ 2 * ((U : ℝ) * (C ^ 6 * (q : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hsum_bound (sq_nonneg _)
    _ = (U : ℝ) ^ 3 * C ^ 6 * (q : ℝ) ^ 2 := by ring

end PostGrhGaussDualityPart4

theorem Conjectures.Goldbach.PostgrhGaussDualityAndSchatten4Sing : (by
  classical
  exact (∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (x : ℕ) (a : ℤ) (f : ℕ → ℂ), Nat.Prime q₁ → Nat.Prime q₂ → 2 < q₁ → 2 < q₂ → q₁ ≠ q₂ → 1 ≤ x → Int.gcd a (q₁ * q₂) = 1 → let S_cop : ℂ := Finset.sum ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n (q₁ * q₂))) (fun n => f n * Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)); let M_f : DirichletCharacter ℂ q₁ → DirichletCharacter ℂ q₂ → ℂ := fun χ₁ χ₂ => Finset.sum (Finset.Icc 1 x) (fun n => f n * χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂)); let C_f : DirichletCharacter ℂ q₂ → DirichletCharacter ℂ q₂ → ℂ := fun χ₂ χ₂' => Finset.sum (Finset.univ.filter (fun χ₁ : DirichletCharacter ℂ q₁ => χ₁ ≠ 1)) (fun χ₁ => M_f χ₁ χ₂ * star (M_f χ₁ χ₂')); let w₂ : DirichletCharacter ℂ q₂ → ℝ := fun χ₂ => if χ₂ = 1 then 1 else Real.sqrt (q₂ : ℝ); ‖S_cop‖ ≤ (1 / ((Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ))) * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => w₂ χ₂ * ‖M_f 1 χ₂‖) + Real.sqrt ((((Nat.totient q₁ : ℝ) - 1) * (q₁ : ℝ) / (((Nat.totient q₁ : ℝ) ^ 2) * ((Nat.totient q₂ : ℝ) ^ 2))) * Finset.sum Finset.univ (fun χ₂ : DirichletCharacter ℂ q₂ => Finset.sum Finset.univ (fun χ₂' : DirichletCharacter ℂ q₂ => w₂ χ₂ * w₂ χ₂' * ‖C_f χ₂ χ₂'‖)))) ∧ (∃ C_E : ℝ, 0 < C_E ∧ ∀ U : ℕ, 2 ≤ U → ((((Finset.Icc 1 U ×ˢ Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U)).filter (fun t => t.1.1 * t.1.2 = t.2.1 * t.2.2)).card : ℝ) ≤ C_E * (U : ℝ) ^ 2 * (Real.log (U : ℝ)) ^ 3) ∧ (∀ (q U : ℕ) (a : ℤ) (α₁ α₂ α₃ α₄ : ℕ → ℂ) (B : ℝ), 2 ≤ q → 1 ≤ U → 0 ≤ B → let M : ℕ → ℕ → ℂ := fun w u => Finset.sum (Finset.Icc 1 U) (fun x => Finset.sum (Finset.Icc 1 U) (fun y => α₁ x * α₂ y * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((w * u * x * y : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))); (∀ v : ℕ → ℂ, Finset.sum (Finset.Icc 1 U) (fun w => ‖Finset.sum (Finset.Icc 1 U) (fun u => M w u * v u)‖ ^ 2) ≤ B ^ 2 * Finset.sum (Finset.Icc 1 U) (fun u => ‖v u‖ ^ 2)) → (‖Finset.sum (Finset.Icc 1 U) (fun x => Finset.sum (Finset.Icc 1 U) (fun y => Finset.sum (Finset.Icc 1 U) (fun w => Finset.sum (Finset.Icc 1 U) (fun u => α₁ x * α₂ y * α₃ w * α₄ u * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((x * y * w * u : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))))‖ ≤ B * Real.sqrt (Finset.sum (Finset.Icc 1 U) (fun w => ‖α₃ w‖ ^ 2)) * Real.sqrt (Finset.sum (Finset.Icc 1 U) (fun u => ‖α₄ u‖ ^ 2))) ∧ (∀ v : ℕ → ℂ, (Finset.sum (Finset.Icc 1 U) (fun w => ‖Finset.sum (Finset.Icc 1 U) (fun u => M w u * v u)‖ ^ 2)) ^ 2 ≤ (Finset.sum (Finset.Icc 1 U) (fun u₁ => Finset.sum (Finset.Icc 1 U) (fun u₂ => ‖Finset.sum (Finset.Icc 1 U) (fun w => star (M w u₁) * M w u₂)‖ ^ 2))) * (Finset.sum (Finset.Icc 1 U) (fun u => ‖v u‖ ^ 2)) ^ 2)) ∧ (∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (U : ℕ) (C : ℝ) (h : ZMod q → ℂ), 2 < q → 1 ≤ U → U ≤ q - 1 → 0 ≤ C → h 0 = 0 → Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2) ≤ C ^ 2 * (q : ℝ) → (∀ χ : DirichletCharacter ℂ q, ‖Finset.sum Finset.univ (fun r : ZMod q => h r * χ r)‖ ≤ C ^ 2 * Real.sqrt (q : ℝ)) → (U : ℝ) ^ 2 * Finset.sum (Finset.Icc 1 U) (fun u₁ => Finset.sum (Finset.Icc 1 U) (fun u₂ => ‖Finset.sum Finset.univ (fun r : ZMod q => h r * star (h (r * (u₁ : ZMod q) * (u₂ : ZMod q)⁻¹)))‖ ^ 2)) ≤ (U : ℝ) ^ 3 * C ^ 6 * (q : ℝ) ^ 2)) := by
  exact ⟨PostGrhGaussDualityPart1.part1_gauss_duality,
    PostGrhGaussDualityPart2.part2_mult_energy,
    PostGrhGaussDualityPart3.part3_op_norm_schatten4,
    PostGrhGaussDualityPart4.part4_mult_autocorr_l2⟩
