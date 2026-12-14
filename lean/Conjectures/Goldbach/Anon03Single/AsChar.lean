import Conjectures.Goldbach.Anon03Single.AsDefs

open Finset Filter ChowlaPoolTypeI
open scoped Classical
noncomputable section

namespace ASingle

theorem pool_coprime {ε B : ℝ} (he : 0 < ε) (hB : 0 < B) :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log H)^B →
      ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime q := by
  obtain ⟨L₀, _, hL⟩ := exp_rpow_beats_poly (C := 1+B) (α := B) (c := 1)
    (β := ε / 8) (by positivity) one_pos (by positivity)
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop L₀)] with H hH hHL
  intro q hq hq' j _ p hp
  obtain ⟨hI, hprime, _⟩ := mem_filter.mp hp
  have hlo := (Nat.floor_lt (Real.exp_nonneg _)).mp (mem_Ioc.mp hI).1
  have hsmall : (q : ℝ) < p := calc
    (q : ℝ) ≤ (Real.log H)^B := hq'
    _ ≤ (1+B) * (Real.log H)^B :=
      le_mul_of_one_le_left (by exact (Nat.cast_nonneg q).trans hq') (by linarith)
    _ ≤ Real.exp (1 * (Real.log H)^(ε/8)) := hL _ hHL
    _ ≤ Real.exp (poolBound ε H j) := by
      rw [one_mul]
      exact Real.exp_le_exp.mpr (poolBound_ge_lo he hH j)
    _ < p := hlo
  exact hprime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq (Nat.cast_lt.mp hsmall))

theorem Good.dilate {ε : ℝ} {H : ℕ} {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    (g : ℕ) (hc : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime g) :
    Good ε H (fun t => F (g*t)) σ := by
  refine ⟨by rw [mul_zero, hF.zero], fun t => hF.bd _, hF.weight, ?_⟩
  intro j hj p hp t ht
  rw [mul_left_comm g p, hF.mul j hj p hp _ ((hc j hj p hp).mul_right ht)]

/-- The character handles the unit condition after dividing by the common divisor.
The extra factor at the fixed residue has norm at most one. -/
private def apWeight {Q : ℕ} (d : ℕ) (a : ZMod Q) (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (n : ℕ) : ℂ :=
  if d ∣ n ∧ 0 < n then f n * (χ a⁻¹ * χ ((n / d : ℕ) : ZMod Q)) else 0

private theorem apWeight_good {ε : ℝ} {H d Q : ℕ}
    (hc : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime d)
    (a : ZMod Q) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hm : ∀ m n : ℕ, m.Coprime n → f (m*n) = f m * f n)
    (χ : DirichletCharacter ℂ Q) :
    Good ε H (apWeight d a f χ) (fun p => f p * χ (p : ZMod Q)) := by
  refine ⟨by simp [apWeight], ?_, ?_, ?_⟩
  · intro n
    unfold apWeight
    split
    · rw [norm_mul, norm_mul]
      refine (mul_le_of_le_one_left (by positivity) (hf n)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (χ.norm_le_one _)
    · simp
  · intro p
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (χ.norm_le_one _)
  · intro j hj p hp t ht
    have hpt : 0 < p := (mem_filter.mp hp).2.1.pos
    have hg : d ∣ p*t ∧ 0 < p*t ↔ d ∣ t ∧ 0 < t := by
      constructor
      · rintro ⟨hd, h⟩
        exact ⟨(hc j hj p hp).symm.dvd_of_dvd_mul_left hd, Nat.pos_of_mul_pos_left h⟩
      · rintro ⟨hd, h⟩
        exact ⟨dvd_mul_of_dvd_right hd p, mul_pos hpt h⟩
    unfold apWeight
    simp only [hg]
    split
    next h =>
      rw [Nat.mul_div_assoc _ h.1, Nat.cast_mul, map_mul, hm _ _ ht]
      ring
    · rw [mul_zero]

private theorem apWeight_sum {b q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (hdb : d ∣ b)
    (ha : (b / d).Coprime (q / d)) [NeZero (q / d)] (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    (∑ χ : DirichletCharacter ℂ (q / d),
      apWeight d ((b / d : ℕ) : ZMod (q / d)) f χ n) =
      if n % q = b % q then ((q / d).totient : ℂ) * f n else 0 := by
  by_cases hdn : d ∣ n
  · have he : ((b / d : ℕ) : ZMod (q / d)) = ((n / d : ℕ) : ZMod (q / d)) ↔
        n % q = b % q := by
      rw [ZMod.natCast_eq_natCast_iff, ← Nat.ModEq.mul_left_cancel_iff' hd.ne',
        Nat.mul_div_cancel' hdb, Nat.mul_div_cancel' hdn, Nat.mul_div_cancel' hdq]
      exact eq_comm
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr ha
    simp only [apWeight, hdn, hn, and_self, ↓reduceIte, ← Finset.mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, he]
    split <;> simp [mul_comm]
  · have hne : n % q ≠ b % q := fun h => hdn (((show n ≡ b [MOD q] from h).dvd_iff hdq).mpr hdb)
    simp [apWeight, hdn, hne]

theorem char_bound {ε : ℝ} {H q : ℕ} (hq : 1 ≤ q)
    (hc : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime q)
    (b : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hm : ∀ m n : ℕ, m.Coprime n → f (m*n) = f m * f n)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (W : ℕ → ℂ) (R : ℝ)
    (h : ∀ F σ : ℕ → ℂ, Good ε H F σ → ‖∑ n ∈ s, F n * W n‖ ≤ R) :
    ‖∑ n ∈ s.filter (fun n => n % q = b % q), f n * W n‖ ≤ R := by
  let d := b.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b hq
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hdb : d ∣ b := Nat.gcd_dvd_left _ _
  have hQ : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  let : NeZero (q / d) := ⟨hQ.ne'⟩
  let a := ((b / d : ℕ) : ZMod (q / d))
  have ha : (b / d).Coprime (q / d) := Nat.coprime_div_gcd_div_gcd hd
  have hg (χ : DirichletCharacter ℂ (q / d)) :=
    apWeight_good (ε := ε) (H := H) (d := d)
      (fun j hj p hp => (hc j hj p hp).of_dvd_right hdq) a f hf hm χ
  have he : ((q / d).totient : ℂ) * (∑ n ∈ s.filter (fun n => n % q = b % q), f n * W n) =
      ∑ χ : DirichletCharacter ℂ (q / d), ∑ n ∈ s, apWeight d a f χ n * W n := by
    rw [sum_filter, Finset.mul_sum, sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_mul, apWeight_sum hd hdq hdb ha f (hs n hn)]
    split <;> simp [mul_assoc]
  have hcard : Fintype.card (DirichletCharacter ℂ (q / d)) = (q / d).totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
  have hpos : (0 : ℝ) < (q / d).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← Complex.norm_natCast, ← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum fun χ _ => h _ _ (hg χ)).trans_eq (by simp [hcard])

end ASingle
