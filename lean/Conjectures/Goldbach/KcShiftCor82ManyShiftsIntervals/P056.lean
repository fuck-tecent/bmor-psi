import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P012
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P036

/- Original component Conjectures.Goldbach.KcShiftLem43FewLargeFrequencies.
Source SHA256 f8425bb46889840fc7d39f6c1d71dee572e47198e0ed1a358c3b9614bfc39e18; Git blob 5fd405900f9d4a0476dafca55f9e6191c37a2f2d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

namespace KcLem43Bridge

private lemma fam_mul_char (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hfam : KcFew.fam k B θ₂ x lam Y g) :
    KcFew.fam k B θ₂ x lam Y (fun b => g b * χ (b : ZMod q)) := by
  refine ⟨hfam.1, hfam.2.1, hfam.2.2.1, hfam.2.2.2.1, hfam.2.2.2.2.1, ?_, ?_⟩
  · intro b
    rw [norm_mul]
    have h1 : ‖g b‖ ≤ 4 := hfam.2.2.2.2.2.1 b
    have h2 : ‖χ (b : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    calc ‖g b‖ * ‖χ (b : ZMod q)‖ ≤ 4 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 4 := mul_one 4
  · intro b hb
    dsimp only
    rw [hfam.2.2.2.2.2.2 b hb, zero_mul]

private lemma Bg_absorb_char (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    KcFew.Bg k θ₂ x lam N g q χ τ =
      KcFew.Bg k θ₂ x lam N (fun b => g b * χ (b : ZMod q)) 1 (1 : DirichletCharacter ℂ 1) τ := by
  unfold KcFew.Bg
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu : IsUnit (b : ZMod 1) := by
    rw [Subsingleton.elim (b : ZMod 1) 1]
    exact isUnit_one
  rw [MulChar.one_apply hu, mul_one]

private lemma meas_absorb_char (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) :
    KcFew.meas k θ₂ x lam N g q χ ρ₁ T₀ T =
      ∑ ψ : DirichletCharacter ℂ 1,
        KcFew.meas k θ₂ x lam N (fun b => g b * χ (b : ZMod q)) 1
          (ψ * (1 : DirichletCharacter ℂ 1)) ρ₁ T₀ T := by
  have huniq : ∀ ψ : DirichletCharacter ℂ 1, ψ = 1 := fun ψ => by
    ext a
    rw [Subsingleton.elim a 1, Units.val_one, map_one, map_one]
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ 1)
    (fun ψ _ hne => absurd (huniq ψ) hne)
    (fun h => absurd (Finset.mem_univ _) h), mul_one]
  unfold KcFew.meas
  exact congrArg (fun S : Set ℝ => MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ S))
    (Set.ext fun τ => by
      change (ρ₁ < ‖KcFew.Bg k θ₂ x lam N g q χ τ‖) ↔
        (ρ₁ < ‖KcFew.Bg k θ₂ x lam N (fun b => g b * χ (b : ZMod q)) 1 1 τ‖)
      rw [Bg_absorb_char])

private lemma core1_single (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 3 ≤ x)
    (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) (hfam : KcFew.fam k B θ₂ x lam Y g)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (n₀ : ℕ) (hn1 : (4 * Y) ^ n₀ ≤ x ^ 2) (hn2 : x ^ 2 < (4 * Y) ^ (n₀ + 1))
    (ρ₁ : ℝ) (hρ : 0 < ρ₁) (T₀ T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 4 * x ^ 2) :
    KcFew.meas k θ₂ x lam 1 g q χ ρ₁ T₀ T ≤
      320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k) := by
  rw [meas_absorb_char]
  have h1 := KcFew.core1 θ₂ B hθ hθ2 hB k hk x hx 1 one_ne_zero (by norm_num; linarith)
    lam Y (fun b => g b * χ (b : ZMod q)) (fam_mul_char k B θ₂ x lam Y g q χ hfam)
    1 le_rfl (1 : DirichletCharacter ℂ 1) n₀
    (by simpa using hn1) (by simpa using hn2) ρ₁ hρ T₀ T hT hT2
  exact h1

private lemma asym2 (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ) (_hk : 1 ≤ k)
    (A₂ : ℝ) (hA : 0 < A₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ Y : ℝ, (1 / 4) * (Real.log x) ^ B ≤ Y →
      Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) → ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ x ^ 2 →
        320 * Y * (2 ^ ((k : ℝ) + 6) * ((Real.log x) ^ (-A₂)) ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k) ≤
          x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
  set L₀ : ℝ := max ((3 * B + 3) ^ 2) (Real.exp (2 * ((k : ℝ) + 6) + 2))
  have hL₀81 : (81 : ℝ) ≤ L₀ := le_trans (by nlinarith) (le_max_left _ _)
  refine ⟨Real.exp L₀, by linarith [Real.add_one_le_exp L₀], ?_⟩
  intro x hx Y hY1 hY2 n₀ hn
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLL₀ : L₀ ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  generalize hLdef : Real.log x = L at *
  have hL81 : (3 * B + 3) ^ 2 ≤ L := le_trans (le_max_left _ _) hLL₀
  have hLexp : Real.exp (2 * ((k : ℝ) + 6) + 2) ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 2 * ((k : ℝ) + 6) + 2 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLexp
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogLpos : 0 < Real.log L := by linarith
  have hB0 : 0 < B := by linarith
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hLB : L ^ B ≤ 4 * Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hkey : (n₀ : ℝ) * (B * Real.log L) ≤ 2 * L := by
    have h1 : (L ^ B) ^ n₀ ≤ x ^ 2 := le_trans (pow_le_pow_left₀ hLBpos.le hLB n₀) hn
    have h2 : Real.log ((L ^ B) ^ n₀) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (pow_pos hLBpos n₀) h1
    rw [Real.log_pow, Real.log_pow, Real.log_rpow hL0, hLdef] at h2
    exact h2
  have hnlog : (n₀ : ℝ) * Real.log L ≤ 2 * L / B := by
    rw [le_div_iff₀ hB0]
    nlinarith
  have hnL : (n₀ : ℝ) ≤ L := by
    have h1 : (2 : ℝ) ≤ B * Real.log L := by nlinarith
    have h2 : (n₀ : ℝ) * 2 ≤ (n₀ : ℝ) * (B * Real.log L) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n₀)
    linarith
  have hfac : ((Nat.factorial n₀ : ℝ)) ^ k ≤ Real.exp ((k : ℝ) * ((n₀ : ℝ) * Real.log L)) := by
    have h1 : (Nat.factorial n₀ : ℝ) ≤ (n₀ : ℝ) ^ n₀ := by exact_mod_cast Nat.factorial_le_pow n₀
    have h2 : (n₀ : ℝ) ^ n₀ ≤ L ^ n₀ := pow_le_pow_left₀ (Nat.cast_nonneg n₀) hnL n₀
    have h3 : L ^ n₀ = Real.exp ((n₀ : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL0]
    have h4 : (Nat.factorial n₀ : ℝ) ≤ Real.exp ((n₀ : ℝ) * Real.log L) := by
      rw [← h3]; exact h1.trans h2
    calc ((Nat.factorial n₀ : ℝ)) ^ k ≤ (Real.exp ((n₀ : ℝ) * Real.log L)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h4 k
      _ = Real.exp ((k : ℝ) * ((n₀ : ℝ) * Real.log L)) := by rw [← Real.exp_nat_mul]
  have hbase0 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-A₂)) ^ (-2 : ℝ) := by positivity
  have hbase : (2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-A₂)) ^ (-2 : ℝ) ≤
      Real.exp ((1 / 2 + 2 * A₂) * Real.log L) := by
    have h1 := KcFew.two_rpow_le k L hL0 (by linarith)
    have h2 : (L ^ (-A₂)) ^ (-2 : ℝ) = Real.exp (2 * A₂ * Real.log L) := by
      rw [← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]
      congr 1; ring
    rw [h2]
    calc (2 : ℝ) ^ ((k : ℝ) + 6) * Real.exp (2 * A₂ * Real.log L)
        ≤ Real.exp (Real.log L / 2) * Real.exp (2 * A₂ * Real.log L) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((1 / 2 + 2 * A₂) * Real.log L) := by
          rw [← Real.exp_add]; congr 1; ring
  have hbasen : ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-A₂)) ^ (-2 : ℝ)) ^ n₀ ≤
      Real.exp ((1 / 2 + 2 * A₂) * ((n₀ : ℝ) * Real.log L)) := by
    calc ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-A₂)) ^ (-2 : ℝ)) ^ n₀
        ≤ (Real.exp ((1 / 2 + 2 * A₂) * Real.log L)) ^ n₀ := pow_le_pow_left₀ hbase0 hbase n₀
      _ = Real.exp ((1 / 2 + 2 * A₂) * ((n₀ : ℝ) * Real.log L)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h320 : 320 * Y ≤ Real.exp (6 + 3 * L ^ θ₂) := by
    rw [Real.exp_add]
    exact mul_le_mul KcFew.exp_six hY2 hY0.le (Real.exp_pos _).le
  have hsmall := KcFew.small_terms B θ₂ L hB hθ hθ2 hL81
  have hprod : 320 * Y * ((2 : ℝ) ^ ((k : ℝ) + 6) * (L ^ (-A₂)) ^ (-2 : ℝ)) ^ n₀ *
      ((Nat.factorial n₀ : ℝ) ^ k) ≤
      Real.exp (6 + 3 * L ^ θ₂) * Real.exp ((1 / 2 + 2 * A₂) * ((n₀ : ℝ) * Real.log L)) *
        Real.exp ((k : ℝ) * ((n₀ : ℝ) * Real.log L)) := by
    apply mul_le_mul _ hfac (by positivity) (by positivity)
    exact mul_le_mul h320 hbasen (by positivity) (Real.exp_pos _).le
  have hexp : Real.exp (6 + 3 * L ^ θ₂) * Real.exp ((1 / 2 + 2 * A₂) * ((n₀ : ℝ) * Real.log L)) *
        Real.exp ((k : ℝ) * ((n₀ : ℝ) * Real.log L)) ≤
      x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
    rw [Real.rpow_def_of_pos hx0, hLdef, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ 1 / 2 + 2 * A₂ + (k : ℝ) := by positivity
    have h1 : (1 / 2 + 2 * A₂ + (k : ℝ)) * ((n₀ : ℝ) * Real.log L) ≤
        (1 / 2 + 2 * A₂ + (k : ℝ)) * (2 * L / B) := mul_le_mul_of_nonneg_left hnlog hc
    have h2 : 6 + 3 * L ^ θ₂ ≤ L / B := by
      rw [le_div_iff₀ hB0]; linarith
    have h3 : L * ((4 * A₂ + 2 * (k : ℝ) + 3) / B) =
        (1 / 2 + 2 * A₂ + (k : ℝ)) * (2 * L / B) + 2 * (L / B) := by
      field_simp; ring
    have h4 : L / B ≤ 2 * (L / B) := by
      have : 0 ≤ L / B := by positivity
      linarith
    rw [h3]
    linarith
  exact hprod.trans hexp

theorem core : (let P := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) => (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs)); let inA := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P k θ₂ x lam N i)).card = 1); let V := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => ∏ i : Fin k, ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ); let Aset := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => @Finset.filter ℕ (inA k θ₂ x lam N) (Classical.decPred (inA k θ₂ x lam N)) (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))); let Bg := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) => (1 / (V k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset k θ₂ x lam N, g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ); let fam := fun (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) => B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧ (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧ Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧ (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0); let meas := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) => MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg k θ₂ x lam N g q χ τ‖}); ∀ (θ₂ B : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 2 ≤ B →
  ∃ C₃ : ℝ, 1 ≤ C₃ ∧ (∀ (T₀ T U : ℝ), 0 ≤ T → 1 ≤ U → ∀ c : ℕ → ℂ, ∫ τ in Set.Icc T₀ (T₀ + T), ‖∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ (T + C₃ * U) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
    ∀ k : ℕ, 1 ≤ k →
      (∀ x : ℝ, 3 ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ ρ₁ : ℝ, 0 < ρ₁ → ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas k θ₂ x lam 1 g q χ ρ₁ T₀ T ≤ 4 * (4 + C₃) * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k)) ∧
      (∀ A₂ : ℝ, 0 < A₂ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas k θ₂ x lam 1 g q χ ((Real.log x) ^ (-A₂)) T₀ T ≤ x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B))) := by
  intro P inA V Aset Bg fam meas θ₂ B hθ hθ2 hB
  obtain ⟨C₃, hC₃, hMVT⟩ := Conjectures.Goldbach.KcShiftLem42DirichletMeanValue
  let C₃' : ℝ := max C₃ 76
  refine ⟨C₃', le_trans hC₃ (le_max_left _ _), ?_, ?_⟩
  · intro T₀ T U hT hU c
    refine le_trans (hMVT T₀ T U hT hU c) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hle : C₃ ≤ C₃' := le_max_left _ _
    nlinarith
  · intro k hk
    refine ⟨?_, ?_⟩
    · intro x hx lam Y g hfam q _ χ n₀ hn1 hn2 ρ₁ hρ T₀ T hT hT2
      have h1 := core1_single θ₂ B hθ hθ2 hB k hk x hx lam Y g hfam q χ n₀ hn1 hn2 ρ₁ hρ T₀ T hT hT2
      refine le_trans h1 ?_
      have h320 : (320 : ℝ) ≤ 4 * (4 + C₃') := by
        have h76 : (76 : ℝ) ≤ C₃' := le_max_right _ _
        linarith
      have hY0 : 0 ≤ Y := by
        have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
        linarith [hfam.2.2.2.1, Real.rpow_pos_of_pos hL0 B]
      have hrest : 0 ≤ Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k) := by
        positivity
      calc 320 * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k)
          = 320 * (Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k)) := by ring
        _ ≤ (4 * (4 + C₃')) * (Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right h320 hrest
        _ = 4 * (4 + C₃') * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k) := by ring
    · intro A₂ hA₂
      obtain ⟨x₀, hx₀, hasym⟩ := asym2 θ₂ B hθ hθ2 hB k hk A₂ hA₂
      refine ⟨x₀, hx₀, ?_⟩
      intro x hx lam Y g hfam q _ χ n₀ hn1 hn2 T₀ T hT hT2
      have hx3 : (3 : ℝ) ≤ x := le_trans hx₀ hx
      have hL : 0 < Real.log x := Real.log_pos (by linarith)
      have hρ : 0 < (Real.log x) ^ (-A₂) := Real.rpow_pos_of_pos hL _
      have h1 := core1_single θ₂ B hθ hθ2 hB k hk x hx3 lam Y g hfam q χ n₀ hn1 hn2
        ((Real.log x) ^ (-A₂)) hρ T₀ T hT hT2
      exact le_trans h1 (hasym x hx Y hfam.2.2.2.1 hfam.2.2.2.2.1 n₀ hn1)

end KcLem43Bridge

theorem Conjectures.Goldbach.KcShiftLem43FewLargeFrequencies : (let P := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) => (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs)); let inA := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P k θ₂ x lam N i)).card = 1); let V := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => ∏ i : Fin k, ∑ ℓ ∈ P k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ); let Aset := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) => @Finset.filter ℕ (inA k θ₂ x lam N) (Classical.decPred (inA k θ₂ x lam N)) (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))); let Bg := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) => (1 / (V k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset k θ₂ x lam N, g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ); let fam := fun (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) => B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧ (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧ Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧ (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0); let meas := fun (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) => MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg k θ₂ x lam N g q χ τ‖}); ∀ (θ₂ B : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 2 ≤ B →
  ∃ C₃ : ℝ, 1 ≤ C₃ ∧ (∀ (T₀ T U : ℝ), 0 ≤ T → 1 ≤ U → ∀ c : ℕ → ℂ, ∫ τ in Set.Icc T₀ (T₀ + T), ‖∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ (T + C₃ * U) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2) ∧
    ∀ k : ℕ, 1 ≤ k →
      (∀ x : ℝ, 3 ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ ρ₁ : ℝ, 0 < ρ₁ → ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas k θ₂ x lam 1 g q χ ρ₁ T₀ T ≤ 4 * (4 + C₃) * Y * (2 ^ ((k : ℝ) + 6) * ρ₁ ^ (-2 : ℝ)) ^ n₀ * ((Nat.factorial n₀ : ℝ) ^ k)) ∧
      (∀ A₂ : ℝ, 0 < A₂ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, fam k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas k θ₂ x lam 1 g q χ ((Real.log x) ^ (-A₂)) T₀ T ≤ x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B))) := by
  exact KcLem43Bridge.core

end SourcePart001

