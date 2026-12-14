import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1FundSieve
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage1B

/-!
`Part1Type1`: Uniform-in-`a` smooth Type I dispersion bound for Part 1 Gap 1B.
Applies 1D Poisson summation in the smooth variable `k mod (d * r)` (using
`Part2DispStage1A.poisson_coprime_sum_bound` to cancel `h = 0` identically), then Stage-1
Cauchy–Schwarz over `(d, p)` + smoothing `1_{p ∈ P_set} ≤ dispPhi(p / P)` + 1D Kloosterman
Poisson in `p mod lcm(d * r₁, d * r₂)` + Weil bound on `m ≠ 0` and divisor bound on `m = 0`.
-/

namespace MaynardPascadi.Part1Type1

open Complex Finset Real
open scoped FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B

noncomputable section

/-! ### 1. Ramanujan, divisor-multiplicativity, and integer-congruence helpers -/

/-- Unit-scaling invariance of the zero-mode Kloosterman (Ramanujan) sum:
`kloostermanSum W 0 (u * B) = kloostermanSum W 0 B`. -/
theorem kloostermanSum_zero_mul_unit {W : ℕ} [NeZero W] (u : (ZMod W)ˣ) (B : ZMod W) :
    kloostermanSum W 0 ((u : ZMod W) * B) = kloostermanSum W 0 B := by
  unfold kloostermanSum
  refine Finset.sum_bij (fun x _ => x * u⁻¹) (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => mul_right_cancel h) (fun y _ => ⟨y * u, Finset.mem_univ _, by simp⟩) ?_
  intro x _
  simp only [zero_mul, zero_add, mul_inv_rev, inv_inv, Units.val_mul]
  congr 1; ring

/-- Unified Ramanujan divisor bound valid for BOTH `E = 0` and `E ≠ 0`:
`‖kloostermanSum W 0 (E : ZMod W)‖ ≤ ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0`. -/
theorem norm_kloostermanSum_zero_le_divisors {W : ℕ} [NeZero W] (E : ℤ) :
    ‖kloostermanSum W 0 (E : ZMod W)‖ ≤
      ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0 := by
  by_cases hE : E = 0
  · subst hE
    rw [Int.cast_zero, kloostermanSum_zero_zero]
    have hnorm : ‖(Nat.totient W : ℂ)‖ = (Nat.totient W : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hnorm]
    have hWmem : W ∈ W.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne W⟩
    have hphi : (Nat.totient W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
    have hsingle : (W : ℝ) ≤ ∑ e ∈ W.divisors, if (e : ℤ) ∣ (0 : ℤ) then (e : ℝ) else 0 := by
      have := Finset.single_le_sum (f := fun e : ℕ => if (e : ℤ) ∣ (0 : ℤ) then (e : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hWmem
      simpa using this
    exact hphi.trans hsingle
  · refine (norm_kloostermanSum_zero_le (q := W) hE).trans (le_of_eq ?_)
    have hfilt : E.natAbs.divisors.filter (fun e : ℕ => e ∣ W) =
        W.divisors.filter (fun e : ℕ => (e : ℤ) ∣ E) := by
      ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨heE, _⟩, heW⟩
        exact ⟨⟨heW, NeZero.ne W⟩, Int.natCast_dvd.mpr heE⟩
      · rintro ⟨⟨heW, _⟩, heE⟩
        exact ⟨⟨Int.natCast_dvd.mp heE, Int.natAbs_ne_zero.mpr hE⟩, heW⟩
    rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt]

/-- Multiplicativity of `∑_{e ∣ A * B, e ∣ E} e` for coprime positive `A, B`. -/
theorem sum_divisors_dvd_mul_coprime {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A.Coprime B) (E : ℤ) :
    (∑ e ∈ (A * B).divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) =
      (∑ e₁ ∈ A.divisors, if (e₁ : ℤ) ∣ E then (e₁ : ℝ) else 0) *
      (∑ e₂ ∈ B.divisors, if (e₂ : ℤ) ∣ E then (e₂ : ℝ) else 0) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2), (Nat.mul_pos hA hB).ne'⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
    have h1aA : p₁.1 ∣ A := Nat.dvd_of_mem_divisors h1a
    have h1bB : p₁.2 ∣ B := Nat.dvd_of_mem_divisors h1b
    have h2aA : p₂.1 ∣ A := Nat.dvd_of_mem_divisors h2a
    have h2bB : p₂.2 ∣ B := Nat.dvd_of_mem_divisors h2b
    have hg1 : Nat.gcd (p₁.1 * p₁.2) A = p₁.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 (hAB.coprime_dvd_right h1bB).symm, Nat.gcd_eq_left h1aA]
    have hg2 : Nat.gcd (p₂.1 * p₂.2) A = p₂.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 (hAB.coprime_dvd_right h2bB).symm, Nat.gcd_eq_left h2aA]
    have hf1 : p₁.1 = p₂.1 := by rw [← hg1, ← hg2, heq]
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1aA hA
    have hf2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hf1 ▸ heq)
    exact Prod.ext hf1 hf2
  · intro e he
    have heAB : e ∣ A * B := Nat.dvd_of_mem_divisors he
    have he1 : Nat.gcd e A ∣ A := Nat.gcd_dvd_right e A
    have he2 : Nat.gcd e B ∣ B := Nat.gcd_dvd_right e B
    refine ⟨(Nat.gcd e A, Nat.gcd e B),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he1, by omega⟩, Nat.mem_divisors.mpr ⟨he2, by omega⟩⟩, ?_⟩
    dsimp only
    have hcop_g : (Nat.gcd e A).Coprime (Nat.gcd e B) :=
      (hAB.coprime_dvd_left (Nat.gcd_dvd_right e A)).coprime_dvd_right (Nat.gcd_dvd_right e B)
    refine Nat.dvd_antisymm (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e A) (Nat.gcd_dvd_left e B)) ?_
    have h1 : e ∣ Nat.gcd e A * B := by
      have hmul : Nat.gcd e A * B = Nat.gcd (e * B) (A * B) := (Nat.gcd_mul_right e B A).symm
      rw [hmul]; exact Nat.dvd_gcd (dvd_mul_right e B) heAB
    have h2 : e ∣ Nat.gcd e A * Nat.gcd e B := by
      have hmul : Nat.gcd e A * Nat.gcd e B = Nat.gcd (Nat.gcd e A * e) (Nat.gcd e A * B) :=
        (Nat.gcd_mul_left (Nat.gcd e A) e B).symm
      rw [hmul]; exact Nat.dvd_gcd (dvd_mul_left e _) h1
    exact h2
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hcop : p.1.Coprime p.2 := (hAB.coprime_dvd_left (Nat.dvd_of_mem_divisors h1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors h2)
    have hiff : ((p.1 * p.2 : ℕ) : ℤ) ∣ E ↔ (p.1 : ℤ) ∣ E ∧ (p.2 : ℤ) ∣ E := by
      rw [Nat.cast_mul]
      exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun ⟨h1', h2'⟩ => (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h1' h2'⟩
    by_cases h1' : (p.1 : ℤ) ∣ E <;> by_cases h2' : (p.2 : ℤ) ∣ E
    · rw [ite_eq_left h1', ite_eq_left h2', ite_eq_left (hiff.mpr ⟨h1', h2'⟩), Nat.cast_mul]
    · rw [ite_eq_left h1', ite_eq_right h2', mul_zero, ite_eq_right (fun h => h2' (hiff.mp h).2)]
    · rw [ite_eq_right h1', zero_mul, ite_eq_right (fun h => h1' (hiff.mp h).1)]
    · rw [ite_eq_right h1', zero_mul, ite_eq_right (fun h => h1' (hiff.mp h).1)]

/-- Linear congruence count on `Icc (-H) H` when `IsCoprime u e`:
`#{h ∈ [-H, H] : e ∣ (c - u * h)} ≤ 2 H / e + 1`. -/
theorem card_int_Icc_linear_dvd_le {H e : ℕ} (hH : 1 ≤ H) (he : 1 ≤ e) (c u : ℤ)
    (hcop : IsCoprime u (e : ℤ)) :
    (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => (e : ℤ) ∣ c - u * h)).card : ℝ) ≤
      2 * (H : ℝ) / (e : ℝ) + 1 := by
  set S := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => (e : ℤ) ∣ c - u * h)
  by_cases hne : S.Nonempty
  · set h₀ := S.min' hne
    have hh₀S : h₀ ∈ S := Finset.min'_mem S hne
    have hh₀I : -(H : ℤ) ≤ h₀ ∧ h₀ ≤ (H : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₀S).1
    have hh₀d : (e : ℤ) ∣ c - u * h₀ := (Finset.mem_filter.mp hh₀S).2
    have hcard : S.card ≤ 2 * H / e + 1 := by
      let f : ℤ → ℕ := fun h => ((h - h₀) / (e : ℤ)).toNat
      have hmaps : ∀ h ∈ S, f h ∈ Finset.range (2 * H / e + 1) := by
        intro h hh
        rw [Finset.mem_range]
        have hhI : -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hle : h₀ ≤ h := Finset.min'_le S h hh
        have hdiff_le : h - h₀ ≤ (2 * H : ℕ) := by omega
        have hdiv_nn : 0 ≤ (h - h₀) / (e : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hdiv_le : (h - h₀) / (e : ℤ) ≤ ((2 * H / e : ℕ) : ℤ) := by
          have : (h - h₀) / (e : ℤ) ≤ (2 * H : ℤ) / (e : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
          exact_mod_cast this
        have : f h ≤ 2 * H / e := by
          dsimp only [f]; omega
        omega
      have hinj : Set.InjOn f (S : Set ℤ) := by
        intro h₁ hh₁ h₂ hh₂ heq
        have h1ge : h₀ ≤ h₁ := Finset.min'_le S h₁ hh₁
        have h2ge : h₀ ≤ h₂ := Finset.min'_le S h₂ hh₂
        have hd1 : (e : ℤ) ∣ u * (h₁ - h₀) := by
          have hsub : u * (h₁ - h₀) = (c - u * h₀) - (c - u * h₁) := by ring
          rw [hsub]; exact dvd_sub hh₀d (Finset.mem_filter.mp hh₁).2
        have hd2 : (e : ℤ) ∣ u * (h₂ - h₀) := by
          have hsub : u * (h₂ - h₀) = (c - u * h₀) - (c - u * h₂) := by ring
          rw [hsub]; exact dvd_sub hh₀d (Finset.mem_filter.mp hh₂).2
        have he1 : (e : ℤ) ∣ h₁ - h₀ := hcop.symm.dvd_of_dvd_mul_left hd1
        have he2 : (e : ℤ) ∣ h₂ - h₀ := hcop.symm.dvd_of_dvd_mul_left hd2
        have hq1_nn : 0 ≤ (h₁ - h₀) / (e : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hq2_nn : 0 ≤ (h₂ - h₀) / (e : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hq_eq : (h₁ - h₀) / (e : ℤ) = (h₂ - h₀) / (e : ℤ) := by
          dsimp only [f] at heq; omega
        have hm1 : (e : ℤ) * ((h₁ - h₀) / (e : ℤ)) = h₁ - h₀ := Int.mul_ediv_cancel' he1
        have hm2 : (e : ℤ) * ((h₂ - h₀) / (e : ℤ)) = h₂ - h₀ := Int.mul_ediv_cancel' he2
        have hdiff_eq : h₁ - h₀ = h₂ - h₀ := by rw [← hm1, hq_eq, hm2]
        omega
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (2 * H / e + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = 2 * H / e + 1 := Finset.card_range _
    have hdiv_le : ((2 * H / e : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr he)]
      have : 2 * H / e * e ≤ 2 * H := Nat.div_mul_le_self (2 * H) e
      exact_mod_cast this
    have hcast : (S.card : ℝ) ≤ ((2 * H / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith only [hcast, hdiv_le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Sum of `√(gcd(|m|, W))` over nonzero `m ∈ [-M, M]` is at most `2 * M * τ(W)`. -/
theorem sum_sqrt_gcd_Icc_le {M W : ℕ} (hM : 1 ≤ M) (hW : 1 ≤ W) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0), Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) ≤
      2 * (M : ℝ) * (W.divisors.card : ℝ) := by
  have hpt : ∀ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0),
      Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) ≤
        ∑ e ∈ W.divisors, if (e : ℤ) ∣ m then (e : ℝ) else 0 := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hg1 : 1 ≤ m.natAbs.gcd W := Nat.gcd_pos_of_pos_right _ hW
    have hsq : Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) ≤ (m.natAbs.gcd W : ℝ) := by
      have hgR : (1 : ℝ) ≤ (m.natAbs.gcd W : ℝ) := by exact_mod_cast hg1
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith only [hgR]) (by positivity)
    have hmem : m.natAbs.gcd W ∈ W.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩
    have hdvd : ((m.natAbs.gcd W : ℕ) : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hsing : (m.natAbs.gcd W : ℝ) ≤ ∑ e ∈ W.divisors, if (e : ℤ) ∣ m then (e : ℝ) else 0 := by
      have := Finset.single_le_sum (f := fun e : ℕ => if (e : ℤ) ∣ m then (e : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hmem
      simpa [hdvd] using this
    exact hsq.trans hsing
  calc ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0), Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ)
      ≤ ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0),
          ∑ e ∈ W.divisors, if (e : ℤ) ∣ m then (e : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ e ∈ W.divisors,
          (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => m ≠ 0 ∧ (e : ℤ) ∣ m)).card : ℝ) * (e : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _e ∈ W.divisors, (2 * (M : ℝ)) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        set S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => m ≠ 0 ∧ (e : ℤ) ∣ m)
        have hSsub : S ⊆ ((Finset.Icc 1 (M / e)).image (fun k : ℕ => ((e * k : ℕ) : ℤ))) ∪
            ((Finset.Icc 1 (M / e)).image (fun k : ℕ => -((e * k : ℕ) : ℤ))) := by
          intro m hm
          obtain ⟨hmI, hm0, hdvd⟩ := Finset.mem_filter.mp hm
          have hma_le : m.natAbs ≤ M := by
            have := Finset.mem_Icc.mp hmI; omega
          have he_na : e ∣ m.natAbs := Int.natCast_dvd.mp hdvd
          have hq1 : 1 ≤ m.natAbs / e := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) he_na) he1
          have hqM : m.natAbs / e ≤ M / e := Nat.div_le_div_right hma_le
          have hmul : e * (m.natAbs / e) = m.natAbs := Nat.mul_div_cancel' he_na
          rcases Int.natAbs_eq m with hpos | hneg
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨m.natAbs / e, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, by rw [hmul, ← hpos]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨m.natAbs / e, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, by rw [hmul, ← hneg]⟩)
        have hcard : S.card ≤ 2 * (M / e) := by
          calc S.card ≤ ((Finset.Icc 1 (M / e)).image (fun k : ℕ => ((e * k : ℕ) : ℤ))).card +
                  ((Finset.Icc 1 (M / e)).image (fun k : ℕ => -((e * k : ℕ) : ℤ))).card :=
                (Finset.card_le_card hSsub).trans (Finset.card_union_le _ _)
            _ ≤ (Finset.Icc 1 (M / e)).card + (Finset.Icc 1 (M / e)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * (M / e) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; omega
        have hprod : ((2 * (M / e) : ℕ) : ℝ) * (e : ℝ) ≤ 2 * (M : ℝ) := by
          have : 2 * (M / e) * e ≤ 2 * M := by
            have h1 := Nat.div_mul_le_self M e
            have h2 : 2 * (M / e) * e = 2 * ((M / e) * e) := by ring
            omega
          exact_mod_cast this
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg e)).trans hprod
    _ = 2 * (M : ℝ) * (W.divisors.card : ℝ) := by simp [mul_comm]

/-- Sum of `∑_{e ∣ s, e ∣ h} e / s` over `s ∈ Icc S (2 * S)` is at most `2 * τ(|h|)` for `h ≠ 0`. -/
theorem sum_divisors_dvd_div_self_le {S : ℕ} (hS : 1 ≤ S) {h : ℤ} (hh : h ≠ 0) :
    ∑ s ∈ Finset.Icc S (2 * S),
        (1 / (s : ℝ)) * (∑ e ∈ s.divisors, if (e : ℤ) ∣ h then (e : ℝ) else 0) ≤
      3 * (h.natAbs.divisors.card : ℝ) := by
  have hrewrite : ∀ s ∈ Finset.Icc S (2 * S),
      (1 / (s : ℝ)) * (∑ e ∈ s.divisors, if (e : ℤ) ∣ h then (e : ℝ) else 0) ≤
      (1 / (S : ℝ)) * (∑ e ∈ h.natAbs.divisors, if e ∣ s then (e : ℝ) else 0) := by
    intro s hs
    have hsS : (S : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hfilt : s.divisors.filter (fun e : ℕ => (e : ℤ) ∣ h) =
        h.natAbs.divisors.filter (fun e : ℕ => e ∣ s) := by
      ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
      have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
      constructor
      · rintro ⟨⟨hes, _⟩, heh⟩; exact ⟨⟨Int.natCast_dvd.mp heh, Int.natAbs_ne_zero.mpr hh⟩, hes⟩
      · rintro ⟨⟨heh, _⟩, hes⟩; exact ⟨⟨hes, hs0⟩, Int.natCast_dvd.mpr heh⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_filter]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hS) hsS)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  calc ∑ s ∈ Finset.Icc S (2 * S),
          (1 / (s : ℝ)) * (∑ e ∈ s.divisors, if (e : ℤ) ∣ h then (e : ℝ) else 0)
      ≤ ∑ s ∈ Finset.Icc S (2 * S),
          (1 / (S : ℝ)) * (∑ e ∈ h.natAbs.divisors, if e ∣ s then (e : ℝ) else 0) :=
        Finset.sum_le_sum hrewrite
    _ = (1 / (S : ℝ)) * ∑ e ∈ h.natAbs.divisors,
          (((Finset.Icc S (2 * S)).filter (fun s : ℕ => e ∣ s)).card : ℝ) * (e : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (S : ℝ)) * ∑ _e ∈ h.natAbs.divisors, (3 * (S : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have hsub : (Finset.Icc S (2 * S)).filter (fun s : ℕ => e ∣ s) ⊆
            (Finset.Icc 1 (2 * S / e)).image (fun q => e * q) := by
          intro s hs
          obtain ⟨hsI, ⟨q, rfl⟩⟩ := Finset.mem_filter.mp hs
          have hq1 : 1 ≤ q := by
            by_contra hlt; push Not at hlt
            have hq0 : q = 0 := by omega
            subst hq0; have := (Finset.mem_Icc.mp hsI).1; omega
          exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1,
            (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hsI).2)⟩, rfl⟩
        have hcard : ((Finset.Icc S (2 * S)).filter (fun s : ℕ => e ∣ s)).card ≤ 2 * S / e := by
          calc _ ≤ ((Finset.Icc 1 (2 * S / e)).image (fun q => e * q)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (2 * S / e)).card := Finset.card_image_le
            _ = 2 * S / e := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have hprod : ((2 * S / e : ℕ) : ℝ) * (e : ℝ) ≤ 3 * (S : ℝ) := by
          have : 2 * S / e * e ≤ 3 * S := (Nat.div_mul_le_self (2 * S) e).trans (by omega)
          exact_mod_cast this
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg e)).trans hprod
    _ = 3 * (h.natAbs.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
        field_simp [hSpos.ne']

/-! ### 2. Smooth Type I discrepancy definition and 1D Poisson in `k` -/

/-- Smooth Type I AP discrepancy for a single modulus `q = d * r`, shift `a`, multiplier `L`,
and prime set `P_set`. -/
def type1SmoothDisc (P_set : Finset ℕ) (L K_cap q : ℕ) (K : ℝ) (a : ℤ) : ℝ :=
  (∑ p ∈ P_set,
    ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => (q : ℤ) ∣ (((p * L * k : ℕ) : ℤ) - a)),
      dispPhi ((k : ℝ) / K)) -
  (1 / (Nat.totient q : ℝ)) *
    (∑ p ∈ P_set,
      ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => Nat.Coprime (p * L * k) q),
        dispPhi ((k : ℝ) / K))

/-- Phase of the `h`-th dual mode after 1D Poisson in `k mod q` for `p * L * k ≡ a (mod q)`. -/
def type1Phase (q L p : ℕ) (a h : ℤ) : ℂ :=
  if hcop : 1 ≤ q ∧ Nat.Coprime (p * L) q then
    letI : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hcop.1⟩
    ZMod.stdAddChar (((h : ZMod q) * (a : ZMod q)) * (↑(ZMod.unitOfCoprime (p * L) hcop.2)⁻¹ : ZMod q))
  else 0

/-- 1D Poisson + `h = 0` cancellation for `type1SmoothDisc`:
splits `type1SmoothDisc` into the truncated `1 ≤ |h| ≤ H` exponential sum plus `h = 0` coprime error
and `|h| > H` Fourier tail. -/
theorem type1SmoothDisc_poisson_decomp :
    ∃ C_cop C_tr : ℝ, 0 < C_cop ∧ 0 < C_tr ∧
      ∀ (P_set : Finset ℕ) (L K_cap H q : ℕ) (K : ℝ) (a : ℤ),
        1 ≤ L → 1 ≤ q → 1 ≤ H → 0 < K → ⌈3 * K⌉₊ ≤ K_cap →
        Nat.Coprime (Int.natAbs a) q →
        ‖(type1SmoothDisc P_set L K_cap q K a : ℂ) -
          ∑ p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) q),
            (((K / (q : ℝ)) : ℝ) : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / (q : ℝ)) * type1Phase q L p a h‖ ≤
        (P_set.card : ℝ) *
          (C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) +
            C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199) := by
  obtain ⟨C_cop, hC_cop, hcop_pois⟩ := poisson_coprime_sum_bound
  obtain ⟨C_tr, hC_tr, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS (by norm_num : 2 ≤ 200)
  refine ⟨C_cop, C_tr, hC_cop, hC_tr, ?_⟩
  intro P_set L K_cap H q K a hL hq hH hK hKcap ha
  letI : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  -- For each `p ∈ P_set` with `¬ Nat.Coprime (p * L) q`, both inner sums vanish
  have hvanish : ∀ p ∈ P_set, ¬ Nat.Coprime (p * L) q →
      (∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => (q : ℤ) ∣ (((p * L * k : ℕ) : ℤ) - a)),
        dispPhi ((k : ℝ) / K)) = 0 ∧
      (∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => Nat.Coprime (p * L * k) q),
        dispPhi ((k : ℝ) / K)) = 0 := by
    intro p _ hncop
    constructor
    · refine Finset.sum_eq_zero fun k hk => ?_
      exfalso
      have hd := (Finset.mem_filter.mp hk).2
      have hz := (int_dvd_sub_iff_zmod_eq q (p * L * k) a).mp hd
      have hu : IsUnit (((p * L : ℕ) : ZMod q) * (k : ZMod q)) := by
        rw [← Nat.cast_mul, hz]; exact isUnit_intCast_zmod_of_coprime ha.symm
      exact hncop ((ZMod.isUnit_iff_coprime (p * L) q).mp (isUnit_of_mul_isUnit_left hu))
    · refine Finset.sum_eq_zero fun k hk => ?_
      exfalso; exact hncop (Finset.mem_filter.mp hk).2.coprime_mul_right
  -- Express `type1SmoothDisc` as a sum over `P_set.filter (fun p => Nat.Coprime (p * L) q)`
  have hdisc_eq : (type1SmoothDisc P_set L K_cap q K a : ℂ) =
      ∑ p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) q),
        ((∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => (q : ℤ) ∣ (((p * L * k : ℕ) : ℤ) - a)),
            dispPhiS ((k : ℝ) / K)) -
          (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 K_cap, if Nat.Coprime k q then ((dispPhi ((k : ℝ) / K) : ℝ) : ℂ) else 0) := by
    unfold type1SmoothDisc
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_of_ne (p := fun p : ℕ => Nat.Coprime (p * L) q)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpcop : Nat.Coprime (p * L) q := (Finset.mem_filter.mp hp).2
      congr 1
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [dispPhiS_apply]
      · congr 1
        rw [Complex.ofReal_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun h => h.coprime_mul_left, fun h => hpcop.mul_left h⟩
    · intro p hp hne
      by_contra hncop
      obtain ⟨h1, h2⟩ := hvanish p hp hncop
      apply hne; rw [h1, h2]; simp
  rw [hdisc_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) q),
          ‖((∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => (q : ℤ) ∣ (((p * L * k : ℕ) : ℤ) - a)),
              dispPhiS ((k : ℝ) / K)) -
            (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.Icc 1 K_cap, if Nat.Coprime k q then ((dispPhi ((k : ℝ) / K) : ℝ) : ℂ) else 0) -
            (((K / (q : ℝ)) : ℝ) : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / (q : ℝ)) * type1Phase q L p a h‖
      ≤ ∑ _p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) q),
          (C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) +
            C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpcop : Nat.Coprime (p * L) q := (Finset.mem_filter.mp hp).2
        let bp : ℤ := (((a : ZMod q) * (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q)).val : ℤ)
        have hbp_zmod : (bp : ZMod q) = (a : ZMod q) * (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q) := by
          dsimp only [bp]; push_cast; exact ZMod.natCast_zmod_val _
        have hfilt_ap : (Finset.Icc 1 K_cap).filter (fun k : ℕ => (q : ℤ) ∣ (((p * L * k : ℕ) : ℤ) - a)) =
            (Finset.Icc 1 K_cap).filter (fun k : ℕ => (k : ℤ) ≡ bp [ZMOD q]) := by
          ext k; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          rw [int_dvd_sub_iff_zmod_eq, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, hbp_zmod, Nat.cast_mul]
          have hmul1 : ((p * L : ℕ) : ZMod q) * (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q) = 1 := by
            exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (p * L) hpcop)
          constructor
          · intro h
            calc (k : ZMod q) = (((p * L : ℕ) : ZMod q) * (k : ZMod q)) *
                    (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q) := by
                  rw [mul_comm ((p * L : ℕ) : ZMod q), mul_assoc, hmul1, mul_one]
              _ = (a : ZMod q) * (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q) := by rw [h]
          · intro h
            rw [h, mul_comm (a : ZMod q), ← mul_assoc, hmul1, one_mul]
        have hpois := poisson_Icc_modEq dispPhiS
          (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
          hK hq hKcap bp
        rw [hfilt_ap, hpois]
        have hphase : ∀ h : ℤ, crossCuspExp (((bp * h : ℤ) : ℝ) / (q : ℝ)) = type1Phase q L p a h := by
          intro h
          rw [← stdAddChar_intCast_eq_e q (bp * h)]
          unfold type1Phase
          rw [dite_eq_left ⟨hq, hpcop⟩]
          congr 1
          push_cast; rw [hbp_zmod]; ring
        have htsum_rew : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / (q : ℝ)) *
              crossCuspExp (((bp * h : ℤ) : ℝ) / (q : ℝ))) =
            ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h :=
          tsum_congr fun h => by rw [hphase h, mul_div_assoc]
        rw [htsum_rew]
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr (by omega)
        have h0_phase : type1Phase q L p a 0 = 1 := by
          unfold type1Phase; rw [dite_eq_left ⟨hq, hpcop⟩]; simp
        have hfin_split : (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h) =
            𝓕 (dispPhiS : ℝ → ℂ) 0 +
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / (q : ℝ)) * type1Phase q L p a h := by
          rw [← Finset.add_sum_erase _ _ h0_mem, Int.cast_zero, zero_mul, h0_phase, mul_one]
          refine congrArg (𝓕 (dispPhiS : ℝ → ℂ) 0 + ·) (Finset.sum_congr ?_ (fun h _ => by rw [mul_div_assoc]))
          ext h; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        -- Split total error into Fourier truncation + coprime main-term error
        have hsplit_err :
            ((((K / (q : ℝ)) : ℝ) : ℂ) *
                ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h -
              (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
                ∑ k ∈ Finset.Icc 1 K_cap, if Nat.Coprime k q then ((dispPhi ((k : ℝ) / K) : ℝ) : ℂ) else 0) -
            (((K / (q : ℝ)) : ℝ) : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / (q : ℝ)) * type1Phase q L p a h =
            ((((K / (q : ℝ)) : ℝ) : ℂ) *
              ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h) -
                (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h))) -
            (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
              ((∑ k ∈ Finset.Icc 1 K_cap, if Nat.Coprime k q then ((dispPhi ((k : ℝ) / K) : ℝ) : ℂ) else 0) -
                (((K * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
          rw [hfin_split]
          have hcoef : (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
              (((K * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (((K / (q : ℝ)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1; field_simp [hphi_pos.ne']
          linear_combination hcoef.symm * 𝓕 (dispPhiS : ℝ → ℂ) 0
        rw [hsplit_err]
        have herr1 : ‖(((K / (q : ℝ)) : ℝ) : ℂ) *
            ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h) -
              (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (K / (q : ℝ))) * type1Phase q L p a h))‖ ≤
            C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hK hqpos)]
          have hc1 : ∀ h : ℤ, ‖type1Phase q L p a h‖ ≤ 1 := fun h => by
            unfold type1Phase; rw [dite_eq_left ⟨hq, hpcop⟩]
            set z := ((h : ZMod q) * (a : ZMod q)) * (↑(ZMod.unitOfCoprime (p * L) hpcop)⁻¹ : ZMod q)
            have hz : z = ((z.val : ℤ) : ZMod q) := by simp
            rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
          have ht := htrunc (div_pos hK hqpos) zero_le_one hH (type1Phase q L p a) hc1
          calc (K / (q : ℝ)) * _ ≤ (K / (q : ℝ)) * (C_tr * 1 * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199 * (1 / (K / (q : ℝ)))) :=
                mul_le_mul_of_nonneg_left ht (div_pos hK hqpos).le
            _ = C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199 := by
                have hKq : K / (q : ℝ) ≠ 0 := (div_pos hK hqpos).ne'
                field_simp [hKq]
        have herr2 : ‖(((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
            ((∑ k ∈ Finset.Icc 1 K_cap, if Nat.Coprime k q then ((dispPhi ((k : ℝ) / K) : ℝ) : ℂ) else 0) -
              (((K * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)‖ ≤
            C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hphi_pos)]
          calc (1 / (Nat.totient q : ℝ)) * _ ≤ (1 / (Nat.totient q : ℝ)) * (C_cop * (q.divisors.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (hcop_pois hK hq hKcap) (by positivity)
            _ = C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) := by ring
        have htri := (norm_sub_le _ _).trans (by exact add_le_add herr1 herr2)
        linarith only [htri]
    _ = ((P_set.filter (fun p : ℕ => Nat.Coprime (p * L) q)).card : ℝ) *
          (C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) +
            C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P_set.card : ℝ) *
          (C_cop * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) +
            C_tr * ((K / (q : ℝ)) * (H : ℝ))⁻¹ ^ 199) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

/-! ### 3. Inner `p`-sum Kloosterman Poisson + Weil + `m = 0` bound -/

/-- Phase product identity for squarefree coprime `r₁ = g * s₁`, `r₂ = g * s₂`, coprime to `d`:
combines `type1Phase (d * r₁) L p a₁ h₁ * conj(type1Phase (d * r₂) L p a₂ h₂)` into a single
`ZMod W` additive character (`W = d * g * s₁ * s₂`). -/
theorem type1Phase_mul_conj_eq {d r₁ r₂ L p : ℕ} (hd : 1 ≤ d) (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂)
    (hsq1 : Squarefree r₁) (hsq2 : Squarefree r₂) (hdr1 : d.Coprime r₁) (hdr2 : d.Coprime r₂)
    (a₁ a₂ h₁ h₂ : ℤ) :
    let g := Nat.gcd r₁ r₂
    let s₁ := r₁ / g
    let s₂ := r₂ / g
    let W := d * g * s₁ * s₂
    ∀ (hLW : Nat.Coprime L W) (hpW : Nat.Coprime p W),
      letI : NeZero W := ⟨by
        have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr1
        have hs1 : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r₁ r₂)) hg
        have hs2 : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2 (Nat.gcd_dvd_right r₁ r₂)) hg
        positivity⟩
      type1Phase (d * r₁) L p a₁ h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p a₂ h₂) =
        ZMod.stdAddChar
          ((((h₁ * a₁ * (s₂ : ℤ) - h₂ * a₂ * (s₁ : ℤ) : ℤ) : ZMod W) *
              (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) *
            (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)) := by
  intro g s₁ s₂ W hLW hpW
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr1
  have hgs1 : g * s₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
  have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
  have hs1 : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r₁ r₂)) hg
  have hs2 : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2 (Nat.gcd_dvd_right r₁ r₂)) hg
  have hW1 : W = (d * r₁) * s₂ := by dsimp only [W]; rw [← hgs1]; ring
  have hW2 : W = (d * r₂) * s₁ := by dsimp only [W]; rw [← hgs2]; ring
  have hWpos : 1 ≤ W := by rw [hW1]; exact Nat.mul_pos (Nat.mul_pos hd hr1) hs2
  letI : NeZero W := ⟨by omega⟩
  letI : NeZero (d * r₁) := ⟨(Nat.mul_pos hd hr1).ne'⟩
  letI : NeZero (d * r₂) := ⟨(Nat.mul_pos hd hr2).ne'⟩
  have hcop1 : Nat.Coprime (p * L) (d * r₁) :=
    (hpW.mul_left hLW).coprime_dvd_right ⟨s₂, hW1⟩
  have hcop2 : Nat.Coprime (p * L) (d * r₂) :=
    (hpW.mul_left hLW).coprime_dvd_right ⟨s₁, hW2⟩
  -- Pick a common integer inverse `invPL` of `p * L` mod `W` (hence also mod `d * r₁` and `d * r₂`!)
  set invL : ℕ := (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W).val
  set invP : ℕ := (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W).val
  have hinvL_W : (invL : ZMod W) = (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W) := ZMod.natCast_zmod_val _
  have hinvP_W : (invP : ZMod W) = (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W) := ZMod.natCast_zmod_val _
  have hmulW : ((p * L : ℕ) : ZMod W) * ((invP * invL : ℕ) : ZMod W) = 1 := by
    rw [Nat.cast_mul, Nat.cast_mul, hinvP_W, hinvL_W]
    have h1 : (p : ZMod W) * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime p hpW)
    have h2 : (L : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime L hLW)
    calc (p : ZMod W) * (L : ZMod W) * ((↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W) *
            (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W))
        = ((p : ZMod W) * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)) *
          ((L : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hdvdW : (W : ℤ) ∣ (((p * L * (invP * invL) : ℕ) : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, Int.cast_natCast, Nat.cast_mul, hmulW, sub_self]
  have hinv_eq_q1 : (↑(ZMod.unitOfCoprime (p * L) hcop1)⁻¹ : ZMod (d * r₁)) = ((invP * invL : ℕ) : ZMod (d * r₁)) := by
    have hmul1 : ((p * L : ℕ) : ZMod (d * r₁)) * ((invP * invL : ℕ) : ZMod (d * r₁)) = 1 := by
      have hdiv1 : ((d * r₁ : ℕ) : ℤ) ∣ (W : ℤ) := Int.natCast_dvd_natCast.mpr ⟨s₂, hW1⟩
      have hd1 : ((d * r₁ : ℕ) : ℤ) ∣ (((p * L * (invP * invL) : ℕ) : ℤ) - 1) := hdiv1.trans hdvdW
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
      rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, Nat.cast_mul] at hz
      exact sub_eq_zero.mp hz
    have hu1 : ((p * L : ℕ) : ZMod (d * r₁)) * (↑(ZMod.unitOfCoprime (p * L) hcop1)⁻¹ : ZMod (d * r₁)) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (p * L) hcop1)
    calc (↑(ZMod.unitOfCoprime (p * L) hcop1)⁻¹ : ZMod (d * r₁))
        = (↑(ZMod.unitOfCoprime (p * L) hcop1)⁻¹ : ZMod (d * r₁)) *
            (((p * L : ℕ) : ZMod (d * r₁)) * ((invP * invL : ℕ) : ZMod (d * r₁))) := by rw [hmul1, mul_one]
      _ = (((p * L : ℕ) : ZMod (d * r₁)) * (↑(ZMod.unitOfCoprime (p * L) hcop1)⁻¹ : ZMod (d * r₁))) *
            ((invP * invL : ℕ) : ZMod (d * r₁)) := by ring
      _ = ((invP * invL : ℕ) : ZMod (d * r₁)) := by rw [hu1, one_mul]
  have hinv_eq_q2 : (↑(ZMod.unitOfCoprime (p * L) hcop2)⁻¹ : ZMod (d * r₂)) = ((invP * invL : ℕ) : ZMod (d * r₂)) := by
    have hmul2 : ((p * L : ℕ) : ZMod (d * r₂)) * ((invP * invL : ℕ) : ZMod (d * r₂)) = 1 := by
      have hdiv2 : ((d * r₂ : ℕ) : ℤ) ∣ (W : ℤ) := Int.natCast_dvd_natCast.mpr ⟨s₁, hW2⟩
      have hd2 : ((d * r₂ : ℕ) : ℤ) ∣ (((p * L * (invP * invL) : ℕ) : ℤ) - 1) := hdiv2.trans hdvdW
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
      rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, Nat.cast_mul] at hz
      exact sub_eq_zero.mp hz
    have hu2 : ((p * L : ℕ) : ZMod (d * r₂)) * (↑(ZMod.unitOfCoprime (p * L) hcop2)⁻¹ : ZMod (d * r₂)) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (p * L) hcop2)
    calc (↑(ZMod.unitOfCoprime (p * L) hcop2)⁻¹ : ZMod (d * r₂))
        = (↑(ZMod.unitOfCoprime (p * L) hcop2)⁻¹ : ZMod (d * r₂)) *
            (((p * L : ℕ) : ZMod (d * r₂)) * ((invP * invL : ℕ) : ZMod (d * r₂))) := by rw [hmul2, mul_one]
      _ = (((p * L : ℕ) : ZMod (d * r₂)) * (↑(ZMod.unitOfCoprime (p * L) hcop2)⁻¹ : ZMod (d * r₂))) *
            ((invP * invL : ℕ) : ZMod (d * r₂)) := by ring
      _ = ((invP * invL : ℕ) : ZMod (d * r₂)) := by rw [hu2, one_mul]
  unfold type1Phase
  rw [dite_eq_left ⟨Nat.mul_pos hd hr1, hcop1⟩, dite_eq_left ⟨Nat.mul_pos hd hr2, hcop2⟩, hinv_eq_q1, hinv_eq_q2]
  have h1 : (((h₁ : ZMod (d * r₁)) * (a₁ : ZMod (d * r₁))) * ((invP * invL : ℕ) : ZMod (d * r₁))) =
      ((h₁ * a₁ * ((invP * invL : ℕ) : ℤ) : ℤ) : ZMod (d * r₁)) := by push_cast; ring
  have h2 : (((h₂ : ZMod (d * r₂)) * (a₂ : ZMod (d * r₂))) * ((invP * invL : ℕ) : ZMod (d * r₂))) =
      ((h₂ * a₂ * ((invP * invL : ℕ) : ℤ) : ℤ) : ZMod (d * r₂)) := by push_cast; ring
  have h3 : ((((h₁ * a₁ * (s₂ : ℤ) - h₂ * a₂ * (s₁ : ℤ) : ℤ) : ZMod W) *
        (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) *
      (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)) =
      (((h₁ * a₁ * (s₂ : ℤ) - h₂ * a₂ * (s₁ : ℤ)) * ((invP * invL : ℕ) : ℤ) : ℤ) : ZMod W) := by
    rw [← hinvL_W, ← hinvP_W]; push_cast; ring
  rw [h1, h2, h3, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e,
    crossCuspExp_conj, ← crossCuspExp_add_eq]
  congr 1
  have hW1R : (W : ℝ) = (d : ℝ) * (r₁ : ℝ) * (s₂ : ℝ) := by
    have : W = d * r₁ * s₂ := hW1; exact_mod_cast this
  have hW2R : (W : ℝ) = (d : ℝ) * (r₂ : ℝ) * (s₁ : ℝ) := by
    have : W = d * r₂ * s₁ := hW2; exact_mod_cast this
  have hq1_pos : (0 : ℝ) < ((d * r₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hr1)
  have hq2_pos : (0 : ℝ) < ((d * r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hr2)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  have hrs_eq : (r₁ : ℝ) * (s₂ : ℝ) = (r₂ : ℝ) * (s₁ : ℝ) := by
    have hnat : r₁ * s₂ = r₂ * s₁ := by
      calc r₁ * s₂ = (g * s₁) * s₂ := by rw [hgs1]
        _ = (g * s₂) * s₁ := by ring
        _ = r₂ * s₁ := by rw [hgs2]
    exact_mod_cast hnat
  push_cast
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hr1_ne : (r₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr1).ne'
  have hr2_ne : (r₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr2).ne'
  field_simp [hd_ne, hr1_ne, hr2_ne, hW_pos.ne']
  rw [hW1R]
  linear_combination -(h₂ : ℝ) * (a₂ : ℝ) * (invP : ℝ) * (invL : ℝ) * (d : ℝ) * (r₁ : ℝ) * hrs_eq

/-- Inner smoothed `p`-sum bound for a single tuple `(d, r₁, r₂, h₁, h₂)`:
bounds `‖∑_{p ∈ Icc 1 P_cap, (p, W) = 1} dispPhi(p/P) * phase‖` into `m = 0` Ramanujan divisor sum
+ `m ≠ 0` Weil bound + Fourier truncation tail! -/
theorem inner_p_sum_bound :
    ∃ C_p0 C_pW C_ptr : ℝ, 0 < C_p0 ∧ 0 < C_pW ∧ 0 < C_ptr ∧
      ∀ (P T_trunc : ℝ) (P_cap W L : ℕ) (E : ℤ)
        (_hP : 1 ≤ P) (_hT : 1 ≤ T_trunc) (_hPcap : ⌈3 * P⌉₊ ≤ P_cap)
        (hW : 1 ≤ W) (_hPW : P ≤ 2 * (W : ℝ)) (hLW : Nat.Coprime L W),
        letI : NeZero W := ⟨Nat.pos_iff_ne_zero.mp hW⟩
        ‖∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W),
            ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
              (if hpW : Nat.Coprime p W then
                ZMod.stdAddChar
                  ((((E : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) *
                    (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)))
              else 0)‖ ≤
          C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
          C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
          C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨Ctr, hCtr, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS (by norm_num : 2 ≤ 200)
  refine ⟨C0, 12 * C0, Ctr, hC0, by positivity, hCtr, ?_⟩
  intro P T_trunc P_cap W L E hP hT hPcap hW hPW hLW
  letI : NeZero W := ⟨by omega⟩
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hPpos : (0 : ℝ) < P := by linarith only [hP]
  set B : ZMod W := (E : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)
  -- Group `p ∈ Icc 1 P_cap` with `(p, W) = 1` by residue class `x : (ZMod W)ˣ`
  have hLHS :
      (∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W),
          ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
            (if hpW : Nat.Coprime p W then
              ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W))
            else 0)) =
      ∑ x : (ZMod W)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod W)) *
        ∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => (p : ZMod W) = ((1 : ℕ) : ZMod W) * (x : ZMod W)),
          dispPhiS ((p : ℝ) / P) := by
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W))
      (t := (Finset.univ : Finset (ZMod W)ˣ))
      (g := fun p : ℕ => if hp : Nat.Coprime p W then ZMod.unitOfCoprime p hp else 1)
      (f := fun p : ℕ => ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
        (if hpW : Nat.Coprime p W then ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)) else 0))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext p; simp only [Finset.mem_filter, Nat.cast_one, one_mul]
      constructor
      · rintro ⟨hpI, hpx⟩
        have hpcop : Nat.Coprime p W := (ZMod.isUnit_iff_coprime p W).mp (hpx ▸ x.isUnit)
        refine ⟨⟨hpI, hpcop⟩, ?_⟩
        rw [dif_pos hpcop]; ext; simpa [ZMod.unitOfCoprime] using hpx
      · rintro ⟨⟨hpI, hpcop⟩, hgx⟩
        rw [dif_pos hpcop] at hgx
        exact ⟨hpI, by rw [← hgx]; simp [ZMod.unitOfCoprime]⟩
    · intro p hp
      have hpcop : Nat.Coprime p W := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hgx : (if hp : Nat.Coprime p W then ZMod.unitOfCoprime p hp else 1) = x :=
        (Finset.mem_filter.mp hp).2
      rw [dite_eq_left hpcop] at hgx
      rw [dite_eq_left hpcop, hgx, dispPhiS_apply, mul_comm]
  rw [hLHS, poisson_kloosterman_shifted dispPhiS
    (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
    hPpos hW hPcap 1 B]
  simp only [Nat.cast_one, one_mul]
  -- Choose local frequency cutoff `M_w := ⌈((W : ℝ) / P) * T_trunc⌉₊ + 1`
  set M_w : ℕ := ⌈((W : ℝ) / P) * T_trunc⌉₊ + 1
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; omega
  have hα : 0 < P / (W : ℝ) := div_pos hPpos hWpos
  have hαMw_ge : T_trunc ≤ (P / (W : ℝ)) * (M_w : ℝ) := by
    have hceil : ((W : ℝ) / P) * T_trunc ≤ (M_w : ℝ) := by
      dsimp only [M_w]; push_cast; linarith only [Nat.le_ceil (((W : ℝ) / P) * T_trunc)]
    calc T_trunc = (P / (W : ℝ)) * (((W : ℝ) / P) * T_trunc) := by field_simp [hPpos.ne', hWpos.ne']
      _ ≤ (P / (W : ℝ)) * (M_w : ℝ) := mul_le_mul_of_nonneg_left hceil hα.le
  have hαMw_le : (P / (W : ℝ)) * (M_w : ℝ) ≤ 6 * T_trunc := by
    have hceil : (M_w : ℝ) ≤ ((W : ℝ) / P) * T_trunc + 2 := by
      dsimp only [M_w]; push_cast
      linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((W : ℝ) / P) * T_trunc)]
    have hPW2 : P / (W : ℝ) ≤ 2 := (div_le_iff₀ hWpos).mpr hPW
    calc (P / (W : ℝ)) * (M_w : ℝ) ≤ (P / (W : ℝ)) * (((W : ℝ) / P) * T_trunc + 2) :=
          mul_le_mul_of_nonneg_left hceil hα.le
      _ = T_trunc + 2 * (P / (W : ℝ)) := by field_simp [hPpos.ne', hWpos.ne']
      _ ≤ T_trunc + 4 := by linarith only [hPW2]
      _ ≤ 6 * T_trunc := by linarith only [hT]
  -- Split `tsum` into `m = 0`, `1 ≤ |m| ≤ M_w`, and tail `|m| > M_w`
  have htsum_eq : (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) =
      𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
      (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) +
      ((∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
        (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B)) := by
    have hrew : (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) =
        ∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B :=
      tsum_congr fun m => by rw [mul_div_assoc]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ) := Finset.mem_Icc.mpr (by omega)
    have hfin : (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) =
        𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
        ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B := by
      rw [← Finset.add_sum_erase _ _ h0mem, Int.cast_zero, zero_mul, Int.cast_zero]
      refine congrArg (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B + ·)
        (Finset.sum_congr ?_ (fun m _ => by rw [mul_div_assoc]))
      ext m; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    rw [hrew, hfin]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, htsum_eq]
  have hF0 : ∀ t : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) t‖ ≤ C0 := fun t => by
    simpa using hdec0 t
  -- Term 1: `m = 0`
  have hB0 : ‖𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B‖ ≤
      C0 * ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0 := by
    rw [norm_mul]
    have hk0 : ‖kloostermanSum W 0 B‖ ≤ ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0 := by
      dsimp only [B]
      rw [mul_comm (E : ZMod W), kloostermanSum_zero_mul_unit (ZMod.unitOfCoprime L hLW)⁻¹ (E : ZMod W)]
      exact norm_kloostermanSum_zero_le_divisors E
    exact mul_le_mul (hF0 0) hk0 (norm_nonneg _) hC0.le
  -- Term 2: `1 ≤ |m| ≤ M_w` (Weil bound!)
  have hBW : ‖∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B‖ ≤
      2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
            ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B‖
        ≤ ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
            C0 * ((W.divisors.card : ℝ) * Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) * Real.sqrt (W : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul]
          have hw := norm_kloostermanSum_le_weil (m : ZMod W) B
          have hgcd_le : (((m : ZMod W).val.gcd B.val).gcd W : ℝ) ≤ (m.natAbs.gcd W : ℝ) := by
            have hd1 : ((m : ZMod W).val.gcd B.val).gcd W ∣ m.natAbs.gcd W := by
              refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have hdm : ((m : ZMod W).val.gcd B.val).gcd W ∣ (m : ZMod W).val :=
                (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
              have hdW : ((m : ZMod W).val.gcd B.val).gcd W ∣ W := Nat.gcd_dvd_right _ _
              have hmod : (W : ℤ) ∣ (((m : ZMod W).val : ℤ) - m) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
              have hdvdz : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ m := by
                have h1 : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ (((m : ZMod W).val : ℤ) - m) :=
                  (Int.natCast_dvd_natCast.mpr hdW).trans hmod
                have h2 : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ ((m : ZMod W).val : ℤ) :=
                  Int.natCast_dvd_natCast.mpr hdm
                have hd := dvd_sub h2 h1
                rwa [show ((m : ZMod W).val : ℤ) - (((m : ZMod W).val : ℤ) - m) = m by ring] at hd
              exact Int.natCast_dvd.mp hdvdz
            exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hW) hd1
          have hw2 : ‖kloostermanSum W (m : ZMod W) B‖ ≤
              (W.divisors.card : ℝ) * Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) * Real.sqrt (W : ℝ) :=
            hw.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgcd_le) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
          exact mul_le_mul (hF0 _) hw2 (norm_nonneg _) hC0.le
      _ = C0 * (W.divisors.card : ℝ) * Real.sqrt (W : ℝ) *
            ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0), Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C0 * (W.divisors.card : ℝ) * Real.sqrt (W : ℝ) * (2 * (M_w : ℝ) * (W.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_gcd_Icc_le hMw1 hW) (by positivity)
      _ = 2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) := by ring
  -- Term 3: tail `|m| > M_w`
  have hBtr : ‖(∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
        (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B)‖ ≤
      Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ))) := by
    have hkl_bd : ∀ m : ℤ, ‖kloostermanSum W (m : ZMod W) B‖ ≤ (W : ℝ) := fun m => by
      unfold kloostermanSum
      calc ‖∑ x : (ZMod W)ˣ, ZMod.stdAddChar ((m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W))‖
          ≤ ∑ x : (ZMod W)ˣ, ‖ZMod.stdAddChar ((m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x : (ZMod W)ˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            set z := (m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W)
            have hz : z = ((z.val : ℤ) : ZMod W) := by simp
            rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
        _ = (Nat.totient W : ℝ) := by simp [ZMod.card_units_eq_totient]
        _ ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
    have ht := htrunc hα hWpos.le hMw1 (fun m => kloostermanSum W (m : ZMod W) B) hkl_bd
    have hinv : ((P / (W : ℝ)) * (M_w : ℝ))⁻¹ ^ 199 ≤ T_trunc⁻¹ ^ 199 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith only [hT]) hαMw_ge) 199
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity))
  -- Combine all three terms and multiply by `P / W`
  have htot_in : ‖𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
        (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) +
        ((∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
          (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B))‖ ≤
      C0 * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
      2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) +
      Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ))) := by
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_add_le (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B)
      (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B)
    linarith only [h1, hB0, hBW, hBtr]
  calc (P / (W : ℝ)) * _
      ≤ (P / (W : ℝ)) * (C0 * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
          2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) +
          Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ)))) :=
        mul_le_mul_of_nonneg_left htot_in hα.le
    _ = C0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
        2 * C0 * (W.divisors.card : ℝ) ^ 2 * ((P / (W : ℝ)) * (M_w : ℝ)) * Real.sqrt (W : ℝ) +
        Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by field_simp [hPpos.ne', hWpos.ne']
    _ ≤ C0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
        2 * C0 * (W.divisors.card : ℝ) ^ 2 * (6 * T_trunc) * Real.sqrt (W : ℝ) +
        Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by
        have hmid : 2 * C0 * (W.divisors.card : ℝ) ^ 2 * ((P / (W : ℝ)) * (M_w : ℝ)) * Real.sqrt (W : ℝ) ≤
            2 * C0 * (W.divisors.card : ℝ) ^ 2 * (6 * T_trunc) * Real.sqrt (W : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαMw_le (by positivity)) (Real.sqrt_nonneg _)
        linarith only [hmid]
    _ = _ := by ring


end
end MaynardPascadi.Part1Type1
