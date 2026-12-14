import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISeamMain

/-! Tuple sums, reindexing, and individual good-pair bounds. -/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 1: Tuple Sum Combinators & `r_sf` Reindexing -/

def seamPhi (v₁ v₂ u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v₁.1 + u.2 * v₂.1, u.1 * v₁.2 + u.2 * v₂.2)

def seamPairCoeff (α : ℤ × ℤ → ℂ) (v₁ v₂ p₁ p₂ : ℤ × ℤ) (e g : ℕ) (σ : ℤ) : ℂ :=
  let z₁ := seamPhi v₁ v₂ p₁; let z₂ := seamPhi v₁ v₂ p₂
  let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  let c₀ : ℤ := if z₁'.re.natAbs % 4 = 3 then -1 else 1
  let f₁ : ℤ := jacobiSym σ z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
    jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * gSpin z₁'
  let f₂ : ℤ := jacobiSym σ z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂'
  α z₁ * starRingEnd ℂ (α z₂) * (c₀ : ℂ) * (f₁ : ℂ) * (f₂ : ℂ)

def seamTupleSum (E₂ G_s B_s B_u j_lo j_hi : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ e ∈ Finset.range (Nat.log 2 E₂ + 1),
  ∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
  ∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd, (ArithmeticFunction.moebius g₁ : ℂ) *
  ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
  ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
  ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
  ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
  ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
    Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
  ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
  ∑ j ∈ Finset.Icc j_lo j_hi, F e g g₁ ℓ k m' r_sh h b j

def seamTupleSumReal (E₂ G_s B_s B_u j_lo j_hi : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ e ∈ Finset.range (Nat.log 2 E₂ + 1),
  ∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
  ∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd,
  ∑ ℓ ∈ g.divisors,
  ∑ k ∈ (Finset.Icc 1 B_s).filter Odd,
  ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
  ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
  ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
    Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
  ∑ b ∈ ({0, 1} : Finset ℕ),
  ∑ j ∈ Finset.Icc j_lo j_hi, F e g g₁ ℓ k m' r_sh h b j

lemma norm_moebius_complex_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have h1 : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
    by_cases hsq : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  exact_mod_cast h1

lemma norm_jacobiSym_complex_le_one (a : ℤ) (b : ℕ) : ‖(jacobiSym a b : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (by rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h] : |(jacobiSym a b : ℤ)| ≤ 1)

lemma norm_seamPairCoeff_le_one {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) (v₁ v₂ p₁ p₂ : ℤ × ℤ) (e g : ℕ) (σ : ℤ) :
    ‖seamPairCoeff α v₁ v₂ p₁ p₂ e g σ‖ ≤ 1 := by
  dsimp only [seamPairCoeff]
  have hm : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha ha1 hb hb1 => by nlinarith
  have hc0 : ‖((if ((seamPhi v₁ v₂ p₁).1 / (g : ℤ)).natAbs % 4 = 3 then (-1 : ℤ) else 1 : ℤ) : ℂ)‖ ≤ 1 := by
    split_ifs <;> simp
  have hsp : ∀ z : GaussianInt, ‖(gSpin z : ℂ)‖ ≤ 1 := fun z => by unfold gSpin; exact norm_jacobiSym_complex_le_one _ _
  have hf1 : ‖((jacobiSym σ ((seamPhi v₁ v₂ p₁).1 / (g : ℤ)).natAbs *
      jacobiSym (-1) ((seamPhi v₁ v₂ p₁).1 / (g : ℤ)).natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) ((seamPhi v₁ v₂ p₁).1 / (g : ℤ)).natAbs *
      gSpin ⟨(seamPhi v₁ v₂ p₁).1 / (g : ℤ), (seamPhi v₁ v₂ p₁).2⟩ : ℤ) : ℂ)‖ ≤ 1 := by
    simp only [Int.cast_mul, norm_mul]
    exact hm _ _ (by positivity) (hm _ _ (by positivity) (hm _ _ (norm_nonneg _)
      (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _))
      (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)) (norm_nonneg _) (hsp _)
  have hf2 : ‖((jacobiSym σ ((seamPhi v₁ v₂ p₂).1 / (g : ℤ)).natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) ((seamPhi v₁ v₂ p₂).1 / (g : ℤ)).natAbs *
      gSpin ⟨(seamPhi v₁ v₂ p₂).1 / (g : ℤ), (seamPhi v₁ v₂ p₂).2⟩ : ℤ) : ℂ)‖ ≤ 1 := by
    simp only [Int.cast_mul, norm_mul]
    exact hm _ _ (by positivity) (hm _ _ (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)
      (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)) (norm_nonneg _) (hsp _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star]
  exact hm _ _ (by positivity) (hm _ _ (by positivity) (hm _ _ (by positivity)
    (hm _ _ (norm_nonneg _) (hα _) (norm_nonneg _) (hα _)) (norm_nonneg _) hc0)
    (norm_nonneg _) hf1) (norm_nonneg _) hf2

lemma seamTupleSum_sum_comm {ι : Type} (s : Finset ι) (E₂ G_s B_s B_u j_lo j_hi : ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    seamTupleSum E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j => ∑ x ∈ s, F x e g g₁ ℓ k m' r_sh h b j) =
    ∑ x ∈ s, seamTupleSum E₂ G_s B_s B_u j_lo j_hi (F x) := by
  dsimp only [seamTupleSum]
  have step : ∀ {α : Type} (t : Finset α) (c : α → ℂ) (f : α → ι → ℂ),
      (∑ a ∈ t, c a * ∑ x ∈ s, f a x) = ∑ x ∈ s, ∑ a ∈ t, c a * f a x := fun t c f => by
    have h1 : ∀ a ∈ t, c a * ∑ x ∈ s, f a x = ∑ x ∈ s, c a * f a x := fun a _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have step1 : ∀ {α : Type} (t : Finset α) (f : α → ι → ℂ),
      (∑ a ∈ t, ∑ x ∈ s, f a x) = ∑ x ∈ s, ∑ a ∈ t, f a x := fun t f => Finset.sum_comm
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; arg 2; ext k; arg 2
    arg 2; ext m'; arg 2; ext r_sh; arg 2; ext h; arg 2; ext b; arg 2
    rw [step1]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; arg 2; ext k; arg 2
    arg 2; ext m'; arg 2; ext r_sh; arg 2; ext h; rw [step]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; arg 2; ext k; arg 2
    arg 2; ext m'; arg 2; ext r_sh; rw [step1]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; arg 2; ext k; arg 2
    arg 2; ext m'; rw [step1]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; arg 2; ext k; arg 2
    rw [step1]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; arg 2; ext ℓ; arg 2; rw [step]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; arg 2; ext g₁; arg 2; rw [step]
  conv_lhs =>
    arg 2; ext e; arg 2; ext g; rw [step]
  conv_lhs =>
    arg 2; ext e; rw [step1]
  rw [step1]

lemma seamTupleSumReal_sum_comm {ι : Type} (s : Finset ι) (E₂ G_s B_s B_u j_lo j_hi : ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j => ∑ x ∈ s, F x e g g₁ ℓ k m' r_sh h b j) =
    ∑ x ∈ s, seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (F x) := by
  dsimp only [seamTupleSumReal]
  have hsw : ∀ {α : Type} (t : Finset α) (f : α → ι → ℝ),
      (∑ a ∈ t, ∑ x ∈ s, f a x) = ∑ x ∈ s, ∑ a ∈ t, f a x := fun t f => Finset.sum_comm
  simp_rw [hsw]

lemma norm_seamTupleSum_le {E₂ G_s B_s B_u j_lo j_hi : ℕ}
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖seamTupleSum E₂ G_s B_s B_u j_lo j_hi F‖ ≤
      seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j => ‖F e g g₁ ℓ k m' r_sh h b j‖) := by
  dsimp only [seamTupleSum, seamTupleSumReal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ _ => ?_)
  rw [norm_mul]; refine (mul_le_mul_of_nonneg_right (norm_moebius_complex_le_one g₁) (norm_nonneg _)).trans ?_; rw [one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul]; refine (mul_le_mul_of_nonneg_right (norm_moebius_complex_le_one ℓ) (norm_nonneg _)).trans ?_; rw [one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]; refine (mul_le_mul_of_nonneg_right (norm_moebius_complex_le_one k) (norm_nonneg _)).trans ?_; rw [one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r_sh _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_sum_le _ _

lemma seamTupleSumReal_add_le {E₂ G_s B_s B_u j_lo j_hi : ℕ}
    (F₁ F₂ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j =>
      F₁ e g g₁ ℓ k m' r_sh h b j + F₂ e g g₁ ℓ k m' r_sh h b j) =
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi F₁ + seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi F₂ := by
  dsimp only [seamTupleSumReal]; simp_rw [Finset.sum_add_distrib]

lemma seamTupleSumReal_const_mul {E₂ G_s B_s B_u j_lo j_hi : ℕ} (c : ℝ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j => c * F e g g₁ ℓ k m' r_sh h b j) =
    c * seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi F := by
  dsimp only [seamTupleSumReal]; simp_rw [← Finset.mul_sum]

lemma seamTupleSumReal_le_of_le {E₂ G_s B_s B_u j_lo j_hi : ℕ}
    {F₁ F₂ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hle : ∀ e ∈ Finset.range (Nat.log 2 E₂ + 1), ∀ g ∈ (Finset.Icc 1 G_s).filter Odd,
      ∀ g₁ ∈ (Finset.Icc 1 G_s).filter Odd, ∀ ℓ ∈ g.divisors,
      ∀ k ∈ (Finset.Icc 1 B_s).filter Odd, ∀ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ∀ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
      ∀ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
        Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
      ∀ b ∈ ({0, 1} : Finset ℕ), ∀ j ∈ Finset.Icc j_lo j_hi,
      F₁ e g g₁ ℓ k m' r_sh h b j ≤ F₂ e g g₁ ℓ k m' r_sh h b j) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi F₁ ≤ seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi F₂ := by
  dsimp only [seamTupleSumReal]
  exact Finset.sum_le_sum fun e he => Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun g₁ hg₁ =>
    Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m' hm' =>
    Finset.sum_le_sum fun r_sh hrsh => Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun j hj => hle e he g hg g₁ hg₁ ℓ hℓ k hk m' hm' r_sh hrsh h hh b hb j hj

lemma seamTupleSumReal_const_le {E₂ G_s B_s B_u j_lo j_hi : ℕ} {M_τ c : ℝ}
    (hBs : 1 ≤ B_s) (hMτ : 0 ≤ M_τ) (hc : 0 ≤ c)
    (hτ_g : ∀ g, 1 ≤ g → g ≤ G_s → (g.divisors.card : ℝ) ≤ M_τ)
    (hτ_gkm : ∀ g k m', 1 ≤ g → g ≤ G_s → 1 ≤ k → k ≤ B_s → 1 ≤ m' → m' ≤ B_s →
      ((g * k * m').divisors.card : ℝ) ≤ M_τ) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun _ _ _ _ _ _ _ _ _ _ => c) ≤
      (2 * ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((j_hi + 1 : ℕ) : ℝ) *
        (G_s : ℝ) ^ 2 * (B_s : ℝ) ^ 2 * (B_u : ℝ) * M_τ ^ 2) * c := by
  dsimp only [seamTupleSumReal]
  have hcard_odd : ∀ N : ℕ, (((Finset.Icc 1 N).filter Odd).card : ℝ) ≤ (N : ℝ) := fun N => by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have hcard_j : ((Finset.Icc j_lo j_hi).card : ℝ) ≤ ((j_hi + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (j_hi + 1) j_lo
  have hcard_h : ∀ e g ℓ k m', (((Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
      Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2))).card : ℝ) ≤ (B_u : ℝ) := fun _ _ _ _ _ => by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have _ := hBs
  calc _ ≤ ∑ _e ∈ Finset.range (Nat.log 2 E₂ + 1),
          ∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
          ∑ _g₁ ∈ (Finset.Icc 1 G_s).filter Odd,
          ∑ _ℓ ∈ g.divisors,
          ∑ k ∈ (Finset.Icc 1 B_s).filter Odd,
          ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
          ∑ _r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
            (B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c) := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m' _ =>
          Finset.sum_le_sum fun _ _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_pair (by decide : (0 : ℕ) ≠ 1)]
        have h1 : (2 : ℝ) * (((Finset.Icc j_lo j_hi).card : ℝ) * c) ≤ 2 * ((j_hi + 1 : ℕ) : ℝ) * c := by
          have := mul_le_mul_of_nonneg_right hcard_j hc; linarith
        simpa [Nat.cast_ofNat, mul_assoc] using mul_le_mul (hcard_h e g ℓ k m') h1 (by positivity) (by positivity)
    _ ≤ ∑ _e ∈ Finset.range (Nat.log 2 E₂ + 1),
          ∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
          ∑ _g₁ ∈ (Finset.Icc 1 G_s).filter Odd,
          ∑ _ℓ ∈ g.divisors,
            (B_s : ℝ) ^ 2 * M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c)) := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => ?_
        have hg_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
        calc _ ≤ ∑ _k ∈ (Finset.Icc 1 B_s).filter Odd, ∑ _m' ∈ (Finset.Icc 1 B_s).filter Odd,
              M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c)) :=
              Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m' hm' => by
                simp only [Finset.sum_const, nsmul_eq_mul]
                have hk_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
                have hm'_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
                have hcr : (((g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r)).card : ℝ) ≤ M_τ :=
                  (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) : _ ≤ ((g * k * m').divisors.card : ℝ)).trans
                    (hτ_gkm g k m' hg_m.1 hg_m.2 hk_m.1 hk_m.2 hm'_m.1 hm'_m.2)
                exact mul_le_mul_of_nonneg_right hcr (by positivity)
          _ = (((Finset.Icc 1 B_s).filter Odd).card : ℝ) *
              ((((Finset.Icc 1 B_s).filter Odd).card : ℝ) * (M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c)))) := by
              simp [mul_assoc]
          _ ≤ (B_s : ℝ) * ((B_s : ℝ) * (M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c)))) :=
              mul_le_mul (hcard_odd B_s) (mul_le_mul_of_nonneg_right (hcard_odd B_s) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
    _ ≤ (2 * ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((j_hi + 1 : ℕ) : ℝ) *
          (G_s : ℝ) ^ 2 * (B_s : ℝ) ^ 2 * (B_u : ℝ) * M_τ ^ 2) * c := by
        calc _ ≤ ∑ _e ∈ Finset.range (Nat.log 2 E₂ + 1), ∑ _g ∈ (Finset.Icc 1 G_s).filter Odd,
              ((G_s : ℝ) * M_τ * ((B_s : ℝ) ^ 2 * M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c)))) := by
              refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun g hg => ?_
              have hg_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
              simp only [Finset.sum_const, nsmul_eq_mul]
              simpa [mul_assoc] using mul_le_mul (hcard_odd G_s)
                (mul_le_mul_of_nonneg_right (hτ_g g hg_m.1 hg_m.2) (by positivity)) (by positivity) (by positivity)
          _ = ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((((Finset.Icc 1 G_s).filter Odd).card : ℝ) *
                ((G_s : ℝ) * M_τ * ((B_s : ℝ) ^ 2 * M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c))))) := by
              simp [mul_assoc]
          _ ≤ ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((G_s : ℝ) *
                ((G_s : ℝ) * M_τ * ((B_s : ℝ) ^ 2 * M_τ * ((B_u : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * c))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcard_odd G_s) (by positivity)) (by positivity)
          _ = _ := by ring

lemma card_pow2_dvd_le_divisors {K m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range K).filter (fun e => 2 ^ e ∣ m)).card ≤ m.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun e => 2 ^ e) ?_ ?_
  · intro e he; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2, by omega⟩
  · intro e₁ _ e₂ _ heq; exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq

lemma seamTupleSumReal_dvd_le {E₂ G_s B_s B_u j_lo j_hi m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) :
    seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h _ _ =>
      if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then c else 0) ≤
      2 * ((j_hi + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) ^ 8 * c := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ∀ (S : Finset ℕ), (∑ x ∈ S, if x ∣ m then (1 : ℝ) else 0) ≤ (m.divisors.card : ℝ) := fun S => by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun x hx => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2, hm0⟩)
  have he_le : (∑ e ∈ Finset.range (Nat.log 2 E₂ + 1), if 2 ^ e ∣ m then (1 : ℝ) else 0) ≤ (m.divisors.card : ℝ) := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_pow2_dvd_le_divisors hm
  have hcard_j : ((Finset.Icc j_lo j_hi).card : ℝ) ≤ ((j_hi + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (j_hi + 1) j_lo
  have hstep : ∀ (S : Finset ℕ) (a : ℝ), 0 ≤ a →
      (∑ x ∈ S, a * if x ∣ m then (1 : ℝ) else 0) ≤ a * (m.divisors.card : ℝ) := fun S a ha => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h1 S) ha
  have hind : ∀ e g g₁ ℓ k m' r_sh h : ℕ,
      (if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then (1 : ℝ) else 0) ≤
      (if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
      (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0) *
      (if r_sh ∣ m then 1 else 0) * (if h ∣ m then 1 else 0) := by
    intro e g g₁ ℓ k m' r_sh h
    by_cases hcond : 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m
    · rcases hcond with ⟨hd, hgg₁⟩
      have d1 : 2 ^ e ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) hd
      have d2 : g ∣ m := dvd_trans (dvd_mul_right _ _) hgg₁
      have d3 : g₁ ∣ m := dvd_trans (dvd_mul_left _ _) hgg₁
      have d4 : ℓ ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _) _) _) _) hd
      have d5 : k ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self k two_ne_zero) (Nat.dvd_lcm_right _ _)) _) _) _) _) hd
      have d6 : m' ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self m' two_ne_zero) _) _) _) hd
      have d7 : r_sh ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd
      have d8 : h ∣ m := dvd_trans (dvd_mul_left _ _) hd
      simp [hd, hgg₁, d1, d2, d3, d4, d5, d6, d7, d8]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have h01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (h01 _) (h01 _)) (h01 _)) (h01 _)) (h01 _)) (h01 _)) (h01 _)) (h01 _)
  dsimp only [seamTupleSumReal]
  have hbj : ∀ e g g₁ ℓ k m' r_sh h : ℕ,
      (∑ _b ∈ ({0, 1} : Finset ℕ), ∑ _j ∈ Finset.Icc j_lo j_hi,
        if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then c else 0) ≤
      (2 * ((j_hi + 1 : ℕ) : ℝ) * c) *
        ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
        (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0) *
        (if r_sh ∣ m then 1 else 0) * (if h ∣ m then 1 else 0)) := by
    intro e g g₁ ℓ k m' r_sh h
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_pair (by decide : (0 : ℕ) ≠ 1)]
    have hmul_c : (if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then c else 0) =
        c * (if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then (1 : ℝ) else 0) := by
      split_ifs <;> ring
    rw [hmul_c]
    have h2 : (2 : ℝ) * (((Finset.Icc j_lo j_hi).card : ℝ) *
        (c * if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then (1 : ℝ) else 0)) ≤
        (2 * ((j_hi + 1 : ℕ) : ℝ) * c) *
        (if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then (1 : ℝ) else 0) := by
      have hnn : 0 ≤ c * (if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ m ∧ g * g₁ ∣ m then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have ha := mul_le_mul_of_nonneg_right hcard_j hnn
      linarith
    simpa [Nat.cast_ofNat] using h2.trans (mul_le_mul_of_nonneg_left (hind e g g₁ ℓ k m' r_sh h) (by positivity))
  have hS : (∑ e ∈ Finset.range (Nat.log 2 E₂ + 1),
      ∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
      ∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd,
      ∑ ℓ ∈ g.divisors,
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd,
      ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
      ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
        Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
        (if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
        (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0) *
        (if r_sh ∣ m then 1 else 0) * (if h ∣ m then 1 else 0)) ≤ (m.divisors.card : ℝ) ^ 8 := by
    have hnn : (0 : ℝ) ≤ (m.divisors.card : ℝ) := Nat.cast_nonneg _
    calc _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _, ∑ ℓ ∈ _, ∑ k ∈ _, ∑ m' ∈ _, ∑ r_sh ∈ _,
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
              (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0) *
              (if r_sh ∣ m then 1 else 0)) * (m.divisors.card : ℝ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => hstep _ _ (by positivity)
      _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _, ∑ ℓ ∈ _, ∑ k ∈ _, ∑ m' ∈ _,
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
              (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0)) *
              (m.divisors.card : ℝ) ^ 2 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              rw [← Finset.sum_mul, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) hnn
      _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _, ∑ ℓ ∈ _, ∑ k ∈ _,
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
              (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0)) * (m.divisors.card : ℝ) ^ 3 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 3 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 2 by ring,
                ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) (by positivity)
      _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _, ∑ ℓ ∈ _,
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
              (if ℓ ∣ m then 1 else 0)) * (m.divisors.card : ℝ) ^ 4 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by
              rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 4 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 3 by ring,
                ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) (by positivity)
      _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _,
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0)) *
              (m.divisors.card : ℝ) ^ 5 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 5 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 4 by ring,
              ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) (by positivity)
      _ ≤ ∑ e ∈ _, ∑ g ∈ _, ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0)) * (m.divisors.card : ℝ) ^ 6 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 6 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 5 by ring,
              ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) (by positivity)
      _ ≤ ∑ e ∈ _, (if 2 ^ e ∣ m then (1 : ℝ) else 0) * (m.divisors.card : ℝ) ^ 7 :=
          Finset.sum_le_sum fun _ _ => by
            rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 7 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 6 by ring,
              ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hstep _ _ (by positivity)) (by positivity)
      _ ≤ (m.divisors.card : ℝ) ^ 8 := by
          rw [← Finset.sum_mul, show (m.divisors.card : ℝ) ^ 8 = (m.divisors.card : ℝ) * (m.divisors.card : ℝ) ^ 7 by ring]
          exact mul_le_mul_of_nonneg_right he_le (by positivity)
  calc _ ≤ ∑ e ∈ _, ∑ g ∈ _, ∑ g₁ ∈ _, ∑ ℓ ∈ _, ∑ k ∈ _, ∑ m' ∈ _, ∑ r_sh ∈ _, ∑ h ∈ _,
          (2 * ((j_hi + 1 : ℕ) : ℝ) * c) *
            ((if 2 ^ e ∣ m then (1 : ℝ) else 0) * (if g ∣ m then 1 else 0) * (if g₁ ∣ m then 1 else 0) *
            (if ℓ ∣ m then 1 else 0) * (if k ∣ m then 1 else 0) * (if m' ∣ m then 1 else 0) *
            (if r_sh ∣ m then 1 else 0) * (if h ∣ m then 1 else 0)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun g₁ _ =>
          Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m' _ =>
          Finset.sum_le_sum fun r_sh _ => Finset.sum_le_sum fun h _ => hbj e g g₁ ℓ k m' r_sh h
    _ = (2 * ((j_hi + 1 : ℕ) : ℝ) * c) * _ := by simp_rw [← Finset.mul_sum]
    _ ≤ (2 * ((j_hi + 1 : ℕ) : ℝ) * c) * (m.divisors.card : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * ((j_hi + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) ^ 8 * c := by ring

lemma card_prim_fst_zero_le (S : Finset (ℤ × ℤ)) (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1) :
    (S.filter (fun p => p.1 = 0)).card ≤ 2 := by
  have hsub : S.filter (fun p => p.1 = 0) ⊆ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp1⟩
    have hg := hprim p hpS; rw [hp1, Int.gcd_zero_left] at hg
    rcases (by omega : p.2 = 1 ∨ p.2 = -1) with h | h
    · have heq : p = (0, 1) := Prod.ext hp1 h; rw [heq]; exact Finset.mem_insert_self _ _
    · have heq : p = (0, -1) := Prod.ext hp1 h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (Finset.card_le_card hsub).trans (by decide)

lemma odd_sqf_dvd_Q0_implies_dvd_gkm {e g ℓ k m' r_sh : ℕ}
    (_hg : 1 ≤ g) (_hk : 1 ≤ k) (_hm' : 1 ≤ m') (hℓ : ℓ ∣ g)
    (hodd : Odd r_sh) (hsqf : Squarefree r_sh)
    (hdvd : r_sh ∣ 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2) :
    r_sh ∣ g * k * m' := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q a hqp hqa
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha1 : a = 1 := by
    by_contra hne
    have hq2 : q * q ∣ r_sh := dvd_trans (by rw [← sq]; exact Nat.pow_dvd_pow q (by omega : 2 ≤ a)) hqa
    exact hqp.ne_one (Nat.isUnit_iff.mp (hsqf q hq2))
  subst ha1; simp only [pow_one] at hqa ⊢
  have hq_Q0 : q ∣ 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 := dvd_trans hqa hdvd
  have hq_ne2 : q ≠ 2 := by intro h2; subst h2; rcases hodd with ⟨t, ht⟩; rcases hqa with ⟨s, hs⟩; omega
  have hq_not_2e : ¬ q ∣ 2 ^ e := fun h => hq_ne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h))
  rcases hqp.dvd_mul.mp hq_Q0 with h1 | hm2
  · rcases hqp.dvd_mul.mp h1 with h2 | hlcm
    · rcases hqp.dvd_mul.mp h2 with h2e | hg_d
      · exact absurd h2e hq_not_2e
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg_d _) _
    · have hlcm_dvd : Nat.lcm ℓ (k ^ 2) ∣ g * k ^ 2 :=
        Nat.lcm_dvd (dvd_mul_of_dvd_left hℓ _) (dvd_mul_left _ _)
      rcases hqp.dvd_mul.mp (dvd_trans hlcm hlcm_dvd) with hg_d | hk2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg_d _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hqp.dvd_of_dvd_pow hk2) _) _
  · exact dvd_mul_of_dvd_right (hqp.dvd_of_dvd_pow hm2) _

lemma seam_pow2_lcm_eq_two_mul {e g ℓ k m' r_sh h Δ : ℕ}
    (hg_odd : Odd g) (hℓ_odd : Odd ℓ) (hk_odd : Odd k) (hm'_odd : Odd m')
    (hrsh_odd : Odd r_sh) (hh_odd : Odd h) :
    let Q := 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h
    (Q ∣ Δ ∧ ¬ 2 ^ (e + 1) * g ∣ Δ) ↔ (Q ∣ Δ ∧ ¬ 2 * Q ∣ Δ) := by
  dsimp only
  set O := g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h
  have hQ_eq : 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h = 2 ^ e * O := by dsimp only [O]; ring
  have h2Q_eq : 2 * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) = 2 ^ (e + 1) * O := by
    dsimp only [O]; rw [pow_succ]; ring
  have hO_odd : Odd O := by
    have hlcm_odd : Odd (Nat.lcm ℓ (k ^ 2)) := by
      rcases Nat.lcm_dvd (dvd_mul_right ℓ (k ^ 2)) (dvd_mul_left (k ^ 2) ℓ) with ⟨t, ht⟩
      have hmul_odd : Odd (ℓ * k ^ 2) := hℓ_odd.mul (hk_odd.pow)
      rw [ht] at hmul_odd; exact (Nat.odd_mul.mp hmul_odd).1
    exact (((hg_odd.mul hlcm_odd).mul (hm'_odd.pow)).mul hrsh_odd).mul hh_odd
  have hg_dvd_O : g ∣ O := by
    dsimp only [O]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl g) _) _) _) _
  change (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ ∧ ¬ 2 ^ (e + 1) * g ∣ Δ) ↔
    (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ ∧ ¬ 2 * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) ∣ Δ)
  rw [h2Q_eq, hQ_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h2O => h2 (dvd_trans (Nat.mul_dvd_mul_left _ hg_dvd_O) h2O)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h2g => h2 ?_⟩
    have hcop : Nat.Coprime (2 ^ (e + 1)) O :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hO_odd with ⟨t, ht⟩; omega)).pow_left _
    exact hcop.mul_dvd_of_dvd_of_dvd (dvd_trans (dvd_mul_right _ _) h2g) (dvd_trans (dvd_mul_left _ _) h1)

lemma seam_pair_r_sf_reindex {L e Q₀ g ℓ k m' B_u R_lo R_hi T_r : ℕ}
    {p₁ p₂ : ℤ × ℤ} {Δ : ℕ} {f : ℕ → ℂ}
    (hQ₀_eq : Q₀ = 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)
    (hQ₀_pos : 1 ≤ Q₀) (hg : 1 ≤ g) (hk : 1 ≤ k) (hm' : 1 ≤ m') (hℓ : ℓ ∣ g)
    (hp1_prim : Int.gcd p₁.1 p₁.2 = 1) (hp2_prim : Int.gcd p₂.1 p₂.2 = 1)
    (hΔ_eq : Δ = (z2Det p₁ p₂).natAbs) (hRhi_le : R_hi ≤ 2 * L ^ 2)
    (hτ_r : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * L ^ 2 → r.divisors.card ≤ T_r)
    (j_lo j_hi : ℕ)
    (hj_lo : ∀ r' : ℕ, R_lo ≤ (g * k * m') * B_u * r' → j_lo ≤ Nat.log 2 r')
    (hj_hi : Nat.log 2 R_hi ≤ j_hi) :
    let Rset := (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
      Q₀ * r_sf ∣ Δ ∧ R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧ Nat.gcd (r_sf / Nat.gcd r_sf Q₀) p₁.1.natAbs ≤ B_u)
    (∑ r_sf ∈ Rset, f r_sf) =
    ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
    ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧ Nat.Coprime h Q₀ ∧
      h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs),
    ∑ j ∈ Finset.Icc j_lo j_hi,
      if Q₀ * r_sh * h ∣ Δ then
        ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r' : ℕ => Nat.Coprime g r')).filter
          (fun r' : ℕ => (r' : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r' p₁.1.natAbs ∧ Nat.Coprime r' p₂.1.natAbs),
          if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧ Nat.Coprime r' (Q₀ * h) then
            f (r_sh * h * r')
          else 0
      else 0 := by
  dsimp only
  set Rset := (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
    Q₀ * r_sf ∣ Δ ∧ R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧ Nat.gcd (r_sf / Nat.gcd r_sf Q₀) p₁.1.natAbs ≤ B_u)
  set S_rsh := (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r)
  set S_h := (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧ Nat.Coprime h Q₀ ∧
    h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs)
  set S_j := Finset.Icc j_lo j_hi
  let S_r' (r_sh h j : ℕ) : Finset ℕ :=
    if Q₀ * r_sh * h ∣ Δ then
      (((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r' : ℕ => Nat.Coprime g r')).filter
        (fun r' : ℕ => (r' : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r' p₁.1.natAbs ∧ Nat.Coprime r' p₂.1.natAbs)).filter
        (fun r' : ℕ => R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧ Nat.Coprime r' (Q₀ * h))
    else ∅
  have hrhs_eq :
      (∑ r_sh ∈ S_rsh, ∑ h ∈ S_h, ∑ j ∈ S_j,
        if Q₀ * r_sh * h ∣ Δ then
          ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r' : ℕ => Nat.Coprime g r')).filter
            (fun r' : ℕ => (r' : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r' p₁.1.natAbs ∧ Nat.Coprime r' p₂.1.natAbs),
            if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧ Nat.Coprime r' (Q₀ * h) then
              f (r_sh * h * r')
            else 0
        else 0) =
      ∑ x ∈ ((S_rsh ×ˢ S_h) ×ˢ S_j).sigma (fun t => S_r' t.1.1 t.1.2 t.2),
        f (x.1.1.1 * x.1.1.2 * x.2) := by
    rw [Finset.sum_sigma, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun r_sh _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun j _ => ?_
    dsimp only [S_r']; split_ifs <;> simp [Finset.sum_filter]
  rw [hrhs_eq]
  have hgkm_pos : 0 < g * k * m' := by positivity
  refine Finset.sum_bij
    (fun r_sf _ =>
      let r_sh := Nat.gcd r_sf Q₀; let r₁ := r_sf / r_sh; let h := Nat.gcd r₁ p₁.1.natAbs; let r' := r₁ / h
      (⟨((r_sh, h), Nat.log 2 r'), r'⟩ : Sigma (fun _ : (ℕ × ℕ) × ℕ => ℕ))) ?_ ?_ ?_ ?_
  · intro r_sf hr
    rcases Finset.mem_filter.mp hr with ⟨hr_os, hQ_dvd, hlo, hhi, hh_le⟩
    have hr_m := mem_oddSqf_iff.mp hr_os
    have hdvd_det : (r_sf : ℤ) ∣ z2Det p₁ p₂ :=
      Int.natCast_dvd.mpr (hΔ_eq ▸ dvd_trans (dvd_mul_left _ _) hQ_dvd)
    have hsp := seam_r_sf_coprime_split hQ₀_pos hr_m.2.2.1 hr_m.2.2.2 hp1_prim hp2_prim hdvd_det
    dsimp only at hsp
    set r_sh := Nat.gcd r_sf Q₀; set r₁ := r_sf / r_sh; set h := Nat.gcd r₁ p₁.1.natAbs; set r' := r₁ / h
    rcases hsp with ⟨hfac, hrsh_odd, hrsh_sqf, hrsh_Q₀, hh_odd, hh_sqf, hh_copQ, hh_p1, hh_p2,
      hr'_odd, hr'_sqf, hr'_copQh, hr'_cop1, hr'_cop2⟩
    have hrsh_gkm : r_sh ∣ g * k * m' :=
      odd_sqf_dvd_Q0_implies_dvd_gkm hg hk hm' hℓ hrsh_odd hrsh_sqf (hQ₀_eq ▸ hrsh_Q₀)
    have hh_pos : 1 ≤ h := by rcases hh_odd with ⟨t, ht⟩; omega
    have hr'_pos : 1 ≤ r' := by rcases hr'_odd with ⟨t, ht⟩; omega
    have hr'_le_rsf : r' ≤ r_sf := by
      have h1 : 1 ≤ r_sh * h := Nat.mul_pos (by rcases hrsh_odd with ⟨t, ht⟩; omega) hh_pos; nlinarith
    have hj_mem : Nat.log 2 r' ∈ S_j := Finset.mem_Icc.mpr ⟨hj_lo r' (by
      have h1 : r_sh * h ≤ (g * k * m') * B_u := Nat.mul_le_mul (Nat.le_of_dvd hgkm_pos hrsh_gkm) hh_le
      nlinarith), (Nat.log_mono_right (hr'_le_rsf.trans hhi)).trans hj_hi⟩
    have hQrh_dvd : Q₀ * r_sh * h ∣ Δ := by
      have h1 : Q₀ * r_sh * h ∣ Q₀ * (r_sh * h * r') := by
        rw [show Q₀ * (r_sh * h * r') = Q₀ * r_sh * h * r' by ring]; exact dvd_mul_right _ _
      exact dvd_trans (hfac ▸ h1) hQ_dvd
    have hr'_dyad : r' ∈ oddSqfDyadicDiv (2 ^ Nat.log 2 r') T_r := Finset.mem_filter.mpr
      ⟨mem_oddSqf_iff.mpr ⟨hr'_pos, by have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r'; rw [pow_succ, mul_comm] at hlt; omega,
        hr'_odd, hr'_sqf⟩, Nat.pow_log_le_self 2 (by omega), hτ_r r' hr'_pos ((hr'_le_rsf.trans hhi).trans hRhi_le)⟩
    have hr'_cop_g : Nat.Coprime g r' :=
      (hr'_copQh.coprime_dvd_right (dvd_mul_of_dvd_left (hQ₀_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)).symm
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrsh_gkm, hgkm_pos.ne'⟩, hrsh_odd, hrsh_sqf⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh_pos, hh_le⟩, hh_odd, hh_sqf, hh_copQ, hh_p1, hh_p2⟩⟩, hj_mem⟩, ?_⟩
    dsimp only [S_r']; rw [ite_eq_left_iff.mpr (fun hn => absurd hQrh_dvd hn)]
    have hfac_eq : r_sh * h * r' = r_sf := hfac.symm
    have hr'_rsf : r' ∣ r_sf := ⟨r_sh * h, by rw [mul_comm, hfac_eq]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr'_dyad, hr'_cop_g⟩,
      dvd_trans (Int.natCast_dvd_natCast.mpr hr'_rsf) hdvd_det, hr'_cop1, hr'_cop2⟩,
      by rw [hfac_eq]; exact hlo, by rw [hfac_eq]; exact hhi, hr'_copQh⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have hsp1 := seam_r_sf_coprime_split hQ₀_pos (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr₁).1).2.2.1
      (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr₁).1).2.2.2 hp1_prim hp2_prim
      (Int.natCast_dvd.mpr (hΔ_eq ▸ dvd_trans (dvd_mul_left _ _) (Finset.mem_filter.mp hr₁).2.1))
    have hsp2 := seam_r_sf_coprime_split hQ₀_pos (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr₂).1).2.2.1
      (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr₂).1).2.2.2 hp1_prim hp2_prim
      (Int.natCast_dvd.mpr (hΔ_eq ▸ dvd_trans (dvd_mul_left _ _) (Finset.mem_filter.mp hr₂).2.1))
    have hfst1 : r₁.gcd Q₀ = r₂.gcd Q₀ := by simpa using congrArg (fun x => x.fst.1.1) heq
    have hfst2 : (r₁ / r₁.gcd Q₀).gcd p₁.1.natAbs = (r₂ / r₂.gcd Q₀).gcd p₁.1.natAbs := by
      simpa using congrArg (fun x => x.fst.1.2) heq
    have hsnd : (r₁ / r₁.gcd Q₀) / (r₁ / r₁.gcd Q₀).gcd p₁.1.natAbs =
        (r₂ / r₂.gcd Q₀) / (r₂ / r₂.gcd Q₀).gcd p₁.1.natAbs := by simpa using congrArg Sigma.snd heq
    rw [hsp1.1, hsp2.1, hsnd, hfst2, hfst1]
  · rintro ⟨⟨⟨r_sh, h⟩, j⟩, r'⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨ht, hr'⟩
    rcases Finset.mem_product.mp ht with ⟨hrh, _⟩
    rcases Finset.mem_product.mp hrh with ⟨hrsh, hh⟩
    dsimp only [S_r'] at hr'
    by_cases hQrh : Q₀ * r_sh * h ∣ Δ
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hQrh hn)] at hr'
      rcases Finset.mem_filter.mp hr' with ⟨hr'1, hlo, hhi, hcop_r'Qh⟩
      rcases Finset.mem_filter.mp hr'1 with ⟨hr'2, hr'_det, hr'_cop1, _⟩
      rcases Finset.mem_filter.mp hr'2 with ⟨hr'_dyad, _⟩
      rcases Finset.mem_filter.mp hrsh with ⟨hrsh_div, hrsh_odd, hrsh_sqf⟩
      rcases Finset.mem_filter.mp hh with ⟨hh_Icc, hh_odd, hh_sqf, hh_copQ, hh_p1, _⟩
      have hr'_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp hr'_dyad).1
      have hj_eq : Nat.log 2 r' = j := Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_filter.mp hr'_dyad).2.1
        (by have := hr'_m.2.1; rw [pow_succ, mul_comm]; omega)
      have hrsh_Q₀ : r_sh ∣ Q₀ := by
        have h1 : r_sh ∣ g * k * m' := Nat.dvd_of_mem_divisors hrsh_div
        have h2 : g * k * m' ∣ 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 := by
          have hk_lcm : k ∣ Nat.lcm ℓ (k ^ 2) := dvd_trans (dvd_pow_self k two_ne_zero) (Nat.dvd_lcm_right _ _)
          calc g * k * m' ∣ g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 :=
                Nat.mul_dvd_mul (Nat.mul_dvd_mul_left g hk_lcm) (dvd_pow_self m' two_ne_zero)
            _ ∣ 2 ^ e * (g * Nat.lcm ℓ (k ^ 2) * m' ^ 2) := dvd_mul_left _ _
            _ = _ := by ring
        rw [hQ₀_eq]; exact dvd_trans h1 h2
      have hcop_rsh_h : Nat.Coprime r_sh h := hh_copQ.symm.coprime_dvd_left hrsh_Q₀
      have hcop_r'_rsh : Nat.Coprime r' r_sh := hcop_r'Qh.coprime_dvd_right (dvd_mul_of_dvd_left hrsh_Q₀ _)
      have hcop_r'_h : Nat.Coprime r' h := hcop_r'Qh.coprime_dvd_right (dvd_mul_left _ _)
      have hsqf_rsf : Squarefree (r_sh * h * r') :=
        Nat.squarefree_mul_iff.mpr ⟨(hcop_r'_rsh.mul_right hcop_r'_h).symm,
          Nat.squarefree_mul_iff.mpr ⟨hcop_rsh_h, hrsh_sqf, hh_sqf⟩, hr'_m.2.2.2⟩
      have hodd_rsf : Odd (r_sh * h * r') := (hrsh_odd.mul hh_odd).mul hr'_m.2.2.1
      have hQ_rsf : Q₀ * (r_sh * h * r') ∣ Δ := by
        have hcop : Nat.Coprime (Q₀ * r_sh * h) r' :=
          (((hcop_r'Qh.coprime_dvd_right (dvd_mul_right _ _)).symm).mul_left hcop_r'_rsh.symm).mul_left hcop_r'_h.symm
        simpa only [mul_assoc] using hcop.mul_dvd_of_dvd_of_dvd hQrh (hΔ_eq ▸ Int.natCast_dvd.mp hr'_det)
      have hrec_rsh : (r_sh * h * r').gcd Q₀ = r_sh := by
        rw [mul_assoc, (hh_copQ.mul_left (hcop_r'Qh.coprime_dvd_right (dvd_mul_right _ _))).gcd_mul_right_cancel,
          Nat.gcd_eq_left hrsh_Q₀]
      have hdiv_rsh : r_sh * h * r' / r_sh = h * r' := by
        rw [mul_assoc]; exact Nat.mul_div_cancel_left (h * r') hrsh_odd.pos
      have hrec_h : (h * r').gcd p₁.1.natAbs = h := by rw [hr'_cop1.gcd_mul_right_cancel, Nat.gcd_eq_left hh_p1]
      have hdiv_h : h * r' / h = r' := Nat.mul_div_cancel_left r' hh_odd.pos
      have hrsf_pos : 1 ≤ r_sh * h * r' := hodd_rsf.pos
      refine ⟨r_sh * h * r', Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hrsf_pos,
        hhi.trans hRhi_le, hodd_rsf, hsqf_rsf⟩, hQ_rsf, hlo, hhi, by rw [hrec_rsh, hdiv_rsh, hrec_h]; exact (Finset.mem_Icc.mp hh_Icc).2⟩, ?_⟩
      simp only [hrec_rsh, hdiv_rsh, hrec_h, hdiv_h, hj_eq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hQrh)] at hr'; simp at hr'
  · intro r_sf hr
    have hsp := seam_r_sf_coprime_split hQ₀_pos (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr).1).2.2.1
      (mem_oddSqf_iff.mp (Finset.mem_filter.mp hr).1).2.2.2 hp1_prim hp2_prim
      (Int.natCast_dvd.mpr (hΔ_eq ▸ dvd_trans (dvd_mul_left _ _) (Finset.mem_filter.mp hr).2.1))
    dsimp only; rw [← hsp.1]

/-! ### Section 2: Good-`t₀` Single `(c₄, s_pos)` Slice Swapped QLS Bound -/

/-- Helper: bound on the swapped inner 4-sum for any good pair `(p₁, p₂)` over any predicate `P_r` on `r_sf`,
when each Gaussian weight is bounded by `W_max ≥ 0`: `≤ W_max * M_τ ^ 4`. -/
lemma seam_good_pair_inner4_le {L D p E₂ G_s B_s Δ_min : ℕ} {M_τ W_max : ℝ}
    (hp : p.Prime) (hW : 0 ≤ W_max) (hMτ : 0 ≤ M_τ)
    (v₁ v₂ p₁ p₂ : ℤ × ℤ) (hdet_v : z2Det v₁ v₂ = ((p ^ 2 : ℕ) : ℤ))
    (hz1 : seamPhi v₁ v₂ p₁ ∈ boxPrimOdd L) (hz2 : seamPhi v₁ v₂ p₂ ∈ boxPrimOdd L)
    (hgood : IsGoodSeamPair p E₂ G_s B_s Δ_min (seamPhi v₁ v₂ p₁) (seamPhi v₁ v₂ p₂))
    (hτ : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * L ^ 2 → (m.divisors.card : ℝ) ≤ M_τ)
    (P_r : ℕ → ℕ → ℕ → ℕ → Prop)
    (hW_bd : ∀ ℓ k m' r_sf,
      let g := Nat.gcd (seamPhi v₁ v₂ p₁).1.natAbs (seamPhi v₁ v₂ p₂).1.natAbs
      let Δ := (z2Det p₁ p₂).natAbs
      let e := (Δ / g).factorization 2
      ℓ ∈ g.divisors → k ∈ (Finset.Icc 1 B_s).filter Odd → m' ∈ (Finset.Icc 1 B_s).filter Odd →
      r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
        (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e + 1) * g) ∣ Δ) →
      P_r ℓ k m' r_sf →
      Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) ≤ W_max) :
    let g := Nat.gcd (seamPhi v₁ v₂ p₁).1.natAbs (seamPhi v₁ v₂ p₂).1.natAbs
    let Δ := (z2Det p₁ p₂).natAbs
    let e := (Δ / g).factorization 2
    ‖∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
        (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e + 1) * g) ∣ Δ),
        if P_r ℓ k m' r_sf then
          (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
            (jacobiSym (((seamPhi v₁ v₂ p₁).1 / (g : ℤ)) * ((seamPhi v₁ v₂ p₂).1 / (g : ℤ))) r_sf : ℂ)
        else 0‖ ≤ W_max * M_τ ^ 4 := by
  dsimp only
  set g := Nat.gcd (seamPhi v₁ v₂ p₁).1.natAbs (seamPhi v₁ v₂ p₂).1.natAbs
  set Δ := (z2Det p₁ p₂).natAbs
  set e := (Δ / g).factorization 2
  have hφ_det : z2Det (seamPhi v₁ v₂ p₁) (seamPhi v₁ v₂ p₂) = ((p ^ 2 : ℕ) : ℤ) * z2Det p₁ p₂ := by
    dsimp only [seamPhi]; rw [z2Det_basis_mul, hdet_v]; unfold z2Det; ring
  have hna : p ^ 2 * Δ = (z2Det (seamPhi v₁ v₂ p₁) (seamPhi v₁ v₂ p₂)).natAbs := by
    have := congrArg Int.natAbs hφ_det; simpa [Int.natAbs_mul] using this.symm
  have hΔ_pos : 1 ≤ Δ := by
    have h2 := Int.natAbs_pos.mpr hgood.1
    by_contra h0; have : Δ = 0 := by omega
    rw [this, mul_zero] at hna; omega
  have hΔ_le : Δ ≤ 2 * L ^ 2 := by
    have h1 : p ^ 2 * Δ ≤ 2 * L ^ 2 := hna.symm ▸ z2Det_natAbs_le_of_mem_boxPrimOdd hz1 hz2
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos; nlinarith
  have hτΔ : (Δ.divisors.card : ℝ) ≤ M_τ := hτ Δ hΔ_pos hΔ_le
  have hdiv_cnt : ∀ (S : Finset ℕ), (∑ x ∈ S, if x ∣ Δ then (1 : ℝ) else 0) ≤ M_τ := fun S => by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (by exact_mod_cast Finset.card_le_card (fun x hx =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2, by omega⟩) : ((S.filter (· ∣ Δ)).card : ℝ) ≤ _).trans hτΔ
  have h1 : ∀ ℓ ∈ g.divisors, ∀ k ∈ (Finset.Icc 1 B_s).filter Odd, ∀ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ‖∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
          (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e + 1) * g) ∣ Δ),
          if P_r ℓ k m' r_sf then
            (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
              (jacobiSym (((seamPhi v₁ v₂ p₁).1 / (g : ℤ)) * ((seamPhi v₁ v₂ p₂).1 / (g : ℤ))) r_sf : ℂ)
          else 0‖ ≤
        (if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * (W_max * M_τ) := by
    intro ℓ hℓ k hk m' hm'
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
          (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e + 1) * g) ∣ Δ),
        ‖if P_r ℓ k m' r_sf then
          (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
            (jacobiSym (((seamPhi v₁ v₂ p₁).1 / (g : ℤ)) * ((seamPhi v₁ v₂ p₂).1 / (g : ℤ))) r_sf : ℂ)
        else 0‖ ≤
        ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * W_max) *
          (if r_sf ∣ Δ then 1 else 0) := by
      intro r_sf hrsf
      have hdvd := (Finset.mem_filter.mp hrsf).2.1
      have dℓ : ℓ ∣ Δ := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _) _) _) hdvd
      have dk : k ∣ Δ := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self k two_ne_zero) (Nat.dvd_lcm_right _ _)) _) _) _) hdvd
      have dm' : m' ∣ Δ := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self m' two_ne_zero) _) _) hdvd
      have dr : r_sf ∣ Δ := dvd_trans (dvd_mul_left _ _) hdvd
      simp only [dℓ, dk, dm', dr, ↓reduceIte, mul_one, one_mul]
      split_ifs with hPr
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hbd := hW_bd ℓ k m' r_sf hℓ hk hm' hrsf hPr
        calc Real.exp _ * ‖(jacobiSym _ r_sf : ℂ)‖ ≤ W_max * 1 :=
              mul_le_mul hbd (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) hW
          _ = W_max := mul_one _
      · simpa using hW
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hnn : 0 ≤ (if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * W_max := by
      have h01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (h01 _) (h01 _)) (h01 _)) hW
    calc _ ≤ ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * W_max) * M_τ :=
          mul_le_mul_of_nonneg_left (hdiv_cnt _) hnn
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  have h01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ ℓ ∈ g.divisors, ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
          ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * (W_max * M_τ)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [norm_mul]; refine (mul_le_mul_of_nonneg_right (norm_moebius_complex_le_one ℓ) (norm_nonneg _)).trans ?_; rw [one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul]; refine (mul_le_mul_of_nonneg_right (norm_moebius_complex_le_one k) (norm_nonneg _)).trans ?_; rw [one_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' hm' => h1 ℓ hℓ k hk m' hm')
    _ ≤ ∑ ℓ ∈ g.divisors, ∑ k ∈ (Finset.Icc 1 B_s).filter Odd,
          ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0)) * (W_max * M_τ ^ 2) := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ => ?_
        have hrew : (∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
            (if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (if m' ∣ Δ then 1 else 0) * (W_max * M_τ)) =
            ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (W_max * M_τ)) *
              ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd, if m' ∣ Δ then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        calc _ ≤ ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (W_max * M_τ)) * M_τ :=
              mul_le_mul_of_nonneg_left (hdiv_cnt _) (mul_nonneg (mul_nonneg (h01 _) (h01 _)) (mul_nonneg hW hMτ))
          _ = _ := by ring
    _ ≤ ∑ ℓ ∈ g.divisors, (if ℓ ∣ Δ then (1 : ℝ) else 0) * (W_max * M_τ ^ 3) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hrew : (∑ k ∈ (Finset.Icc 1 B_s).filter Odd,
            (if ℓ ∣ Δ then (1 : ℝ) else 0) * (if k ∣ Δ then 1 else 0) * (W_max * M_τ ^ 2)) =
            ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (W_max * M_τ ^ 2)) *
              ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, if k ∣ Δ then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        calc _ ≤ ((if ℓ ∣ Δ then (1 : ℝ) else 0) * (W_max * M_τ ^ 2)) * M_τ :=
              mul_le_mul_of_nonneg_left (hdiv_cnt _) (mul_nonneg (h01 _) (by positivity))
          _ = _ := by ring
    _ ≤ W_max * M_τ ^ 4 := by
        rw [← Finset.sum_mul]
        calc _ ≤ M_τ * (W_max * M_τ ^ 3) := mul_le_mul_of_nonneg_right (hdiv_cnt _) (by positivity)
          _ = W_max * M_τ ^ 4 := by ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
