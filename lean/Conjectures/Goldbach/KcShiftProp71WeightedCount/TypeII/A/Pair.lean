import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Tau

/-! Block H-A: the pair bounds behind Lemmas 3.2 and 3.5 (owner KSA).
`tau_sq_prog` is Lemma 3.1 (KcShiftLem31DivisorProgression) for divisors of elements of `A`;
`pair_tau_bound` is the counting step of Lemma 3.5(ii) (one residue class modulo `a/g`);
`pair_tau_bound32` is the counting step of Lemma 3.2 (one residue class modulo `a`). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- Lemma 3.1 for divisors `ℓ` of squarefree `a` with `k` prime factors. -/
lemma tau_sq_prog : ∃ C₃₁ : ℝ, 0 < C₃₁ ∧ ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
    a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
    ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
        ((u.divisors.card : ℝ) ^ 2) ≤
      C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3 := by
  obtain ⟨C, hC, hmain⟩ := Conjectures.Goldbach.KcShiftLem31DivisorProgression
  refine ⟨C, hC, fun T hT a k ℓ hsq hcard hℓ hℓ1 hℓT u₀ => ?_⟩
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h := hmain (T : ℝ) hT3 ℓ hℓ1 hℓT u₀
  rw [Nat.floor_natCast] at h
  refine le_trans h ?_
  have h4 := tau4_le_of_sqf hsq hcard hℓ
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ (T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3 := by positivity
  calc C * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors,
        (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3
      = C * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors,
        (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) * ((T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3) := by
        ring
    _ ≤ C * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ) * Real.log (T : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) hpos
    _ = _ := by ring

lemma emod_eq_of_dvd_sub {u u₀ m : ℤ} (h : m ∣ u - u₀) : u % m = u₀ % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

/-- The counting step of Lemma 3.5(ii): `b u - a l = t N` with `u, l ≤ T`. -/
lemma pair_tau_bound {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (T : ℕ) (hT : 3 ≤ T) (a b k : ℕ) (hasq : Squarefree a) (hacard : a.primeFactors.card = k)
    (hbsq : Squarefree b) (hbcard : b.primeFactors.card = k)
    (haT : (a : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ)) (hbT : (b : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ))
    (t N : ℤ) :
    ∑ u ∈ Finset.Icc 1 T, ∑ l ∈ Finset.Icc 1 T,
        (if (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = t * N then
          (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) ≤
      C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a b : ℝ) *
        ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by
  classical
  set P : ℕ → ℕ → Prop := fun u l => (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = t * N with hP
  have ha0 : a ≠ 0 := hasq.ne_zero
  have hb0 : b ≠ 0 := hbsq.ne_zero
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hRHS : 0 ≤ C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a b : ℝ) *
      ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by positivity
  by_cases hex : ∃ u₀ ∈ Finset.Icc 1 T, ∃ l₀ ∈ Finset.Icc 1 T, P u₀ l₀
  swap
  · push_neg at hex
    have : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
        (if P u l then (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) = 0 :=
      fun u hu l hl => if_neg (hex u hu l hl)
    rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun l hl => this u hu l hl]
    exact hRHS
  obtain ⟨u₀, hu₀, l₀, hl₀, hP₀⟩ := hex
  set g := Nat.gcd a b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  set a₀ := a / g with ha₀
  set b₀ := b / g with hb₀
  have hga : a = g * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hgb : b = g * b₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hgpos
  have ha₀1 : 1 ≤ a₀ := by
    rcases Nat.eq_zero_or_pos a₀ with h | h
    · exfalso; apply ha0; rw [hga, h, mul_zero]
    · exact h
  have hb₀1 : 1 ≤ b₀ := by
    rcases Nat.eq_zero_or_pos b₀ with h | h
    · exfalso; apply hb0; rw [hgb, h, mul_zero]
    · exact h
  have hcopZ : IsCoprime (a₀ : ℤ) (b₀ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  set S₁ := (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (a₀ : ℤ) = (u₀ : ℤ) % (a₀ : ℤ))
  set S₂ := (Finset.Icc 1 T).filter (fun l : ℕ => (l : ℤ) % (b₀ : ℤ) = (l₀ : ℤ) % (b₀ : ℤ))
  have hrel : ∀ u l, P u l → (b₀ : ℤ) * ((u : ℤ) - u₀) = (a₀ : ℤ) * ((l : ℤ) - l₀) := by
    intro u l hPul
    have h1 : (b : ℤ) * (u : ℤ) - (a : ℤ) * (l : ℤ) = (b : ℤ) * (u₀ : ℤ) - (a : ℤ) * (l₀ : ℤ) := by
      rw [hPul, hP₀]
    rw [hga, hgb] at h1
    push_cast at h1
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have : (g : ℤ) * ((b₀ : ℤ) * ((u : ℤ) - u₀)) = (g : ℤ) * ((a₀ : ℤ) * ((l : ℤ) - l₀)) := by
      linear_combination h1
    exact mul_left_cancel₀ hg' this
  have hS : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, P u l → u ∈ S₁ ∧ l ∈ S₂ := by
    intro u hu l hl hPul
    have hr := hrel u l hPul
    refine ⟨Finset.mem_filter.mpr ⟨hu, emod_eq_of_dvd_sub ?_⟩,
      Finset.mem_filter.mpr ⟨hl, emod_eq_of_dvd_sub ?_⟩⟩
    · have : (a₀ : ℤ) ∣ (b₀ : ℤ) * ((u : ℤ) - u₀) := ⟨(l : ℤ) - l₀, hr⟩
      exact hcopZ.dvd_of_dvd_mul_left this
    · have : (b₀ : ℤ) ∣ (a₀ : ℤ) * ((l : ℤ) - l₀) := ⟨(u : ℤ) - u₀, hr.symm⟩
      exact hcopZ.symm.dvd_of_dvd_mul_left this
  have h1 : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, ∀ l' ∈ Finset.Icc 1 T,
      P u l → P u l' → l = l' := by
    intro u _ l _ l' _ h h'
    have : (a : ℤ) * (l : ℤ) = (a : ℤ) * (l' : ℤ) := by
      simp only [hP] at h h'; linarith
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha0
    exact_mod_cast mul_left_cancel₀ ha' this
  have h2 : ∀ u ∈ Finset.Icc 1 T, ∀ u' ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
      P u l → P u' l → u = u' := by
    intro u _ u' _ l _ h h'
    have : (b : ℤ) * (u : ℤ) = (b : ℤ) * (u' : ℤ) := by
      simp only [hP] at h h'; linarith
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0
    exact_mod_cast mul_left_cancel₀ hb' this
  have hG := sum_graph_le (Finset.Icc 1 T) P S₁ S₂ (fun u => (u.divisors.card : ℝ))
    (fun u => Nat.cast_nonneg _) hS h1 h2
  refine le_trans hG ?_
  have ha₀a : a₀ ∣ a := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)
  have hb₀b : b₀ ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)
  have ha₀T : (a₀ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha₀a) haT
  have hb₀T : (b₀ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hb₀b) hbT
  have hs1 := h31 T hT a k a₀ hasq hacard ha₀a ha₀1 ha₀T (u₀ : ℤ)
  have hs2 := h31 T hT b k b₀ hbsq hbcard hb₀b hb₀1 hb₀T (l₀ : ℤ)
  have ha₀R : (a₀ : ℝ) = (a : ℝ) / (g : ℝ) := by
    rw [hga]; push_cast; field_simp
  have hb₀R : (b₀ : ℝ) = (b : ℝ) / (g : ℝ) := by
    rw [hgb]; push_cast; field_simp
  have haR : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbR : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have e1 : (T : ℝ) / (a₀ : ℝ) = (T : ℝ) * (g : ℝ) * (1 / (a : ℝ)) := by
    rw [ha₀R]; field_simp
  have e2 : (T : ℝ) / (b₀ : ℝ) = (T : ℝ) * (g : ℝ) * (1 / (b : ℝ)) := by
    rw [hb₀R]; field_simp
  rw [e1] at hs1
  rw [e2] at hs2
  have : (∑ u ∈ S₁, ((u.divisors.card : ℝ)) ^ 2 + ∑ l ∈ S₂, ((l.divisors.card : ℝ)) ^ 2) / 2 ≤
      (C₃₁ * 8 ^ k * ((T : ℝ) * (g : ℝ) * (1 / (a : ℝ))) * Real.log (T : ℝ) ^ 3 +
        C₃₁ * 8 ^ k * ((T : ℝ) * (g : ℝ) * (1 / (b : ℝ))) * Real.log (T : ℝ) ^ 3) / 2 := by
    exact div_le_div_of_nonneg_right (add_le_add hs1 hs2) (by norm_num)
  refine le_trans this (le_of_eq ?_)
  ring

/-- The counting step of Lemma 3.2: `(u - N)/a = (l - N)/b` a positive integer. -/
lemma pair_tau_bound32 {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (T : ℕ) (hT : 3 ≤ T) (a b k : ℕ) (hasq : Squarefree a) (hacard : a.primeFactors.card = k)
    (hbsq : Squarefree b) (hbcard : b.primeFactors.card = k)
    (haT : (a : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ)) (hbT : (b : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ))
    (N : ℤ) :
    ∑ u ∈ Finset.Icc 1 T, ∑ l ∈ Finset.Icc 1 T,
        (if 0 < (u : ℤ) - N ∧ (a : ℤ) ∣ (u : ℤ) - N ∧ (b : ℤ) ∣ (l : ℤ) - N ∧
            ((u : ℤ) - N) / (a : ℤ) = ((l : ℤ) - N) / (b : ℤ) then
          (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) ≤
      C₃₁ * (8 : ℝ) ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
        ((1 / (a : ℝ) + 1 / (b : ℝ)) / 2) := by
  classical
  set P : ℕ → ℕ → Prop := fun u l => 0 < (u : ℤ) - N ∧ (a : ℤ) ∣ (u : ℤ) - N ∧
    (b : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a : ℤ) = ((l : ℤ) - N) / (b : ℤ) with hP
  have ha0 : a ≠ 0 := hasq.ne_zero
  have hb0 : b ≠ 0 := hbsq.ne_zero
  set S₁ := (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (a : ℤ) = N % (a : ℤ))
  set S₂ := (Finset.Icc 1 T).filter (fun l : ℕ => (l : ℤ) % (b : ℤ) = N % (b : ℤ))
  have hS : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, P u l → u ∈ S₁ ∧ l ∈ S₂ := by
    intro u hu l hl hPul
    exact ⟨Finset.mem_filter.mpr ⟨hu, emod_eq_of_dvd_sub hPul.2.1⟩,
      Finset.mem_filter.mpr ⟨hl, emod_eq_of_dvd_sub hPul.2.2.1⟩⟩
  have h1 : ∀ u ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T, ∀ l' ∈ Finset.Icc 1 T,
      P u l → P u l' → l = l' := by
    intro u _ l _ l' _ h h'
    have e : ((l : ℤ) - N) / (b : ℤ) = ((l' : ℤ) - N) / (b : ℤ) := by rw [← h.2.2.2, h'.2.2.2]
    have e1 := Int.ediv_mul_cancel h.2.2.1
    have e2 := Int.ediv_mul_cancel h'.2.2.1
    have : (l : ℤ) - N = (l' : ℤ) - N := by rw [← e1, ← e2, e]
    exact_mod_cast (sub_left_inj.mp this)
  have h2 : ∀ u ∈ Finset.Icc 1 T, ∀ u' ∈ Finset.Icc 1 T, ∀ l ∈ Finset.Icc 1 T,
      P u l → P u' l → u = u' := by
    intro u _ u' _ l _ h h'
    have e : ((u : ℤ) - N) / (a : ℤ) = ((u' : ℤ) - N) / (a : ℤ) := by rw [h.2.2.2, h'.2.2.2]
    have e1 := Int.ediv_mul_cancel h.2.1
    have e2 := Int.ediv_mul_cancel h'.2.1
    have : (u : ℤ) - N = (u' : ℤ) - N := by rw [← e1, ← e2, e]
    exact_mod_cast (sub_left_inj.mp this)
  have hG := sum_graph_le (Finset.Icc 1 T) P S₁ S₂ (fun u => (u.divisors.card : ℝ))
    (fun u => Nat.cast_nonneg _) hS h1 h2
  refine le_trans hG ?_
  have hs1 := h31 T hT a k a hasq hacard dvd_rfl (Nat.pos_of_ne_zero ha0) haT N
  have hs2 := h31 T hT b k b hbsq hbcard dvd_rfl (Nat.pos_of_ne_zero hb0) hbT N
  have : (∑ u ∈ S₁, ((u.divisors.card : ℝ)) ^ 2 + ∑ l ∈ S₂, ((l.divisors.card : ℝ)) ^ 2) / 2 ≤
      (C₃₁ * 8 ^ k * ((T : ℝ) / (a : ℝ)) * Real.log (T : ℝ) ^ 3 +
        C₃₁ * 8 ^ k * ((T : ℝ) / (b : ℝ)) * Real.log (T : ℝ) ^ 3) / 2 :=
    div_le_div_of_nonneg_right (add_le_add hs1 hs2) (by norm_num)
  refine le_trans this (le_of_eq ?_)
  ring

end KcShiftTII.HA
