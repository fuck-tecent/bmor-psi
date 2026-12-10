import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.TwoLinearSieve
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.WeightTail
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmooth
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A1
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftTailTyp

-- Source: KcOmegaSatheShift.TailSieve by whyself.
section
namespace KcSatheShift

namespace TailSieve

open Finset
open scoped Classical

noncomputable section

theorem le_pow_cardFactors {d q : ℕ} (hd : d ≠ 0) (hq : d.primeFactors.sup id ≤ q) :
    d ≤ q ^ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_lhs => rw [← Nat.prod_primeFactorsList hd]
  apply List.prod_le_pow_length
  intro p hp
  have hp' : p ∈ d.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
  exact le_trans (Finset.le_sup (f := id) hp') hq

theorem le_rpow_of_pair {d q r : ℕ} {X1 : ℝ} (hd : 1 ≤ d) (hdq : (d : ℝ) ≤ (q : ℝ) ^ r)
    (hX : (d : ℝ) * (q : ℝ) ≤ X1) :
    (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hX0 : 0 ≤ X1 := le_trans (mul_nonneg hd0 hq0) hX
  have h1 : (d : ℝ) ^ (r + 1) ≤ X1 ^ r := by
    calc (d : ℝ) ^ (r + 1) = (d : ℝ) ^ r * (d : ℝ) := pow_succ _ _
      _ ≤ (d : ℝ) ^ r * (q : ℝ) ^ r := mul_le_mul_of_nonneg_left hdq (by positivity)
      _ = ((d : ℝ) * (q : ℝ)) ^ r := (mul_pow _ _ _).symm
      _ ≤ X1 ^ r := pow_le_pow_left₀ (mul_nonneg hd0 hq0) hX r
  have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have h2 : (d : ℝ) = ((d : ℝ) ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast hd0 hne).symm
  have h3 : ((d : ℝ) ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) ≤ (X1 ^ r) ^ (((r + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h4 : (X1 ^ r) ^ (((r + 1 : ℕ) : ℝ)⁻¹) = X1 ^ (1 - 1 / ((r : ℝ) + 1)) := by
    rw [← Real.rpow_natCast X1 r, ← Real.rpow_mul hX0]
    congr 1
    push_cast
    field_simp
    ring
  rw [h2]
  exact le_trans h3 (le_of_eq h4)

theorem pos_of_prime_toNat {z : ℤ} (h : Nat.Prime (Int.toNat z)) : 0 < z := by
  by_contra hle
  push Not at hle
  rw [Int.toNat_of_nonpos hle] at h
  exact Nat.not_prime_zero h

theorem fiber_le_two {b σ : ℤ} {d : ℕ} (hσ : σ = 1 ∨ σ = -1) (hd : 1 ≤ d)
    (hbad : ¬ (Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))))
    (F : Finset ℕ) (hF : ∀ q ∈ F, Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))) :
    F.card ≤ 2 := by
  classical
  let φ : ℕ → ℕ := fun q => Int.toNat (b + σ * (d : ℤ) * (q : ℤ))
  have hinj : ∀ s : Finset ℕ, s ⊆ F → Set.InjOn φ (s : Set ℕ) := by
    intro s hs q₁ hq₁ q₂ hq₂ heq
    have hp₁ := (hF q₁ (hs (Finset.mem_coe.mp hq₁))).2
    have hp₂ := (hF q₂ (hs (Finset.mem_coe.mp hq₂))).2
    have hpos₁ := pos_of_prime_toNat hp₁
    have hpos₂ := pos_of_prime_toNat hp₂
    have heqZ : b + σ * (d : ℤ) * (q₁ : ℤ) = b + σ * (d : ℤ) * (q₂ : ℤ) := by
      rw [← Int.toNat_of_nonneg hpos₁.le, ← Int.toNat_of_nonneg hpos₂.le]
      exact congr_arg (fun n : ℕ => (n : ℤ)) heq
    have hse_ne : σ * (d : ℤ) ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
      (Int.natCast_ne_zero.mpr (by omega))
    have hqZ : (q₁ : ℤ) = (q₂ : ℤ) := mul_left_cancel₀ hse_ne (add_left_cancel heqZ)
    exact_mod_cast hqZ
  by_cases hcop : Nat.Coprime d (Int.natAbs b)
  · have hodd : ¬ Even (b * (d : ℤ)) := fun h => hbad ⟨hcop, h⟩
    have hbodd : Odd b := by
      rw [← Int.not_even_iff_odd]; intro hb; exact hodd (hb.mul_right _)
    have hdodd : Odd (d : ℤ) := by
      rw [← Int.not_even_iff_odd]; intro hd'; exact hodd (hd'.mul_left _)
    have hsub : F ⊆ {2} ∪ F.filter (fun q => φ q = 2) := by
      intro q hq
      rcases (hF q hq).1.eq_two_or_odd' with h2 | hqodd
      · exact Finset.mem_union_left _ (by simp [h2])
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, ?_⟩)
        have hp := (hF q hq).2
        have hpos := pos_of_prime_toNat hp
        have hσodd : Odd σ := by rcases hσ with rfl | rfl <;> decide
        have hqoddZ : Odd (q : ℤ) := by exact_mod_cast hqodd
        have hev : Even (b + σ * (d : ℤ) * (q : ℤ)) := hbodd.add_odd ((hσodd.mul hdodd).mul hqoddZ)
        have h2dvd : (2 : ℤ) ∣ ((φ q : ℕ) : ℤ) := by
          simp only [φ]; rw [Int.toNat_of_nonneg hpos.le]; exact even_iff_two_dvd.mp hev
        have h2dvd' : 2 ∣ φ q := by exact_mod_cast h2dvd
        rcases hp.eq_one_or_self_of_dvd 2 h2dvd' with h | h
        · omega
        · exact h.symm
    have hcard2 : (F.filter (fun q => φ q = 2)).card ≤ ({2} : Finset ℕ).card :=
      Finset.card_le_card_of_injOn φ (fun q hq => by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
        simp [hq.2]) (hinj _ (Finset.filter_subset _ _))
    calc F.card ≤ ({2} ∪ F.filter (fun q => φ q = 2)).card := Finset.card_le_card hsub
      _ ≤ ({2} : Finset ℕ).card + (F.filter (fun q => φ q = 2)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := by simp only [Finset.card_singleton] at hcard2 ⊢; omega
      _ = 2 := rfl
  · obtain ⟨l, hl, hld, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hmaps : ∀ q ∈ F, φ q ∈ ({l} : Finset ℕ) := by
      intro q hq
      have hp := (hF q hq).2
      have hpos := pos_of_prime_toNat hp
      have hlZ : (l : ℤ) ∣ b + σ * (d : ℤ) * (q : ℤ) := by
        have h1 : (l : ℤ) ∣ b := Int.natCast_dvd.mpr hlb
        have h2 : (l : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hld
        exact dvd_add h1 (Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 σ) _)
      have hl' : l ∣ φ q := by
        rw [← Int.natCast_dvd_natCast]; simp only [φ]; rw [Int.toNat_of_nonneg hpos.le]; exact hlZ
      rcases hp.eq_one_or_self_of_dvd l hl' with h | h
      · exact absurd h hl.one_lt.ne'
      · simp only [Finset.mem_singleton]; exact h.symm
    have h1 : F.card ≤ ({l} : Finset ℕ).card :=
      Finset.card_le_card_of_injOn φ (fun q hq => hmaps q (Finset.mem_coe.mp hq)) (hinj F le_rfl)
    simp only [Finset.card_singleton] at h1
    omega

theorem rho_nonneg (d : ℕ) :
    0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply Finset.prod_nonneg
  intro p hp
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

def rho (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def PairP (X1 : ℝ) (r : ℕ) (b σ : ℤ) (flat : Bool) (S E : ℕ → Prop) (d q : ℕ) : Prop :=
  1 ≤ d ∧ Nat.Prime q ∧ d.primeFactors.sup id ≤ q ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
    ArithmeticFunction.cardFactors d = r ∧ S d ∧ E d ∧ (flat = true → Squarefree (d * q)) ∧
    Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))

def ysum (X1 : ℝ) (r : ℕ) (S : ℕ → Prop) (w : ℕ → ℝ) (uu : ℝ) : ℝ := by
  classical
  exact ∑ d ∈ Finset.range (Nat.floor X1 + 1),
    if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
    then w d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0

theorem ysum_nonneg (X1 : ℝ) (r : ℕ) (S : ℕ → Prop) (w : ℕ → ℝ) (uu : ℝ) (hw : ∀ d, 0 ≤ w d) :
    0 ≤ ysum X1 r S w uu := by
  classical
  unfold ysum
  apply Finset.sum_nonneg
  intro d _
  split_ifs
  · exact div_nonneg (mul_nonneg (hw d) (sq_nonneg _)) (Nat.cast_nonneg d)
  · exact le_rfl

set_option maxHeartbeats 800000 in
theorem count_le (b σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (X1 : ℝ) (hX1 : 1 < X1) (r : ℕ) (flat : Bool)
    (S E : ℕ → Prop) (uu : ℝ) (w : ℕ → ℝ) (hw_nn : ∀ d, 0 ≤ w d)
    (hw : ∀ d : ℕ, 1 ≤ d → Nat.Coprime d (Int.natAbs b) → Even (b * (d : ℤ)) →
      (flat = true → Squarefree d) → w d = rho d)
    (Ksv : ℝ) (hKsv : 0 ≤ Ksv)
    (hsieve : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) →
      Nat.Coprime d (Int.natAbs b) → Even (b * (d : ℤ)) →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ))))).card : ℝ) ≤
        Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2)
    (hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) → 0 < Real.log (X1 / (d : ℝ)))
    (hE : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) → E d →
      uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))) :
    ((((Finset.range (Nat.floor X1 + 1)) ×ˢ (Finset.range (Nat.floor X1 + 1))).filter
        (fun dq : ℕ × ℕ => PairP X1 r b σ flat S E dq.1 dq.2)).card : ℝ) ≤
      Ksv / (Real.log X1) ^ 2 * X1 * ysum X1 r S w uu +
        2 * (((Finset.range (Nat.floor X1 + 1)).filter
          (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)))).card : ℝ) := by
  classical
  set M := Nat.floor X1
  set Y : ℝ := X1 ^ (1 - 1 / ((r : ℝ) + 1))
  set L1 : ℝ := Real.log X1
  have hX1pos : 0 < X1 := by linarith
  have hL1 : 0 < L1 := Real.log_pos hX1
  let fib : ℕ → Finset ℕ := fun d => (Finset.range (M + 1)).filter (fun q => PairP X1 r b σ flat S E d q)
  have hcard : (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => PairP X1 r b σ flat S E dq.1 dq.2)).card = ∑ d ∈ Finset.range (M + 1), (fib d).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
  let cond : ℕ → Prop := fun d => 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
  let term : ℕ → ℝ := fun d => w d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ)
  have hterm_nn : ∀ d, 0 ≤ term d := fun d =>
    div_nonneg (mul_nonneg (hw_nn d) (sq_nonneg _)) (Nat.cast_nonneg d)
  have hfac_nn : 0 ≤ Ksv / L1 ^ 2 * X1 := by positivity
  have hper : ∀ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) ≤
      Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
        2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0) := by
    intro d _
    by_cases hne : (fib d).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      obtain ⟨hd1, hq0p, hsup, hdq, hΩ, hS, hEd, hflat, _⟩ := (Finset.mem_filter.mp hq0).2
      have hdpow : (d : ℝ) ≤ (q0 : ℝ) ^ r := by
        have h := le_pow_cardFactors (by omega) hsup
        rw [hΩ] at h
        exact_mod_cast h
      have hdY : (d : ℝ) ≤ Y := le_rpow_of_pair hd1 hdpow hdq
      have hlg := hlogpos d hd1 hdY
      have hsupR : (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 :=
        le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) (Nat.cast_nonneg _)) hdq
      have hcond : cond d := ⟨hd1, hS, hΩ, hsupR, hE d hd1 hdY hEd⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true (show 1 ≤ d ∧ (d : ℝ) ≤ Y from ⟨hd1, hdY⟩))]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      by_cases hgood : Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
      · have hsqf : flat = true → Squarefree d := fun hf => (hflat hf).of_mul_left
        have hwd := hw d hd1 hgood.1 hgood.2 hsqf
        have hsub : fib d ⊆ (Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
            Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ)))) := by
          intro q hq
          obtain ⟨_, _, hqp, _, hdq', _, _, _, _, hpp⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hqp, hpp⟩
          rw [le_div_iff₀ hdpos]
          linarith [mul_comm (d : ℝ) (q : ℝ)]
        have h1 : ((fib d).card : ℝ) ≤ Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) (hsieve d hd1 hdY hgood.1 hgood.2)
        have heq : Ksv * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 =
            Ksv / L1 ^ 2 * X1 * term d := by
          have h1 := hlg.ne'
          have h2 := hdpos.ne'
          have h3 : Real.log X1 ≠ 0 := hL1.ne'
          simp only [term, hwd, L1]
          field_simp
        linarith
      · have h2 : (fib d).card ≤ 2 := fiber_le_two hσ hd1 hgood (fib d) (fun q hq => by
          obtain ⟨_, _, hqp, _, _, _, _, _, _, hpp⟩ := Finset.mem_filter.mp hq
          exact ⟨hqp, hpp⟩)
        have h2R : ((fib d).card : ℝ) ≤ 2 := by exact_mod_cast h2
        have := mul_nonneg hfac_nn (hterm_nn d)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) := by
        split_ifs
        · exact mul_nonneg hfac_nn (hterm_nn d)
        · simp
      have h2 : 0 ≤ 2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith
  have hys : ysum X1 r S w uu = ∑ d ∈ Finset.range (M + 1), (if cond d then term d else 0) := by
    simp only [ysum, cond, term, M]
  calc ((((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => PairP X1 r b σ flat S E dq.1 dq.2)).card : ℝ)
      = ∑ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) := by rw [hcard]; push_cast; rfl
    _ ≤ ∑ d ∈ Finset.range (M + 1), (Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
        2 * (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0)) := Finset.sum_le_sum hper
    _ = Ksv / L1 ^ 2 * X1 * ysum X1 r S w uu +
        2 * (((Finset.range (M + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, hys]

set_option maxHeartbeats 1000000 in

theorem sieve_unif : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ K4 : ℝ, 1 ≤ K4 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let Sstar : ℝ := 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let varpi : ℕ := if Even b then 0 else 1
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
        let m : ℝ := L2 - sb
        let rho' : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho' d else 0
        let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
        ∀ r' : ℕ, (r':ℝ) ≤ R * m →
        let r : ℕ := r' + varpi
        let j : ℕ := r + 1
        let T : ℝ := m^r' / (Nat.factorial r' : ℝ)
        ∀ X1 u0 : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u0 → u0 ≤ L^(1/2:ℝ) →
          let Mx : (ℕ → ℝ) → (ℕ → Prop) → ℝ := fun w S => ∑ d ∈ Finset.range (Nat.floor (x^(r:ℝ)) + 1), if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p:ℝ) ≤ x) then w d / (d:ℝ) else 0
          ∀ flat : Bool, (flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
          let w : ℕ → ℝ := if flat = true then rfl else rfun
          let Npairs : (ℕ → Prop) → (ℕ → Prop) → ℕ := fun S E =>
            (((Finset.range (Nat.floor X1 + 1)) ×ˢ (Finset.range (Nat.floor X1 + 1))).filter (fun dq : ℕ × ℕ =>
              1 ≤ dq.1 ∧ Nat.Prime dq.2 ∧ dq.1.primeFactors.sup id ≤ dq.2 ∧ (dq.1:ℝ) * (dq.2:ℝ) ≤ X1 ∧
              ArithmeticFunction.cardFactors dq.1 = r ∧ S dq.1 ∧ E dq.1 ∧
              (flat = true → Squarefree (dq.1 * dq.2)) ∧
              Nat.Prime (Int.toNat (b + σ * (dq.1:ℤ) * (dq.2:ℤ))))).card
          ∀ S : ℕ → Prop,
            ((Npairs S (fun _ => True) : ℝ) ≤
              20 * Sstar * X1 / L^2 * (u0^2 * Mx w S + K4 * u0^2 * Real.exp (-u0) * T) +
                2 * (j:ℝ) * X1 ^ (1 - 1/(j:ℝ))) ∧
            ((Npairs S (fun d => X1 ^ (1 - 1/u0) < (d:ℝ)) : ℝ) ≤
              20 * K4 * Sstar * X1 / L^2 * u0^2 * Real.exp (-u0) * T +
                2 * (j:ℝ) * X1 ^ (1 - 1/(j:ℝ)))) := by
  classical
  intro R hR
  obtain ⟨K4, hK4, x0', hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail R hR
  obtain ⟨X0, hX0⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 one_pos
  set A : ℝ := Real.log (max X0 2) with hA_def
  have hA : 0 < A := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 2 * A * (R * Real.log L + 2) ≤ L := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * A * R) by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop (8 * A), Filter.eventually_ge_atTop 1] with L hL hL8 hL1
    have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_of_nonneg hlog_nn, id, Real.norm_of_nonneg (by linarith)] at hL
    have h2 : 2 * A * R * Real.log L ≤ L / 2 := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * A * R by positivity)
      have heq : 2 * A * R * (1 / (4 * A * R) * L) = L / 2 := by field_simp; ring
      linarith
    nlinarith
  obtain ⟨Lth, hLth⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 4))
  refine ⟨K4, hK4, max x0' (Real.exp Lth), ?_⟩
  intro x hx L L2 b hb hbx σ hσ C₂ Sstar varpi sb m rho' rfun rflt r' hr' r j T X1 u0 hX1lo hX1hi
    hu0lo hu0hi Mx flat hflat w Npairs S
  have hx' : x0' ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp Lth ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨⟨hfl1, hfl2⟩, hgen⟩ := hWT x hx' b hb hbx r' hr' X1 u0 hX1lo hX1hi hu0lo hu0hi S 2 (Or.inr rfl)
  clear hWT
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLge : Lth ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at this
  obtain ⟨hLbig, hL4⟩ := hLth L hLge
  have hLpos : 0 < L := by linarith
  have hx1 : 1 < x := (Real.log_pos_iff hxpos.le).mp hLpos
  have hsb : 0 ≤ sb := Finset.sum_nonneg (fun p _ => by positivity)
  have hL2pos : 0 < L2 := Real.log_pos (by linarith)
  have hj : (j : ℝ) ≤ R * L2 + 2 := by
    have hvarpi : (varpi : ℝ) ≤ 1 := by
      simp only [varpi]; split_ifs <;> norm_num
    have hr'm : (r' : ℝ) ≤ R * L2 := le_trans hr' (by
      have : m ≤ L2 := by simp only [m]; linarith
      exact mul_le_mul_of_nonneg_left this hR.le)
    simp only [j, r]; push_cast; linarith
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by simp only [j]; push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hjcast : (j : ℝ) = (r : ℝ) + 1 := by simp only [j]; push_cast; ring
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by positivity) hX1lo
  have hL1ge : L / 2 ≤ Real.log X1 := by
    have := Real.log_le_log (by positivity) hX1lo
    rw [Real.log_rpow hxpos] at this
    simp only [L]; linarith
  have hL1pos : 0 < Real.log X1 := by linarith
  have hX1gt1 : 1 < X1 := by
    by_contra h; push Not at h
    have := Real.log_le_log hX1pos h
    rw [Real.log_one] at this; linarith
  have hAj : A ≤ Real.log X1 / ((r : ℝ) + 1) := by
    rw [← hjcast, le_div_iff₀ (by linarith)]
    have h1 : A * (j : ℝ) ≤ A * (R * L2 + 2) := mul_le_mul_of_nonneg_left hj hA.le
    have h2 : 2 * A * (R * L2 + 2) ≤ L := hLbig
    linarith
  have hlogd : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) →
      Real.log X1 / ((r : ℝ) + 1) ≤ Real.log (X1 / (d : ℝ)) := by
    intro d hd hdY
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := Real.log_le_log hdpos hdY
    rw [Real.log_rpow hX1pos] at h1
    rw [Real.log_div hX1pos.ne' hdpos.ne']
    have heq : Real.log X1 / ((r : ℝ) + 1) = Real.log X1 - (1 - 1 / ((r : ℝ) + 1)) * Real.log X1 := by
      field_simp; ring
    linarith
  have hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) →
      0 < Real.log (X1 / (d : ℝ)) := fun d hd hdY => lt_of_lt_of_le hA (le_trans hAj (hlogd d hd hdY))
  have hsieve : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((r : ℝ) + 1)) →
      Nat.Coprime d (Int.natAbs b) → Even (b * (d : ℤ)) →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + σ * (d : ℤ) * (q : ℤ))))).card : ℝ) ≤
        ((4 + 1) * Sstar) * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
    intro d hd hdY hcop heven
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlg := le_trans hAj (hlogd d hd hdY)
    have hXd : X0 ≤ X1 / (d : ℝ) := by
      have hmpos : 0 < max X0 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have := (Real.log_le_log_iff hmpos (by positivity)).mp hlg
      exact le_trans (le_max_left _ _) this
    exact hX0 (X1 / (d : ℝ)) hXd d b σ hd hb hcop heven hσ
  have hrf : ∀ d, 0 ≤ rfun d := by
    intro d
    have hr0 : 0 ≤ rho' d := rho_nonneg d
    simp only [rfun]
    split_ifs
    · exact hr0
    · exact le_rfl
  have hw_nn : ∀ d, 0 ≤ w d := by
    intro d
    cases flat
    · show 0 ≤ rfun d
      exact hrf d
    · show 0 ≤ (if Squarefree d then 1 else 0) * rfun d
      exact mul_nonneg (by split_ifs <;> norm_num) (hrf d)
  have hw : ∀ d : ℕ, 1 ≤ d → Nat.Coprime d (Int.natAbs b) → Even (b * (d : ℤ)) →
      (flat = true → Squarefree d) → w d = rho d := by
    intro d _ hcop heven hsq
    have hrfd : rfun d = rho d := by
      simp only [rfun]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro hcop heven))]
      rfl
    cases flat
    · show rfun d = _
      exact hrfd
    · show (if Squarefree d then 1 else 0) * rfun d = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hsq rfl)), one_mul, hrfd]
  have hSstar : 0 ≤ Sstar := by
    have hC2 : 0 ≤ C₂ := by
      show 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
      exact tprod_nonneg (fun p : ℕ => show (0:ℝ) ≤ (if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) by
        split_ifs with hp
        · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
            rw [div_le_one (by nlinarith)]; nlinarith
          linarith
        · norm_num)
    have := rho_nonneg (Int.natAbs b)
    exact mul_nonneg (by positivity) this
  have hKsv : 0 ≤ (4 + 1) * Sstar := by positivity
  set Y : ℝ := X1 ^ (1 - 1 / ((r : ℝ) + 1)) with hY_def
  have hY0 : 0 ≤ Y := by positivity
  have hcardD : (((Finset.range (Nat.floor X1 + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) ≤ Y := by
    have hsub : (Finset.range (Nat.floor X1 + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y) ⊆
        Finset.Icc 1 (Nat.floor Y) := by
      intro d hd
      obtain ⟨_, hd1, hdY⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdY⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hY0)
  have hjY : 2 * (((Finset.range (Nat.floor X1 + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) ≤
      2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) := by
    rw [hjcast]
    have : Y ≤ ((r : ℝ) + 1) * Y := by nlinarith
    rw [← hY_def]; nlinarith
  have hWT1 : ysum X1 r S w 1 ≤ u0 ^ 2 * Mx w S + K4 * u0 ^ 2 * Real.exp (-u0) * T := by
    cases flat
    · have hdiv : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b := by
        rcases hflat with h | h
        · exact absurd h (by decide)
        · exact h
      exact (hgen hdiv).2
    · exact hfl2
  have hWT2 : ysum X1 r S w u0 ≤ K4 * u0 ^ 2 * Real.exp (-u0) * T := by
    cases flat
    · have hdiv : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b := by
        rcases hflat with h | h
        · exact absurd h (by decide)
        · exact h
      exact (hgen hdiv).1
    · exact hfl1
  have hfac : (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 ≤ 20 * Sstar * X1 / L ^ 2 := by
    have hL1sq : L ^ 2 / 4 ≤ (Real.log X1) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hL1ge 2
      have he : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
      linarith
    have h1 : 1 / (Real.log X1) ^ 2 ≤ 4 / L ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hSX : 0 ≤ 5 * Sstar * X1 := by positivity
    calc (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 = 5 * Sstar * X1 * (1 / (Real.log X1) ^ 2) := by ring
      _ ≤ 5 * Sstar * X1 * (4 / L ^ 2) := mul_le_mul_of_nonneg_left h1 hSX
      _ = 20 * Sstar * X1 / L ^ 2 := by ring
  have hcnt : ∀ (E : ℕ → Prop) (uu : ℝ), (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y → E d →
      uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))) →
      (Npairs S E : ℝ) ≤ (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 * ysum X1 r S w uu +
        2 * (((Finset.range (Nat.floor X1 + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) := by
    intro E uu hE
    have := count_le b σ hσ X1 hX1gt1 r flat S E uu w hw_nn hw ((4 + 1) * Sstar) hKsv hsieve
      hlogpos hE
    convert this using 3
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  refine ⟨?_, ?_⟩
  · have hE : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y → (fun _ => True) d →
        (1 : ℝ) ≤ Real.log X1 / Real.log (X1 / (d : ℝ)) := by
      intro d hd hdY _
      have hlg := hlogpos d hd hdY
      rw [le_div_iff₀ hlg, one_mul]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      rw [Real.log_div hX1pos.ne' hdpos.ne']
      have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
      linarith
    have h1 := hcnt (fun _ => True) 1 hE
    have hys := ysum_nonneg X1 r S w 1 hw_nn
    have h2 : (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 * ysum X1 r S w 1 ≤
        20 * Sstar * X1 / L ^ 2 * (u0 ^ 2 * Mx w S + K4 * u0 ^ 2 * Real.exp (-u0) * T) :=
      mul_le_mul hfac hWT1 hys (by positivity)
    linarith
  · have hE : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y → (fun d : ℕ => X1 ^ (1 - 1 / u0) < (d : ℝ)) d →
        u0 ≤ Real.log X1 / Real.log (X1 / (d : ℝ)) := by
      intro d hd hdY hlt
      have hlg := hlogpos d hd hdY
      rw [le_div_iff₀ hlg]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have h1 := Real.log_lt_log (by positivity) hlt
      rw [Real.log_rpow hX1pos] at h1
      rw [Real.log_div hX1pos.ne' hdpos.ne']
      have hu0pos : 0 < u0 := by linarith
      have h2 : u0 * ((1 - 1 / u0) * Real.log X1) = u0 * Real.log X1 - Real.log X1 := by
        field_simp
      nlinarith
    have h1 := hcnt (fun d : ℕ => X1 ^ (1 - 1 / u0) < (d : ℝ)) u0 hE
    have hys := ysum_nonneg X1 r S w u0 hw_nn
    have h2 : (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 * ysum X1 r S w u0 ≤
        20 * Sstar * X1 / L ^ 2 * (K4 * u0 ^ 2 * Real.exp (-u0) * T) :=
      mul_le_mul hfac hWT2 hys (by positivity)
    have h3 : 20 * Sstar * X1 / L ^ 2 * (K4 * u0 ^ 2 * Real.exp (-u0) * T) =
        20 * K4 * Sstar * X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) * T := by ring
    linarith

end

end TailSieve

end KcSatheShift

end

-- Source: KcOmegaSatheShift.TailU by whyself.
section
namespace KcSatheShift

namespace Tail

noncomputable section

open Finset Filter
open scoped Classical

def wb (flat : Bool) (b : ℤ) : ℕ → ℝ :=
  if flat = true then (fun d => (if Squarefree d then 1 else 0) *
    (if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0))
  else (fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0)

lemma wb_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ wb flat b d := by
  have hρ : 0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg
    intro p hp
    have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  unfold wb
  cases flat <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith [hρ]

lemma H_eq_sieve (b : ℤ) (x r' : ℕ) :
    ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (x : ℝ) / Real.log (x : ℝ) ^ 2 *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) = Hstar b x r' := by
  rw [Hstar, Sb, mb, sb, C2]
  field_simp

lemma Sstar_sieve_nonneg (b : ℤ) :
    0 ≤ (2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have := Sb_nonneg b
  simpa only [Sb, C2] using this

lemma u4_arith {c NP SS x L MX TT K3 K4 H ε η OT : ℝ}
    (h1 : c ≤ NP + OT)
    (h2 : NP ≤ 20 * SS * (2 * η * x) / L ^ 2 * (2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT) +
      OT)
    (h3 : MX ≤ K3 * TT) (h5 : SS * x / L ^ 2 * TT = H) (hOT : 2 * OT ≤ ε * H)
    (hSS : 0 ≤ SS) (hx : 0 ≤ x) (hTT : 0 ≤ TT) (hη : 0 ≤ η) (_hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    c ≤ (160 * (K3 + K4) * η + ε) * H := by
  set A : ℝ := SS * x / L ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have he : Real.exp (-2) ≤ 1 := by
    have := Real.exp_le_exp.mpr (show (-2 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hin : 2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT ≤ 4 * (K3 + K4) * TT := by
    have hK4e : K4 * Real.exp (-2) * TT ≤ K4 * TT := by
      have := mul_le_mul_of_nonneg_left he hK4; nlinarith
    nlinarith
  have hfac : 20 * SS * (2 * η * x) / L ^ 2 = 40 * η * A := by rw [hA]; ring
  rw [hfac] at h2
  have hmul : 40 * η * A * (2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT) ≤
      160 * (K3 + K4) * η * H := by
    have := mul_le_mul_of_nonneg_left hin (show 0 ≤ 40 * η * A by positivity)
    have hrw : 40 * η * A * (4 * (K3 + K4) * TT) = 160 * (K3 + K4) * η * H := by
      rw [← h5, hA]; ring
    linarith
  have hgoal : (160 * (K3 + K4) * η + ε) * H = 160 * (K3 + K4) * η * H + ε * H := by ring
  rw [hgoal]
  linarith

set_option maxHeartbeats 1200000 in
theorem u4_proof : U4Stmt := by
  intro b hb flat R hR hRC k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  refine ⟨1, one_pos, 160 * (K3 + K4), by linarith, ?_⟩
  intro η hη hη4 lam _ _ ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm R (κ + 2) (ε * C2 / 2) hR (by positivity) (by positivity)
  have hconst_lim : Tendsto (fun x : ℕ => (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) atTop atTop := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (κ + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [Filter.tendsto_atTop]
    intro M
    have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h1.and (eventually_ge_atTop (3 : ℝ)))).and
      (h2.eventually (eventually_ge_atTop M))
    filter_upwards [hev] with x ⟨⟨ho, hx3r⟩, hxM⟩
    have hxpos : 0 < (x : ℝ) := by linarith
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hl0 : 0 ≤ Real.log (x : ℝ) := hLpos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at ho
    have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hpow_pos : 0 < Real.log (x : ℝ) ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hl0, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    have hmul : M * Real.log (x : ℝ) ^ (κ + 2) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      by_cases hM0 : 0 ≤ M
      · exact mul_le_mul hxM ho hpow_pos.le (by positivity)
      · push Not at hM0
        have : M * Real.log (x : ℝ) ^ (κ + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0.le hpow_pos.le
        have : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
    linarith
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp (hconst_lim.eventually_ge_atTop
    (((Int.natAbs b : ℝ) + 1) / (ε * C2 / 2)))
  obtain ⟨x5, hx5⟩ := ev_log_ge 4
  set Xmin : ℝ := max (max x0_s x0_m) (max ((Int.natAbs b : ℝ) / η) (max (1 / (4 * η ^ 2)) (max (Int.natAbs b : ℝ) 4)))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hL4 : 4 ≤ Real.log (x : ℝ) := hx5 x hx5'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : (Int.natAbs b : ℝ) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hx_η2 : 1 / (4 * η ^ 2) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hb_le_ηx : (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega

  set X1 : ℝ := 2 * η * (x : ℝ) with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (x : ℝ) ≤ (2 * η * (x : ℝ)) ^ 2 := by
      have h1 : 1 ≤ (4 * η ^ 2) * (x : ℝ) := by
        have := (div_le_iff₀ (show 0 < 4 * η ^ 2 by positivity)).mp hx_η2; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hxpos.le
      nlinarith
    calc Real.sqrt (x : ℝ) ≤ Real.sqrt ((2 * η * (x : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = X1 := Real.sqrt_sq (by positivity)
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; nlinarith
  have hu0_hi : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL4
  have hsu1 := (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 2 hX1_lo hX1_hi le_rfl
    hu0_hi flat hflat' (fun _ => True)).1
  rw [hrj] at hsu1

  have hD1 : (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1)).filter
        (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)),
      if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1)
      then wb flat b d / (d : ℝ) else 0) ≤ K3 * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    have h := hms (x : ℝ) hx_m b hb hbx r' (by exact hr'm)
    cases flat with
    | true => exact h.1
    | false =>
      have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := RCond_dvd_mid hRC
      exact (h.2.2.2 hdiv).1

  set S0 := (Pset flat b j x).filter (fun p => bad4 flat η lam (lam0Of x) (BOf x) k b x j p) with hS0
  set S_sm := S0.filter (fun p => p ≤ Int.natAbs b) with hSsm
  set S_gt := S0.filter (fun p => Int.natAbs b < p) with hSgt
  have hcard_split : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + ((Int.natAbs b : ℝ) + 1) := by
    have hcov : S0 ⊆ S_gt ∪ S_sm := by
      intro p hp
      by_cases h : Int.natAbs b < p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsm_sub : S_sm ⊆ Finset.range (Int.natAbs b + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
    have hsm_card : S_sm.card ≤ Int.natAbs b + 1 :=
      (Finset.card_le_card hsm_sub).trans (by simp)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : S0.card ≤ S_gt.card + (Int.natAbs b + 1) := by omega
    exact_mod_cast h2
  have hj2 : 2 ≤ j := by omega
  have hSgt_le : (S_gt.card : ℝ) ≤ ((((Finset.range (Nat.floor X1 + 1)) ×ˢ
      (Finset.range (Nat.floor X1 + 1))).filter (fun dq : ℕ × ℕ =>
        1 ≤ dq.1 ∧ Nat.Prime dq.2 ∧ dq.1.primeFactors.sup id ≤ dq.2 ∧
        (dq.1 : ℝ) * (dq.2 : ℝ) ≤ X1 ∧
        ArithmeticFunction.cardFactors dq.1 = r' + (if Even b then 0 else 1) ∧
        True ∧ True ∧ (flat = true → Squarefree (dq.1 * dq.2)) ∧
        Nat.Prime (Int.toNat (b + 1 * (dq.1 : ℤ) * (dq.2 : ℤ))))).card : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt : Int.natAbs b < p := hp1.2
      have hpη : (p : ℝ) < η * (x : ℝ) := hp0.2
      obtain ⟨_, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec hp0.1 hj2
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hsnX1 : (shiftNat b p : ℝ) ≤ X1 := by
        have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        rw [hX1def]; linarith
      have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) ≤ X1 := by
        have : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast heq
        linarith
      have he_le : cofE b p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith)
      have hq_le : Pplus (shiftNat b p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
        nlinarith)
      have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
        have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at h3
        linarith [h3, hsnZ]
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, heqR, by rw [hrj']; exact hΩe,
        trivial, trivial, fun hf => by rw [heq]; exact hsq hf, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
      obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
      simp only [Prod.mk.injEq] at hpq
      have hsn_eq : shiftNat b p = shiftNat b q := by
        rw [← heqp, ← heqq, hpq.1, hpq.2]
      exact shiftNat_injOn b hp1.2 hq1.2 hsn_eq

  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx3 x hx3' j (by omega) hjR2
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hexp0 : 0 ≤ 1 - 1 / (j : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hj1R
  have hX1_2x : X1 ≤ 2 * (x : ℝ) := by rw [hX1def]; nlinarith
  have hpow_le : X1 ^ (1 - 1 / (j : ℝ)) ≤ (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hX1_2x hexp0
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hO2 : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ (ε / 4) * Hstar b x r' := by
    calc 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ))
        ≤ 2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (ε * C2 / 2) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2)) := hO
      _ = (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 4) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  have hconst_le : ((Int.natAbs b : ℝ) + 1) ≤ (ε / 4) * Hstar b x r' := by
    have h4 := hx4 x hx4'
    rw [div_le_iff₀ (by positivity)] at h4
    have hstep : (Int.natAbs b : ℝ) + 1 ≤
        (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
      rw [← hκe]; linarith
    exact le_trans hstep (mul_le_mul_of_nonneg_left hHlow (by positivity))
  have hMx : (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1),
      if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1) ∧
          (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
      then wb flat b d / (d : ℝ) else 0) ≤ K3 * (mb b x ^ r' / (Nat.factorial r' : ℝ)) :=
    le_trans (Mx_le_D (x : ℝ) (by linarith) _ (wb flat b) (wb_nonneg flat b)) hD1
  have hm0 : 0 ≤ mb b x := le_trans (by positivity) hm
  have hTT0 : 0 ≤ (Real.log (Real.log (x : ℝ)) -
      ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := by
    have : 0 ≤ Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) := by
      simpa only [mb, sb] using hm0
    exact div_nonneg (pow_nonneg this _) (by positivity)
  set OT : ℝ := max ((Int.natAbs b : ℝ) + 1) (2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ))) with hOTdef
  have hOT2 : 2 * OT ≤ ε * Hstar b x r' := by
    have : OT ≤ (ε / 4) * Hstar b x r' := max_le hconst_le hO2
    linarith
  have h1' : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + OT := by
    have : ((Int.natAbs b : ℝ) + 1) ≤ OT := le_max_left _ _
    linarith
  have h2' : (S_gt.card : ℝ) ≤ 20 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (2 * η * (x : ℝ)) / Real.log (x : ℝ) ^ 2 *
      (2 ^ 2 * (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1),
          if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1) ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
          then wb flat b d / (d : ℝ) else 0) +
        K4 * 2 ^ 2 * Real.exp (-2) *
          ((Real.log (Real.log (x : ℝ)) -
            ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
            (Nat.factorial r' : ℝ))) + OT := by
    have hOT_r : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ OT := le_max_right _ _
    dsimp only at hsu1
    have hwb_id : (if flat = true then fun d : ℕ => (if Squarefree d then (1 : ℝ) else 0) *
        (if d.Coprime (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
          ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0)
      else fun d : ℕ => if d.Coprime (Int.natAbs b) ∧ Even (b * (d : ℤ)) then
          ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0) =
      wb flat b := rfl
    refine le_trans (le_trans hSgt_le (le_trans (le_of_eq ?_) hsu1)) ?_
    · congr 2; ext dq; simp only [Finset.mem_filter]
    · refine add_le_add (le_of_eq ?_) hOT_r
      rw [hX1def, hwb_id]
      congr 3
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> rfl
  exact u4_arith h1' h2' (by simpa only [mb, sb] using hMx) (H_eq_sieve b x r') hOT2
    (Sstar_sieve_nonneg b) hxpos.le hTT0 hη.le (by linarith) (by linarith)

set_option maxHeartbeats 1200000 in
theorem u3_proof : U3Stmt := by
  intro b hb flat R hR hRC k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  refine ⟨1, one_pos, 5 * K4, by linarith, ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm R (κ + 2) (ε * C2) hR (by positivity) (by positivity)
  have hpow_o := (isLittleO_log_rpow_rpow_atTop (κ + 2) hl0).bound
    (show (0 : ℝ) < ε * C2 / 2 by positivity)
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp (htx.eventually (hpow_o.and (eventually_ge_atTop (1 : ℝ))))
  obtain ⟨x5, hx5⟩ := ev_log_ge ((1 / (3 * lam)) ^ 2)
  set Xmin : ℝ := max x0_s (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x5 (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hLlam : (1 / (3 * lam)) ^ 2 ≤ Real.log (x : ℝ) := hx5 x hx5'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_max_left _ _) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega
  set X1 : ℝ := 2 * (x : ℝ) with hX1def
  set u0 : ℝ := 1 / (3 * lam) with hu0def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    have : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
      calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    rw [hX1def]; linarith
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; linarith
  have hu0_lo : 2 ≤ u0 := by rw [hu0def, le_div_iff₀ (by positivity)]; linarith
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u0 = Real.sqrt (u0 ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLlam
  have hsu2 := (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 u0 hX1_lo hX1_hi
    hu0_lo hu0_hi flat hflat' (fun _ => True)).2
  rw [hrj] at hsu2

  set S0 := (Pset flat b j x).filter (fun p => bad3 flat η lam (lam0Of x) (BOf x) k b x j p) with hS0
  set SA := S0.filter (fun p => (shiftNat b p : ℝ) ≤ X1 ^ (1 - lam)) with hSA
  set SB := S0.filter (fun p => X1 ^ (1 - lam) < (shiftNat b p : ℝ)) with hSB
  have hcard : (S0.card : ℝ) ≤ (SA.card : ℝ) + (SB.card : ℝ) := by
    have hcov : S0 ⊆ SA ∪ SB := by
      intro p hp
      by_cases h : (shiftNat b p : ℝ) ≤ X1 ^ (1 - lam)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, not_le.mp h⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.1
    have : (Int.natAbs b : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this
  have hSA_card : (SA.card : ℝ) ≤ X1 ^ (1 - lam) := by
    have h1 : SA.card ≤ Nat.floor (X1 ^ (1 - lam)) := by
      have hcard' := Finset.card_le_card_of_injOn (s := SA)
        (t := Finset.Icc 1 (Nat.floor (X1 ^ (1 - lam)))) (shiftNat b) ?_ ?_
      · simpa using hcard'
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hsn1 := (shiftNat_eq_of_gt (hS0_gt p hp'.1)).2.2.1
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hsn1, Nat.le_floor hp'.2⟩
      · intro p hp q hq hpq
        exact shiftNat_injOn b (hS0_gt p (Finset.mem_filter.mp hp).1)
          (hS0_gt q (Finset.mem_filter.mp hq).1) hpq
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have hj2 : 2 ≤ j := by omega
  have hSB_card : (SB.card : ℝ) ≤ 20 * K4 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) + 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) := by
    refine le_trans ?_ hsu2
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      have hpgt := hS0_gt p hp1.1
      have hqlam : (Pplus (shiftNat b p) : ℝ) ≤ (x : ℝ) ^ lam := hp0.2.2
      obtain ⟨hpx, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec hp0.1 hj2
      obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hsnX1 : (shiftNat b p : ℝ) ≤ X1 := by
        have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
        rw [hX1def]; linarith
      have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by
        exact_mod_cast heq
      have he_gt : X1 ^ (1 - 1 / u0) < (cofE b p : ℝ) := by
        have hqX1 : (Pplus (shiftNat b p) : ℝ) ≤ X1 ^ lam :=
          le_trans hqlam (Real.rpow_le_rpow hxpos.le (by rw [hX1def]; linarith) hl0.le)
        have hX1pos : 0 < X1 := by rw [hX1def]; positivity
        have hX1gt1 : 1 ≤ X1 := by rw [hX1def]; linarith
        have hu0eq : 1 - 1 / u0 = 1 - 3 * lam := by rw [hu0def]; field_simp
        have hprod : X1 ^ (1 - 3 * lam) * X1 ^ lam = X1 ^ (1 - 2 * lam) := by
          rw [← Real.rpow_add hX1pos]; congr 1; ring
        have hle_exp : X1 ^ (1 - 2 * lam) ≤ X1 ^ (1 - lam) :=
          Real.rpow_le_rpow_of_exponent_le hX1gt1 (by linarith)
        have hmul1 : X1 ^ (1 - 1 / u0) * (Pplus (shiftNat b p) : ℝ) ≤ X1 ^ (1 - lam) := by
          rw [hu0eq]
          calc X1 ^ (1 - 3 * lam) * (Pplus (shiftNat b p) : ℝ)
              ≤ X1 ^ (1 - 3 * lam) * X1 ^ lam :=
                mul_le_mul_of_nonneg_left hqX1 (Real.rpow_nonneg hX1pos.le _)
            _ = X1 ^ (1 - 2 * lam) := hprod
            _ ≤ X1 ^ (1 - lam) := hle_exp
        have hqpos : (0 : ℝ) < (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.pos
        have : X1 ^ (1 - 1 / u0) * (Pplus (shiftNat b p) : ℝ) <
            (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) := by linarith [hp1.2]
        exact lt_of_mul_lt_mul_right this hqpos.le
      have he_le : cofE b p ≤ Nat.floor X1 := Nat.le_floor (by
        have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith)
      have hq_le : Pplus (shiftNat b p) ≤ Nat.floor X1 := Nat.le_floor (by
        have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
        nlinarith)
      have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
        have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at h3
        linarith [h3, hsnZ]
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, by linarith, by rw [hrj']; exact hΩe,
        trivial, he_gt, fun hf => by rw [heq]; exact hsq hf, ?_⟩
      rw [hz, Int.toNat_natCast]; exact hpp
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp hp
      have hq1 := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
      obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
      simp only [Prod.mk.injEq] at hpq
      exact shiftNat_injOn b (hS0_gt p hp1.1) (hS0_gt q hq1.1) (by rw [← heqp, ← heqq, hpq.1, hpq.2])

  have hmain_eq : 20 * K4 *
      ((2 * ∏' (p : ℕ), if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) =
      (40 / 9) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by
    have hH := H_eq_sieve b x r'
    have hu : u0 ^ 2 = lam⁻¹ ^ 2 / 9 := by rw [hu0def]; field_simp; ring
    have he : Real.exp (-u0) = Real.exp (-1 / (3 * lam)) := by rw [hu0def, neg_div]
    rw [← hH, hX1def, hu, he, ← hLdef]
    ring
  have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
  have hmain_le : (40 / 9) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' ≤
      5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by
    have : 0 ≤ K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' := by positivity
    linarith
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hSA_err : X1 ^ (1 - lam) ≤ (ε / 2) * Hstar b x r' := by
    obtain ⟨ho, _⟩ := hx4 x hx4'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at ho
    have hX1pow : X1 ^ (1 - lam) ≤ 2 * (x : ℝ) * ((x : ℝ) ^ lam)⁻¹ := by
      rw [hX1def, Real.mul_rpow (by norm_num) hxpos.le, Real.rpow_sub hxpos, Real.rpow_one,
        div_eq_mul_inv]
      have h2le : (2 : ℝ) ^ (1 - lam) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - lam) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h1 := mul_le_mul_of_nonneg_right h2le (by positivity : 0 ≤ (x : ℝ) * ((x : ℝ) ^ lam)⁻¹)
      linarith
    have hLinv : ((x : ℝ) ^ lam)⁻¹ ≤ (ε * C2 / 2) * L ^ (-(κ + 2)) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hxpos _)]
      have hLpow_pos : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
      rw [div_mul_eq_mul_div, one_le_div hLpow_pos]
      linarith
    calc X1 ^ (1 - lam) ≤ 2 * (x : ℝ) * ((x : ℝ) ^ lam)⁻¹ := hX1pow
      _ ≤ 2 * (x : ℝ) * ((ε * C2 / 2) * L ^ (-(κ + 2))) :=
          mul_le_mul_of_nonneg_left hLinv (by positivity)
      _ = (ε / 2) * (2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx3 x hx3' j (by omega) hjR2
  have hO2 : 2 * (j : ℝ) * X1 ^ (1 - 1 / (j : ℝ)) ≤ (ε / 2) * Hstar b x r' := by
    rw [hX1def]
    calc 2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))
        ≤ (ε * C2) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2)) := hO
      _ = (ε / 2) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
  rw [hmain_eq] at hSB_card
  have hgoal : (5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) + ε) * Hstar b x r' =
      5 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) * Hstar b x r' + ε * Hstar b x r' := by ring
  rw [hgoal]
  linarith

lemma u2_arith {c NP SS x L u0 MX K3 K4 TT γ r' H OT : ℝ}
    (h1 : c ≤ NP)
    (h2 : NP ≤ 20 * SS * (2 * x) / L ^ 2 * (u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT) + OT)
    (h3 : MX ≤ K3 * Real.exp (-γ * r') * TT)
    (h5 : SS * x / L ^ 2 * TT = H)
    (hu0 : u0 = 2 + γ * r' / 2)
    (hγr : 0 ≤ γ * r') (hSS : 0 ≤ SS) (hx : 0 ≤ x) (hTT : 0 ≤ TT) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) :
    c ≤ 2880 * (K3 + K4) * Real.exp (-γ * r' / 3) * H + OT := by
  have hpe := poly_exp (γ * r') hγr
  have hexp1 : Real.exp (-γ * r') ≤ Real.exp (-(γ * r' / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-u0) ≤ Real.exp (-(γ * r' / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hu0_pe : u0 ^ 2 * Real.exp (-(γ * r' / 2)) ≤ 72 * Real.exp (-γ * r' / 3) := by
    rw [hu0, show -γ * r' / 3 = -(γ * r' / 3) by ring]; exact hpe
  have hK34 : u0 ^ 2 * (K3 * Real.exp (-γ * r')) + K4 * u0 ^ 2 * Real.exp (-u0) ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) := by
    have h1' := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ K3 * u0 ^ 2 by positivity)
    have h2' := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ K4 * u0 ^ 2 by positivity)
    have h3' := mul_le_mul_of_nonneg_left hu0_pe (by linarith : 0 ≤ K3 + K4)
    nlinarith
  have hinner : u0 ^ 2 * MX + K4 * u0 ^ 2 * Real.exp (-u0) * TT ≤
      72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT := by
    have h1' := mul_le_mul_of_nonneg_left h3 (sq_nonneg u0)
    have h2' := mul_le_mul_of_nonneg_right hK34 hTT
    nlinarith
  set AA : ℝ := SS * x / L ^ 2 with hAA
  have hAA0 : 0 ≤ AA := by positivity
  have hfac : 20 * SS * (2 * x) / L ^ 2 = 40 * AA := by rw [hAA]; ring
  have hstep := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 40 * AA by positivity)
  have hrew : 40 * AA * (72 * (K3 + K4) * Real.exp (-γ * r' / 3) * TT) =
      2880 * (K3 + K4) * Real.exp (-γ * r' / 3) * H := by rw [← h5, hAA]; ring
  rw [hfac] at h2
  linarith

set_option maxHeartbeats 1500000 in
theorem u2_proof : U2Stmt := by
  intro b hb flat R hR hRC k hk
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'def
  have hRpR := lt_pR R
  have hRR' : R < R' := by rw [hR'def]; linarith
  have hR'0 : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0_s, hsu⟩ := TailSieve.sieve_unif R' hR'0
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2 with hRp'def
  have hR'p : R' < Rp' := by have := lt_pR R'; rw [hRp'def]; linarith
  have h1m : 0 < 1 - R' / Rp' := by rw [sub_pos, div_lt_one (by linarith)]; exact hR'p
  set γ : ℝ := min (1 / (40 * (k : ℝ))) (min (1 / 2) (1 - R' / Rp')) with hγdef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by norm_num) h1m)
  have hγ1 : γ ≤ 1 / (40 * (k : ℝ)) := min_le_left _ _
  have hγh : γ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ2 : γ ≤ 1 - R' / Rp' := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨γ, hγ0, 2880 * (k : ℝ) * (K3 + K4) + 1, by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith, ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := Vblk_tp_lower b hb k hk
  obtain ⟨x4, hx4⟩ := oterm R (κ + 2) (ε * C2 / (2 * (k : ℝ))) hR (by positivity) (by positivity)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge (κ + 2) (8 / (ε * C2)) (by positivity) (by positivity)
  obtain ⟨x6, hx6⟩ := ev_log_ge ((1 / lam + 1) ^ 2)

  have hu0_ev : ∀ᶠ L : ℝ in atTop, 2 + R * Real.log L ≤ L ^ (1 / 2 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (2 * (R + 1)) by positivity)
    have hgt := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
      (eventually_ge_atTop (4 : ℝ))
    filter_upwards [ho, hgt, eventually_ge_atTop (1 : ℝ)] with L hLo hLg hL1
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLo
    have h1 : R * Real.log L ≤ (R + 1) * Real.log L := mul_le_mul_of_nonneg_right (by linarith) hlog0
    have h2 : (R + 1) * Real.log L ≤ (R + 1) * (1 / (2 * (R + 1)) * L ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLo (by positivity)
    have h3 : (R + 1) * (1 / (2 * (R + 1)) * L ^ (1 / 2 : ℝ)) = L ^ (1 / 2 : ℝ) / 2 := by field_simp
    linarith
  have hL_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x7, hx7⟩ := eventually_atTop.mp (hL_tend.eventually hu0_ev)
  have h1_ev : ∀ᶠ x : ℕ in atTop, 1 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (κ + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
    have hgt := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually
      (eventually_ge_atTop (2 / (ε * C2)))
    have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htx.eventually (ho.and (hgt.and (eventually_ge_atTop (3 : ℝ))))] with x ⟨hLo, hLg, hx3r⟩
    have hxpos : 0 < (x : ℝ) := by linarith
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hLo
    have hpow_pos : 0 < Real.log (x : ℝ) ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    have hdiv : ε / 4 * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) =
        (ε / 4 * (2 * C2 * (x : ℝ))) / Real.log (x : ℝ) ^ (κ + 2) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]; ring
    rw [hdiv, le_div_iff₀ hpow_pos, one_mul]
    have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 : 1 ≤ (ε / 4) * (2 * C2) * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hLg; linarith
    have h2 := mul_le_mul h1 hLo hpow_pos.le (by positivity)
    calc Real.log (x : ℝ) ^ (κ + 2) = 1 * Real.log (x : ℝ) ^ (κ + 2) := (one_mul _).symm
      _ ≤ ((ε / 4) * (2 * C2) * (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) ^ (1 / 2 : ℝ) := h2
      _ = (ε / 4) * (2 * C2 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ = (ε / 4) * (2 * C2 * (x : ℝ)) := by rw [← hsplit]
  obtain ⟨x8, hx8⟩ := eventually_atTop.mp h1_ev
  set Xmin : ℝ := max (max x0_s x0_m) (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max (max x7 x8) (⌈Xmin⌉₊ + 1))), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) := by
    have : ⌈Xmin⌉₊ ≤ x := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx3 x hx3'
  obtain ⟨hL1, _, hexp_ge⟩ := hx5 x hx5'
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := hx6 x hx6'
  have hu0_bnd : 2 + R * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) ^ (1 / 2 : ℝ) := hx7 x hx7'
  have h1_bnd : 1 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) := hx8 x hx8'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hLpos : 0 < L := by linarith
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < x := by linarith
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη).mp hx_bη; linarith
  set r' := j - 1 - varpi b with hr'def
  have hr'R : (r' : ℝ) ≤ R * L2 := by rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  have hHlow := hH r' hj1 hr'R
  have hm : (R / R') * L2 ≤ mb b x := by
    rw [mb, ← hLdef, ← hL2def]
    have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    linarith
  have hr'm : (r' : ℝ) ≤ R' * mb b x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    calc (r' : ℝ) ≤ R * L2 := hr'R
      _ = R' * ((R / R') * L2) := e1
      _ ≤ R' * mb b x := mul_le_mul_of_nonneg_left hm hR'0.le
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hxlam : (x : ℝ) ^ lam ≤ (x : ℝ) := by
    calc (x : ℝ) ^ lam ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (x : ℝ) := Real.rpow_one _
  set u0 : ℝ := 2 + γ * (r' : ℝ) / 2 with hu0def
  have hu0_lo : 2 ≤ u0 := by
    rw [hu0def]
    have : 0 ≤ γ * (r' : ℝ) := by positivity
    linarith
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : γ * (r' : ℝ) / 2 ≤ R * L2 := by
      have : γ * (r' : ℝ) ≤ (1 / 2) * (R * L2) := mul_le_mul hγh hr'R (Nat.cast_nonneg _) (by norm_num)
      linarith
    linarith
  set X1 : ℝ := 2 * (x : ℝ) with hX1def
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    have : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
      calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    rw [hX1def]; linarith
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by rw [hX1def]; linarith
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := by
    cases flat
    · exact Or.inr (RCond_dvd_mid hRC)
    · exact Or.inl rfl
  have hrj : (r' + if Even b then 0 else 1) + 1 = j := by
    have : (if Even b then 0 else 1) = varpi b := rfl
    omega
  have hrj' : (r' + if Even b then 0 else 1) = j - 1 := by omega

  have hMr : ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b)) →
      γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p →
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((r' + if Even b then 0 else 1 : ℕ) : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = (r' + if Even b then 0 else 1)
        then wb flat b d / (d : ℝ) else 0) ≤
        K3 * Real.exp (-γ * (r' : ℝ)) * (mb b x ^ r' / (Nat.factorial r' : ℝ)) := by
    intro V hV hsum
    have h := hms (x : ℝ) hx_m b hb hbx r' (by exact hr'm)
    cases flat with
    | true => exact h.2.2.1 γ hγ0 hγh V hV (by exact hsum)
    | false =>
      have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := RCond_dvd_mid hRC
      exact (h.2.2.2 hdiv).2.2 γ hγ0 hγ2 V hV (by exact hsum)
  have hsu1 := fun S : ℕ → Prop =>
    (hsu (x : ℝ) hx_s b hb hbx 1 (Or.inl rfl) r' (by exact hr'm) X1 u0 hX1_lo hX1_hi hu0_lo hu0_hi
      flat hflat' S).1

  set S0 := (Pset flat b j x).filter (fun p => bad2 flat η lam lam0 B k b x j p) with hS0
  have hmem : ∀ p ∈ S0, p ≤ x ∧ Nat.Prime p ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j ∧
      (flat = true → Squarefree (shiftNat b p)) ∧ Int.natAbs b < p ∧ ¬ GoodU lam0 b B k p := by
    intro p hp
    rw [hS0, Finset.mem_filter, Pset, Finset.mem_filter, Finset.mem_range] at hp
    have hpgt : Int.natAbs b < p := by
      have : (Int.natAbs b : ℝ) < (p : ℝ) := by linarith [hp.2.1]
      exact_mod_cast this
    exact ⟨by omega, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hpgt, hp.2.2⟩
  have hj2 : 2 ≤ j := by omega
  set A1 := S0.filter (fun p => ¬ Nat.Coprime (cofE b p) (Int.natAbs b))
  set A2 := S0.filter (fun p => ¬ Even (b * (cofE b p : ℤ)))
  set A3 := S0.filter (fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p)
  let Mi : ℕ → Finset ℕ := fun i =>
    S0.filter (fun p => ∀ h, blkA B k i ≤ h → h ≤ blkB B k i → omegaI lam0 b h (cofE b p) = 0)
  set A4 := (Finset.range k).biUnion Mi
  have hcover : S0 ⊆ A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
    intro p hp
    have hng : ¬ GoodU lam0 b B k p := (hmem p hp).2.2.2.2.2
    by_cases h1 : Nat.Coprime (cofE b p) (Int.natAbs b)
    · by_cases h2 : Even (b * (cofE b p : ℤ))
      · by_cases h3 : ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          have h4 : ¬ (∀ i, i < k → ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧
              1 ≤ omegaI lam0 b h (cofE b p)) := fun h => hng ⟨h1, h2, h3, h⟩
          push Not at h4
          obtain ⟨i, hik, hi⟩ := h4
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_range.mpr hik, Finset.mem_filter.mpr
            ⟨hp, fun h ha hc => by have := hi h ha hc; omega⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
  have hcard_split : (S0.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) +
      ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A2 (A3 ∪ A4)
    have h3 := Finset.card_union_le A3 A4
    have h4 : A4.card ≤ ∑ i ∈ Finset.range k, (Mi i).card := Finset.card_biUnion_le
    have htot : S0.card ≤ A1.card + A2.card + A3.card + ∑ i ∈ Finset.range k, (Mi i).card := by omega
    exact_mod_cast htot
  have hA1 : (A1.card : ℝ) = 0 :=
    count_ncop_shift S0 b hb (fun p hp => ⟨(hmem p hp).2.1, (hmem p hp).2.2.2.2.1⟩)
  have hA2 : (A2.card : ℝ) ≤ 1 := by
    refine count_odd_shift S0 b j ?_
      (fun p hp => ⟨(hmem p hp).2.1, (hmem p hp).2.2.2.2.1, (hmem p hp).2.2.1⟩) hj2
    by_cases he : Even b
    · exact Or.inr he
    · left
      have hv1 : varpi b = 1 := by unfold varpi; rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      omega
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
  have hA2_err : (A2.card : ℝ) ≤ (ε / 4) * Hstar b x r' := by
    have h1 : 1 ≤ (ε / 4) * Hstar b x r' := by
      rw [hκe] at h1_bnd
      exact le_trans h1_bnd (mul_le_mul_of_nonneg_left hHlow (by positivity))
    linarith
  have hA3_err : (A3.card : ℝ) ≤ (ε / 4) * Hstar b x r' := by
    have hexp2 : 2 ≤ Real.exp lam0 := by have := Real.add_one_le_exp lam0; linarith
    have hY1 : 1 ≤ Nat.floor (Real.exp lam0) := Nat.le_floor (by push_cast; linarith)
    have hc3 := count_flawed_shift S0 b x lam0 hY1 (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2.2.2.1⟩)
    have hfl_ge : Real.exp lam0 / 2 ≤ (Nat.floor (Real.exp lam0) : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.exp lam0); linarith
    have hxadd : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
    have h1 : (A3.card : ℝ) ≤ 4 * (x : ℝ) / Real.exp lam0 := by
      calc (A3.card : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := hc3
        _ ≤ (2 * (x : ℝ)) / (Real.exp lam0 / 2) :=
            div_le_div₀ (by positivity) hxadd (by positivity) hfl_ge
        _ = 4 * (x : ℝ) / Real.exp lam0 := by ring
    have h2 : 4 * (x : ℝ) / Real.exp lam0 ≤ (ε / 4) * (2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) := by
      have hdiv : 4 * (x : ℝ) / Real.exp lam0 ≤ 4 * (x : ℝ) / (8 / (ε * C2) * L ^ (κ + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      have heq : 4 * (x : ℝ) / (8 / (ε * C2) * L ^ (κ + 2)) =
          (ε / 4) * (2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
        field_simp; ring
      linarith
    rw [hκe] at h2
    exact le_trans (h1.trans h2) (mul_le_mul_of_nonneg_left hHlow (by positivity))

  have hm0 : 0 ≤ mb b x := le_trans (by positivity) hm
  have hTT0 : 0 ≤ (Real.log (Real.log (x : ℝ)) -
      ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := by
    have : 0 ≤ Real.log (Real.log (x : ℝ)) -
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) := by
      simpa only [mb, sb] using hm0
    exact div_nonneg (pow_nonneg this _) (by positivity)
  have hMi : ∀ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    set V := Vblk lam0 b B k i with hVdef
    have hV1 : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b) := by
      intro p hp
      obtain ⟨h, h1, h2, hph⟩ := mem_Vblk lam0 b B k i p hp
      obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith) b h p hph
      have hh1 : 1 ≤ h := le_trans (by unfold blkA; omega) h1
      have hhB : h ≤ B := le_trans h2 (blk_le B k i hk hik)
      have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) := (Finset.mem_filter.mp hph).2.2.2.1
      have hmark : Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) < (x : ℝ) ^ lam := hM h hh1 hhB
      exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple hmark.le) hxlam, hpb⟩
    have hV2 : γ * (mb b x + 2) ≤ ∑ p ∈ V, tpb b p := by
      have hm2 : 0 ≤ mb b x + 2 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right hγ1 hm2) (hVtp i hik)
    set Si : ℕ → Prop := fun e => ∀ p ∈ V, ¬ (p ∣ e)
    have hMrV := hMr V hV1 hV2
    have hsuV := hsu1 Si
    dsimp only at hsuV
    rw [hrj, hX1def] at hsuV
    refine u2_arith ?_ hsuV ?_ (H_eq_sieve b x r') hu0def (by positivity)
      (Sstar_sieve_nonneg b) hxpos.le hTT0 (by linarith) (by linarith)
    · refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
        (fun p => (cofE b p, Pplus (shiftNat b p))) ?_ ?_)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpgt := (hmem p hp'.1).2.2.2.2.1
        obtain ⟨hpx, hpp, he1, hqp, heq, hle, hΩe, hsq⟩ := pair_spec (Finset.mem_filter.mp hp'.1).1 hj2
        obtain ⟨_, hsnZ, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
        have hsn2x : (shiftNat b p : ℝ) ≤ 2 * (x : ℝ) := by
          have : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
          have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
          linarith
        have heqR : (cofE b p : ℝ) * (Pplus (shiftNat b p) : ℝ) = (shiftNat b p : ℝ) := by
          exact_mod_cast heq
        have he_le : cofE b p ≤ Nat.floor (2 * (x : ℝ)) := Nat.le_floor (by
          have hq1 : (1 : ℝ) ≤ (Pplus (shiftNat b p) : ℝ) := by exact_mod_cast hqp.one_lt.le
          nlinarith)
        have hq_le : Pplus (shiftNat b p) ≤ Nat.floor (2 * (x : ℝ)) := Nat.le_floor (by
          have he1R : (1 : ℝ) ≤ (cofE b p : ℝ) := by exact_mod_cast he1
          nlinarith)
        have hz : b + 1 * (cofE b p : ℤ) * (Pplus (shiftNat b p) : ℤ) = (p : ℤ) := by
          have h3 : ((cofE b p * Pplus (shiftNat b p) : ℕ) : ℤ) = ((shiftNat b p : ℕ) : ℤ) := by
            exact_mod_cast heq
          push_cast at h3
          linarith [h3, hsnZ]
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, by omega⟩, he1, hqp, Finset.sup_le hle, by linarith, by rw [hrj']; exact hΩe,
          not_dvd_of_miss lam0 b B k i (cofE b p) he1 hp'.2, trivial,
          fun hf => by rw [heq]; exact hsq hf, ?_⟩
        rw [hz, Int.toNat_natCast]; exact hpp
      · intro p hp q hq hpq
        have hp1 := Finset.mem_filter.mp hp
        have hq1 := Finset.mem_filter.mp hq
        obtain ⟨_, _, _, _, heqp, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hp1.1).1 hj2
        obtain ⟨_, _, _, _, heqq, _, _, _⟩ := pair_spec (Finset.mem_filter.mp hq1.1).1 hj2
        simp only [Prod.mk.injEq] at hpq
        exact shiftNat_injOn b (hmem p hp1.1).2.2.2.2.1 (hmem q hq1.1).2.2.2.2.1
          (by rw [← heqp, ← heqq, hpq.1, hpq.2])
    · have hMx_le := le_trans (Mx_le_Mr (x : ℝ) (by linarith) _ (wb flat b)
        (wb_nonneg flat b) Si V (fun d _ hd => hd)) hMrV
      exact hMx_le
  have hsumMi : ∑ i ∈ Finset.range k, ((Mi i).card : ℝ) ≤
      2880 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        (k : ℝ) * (2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := by
    calc ∑ i ∈ Finset.range k, ((Mi i).card : ℝ)
        ≤ ∑ _i ∈ Finset.range k, (2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
            2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := Finset.sum_le_sum hMi
      _ = (k : ℝ) * (2880 * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
            2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by ring
  have hjR2 : (j : ℝ) ≤ R * L2 + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi b : ℝ) + 1 := by
      have : j = r' + varpi b + 1 := by omega
      rw [this]; push_cast; ring
    have hvp : (varpi b : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
    rw [hjeq]; linarith
  have hO := hx4 x hx4' j (by omega) hjR2
  have hOk : (k : ℝ) * (2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))) ≤ (ε / 2) * Hstar b x r' := by
    have h1 := mul_le_mul_of_nonneg_left hO hkpos.le
    have heq : (k : ℝ) * ((ε * C2 / (2 * (k : ℝ))) * (x : ℝ) * Real.log (x : ℝ) ^ (-(κ + 2))) =
        (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by
      rw [hκe]; field_simp; ring
    rw [heq] at h1
    have h2 : (ε / 4) * (2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) ≤
        (ε / 4) * Hstar b x r' := mul_le_mul_of_nonneg_left hHlow (by positivity)
    have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
    linarith
  have hH0 : 0 ≤ Hstar b x r' := le_trans (by positivity) hHlow
  have hmain_pos : 0 ≤ Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' :=
    mul_nonneg (Real.exp_pos _).le hH0
  show (S0.card : ℝ) ≤ ((2880 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) *
    Hstar b x r'
  have hrew : ((2880 * (k : ℝ) * (K3 + K4) + 1) * Real.exp (-γ * (r' : ℝ) / 3) + ε) * Hstar b x r' =
      2880 * (k : ℝ) * (K3 + K4) * Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' +
        Real.exp (-γ * (r' : ℝ) / 3) * Hstar b x r' + ε * Hstar b x r' := by ring
  rw [hrew]
  linarith

set_option maxHeartbeats 1000000 in
theorem blk1110U_of_parts (h2 : U2Stmt) (h3 : U3Stmt) (h4 : U4Stmt) : Blk1110U := by
  intro b hb flat R hR hRC k hk
  obtain ⟨γ2, hγ2, K2, hK2, H2⟩ := h2 b hb flat R hR hRC k hk
  obtain ⟨_, _, K3, hK3, H3⟩ := h3 b hb flat R hR hRC k hk
  obtain ⟨_, _, K4, hK4, H4⟩ := h4 b hb flat R hR hRC k hk
  refine ⟨γ2, hγ2, K2 + K3 + K4, by linarith only [hK2, hK3, hK4], ?_⟩
  intro η hη hη4 lam hl0 hl1 ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨x2, G2⟩ := H2 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x3, G3⟩ := H3 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x4, G4⟩ := H4 η hη hη4 lam hl0 hl1 (ε / 3) hε3
  obtain ⟨x5, hx5⟩ := Vblk_tp_lower b hb k hk
  obtain ⟨x6, hx6⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x7, hx7⟩ := Hstar_lower b R hR
  refine ⟨max (max (max x2 x3) (max x4 x5)) (max x6 (max x7 4)), ?_⟩
  intro x hx j hj1 hjR
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx4r : 4 ≤ x := by omega
  obtain ⟨hlam4, h4kB, _⟩ := hx5 x hx5'
  have hLb := hx6 x hx6'
  have c2 := G2 x hx2' j hj1 hjR
  have c3 := G3 x hx3' j hj1 hjR
  have c4 := G4 x hx4' j hj1 hjR
  dsimp only
  set r' := j - 1 - varpi b with hr'
  set H := Hstar b x r' with hHdef
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  set L := Real.log (x : ℝ) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hkB : k ≤ B := by omega
  have hmark : Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) < (x : ℝ) ^ lam := hM B (by omega) le_rfl
  have hj2 : 2 ≤ j := by omega
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h := hHl r' hj1 (by rw [hr', rp_cast j (varpi b) hj1]; exact hjR)
    have hC := C2_pos
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := by
      have := Real.rpow_nonneg (Real.log_natCast_nonneg x) (-(R * Real.log (2 * R + 1)) - 2)
      positivity
    linarith only [h, hlow]
  set P := Pset flat b j x with hPdef
  set G1 := P.filter (fun p => p ∈ primesI η x ∧ (x : ℝ) ^ lam < (Pplus (shiftNat b p) : ℝ) ∧
    GoodU lam0 b B k p) with hG1
  set b2 := P.filter (fun p => bad2 flat η lam lam0 B k b x j p)
  set b3 := P.filter (fun p => bad3 flat η lam lam0 B k b x j p)
  set b4 := P.filter (fun p => bad4 flat η lam lam0 B k b x j p)
  have hcover : P ⊆ G1 ∪ (b2 ∪ (b3 ∪ b4)) := by
    intro p hp
    by_cases h4 : (p : ℝ) < η * (x : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h4⟩)))
    · push Not at h4
      by_cases hg : GoodU lam0 b B k p
      · by_cases hq : (x : ℝ) ^ lam < (Pplus (shiftNat b p) : ℝ)
        · obtain ⟨hpx, hpp, _⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ?_, hq, hg⟩)
          unfold primesI
          exact Finset.mem_filter.mpr ⟨hpx, hpp, h4⟩
        · push Not at hq
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hq⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hg⟩))
  have hcard : (P.card : ℝ) ≤ G1.card + b2.card + b3.card + b4.card := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le b2 (b3 ∪ b4)
    have h'' := Finset.card_union_le b3 b4
    have : P.card ≤ G1.card + b2.card + b3.card + b4.card := by omega
    exact_mod_cast this
  have hW1 : ∀ p ∈ G1, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) = 1 := by
    intro p hp
    obtain ⟨hpP, _, hqlam, hcop, hev, hfl, hhit⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, he1, hqp, heq, hle, hΩ, hsq⟩ := pair_spec hpP hj2
    rw [← heq]
    have hgap : ∀ i, i + 1 < k → blkB B k i + 3 ≤ blkA B k (i + 1) := by
      intro i _
      have hw : 3 ≤ B / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      unfold blkA blkB
      have : (i + 1) * (B / k) = i * (B / k) + B / k := by ring
      omega
    have hhit' : ∀ i, i < k → ∃ h ∈ Hn lam0 b B (cofE b p), blkA B k i ≤ h ∧ h ≤ blkB B k i := by
      intro i hi
      obtain ⟨h, h1, h2, h3⟩ := hhit i hi
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h3⟩, h1, h2⟩
      · unfold blkA at h1; omega
      · exact le_trans h2 (blk_le B k i hk hi)
    have htyp := typical_of_blocks lam0 b B (cofE b p) k (blkA B k) (blkB B k) hgap hhit'
    apply Wfun_eq_one flat lam lam0 b B k (j - 1) x (cofE b p) (Pplus (shiftNat b p)) hb
      (by linarith only [hlam4]) hk hkB hmark hqp hqlam (by omega) hle hΩ hcop
    · intro hf; have := hsq hf; rw [← heq] at this; exact this.of_mul_left
    · intro l ⟨i, _, _, hl⟩ hl2
      apply hfl
      have hlp : l.Prime := (Finset.mem_filter.mp hl).2.1
      have hlo : Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (l : ℝ) := (Finset.mem_filter.mp hl).2.2.1
      have hge : Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) :=
        exp_le_mark lam0 (by linarith only [hlam4]) (i - 1)
      refine ⟨l, hlp, lt_of_le_of_lt hge hlo, ?_⟩
      rw [← heq]; exact Dvd.dvd.mul_right hl2 _
    · intro i hi; exact (htyp i (Finset.mem_range.mp hi)).1
  have hG1W : (G1.card : ℝ) ≤ ∑ p ∈ primesI η x, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) := by
    have hsubI : G1 ⊆ primesI η x := fun p hp => (Finset.mem_filter.mp hp).2.1
    calc (G1.card : ℝ) = ∑ p ∈ G1, Wfun flat lam lam0 b B k (j - 1) x (shiftNat b p) := by
          rw [Finset.sum_congr rfl hW1]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubI
          (fun p _ _ => Wfun_nonneg _ _ _ _ _ _ _ _ _)
  rw [piSel_eq]
  unfold errOf
  set a := Real.exp (-γ2 * (r' : ℝ) / 3) with ha
  set d := lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) with hd
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hd0 : 0 ≤ d := by positivity
  have c2' : (b2.card : ℝ) ≤ (K2 * a + ε / 3) * H := c2
  have c3' : (b3.card : ℝ) ≤ (K3 * d + ε / 3) * H := by
    have h := c3
    dsimp only at h
    have he : K3 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = K3 * d := by rw [hd]; ring
    rw [he] at h; exact h
  have c4' : (b4.card : ℝ) ≤ (K4 * η + ε / 3) * H := c4
  have e1 : K2 * a * H ≤ (K2 + K3 + K4) * a * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ ha0
    linarith only [hK3, hK4]
  have e2 : K3 * d * H ≤ (K2 + K3 + K4) * d * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hd0
    linarith only [hK2, hK4]
  have e3 : K4 * η * H ≤ (K2 + K3 + K4) * η * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hη.le
    linarith only [hK2, hK3]
  have hdeq : (K2 + K3 + K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = (K2 + K3 + K4) * d := by
    rw [hd]; ring
  rw [hdeq]
  have hsum_rhs : (K2 * a + ε / 3) * H + (K3 * d + ε / 3) * H + (K4 * η + ε / 3) * H =
      K2 * a * H + K3 * d * H + K4 * η * H + ε * H := by ring
  have hgoal_rhs : ((K2 + K3 + K4) * a + (K2 + K3 + K4) * d + (K2 + K3 + K4) * η + ε) * H =
      (K2 + K3 + K4) * a * H + (K2 + K3 + K4) * d * H + (K2 + K3 + K4) * η * H + ε * H := by ring
  rw [hgoal_rhs]
  linarith only [hcard, hG1W, c2', c3', c4', e1, e2, e3, hsum_rhs]

end

end Tail

theorem blk1110U_proof : Blk1110U :=
  Tail.blk1110U_of_parts Tail.u2_proof Tail.u3_proof Tail.u4_proof

end KcSatheShift

end
