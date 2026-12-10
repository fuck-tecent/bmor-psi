import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaWeightTail

/-!
# Lemma 11.11 of Karalis--Cleveland (v4): a sieve bound uniform in the number of prime factors

Pairs `(d, q)` with `q` prime, `q ≥ P⁺(d)`, `d q ≤ X₁`, `Ω(d) = r` and `b + σ d q` prime are counted
by applying the two-linear-forms sieve (`KcOmegaTwoLinearSieve`, Lemma 5.3(i)) to each `d`
with `e = d`, `X = X₁/d`, and then the weight tail bounds of `KcOmegaWeightTail` (Lemma 11.6).
-/

namespace KcSatheTarget

namespace SieveUnifAux

open Finset
open scoped Classical

noncomputable section

/-- `d ≤ q ^ Ω(d)` when every prime factor of `d` is at most `q`. -/
theorem le_pow_cardFactors {d q : ℕ} (hd : d ≠ 0) (hq : d.primeFactors.sup id ≤ q) :
    d ≤ q ^ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_lhs => rw [← Nat.prod_primeFactorsList hd]
  apply List.prod_le_pow_length
  intro p hp
  have hp' : p ∈ d.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
  exact le_trans (Finset.le_sup (f := id) hp') hq

/-- From `d ≤ q ^ r` and `d q ≤ X₁` we get `d ≤ X₁ ^ (1 - 1/(r+1))`. -/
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

/-- For a bad `d` (not coprime to `b`, or `b d` odd) at most two primes `q` make `b + σ d q` prime. -/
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
  · -- `b d` odd: every odd `q` gives the even prime `2`
    have hodd : ¬ Even (b * (d : ℤ)) := fun h => hbad ⟨hcop, h⟩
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
  · -- a prime `l` divides `d` and `b`: then `b + σ d q = l`
    obtain ⟨l, hl, hld, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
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
      rw [ite_cond_eq_true _ _ (eq_true hcond), ite_cond_eq_true _ _ (eq_true (show 1 ≤ d ∧ (d : ℝ) ≤ Y from ⟨hd1, hdY⟩))]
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

end

end SieveUnifAux

set_option maxHeartbeats 1000000 in
open SieveUnifAux in
/-- Lemma 11.11 of Karalis--Cleveland (v4). `Npairs S E` counts the pairs `(d, q)` with `q` prime,
`q ≥ P⁺(d)`, `d q ≤ X₁`, `Ω(d) = r`, `S d`, `E d` (squarefree case: `d q` squarefree) and
`b + σ d q` a (positive) prime; `j = r + 1`. The objects `m, T, rho, rfun, rfl, Mx` and the constant
`K4` are those of `KcOmegaWeightTail` (Lemma 11.6). The first conclusion is the first assertion of
Lemma 11.11, the second one is its second assertion (pairs with `d > X₁^(1 - 1/u₀)`). -/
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
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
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
  -- `x ≥ e^4 > 1`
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
  -- `L1 = log X1 ≥ L/2`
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
  -- for `1 ≤ d ≤ X1^(1-1/j)`: `log (X1/d) ≥ log X1 / j ≥ A`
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
        ((4 + 1) * Sstar) * SieveUnifAux.rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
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
    have hr0 : 0 ≤ rho' d := SieveUnifAux.rho_nonneg d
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
      (flat = true → Squarefree d) → w d = SieveUnifAux.rho d := by
    intro d _ hcop heven hsq
    have hrfd : rfun d = SieveUnifAux.rho d := by
      simp only [rfun]
      rw [if_pos (And.intro hcop heven)]
      rfl
    cases flat
    · show rfun d = _
      exact hrfd
    · show (if Squarefree d then 1 else 0) * rfun d = _
      rw [if_pos (hsq rfl), one_mul, hrfd]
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
    have := SieveUnifAux.rho_nonneg (Int.natAbs b)
    exact mul_nonneg (by positivity) this
  have hKsv : 0 ≤ (4 + 1) * Sstar := by positivity
  -- the count of the `d` with `1 ≤ d ≤ X1^(1 - 1/j)`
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
  have hfac_nn : 0 ≤ (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 := by positivity
  have hcnt : ∀ (E : ℕ → Prop) (uu : ℝ), (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y → E d →
      uu ≤ Real.log X1 / Real.log (X1 / (d : ℝ))) →
      (Npairs S E : ℝ) ≤ (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 * ysum X1 r S w uu +
        2 * (((Finset.range (Nat.floor X1 + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) := by
    intro E uu hE
    have := SieveUnifAux.count_le b σ hσ X1 hX1gt1 r flat S E uu w hw_nn hw ((4 + 1) * Sstar) hKsv hsieve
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
    have hys := SieveUnifAux.ysum_nonneg X1 r S w 1 hw_nn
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
    have hys := SieveUnifAux.ysum_nonneg X1 r S w u0 hw_nn
    have h2 : (4 + 1) * Sstar / (Real.log X1) ^ 2 * X1 * ysum X1 r S w u0 ≤
        20 * Sstar * X1 / L ^ 2 * (K4 * u0 ^ 2 * Real.exp (-u0) * T) :=
      mul_le_mul hfac hWT2 hys (by positivity)
    have h3 : 20 * Sstar * X1 / L ^ 2 * (K4 * u0 ^ 2 * Real.exp (-u0) * T) =
        20 * K4 * Sstar * X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) * T := by ring
    linarith

end KcSatheTarget
