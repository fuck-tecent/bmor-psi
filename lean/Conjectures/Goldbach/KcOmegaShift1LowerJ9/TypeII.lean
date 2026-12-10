import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PerronS
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes

/-!
# Type II part for shift 1 (`p - 1 = 2 a q`)

Reuses `KcShiftSharp.Wrap.perronSigmaS` at `N = 1` with the indicator `cTwoP w = 1_(w = 2 q, q prime)`
and `ς = 2 L^(-1/2)`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcOmegaShift1

open KcShiftP71 KcShiftP71.T2 KcShiftTII KcShiftTII.HA KcShiftSharp KcShiftSharp.Wrap

/-- The count function for `p - 1 = 2 a q` on `n ∈ [u a, v a]`, scaled by `V⁻¹`. -/
def FShift1 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x 1,
    if (Nat.Prime q ∧ ((2 * a : ℤ) * (q : ℤ) = (n : ℤ) - 1) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then 1 else 0

/-- Window admissibility for `u, v` (with constant weight `W = 1`). -/
def JShift1 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (u v : ℕ → ℝ) : Prop :=
  ∀ a ∈ Aset71 k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x

lemma FShift1_zero_of_lt {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {u v : ℕ → ℝ}
    (hJ : JShift1 x k lam u v) {n : ℕ} (hn : x < (n : ℝ)) :
    FShift1 x k lam u v n = 0 := by
  unfold FShift1
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, _, h⟩
  have := (hJ a ha).2.2
  linarith

lemma FShift1_zero_of_small {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {u v : ℕ → ℝ}
    (hJ : JShift1 x k lam u v) {n : ℕ} (hn : (n : ℝ) < 4 * x ^ (3 / 4 : ℝ)) :
    FShift1 x k lam u v n = 0 := by
  unfold FShift1
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, h, _⟩
  have := (hJ a ha).1
  linarith

/-- Indicator of twice a prime: `cTwoP w = 1` iff `2 ∣ w` and `w / 2` is prime. -/
def cTwoP (w : ℕ) : ℂ :=
  if 2 ∣ w ∧ Nat.Prime (w / 2) then 1 else 0

lemma norm_cTwoP_le_one (w : ℕ) : ‖cTwoP w‖ ≤ 1 := by
  unfold cTwoP
  split_ifs <;> simp

lemma sigma_two_primes : ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ w ∈ Finset.Icc 1 (Nat.floor Q), ‖cTwoP w‖ ^ 2 ≤
        (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q := by
  classical
  obtain ⟨x₀, hx₀, hsig⟩ := KcShiftP71.sigma_primes
  refine ⟨x₀, hx₀, fun x hx Q hQ => ?_⟩
  have h1 : ∑ w ∈ Finset.Icc 1 (Nat.floor Q), ‖cTwoP w‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q),
        ‖(if Nat.Prime q then ((1 : ℝ) : ℂ) else 0)‖ ^ 2 := by
    have hL : ∑ w ∈ Finset.Icc 1 (Nat.floor Q), ‖cTwoP w‖ ^ 2 =
        (((Finset.Icc 1 (Nat.floor Q)).filter (fun w => 2 ∣ w ∧ Nat.Prime (w / 2))).card : ℝ) := by
      calc ∑ w ∈ Finset.Icc 1 (Nat.floor Q), ‖cTwoP w‖ ^ 2
          = ∑ w ∈ Finset.Icc 1 (Nat.floor Q), (if 2 ∣ w ∧ Nat.Prime (w / 2) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun w _ => ?_; unfold cTwoP; split_ifs <;> simp
        _ = (((Finset.Icc 1 (Nat.floor Q)).filter (fun w => 2 ∣ w ∧ Nat.Prime (w / 2))).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : ∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          ‖(if Nat.Prime q then ((1 : ℝ) : ℂ) else 0)‖ ^ 2 =
        (((Finset.Icc 1 (Nat.floor Q)).filter Nat.Prime).card : ℝ) := by
      calc ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖(if Nat.Prime q then ((1 : ℝ) : ℂ) else 0)‖ ^ 2
          = ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (if Nat.Prime q then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun q _ => ?_; split_ifs <;> simp
        _ = (((Finset.Icc 1 (Nat.floor Q)).filter Nat.Prime).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hL, hR]
    exact_mod_cast Finset.card_le_card_of_injOn (fun w => w / 2)
      (fun w hw => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hw ⊢
        exact ⟨⟨hw.2.2.one_le, le_trans (Nat.div_le_self w 2) hw.1.2⟩, hw.2.2⟩)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        dsimp only at heq
        have h1' : 2 * (w₁ / 2) = w₁ := Nat.mul_div_cancel' hw₁.2.1
        have h2' : 2 * (w₂ / 2) = w₂ := Nat.mul_div_cancel' hw₂.2.1
        rw [← h1', ← h2', heq])
  exact h1.trans (hsig x hx (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) Q hQ)

/-- Inner sum over `q` for one multiplier `a` and `p - 1 = 2 a q`. -/
lemma sum_q_eq_shift1 {x : ℝ} {u v : ℕ → ℝ} (a n : ℕ) (ha : 1 ≤ a)
    (hnx : u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → (n : ℝ) ≤ x) :
    (∑ q ∈ rng x 1, if (Nat.Prime q ∧ ((2 * a : ℤ) * (q : ℤ) = (n : ℤ) - 1) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then (1 : ℝ) else 0) =
      if 0 < (n : ℤ) - 1 ∧ a ∣ ((n : ℤ) - 1).toNat ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a then
        (if 2 ∣ (((n : ℤ) - 1).toNat / a) ∧ Nat.Prime ((((n : ℤ) - 1).toNat / a) / 2)
          then (1 : ℝ) else 0) else 0 := by
  classical
  by_cases hI : u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
  swap
  · rw [if_neg (fun h => hI h.2.2)]
    exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hI h.2.2)
  have hnx' := hnx hI.1 hI.2
  by_cases hd : 0 < (n : ℤ) - 1 ∧ a ∣ ((n : ℤ) - 1).toNat
  · rw [if_pos ⟨hd.1, hd.2, hI⟩]
    obtain ⟨w₀, hw₀⟩ := hd.2
    have ha0 : 0 < a := ha
    have hdiv : ((n : ℤ) - 1).toNat / a = w₀ := by rw [hw₀, Nat.mul_div_cancel_left _ ha0]
    rw [hdiv]
    have hmZ : (((n : ℤ) - 1).toNat : ℤ) = (n : ℤ) - 1 := Int.toNat_of_nonneg hd.1.le
    by_cases h2w : 2 ∣ w₀ ∧ Nat.Prime (w₀ / 2)
    · rw [if_pos h2w]
      set q₀ : ℕ := w₀ / 2
      have hw₀_eq : w₀ = 2 * q₀ := (Nat.mul_div_cancel' h2w.1).symm
      have hq₀Z : (2 * a : ℤ) * (q₀ : ℤ) = (n : ℤ) - 1 := by
        rw [← hmZ, hw₀, hw₀_eq]; push_cast; ring
      have hq₀rng : q₀ ∈ rng x 1 := by
        unfold rng
        rw [Finset.mem_range, Nat.lt_succ_iff]
        apply Nat.le_floor
        have h1 : q₀ ≤ ((n : ℤ) - 1).toNat := by
          rw [hw₀, hw₀_eq]
          have : 1 ≤ 2 * a := by omega
          calc q₀ = 1 * q₀ := (one_mul q₀).symm
            _ ≤ (2 * a) * q₀ := Nat.mul_le_mul_right q₀ this
            _ = a * (2 * q₀) := by ring
        have h2 : ((((n : ℤ) - 1).toNat : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have h' : ((((n : ℤ) - 1).toNat : ℤ) : ℝ) = (((n : ℤ) - 1 : ℤ) : ℝ) := by rw [hmZ]
          push_cast at h'; exact h'
        have h3 : (q₀ : ℝ) ≤ (n : ℝ) - 1 := by rw [← h2]; exact_mod_cast h1
        have h1abs : ((1 : ℤ).natAbs : ℝ) = 1 := by norm_num
        linarith
      rw [Finset.sum_eq_single q₀]
      · rw [if_pos ⟨h2w.2, hq₀Z, hI⟩]
      · intro q _ hq
        refine if_neg fun h => hq ?_
        have : (2 * a : ℤ) * (q : ℤ) = (2 * a : ℤ) * (q₀ : ℤ) := by rw [h.2.1, hq₀Z]
        exact_mod_cast mul_left_cancel₀ (by positivity : (2 * a : ℤ) ≠ 0) this
      · intro h; exact absurd hq₀rng h
    · rw [if_neg h2w]
      refine Finset.sum_eq_zero fun q _ => if_neg ?_
      rintro ⟨hq, hqZ, _⟩
      apply h2w
      have h1 : (a * w₀ : ℤ) = (a * (2 * q) : ℤ) := by
        have : ((a * w₀ : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [← hw₀, hmZ]
        push_cast at this ⊢; linarith
      have hw2q : w₀ = 2 * q := by
        have h' : (w₀ : ℤ) = (2 * q : ℤ) :=
          mul_left_cancel₀ (by exact_mod_cast ha0.ne' : (a : ℤ) ≠ 0) (by push_cast at h1 ⊢; linarith)
        exact_mod_cast h'
      refine ⟨⟨q, hw2q⟩, ?_⟩
      rw [hw2q, Nat.mul_div_cancel_left q (by norm_num)]
      exact hq
  · rw [if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
    refine Finset.sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨hq, hqZ, _⟩
    apply hd
    have hpos : 0 < (2 * a : ℤ) * (q : ℤ) := by
      have : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
      have : (1 : ℤ) ≤ a := by exact_mod_cast ha
      nlinarith
    refine ⟨by rw [← hqZ]; exact hpos, 2 * q, ?_⟩
    have : ((n : ℤ) - 1).toNat = ((a * (2 * q) : ℕ) : ℤ).toNat := by
      rw [← hqZ]; push_cast; ring_nf
    rw [this, Int.toNat_natCast]

lemma FShift1_cplx {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {u v u' v' : ℕ → ℝ}
    (hJ : JShift1 x k lam u v) (hAset : KcShiftTII.Aset x 1 k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x 1 k lam = Vmass71 k lam)
    (hu' : ∀ a ∈ Aset71 k lam, u' a = u a) (hv' : ∀ a ∈ Aset71 k lam, v' a = v a) (n : ℕ) :
    ((FShift1 x k lam u v n : ℝ) : ℂ) = (1 / (KcShiftTII.Vmass x 1 k lam : ℂ)) *
      ∑ a' ∈ (KcShiftTII.Aset x 1 k lam).filter (fun a' => 0 < (n : ℤ) - 1 ∧
          a' ∣ ((n : ℤ) - 1).toNat ∧ u' a' ≤ (n : ℝ) ∧ (n : ℝ) ≤ v' a'),
        cTwoP (((n : ℤ) - 1).toNat / a') := by
  classical
  unfold FShift1
  rw [hV, hAset, Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [← Complex.ofReal_sum, sum_q_eq_shift1 a n ha1 (fun _ h => le_trans h (hJ a ha).2.2),
    hu' a ha, hv' a ha]
  unfold cTwoP
  split_ifs <;> simp

lemma block_eq_shift1 {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {u v u' v' : ℕ → ℝ}
    (hx0 : 0 ≤ x) (hJ : JShift1 x k lam u v)
    (hAset : KcShiftTII.Aset x 1 k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x 1 k lam = Vmass71 k lam)
    (hu' : ∀ a ∈ Aset71 k lam, u' a = u a) (hv' : ∀ a ∈ Aset71 k lam, v' a = v a)
    {z Vc L C : ℝ} (hz : ((1 : ℤ).natAbs : ℝ) < z) (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ)
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n (1 : ℤ).natAbs),
        betaR x 1 z Vc L C M₂ n * (1 / (KcShiftTII.Vmass x 1 k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x 1 k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - 1 ∧
              a' ∣ (((m * n : ℕ) : ℤ) - 1).toNat ∧ u' a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v' a'),
            cTwoP ((((m * n : ℕ) : ℤ) - 1).toNat / a')) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * FShift1 x k lam u v (d * r) : ℝ) : ℂ) := by
  classical
  have hN1 : (1 : ℤ) ≠ 0 := by norm_num
  have key : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
      (if Nat.Coprime n (1 : ℤ).natAbs then betaR x 1 z Vc L C M₂ n *
        (1 / (KcShiftTII.Vmass x 1 k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x 1 k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - 1 ∧
              a' ∣ (((m * n : ℕ) : ℤ) - 1).toNat ∧ u' a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v' a'),
            cTwoP ((((m * n : ℕ) : ℤ) - 1).toNat / a') else 0) =
      ((L ^ (C - 1) * (cV Vc n * Rz z n * FShift1 x k lam u v (m * n)) : ℝ) : ℂ) := by
    intro m hm n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
    · have hcop := rough_coprime hN1 hz hr.1
      rw [if_pos hcop]
      have hb : betaR x 1 z Vc L C M₂ n = ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) := by
        unfold betaR; rw [if_pos ⟨hn1, hn2, hcop, hr.1, hr.2⟩]
      have hRz : Rz z n = 1 := by unfold Rz; rw [if_pos hr.1]
      rw [hb, hRz, mul_assoc, ← FShift1_cplx hJ hAset hV hu' hv' (m * n)]
      push_cast; ring
    · have hb : betaR x 1 z Vc L C M₂ n = 0 := by
        unfold betaR; rw [if_neg]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hR0 : cV Vc n * Rz z n * FShift1 x k lam u v (m * n) = 0 := by
        by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
        · have hgt : Nat.floor x < n := by
            by_contra h; exact hr ⟨hro, by omega⟩
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
          have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            nlinarith
          rw [FShift1_zero_of_lt hJ (lt_of_lt_of_le hxn hmn), mul_zero]
        · have : Rz z n = 0 := by unfold Rz; rw [if_neg hro]
          rw [this, mul_zero, zero_mul]
      rw [hR0, mul_zero, Complex.ofReal_zero, hb]
      split_ifs <;> simp
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * FShift1 x k lam u v (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV Vc n * Rz z n * FShift1 x k lam u v (m * n)) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hnu : (if m = 1 ∨ z < (m.minFac : ℝ)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
    unfold nuz Rz
    split_ifs <;> simp
  rw [hnu, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun n hn => key m hm n hn

set_option maxHeartbeats 4000000 in
/-- Sharp Type II bound for `FShift1` (`p - 1 = 2 a q`), directly from `perronSigmaS` at `N = 1`. -/
theorem typeII_shift1
    (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ) (hH : Hyp71S θ₂ ζ ι ϱ C E k)
    (hζ' : max (1 / 2) (max θ₂ ζ) < ζ') (hζ'1 : ζ' < 1) (hF' : 0 < E + 4 * C - 2 * ζ') :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ lam : ℕ → ℝ, Fam71 x k lam (B071S θ₂ ζ ι ϱ C E k) θ₂ →
    ∀ u v : ℕ → ℝ, JShift1 x k lam u v →
      |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (FShift1 x k lam u v)| ≤
        C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) := by
  classical
  have hC62 : Cor62SigmaSharpStmt :=
    perronSigmaS (thm23hSigmaS_assemble squareSigma prop33hS prop34hS)
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hC, hE, hF, hk, h2F, hFϱ⟩ := hH
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hP : ParamHypS θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hC, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith, by unfold Fpar; linarith⟩
  have hB0 := (paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  have hN1 : (1 : ℤ) ≠ 0 := by norm_num
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hC62 θ₂ ζ' ι ϱ (1 / 11) C E ζ' k hP 1 hN1
  have hBlk : ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ,
      Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n (1 : ℤ).natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → β n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n (1 : ℤ).natAbs),
          β n * (1 / (KcShiftTII.Vmass x 1 k lam : ℂ)) *
            ∑ a' ∈ (AsetI x 1 k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - 1 ∧
                a' ∣ (((m * n : ℕ) : ℤ) - 1).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - 1).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx lam hFl M₁ M₂ h1 h2 h3 h4 u v huv β hβ hβs c hc ς hς hcς
    have key := hmain x hx lam hFl M₁ M₂ ⟨h1, h2, h3, h4, le_rfl, le_rfl, le_rfl, le_rfl⟩
      M₁ (2 * M₁) le_rfl le_rfl u v huv β hβ hβs c hc ς hς hcς
    simpa only [AsetI_eq] using key
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large (ζ := ζ') 1 hθ (by linarith) hθζ' hk
  obtain ⟨x₂, _, hsig'⟩ := sigma_two_primes
  refine ⟨18 * C₀, by positivity,
    max (max x₀ x₁) (max x₂ (Real.exp (((1 : ℤ).natAbs + 1 : ℝ) ^ 2))),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : Real.exp (((1 : ℤ).natAbs + 1 : ℝ) ^ 2) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  intro lam hFam u v hJ
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hLN2 : (((1 : ℤ).natAbs : ℝ) + 1) ^ 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hFl : Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (B0S_le hζζ'.le) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0parS (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := 1) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := 1) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  set z := Real.exp (L ^ ζ') with hzdef
  have hzN : ((1 : ℤ).natAbs : ℝ) < z := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L ^ ζ' := Real.rpow_le_rpow_of_exponent_le hL1.le h12.le
    have h2 : ((1 : ℤ).natAbs : ℝ) + 1 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hLN2
    have h3 := Real.add_one_le_exp (L ^ ζ')
    rw [hzdef]
    calc ((1 : ℤ).natAbs : ℝ) < ((1 : ℤ).natAbs : ℝ) + 1 := by linarith
      _ ≤ L ^ (1 / 2 : ℝ) := h2
      _ ≤ L ^ ζ' := h1
      _ < Real.exp (L ^ ζ') := by linarith only [h3]
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := FShift1 x k lam u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => FShift1_zero_of_lt hJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => FShift1_zero_of_small hJ h
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hJ a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x 1 z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n (1 : ℤ).natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x 1 z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂
    have hb := hBlk x hxx₀ lam hFl M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge) hsmall hbig
      u' v' huv (betaR x 1 z Vc L C M₂) hβ hβs cTwoP norm_cTwoP_le_one _ hς hcς
    rw [AsetI_eq, block_eq_shift1 hxpos.le hJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, ← e, hSdef]
        unfold Sbound Scl71
        ring

end KcOmegaShift1
