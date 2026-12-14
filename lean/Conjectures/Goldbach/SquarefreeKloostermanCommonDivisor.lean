import Mathlib

import Conjectures.SieveParity.KloostermanGeneralWeilBound

open Finset

lemma invrep1797 {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    ((Nat.gcdA (u : ZMod n).val n) % (n : ℤ)).toNat = ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val := by
  rw [← ZMod.inv_coe_unit, ← ZMod.val_intCast, Int.toNat_natCast]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

lemma realbound1797 (x n g : ℝ) (a : ℕ) (hx : 0 ≤ x) (hn : 0 ≤ n) (hg : 0 ≤ g)
    (hgn : g ≤ n) (hw : x ≤ 2^a * Real.sqrt (g*n)) :
    x^4 ≤ 16^a * n^3 * g := by
  refine (pow_le_pow_left₀ hx hw 4).trans ?_
  rw [mul_pow, pow_right_comm, show (2:ℝ)^4 = 16 by norm_num,
    show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  calc
    _ = (16:ℝ)^a * n^2 * g * g := by ring
    _ ≤ (16:ℝ)^a * n^2 * g * n := mul_le_mul_of_nonneg_left hgn (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.SquarefreeKloostermanCommonDivisor : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    ∀ n : ℕ, 1 < n → Squarefree n → ∀ h k : ℕ,
      let U := (Finset.range n).filter fun x => Nat.Coprime x n
      let K := ∑ x ∈ U, e (((h*x+k*((Nat.gcdA x n) % (n:ℤ)).toNat : ℕ) : ℝ)/n)
      ‖K‖^4 ≤ (16:ℝ)^n.primeFactors.card * (n:ℝ)^3 * Nat.gcd n (Nat.gcd h k)) := by
  intro e n hn hsf h k U K
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have hd : n.divisors.card = 2 ^ n.primeFactors.card := by
    rw [Nat.card_divisors hn0, ← prod_const]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  have he : K = ∑ x : (ZMod n)ˣ,
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
        (((h * (x : ZMod n).val + k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℂ) / (n : ℂ))) := by
    symm
    unfold K U
    refine sum_bij (fun u _ => (u : ZMod n).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
    · intro u _ v _ huv
      exact Units.ext (ZMod.val_injective n huv)
    · intro x hx
      obtain ⟨hx, hc⟩ := mem_filter.mp hx
      refine ⟨ZMod.unitOfCoprime x hc, mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hx)]
    · intro u _
      rw [invrep1797]
      unfold e
      congr 1
      push_cast
      ring
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound n h k (by omega)
  dsimp only at hw
  rw [dite_eq_right hn0, hd, Nat.gcd_comm (h.gcd k) n] at hw
  rw [Nat.cast_pow, Nat.cast_ofNat] at hw
  rw [he]
  have hg : (n.gcd (h.gcd k) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_left n (h.gcd k))
  exact realbound1797 _ _ _ _ (norm_nonneg _) (Nat.cast_nonneg n) (Nat.cast_nonneg _) hg hw

