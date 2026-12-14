import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs

/-!
Support and dyadic label bounds for the two marked primes and ordinary sieve primes.
Adapted from `BB.Mark.support` in
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier`
(following `JointTenth.Sort.bin_covers` and `JointTenth.Sort.bin_log` in
`Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation`, goldbach-proofs,
Apache-2.0), using uncapped dyadic labels `PM.Mark.raw` on the two marked sets.
-/

noncomputable section
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace PM.Mark

variable {c : Cell}
variable {r k D : ℕ} {A B P : Finset ℕ}

private theorem raw_bounds {k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    (p : ℝ) ≤ (2^k : ℝ) ^ (raw k p) ∧
      raw k p * Real.log (2^k : ℝ) ≤ Real.log (p : ℝ) + Real.log 2 := by
  constructor
  · rw [raw, ← Real.rpow_natCast_mul (by norm_num),
      mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) p).le
  · have hs := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 p)
      (by exact_mod_cast Nat.pow_log_le_self 2 hp.pos.ne' : (2 : ℝ) ^ Nat.log 2 p ≤ p)
    rw [Real.log_pow] at hs ⊢
    rw [raw, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0),
      Nat.cast_add, Nat.cast_one]
    linarith

theorem support {s t : ℝ} (f : Data c k D s t A B P) (hk : 0 < k) (j : Fin r → ℕ) :
    let v : Fin (r+2) → ℝ := Fin.cons (s - 1/(k:ℝ)) (Fin.cons (t - 1/(k:ℝ))
      (fun i => Wang2.Sort.tagWeight k (j i)))
    ∀ i p, p ∈ BB.Mark.S A B P j i → Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧
      (p:ℝ) ≤ (2^k:ℝ)^(v i) ∧ v i * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  intro v i p hp
  cases i using Fin.cases with
  | zero =>
    have h : p ∈ A := by simpa [BB.Mark.S] using hp
    obtain ⟨hpr, he⟩ := f.left p h
    have hv : v 0 = raw k p := by simp [v, ← he, up]
    rw [hv]
    exact ⟨hpr, f.rough _ (mem_union_left _ (mem_union_left _ h)), raw_bounds hk hpr⟩
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      have h : p ∈ B := by simpa [BB.Mark.S] using hp
      obtain ⟨hpr, he⟩ := f.right p h
      have hv : v (Fin.succ 0) = raw k p := by simp [v, ← he, up]
      rw [hv]
      exact ⟨hpr, f.rough _ (mem_union_left _ (mem_union_right _ h)), raw_bounds hk hpr⟩
    | succ i =>
      have h : p ∈ primeBin P (j i) := by simpa [BB.Mark.S] using hp
      obtain ⟨hm, he⟩ := mem_filter.mp h
      have hpr : Nat.Prime p := f.f.prime _ hm
      have hcap : (p : ℝ) ≤ (2^k : ℝ) ^ (201/1000 : ℝ) := (f.cap _ hm).trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num))
      have hv : v i.succ.succ = JointTenth.Sort.bin k p := by
        simp [v, JointTenth.Sort.bin, Wang2.Sort.tagWeight, JointTenth.Sort.tagWeight, he]
      rw [hv]
      exact ⟨hpr, f.rough _ (mem_union_right _ hm),
        JointTenth.Sort.bin_covers hk hcap, JointTenth.Sort.bin_log hk hpr.pos⟩

end PM.Mark
end
