import Mathlib

namespace ChenEuler

lemma localFactors (x : ℝ) (hx : 2 < x) :
    (1 - 1 / x) * (1 - 1 / (x - 1)^2) = 1 - 1 / (x - 1) ∧
    (x - 1) / (x - 2) * (1 - 1 / (x - 1)) = 1 := by
  have h₀ : 0 < x := by linarith
  have h₁ : 0 < x - 1 := by linarith
  have h₂ : 0 < x - 2 := by linarith
  constructor <;> field_simp <;> ring

lemma lowFactors (m : ℕ) (hm : m ≠ 0) (z : ℝ) :
    (m.primeFactors.filter (fun p => 2 < p)).filter (fun p : ℕ => (p : ℝ) < z) =
    ((Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ 2 < p)).filter (fun p => p ∣ m) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Nat.mem_primeFactors_of_ne_zero hm]
  tauto

lemma assemble (S D : Finset ℕ) (bad low : ℕ → Prop) [DecidablePred bad] [DecidablePred low]
    (f t w r : ℕ → ℝ) (c : ℝ)
    (hs : D.filter low = S.filter bad)
    (hm : ∀ p ∈ S, f p * t p = w p)
    (hu : ∀ p ∈ S, r p * w p = 1) :
    (∏ p ∈ S with ¬bad p, w p) * c * (∏ p ∈ D with ¬low p, r p) =
    c * (∏ p ∈ D, r p) * (∏ p ∈ S, f p) * (∏ p ∈ S, t p) := by
  have merge : (∏ p ∈ S, f p * t p) = ∏ p ∈ S, w p :=
    Finset.prod_congr rfl hm
  have unitProd : (∏ p ∈ S with bad p, r p) * (∏ p ∈ S with bad p, w p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => hu p (Finset.mem_filter.mp hp).1
  have absorb : (∏ p ∈ D with low p, r p) * (∏ p ∈ S, w p) =
      ∏ p ∈ S with ¬bad p, w p := by
    rw [hs, ← Finset.prod_filter_mul_prod_filter_not S bad w, ← mul_assoc, unitProd, one_mul]
  rw [mul_assoc (c * _), ← Finset.prod_mul_distrib, merge,
    ← Finset.prod_filter_mul_prod_filter_not D low r, ← absorb]
  ac_rfl

end ChenEuler

theorem Conjectures.Goldbach.PortChenSieveEulerProductIdentity : (by
  classical
  exact
    ∀ (B N : ℕ), 2 ∣ B*N → B*N ≠ 0 → ∀ z : ℝ,
      let oddPrimesBelow := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
      let oddFactors := (B*N).primeFactors.filter (fun p : ℕ => 2 < p)
      let twinFactor := fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ)-1)^2
      let C₂ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, twinFactor p.val
      let ratio := fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2)
      let C := C₂ * ∏ p ∈ oddFactors, ratio p
      (∏ p ∈ oddPrimesBelow.filter (fun p => ¬ p ∣ B*N), (1 - 1 / ((p : ℝ)-1))) *
        C₂ * (∏ p ∈ oddFactors.filter (fun p : ℕ => ¬ (p : ℝ) < z), ratio p) =
      C * (∏ p ∈ oddPrimesBelow, (1 - 1/(p : ℝ))) *
        ∏ p ∈ oddPrimesBelow, twinFactor p) := by
  classical
  intro B N _ hne z S D t c r C
  have factors (p : ℕ) (hp : p ∈ S) :=
    ChenEuler.localFactors (p : ℝ) (by exact_mod_cast (Finset.mem_filter.mp hp).2.2)
  exact ChenEuler.assemble S D (fun p => p ∣ B*N) (fun p => (p : ℝ) < z)
    (fun p => 1 - 1 / (p : ℝ)) t (fun p => 1 - 1 / ((p : ℝ) - 1)) r c
    (ChenEuler.lowFactors (B*N) hne z) (fun p hp => (factors p hp).1)
    (fun p hp => (factors p hp).2)
