import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Budget
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Scalar definitions of MixedTate.Kalman, LoopD.World and LoopD.WorldProof
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
def alphabet (s : ℕ) : ℕ := 2 ^ (s ^ 10000)
theorem alphabet_def (s : ℕ) : alphabet s = 2 ^ (s ^ 10000) := rfl

def digits (s : ℕ) : ℕ := s ^ 20000
theorem digits_def (s : ℕ) : digits s = s ^ 20000 := rfl

def primary (s : ℕ) (p : Nat.Primes) : ℕ := p.val ^ digits s

def extra (s : ℕ) : ℕ := 2 ^ (s ^ 5000) + 1
theorem extra_def (s : ℕ) : extra s = 2 ^ (s ^ 5000) + 1 := rfl

def level (s : ℕ) (p : Nat.Primes) : ℕ := primary s p * extra s

theorem primary_dvd_level (s : ℕ) (p : Nat.Primes) : primary s p ∣ level s p :=
  dvd_mul_right ..

instance (s : ℕ) : NeZero (alphabet s) :=
  ⟨by rw [alphabet_def]; positivity⟩

instance (s : ℕ) (p : Nat.Primes) : NeZero (primary s p) :=
  ⟨pow_ne_zero _ p.2.ne_zero⟩

instance (s : ℕ) : NeZero (extra s) :=
  ⟨by rw [extra_def]; exact Nat.succ_ne_zero _⟩

instance (s : ℕ) (p : Nat.Primes) : NeZero (level s p) :=
  ⟨mul_ne_zero (NeZero.ne (primary s p)) (NeZero.ne (extra s))⟩

def lastWidth (s : ℕ) : ℕ := 2 ^ (s ^ 6000)
theorem lastWidth_def (s : ℕ) : lastWidth s = 2 ^ (s ^ 6000) := rfl

def precision (s : ℕ) : ℝ := Real.exp ((s:ℝ) ^ 30000)
theorem precision_def (s : ℕ) : precision s = Real.exp ((s:ℝ) ^ 30000) := rfl


end OAI.NumberTheory.Transcendence.MixedTate.Kalman
namespace OAI.NumberTheory.Transcendence.LoopD
open Mobile MixedTate.Kalman Real
def overhead (s : ℕ) (B : ℝ) : ℝ := exp ((s:ℝ)^25000) * B
theorem overhead_def (s : ℕ) (B : ℝ) : overhead s B = exp ((s:ℝ)^25000) * B := rfl

abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B

lemma cfg_s (s p B) : (cfg s p B).s = s := rfl
lemma cfg_k (s p B) : (cfg s p B).k = alphabet s := rfl
lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl

def hcap (s : ℕ) (B : ℝ) : ℝ := precision s * B / exp ((s:ℝ)^90)
theorem hcap_def (s : ℕ) (B : ℝ) : hcap s B = precision s * B / exp ((s:ℝ)^90) := rfl

def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B

structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100

def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b

end OAI.NumberTheory.Transcendence.LoopD
