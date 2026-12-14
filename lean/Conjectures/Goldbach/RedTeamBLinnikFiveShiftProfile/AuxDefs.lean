import Mathlib

/-! Auxiliary coprime periods for a pair of reflected binary walks. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Five.Aux

def orbit (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (range (orderOf (2 : ZMod p))).image (fun j => (2 : ZMod p)^j)

def s (p : ℕ) [NeZero p] {d : ℕ} (t : ZMod p) (i : Fin d) : ℝ :=
  if t - (2 : ZMod p)^i.val ∈ orbit p then 0 else
    1 / ((p : ℝ) - (orderOf (2 : ZMod p) : ℝ))

def active (B d : ℕ) (y : ZMod B) : ℝ :=
  ((B : ℝ) / B.totient) * (𝔼 i : Fin d, if IsUnit (y - 2^i.val) then (1 : ℝ) else 0)

structure GoodWheel (K ε : ℝ) (P dOld B d : ℕ) : Prop where
  bpos : 0 < B
  dpos : 0 < d
  odd : Odd B
  sf : Squarefree B
  cop : d.Coprime dOld
  period : 2^d ≡ 1 [MOD B]
  big : ∀ p : ℕ, p.Prime → p ∣ B → P < p
  lower : Real.exp K ≤ (B : ℝ) / B.totient
  upper : (B : ℝ) / B.totient ≤ Real.exp (2*(K+1))
  choose : ∀ t : ZMod B, ∃ x : ZMod B,
    (∀ i : Fin d, IsUnit (x - 2^i.val)) ∧
    (𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
      if active B d (t-x-2^a.val-2^b.val-2^c.val) < 1/2 then (1 : ℝ) else 0) ≤ ε

end Five.Aux
