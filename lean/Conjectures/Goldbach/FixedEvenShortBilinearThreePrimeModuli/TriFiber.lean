import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData

/- TriPhaseDefs -/
section

/-! The two initial dispersion phases. The definitions use no
nonzero-modulus instances. A zero modulus gives zero. -/

namespace Tri
noncomputable section

def phaseOne (A s t n y f : ℕ) (h : ℤ) : ℂ :=
  if hc : 0 < n*t then
    letI : NeZero (n*t) := ⟨hc.ne'⟩
    ZMod.stdAddChar ((A : ZMod (n*t)) * (h : ZMod (n*t)) * (f : ZMod (n*t)) * ((s : ZMod (n*t)) * (y : ZMod (n*t)))⁻¹)
  else 0

def phaseP (A q s t p v w j : ℕ) (h : ℤ) : ℂ :=
  if hc : 0 < v*t then
    if hp : 0 < p then
      letI : NeZero (v*t) := ⟨hc.ne'⟩
      letI : NeZero p := ⟨hp.ne'⟩
      ZMod.stdAddChar ((A : ZMod (v*t)) * (h : ZMod (v*t)) * (j : ZMod (v*t)) * ((p : ZMod (v*t)) * (s : ZMod (v*t)) * (w : ZMod (v*t)))⁻¹) *
        ZMod.stdAddChar ((-(A : ZMod p)) * (h : ZMod p) * ((q : ZMod p) * (s : ZMod p) * (t : ZMod p) * (v : ZMod p))⁻¹)
    else 0
  else 0

theorem phaseOne_eq (A s t n y f : ℕ) [NeZero (n*t)] (h : ℤ) :
    phaseOne A s t n y f h =
      ZMod.stdAddChar ((A : ZMod (n*t)) * (h : ZMod (n*t)) * (f : ZMod (n*t)) * ((s : ZMod (n*t)) * (y : ZMod (n*t)))⁻¹) := by
  rw [phaseOne, dite_eq_left (NeZero.pos (n*t))]

theorem phaseP_eq (A q s t p v w j : ℕ) [NeZero (v*t)] [NeZero p] (h : ℤ) :
    phaseP A q s t p v w j h =
      ZMod.stdAddChar ((A : ZMod (v*t)) * (h : ZMod (v*t)) * (j : ZMod (v*t)) * ((p : ZMod (v*t)) * (s : ZMod (v*t)) * (w : ZMod (v*t)))⁻¹) *
        ZMod.stdAddChar ((-(A : ZMod p)) * (h : ZMod p) * ((q : ZMod p) * (s : ZMod p) * (t : ZMod p) * (v : ZMod p))⁻¹) := by
  rw [phaseP, dite_eq_left (NeZero.pos (v*t)), dite_eq_left (NeZero.pos p)]

end
end Tri

end

/- TriCompleteDefs -/
section

/-! Finite transforms with positive Fourier sign. The two cases use the
phase pair after the local congruence restrictions have been imposed. -/

namespace Tri
noncomputable section

def completeOne (A s s' t n j : ℕ) (h h' m : ℤ) : ℂ :=
  if hc : 0 < n*t then
    letI : NeZero (n*t) := ⟨hc.ne'⟩
    ∑ q : ZMod (n*t), ZMod.stdAddChar ((m:ZMod (n*t))*q) *
      (if IsUnit ((n:ZMod (n*t))-q*j) then
        phaseOne A s t n ((n:ZMod (n*t))-q*j).val j h *
        star (phaseOne A s' t n ((n:ZMod (n*t))-q*j).val j h')
      else 0)
  else 0

def completeP (A s s' t p v j : ℕ) (h h' m : ℤ) : ℂ :=
  if hc : 0 < v*t ∧ 0 < p then
    letI : NeZero (v*t) := ⟨hc.1.ne'⟩
    letI : NeZero p := ⟨hc.2.ne'⟩
    ∑ q : ZMod (p*(v*t)), ZMod.stdAddChar ((m:ZMod (p*(v*t)))*q) *
      (let z : ZMod (v*t) := v - (q.val:ZMod (v*t))*j
       if IsUnit (q.val:ZMod p) ∧ IsUnit z then
         phaseP A q.val s t p v z.val j h *
         star (phaseP A q.val s' t p v z.val j h')
       else 0)
  else 0

theorem completeOne_eq (A s s' t n j : ℕ) [NeZero (n*t)] (h h' m : ℤ) :
    completeOne A s s' t n j h h' m =
      ∑ q : ZMod (n*t), ZMod.stdAddChar ((m:ZMod (n*t))*q) *
        (if IsUnit ((n:ZMod (n*t))-q*j) then
          phaseOne A s t n ((n:ZMod (n*t))-q*j).val j h *
          star (phaseOne A s' t n ((n:ZMod (n*t))-q*j).val j h')
        else 0) := by
  rw [completeOne, dite_eq_left (NeZero.pos (n*t))]

theorem completeP_eq (A s s' t p v j : ℕ) [NeZero p] [NeZero (v*t)] (h h' m : ℤ) :
    completeP A s s' t p v j h h' m =
      ∑ q : ZMod (p*(v*t)), ZMod.stdAddChar ((m:ZMod (p*(v*t)))*q) *
        (let z : ZMod (v*t) := v - (q.val:ZMod (v*t))*j
         if IsUnit (q.val:ZMod p) ∧ IsUnit z then
           phaseP A q.val s t p v z.val j h *
           star (phaseP A q.val s' t p v z.val j h')
         else 0) := by
  rw [completeP, dite_eq_left (And.intro (NeZero.pos (v*t)) (NeZero.pos p))]

end
end Tri

end

/- TriSecondDefs -/
section

/-! Second dispersion, keeping the cofactor fixed. -/
open Finset
namespace Tri
noncomputable section

structure Cluster (x D Q U E p t j : ℕ) : Prop extends Scale x D Q U where
  he : 0 < E
  hp : 0 < p
  hj : 0 < j
  ht : t ∈ sset x D
  size : (E:ℝ)*p*j ≤ F Q U
  bad : ∀ r : ℕ, r.Prime → r ∣ E → r ∣ 2*x
  kind : (p = 1 ∧ j.Coprime (E*(2*x))) ∨
    (E = 1 ∧ p.Prime ∧ (x:ℝ)^(0.0676:ℝ) ≤ p)

def vs (U p t j : ℕ) := (Icc 1 (4*U)).filter fun v =>
  p = 1 ∨ (U ≤ p*v ∧ p*v < 2*U ∧ p.Coprime (v*t) ∧ j.Coprime (v*t))

def ks (x D Q U E : ℕ) := Slope.freq ⌊L x * F Q U * D / E⌋₊

def goodQ (q p t v j : ℕ) : Prop :=
  IsUnit (q:ZMod p) ∧ IsUnit ((v:ZMod (v*t)) - q*j)

open scoped Classical in
def osc (A q s t p v j : ℕ) (h : ℤ) : ℂ :=
  if goodQ q p t v j then phaseP A q s t p v ((v:ZMod (v*t)) - q*j).val j h else 0

def arr (A q t p v j : ℕ) (I : Finset (ℕ × ℤ)) (a : ℕ → ℤ → ℂ) : ℂ :=
  ∑ z ∈ I, if z.1.Coprime (p*v) then a z.1 z.2 * osc A q z.1 t p v j z.2 else 0

def square (x Q U E p t j : ℕ) (I : Finset (ℕ × ℤ)) (a : ℕ → ℤ → ℂ) : ℝ :=
  ∑ v ∈ vs U p t j, W ((p:ℝ)*v/U) * ∑ q ∈ wide ((E:ℝ)*Q),
    W ((q:ℝ)/((E:ℝ)*Q)) * ‖arr (E*(2*x)) q t p v j I a‖^2

def entry (x Q E p t j v s s' : ℕ) (h h' : ℤ) : ℂ :=
  ∑ q ∈ wide ((E:ℝ)*Q), Wc ((q:ℝ)/((E:ℝ)*Q)) *
    osc (E*(2*x)) q s t p v j h * star (osc (E*(2*x)) q s' t p v j h')

def term (x Q U E p t j v s s' : ℕ) (h h' m : ℤ) : ℂ :=
  Wc ((p:ℝ)*v/U) * Wh ((m:ℝ)*E*Q/((p:ℝ)*v*t)) *
    completeP (E*(2*x)) s s' t p v j h h' m / ((p:ℂ)*v*t)

def alloc (x D Q U E p : ℕ) : ℝ :=
  (p:ℝ)*E*U*Q*(D:ℝ)^2 / (L x)^350

def ValidI (x D Q U t : ℕ) (I : Finset (ℕ × ℤ)) :=
  I ⊆ ((sset x D).erase t ×ˢ modes x D Q U)

end
end Tri

end

/- TriFiber -/
section

open Finset
namespace Tri
noncomputable section

def fiberOK (x D Q U : ℕ) (s s' : ℕ) (A : Finset (ℤ × ℤ)) : Prop :=
  ∀ z ∈ A, z.1 ∈ modes x D Q U ∧ z.2 ∈ modes x D Q U ∧ z.1*s' - z.2*s ≠ 0

def fiber (x Q U E p t j s s' : ℕ) (A : Finset (ℤ × ℤ))
    (a : ℤ → ℤ → ℂ) (J : Finset ℤ) : ℂ :=
  ∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
    ∑ z ∈ A, ∑ m ∈ J, a z.1 z.2 * term x Q U E p t j v s s' z.1 z.2 m

def FiberAt (x D Q U E p t j : ℕ) (J : Finset ℤ) : Prop :=
  ∀ {s s' : ℕ}, s ∈ (sset x D).erase t → s' ∈ (sset x D).erase t →
    ∀ (A : Finset (ℤ × ℤ)), fiberOK x D Q U s s' A →
    ∀ (a : ℤ → ℤ → ℂ), (∀ z ∈ A, ‖a z.1 z.2‖ ≤ 1) →
    ‖fiber x Q U E p t j s s' A a J‖ ≤
      (if s = s' then (D:ℝ) else 1) * p * U / (L x)^400

def SquareAt (x D Q U E p t j : ℕ) : Prop :=
  ∀ (I : Finset (ℕ × ℤ)), ValidI x D Q U t I →
    ∀ (a : ℕ → ℤ → ℂ), (∀ z ∈ I, ‖a z.1 z.2‖ ≤ 1) →
    square x Q U E p t j I a ≤ alloc x D Q U E p

end
end Tri

end
