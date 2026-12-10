import Mathlib
import Conjectures.Goldbach.ChowlaHadicMomentTransfer
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Defs

/-!
# Mirror definitions for uniform-in-N moment transfer (`MinTransferXStmt`)

Adapts `KcShiftMTS` (`TypeII/C2/Transfer/Defs.lean`) to the N-coprime mark sets
`markSetX`, `AYX`, `VmassX`, `isProdCardX`, `isProdOnX`, `kappaJX`, `stateSetX`,
`goodStateX`, `KTX`, `KAX`, `ApowX`, `TRX`, `MRX` uniformly for `|N| <= M₁ M₂ / 250`.
-/

namespace KcShift148.Minor.Tr

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset rho Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree)

/-- All free parameters of `MinTransferXStmt`. -/
structure Prm where
  θ₂ : ℝ
  ι : ℝ
  ϱ : ℝ
  δ : ℝ
  A₀ : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  x : ℝ
  N : ℤ
  lam : ℕ → ℝ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  h : ℕ → ℂ

noncomputable section

variable (P : Prm)

/-! ## 0. Mirror definitions -/

def Lg : ℝ := Real.log P.x
def JJ : ℕ := KcShiftTII.Jpar P.x P.ι
def RR : ℕ := KcShiftTII.Rpar P.x P.ϱ

def P_i (i : Fin P.k) : Finset ℕ := KcShift148.markSetX P.x P.N P.k P.lam i

def V_i (i : Fin P.k) : ℝ := ∑ p ∈ P_i P i, (1 : ℝ) / (p : ℝ)

def Vp : ℝ := KcShift148.VmassX P.x P.N P.k P.lam

abbrev isProdCard (m c : ℕ) : Prop :=
  ∃ S : Fin P.k → Finset ℕ, (∀ i, S i ∈ (P_i P i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

def A_Y : Finset ℕ := KcShift148.AYX P.x P.N P.k P.lam P.Y

def m_arc : Set ℝ := KcShiftTII.minorArcs (Lg P) P.A₀ P.Y

def H_min (t : ℤ) (a b : ℕ) : ℂ := KcShiftTII.Hmin P.x P.N P.ψ P.A₀ P.Y t a b

def H_min_rel (u : ℤ) (a b : ℕ) : ℂ := KcShiftTII.HminRel P.x P.ψ P.A₀ P.Y u a b

def κ_J : ℝ := ((Nat.factorial (JJ P + 1) : ℝ) ^ P.k) / (Vp P ^ (JJ P + 1))

def B_D : Finset (ℕ × ℕ) :=
  Finset.Icc (P.D * P.Y * P.M) (16 * P.D * P.Y * P.M) ×ˢ Finset.Icc P.N₀ (2 * P.N₀)

abbrev inFiber (α : ℕ) (v : ℕ × ℕ) : Prop :=
  P.N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / P.N) = 1

def S_fiber (α : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((B_D P).filter (inFiber P α)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)).image
      (fun c => (v, c)))

def r_fib (α : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / P.N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

abbrev isProdOn (U : Finset (Fin P.k)) (n : ℕ) : Prop :=
  ∃ f : Fin P.k → ℕ, (∀ i ∈ U, f i ∈ P_i P i) ∧ n = ∏ i ∈ U, f i

abbrev goodState (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D),
    ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin P.k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := P.lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter
      (isProdOn P (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter
      (isProdOn P (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ P_i P i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)).image
      (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

def K_T (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ A_Y P ∧ a ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
      P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) * P.h a * star (P.h b) *
      H_min P (detv / (d : ℤ)) a b
  else 0

def K_A (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodState P u.2 (r_fib P α u.1) ∧ goodState P u'.2 (r_fib P α u'.1) then K_T P u u' else 0

def A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ S_fiber P α, K_A P α u w * prev w u')
    m

def T_R : ℂ :=
  ∑ α ∈ Finset.range P.N.natAbs, ∑ v ∈ (B_D P).filter (inFiber P α), (κ_J P : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c')

/-- The paper radius `2^18 R D Y`. -/
def W_bound : ℤ := KcShiftTII.Wpar (RR P) P.D P.Y

def C_set : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (isProdCard P (JJ P + 1))

/-- The frozen model moment `MRX`. -/
def M_R (s t₀ r : ℝ) : ℂ :=
  KcShift148.Minor.MRX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀
    (W_bound P) s t₀ r

def avgM : ℂ :=
  ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r : ℝ => M_R P s t₀ r)))

/-! ## 1. Auxiliary definitions for the proof -/

/-- The normalisation `A = D Y M`. -/
def Areal : ℝ := (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ)

/-- The denominator `b = D Y M N₀` of the sheared box. -/
def bden : ℝ := ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)

/-- Primitive relative vectors in the window. -/
def primW : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
    (fun w => Int.gcd w.1 w.2 = 1)

/-- Relative states independent of `(s, t₀, r)`. -/
def WC : Finset ((ℤ × ℤ) × ℕ) := primW P ×ˢ C_set P

/-- The validLoopX predicate of `MRX`. -/
abbrev validLoop (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * RR P, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * RR P),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ A_Y P ∧ (u'.2 / d) ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * RR P + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- The set of all valid relative loops. -/
def Gam : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter (validLoop P)

/-- One step condition of a relative walk. -/
abbrev stepCond (u u' : (ℤ × ℤ) × ℕ) : Prop :=
  (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧
    P.D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * P.D ∧
    (Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)

/-- The edge factor of `MRX`. -/
def relEdge (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
    P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) * P.h a * star (P.h b) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

/-- The weight of a relative loop without the local density. -/
def wt (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℂ :=
  (κ_J P : ℂ) * ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)

/-- The region of `(s, t₀, r)` in which the loop `γ` contributes. -/
def Region (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∀ j, q ∈ boxSet a (bden P) (γ j).1 ∧ goodState P (γ j).2 (r_rel (γ j).1 q.2.2)}

/-- Base triples `(α, x, y)`. -/
def Base : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range P.N.natAbs ×ˢ B_D P).filter (fun t => inFiber P t.1 t.2)

def zOf (t : ℕ × ℕ × ℕ) : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / P.N

def x0Of (t : ℕ × ℕ × ℕ) : ℕ := (((zOf P t : ℤ) : ZMod t.2.1)⁻¹).val

def kOf (t : ℕ × ℕ × ℕ) : ℤ := (zOf P t * (x0Of P t : ℤ) - 1) / (t.2.1 : ℤ)

/-- The lattice basis map `w ↦ w.1 v + w.2 g`. -/
def vtx (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ),
   w.1 * (t.2.2 : ℤ) + w.2 * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

/-- The coordinates `(s, t₀, r)` of a base triple. -/
def phi (t : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ), r_fib P t.1 t.2)

/-- Base triples satisfying the line congruences of `γ`. -/
def Xg (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Base P).filter (fun t => ∀ p ∈ Pset γ,
    (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ))

/-- The lattice count attached to `γ`. -/
def cnt (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℕ :=
  ((Xg P γ).filter (fun t => phi P t ∈ Region P a γ)).card

/-- Fiber walks based at `t`. -/
def FW (t : ℕ × ℕ × ℕ) : Finset (Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P t.1)).filter
    (fun γ' => (γ' 0).1 = t.2 ∧ (γ' (Fin.last (2 * RR P))).1 = t.2)

def walkWt (t : ℕ × ℕ × ℕ) (γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) : ℂ :=
  ∏ j : Fin (2 * RR P), K_A P t.1 (γ' j.castSucc) (γ' j.succ)

def liftWalk (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ :=
  fun j => (toNat2 (vtx P t (γ j).1), (γ j).2)

abbrev condT (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  phi P t ∈ Region P (P.N : ℝ) γ ∧ ∀ j, ((γ j).2 : ℤ) ∣ (vtx P t (γ j).1).1

/-- The one-dimensional goodState set, relaxed where `ℓ < 1/16`. -/
def goodSet (w : ℤ × ℤ) (c : ℕ) : Set ℝ :=
  {r | 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) → goodState P c (r_rel w r)}

/-! Size functions -/

/-- A bound for all products of marks. -/
def Ymax : ℝ := Real.exp (2 * (P.k : ℝ) * (Lg P) ^ P.θ₂)

def TB1 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) +
    2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3

def TB2 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) + 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2

def XB : ℝ :=
  (2 * (RR P : ℝ) + 1) *
    (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))))

def NminB : ℝ := 32 * (W_bound P : ℝ) + 32

def WtB : ℝ :=
  ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) *
    ((30 : ℝ) ^ P.k) ^ (2 * RR P)

/-- The exponent `σ` of the size scale, strictly between `ϱ + θ₂` and `1`. -/
def sig : ℝ := (1 + P.ϱ + P.θ₂) / 2

def Lam : ℝ := Real.exp ((Lg P) ^ (sig P))

end

/-- Uniform-in-N parameter hypotheses (no `|N| < exp(lam 1)` assumption). -/
structure Hyp (P : Prm) : Prop where
  hθ0 : 0 < P.θ₂
  hθ1 : P.θ₂ < 1 / 2
  hι : 0 < P.ι
  hϱι : P.θ₂ + P.ι < P.ϱ
  hϱ1 : P.ϱ < 1 - P.θ₂
  hδ0 : 0 < P.δ
  hδ1 : P.δ ≤ 1 / 2
  hA₀ : 0 < P.A₀
  hk : 1 ≤ P.k
  hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1
  hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1
  hψ5 : ∀ u, 5 ≤ |u| → P.ψ u = 0
  hh : ∀ a, ‖P.h a‖ ≤ 1
  hx : 3 ≤ P.x
  hN0 : P.N ≠ 0
  hNx : (P.N.natAbs : ℝ) ≤ P.x
  hlam1 : 2 * Real.log (Real.log P.x) ≤ P.lam 1
  hlamk : P.lam P.k ≤ Real.log P.x ^ P.θ₂
  hlam7 : ∀ i : ℕ, 1 ≤ i → i < P.k → 7 * P.lam i ≤ P.lam (i + 1)
  hM : P.x ^ P.δ ≤ (P.M : ℝ)
  hN : P.x ^ P.δ ≤ (P.N₀ : ℝ)
  hNMN : (P.N.natAbs : ℝ) ≤ (P.M : ℝ) * (P.N₀ : ℝ)
  hY1 : 1 ≤ P.Y
  hAY : (A_Y P).Nonempty
  hD1 : 1 ≤ P.D
  hDhi : P.D ≤ (4 * P.Y) ^ (2 * JJ P)

/-! ## 2. The mirror definitions agree with the frozen ones -/

section Bridge

variable (P : Prm)

theorem S_fiber_eq (g : ℕ) :
    KcShift148.Minor.stateSetX P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ g = S_fiber P g := by
  unfold KcShift148.Minor.stateSetX S_fiber
  congr

theorem kappa_eq : KcShift148.kappaJX P.x P.N P.k P.lam (JJ P) = κ_J P := rfl

theorem K_T_eq (u u' : (ℕ × ℕ) × ℕ) :
    KcShift148.Minor.KTX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y u u' = K_T P u u' :=
  rfl

theorem K_A_eq (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) :
    KcShift148.Minor.KAX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y g u u' =
      K_A P g u u' := by
  unfold KcShift148.Minor.KAX K_A
  rw [K_T_eq]
  congr

theorem A_pow_eq (g m : ℕ) :
    KcShift148.Minor.ApowX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y P.M P.N₀ g m =
      A_pow P g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext u u'
    show ∑ w ∈ KcShift148.Minor.stateSetX P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ g,
        KcShift148.Minor.KAX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y g u w *
          KcShift148.Minor.ApowX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y P.M P.N₀ g m
            w u' =
      ∑ w ∈ S_fiber P g, K_A P g u w * A_pow P g m w u'
    rw [S_fiber_eq, ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [K_A_eq]

theorem T_R_eq :
    KcShift148.Minor.TRX P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀ =
      T_R P := by
  unfold KcShift148.Minor.TRX T_R
  simp only [A_pow_eq, kappa_eq]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr (by congr) fun v _ => ?_
  congr 1

end Bridge

end KcShift148.Minor.Tr
