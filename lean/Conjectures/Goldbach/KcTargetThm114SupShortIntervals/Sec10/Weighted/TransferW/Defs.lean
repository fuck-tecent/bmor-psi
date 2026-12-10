import Mathlib
import Conjectures.Goldbach.ChowlaHadicMomentTransfer
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Interface
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.TransferW.Mixed

/-! Proposition 10.17, Step 6 (weighted version of Proposition 7.2): mirror definitions.

Forked from `Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Transfer.Defs` (origin/main),
adding:
* multiplier subset `U : Finset ℕ` and cells `T : ℕ → ℝ × ℝ` via `KcSec10.W.cellTW U T`;
* third test `ext : ℕ → ℝ → Prop` evaluated at the second ratio `r2Fib` / `rho2`;
* general (G1) exponents `g₁, g₂` with `g₁ ≤ 1` (covering both A.10/A.11 `(1/5, 7/10)` and
  Section 17 `(49/100, 51/100)`);
* `M * N₀ ≤ H` (weakening `M * N₀ < H`).

Note on `cellPtW`: uses the minus sign `y * τ(w') - H * w'₂ / x` to match `vtx` and `F2`. -/

namespace KcSec10.W.TR

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset rho Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts)
open KcThm26 (markSet Vmass AY majorArcs Family IsBump IsCutoff FiberEquiStmt)

/-- All free parameters of the weighted transfer statement. -/
structure PrmW where
  θ₂ : ℝ
  ι : ℝ
  ϱ : ℝ
  δ : ℝ
  A₀ : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  lam : ℕ → ℝ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  g₁ : ℝ
  g₂ : ℝ
  U : Finset ℕ
  T : ℕ → ℝ × ℝ
  ext : ℕ → ℝ → Prop

noncomputable section

variable (P : PrmW)

/-! ## 0. Mirror definitions -/

def Lg : ℝ := Real.log (P.H : ℝ)
def JJ : ℕ := ⌊(Lg P) ^ P.ι⌋₊
def RR : ℕ := 2 ^ ⌊(P.ϱ * Real.log (Lg P) / Real.log 2)⌋₊

def P_i (i : Fin P.k) : Finset ℕ := markSet P.H P.k P.lam i

def V_i (i : Fin P.k) : ℝ := ∑ p ∈ P_i P i, (1 : ℝ) / (p : ℝ)

def Vp : ℝ := Vmass P.H P.k P.lam

abbrev isProdCard (m c : ℕ) : Prop :=
  ∃ S : Fin P.k → Finset ℕ, (∀ i, S i ∈ (P_i P i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

def A_Y : Finset ℕ := AY P.H P.k P.lam P.Y

def M_arc : Set ℝ := majorArcs (Lg P) P.A₀ P.Y

def m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc P

def H_min (t : ℤ) (a b : ℕ) : ℂ :=
  if (P.H : ℤ) ∣ t then
    ((P.ψ ((t : ℝ) / ((P.H : ℝ) * (P.Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (m_arc P))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (P.H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

def H_min_rel (u : ℤ) (a b : ℕ) : ℂ :=
  ((P.ψ ((u : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (m_arc P))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))

def κ_J : ℝ := ((Nat.factorial (JJ P + 1) : ℝ) ^ P.k) / (Vp P ^ (JJ P + 1))

def B_D : Finset (ℕ × ℕ) :=
  Finset.Icc (P.D * P.Y * P.M) (16 * P.D * P.Y * P.M) ×ˢ Finset.Icc P.N₀ (2 * P.N₀)

abbrev inFiber (α : ℕ) (v : ℕ × ℕ) : Prop :=
  (P.H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (P.H : ℤ)) = 1

def S_fiber (α : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((B_D P).filter (inFiber P α)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)).image
      (fun c => (v, c)))

def r_fib (α : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (P.H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

def r2_fib (α : ℕ) (v : ℕ × ℕ) : ℝ :=
  Int.fract (-(r_fib P α v) + (P.H : ℝ) / ((v.1 : ℝ) * (v.2 : ℝ)))

abbrev isProdOn (U : Finset (Fin P.k)) (n : ℕ) : Prop :=
  ∃ f : Fin P.k → ℕ, (∀ i ∈ U, f i ∈ P_i P i) ∧ n = ∏ i ∈ U, f i

abbrev goodState (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D),
    ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ P.g₁⌋₊,
      (P.Y : ℝ) ^ (-P.g₂) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin P.k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := P.lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 P.H).filter (isProdOn P (I.erase i_star))
    let T_set := (Finset.Icc 1 P.H).filter (isProdOn P (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, V_i P i
    let D_sub := (c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)).image
      (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

/-- The product `p = (u₁(w)/c) · u₂(w')` in relative coordinates, with `u₂(w') = y τ(w') - N w'₂ / x`. -/
def cellPtW (x y N r : ℝ) (u v : (ℤ × ℤ) × ℕ) : ℝ :=
  (x * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ))) / (u.2 : ℝ) *
    (y * ((v.1.1 : ℝ) + r * (v.1.2 : ℝ)) - N * (v.1.2 : ℝ) / x)

/-- Weighted transition kernel `K_T^♮` (equals `KcSec10.W.KTw ... (cellTW P.U P.T)`). -/
def K_Tw (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ A_Y P ∧ a ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv then
    (((cellTW P.U P.T).w a b ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2) : ℝ) : ℂ) *
      (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
        P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
        H_min P (detv / (d : ℤ)) a b
  else 0

def K_Aw (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if (goodState P u.2 (r_fib P α u.1) ∧ P.ext u.2 (r2_fib P α u.1)) ∧
      (goodState P u'.2 (r_fib P α u'.1) ∧ P.ext u'.2 (r2_fib P α u'.1))
  then K_Tw P u u' else 0

def A_powW : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ S_fiber P α, K_Aw P α u w * prev w u')
    m

def T_RW : ℂ :=
  ∑ α ∈ Finset.range P.H, ∑ v ∈ (B_D P).filter (inFiber P α), (κ_J P : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_powW P α (2 * RR P) (v, c) (v, c')

def W_bound : ℤ := 520 * (P.D : ℤ) * (P.Y : ℤ) + 20

def C_set : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (isProdCard P (JJ P + 1))

def M_RW (s t₀ r_tilde : ℝ) : ℂ :=
  let W_box :=
    ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
      (fun w =>
        Int.gcd w.1 w.2 = 1 ∧
        1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
        s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
        1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          ((P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
        t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          ((P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
  let relStates := (W_box ×ˢ C_set P).filter (fun sc =>
    goodState P sc.2 (r_rel sc.1 r_tilde) ∧
    P.ext sc.2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) sc.1 (s, t₀, r_tilde)))
  let validLoop := fun (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) =>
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
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => relStates)).filter validLoop,
    (κ_J P : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * RR P),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        let x := ((P.D * P.Y * P.M : ℕ) : ℝ) * s
        let y := (P.N₀ : ℝ) * t₀
        let p1 := cellPtW x y (P.H : ℝ) r_tilde u u'
        let p2 := cellPtW x y (P.H : ℝ) r_tilde u' u
        (((setInd P.U a * setInd P.U b *
          (if (P.T a).1 ≤ p1 ∧ p1 ≤ (P.T a).2 then (1 : ℝ) else 0) *
          (if (P.T b).1 ≤ p2 ∧ p2 ≤ (P.T b).2 then (1 : ℝ) else 0)) : ℝ) : ℂ) *
        (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
          P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
          H_min_rel P ((-detw) / (d : ℤ)) a b)

def avgMW : ℂ :=
  ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r_tilde : ℝ => M_RW P s t₀ r_tilde)))

/-! ## 1. Auxiliary definitions for the proof -/

/-- The normalisation `A = D Y M`. -/
def Areal : ℝ := (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ)

/-- Primitive relative vectors in the window. -/
def primW : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
    (fun w => Int.gcd w.1 w.2 = 1)

/-- Relative states (independent of `(s, t₀, r̃)`). -/
def WC : Finset ((ℤ × ℤ) × ℕ) := primW P ×ˢ C_set P

/-- The validLoop predicate of `M_RW`. -/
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

/-- The edge factor of `M_RW` without the cell indicators (depends only on `γ`). -/
def relEdgeW (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((setInd P.U a * setInd P.U b : ℝ) : ℂ) *
    (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
      P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ)) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

/-- The weight of a relative loop (without the local density and cell indicators). -/
def wtW (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℂ :=
  (κ_J P : ℂ) * ∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ)

/-- The cell condition of one transition `u → u'` at base coordinates `q = (s, t₀, r̃)`. -/
abbrev edgeCellOK (q : ℝ × ℝ × ℝ) (u u' : (ℤ × ℤ) × ℕ) : Prop :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let x := ((P.D * P.Y * P.M : ℕ) : ℝ) * q.1
  let y := (P.N₀ : ℝ) * q.2.1
  let p1 := cellPtW x y (P.H : ℝ) q.2.2 u u'
  let p2 := cellPtW x y (P.H : ℝ) q.2.2 u' u
  ((P.T a).1 ≤ p1 ∧ p1 ≤ (P.T a).2) ∧ ((P.T b).1 ≤ p2 ∧ p2 ≤ (P.T b).2)

/-- The region of `(s, t₀, r̃)` in which the loop `γ` contributes to `M_RW`. -/
def RegionW (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | (∀ j, q ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∧
      goodState P (γ j).2 (r_rel (γ j).1 q.2.2) ∧
      P.ext (γ j).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 q)) ∧
    (∀ j : Fin (2 * RR P), edgeCellOK P q (γ j.castSucc) (γ j.succ))}

/-- Base triples `(α, x, y)`. -/
def Base : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range P.H ×ˢ B_D P).filter (fun t => inFiber P t.1 t.2)

def zOf (t : ℕ × ℕ × ℕ) : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (P.H : ℤ)

def x0Of (t : ℕ × ℕ × ℕ) : ℕ := (((zOf P t : ℤ) : ZMod t.2.1)⁻¹).val

def kOf (t : ℕ × ℕ × ℕ) : ℤ := (zOf P t * (x0Of P t : ℤ) - 1) / (t.2.1 : ℤ)

/-- The lattice basis map `w ↦ w.1 v + w.2 g`, `g = (x₀, α x₀ + H k)`. -/
def vtx (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ),
   w.1 * (t.2.2 : ℤ) + w.2 * ((t.1 : ℤ) * (x0Of P t : ℤ) + (P.H : ℤ) * kOf P t))

/-- The coordinates `(s, t₀, r̃)` of a base triple. -/
def phi (t : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ), r_fib P t.1 t.2)

/-- Base triples satisfying the line congruences of `γ`. -/
def Xg (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Base P).filter (fun t => ∀ p ∈ Pset γ,
    (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ))

/-- The lattice count attached to `γ`. -/
def cntW (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℕ :=
  ((Xg P γ).filter (fun t => phi P t ∈ RegionW P γ)).card

/-- Fiber walks based at `t`. -/
def FW (t : ℕ × ℕ × ℕ) : Finset (Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P t.1)).filter
    (fun γ' => (γ' 0).1 = t.2 ∧ (γ' (Fin.last (2 * RR P))).1 = t.2)

def walkWtW (t : ℕ × ℕ × ℕ) (γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) : ℂ :=
  ∏ j : Fin (2 * RR P), K_Aw P t.1 (γ' j.castSucc) (γ' j.succ)

def liftWalk (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ :=
  fun j => (toNat2 (vtx P t (γ j).1), (γ j).2)

abbrev condTW (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  phi P t ∈ RegionW P γ ∧ ∀ j, ((γ j).2 : ℤ) ∣ (vtx P t (γ j).1).1

/-- The one-dimensional goodState set, relaxed where `ℓ < 1/16`. -/
def goodSet (w : ℤ × ℤ) (c : ℕ) : Set ℝ :=
  {r | 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) → goodState P c (r_rel w r)}

/-! ## 2. Size functions -/

/-- A bound for all products of marks. -/
def Ymax : ℝ := Real.exp (2 * (P.k : ℝ) * (Lg P) ^ P.θ₂)

/-- The switching-set size bound for `ext`. -/
def ZB : ℝ := Real.exp ((Lg P) ^ P.θ₂) * (P.D : ℝ) * (P.Y : ℝ)

def TB1 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) +
    2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3

def TB2 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) + 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2

def XB : ℝ :=
  (2 * (RR P : ℝ) + 1) *
    (520000 * ((W_bound P : ℝ) + 1) +
      2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) +
      ZB P * (160000000 * ((W_bound P : ℝ) + 1)))

def NminB : ℝ := 92 * (W_bound P : ℝ) + 92

def WtB : ℝ :=
  ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) *
    ((30 : ℝ) ^ P.k) ^ (2 * RR P)

/-- The exponent `σ` of the size scale, strictly between `ϱ + θ₂` and `1`. -/
def sig : ℝ := (1 + P.ϱ + P.θ₂) / 2

def Lam : ℝ := Real.exp ((Lg P) ^ (sig P))

/-! ## 3. Bridge lemmas to `KcSec10.W` definitions -/

lemma K_Tw_eq_defs (u u' : (ℕ × ℕ) × ℕ) :
    K_Tw P u u' =
      KcSec10.W.KTw P.H P.k P.lam P.η P.ψ P.A₀ (JJ P) P.Y P.D (cellTW P.U P.T) u u' := by
  rfl

lemma S_fiber_eq_defs (α : ℕ) :
    S_fiber P α = KcSec10.W.SFiber P.H P.k P.lam (JJ P) P.M P.N₀ P.Y P.D α := by
  rfl

lemma r_fib_eq_defs (α : ℕ) (v : ℕ × ℕ) :
    r_fib P α v = KcSec10.W.rFib P.H α v := by
  rfl

lemma r2_fib_eq_defs (α : ℕ) (v : ℕ × ℕ) :
    r2_fib P α v = KcSec10.W.r2Fib P.H α v := by
  rfl

lemma κ_J_eq_defs : κ_J P = KcSec10.W.kappaJ P.H P.k P.lam (JJ P) := by
  rfl

end

/-- The hypotheses on the parameters. -/
structure HypW (P : PrmW) : Prop where
  hθ0 : 0 < P.θ₂
  hθ1 : P.θ₂ < 1 / 2
  hι : 0 < P.ι
  hϱι : P.θ₂ + P.ι < P.ϱ
  hϱ1 : P.ϱ < 1 - P.θ₂
  hδ0 : 0 < P.δ
  hδ1 : P.δ ≤ 1 / 2
  hA₀ : 0 < P.A₀
  hk : 1 ≤ P.k
  hg₁ : P.g₁ ≤ 1
  hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1
  hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1
  hψ5 : ∀ u, 5 ≤ |u| → P.ψ u = 0
  hH : 4 ≤ P.H
  hlam1 : 2 * Real.log (Real.log (P.H : ℝ)) ≤ P.lam 1
  hlamk : P.lam P.k ≤ Real.log (P.H : ℝ) ^ P.θ₂
  hlam7 : ∀ i : ℕ, 1 ≤ i → i < P.k → 7 * P.lam i ≤ P.lam (i + 1)
  hM : (P.H : ℝ) ^ P.δ ≤ (P.M : ℝ)
  hN : (P.H : ℝ) ^ P.δ ≤ (P.N₀ : ℝ)
  hMN : P.M * P.N₀ ≤ P.H
  hY1 : 1 ≤ P.Y
  hHYMN : (P.H : ℝ) ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)
  hAY : (A_Y P).Nonempty
  hD1 : 1 ≤ P.D
  hDhi : P.D ≤ (4 * P.Y) ^ (2 * JJ P)
  hext_per : ∀ c ρ (m : ℤ), P.ext c (ρ + (m : ℝ)) ↔ P.ext c ρ
  hext_sw : ∀ c ∈ C_set P, ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ ZB P ∧
    ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ ρ')) →
      (P.ext c ρ ↔ P.ext c ρ')

end KcSec10.W.TR
