import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Stmts
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface93
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs

/-!
# Regular-shift (`0 < |N| ≤ x^θ`, `θ < 1/2`, exclusion modulus `N`) sharp definitions

Defines the exclusion-modulus mark sets `markSetR`, `AsetR`, `VmassR`, `markSet71R`, `Aset71R`,
`Vmass71R`, the sharp regular-shift parameter hypothesis `ParamHypR` (parameterized by `t` so it
simultaneously covers both `Cor132` and the sharp `k ≥ 7` regime `2 F < ι k ∧ F + ϱ < ι k`), all
block interfaces (mirroring `KcShiftSharp`), and core elementary bounds (`totient_ratio_le`,
`ser_le_polylog`, `divisor_bound_rpow`, `VmassR_lower`, `x_large_reg`).
-/

namespace KcShiftReg

open Finset Complex Filter KcShiftTII KcShiftP71 KcShiftSharp

section Defs

open Classical

/-- Bad shift predicate (Definition 12.1 of Karalis--Cleveland v4). -/
def badShift (x ζ A₀ : ℝ) (H : ℕ) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧
    (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧
      1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧
    ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ

/-! ## Parameters for regular shifts `0 < |N| ≤ x^θ` (`0 < θ < 1/2`) -/

noncomputable def m0R (θ : ℝ) : ℝ := 1 / 2 - θ
noncomputable def deltaR (θ : ℝ) : ℝ := m0R θ / 8
noncomputable def eps1R (θ : ℝ) : ℝ := m0R θ / 8
noncomputable def VexpR (θ : ℝ) : ℝ := θ + 3 * m0R θ / 8
noncomputable def csR (θ : ℝ) : ℝ := (eps1R θ) ^ 3 / 4800

noncomputable def FparR (C E ζ : ℝ) : ℝ := E + 4 * C - 2 * ζ
noncomputable def A0R (t : ℝ) : ℝ := t + 1
noncomputable def c0R (t : ℝ) (k : ℕ) : ℝ := 2 * (k : ℝ) + 3 * A0R t + 1
noncomputable def EsR (E t : ℝ) : ℝ := E + 9 * A0R t + 1
noncomputable def D1R (C E t : ℝ) : ℝ := (EsR E t + 2 * A0R t + 4 * C + 3) / 2

noncomputable def B0R (θ ι C E t : ℝ) (k : ℕ) : ℝ :=
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0R t + 3))
    (10 * (c0R t k + t + 2))) ((6 * D1R C E t + 3 * (k : ℝ) + 4) / csR θ)

/-- Sharp regular-shift parameter hypothesis parameterized by `t ∈ (F, min (F + 1) (min (ι k / 2) (ι k - ϱ)))`. -/
def ParamHypR (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ) : Prop :=
  0 < θ ∧ θ < 1 / 2 ∧
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 5 / 6 ≤ ζ ∧
  0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
  0 < C ∧ 0 < E ∧
  0 < FparR C E ζ ∧ 1 ≤ k ∧
  FparR C E ζ < t ∧
  2 * t < ι * (k : ℝ) ∧ t + ϱ < ι * (k : ℝ)

/-! ## Type II objects with exclusion modulus `N` -/

/-- Prime mark set `P_i` excluding primes dividing `N`. -/
noncomputable def markSetR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
    (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

def InAR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)).card = 1

noncomputable def AsetR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (InAR x N k lam)

noncomputable def AYR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InAR x N k lam)

noncomputable def VmassR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSetR x N k lam i, (1 : ℝ) / (ℓ : ℝ)

noncomputable def GhR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (VmassR x N k lam : ℂ)) *
      ∑ a ∈ (AsetR x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a)
  else 0

def isProdCardR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (m c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSetR x N k lam i).powersetCard m) ∧
    c = ∏ i : Fin k, ∏ p ∈ S i, p

def isProdOnR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (U : Finset (Fin k)) (a : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ markSetR x N k lam i) ∧ a = ∏ i ∈ U, f i

noncomputable def kappaJR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J : ℕ) : ℝ :=
  ((Nat.factorial (J + 1) : ℝ) ^ k) / (VmassR x N k lam ^ (J + 1))

noncomputable def CsetDR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCardR x N k lam (J + 1) c ∧ D * Y * M₁ ≤ c * b)

noncomputable def QYR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1),
    ‖∑ a ∈ AYR x N k lam Y, ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a *
      ∑ m ∈ I₁, ∑ n ∈ I₂, if ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
        then α m * β n else 0‖ ^ 2

noncomputable def QmajYR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AYR x N k lam Y, ∑ b ∈ AYR x N k lam Y,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      α m * star (α r) * β n * star (β s) *
      Hmaj x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

noncomputable def SminPrimR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ ζ : ℝ) (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℂ :=
  let I₁ := (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N.natAbs)
  let I₂ := Finset.Ioc c₂ d₂
  ∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
          Nat.Coprime m s ∧ Nat.Coprime r n then
        ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
      else 0

noncomputable def stateSetR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ g : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  ((boxD D Y M₁ M₂).filter (inFiber N g)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) c)).image
      (fun c => (v, c)))

/-- Sharp good states with test `(G1#)` and `(G2)`, using exclusion-modulus marks `markSetR`. -/
def goodStateR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AYR x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOnR x N k lam (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOnR x N k lam (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSetR x N k lam i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter
      (fun b => b ∈ AYR x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

noncomputable def KTR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ AYR x N k lam Y ∧ a ∈ AYR x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * VmassR x N k lam) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
      Hmin x N ψ A₀ Y (detv / (d : ℤ)) a b
  else 0

noncomputable def KASR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodStateR x N k lam D Y u.2 (rFib N g u.1) ∧ goodStateR x N k lam D Y u'.2 (rFib N g u'.1)
  then KTR x N k lam η ψ A₀ h J D Y u u' else 0

noncomputable def fDR (x : ℝ) (N : ℤ) (ζ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ)
    (u : (ℕ × ℕ) × ℕ) : ℂ :=
  if (u.1.1 / u.2) ∈ (Finset.Ioc a b).filter
        (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
          Nat.Coprime m N.natAbs) ∧
      u.1.2 ∈ Finset.Ioc c₂ d₂
  then α (u.1.1 / u.2) * β u.1.2 else 0

noncomputable def ApowSR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSetR x N k lam J D Y M₁ M₂ g,
      KASR x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

noncomputable def TRSR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJR x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) c),
        ApowSR x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

noncomputable def relStatesSR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCardR x N k lam (J + 1)))).filter
    (fun sc => goodStateR x N k lam D Y sc.2 (rRel sc.1 r))

def validLoopR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (R D Y : ℕ)
    (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * R),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ AYR x N k lam Y ∧ (u'.2 / d) ∈ AYR x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

noncomputable def MRSR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      relStatesSR x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoopR x N k lam R D Y),
    (kappaJR x N k lam J : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * R),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * VmassR x N k lam) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
          HminRel x ψ A₀ Y ((-detw) / (d : ℤ)) a b)

noncomputable def pairTDR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJR x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSetR x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSetR x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fDR x N ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KTR x N k lam η ψ A₀ h (Jpar x ι) D Y u u' *
          fDR x N ζ a b c₂ d₂ (fun m => star (α m)) β u'

noncomputable def pairADSR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJR x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSetR x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSetR x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fDR x N ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KASR x N k lam η ψ A₀ h (Jpar x ι) D Y g u u' *
          fDR x N ζ a b c₂ d₂ (fun m => star (α m)) β u'

def MinorRangesR (x δ : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J M₁ M₂ Y D : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ δ ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    1 ≤ Y ∧ (AYR x N k lam Y).Nonempty ∧
    1 ≤ D ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) ∧ D ≤ (4 * Y) ^ (2 * J)

/-- Admissible Type II data for regular shifts `0 < |N| ≤ x^θ` with `M₁ ≥ x^(deltaR θ)`,
`M₂ ≥ x^(VexpR θ)`, and both `α, β` rough and coprime to `N`. -/
def TIIDataR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ θ₂ C ζ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧
  x ^ (deltaR θ) ≤ (M₁ : ℝ) ∧ x ^ (VexpR θ) ≤ (M₂ : ℝ) ∧
  x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
  M₁ ≤ a ∧ a ≤ b ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 2 * M₂ ∧
  (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
  (∀ m, ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N.natAbs) → α m = 0) ∧
  (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ (n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ)) ∧
    Nat.Coprime n N.natAbs) → β n = 0)

/-- Regular-shift character-twist condition `M*(α; N; A₀, A₁)` for moduli `q = |N| * κ`, `κ ≤ L^{A₀}`. -/
def CondMStarR (x : ℝ) (N : ℤ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
    (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ Real.log x ^ A₀ ∧ q = N.natAbs * κ) →
    ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
    ∀ t : ℝ, |t| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-A₁)

/-! ## Prop 7.1 / Cor 13.2 objects with exclusion modulus `N` -/

noncomputable def markSet71R (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
    (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

def InA71R (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i)).card = 1

noncomputable def Aset71R (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter (InA71R N k lam)

noncomputable def Vmass71R (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet71R N k lam i, (1 : ℝ) / (ℓ : ℝ)

noncomputable def lhs71R (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71R N k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N,
    if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    then Real.log (p : ℝ) * W (q : ℝ) else 0

noncomputable def main71R (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71R N k lam, Sa N a * ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
    then W (q : ℝ) else 0

noncomputable def F71R (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  (1 / Vmass71R N k lam) * ∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

def WJ71R (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) ∧ (∀ s t : ℝ, s ≤ t → W s ≤ W t) ∧
    (∀ a ∈ Aset71R N k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)

/-- Two-cutoff Type I main-term sum `B(v; U, V)`. -/
noncomputable def Bp2 (z U V : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor U), nuz z d / (d.totient : ℝ) *
      (Real.log (n : ℝ) - Real.log (d : ℝ)) -
    ∑ d ∈ Finset.Icc 1 (Nat.floor U), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) /
        ((d * ℓ).totient : ℝ)

/-! ## Block statements for the regular-shift sharp engine -/

/-- Regular-shift Section 3.1 Cauchy--Schwarz with density `ς`. -/
def SquareRStmt : Prop :=
  ∀ (θ θ₂ ζ C B₀ : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 →
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam B₀ θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AYR x N k lam (2 ^ j)).Nonempty →
      QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς

/-- Regular-shift Proposition 3.3 (major arcs using `Lem113`, `Lem114`, `Lem115`, `CondMStarR`). -/
def Prop33RStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
    CondMStarR x N (A0R t) (EsR E t + 10 * A0R t + 4 * C + 10) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖QmajYR x N k lam η ψ (A0R t) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Regular-shift excision block. -/
def ExciseRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ (A0R t) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimR x N k lam η ψ (A0R t) ζ h a b c₂ d₂ Y α β‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Regular-shift Lemma 9.3 dyadic covering block (no `|N|` loss in `SabsPrim`). -/
def L93SabsRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖SminPrimR x N k lam η ψ (A0R t) ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ C2Red.DyadicR x ι lam Y,
        ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Regular-shift dyadic scale sum `sdSumR`. -/
def SDSumRStmt : Prop :=
  ∀ (θ θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 →
    0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ → 36 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ C2Red.DyadicR x ι lam Y,
      (kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
        (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

/-- Regular-shift bad-state removal block. -/
def MinBadRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Family x k lam (B0R θ ι C E t k) θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRangesR x (deltaR θ) N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ‖pairTDR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α β D -
        pairADSR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
      C₀ * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

/-- Regular-shift transfer block (`TR = M_R` up to negligible error). -/
def MinTransferRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Family x k lam (B0R θ ι C E t k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRangesR x (deltaR θ) N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Msup : ℝ, 0 ≤ Msup →
    (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖MRSR x N k lam η ψ (A0R t) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
          (Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤ Msup) →
    ‖TRSR x N k lam η ψ (A0R t) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
        (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
      C₀ * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * FparR C E ζ))

/-- Regular-shift sharp model contraction block (`2 t < ι k ∧ t + ϱ < ι k`, exclusion modulus `N`). -/
def MinContrRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Family x k lam (B0R θ ι C E t k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRangesR x (deltaR θ) N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MRSR x N k lam η ψ (A0R t) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
        (Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤
      C₀ * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * FparR C E ζ)

/-- Regular-shift Proposition 3.4 (minor arcs). -/
def Prop34RStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ (A0R t) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Regular-shift Theorem 2.3 with density `ς`. -/
def Thm23RStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataR x N k lam (B0R θ ι C E t k) θ θ₂ C ζ M₁ M₂ a b c₂ d₂ α β →
    CondMStarR x N (A0R t) (EsR E t + 10 * A0R t + 4 * C + 10) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Regular-shift Corollary 6.2 (Perron transfer with multiplier-dependent intervals). -/
def Cor62RStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ θ → ¬ badShift x ζ (A0R t) N.natAbs →
  ∀ lam : ℕ → ℝ, Family x k lam (B0R θ ι C E t k) θ₂ →
  ∀ M₁ M₂ a b : ℕ, x ^ (deltaR θ) ≤ (M₁ : ℝ) → x ^ (VexpR θ) ≤ (M₂ : ℝ) →
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
    M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b,
      (if (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        β n * (1 / (VmassR x N k lam : ℂ)) *
        ∑ a' ∈ (AsetR x N k lam).filter (fun a' =>
          0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
          u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
          c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

/-- Regular-shift Type II part of Proposition 7.1 (`U = x^(deltaR θ)`, `V = x^(VexpR θ)`). -/
def TypeIIRStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ badShift x ζ (A0R t) N.natAbs →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B0R θ ι C E t k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71R x N k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (deltaR θ)) (x ^ (VexpR θ))
        (F71R x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

/-- Regular-shift Type I main-term block `B5` with general cutoffs `U = x^δ`, `V = x^(Vexp)` and `|N| ≤ x^θ`. -/
def B5RStmt : Prop :=
  ∀ θ ζ' : ℝ, 0 < θ → θ < 1 / 2 → 5 / 6 ≤ ζ' → ζ' < 1 → ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ a : ℕ, 1 ≤ a → Nat.Coprime a N.natAbs →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ')) →
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
    |KcShiftP71.TypeI.VaZ (Real.exp (Real.log x ^ ζ')) N a *
        Bp2 (Real.exp (Real.log x ^ ζ')) (x ^ (deltaR θ)) (x ^ (VexpR θ)) n - Sa N a| ≤
      C * Real.log x ^ (-A)

/-- Regular-shift Type I part of Proposition 7.1 (`U = x^(deltaR θ)`, `V = x^(VexpR θ)`). -/
def TypeIRStmt : Prop :=
  ∀ (θ θ₂ ζ' : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 →
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → 5 / 6 ≤ ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 36 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71R x N k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (deltaR θ)) (F71R x N k lam W u v) -
        T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (deltaR θ)) (x ^ (VexpR θ))
          (F71R x N k lam W u v) -
        (1 / Vmass71R N k lam) * main71R x N k lam W u v| ≤ C₀ * x * Real.log x ^ (-A)

/-- Regular-shift LHS prime-power trimming. -/
def LhsRStmt : Prop :=
  ∀ (θ θ₂ ζ' : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 →
    0 < θ₂ → θ₂ < ζ' → ζ' < 1 → 1 ≤ k → ∀ B₀ : ℝ, 36 ≤ B₀ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71R x N k lam W u v →
    |Vmass71R N k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ')) n *
          F71R x N k lam W u v n) - lhs71R x N k lam W u v| ≤ x ^ (2 / 3 : ℝ)

/-- Regular-shift sharp Proposition 7.1. -/
def Prop71RStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ badShift x ζ (A0R t) N.natAbs →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B0R θ ι C E t k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71R x N k lam W u v →
    |lhs71R x N k lam W u v - main71R x N k lam W u v| ≤
      C₀ * (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
        x * Real.log x ^ (-A))

/-- Regular-shift sharp Corollary 13.2 (first assertion; covers both `Cor132` and sharp `k ≥ 7`). -/
def Cor132SharpStmt : Prop :=
  ∀ (θ θ₂ ζ ι ϱ C E t : ℝ) (k : ℕ), ParamHypR θ θ₂ ζ ι ϱ C E t k →
  ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x
  let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) =>
    ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ badShift x ζ (A0R t) N.natAbs →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B0R θ ι C E t k) θ₂ →
  ∀ u v : ℕ → ℝ, (∀ a ∈ Aset71R N k lam, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
    ∑ a ∈ Aset71R N k lam, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤
      C₀ * (Scl71 k lam * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))

/-- Regular-shift multiplier mass asymptotic (`Moreover` clause of Corollary 13.2). -/
def MassRStmt : Prop :=
  ∀ (θ θ₂ B₀ : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 → 0 < θ₂ → θ₂ < 1 / 2 → 36 ≤ B₀ → 1 ≤ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ →
    |∑ a ∈ Aset71R N k lam, Sa N a / (a : ℝ) - (Real.log 2) ^ k * Ser N| ≤
      C₀ * (Real.log 2) ^ k * Ser N / Real.log L ∧
    (2 : ℝ) ^ (-(k : ℝ)) ≤ ∑ a ∈ Aset71R N k lam, Sa N a / (a : ℝ) ∧
    ∑ a ∈ Aset71R N k lam, Sa N a / (a : ℝ) ≤ 2 * Ser N

end Defs

/-! ## Core elementary lemmas -/

section Lemmas

open Classical

lemma paramHypR_facts {θ θ₂ ζ ι ϱ C E t : ℝ} {k : ℕ}
    (h : ParamHypR θ θ₂ ζ ι ϱ C E t k) :
    0 < m0R θ ∧ m0R θ < 1 / 2 ∧
    0 < deltaR θ ∧ deltaR θ < 1 / 16 ∧
    0 < eps1R θ ∧ eps1R θ < 1 / 16 ∧
    θ + eps1R θ < VexpR θ ∧ deltaR θ + VexpR θ < 1 / 2 ∧ deltaR θ < VexpR θ ∧
    0 < csR θ ∧ csR θ < 1 / 10000000 ∧
    1 < A0R t ∧ 0 < EsR E t ∧ 0 < D1R C E t ∧
    36 ≤ B0R θ ι C E t k ∧
    50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3) ≤ B0R θ ι C E t k ∧
    200 * (2 * t + 2 * (1 + 3 * A0R t + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A0R t + 20) ≤
      B0R θ ι C E t k ∧
    12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0R t + 3) ≤ B0R θ ι C E t k ∧
    10 * (c0R t k + t + 2) ≤ B0R θ ι C E t k ∧
    (6 * D1R C E t + 3 * (k : ℝ) + 4) / csR θ ≤ B0R θ ι C E t k := by
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, hι0, hθιϱ, hϱ1, hC, hE, hF, hk, hFt, h2t, htϱ⟩ := h
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm0_pos : 0 < m0R θ := by unfold m0R; linarith only [hθh]
  have hm0_lt : m0R θ < 1 / 2 := by unfold m0R; linarith only [hθ0]
  have hd_pos : 0 < deltaR θ := by unfold deltaR; linarith only [hm0_pos]
  have hd_lt : deltaR θ < 1 / 16 := by unfold deltaR; linarith only [hm0_lt]
  have he_pos : 0 < eps1R θ := by unfold eps1R; linarith only [hm0_pos]
  have he_lt : eps1R θ < 1 / 16 := by unfold eps1R; linarith only [hm0_lt]
  have hVe1 : θ + eps1R θ < VexpR θ := by unfold eps1R VexpR; linarith only [hm0_pos]
  have hVe2 : deltaR θ + VexpR θ < 1 / 2 := by unfold deltaR VexpR m0R; linarith only [hθh]
  have hdVe : deltaR θ < VexpR θ := by unfold deltaR VexpR; linarith only [hθ0, hm0_pos]
  have hcs_pos : 0 < csR θ := by unfold csR; positivity
  have hcs_lt : csR θ < 1 / 10000000 := by
    unfold csR
    have hpow : (eps1R θ) ^ 3 < (1 / 16 : ℝ) ^ 3 := pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
    linarith only [hpow]
  have ht_pos : 0 < t := lt_trans hF hFt
  have hA0_gt1 : 1 < A0R t := by unfold A0R; linarith only [ht_pos]
  have hEs_pos : 0 < EsR E t := by unfold EsR; linarith only [hE, hA0_gt1]
  have hD1_pos : 0 < D1R C E t := by unfold D1R; linarith only [hEs_pos, hA0_gt1, hC]
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0R t + 3) ≤ B0R θ ι C E t k :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 10 * (c0R t k + t + 2) ≤ B0R θ ι C E t k :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : (6 * D1R C E t + 3 * (k : ℝ) + 4) / csR θ ≤ B0R θ ι C E t k :=
    le_max_right _ _
  have hι1 : ι < 1 := by linarith only [hθ₂0, hθιϱ, hϱ1]
  have hϱ1' : ϱ < 1 := by linarith only [hθ₂0, hϱ1]
  have h2kι : 2 * (k : ℝ) * ι ≤ 2 * (k : ℝ) := by nlinarith only [hk1, hι1]
  have hkϱι : (k : ℝ) * (ϱ + ι) ≤ 2 * (k : ℝ) := by nlinarith only [hk1, hι1, hϱ1']
  have h6D1 : 6 * D1R C E t = 3 * E + 33 * A0R t + 12 * C + 12 := by unfold D1R EsR; ring
  have hnum_ge : 2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3 ≤
      6 * D1R C E t + 3 * (k : ℝ) + 4 := by
    linarith only [h6D1, h2kι, hE, hC, hA0_gt1, hk1]
  have hnum_pos : 0 < 2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3 := by
    have hki0 : 0 < 2 * (k : ℝ) * ι := by positivity
    linarith only [hki0, hE, hC, hA0_gt1]
  have hB50 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3) ≤ B0R θ ι C E t k := by
    have h1 : 50 * csR θ ≤ 1 := by linarith only [hcs_lt]
    have h2 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3) ≤
        (6 * D1R C E t + 3 * (k : ℝ) + 4) / csR θ := by
      rw [le_div_iff₀ hcs_pos]
      nlinarith only [h1, hnum_ge, hnum_pos, hcs_pos]
    exact h2.trans hB3
  have hB200 : 200 * (2 * t + 2 * (1 + 3 * A0R t + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
      20 * A0R t + 20) ≤ B0R θ ι C E t k := by
    have htA : t < A0R t := by unfold A0R; linarith
    have hlin : 2 * t + 2 * (1 + 3 * A0R t + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A0R t + 20 ≤
        2 * (6 * D1R C E t + 3 * (k : ℝ) + 4) := by
      linarith only [h6D1, htA, hkϱι, hE, hC, hA0_gt1, hk1]
    have hlin0 : 0 < 2 * t + 2 * (1 + 3 * A0R t + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
        20 * A0R t + 20 := by
      have hϱ0 : 0 < ϱ := by linarith only [hθ₂0, hι0, hθιϱ]
      have : 0 ≤ (k : ℝ) * (ϱ + ι) := by positivity
      linarith only [ht_pos, hA0_gt1, hk1, this]
    have h1 : 400 * csR θ ≤ 1 := by linarith only [hcs_lt]
    have h2 : 200 * (2 * t + 2 * (1 + 3 * A0R t + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
        20 * A0R t + 20) ≤ (6 * D1R C E t + 3 * (k : ℝ) + 4) / csR θ := by
      rw [le_div_iff₀ hcs_pos]
      nlinarith only [h1, hlin, hlin0, hcs_pos]
    exact h2.trans hB3
  have hB36 : 36 ≤ B0R θ ι C E t k := by
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, hE, hC, hA0_gt1, this]
  exact ⟨hm0_pos, hm0_lt, hd_pos, hd_lt, he_pos, he_lt, hVe1, hVe2, hdVe, hcs_pos, hcs_lt,
    hA0_gt1, hEs_pos, hD1_pos, hB36, hB50, hB200, hB1, hB2, hB3⟩

lemma card_primeFactors_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ n.primeFactors.card ≤ n := by
    calc (2 : ℕ) ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hpowR : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

lemma prod_prime_ratio_le_succ_card (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hne : s.Nonempty
    · set m := s.max' hne
      have hm_mem : m ∈ s := Finset.max'_mem s hne
      set s' := s.erase m
      have hs'_ssub : s' ⊂ s := Finset.erase_ssubset hm_mem
      have hs'_ge2 : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_of_mem_erase hp)
      have hih := ih s' hs'_ssub hs'_ge2
      have hcard_eq : s.card = s'.card + 1 := (Finset.card_erase_add_one hm_mem).symm
      have hm_ge : s.card + 1 ≤ m := by
        have hsub : s ⊆ Finset.Icc 2 m := by
          intro p hp
          exact Finset.mem_Icc.mpr ⟨hs p hp, Finset.le_max' s p hp⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have hm2 := hs m hm_mem
        omega
      have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
        have := hs m hm_mem
        exact_mod_cast (show 1 < m by omega)
      have hrat : (m : ℝ) / ((m : ℝ) - 1) ≤ ((s.card : ℝ) + 1) / (s.card : ℝ) := by
        have hsc0 : (0 : ℝ) < (s.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne
        rw [div_le_div_iff₀ (by linarith) hsc0]
        have hmR : (s.card : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
        nlinarith
      have hprod_eq : ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) =
          ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ s', ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [← Finset.mul_prod_erase s _ hm_mem]
      rw [hprod_eq]
      have hsc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hsc_eq : (s'.card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hcard_eq.symm
      have hprod_nn : 0 ≤ ∏ p ∈ s', ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs'_ge2 p hp
          exact div_nonneg (by linarith) (by linarith)
      calc ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ s', ((p : ℝ) / ((p : ℝ) - 1))
          ≤ (((s.card : ℝ) + 1) / (s.card : ℝ)) * ((s'.card : ℝ) + 1) :=
            mul_le_mul hrat hih hprod_nn (by positivity)
        _ = (s.card : ℝ) + 1 := by rw [hsc_eq, div_mul_cancel₀ _ hsc_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

lemma totient_ratio_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
  have htotQ : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congr_arg (Rat.cast (K := ℝ)) htotQ
    simpa [Rat.cast_prod] using h
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv : (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [htot, div_mul_eq_div_div, div_self hn0.ne', one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hinv]
  have h1 := prod_prime_ratio_le_succ_card n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 := card_primeFactors_le_two_log hn
  linarith

lemma ser_nonneg (N : ℤ) : 0 ≤ Ser N := by
  unfold Ser
  have hT : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    apply tprod_nonneg
    intro p
    split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  have hP : 0 ≤ ∏ p ∈ N.natAbs.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by linarith)
    · norm_num
  positivity

private lemma prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma prod_le_one_real' {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    ∏ a ∈ s, f a ≤ 1 := by
  simpa using prod_le_prod_real s f (fun _ => (1 : ℝ)) hf0 hf1

lemma ser_le_polylog {N : ℤ} (hN : N ≠ 0) :
    Ser N ≤ 2 * (2 * Real.log (N.natAbs : ℝ) + 1) ^ 2 := by
  unfold Ser
  have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  have htwin : ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
    by_cases hmp : Multipliable (fun p : ℕ =>
        if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
    · have hle : ∀ s : Finset ℕ, ∏ p ∈ s,
          (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
        intro s
        refine prod_le_one_real' s _ (fun p _ => ?_) (fun p _ => ?_)
        · split_ifs with h
          · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
            have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
            have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
            linarith
          · norm_num
        · split_ifs with h
          · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
            have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
          · norm_num
      exact le_of_tendsto hmp.hasProd (Filter.Eventually.of_forall hle)
    · rw [tprod_eq_one_of_not_multipliable hmp]
  have htwin0 : 0 ≤ ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    apply tprod_nonneg; intro p; split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  have hfac : ∏ p ∈ N.natAbs.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      (∏ p ∈ N.natAbs.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 := by
    rw [← Finset.prod_pow]
    refine prod_le_prod_real N.natAbs.primeFactors _ _ (fun p _ => ?_) (fun p hp => ?_)
    · split_ifs with h
      · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      split_ifs with h
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
        rw [div_pow, div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
        nlinarith
      · have hge1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
          rw [one_le_div (by linarith)]; linarith
        nlinarith
  have hprod_le : ∏ p ∈ N.natAbs.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      2 * Real.log (N.natAbs : ℝ) + 1 := by
    have h1 := prod_prime_ratio_le_succ_card N.natAbs.primeFactors
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 := card_primeFactors_le_two_log hN1
    linarith
  have hprod_nn : 0 ≤ ∏ p ∈ N.natAbs.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
  have hsq : (∏ p ∈ N.natAbs.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 ≤
      (2 * Real.log (N.natAbs : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hprod_nn hprod_le 2
  have hP_nn : 0 ≤ ∏ p ∈ N.natAbs.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by linarith)
    · norm_num
  have hP_le := hfac.trans hsq
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ N.natAbs.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ 2 * 1 * (2 * Real.log (N.natAbs : ℝ) + 1) ^ 2 := by nlinarith
    _ = 2 * (2 * Real.log (N.natAbs : ℝ) + 1) ^ 2 := by ring

private lemma prod_rpow_eq {α : Type*} (s : Finset α) (f : α → ℝ) (e : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, f a) ^ e = ∏ a ∈ s, (f a) ^ e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

/-- Standard divisor bound `τ(n) ≤ C_ε n^ε` for all `n ≥ 1`. -/
lemma divisor_bound_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℝ := 1 / (ε * Real.log 2) + 1 with hKdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    have hpos : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith [hKdef]
  set P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) with hPdef
  refine ⟨K ^ P, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hn_prod : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    have hnat : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hcast := congr_arg (Nat.cast (R := ℝ)) hnat.symm
      simpa [Nat.cast_prod, Nat.cast_pow] using hcast
    rw [h1, prod_rpow_eq _ _ _ (fun p _ => by positivity)]
  rw [hcard, hn_prod]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤
        (if p ≤ P then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set v := n.factorization p
    have hv_pow : ((p : ℝ) ^ v) ^ ε = ((p : ℝ) ^ ε) ^ v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
        Real.rpow_mul (by linarith), Real.rpow_natCast]
    rw [hv_pow]
    split_ifs with hpP
    · have h2p : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
      have hexp : 1 + (ε * Real.log 2) * (v : ℝ) ≤ ((2 : ℝ) ^ ε) ^ v := by
        have h1 := Real.add_one_le_exp ((ε * Real.log 2) * (v : ℝ))
        have h2 : Real.exp ((ε * Real.log 2) * (v : ℝ)) = ((2 : ℝ) ^ ε) ^ v := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
          congr 1; ring
        linarith
      have hpow_le : ((2 : ℝ) ^ ε) ^ v ≤ ((p : ℝ) ^ ε) ^ v :=
        pow_le_pow_left₀ (by positivity) h2p v
      have hKmul : ((v : ℝ) + 1) ≤ K * (1 + (ε * Real.log 2) * (v : ℝ)) := by
        rw [hKdef]
        have h1 : (1 / (ε * Real.log 2)) * ((ε * Real.log 2) * (v : ℝ)) = (v : ℝ) := by
          field_simp [hε.ne', hlog2.ne']
        have hnn1 : 0 ≤ 1 / (ε * Real.log 2) := by positivity
        have hnn2 : 0 ≤ (ε * Real.log 2) * (v : ℝ) := by positivity
        nlinarith
      exact hKmul.trans (mul_le_mul_of_nonneg_left (hexp.trans hpow_le) (by linarith))
    · rw [one_mul]
      have hlt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
        have h1 : P < p := Nat.lt_of_not_ge hpP
        have h2 : (P : ℝ) < (p : ℝ) := by exact_mod_cast h1
        exact lt_of_le_of_lt (Nat.le_ceil _) h2
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 := Real.rpow_le_rpow (by positivity) hlt.le hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
        exact h1
      have hv2 : ((v : ℝ) + 1) ≤ (2 : ℝ) ^ v := by
        have : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
        exact_mod_cast this
      exact hv2.trans (pow_le_pow_left₀ (by norm_num) h2le v)
  have hprod_le : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, (if p ≤ P then K else 1)) *
        ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [← Finset.prod_mul_distrib]
    exact prod_le_prod_real n.primeFactors _ _ (fun _ _ => by positivity) hfactor
  have hKprod : ∏ p ∈ n.primeFactors, (if p ≤ P then K else 1) ≤ K ^ P := by
    rw [← Finset.prod_filter]
    have hsub : n.primeFactors.filter (fun p => p ≤ P) ⊆ Finset.Icc 1 P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
    have hc : (n.primeFactors.filter (fun p => p ≤ P)).card ≤ P := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hK1 hc
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hKprod (Finset.prod_nonneg fun _ _ => by positivity))

/-- Removing primes dividing `N` (`|N| ≤ x`) from `markSet` removes at most `2 L / exp(lam 1)` of reciprocal mass. -/
lemma sum_inv_markSet_diff_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hx : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hF : Family x k lam B₀ θ₂) (hB0 : 2 ≤ B₀) (i : Fin k) :
    ∑ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs), (1 : ℝ) / (ℓ : ℝ) ≤
      2 * Real.log x / Real.exp (lam 1) := by
  have hxpos : 0 < x := by linarith
  have hL1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hxpos]; linarith [Real.exp_one_lt_d9]
  have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  have hlam_mono : lam 1 ≤ lam ((i : ℕ) + 1) :=
    HA.lam_one_le hF (by linarith) hL1 ((i : ℕ) + 1) (by omega) (by omega)
  have hsub : (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs) ⊆ N.natAbs.primeFactors := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    unfold markSet at hℓ
    rw [Finset.mem_filter] at hℓ
    exact Nat.mem_primeFactors.mpr ⟨hℓ.1.2.1, hℓ.2, Int.natAbs_ne_zero.mpr hN⟩
  have hcard : (((markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs)).card : ℝ) ≤
      2 * Real.log x := by
    have h1 : (((markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs)).card : ℝ) ≤
        (N.natAbs.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h2 := card_primeFactors_le_two_log hN1
    have h3 : Real.log (N.natAbs : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hN1) hNx
    linarith
  have hterm : ∀ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs),
      (1 : ℝ) / (ℓ : ℝ) ≤ 1 / Real.exp (lam 1) := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    unfold markSet at hℓ
    rw [Finset.mem_filter] at hℓ
    have h1 : Real.exp (lam 1) < (ℓ : ℝ) :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr hlam_mono) hℓ.1.2.2.1
    exact one_div_le_one_div_of_le (Real.exp_pos _) h1.le
  calc ∑ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs), (1 : ℝ) / (ℓ : ℝ)
      ≤ ∑ _ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs), (1 / Real.exp (lam 1)) :=
        Finset.sum_le_sum hterm
    _ = (((markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs)).card : ℝ) * (1 / Real.exp (lam 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log x) * (1 / Real.exp (lam 1)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * Real.log x / Real.exp (lam 1) := by ring

lemma markSetR_eq_filter (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) :
    markSetR x N k lam i = (markSet x N k lam i).filter (fun ℓ => ¬ (ℓ ∣ N.natAbs)) := by
  ext ℓ
  unfold markSetR markSet
  simp only [Finset.mem_filter]
  tauto

lemma sum_inv_markSetR_sub {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hx : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hF : Family x k lam B₀ θ₂) (hB0 : 2 ≤ B₀) (i : Fin k) :
    (∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ)) - 2 * Real.log x / Real.exp (lam 1) ≤
      ∑ ℓ ∈ markSetR x N k lam i, (1 : ℝ) / (ℓ : ℝ) ∧
    ∑ ℓ ∈ markSetR x N k lam i, (1 : ℝ) / (ℓ : ℝ) ≤
      ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  have hpart : ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ) =
      (∑ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs), (1 : ℝ) / (ℓ : ℝ)) +
      (∑ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ¬ (ℓ ∣ N.natAbs)), (1 : ℝ) / (ℓ : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [← markSetR_eq_filter] at hpart
  have hdiff := sum_inv_markSet_diff_le hx hN hNx hF hB0 i
  have hnn : 0 ≤ ∑ ℓ ∈ (markSet x N k lam i).filter (fun ℓ => ℓ ∣ N.natAbs), (1 : ℝ) / (ℓ : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact ⟨by linarith, by linarith⟩

lemma markSetR_disjoint {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSetR x N k lam i) (markSetR x N k lam j) := by
  rw [markSetR_eq_filter, markSetR_eq_filter]
  exact (HA.markSet_disjoint hF hB0 hL1 hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma primeFactors_eq_biUnion_of_inAR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (ha : InAR x N k lam a) :
    a.primeFactors = Finset.univ.biUnion (fun i : Fin k => a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)) := by
  have hsub : Finset.univ.biUnion (fun i : Fin k => a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)) ⊆
      a.primeFactors := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hi).1
  have hpw : (Set.univ : Set (Fin k)).PairwiseDisjoint
      (fun i : Fin k => a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    exact Finset.disjoint_left.mp (hdisj i j hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard : (Finset.univ.biUnion (fun i : Fin k => a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i))).card =
      a.primeFactors.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij)]
    simp only [ha.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ha.2.1]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

lemma coprime_of_inAR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (ha : InAR x N k lam a) (ha1 : 1 ≤ a) : Nat.Coprime a N.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd a N.natAbs).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpN : p ∣ N.natAbs := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
  rw [primeFactors_eq_biUnion_of_inAR hdisj ha] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
  have hmi := (Finset.mem_filter.mp hi).2
  unfold markSetR at hmi
  exact (Finset.mem_filter.mp hmi).2.2.2.2 hpN

lemma inAR_iff_inA_coprime {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j))
    (ha1 : 1 ≤ a) :
    InAR x N k lam a ↔ InA x N k lam a ∧ Nat.Coprime a N.natAbs := by
  have hdisjR : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j) := by
    intro i j hij
    rw [markSetR_eq_filter, markSetR_eq_filter]
    exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  constructor
  · intro ha
    have hcop := coprime_of_inAR hdisjR ha ha1
    refine ⟨⟨ha.1, ha.2.1, fun i => ?_⟩, hcop⟩
    have hfeq : a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i) =
        a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i) := by
      ext ℓ
      simp only [Finset.mem_filter, markSetR_eq_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun hdvd => ?_⟩
        have hℓa : ℓ ∣ a := Nat.dvd_of_mem_primeFactors h1
        have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors h1
        have h1d : ℓ ∣ Nat.gcd a N.natAbs := Nat.dvd_gcd hℓa hdvd
        rw [hcop.gcd_eq_one] at h1d
        exact hℓp.not_dvd_one h1d
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    rw [hfeq]; exact ha.2.2 i
  · rintro ⟨ha, hcop⟩
    refine ⟨ha.1, ha.2.1, fun i => ?_⟩
    have hfeq : a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i) =
        a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i) := by
      ext ℓ
      simp only [Finset.mem_filter, markSetR_eq_filter]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun hdvd => ?_⟩
        have hℓa : ℓ ∣ a := Nat.dvd_of_mem_primeFactors h1
        have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors h1
        have h1d : ℓ ∣ Nat.gcd a N.natAbs := Nat.dvd_gcd hℓa hdvd
        rw [hcop.gcd_eq_one] at h1d
        exact hℓp.not_dvd_one h1d
    rw [hfeq]; exact ha.2.2 i

lemma VmassR_lower_factor {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hx : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hF : Family x k lam B₀ θ₂) (hB0 : 4 ≤ B₀) (hL30 : 30 ≤ Real.log x)
    (hVold : ∀ i : Fin k, (1 : ℝ) / 24 ≤ ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (i : Fin k) :
    (1 : ℝ) / 30 ≤ ∑ ℓ ∈ markSetR x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  have hsub := (sum_inv_markSetR_sub hx hN hNx hF (by linarith) i).1
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hexp_ge : Real.log x ^ 4 ≤ Real.exp (lam 1) := by
    have h1 : 4 * Real.log (Real.log x) ≤ lam 1 := by
      have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
      nlinarith [hF.1]
    calc Real.log x ^ 4 = Real.exp (4 * Real.log (Real.log x)) := by
          rw [show (4 : ℝ) * Real.log (Real.log x) = Real.log (Real.log x) * (4 : ℕ) by push_cast; ring,
            ← Real.rpow_def_of_pos hLpos, Real.rpow_natCast]
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
  have hdiff_le : 2 * Real.log x / Real.exp (lam 1) ≤ 1 / 120 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hsq : (900 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
    have hcu : (27000 : ℝ) ≤ Real.log x ^ 3 := by nlinarith
    have hL3 : (240 : ℝ) * Real.log x ≤ Real.log x ^ 4 := by nlinarith
    linarith
  linarith [hVold i]

lemma VmassR_lower {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hx : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hF : Family x k lam B₀ θ₂) (hB0 : 4 ≤ B₀) (hL30 : 30 ≤ Real.log x)
    (hVold : ∀ i : Fin k, (1 : ℝ) / 24 ≤ ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ)) :
    ((1 : ℝ) / 30) ^ k ≤ VmassR x N k lam := by
  unfold VmassR
  have h := prod_le_prod_real (Finset.univ : Finset (Fin k))
    (fun _ => ((1 : ℝ) / 30))
    (fun i => ∑ ℓ ∈ markSetR x N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (fun _ _ => by norm_num)
    (fun i _ => VmassR_lower_factor hx hN hNx hF hB0 hL30 hVold i)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

lemma x_large_reg {θ θ₂ ζ : ℝ} {k : ℕ} (hθ0 : 0 < θ) (hθh : θ < 1 / 2)
    (_hθ₂0 : 0 < θ₂) (hθ₂1 : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (_hk : 1 ≤ k) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let L := Real.log x
      Real.exp 20 ≤ L ∧ 30 ≤ L ∧ 2 * ((k : ℝ) + 1) * L ^ θ₂ ≤ L ^ ζ ∧
      2 * (k : ℝ) * L ^ θ₂ ≤ L / 10 ∧
      Real.exp (3 * (k : ℝ) * L ^ θ₂) ≤ x ^ (deltaR θ / 4) ∧
      x ^ θ ≤ x / 100 := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, Real.exp 20 ≤ L ∧ 30 ≤ L :=
    (Filter.eventually_ge_atTop (Real.exp 20)).and (Filter.eventually_ge_atTop 30)
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 2 * ((k : ℝ) + 1) * L ^ θ₂ ≤ L ^ ζ := by
    have h := (tendsto_rpow_atTop (sub_pos.mpr hθ₂ζ)).eventually
      (Filter.eventually_ge_atTop (2 * ((k : ℝ) + 1)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L ^ ζ = L ^ θ₂ * L ^ (ζ - θ₂) := by rw [← Real.rpow_add hL0]; congr 1; ring
    rw [hsplit, mul_comm (L ^ θ₂)]
    exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 2 * (k : ℝ) * L ^ θ₂ ≤ L / 10 := by
    have hsub : 0 < 1 - θ₂ := by linarith
    have h := (tendsto_rpow_atTop hsub).eventually
      (Filter.eventually_ge_atTop (20 * (k : ℝ)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L = L ^ θ₂ * L ^ (1 - θ₂) := by
      conv_lhs => rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le θ₂)
    rw [mul_comm (L ^ (1 - θ₂)) (L ^ θ₂), ← hsplit] at hmul
    linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 3 * (k : ℝ) * L ^ θ₂ ≤ (deltaR θ / 4) * L := by
    have hsub : 0 < 1 - θ₂ := by linarith
    have hd0 : 0 < deltaR θ / 4 := by unfold deltaR m0R; linarith
    have h := (tendsto_rpow_atTop hsub).eventually
      (Filter.eventually_ge_atTop (3 * (k : ℝ) / (deltaR θ / 4)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L = L ^ θ₂ * L ^ (1 - θ₂) := by
      conv_lhs => rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hL' : 3 * (k : ℝ) ≤ (deltaR θ / 4) * L ^ (1 - θ₂) := (div_le_iff₀ hd0).mp hL |> fun h => by linarith
    have hmul := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hL0.le θ₂)
    calc 3 * (k : ℝ) * L ^ θ₂ ≤ (deltaR θ / 4) * L ^ (1 - θ₂) * L ^ θ₂ := hmul
      _ = (deltaR θ / 4) * (L ^ θ₂ * L ^ (1 - θ₂)) := by ring
      _ = (deltaR θ / 4) * L := by rw [← hsplit]
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, Real.log 100 ≤ (1 - θ) * L := by
    have h1θ : 0 < 1 - θ := by linarith
    filter_upwards [Filter.eventually_ge_atTop (Real.log 100 / (1 - θ))] with L hL
    exact (div_le_iff₀ h1θ).mp hL |> fun h => by linarith
  have hev := Real.tendsto_log_atTop.eventually (h1.and (h2.and (h3.and (h4.and h5))))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨max 3 x₁, le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : x₁ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨⟨⟨he20, h30⟩, hζ, h10, hdel, h100⟩, hx3⟩ := hx₁ x hx1
  have hxpos : 0 < x := by linarith
  refine ⟨he20, h30, hζ, h10, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100), mul_comm]
    calc 100 * x ^ θ = Real.exp (Real.log 100 + Real.log x * θ) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hxpos]
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log hxpos

end Lemmas

end KcShiftReg
