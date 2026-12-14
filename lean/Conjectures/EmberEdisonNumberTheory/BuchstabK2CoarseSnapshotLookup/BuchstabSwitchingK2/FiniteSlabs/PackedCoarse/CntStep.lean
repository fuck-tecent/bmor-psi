import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.PackedDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CoarseTypes

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntStep (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Rosser.Packed

def srcPC (side i Yt Yf : ℕ) : ℕ :=
  if i % 2 = 0 then (if side = 0 then Yf else Yt) else (if side = 0 then Yt else Yf)

def termC (W n side cost ma0 : ℕ) (E : List ℕ) (Yt Yf i : ℕ) : ℕ :=
  let maxAcc := if side = 0 then ma0 else ma0 + 1
  if i < maxAcc then
    E.getD i 0 * maskGE W (minCapCoarse side (i + 1) cost) (shiftT W n ((i + 1) * cost) (srcPC side i Yt Yf))
  else 0

def numC (W n s cost ma0 : ℕ) (E : List ℕ) (Yt Yf side : ℕ) : ℕ :=
  (List.range E.length).foldl (fun acc i => acc + termC W n side cost ma0 E Yt Yf i)
    ((if side = 0 then Yt else Yf) * 2 ^ s)

def stepC (W n s cost ma0 : ℕ) (E : List ℕ) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (numC W n s cost ma0 E Y.1 Y.2 0),
   ceilSlots W n s (numC W n s cost ma0 E Y.1 Y.2 1))

def okC (W s b : ℕ) (E : List ℕ) : Bool :=
  decide (2 ^ b * 2 ^ s + E.sum * 2 ^ b + 2 ^ s ≤ 2 ^ W)

def runC (W n s b : ℕ) : ℕ → List (List ℕ) → ℕ × ℕ → Option (ℕ × ℕ)
  | _, [], Y => some Y
  | j, [] :: bs, Y => runC W n s b (j + 1) bs Y
  | j, E :: bs, Y =>
    let Y' := stepC W n s j (maxAcc0ForBin j) E Y
    if okC W s b E && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runC W n s b (j + 1) bs Y' else none

def sciOne : SciHi := ⟨SCALE, -10⟩

def pow10Int : ℕ → ℤ
  | 0 => 1
  | k + 1 => 10 * pow10Int k

def decDigitsGo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, d => if d == 0 then 0 else 1 + decDigitsGo f (d / 10)

def sciDivNat (a : SciHi) (d : ℕ) : SciHi :=
  if bleInt a.mant 0 || d == 0 then SciHi.zero
  else
    let k := decDigitsGo 24 d + 2
    SciHi.normPos (ceilDiv (a.mant * pow10Int k) (d : ℤ)) (a.exp10 - (k : ℤ))

def sciPowGo : ℕ → SciHi → SciHi → ℕ → SciHi
  | 0, acc, _, _ => acc
  | f + 1, acc, base, k =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then acc.mul base else acc
      sciPowGo f acc' (base.mul base) (k / 2)

def sciPow (a : SciHi) (k : ℕ) : SciHi :=
  sciPowGo 16 sciOne a k

def leNatDivPow2 (a : SciHi) (e s : ℕ) : Bool :=
  if bleInt a.mant 0 then true
  else if bleInt 0 a.exp10 then
    bleInt (a.mant * pow10Int a.exp10.toNat * ((2 ^ s : ℕ) : ℤ)) (e : ℤ)
  else
    let k := (-a.exp10).toNat
    if Nat.ble k 80 then
      bleInt (a.mant * ((2 ^ s : ℕ) : ℤ)) ((e : ℤ) * pow10Int k)
    else
      bleInt a.mant SCI_HI && Nat.ble 1 e && Nat.ble s 200

def initOKGo (W s : ℕ) (rSci : SciHi) (Y : ℕ × ℕ) : ℕ → ℕ → SciHi → Bool
  | 0, _, _ => true
  | rem + 1, k, p =>
    leNatDivPow2 p (slot W Y.1 k) s &&
    leNatDivPow2 p (slot W Y.2 k) s &&
    initOKGo W s rSci Y rem (k + 1) (p.mul rSci)

def initOKC (W n s b num den : ℕ) (Y : ℕ × ℕ) : Bool :=
  ((Y.1 >>> (W * n)) == 0) && ((Y.2 >>> (W * n)) == 0) &&
  fitsB W n b Y.1 && fitsB W n b Y.2 &&
  let rSci := sciDivNat (SciHi.ofNat num) den
  initOKGo W s rSci Y n 0 sciOne

def binOKCLoop (s : ℕ) (rJ : SciHi) : List SciHi → List ℕ → SciHi → Bool
  | [], [], _ => true
  | c :: cs, e :: es, rp =>
    leNatDivPow2 (c.mul rp) e s && binOKCLoop s rJ cs es (rp.mul rJ)
  | _, _, _ => false

def binOKC (g : CoarsePrimeGrid) (sz s num den j : ℕ) (E : List ℕ) : Bool :=
  match g.bins.get j with
  | none => false
  | some bx =>
    let ma0 := maxAcc0ForBin j
    let ma1 := ma0 + 1
    let maxR0 := (sz - 1) / j
    let maxR := if Nat.ble ma1 maxR0 then ma1 else maxR0
    let cs := (buildCountRList bx maxR).map Prod.snd
    if cs.isEmpty then E.isEmpty
    else
      let rSci := sciDivNat (SciHi.ofNat num) den
      let rJ := sciPow rSci j
      decide (E.length = cs.length) && binOKCLoop s rJ cs E rJ

def binsOKC (g : CoarsePrimeGrid) (sz s num den : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, E :: bs => binOKC g sz s num den j E && binsOKC g sz s num den (j + 1) bs

def invTwoPowSci (s : ℕ) : SciHi :=
  let p := s / 2 + 12
  SciHi.normPos (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ)) (-(p : ℤ))

def decodeCntSlot (W s num den x k : ℕ) : SciHi :=
  let invR := sciDivNat (SciHi.ofNat den) num
  (SciHi.ofNat (slot W x k)).mul ((invTwoPowSci s).mul (sciPow invR k))

def CntSnapValid (g : CoarsePrimeGrid) (sz W s num den m : ℕ) (st : ℕ × ℕ) : Prop :=
  ∃ b Y0 B, b ≤ W ∧
    B.length = m ∧
    initOKC W sz s b num den Y0 = true ∧
    binsOKC g sz s num den 1 B = true ∧
    runC W sz s b 1 B Y0 = some st

theorem runC_append (W n s b : ℕ) :
    ∀ (j : ℕ) (B1 B2 : List (List ℕ)) (Y0 Y1 Y2 : ℕ × ℕ),
      runC W n s b j B1 Y0 = some Y1 →
      runC W n s b (j + B1.length) B2 Y1 = some Y2 →
      runC W n s b j (B1 ++ B2) Y0 = some Y2
  | j, [], B2, Y0, Y1, Y2, h1, h2 => by
    simp only [runC, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | j, [] :: bs, B2, Y0, Y1, Y2, h1, h2 => by
    simp only [List.cons_append, runC] at h1 ⊢
    exact runC_append W n s b (j + 1) bs B2 Y0 Y1 Y2 h1
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2)
  | j, (e0 :: es) :: bs, B2, Y0, Y1, Y2, h1, h2 => by
    simp only [List.cons_append, runC] at h1 ⊢
    cases hok : okC W s b (e0 :: es) &&
        fitsB W n b (stepC W n s j (maxAcc0ForBin j) (e0 :: es) Y0).1 &&
        fitsB W n b (stepC W n s j (maxAcc0ForBin j) (e0 :: es) Y0).2 with
    | false => simp [hok] at h1
    | true =>
      simp only [hok, ↓reduceIte] at h1 ⊢
      exact runC_append W n s b (j + 1) bs B2 _ Y1 Y2 h1
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2)

theorem binsOKC_append (g : CoarsePrimeGrid) (sz s num den : ℕ) :
    ∀ (j : ℕ) (B1 B2 : List (List ℕ)),
      binsOKC g sz s num den j B1 = true →
      binsOKC g sz s num den (j + B1.length) B2 = true →
      binsOKC g sz s num den j (B1 ++ B2) = true
  | j, [], B2, _, h2 => by simpa using h2
  | j, E :: bs, B2, h1, h2 => by
    simp only [List.cons_append, binsOKC, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, binsOKC_append g sz s num den (j + 1) bs B2 h1.2
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2)⟩

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse
