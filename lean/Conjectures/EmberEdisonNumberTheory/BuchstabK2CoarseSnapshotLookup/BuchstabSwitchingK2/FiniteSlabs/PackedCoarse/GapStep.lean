import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.PackedDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CoarseTypes

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapStep (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Rosser.Packed

structure BinG where
  E  : List ℕ
  IP : ℕ
  deriving DecidableEq, Repr, Inhabited

def indLoG (side i cost : ℕ) : ℕ :=
  if i = 0 then 0 else minCapCoarse side i cost

def indHiG (sz side ma0 i cost : ℕ) : ℕ :=
  let maxAcc := if side = 0 then ma0 else ma0 + 1
  if i = maxAcc then sz else min sz ((i + 3) * cost + 1)

def srcPG (side i Yt Yf : ℕ) : ℕ :=
  if i % 2 = 0 then (if side = 0 then Yf else Yt) else (if side = 0 then Yt else Yf)

def termG (W n s side cost ma0 : ℕ) (E : List ℕ) (Yt Yf i : ℕ) : ℕ :=
  let maxAcc := if side = 0 then ma0 else ma0 + 1
  (if i < maxAcc then
    E.getD i 0 * maskGE W (minCapCoarse side (i + 1) cost) (shiftT W n ((i + 1) * cost) (srcPG side i Yt Yf))
   else 0) +
  (if i % 2 = side ∧ i ≤ maxAcc then
    (E.getD i 0 * 2 ^ s) * ind W n (indLoG side i cost) (indHiG n side ma0 i cost)
   else 0)

def numG (W n s cost ma0 : ℕ) (E : List ℕ) (Yt Yf side : ℕ) : ℕ :=
  (List.range E.length).foldl (fun acc i => acc + termG W n s side cost ma0 E Yt Yf i)
    ((if side = 0 then Yt else Yf) * 2 ^ s)

def stepG (W n s cost ma0 : ℕ) (bp : BinG) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (bp.IP * ceilSlots W n s (numG W n s cost ma0 bp.E Y.1 Y.2 0)),
   ceilSlots W n s (bp.IP * ceilSlots W n s (numG W n s cost ma0 bp.E Y.1 Y.2 1)))

def okG (W s b : ℕ) (bp : BinG) : Bool :=
  decide (2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W) &&
  decide (bp.IP * ((2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W)

def runG (W n s b : ℕ) : ℕ → List BinG → ℕ × ℕ → Option (ℕ × ℕ)
  | _, [], Y => some Y
  | j, bp :: bs, Y =>
    let Y' := stepG W n s j (maxAcc0ForBin j) bp Y
    if okG W s b bp && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runG W n s b (j + 1) bs Y' else none

def runVol (g : CoarsePrimeGrid) : ℕ → ℕ → ℤ → Option ℤ
  | 0, _, v => some v
  | rem + 1, j, v =>
    match g.bins.get j with
    | none => none
    | some bx => runVol g rem (j + 1) ((v * bx.survivalLo) / SCALE)

def binOKG (primes : List ℕ) (g : CoarsePrimeGrid) (sz s j : ℕ) (bp : BinG) : Bool :=
  match g.bins.get j with
  | none => false
  | some bx =>
    let ma0 := maxAcc0ForBin j
    let lim0 := (sz - 1) / j + 1
    let lim := if Nat.ble (ma0 + 2) lim0 then ma0 + 2 else lim0
    let cs := (elem10 primes bx lim).drop 1
    decide (bp.E.length = cs.length) &&
    (List.range cs.length).all (fun i =>
      bleInt (cs.getD i 0 * ((2 ^ s : ℕ) : ℤ)) ((bp.E.getD i 0 : ℤ) * SCALE)) &&
    bleInt (SCALE * ((2 ^ s : ℕ) : ℤ)) ((bp.IP : ℤ) * bx.survivalLo)

def binsOKG (primes : List ℕ) (g : CoarsePrimeGrid) (sz s : ℕ) : ℕ → List BinG → Bool
  | _, [] => true
  | j, bp :: bs => binOKG primes g sz s j bp && binsOKG primes g sz s (j + 1) bs

def ofChunks : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 ^ 8192 * ofChunks as

def decodeGapSlot (W s x k : ℕ) : ℤ :=
  ceilDiv ((slot W x k : ℤ) * SCALE) ((2 ^ s : ℕ) : ℤ)

def GapSnapValid (primes : List ℕ) (g : CoarsePrimeGrid) (sz W s m : ℕ) (st : ℤ × ℕ × ℕ) : Prop :=
  ∃ b B, b ≤ W ∧
    B.length = m ∧
    binsOKG primes g sz s 1 B = true ∧
    runVol g m 1 g.head.survLo = some st.1 ∧
    runG W sz s b 1 B (0, 0) = some st.2

theorem runG_append (W n s b : ℕ) :
    ∀ (j : ℕ) (B1 B2 : List BinG) (Y0 Y1 Y2 : ℕ × ℕ),
      runG W n s b j B1 Y0 = some Y1 →
      runG W n s b (j + B1.length) B2 Y1 = some Y2 →
      runG W n s b j (B1 ++ B2) Y0 = some Y2
  | j, [], B2, Y0, Y1, Y2, h1, h2 => by
    simp only [runG, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | j, bp :: bs, B2, Y0, Y1, Y2, h1, h2 => by
    simp only [List.cons_append, runG] at h1 ⊢
    cases hok : okG W s b bp && fitsB W n b (stepG W n s j (maxAcc0ForBin j) bp Y0).1 &&
        fitsB W n b (stepG W n s j (maxAcc0ForBin j) bp Y0).2 with
    | false => simp [hok] at h1
    | true =>
      simp only [hok, ↓reduceIte] at h1 ⊢
      exact runG_append W n s b (j + 1) bs B2 _ Y1 Y2 h1
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2)

theorem binsOKG_append (primes : List ℕ) (g : CoarsePrimeGrid) (sz s : ℕ) :
    ∀ (j : ℕ) (B1 B2 : List BinG),
      binsOKG primes g sz s j B1 = true →
      binsOKG primes g sz s (j + B1.length) B2 = true →
      binsOKG primes g sz s j (B1 ++ B2) = true
  | j, [], B2, _, h2 => by simpa using h2
  | j, bp :: bs, B2, h1, h2 => by
    simp only [List.cons_append, binsOKG, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, binsOKG_append primes g sz s (j + 1) bs B2 h1.2
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2)⟩

theorem runVol_add (g : CoarsePrimeGrid) :
    ∀ (n1 n2 j0 : ℕ) (v0 v1 v2 : ℤ),
      runVol g n1 j0 v0 = some v1 →
      runVol g n2 (j0 + n1) v1 = some v2 →
      runVol g (n1 + n2) j0 v0 = some v2
  | 0, n2, j0, v0, v1, v2, h1, h2 => by
    simp only [runVol, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | k + 1, n2, j0, v0, v1, v2, h1, h2 => by
    have hadd : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hadd]
    simp only [runVol] at h1 ⊢
    cases hget : g.bins.get j0 with
    | none => simp [hget] at h1
    | some bx =>
      simp only [hget] at h1 ⊢
      exact runVol_add g k n2 (j0 + 1) _ v1 v2 h1
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse
