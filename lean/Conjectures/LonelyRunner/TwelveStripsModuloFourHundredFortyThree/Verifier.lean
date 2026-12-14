import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Defs

namespace Strip443

abbrev Vec := Fin 12 → ℕ
abbrev Witness := ℕ × Vec

def block (s : ℕ) : Fin 12 := ⟨s / 37 % 12, Nat.mod_lt _ (by decide)⟩

def maskOK (a : ℕ) (m : Vec) : Bool :=
  (List.range 443).all fun s => Nat.testBit (m (block s)) (16 * (a*s % 443) + 15)

def maskAt (m n : Vec) (e r t i : Fin 12) : ℕ :=
  if i = 0 then 32768 else if i = e then m r else if i = 11 then n t else 32768 * rep

def witnessOK (k m n : Vec) (e r t : Fin 12) (z : Witness) : Bool :=
  good z.1 && decide (((List.finRange 12).map z.2).sum < z.1 % 65535) &&
    (List.finRange 12).all fun i => check z.1 (k i) (maskAt m n e r t i) (z.2 i)

def rowOK (k m n : Vec) (e r : Fin 12) (row : Fin 12 → Witness) : Bool :=
  (List.finRange 12).all fun t => witnessOK k m n e r t (row t)

def validRow (k m n : Vec) (e r : Fin 12) : Prop :=
  ∀ t, ∃ z, witnessOK k m n e r t z = true

theorem valid_of_rowOK {k m n : Vec} {e r : Fin 12} (row : Fin 12 → Witness)
    (h : rowOK k m n e r row = true) : validRow k m n e r := by
  intro t
  exact ⟨row t, List.all_eq_true.mp h t (by simp)⟩

end Strip443
