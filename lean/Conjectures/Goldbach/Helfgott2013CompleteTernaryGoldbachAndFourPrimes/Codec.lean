import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Programs

/- Certificate data and proofs adapted from elliotglazer/ternary-goldbach
   at 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott.
   Changed the table representation, source layout and command limits. -/

namespace TapeCodec
open ScaledGrid

def unzigzag (n : Nat) : Int :=
  if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int) - 1

/-- A zero short code, direct signed payload, or a factored signed payload. -/
def readValue (word : Nat) : Int × Nat :=
  let mode := word % 4
  let rest := word / 4
  if mode = 0 then (0, rest) else
    let k := rest % 1024
    let rest := rest / 1024
    if mode = 1 then
      (unzigzag (rest % 2^k), rest / 2^k)
    else
      let a := rest % 512
      let rest := rest / 512
      let b := rest % 128
      let rest := rest / 128
      let neg := rest % 2
      let rest := rest / 2
      let v := (rest % 2^k) * 2^a * 5^b
      (if neg = 0 then (v : Int) else -(v : Int), rest / 2^k)

/-- Three fields are x, lower endpoint, and upper minus lower endpoint. -/
def e (word : Nat) : Entry :=
  let (x, rest) := readValue word
  let (lo, rest) := readValue rest
  let (width, _) := readValue rest
  ⟨x, ⟨lo, lo + width⟩⟩

end TapeCodec
