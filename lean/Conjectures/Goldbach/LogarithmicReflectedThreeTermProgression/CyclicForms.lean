import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs

/-! Residue configurations after each directional square. -/

noncomputable section
namespace ShortAP

variable {q : ℕ} [NeZero q]

def forms1P (x : Fin 3 → ZMod q) : Fin 8 → ZMod q :=
  let a := x 0
  let b := x 1
  let h := x 2
  ![0,-h,a,b,-a,-b,-a-2*h,-b-2*h]

def forms1T (x : Fin 5 → ZMod q) : Fin 12 → ZMod q :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let h := x 4
  ![0,-2*h,a+b,c+d,a,b,c,d,a-h,b-h,c-h,d-h]

def forms2P (x : Fin 4 → ZMod q) : Fin 12 → ZMod q :=
  let a := x 0
  let b := x 1
  let h := x 2
  let k := x 3
  ![0,-h,k,-h+k,a,b,a+2*k,b+2*k,-a,-b,-a-2*h,-b-2*h]

def forms2T (x : Fin 6 → ZMod q) : Fin 16 → ZMod q :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let h := x 4
  let k := x 5
  ![0,-2*h,-k,-2*h-k,a+b,c+d,a+b+k,c+d+k,a,b,c,d,a-h,b-h,c-h,d-h]

end ShortAP
