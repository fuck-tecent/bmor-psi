import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Pack

namespace LR

def m4 (w i j k x : ℕ) : ℕ :=
  if Nat.mod (7*x) 401 < 41 ∨ Nat.mod (9*x+401-i) 401 < 41 ∨
    Nat.mod (w*x+401-j) 401 < 41 ∨ Nat.mod (x+401-k) 401 < 41 then 1 else 0

def row4 (w i j x : ℕ) : ℕ :=
  if Nat.mod (7*x) 401 < 41 ∨ Nat.mod (9*x+401-i) 401 < 41 ∨
    Nat.mod (w*x+401-j) 401 < 41 then taOnes 401 else
    taOnes 401 - taMiss (fun q => taOnes (min 401 q)) (Nat.mod x 401)

def mask4 (w : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  L.foldr (fun p a => row4 w p.1 p.2 x + (a <<< 4010)) 0

end LR
