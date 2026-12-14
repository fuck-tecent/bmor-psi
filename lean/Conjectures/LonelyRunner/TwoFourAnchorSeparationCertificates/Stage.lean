import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Pack

/- First-layer packing adapted from ThreeAnchorShiftCertificate.
   The first arc has speed 7, phase 0. The rows and columns index phases
   directly for speeds 9 and w. The eighth remaining inverse speed is y. -/
namespace LR
noncomputable section

def taMask (w l b x : ℕ) : ℕ :=
  let e := taOnes (401 * b)
  if Nat.mod (7 * x) 401 < 41 then e else
    e - taMiss (fun q => taRows (min b (q - l))) (Nat.mod (9 * x) 401) *
      taMiss (fun q => taOnes (min 401 q)) (Nat.mod (w * x) 401)

def taBlock (w y l b : ℕ) : ℕ :=
  let n := 401 * b
  let u := taMask w l b
  let m := taMinimum n u
  123 * taOnes n - taSum u 401 +
    (m 1 + m 201 + m 134 + m 301 + m 321 + m 67 + m 351 + m y)

def taFlags (w y l b : ℕ) : ℕ :=
  let n := 401 * b
  taMark n (461 * taOnes n + taBlock w y l b)

def lowBits (l b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (s,t) :: L =>
      (if l ≤ s ∧ s < l+b ∧ t < 401 then 1 <<< (10*((s-l)*401+t)) else 0) +
        lowBits l b L

end
end LR
