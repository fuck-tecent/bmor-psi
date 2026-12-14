import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def napply (u : ℕ → ℕ) (i : ℕ) := Nat.rec (motive:=fun _ => ℕ) (u 0) (fun n _ => u (n+1)) i
lemma napply_eq (u : ℕ → ℕ) (i : ℕ) : napply u i = u i := by cases i <;> rfl
def optMin (n : ℕ) (u : ℕ → ℕ) (inv : ℕ) : ℕ :=
  let f := fun k => napply u (Nat.mod (k * inv) 401)
  taSum f 41 - taExcess n f 401

def opt4 (w y : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  let n := 401 * L.length
  let u := mask4 w L
  let m := optMin n u
  taMark n (625 * taOnes n - taSum u 401 +
    (m 201 + m 134 + m 301 + m 321 + m 67 + m 351 + m y))

def optBlock (w y l b : ℕ) : ℕ :=
  let n := 401 * b
  let u := taMask w l b
  let m := optMin n u
  123 * taOnes n - taSum u 401 +
    (m 1 + m 201 + m 134 + m 301 + m 321 + m 67 + m 351 + m y)

def optFlags (w y l b : ℕ) : ℕ :=
  let n := 401 * b
  taMark n (461 * taOnes n + optBlock w y l b)

lemma optMin_eq (n : ℕ) (u : ℕ → ℕ) : optMin n u = taMinimum n u := by
  funext inv
  simp only [optMin,taMinimum,napply_eq]

lemma opt4_eq (w y : ℕ) (L : List (ℕ × ℕ)) : opt4 w y L = flags4 w y L := by
  simp only [opt4,flags4,optMin_eq]

lemma optBlock_eq (w y l b : ℕ) : optBlock w y l b = taBlock w y l b := by
  simp only [optBlock,taBlock,optMin_eq]

lemma optFlags_eq (w y l b : ℕ) : optFlags w y l b = taFlags w y l b := by
  simp only [optFlags,taFlags,optBlock_eq]
end
end LR
