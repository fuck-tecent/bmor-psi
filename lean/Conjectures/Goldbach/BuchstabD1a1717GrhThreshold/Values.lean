import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Pack

open OC
namespace Wedge717.Pack

def coeff (v : List ℕ) : ℕ :=
  let a := v[0]?.getD 0
  let b := v[1]?.getD 0
  let c := v[2]?.getD 0
  let d := v[3]?.getD 0
  8 + (a+b)*(a+b-1) + c*a - (5*(a+b) + 4*c + 3*d)

def mesh (d : ℕ) := if d = 2 then 3000 else 300

def fixed (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else
    if i = 3 then f 3 else if i = 4 then f 4 else f i

theorem fixed_eq (f : ℕ → ℕ) : fixed f = f := by
  funext i
  unfold fixed
  split_ifs <;> subst_vars <;> rfl

def raw (d n : ℕ) (v : List ℕ) :=
  (((List.range d).map fun i => fixed (block d n) ((slots v)[i]?.getD 0)).prod) *
    fixed (tailBlock d n) ((slots v)[d]?.getD 0)

def fee (d : ℕ) (v : List ℕ) :=
  if coeff v = 0 then 0 else
    (coeff v * extract d (mesh d) (raw d (mesh d) v) * S /
      (S^(d+1) * (v.map Nat.factorial).prod)) + 1

def comps : ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ))
    (fun t => if t = 0 then [[]] else [])
    (fun _ prev t => (List.range (t+1)).flatMap fun k => (prev (t-k)).map (k :: ·))

def cost (d : ℕ) := ((comps 5 (d+1)).map (fee d)).sum

end Wedge717.Pack
