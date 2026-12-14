import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-! Coordinates N, 1, z and two families indexed by i < k. -/

abbrev A (k : ℕ) := Fin 3 ⊕ (Fin k ⊕ Fin k)
abbrev B (k : ℕ) := Bool ⊕ (Fin k → Bool)
abbrev G (k : ℕ) := Fin 3 ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k))

variable {k : ℕ}

def coord {R : Type} (a : Fin 3 → R) (x t : Fin k → R) : A k → R :=
  Sum.elim a (Sum.elim x t)

def listForms {R : Type} (a : Fin 3 → R) (x y t d : Fin k → R) : G k → R :=
  Sum.elim a (Sum.elim (Sum.elim x y) (Sum.elim t d))

def select : B k → A k → G k
  | .inl false => coord Sum.inl (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inr (.inl i)))
  | .inl true => coord Sum.inl (fun i => .inr (.inr (.inr i))) (fun i => .inr (.inr (.inl i)))
  | .inr f => coord Sum.inl
      (fun i => if f i then .inr (.inl (.inl i)) else .inr (.inl (.inr i)))
      (fun i => .inr (.inr (.inr i)))

def fwd {R : Type} [AddCommGroup R] (b : B k) (v : A k → R) : A k → R :=
  let n := v (.inl 0)
  let z := v (.inl 2)
  let x (i) := v (.inr (.inl i))
  let t (i) := v (.inr (.inr i))
  let d (i) := x i - z + t i
  match b with
  | .inl false => v
  | .inl true => coord (v ∘ Sum.inl) d t
  | .inr f => coord (v ∘ Sum.inl) (fun i => if f i then x i else n - x i) d

def back {R : Type} [AddCommGroup R] (b : B k) (v : A k → R) : A k → R :=
  let n := v (.inl 0)
  let z := v (.inl 2)
  let u (i) := v (.inr (.inl i))
  let w (i) := v (.inr (.inr i))
  match b with
  | .inl false => v
  | .inl true => coord (v ∘ Sum.inl) (fun i => u i + z - w i) w
  | .inr f =>
    let x (i) := if f i then u i else n - u i
    coord (v ∘ Sum.inl) x (fun i => w i + z - x i)

def row (i : A k) : A k → ℤ := Pi.single i 1
def F (b : B k) := Matrix.of (fwd b row)
def M (b : B k) := Matrix.of (back b row)

lemma fwd_vec (b : B k) (v : A k → ℤ) : (F b).mulVec v = fwd b v := by
  funext j
  change fwd b row j ⬝ᵥ v = _
  rcases b with (_|_)|f <;> rcases j with j|i|i <;>
    simp [fwd, coord, row, sub_dotProduct, add_dotProduct, single_dotProduct]
  split <;> simp [sub_dotProduct, single_dotProduct]

lemma back_vec (b : B k) (v : A k → ℤ) : (M b).mulVec v = back b v := by
  funext j
  change back b row j ⬝ᵥ v = _
  rcases b with (_|_)|f <;> rcases j with j|i|i <;>
    simp [back, coord, row, sub_dotProduct, add_dotProduct, single_dotProduct] <;>
    split <;> simp [sub_dotProduct, single_dotProduct]

lemma inv (b : B k) : M b * F b = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, fwd_vec, back_vec, Matrix.one_mulVec]
  funext j
  rcases b with (_|_)|f <;> rcases j with j|i|i <;>
    simp [back, fwd, coord]
  all_goals try split
  all_goals ring

def mat (b : B k) : (Matrix (A k) (A k) ℤ)ˣ :=
  ⟨M b, F b, inv b, mul_eq_one_comm.mp (inv b)⟩

def vals (N z : ℕ) (x t : Fin k → ℕ) : G k → ℕ :=
  listForms ![N,1,z] x (fun i => N - x i) t (fun i => x i - z + t i)

def pts (N z : ℕ) (x t : Fin k → ℕ) : G k → ℚ :=
  fun i => (vals N z x t i : ℚ)

lemma matching {N z : ℕ} {x : Fin k → ℕ} (t : Fin k → ℕ)
    (h : ∀ i, z < x i) (hN : ∀ i, x i < N) (b : B k) :
    ((mat b).val.map (Int.castRingHom ℚ)).mulVec (pts N z x t ∘ select b) =
      pts N z x t ∘ select (.inl false) := by
  let a := fun i => (vals N z x t i : ℤ)
  have hb : a ∘ select b = (F b).mulVec (a ∘ select (.inl false)) := by
    rw [fwd_vec]
    funext j
    rcases b with (_|_)|f <;> rcases j with j|i|i <;>
      simp [a, vals, listForms, select, fwd, coord, (fun i => Nat.cast_sub (R := ℤ) (h i).le)]
    split <;> simp [Nat.cast_sub (hN _).le]
  have he (c : B k) : pts N z x t ∘ select c = (Int.castRingHom ℚ) ∘ (a ∘ select c) := by
    funext i
    simp [a, pts]
  rw [he, he (.inl false), hb]
  funext i
  change ((M b).map (Int.castRingHom ℚ)).mulVec _ i = _
  rw [← RingHom.map_mulVec, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
  rfl

end Goldbach.SplitFamily
