import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Language
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.Fam

variable {C : Type u}

abbrev nat : Fam C := ⟨Tag.atom 1000119000784001424, fun _ => ℕ, fun _ => inferInstance⟩

abbrev int : Fam C := ⟨Tag.atom 1000114000767001418, fun _ => ℤ, fun _ => inferInstance⟩

abbrev rat : Fam C := ⟨Tag.atom 1000123000808001460, fun _ => ℚ, fun _ => inferInstance⟩

abbrev real : Fam C := ⟨Tag.atom 1000126001181003889004467, fun _ => ℝ, fun _ => inferInstance⟩

 














def sentinel : Fam C := ⟨Tag.atom 252855257859462856454543011, fun _ => ℝ, fun _ => inferInstance⟩

instance (c : C) : Field (sentinel c) := inferInstanceAs (Field ℝ)
instance (c : C) : LinearOrder (sentinel c) := inferInstanceAs (LinearOrder ℝ)

end OAI.NumberTheory.EffectiveVojta.Fam

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

abbrev N := M.ty .nat
abbrev Z := M.ty .int
abbrev Q := M.ty .rat
abbrev R := M.ty .real

variable (A : Fam C)

instance [∀ c, Zero (A c)] : Zero (M.ty A) :=
  ⟨M.fn A (Tag.atom 1000134001253004122004737) (fun c => (0 : A c))⟩

instance [∀ c, One (A c)] : One (M.ty A) :=
  ⟨M.fn A (Tag.atom 1000120000803001457) (fun c => (1 : A c))⟩

instance [∀ c, Neg (A c)] : Neg (M.ty A) :=
  ⟨fun x => M.fn (Fam.arr (A) (A)) (Tag.atom 1000119000788001423) (fun c (a : A c) => -a) x⟩

instance [∀ c, Inv (A c)] : Inv (M.ty A) :=
  ⟨fun x => M.fn (Fam.arr (A) (A)) (Tag.atom 1000114000767001420) (fun c (a : A c) => a⁻¹) x⟩

instance [∀ c, Add (A c)] : Add (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000106000709001300) (fun c (a b : A c) => a + b) x y⟩

instance [∀ c, Sub (A c)] : Sub (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000124000834001511) (fun c (a b : A c) => a - b) x y⟩

instance [∀ c, Mul (A c)] : Mul (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000118000798001467) (fun c (a b : A c) => a * b) x y⟩

instance [∀ c, Div (A c)] : Div (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000109000732001360) (fun c (a b : A c) => a / b) x y⟩

instance [∀ c, Mod (A c)] : Mod (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000118000792001441) (fun c (a b : A c) => a % b) x y⟩

instance [∀ c, LE (A c)] : LE (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (.prop))) (Tag.atom 1000114000434) (fun c (a b : A c) => a ≤ b) x y⟩

instance [∀ c, LT (A c)] : LT (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (.prop))) (Tag.atom 1000114000449) (fun c (a b : A c) => a < b) x y⟩

instance [∀ c, Min (A c)] : Min (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000118000786001433) (fun c (a b : A c) => min a b) x y⟩

instance [∀ c, Max (A c)] : Max (M.ty A) :=
  ⟨fun x y => M.fn (Fam.arr (A) (Fam.arr (A) (A))) (Tag.atom 1000118000778001419) (fun c (a b : A c) => max a b) x y⟩

 
def succ (x : M.N) : M.N :=
  M.fn (Fam.arr (.nat) (.nat)) (Tag.atom 1000127001206004014004635) (fun _ => Nat.succ) x

 

def raw (n : ℕ) : M.N := Nat.rec 0 (fun _ k => M.succ k) n

theorem raw_zero : M.raw 0 = 0 := rfl
theorem raw_succ (n : ℕ) : M.raw (n + 1) = M.succ (M.raw n) := rfl

theorem raw_std (c : C) (n : ℕ) : (std c).raw n = (n : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

variable {A}

 
abbrev ofNat [∀ c, NatCast (A c)] (x : M.N) : M.ty A :=
  M.fn (Fam.arr (.nat) (A)) (Tag.atom 489419801062688034669203832) (fun c (n : ℕ) => (n : A c)) x

 
abbrev ofInt [∀ c, IntCast (A c)] (x : M.Z) : M.ty A :=
  M.fn (Fam.arr (.int) (A)) (Tag.atom 489419801062683034652203826) (fun c (n : ℤ) => (n : A c)) x

 
abbrev ofRat [∀ c, RatCast (A c)] (x : M.Q) : M.ty A :=
  M.fn (Fam.arr (.rat) (A)) (Tag.atom 489419801062692034693203868) (fun c (n : ℚ) => (n : A c)) x

 
abbrev pow [∀ c, Pow (A c) ℕ] (x : M.ty A) (n : M.N) : M.ty A :=
  M.fn (Fam.arr (A) (Fam.arr (.nat) (A))) (Tag.atom 1000121000810001487) (fun c (a : A c) (k : ℕ) => a ^ k) x n

variable (A)

instance [∀ c, NatCast (A c)] : NatCast (M.ty A) :=
  ⟨fun n => M.ofNat (M.raw n)⟩

instance [∀ c, Pow (A c) ℕ] : Pow (M.ty A) ℕ :=
  ⟨fun x n => M.pow x n⟩

 
def log (x : M.R) : M.R := M.fn (Fam.arr (.real) (.real)) (Tag.atom 1000117000786001435) (fun _ => Real.log) x

 
def exp (x : M.R) : M.R := M.fn (Fam.arr (.real) (.real)) (Tag.atom 1000110000753001408) (fun _ => Real.exp) x

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
