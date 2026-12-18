import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Deep_Comonad_Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Pi.Basic
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

section
variable [∀ q, One (A q)]

instance : One (G A p) := ⟨global (fun _ => 1) p⟩

@[simp]
theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl

theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm

@[simp]
theorem extract_one : (1 : G A p).extract = 1 := rfl

@[simp]
theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p

end

section
variable [∀ q, Zero (A q)]

instance : Zero (G A p) := ⟨global (fun _ => 0) p⟩

@[simp]
theorem global_zero :
    global (A := A) (fun _ => 0) p = 0 := rfl

theorem germ_zero (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 0) x = 0 := (global_eq_germ (fun _ => 0) x).symm

@[simp]
theorem extract_zero : (0 : G A p).extract = 0 := rfl

@[simp]
theorem dup_zero : (0 : G A p).dup = 0 :=
  dup_global (fun _ => 0) p

end

section
variable [∀ q, Mul (A q)]

instance : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩

theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm

theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm

@[simp]
theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b

@[simp]
theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b

end

section
variable [∀ q, Add (A q)]

instance : Add (G A p) := ⟨map₂ (fun _ => (· + ·))⟩

theorem global_add (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q + t q) p = global s p + global t p :=
  (map₂_global (fun _ => (· + ·)) s t).symm

theorem germ_add (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y + t q y) x = germ s x + germ t x :=
  (map₂_germ (fun _ => (· + ·)) s t x).symm

@[simp]
theorem extract_add (a : G A p) (b : G A p) :
    (a + b).extract = a.extract + b.extract :=
  extract_map₂ (fun _ => (· + ·)) a b

@[simp]
theorem dup_add (a : G A p) (b : G A p) :
    (a + b).dup = a.dup + b.dup :=
  dup_map₂ (fun _ => (· + ·)) a b

end

section
variable [∀ q, Div (A q)]

instance : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩

theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm

theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm

@[simp]
theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b

@[simp]
theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b

end

section
variable [∀ q, Sub (A q)]

instance : Sub (G A p) := ⟨map₂ (fun _ => (· - ·))⟩

theorem global_sub (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q - t q) p = global s p - global t p :=
  (map₂_global (fun _ => (· - ·)) s t).symm

theorem germ_sub (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y - t q y) x = germ s x - germ t x :=
  (map₂_germ (fun _ => (· - ·)) s t x).symm

@[simp]
theorem extract_sub (a : G A p) (b : G A p) :
    (a - b).extract = a.extract - b.extract :=
  extract_map₂ (fun _ => (· - ·)) a b

@[simp]
theorem dup_sub (a : G A p) (b : G A p) :
    (a - b).dup = a.dup - b.dup :=
  dup_map₂ (fun _ => (· - ·)) a b

end

section
variable [∀ q, SMul (R q) (A q)]

instance : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩

theorem global_smul (s : ∀ q, R q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q • t q) p = global s p • global t p :=
  (map₂_global (fun _ => (· • ·)) s t).symm

theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm

@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b

@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b

end

section
variable [∀ q, Inv (A q)]

instance : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩

theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl

theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl

@[simp]
theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a

@[simp]
theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a

end

section
variable [∀ q, Neg (A q)]

instance : Neg (G A p) := ⟨map (fun _ => (- ·))⟩

theorem global_neg (s : ∀ q, A q) (p : S.pt) :
    global (fun q => -(s q)) p = -(global s p) := rfl

theorem germ_neg (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => -(s q y)) x = -(germ s x) := rfl

@[simp]
theorem extract_neg (a : G A p) :
    (-a).extract = -(a.extract) :=
  extract_map (fun _ => (- ·)) a

@[simp]
theorem dup_neg (a : G A p) :
    (-a).dup = -(a.dup) :=
  dup_map (fun _ => (- ·)) a

end

instance [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃ with
    | _ U s t u x =>
      rw [← germ_mul, ← germ_mul, ← germ_mul, ← germ_mul]
      exact germ_congr (fun q y => mul_assoc (s q y) (t q y) (u q y))

instance [∀ q, AddSemigroup (A q)] : AddSemigroup (G A p) :=
  { add_assoc := fun a b c => by
      induction a, b, c using inductionOn₃ with
      | _ U s t u x =>
        rw [← germ_add, ← germ_add, ← germ_add, ← germ_add]
        exact germ_congr (fun q y => add_assoc (s q y) (t q y) (u q y)) }

instance [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)

instance [∀ q, AddCommSemigroup (A q)] : AddCommSemigroup (G A p) :=
  { add_comm := fun a b => by
      induction a, b using inductionOn₂
      rw [← germ_add, ← germ_add]
      exact germ_congr (fun _ _ => add_comm ..) }

section
variable [∀ q, NPow (A q)]

instance : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[simp]
theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[simp]
theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

section
variable [∀ q, SMul ℕ (A q)]

instance : SMul ℕ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩

theorem global_nsmul (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => n • (s q)) p = n • (global s p) := rfl

theorem germ_nsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => n • (s q y)) x = n • (germ s x) := rfl

@[simp]
theorem extract_nsmul (a : G A p) (n : ℕ) :
    (n • a).extract = n • a.extract :=
  extract_map (fun _ => (n • ·)) a

@[simp]
theorem dup_nsmul (a : G A p) (n : ℕ) :
    (n • a).dup = n • a.dup :=
  dup_map (fun _ => (n • ·)) a

end

section
variable [∀ q, ZPow (A q)]

instance : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[simp]
theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[simp]
theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

section
variable [∀ q, SMul ℤ (A q)]

instance : SMul ℤ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩

theorem global_zsmul (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => n • (s q)) p = n • (global s p) := rfl

theorem germ_zsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => n • (s q y)) x = n • (germ s x) := rfl

@[simp]
theorem extract_zsmul (a : G A p) (n : ℤ) :
    (n • a).extract = n • a.extract :=
  extract_map (fun _ => (n • ·)) a

@[simp]
theorem dup_zsmul (a : G A p) (n : ℤ) :
    (n • a).dup = n • a.dup :=
  dup_map (fun _ => (n • ·)) a

end

instance [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp

instance [∀ q, AddZeroClass (A q)] : AddZeroClass (G A p) :=
  { add_zero := fun a => by
      induction a using inductionOn with | _ U s x =>
        rw [← germ_zero x, ← germ_add]
        simp,
    zero_add := fun a => by
      induction a using inductionOn with | _ U s x =>
        rw [← germ_zero x, ← germ_add]
        simp }

instance [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]

instance [∀ q, AddMonoid (A q)] : AddMonoid (G A p) where
  nsmul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_nsmul, ← germ_zero x]
    simp
  nsmul_succ n a := by
    induction a using inductionOn
    simp [← germ_nsmul, ← germ_add, succ_nsmul]

instance [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where

instance [∀ q, AddCommMonoid (A q)] : AddCommMonoid (G A p) where

instance [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)

instance [∀ q, SubNegMonoid (A q)] : SubNegMonoid (G A p) where
  sub_eq_add_neg a b := by
    induction a, b using inductionOn₂
    simp [← germ_sub, ← germ_add, ← germ_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zsmul, ← germ_zero x]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := by
    induction a using inductionOn
    rw [← germ_zsmul, ← germ_zsmul, ← germ_add]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by
    induction a using inductionOn
    rw [← germ_zsmul, ← germ_zsmul, ← germ_neg]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_neg' ..)

instance [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp

instance [∀ q, AddGroup (A q)] : AddGroup (G A p) where
  neg_add_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_neg, ← germ_add]
    simp

instance [∀ q, CommGroup (A q)] : CommGroup (G A p) where

instance [∀ q, AddCommGroup (A q)] : AddCommGroup (G A p) where

section
variable [∀ q, NatCast (A q)]

instance : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl

theorem germ_natCast (n : ℕ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm

@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

section
variable [∀ q, IntCast (A q)]

instance : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl

theorem germ_intCast (n : ℤ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm

@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

instance [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp

instance [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp

instance [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]

instance [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp

instance [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where

instance [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where

instance [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where

instance [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where

instance [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where

instance [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where

instance [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where

instance [∀ q, Semiring (A q)] : Semiring (G A p) where

instance [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where

instance [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where

instance [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where

instance [∀ q, Ring (A q)] : Ring (G A p) where

instance [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where

instance [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where

instance [∀ q, CommRing (A q)] : CommRing (G A p) where


instance [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]

instance [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]

instance [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) :=
  { add_smul := fun a b c => by
      induction a, b, c using inductionOn₃
      simp [← germ_add, ← germ_smul, add_smul],
    zero_smul := fun a => by
      induction a using inductionOn with | _ U s x =>
        rw [← germ_zero x, ← germ_zero x, ← germ_smul]
        simp }

 

section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]

def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..

@[simp]
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl

def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul

@[simp]
theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl

def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul

@[simp]
theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl

def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]

theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl

@[simp]
theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Monoid

section AddMonoid
variable [∀ q, AddZeroClass (A q)] [∀ q, AddZeroClass (B q)]

def germAddHom (x : S.ptOver U p) : S.Fam A U →+ G A p where
  toFun s := germ s x
  map_zero' := germ_zero x
  map_add' _ _ := germ_add ..

@[simp]
theorem germAddHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germAddHom x s = germ s x := rfl

def extractAddHom : G A p →+ A p where
  toFun := extract
  map_zero' := extract_zero
  map_add' := extract_add

@[simp]
theorem extractAddHom_apply (a : G A p) :
    extractAddHom a = a.extract := rfl

def dupAddHom : G A p →+ G (G A) p where
  toFun := dup
  map_zero' := dup_zero
  map_add' := dup_add

@[simp]
theorem dupAddHom_apply (a : G A p) :
    dupAddHom a = a.dup := rfl

def mapAddHom (f : ∀ q, A q →+ B q) : G A p →+ G B p where
  toFun := map (fun q => f q)
  map_zero' := by rw [← global_zero, map_global]; simp
  map_add' a b := by
    induction a, b using inductionOn₂
    simp [← germ_add]

theorem mapAddHom_apply (f : ∀ q, A q →+ B q) (a : G A p) :
    mapAddHom f a = G.map (fun q => f q) a := rfl

@[simp]
theorem mapAddHom_germ (f : ∀ q, A q →+ B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapAddHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end AddMonoid

section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]

def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom

@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl

def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom

@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl

def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)

theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl

@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Ring

 
def constRingHom (K : Type*) [Semiring K] (p : S.pt) : K →+* G (fun _ => K) p where
  toFun a := global (fun _ => a) p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := global_mul ..
  map_add' _ _ := global_add ..

theorem constRingHom_apply (K : Type*) [Semiring K] (p : S.pt) (a : K) :
    constRingHom K p a = global (fun _ => a) p := rfl

 
def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) :=
  { add_smul := fun k l a => by
      change map _ _ = map _ _ + map _ _
      induction a using inductionOn
      simp [← germ_add, add_smul],
    smul := fun k => map (fun _ a => k • a),
    one_smul := fun a => by change map _ _ = _; simp,
    mul_smul := fun k l a => by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul],
    smul_zero := fun k => by change map _ _ = _; rw [← global_zero, map_global]; simp,
    smul_add := fun k a b => by
      change map _ _ = map _ _ + map _ _
      induction a, b using inductionOn₂
      simp [← germ_add, smul_add],
    zero_smul := fun a => by
      change map _ _ = _
      induction a using inductionOn with | _ U s x =>
        rw [map_germ, ← germ_zero x]
        simp }

 

instance [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)

section
variable [a.Additive]

@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  (Additive.zero (a := a)).coact p

@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  (Additive.add (a := a)).coact ..

@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  (Additive.neg (a := a)).coact ..

def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p

@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl

@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y

end

theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }

end OAI.NumberTheory.Transcendence.Sheets
