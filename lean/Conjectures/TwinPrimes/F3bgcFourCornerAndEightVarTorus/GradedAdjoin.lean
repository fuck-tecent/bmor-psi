import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SubConeOps

/-
Associated graded ring of a subadditive cone, lifting to a finite-dimensional
Dwork cohomology model, bridge from homogeneous fans, and an inductive
free-basis theorem for adjoining a single negative-coordinate ray Y with
weight-dropping annihilation Y * x = 0 on positive t-coordinates.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Module
open scoped Classical BigOperators
open Dwork TgfqtShortProof.HilbertStep TgfqtShortProof.Toric

section GradedRing

variable {k : Type} [Field k] {I S : Type} [Fintype I] (C : SubCone I S)

structure GrAlg (k : Type) [Field k] {I S : Type} [Fintype I] (C : SubCone I S) where
  val : C.cone →₀ k

namespace GrAlg

variable {C}

lemma ext {x y : GrAlg k C} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def grSingle (a : C.cone) (r : k) : GrAlg k C := ⟨Finsupp.single a r⟩

instance : Zero (GrAlg k C) := ⟨⟨0⟩⟩
instance : Add (GrAlg k C) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (GrAlg k C) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (GrAlg k C) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (GrAlg k C) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (GrAlg k C) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul k (GrAlg k C) := ⟨fun r x => ⟨r • x.val⟩⟩

instance : AddCommGroup (GrAlg k C) :=
  { zero_add := fun a => ext (zero_add a.val), add_assoc := fun a b c => ext (add_assoc a.val b.val c.val)
    nsmul := (· • ·), add_zero := fun a => ext (add_zero a.val)
    nsmul_zero := fun a => ext (zero_smul ℕ a.val)
    nsmul_succ := fun n a => ext (succ_nsmul a.val n)
    zsmul := (· • ·)
    zsmul_zero' := fun a => ext (zero_smul ℤ a.val)
    zsmul_succ' := fun n a => ext (by
      change ((n.succ : ℤ) • a.val) = (n : ℤ) • a.val + a.val
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    zsmul_neg' := fun n a => ext (by
      change (Int.negSucc n • a.val) = -((n.succ : ℤ) • a.val)
      rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
    neg_add_cancel := fun a => ext (neg_add_cancel a.val), add_comm := fun a b => ext (add_comm a.val b.val)
    sub_eq_add_neg := fun a b => ext (sub_eq_add_neg a.val b.val) }

instance : Module k (GrAlg k C) :=
  { one_smul := fun a => ext (one_smul k a.val)
    mul_smul := fun r s a => ext (mul_smul r s a.val)
    smul_zero := fun r => ext (smul_zero r)
    smul_add := fun r a b => ext (smul_add r a.val b.val), add_smul := fun r s a => ext (add_smul r s a.val)
    zero_smul := fun a => ext (zero_smul k a.val) }

lemma grSingle_zero (a : C.cone) : grSingle (k := k) (C := C) a 0 = 0 :=
  ext (Finsupp.single_zero a)

lemma grSingle_add (a : C.cone) (r s : k) :
    grSingle (k := k) (C := C) a (r + s) = grSingle a r + grSingle a s :=
  ext (Finsupp.single_add a r s)

def grMulVal (x y : C.cone →₀ k) : C.cone →₀ k :=
  x.sum fun a r => y.sum fun b s =>
    if C.w (a + b) = C.w a + C.w b then Finsupp.single (a + b) (r * s) else 0

instance : One (GrAlg k C) := ⟨grSingle 0 1⟩
instance : Mul (GrAlg k C) := ⟨fun x y => ⟨grMulVal x.val y.val⟩⟩

lemma grMulVal_zero_left (y : C.cone →₀ k) : grMulVal (C := C) 0 y = 0 := by
  simp [grMulVal]

lemma grMulVal_zero_right (x : C.cone →₀ k) : grMulVal (C := C) x 0 = 0 := by
  simp [grMulVal]

lemma grMulVal_single_left (a : C.cone) (r : k) (y : C.cone →₀ k) :
    grMulVal (C := C) (Finsupp.single a r) y =
      y.sum fun b s => if C.w (a + b) = C.w a + C.w b then Finsupp.single (a + b) (r * s) else 0 := by
  unfold grMulVal
  rw [Finsupp.sum_single_index]
  simp

lemma grMulVal_single_single (a b : C.cone) (r s : k) :
    grMulVal (C := C) (Finsupp.single a r) (Finsupp.single b s) =
      if C.w (a + b) = C.w a + C.w b then Finsupp.single (a + b) (r * s) else 0 := by
  rw [grMulVal_single_left, Finsupp.sum_single_index]
  simp

lemma grMulVal_add_left (x₁ x₂ y : C.cone →₀ k) :
    grMulVal (C := C) (x₁ + x₂) y = grMulVal x₁ y + grMulVal x₂ y := by
  unfold grMulVal
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a r₁ r₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    split_ifs <;> simp [add_mul, Finsupp.single_add]

lemma grMulVal_add_right (x y₁ y₂ : C.cone →₀ k) :
    grMulVal (C := C) x (y₁ + y₂) = grMulVal x y₁ + grMulVal x y₂ := by
  unfold grMulVal
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_add_index']
  · intro b; simp
  · intro b s₁ s₂
    split_ifs <;> simp [mul_add, Finsupp.single_add]

lemma grMulVal_comm (x y : C.cone →₀ k) :
    grMulVal (C := C) x y = grMulVal y x := by
  unfold grMulVal
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun b _ => Finsupp.sum_congr fun a _ => ?_
  rw [add_comm a b, add_comm (C.w a) (C.w b), mul_comm]

lemma grMulVal_one_left (y : C.cone →₀ k) :
    grMulVal (C := C) (Finsupp.single 0 1) y = y := by
  rw [grMulVal_single_left]
  have heq : ∀ b : C.cone, ∀ s : k,
      (if C.w (0 + b) = C.w 0 + C.w b then Finsupp.single (0 + b) (1 * s) else 0) =
        Finsupp.single b s := by
    intro b s
    rw [zero_add, C.w_zero, zero_add, ite_eq_left rfl, one_mul]
  simp_rw [heq]
  exact Finsupp.sum_single y

private lemma w_add_assoc_iff (a b c : C.cone) :
    (C.w (a + b) = C.w a + C.w b ∧ C.w ((a + b) + c) = C.w (a + b) + C.w c) ↔
      C.w (a + b + c) = C.w a + C.w b + C.w c := by
  constructor
  · rintro ⟨h1, h2⟩; omega
  · intro h
    have h1 := C.w_add a b
    have h2 := C.w_add (a + b) c
    omega

private lemma grMulVal_assoc_single_single (a b : C.cone) (r s : k) (z : C.cone →₀ k) :
    grMulVal (C := C) (grMulVal (Finsupp.single a r) (Finsupp.single b s)) z =
      grMulVal (Finsupp.single a r) (grMulVal (Finsupp.single b s) z) := by
  induction z using Finsupp.induction with
  | zero => simp [grMulVal_zero_right]
  | single_add c t z _ _ ihz =>
    rw [grMulVal_add_right, grMulVal_add_right, grMulVal_add_right, ihz]
    congr 1
    rw [grMulVal_single_single, grMulVal_single_single]
    by_cases h1 : C.w (a + b) = C.w a + C.w b
    · rw [ite_eq_left h1, grMulVal_single_single]
      by_cases h2 : C.w (b + c) = C.w b + C.w c
      · rw [ite_eq_left h2, grMulVal_single_single]
        have hiff : (C.w (a + b + c) = C.w (a + b) + C.w c) ↔
            (C.w (a + (b + c)) = C.w a + C.w (b + c)) := by
          rw [add_assoc, h1, h2, add_assoc]
        by_cases h3 : C.w (a + b + c) = C.w (a + b) + C.w c
        · rw [ite_eq_left h3, ite_eq_left (hiff.mp h3), add_assoc, mul_assoc]
        · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hiff.mpr h))]
      · rw [ite_eq_right h2, grMulVal_zero_right]
        have h3 : ¬ (C.w (a + b + c) = C.w (a + b) + C.w c) := by
          intro h
          have ht := (w_add_assoc_iff a b c).mp ⟨h1, h⟩
          have hb1 := C.w_add b c
          have hb2 := C.w_add a (b + c)
          rw [add_assoc] at ht
          omega
        rw [ite_eq_right h3]
    · rw [ite_eq_right h1, grMulVal_zero_left]
      by_cases h2 : C.w (b + c) = C.w b + C.w c
      · rw [ite_eq_left h2, grMulVal_single_single]
        have h3 : ¬ (C.w (a + (b + c)) = C.w a + C.w (b + c)) := by
          intro h
          have ht : C.w (a + b + c) = C.w a + C.w b + C.w c := by
            rw [add_assoc]; omega
          exact h1 ((w_add_assoc_iff a b c).mpr ht).1
        rw [ite_eq_right h3]
      · rw [ite_eq_right h2, grMulVal_zero_right]

private lemma grMulVal_assoc_single (a : C.cone) (r : k) (y z : C.cone →₀ k) :
    grMulVal (C := C) (grMulVal (Finsupp.single a r) y) z =
      grMulVal (Finsupp.single a r) (grMulVal y z) := by
  induction y using Finsupp.induction with
  | zero => simp [grMulVal_zero_left, grMulVal_zero_right]
  | single_add b s y _ _ ihy =>
    rw [grMulVal_add_right, grMulVal_add_left, grMulVal_add_left, grMulVal_add_right, ihy,
      grMulVal_assoc_single_single]

lemma grMulVal_assoc (x y z : C.cone →₀ k) :
    grMulVal (C := C) (grMulVal x y) z = grMulVal x (grMulVal y z) := by
  induction x using Finsupp.induction with
  | zero => simp [grMulVal_zero_left]
  | single_add a r x _ _ ihx =>
    rw [grMulVal_add_left, grMulVal_add_left, grMulVal_add_left, ihx, grMulVal_assoc_single]

instance : CommRing (GrAlg k C) where
  mul_assoc a b c := ext (grMulVal_assoc a.val b.val c.val)
  one_mul a := ext (grMulVal_one_left a.val)
  mul_one a := ext ((grMulVal_comm a.val (Finsupp.single 0 1)).trans (grMulVal_one_left a.val))
  left_distrib a b c := ext (grMulVal_add_right a.val b.val c.val)
  right_distrib a b c := ext (grMulVal_add_left a.val b.val c.val)
  zero_mul a := ext (grMulVal_zero_left a.val)
  mul_zero a := ext (grMulVal_zero_right a.val)
  mul_comm a b := ext (grMulVal_comm a.val b.val)

lemma grSingle_mul_grSingle (a b : C.cone) (r s : k) :
    grSingle (k := k) (C := C) a r * grSingle b s =
      if C.w (a + b) = C.w a + C.w b then grSingle (a + b) (r * s) else 0 := by
  apply ext
  change grMulVal (Finsupp.single a r) (Finsupp.single b s) = _
  rw [grMulVal_single_single]
  split_ifs <;> rfl

def algMap (C : SubCone I S) : k →+* GrAlg k C where
  toFun r := grSingle 0 r
  map_one' := rfl
  map_mul' r s := by
    rw [grSingle_mul_grSingle, zero_add, C.w_zero, zero_add, ite_eq_left rfl]
  map_zero' := grSingle_zero 0
  map_add' r s := grSingle_add 0 r s

instance : Algebra k (GrAlg k C) where
  algebraMap := algMap C
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    apply ext
    change r • x.val = grMulVal (Finsupp.single 0 r) x.val
    rw [grMulVal_single_left]
    have heq : ∀ b : C.cone, ∀ s : k,
        (if C.w (0 + b) = C.w 0 + C.w b then Finsupp.single (0 + b) (r * s) else 0) =
          r • Finsupp.single b s := by
      intro b s
      rw [zero_add, C.w_zero, zero_add, ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul]
    simp_rw [heq]
    have h1 : x.val.sum (fun b s => r • Finsupp.single b s) =
        r • x.val.sum (fun b s => Finsupp.single b s) := by
      rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    rw [h1, Finsupp.sum_single]

def reprEquiv (k : Type) [Field k] (C : SubCone I S) : GrAlg k C ≃ₗ[k] (C.cone →₀ k) where
  toFun x := x.val
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end GrAlg

def grBasis (k : Type) [Field k] (C : SubCone I S) : Basis C.cone k (GrAlg k C) :=
  Basis.ofRepr (GrAlg.reprEquiv k C)

lemma grBasis_eq (m : C.cone) : grBasis k C m = GrAlg.grSingle m 1 := rfl

lemma grBasis_zero : grBasis k C 0 = 1 := rfl

lemma grBasis_mul (a b : C.cone) :
    grBasis k C a * grBasis k C b =
      if C.w (a + b) = C.w a + C.w b then grBasis k C (a + b) else 0 := by
  simpa only [grBasis_eq, mul_one] using GrAlg.grSingle_mul_grSingle (k := k) a b 1 1

lemma grBasis_pow (a : C.cone) (n : ℕ) :
    grBasis k C a ^ n = grBasis k C (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, grBasis_zero]
  | succ n ih =>
    rw [pow_succ, ih, grBasis_mul, succ_nsmul]
    have hw : C.w (n • a + a) = C.w (n • a) + C.w a := by
      rw [← succ_nsmul, C.w_nsmul, C.w_nsmul]
      ring
    rw [ite_eq_left hw]

private lemma mapDomain_grMulVal_single {I₁ S₁ I₂ S₂ : Type} [Fintype I₁] [Fintype I₂]
    {C₁ : SubCone I₁ S₁} {C₂ : SubCone I₂ S₂}
    (f : C₁.cone →+ C₂.cone) (hw : ∀ m, C₂.w (f m) = C₁.w m)
    (a : C₁.cone) (r : k) (yv : C₁.cone →₀ k) :
    Finsupp.mapDomain f (GrAlg.grMulVal (Finsupp.single a r) yv) =
      GrAlg.grMulVal (Finsupp.mapDomain f (Finsupp.single a r)) (Finsupp.mapDomain f yv) := by
  induction yv using Finsupp.induction with
  | zero => simp [GrAlg.grMulVal_zero_right]
  | single_add b s yv _ _ ihy =>
    rw [GrAlg.grMulVal_add_right, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      GrAlg.grMulVal_add_right, ihy]
    congr 1
    rw [GrAlg.grMulVal_single_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      GrAlg.grMulVal_single_single, ← map_add f, hw (a + b), hw a, hw b]
    split_ifs
    · exact Finsupp.mapDomain_single
    · exact Finsupp.mapDomain_zero

def grMap {I₁ S₁ I₂ S₂ : Type} [Fintype I₁] [Fintype I₂]
    {C₁ : SubCone I₁ S₁} {C₂ : SubCone I₂ S₂}
    (f : C₁.cone →+ C₂.cone) (hw : ∀ m, C₂.w (f m) = C₁.w m) :
    GrAlg k C₁ →ₐ[k] GrAlg k C₂ where
  toFun x := ⟨Finsupp.mapDomain f x.val⟩
  map_one' := by
    apply GrAlg.ext
    change Finsupp.mapDomain f (Finsupp.single 0 (1 : k)) = Finsupp.single 0 1
    rw [Finsupp.mapDomain_single, map_zero]
  map_mul' x y := by
    cases x with
    | mk xv =>
      cases y with
      | mk yv =>
        apply GrAlg.ext
        change Finsupp.mapDomain f (GrAlg.grMulVal xv yv) =
          GrAlg.grMulVal (Finsupp.mapDomain f xv) (Finsupp.mapDomain f yv)
        induction xv using Finsupp.induction with
        | zero => simp [GrAlg.grMulVal_zero_left]
        | single_add a r xv _ _ ihx =>
          rw [GrAlg.grMulVal_add_left, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
            GrAlg.grMulVal_add_left, ihx, mapDomain_grMulVal_single f hw]
  map_zero' := by
    apply GrAlg.ext
    change Finsupp.mapDomain f 0 = 0
    exact Finsupp.mapDomain_zero
  map_add' x y := by apply GrAlg.ext; exact Finsupp.mapDomain_add
  commutes' r := by
    apply GrAlg.ext
    change Finsupp.mapDomain f (Finsupp.single 0 r) = Finsupp.single 0 r
    rw [Finsupp.mapDomain_single, map_zero]

lemma grMap_basis {I₁ S₁ I₂ S₂ : Type} [Fintype I₁] [Fintype I₂]
    {C₁ : SubCone I₁ S₁} {C₂ : SubCone I₂ S₂}
    (f : C₁.cone →+ C₂.cone) (hw : ∀ m, C₂.w (f m) = C₁.w m) (m : C₁.cone) :
    grMap (k := k) f hw (grBasis k C₁ m) = grBasis k C₂ (f m) := by
  apply GrAlg.ext
  exact Finsupp.mapDomain_single

end GradedRing

section GrGrading

variable {k : Type} [Field k] {I S : Type} [Fintype I] (C : SubCone I S)

lemma gr_slice_mul {a b : GrAlg k C} {j n : ℕ}
    (ha : a ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w j)
    (hb : b ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w n) :
    a * b ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w (j + n) := by
  unfold TgfqtShortProof.HilbertStep.slice at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    rw [grBasis_mul]
    split_ifs with h
    · exact slice_basic (grBasis k C) C.w (h.trans (congrArg₂ (· + ·) i.property l.property))
    · exact Submodule.zero_mem _
  | zero_left _ _ => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right _ _ => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul_left _ _ _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | smul_right _ _ _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma gr_slice_proj {a : GrAlg k C} {j : ℕ}
    (ha : a ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w j) (n : ℕ) :
    truncate (grBasis k C) C.w n a = if j = n then a else 0 := by
  unfold TgfqtShortProof.HilbertStep.slice at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [trunc_basis, i.property]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]; split <;> simp
  | smul _ _ _ hx => rw [map_smul, hx]; split <;> simp

lemma gr_cut_mul {a : GrAlg k C} (ha : a ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w 1)
    (n : ℕ) (y : GrAlg k C) :
    truncate (grBasis k C) C.w n (a * y) =
      if n = 0 then 0 else a * truncate (grBasis k C) C.w (n - 1) y := by
  induction span_all (grBasis k C) y using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    have hj := slice_basic (grBasis k C) C.w (i := j) (n := C.w j) rfl
    have hm := gr_slice_mul C ha hj
    have ht := gr_slice_proj C hm n
    rw [ht, trunc_basis]
    cases n with
    | zero => rw [ite_eq_right (by omega : ¬ 1 + C.w j = 0), ite_eq_left rfl]
    | succ n =>
      rw [Nat.add_comm 1, ite_eq_right (Nat.succ_ne_zero _),
        Nat.add_sub_cancel, mul_ite, mul_zero]
      simp only [Nat.add_right_cancel_iff]
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]; split <;> simp
  | smul _ _ _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]; split <;> simp

def grGrading (k : Type) [Field k] (C : SubCone I S) : Grading k (GrAlg k C) where
  layer := TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w
  finite n := by
    have := C.tile_finite n
    exact Module.Finite.span_of_finite k
      (Set.finite_range (fun i : {i // C.w i = n} => grBasis k C i.val))
  cut := truncate (grBasis k C) C.w
  lands := trunc_lands (grBasis k C) C.w
  fixed := trunc_fixed (grBasis k C) C.w
  total := trunc_all (grBasis k C) C.w
  mul_mem := fun {n a b} ha hb => by
    rw [Nat.add_comm]
    exact gr_slice_mul C ha hb
  constant := fun {a} ha b => by rw [gr_cut_mul C ha, ite_eq_left rfl]
  shift := fun {a} ha n b => by
    rw [gr_cut_mul C ha, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]

lemma grGrading_rank (n : ℕ) :
    finrank k ((grGrading k C).layer n) = Nat.card {m : C.cone // C.w m = n} := by
  let _ := @Fintype.ofFinite _ (C.tile_finite n)
  rw [Nat.card_eq_fintype_card]
  exact count_slice (grBasis k C) C.w n

def SubCone.deriv [Fintype S] (c : S → k) (i : I) : GrAlg k C :=
  ∑ e, ((C.ray e i : k) * c e) • grBasis k C (C.point e)

lemma SubCone.deriv_mem [Fintype S] (c : S → k) (i : I) :
    C.deriv c i ∈ (grGrading k C).layer 1 :=
  Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
    (slice_basic (grBasis k C) C.w (C.w_point e))

end GrGrading

section Lifting

variable {p : ℕ} [Fact p.Prime] {I S : Type} [Fintype I] [Fintype S] (C : SubCone I S)

lemma SubCone.low_lift (c : S → padicValSubring p) (i : I) (m : C.cone) :
    Lift (grBasis (PadicResidueField p) C) (C.w m + 1)
      ((C.L c).act i (pt _ m))
      (C.deriv (Fan.residue c) i * grBasis (PadicResidueField p) C m) := by
  change Lift _ _ (C.sLeading c (C.coord i) (pt _ m)) _
  rw [SubCone.sLeading, sum_apply, SubCone.deriv, Finset.sum_mul]
  refine Lift.sum univ fun e => ?_
  rw [smul_apply, smul_mul_assoc]
  have hcoord : (C.coord i (C.point e) : ℂ_[p]) = ((C.ray e i : ℤ) : ℂ_[p]) := rfl
  let s : padicValSubring p := ⟨((C.ray e i : ℤ) : ℂ_[p]) * (c e : ℂ_[p]),
    by
      change ‖((C.ray e i : ℤ) : ℂ_[p]) * (c e : ℂ_[p])‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one₀ (norm_intCast_padicComplex_le_one _) (norm_nonneg _) (c e).property⟩
  have hs_red : padicRed p s = (C.ray e i : PadicResidueField p) * Fan.residue c e := by
    have hs_eq : s = (C.ray e i : padicValSubring p) * c e := by
      apply Subtype.ext; simp [s]
    rw [hs_eq, map_mul, map_intCast]; rfl
  have hs_val : (s : ℂ_[p]) = (C.coord i (C.point e) : ℂ_[p]) * (c e : ℂ_[p]) := rfl
  rw [← hs_val, ← hs_red]
  refine Lift.smul ?_ s
  rw [C.sLeadShift_pt, grBasis_mul]
  by_cases heq : C.w (C.point e + m) = C.w (C.point e) + C.w m
  · rw [ite_eq_left heq, ite_eq_left heq]
    have hw : C.w (C.point e + m) = C.w m + 1 := by rw [heq, C.w_point, add_comm]
    rw [← hw]
    exact Lift.seed (C.point e + m)
  · rw [ite_eq_right heq, ite_eq_right heq]
    exact Lift.zero

theorem SubCone.model_of_free (c : S → padicValSubring p)
    {B : Type} [Fintype B] (r : B → C.cone)
    (hfree : Free (C.w ∘ r) (C.deriv (Fan.residue c))
      (grBasis (PadicResidueField p) C ∘ r) (grGrading (PadicResidueField p) C)) :
    Nonempty (Model (C.D c) B) := by
  obtain ⟨E, hE⟩ := lift_tower (grBasis (PadicResidueField p) C) (C.D c) (C.L c) r
    (C.deriv (Fan.residue c)) (fun _ => rfl) hfree C.tile_finite
    (C.low_lift c) (C.D_limited c) (C.L_limited c) (C.D_distance c)
  exact ⟨⟨r, E, hE⟩⟩

end Lifting

section FanBridge

variable {k : Type} [Field k] {I S : Type} [Fintype I] [Fintype S]

def SubCone.ofFan (F : Fan I S) : SubCone I S where
  ray := F.ray
  cone := F.cone
  ray_mem e := (F.point e).property
  w := F.degree
  w_zero := map_zero F.degree
  w_add a b := (map_add F.degree a b).le
  w_nsmul n a := map_nsmul F.degree n a
  w_ray := F.degree_point
  w_eq_zero m hm := by
    apply Subtype.ext; ext i
    change m.val i = 0
    have hb := F.below m i
    rw [hm, Nat.cast_zero, mul_zero, neg_zero] at hb
    omega
  sat := fun {x n} hn hm f hf => by
    have h1 := hm f hf
    rw [map_nsmul, map_nsmul, nsmul_eq_mul] at h1
    have hnp : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    nlinarith
  sublevel := F.sublevel

def ofFanAlgEquiv (k : Type) [Field k] (F : Fan I S) :
    AddMonoidAlgebra k F.cone ≃ₐ[k] GrAlg k (SubCone.ofFan F) :=
  let fwd : AddMonoidAlgebra k F.cone →ₐ[k] GrAlg k (SubCone.ofFan F) :=
    AddMonoidAlgebra.lift k (GrAlg k (SubCone.ofFan F)) F.cone
      { toFun := fun a => grBasis k (SubCone.ofFan F) (Multiplicative.toAdd a)
        map_one' := grBasis_zero (SubCone.ofFan F)
        map_mul' := fun a b => by
          change grBasis k (SubCone.ofFan F) (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
          rw [grBasis_mul]
          exact (ite_eq_left (map_add F.degree (Multiplicative.toAdd a) (Multiplicative.toAdd b))).symm }
  let bwd : GrAlg k (SubCone.ofFan F) →ₗ[k] AddMonoidAlgebra k F.cone :=
    (grBasis k (SubCone.ofFan F)).constr k (fun m => mon k m)
  have hfwd_mon : ∀ m : F.cone, fwd (mon k m) = grBasis k (SubCone.ofFan F) m := fun m => by
    change AddMonoidAlgebra.lift k (GrAlg k (SubCone.ofFan F)) F.cone _
      (AddMonoidAlgebra.single m 1) = _
    simp [AddMonoidAlgebra.lift_single]; rfl
  have hbwd_gr : ∀ m : F.cone, bwd (grBasis k (SubCone.ofFan F) m) = mon k m := fun m =>
    Basis.constr_basis (grBasis k (SubCone.ofFan F)) k (fun m => mon k m) m
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap fwd.toLinearMap bwd
      (by
        apply (grBasis k (SubCone.ofFan F)).ext
        intro m
        change fwd (bwd (grBasis k (SubCone.ofFan F) m)) = grBasis k (SubCone.ofFan F) m
        rw [hbwd_gr m, hfwd_mon m])
      (by
        apply (mon (M := F.cone) k).ext
        intro m
        change bwd (fwd (mon k m)) = mon k m
        rw [hfwd_mon m, hbwd_gr m]))
    fwd.map_one fwd.map_mul

lemma ofFanAlgEquiv_mon (F : Fan I S) (m : F.cone) :
    ofFanAlgEquiv k F (mon k m) = grBasis k (SubCone.ofFan F) m := by
  change AddMonoidAlgebra.lift k (GrAlg k (SubCone.ofFan F)) F.cone _
    (AddMonoidAlgebra.single m 1) = _
  simp [AddMonoidAlgebra.lift_single]; rfl

lemma free_of_algEquiv {A B_alg I₀ B₀ : Type} [CommRing A] [Algebra k A]
    [CommRing B_alg] [Algebra k B_alg] [Fintype I₀]
    (e : A ≃ₐ[k] B_alg) {G₁ : Grading k A} {G₂ : Grading k B_alg}
    (hlayer : ∀ n, (G₁.layer n).map e.toLinearMap = G₂.layer n)
    {b : B₀ → ℕ} {f : I₀ → A} {r : B₀ → A} (h : Free b f r G₁) :
    Free b (e ∘ f) (e ∘ r) G₂ := by
  have hraised : ∀ z : Frame I₀ B₀, e (raised f r z) = raised (e ∘ f) (e ∘ r) z := by
    intro z
    simp only [raised, map_mul, map_prod, map_pow, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hlayer 1]
    exact Submodule.mem_map_of_mem (h.rad i)
  · intro j
    rw [← hlayer (b j)]
    exact Submodule.mem_map_of_mem (h.rep j)
  · intro n
    rw [← hlayer n, ← h.spans n, generations, generations, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, hraised z.val⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, (hraised z.val).symm⟩
  · intro n
    have hli := (h.indep n).map' e.toLinearMap e.toLinearEquiv.ker
    have hfn : (e.toLinearMap ∘ fun z : Shell I₀ b n => raised f r z.val) =
        fun z : Shell I₀ b n => raised (e ∘ f) (e ∘ r) z.val :=
      funext fun z => hraised z.val
    rwa [hfn] at hli

theorem ofFan_free [IsAlgClosed k] [Infinite k] (F : Fan I S) {c : S → k} (h : F.ND c) :
    ∃ (B : Type) (_ : Fintype B) (r : B → (SubCone.ofFan F).cone),
      Fintype.card B ≤ F.bound ∧
      Free ((SubCone.ofFan F).w ∘ r) ((SubCone.ofFan F).deriv c)
        (grBasis k (SubCone.ofFan F) ∘ r) (grGrading k (SubCone.ofFan F)) := by
  obtain ⟨B, hBfin, r, hcard, hfree⟩ := F.basis h
  let _ := Fintype.ofFinite B
  let e := ofFanAlgEquiv k F
  have hmon : ∀ m : F.cone, e (mon k m) = grBasis k (SubCone.ofFan F) m :=
    fun m => ofFanAlgEquiv_mon F m
  have hderiv : e ∘ F.deriv c = (SubCone.ofFan F).deriv c := by
    funext i
    simp only [Function.comp_apply, Fan.deriv, SubCone.deriv, map_sum, map_smul, hmon]
    rfl
  have hlayer : ∀ n, ((F.thin.grading k F.degree).layer n).map e.toLinearMap =
      (grGrading k (SubCone.ofFan F)).layer n := by
    intro n
    change (TgfqtShortProof.HilbertStep.slice (mon k) F.degree n).map e.toLinearMap =
      TgfqtShortProof.HilbertStep.slice (grBasis k (SubCone.ofFan F)) (SubCone.ofFan F).w n
    unfold TgfqtShortProof.HilbertStep.slice
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext x; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hmon i.val).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hmon i.val⟩
  have hfree' := free_of_algEquiv e hlayer hfree
  rw [hderiv] at hfree'
  have hcomp : e ∘ mon k ∘ r = grBasis k (SubCone.ofFan F) ∘ r := funext fun j => hmon (r j)
  rw [hcomp] at hfree'
  exact ⟨B, inferInstance, r, by rwa [← Nat.card_eq_fintype_card], hfree'⟩

theorem free_of_subcone_iso {I₁ S₁ I₂ S₂ B : Type} [Fintype I₁] [Fintype I₂]
    {C₁ : SubCone I₁ S₁} {C₂ : SubCone I₂ S₂}
    (eI : I₁ ≃ I₂) (eC : C₁.cone ≃+ C₂.cone) (hw : ∀ m, C₂.w (eC m) = C₁.w m)
    {f₁ : I₁ → GrAlg k C₁} {f₂ : I₂ → GrAlg k C₂}
    (hf : ∀ i, grMap eC.toAddMonoidHom hw (f₁ i) = f₂ (eI i))
    {r : B → C₁.cone}
    (hfree : Free (C₁.w ∘ r) f₁ (grBasis k C₁ ∘ r) (grGrading k C₁)) :
    Free (C₂.w ∘ eC ∘ r) f₂ (grBasis k C₂ ∘ eC ∘ r) (grGrading k C₂) := by
  have hwinv : ∀ m, C₁.w (eC.symm m) = C₂.w m := fun m => by
    have := hw (eC.symm m); rw [eC.apply_symm_apply] at this; exact this.symm
  let eA : GrAlg k C₁ ≃ₐ[k] GrAlg k C₂ :=
    AlgEquiv.ofAlgHom (grMap eC.toAddMonoidHom hw) (grMap eC.symm.toAddMonoidHom hwinv)
      (by
        apply AlgHom.ext; intro x; apply GrAlg.ext
        change Finsupp.mapDomain eC (Finsupp.mapDomain eC.symm x.val) = x.val
        rw [← Finsupp.mapDomain_comp, show (eC ∘ eC.symm) = id from funext eC.apply_symm_apply,
          Finsupp.mapDomain_id])
      (by
        apply AlgHom.ext; intro x; apply GrAlg.ext
        change Finsupp.mapDomain eC.symm (Finsupp.mapDomain eC x.val) = x.val
        rw [← Finsupp.mapDomain_comp, show (eC.symm ∘ eC) = id from funext eC.symm_apply_apply,
          Finsupp.mapDomain_id])
  have hlayer : ∀ n, ((grGrading k C₁).layer n).map eA.toLinearMap =
      (grGrading k C₂).layer n := by
    intro n
    change (TgfqtShortProof.HilbertStep.slice (grBasis k C₁) C₁.w n).map eA.toLinearMap =
      TgfqtShortProof.HilbertStep.slice (grBasis k C₂) C₂.w n
    unfold TgfqtShortProof.HilbertStep.slice
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨⟨m, hm⟩, rfl⟩
      exact ⟨⟨eC m, by rw [hw, hm]⟩, (grMap_basis eC.toAddMonoidHom hw m).symm⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩
      refine ⟨⟨eC.symm m, by rw [hwinv, hm]⟩, ?_⟩
      change grMap eC.toAddMonoidHom hw (grBasis k C₁ (eC.symm m)) = grBasis k C₂ m
      rw [grMap_basis (k := k) eC.toAddMonoidHom hw (eC.symm m)]
      exact congrArg (grBasis k C₂) (eC.apply_symm_apply m)
  have h1 := free_of_algEquiv eA hlayer hfree
  have hbw : C₂.w ∘ eC ∘ r = C₁.w ∘ r := funext fun j => hw (r j)
  have hrb : eA ∘ grBasis k C₁ ∘ r = grBasis k C₂ ∘ eC ∘ r :=
    funext fun j => grMap_basis eC.toAddMonoidHom hw (r j)
  rw [hrb, ← hbw] at h1
  have hfe : eA ∘ f₁ = f₂ ∘ eI := funext hf
  rw [hfe] at h1
  have hraised_eq : ∀ z : Frame I₂ B,
      raised f₂ (grBasis k C₂ ∘ eC ∘ r) z =
        raised (f₂ ∘ eI) (grBasis k C₂ ∘ eC ∘ r) (fun i => z.1 (eI i), z.2) := by
    intro z
    simp only [raised, Function.comp_apply]
    congr 1
    exact (eI.prod_comp (fun j => f₂ j ^ z.1 j)).symm
  refine ⟨fun j => by simpa [eI.apply_symm_apply] using h1.rad (eI.symm j), h1.rep, ?_, ?_⟩
  · intro n
    rw [← h1.spans n]
    unfold generations
    congr 1
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨shell_equiv (C₂.w ∘ eC ∘ r) eI.symm n z, (hraised_eq z.val).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨shell_equiv (C₂.w ∘ eC ∘ r) eI n z, ?_⟩
      have := hraised_eq (shell_equiv (C₂.w ∘ eC ∘ r) eI n z).val
      simp only [shell_equiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at this
      exact this
  · intro n
    have hli := (h1.indep n).comp (shell_equiv (C₂.w ∘ eC ∘ r) eI.symm n)
      (shell_equiv (C₂.w ∘ eC ∘ r) eI.symm n).injective
    have hfn : (fun z : Shell I₂ (C₂.w ∘ eC ∘ r) n => raised f₂ (grBasis k C₂ ∘ eC ∘ r) z.val) =
        (fun z : Shell I₁ (C₂.w ∘ eC ∘ r) n => raised (f₂ ∘ eI) (grBasis k C₂ ∘ eC ∘ r) z.val) ∘
          (shell_equiv (C₂.w ∘ eC ∘ r) eI.symm n) :=
      funext fun z => hraised_eq z.val
    rwa [hfn]

end FanBridge

section HilbertHelpers

lemma acc_add (f g : ℕ → ℕ) : acc (f + g) = acc f + acc g := by
  funext n
  simp [acc, sum_add_distrib]

lemma acc_iter_add (d : ℕ) (f g : ℕ → ℕ) : acc^[d] (f + g) = acc^[d] f + acc^[d] g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, acc_add]

def shift1 (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else a (n - 1)

lemma acc_shift1_zero (a : ℕ → ℕ) : acc (shift1 a) 0 = 0 := by
  simp [acc, shift1]

lemma acc_shift1_succ (a : ℕ → ℕ) (n : ℕ) : acc (shift1 a) (n + 1) = acc a n := by
  simp only [acc, sum_range_succ', shift1, ite_true, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel, add_zero]

lemma acc_shift1_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    acc (shift1 a) n = ∑ r ∈ range n, a r := by
  cases n with
  | zero => simp [acc_shift1_zero]
  | succ n => rw [acc_shift1_succ]; rfl

lemma acc_iter_shift1 (d : ℕ) (a : ℕ → ℕ) :
    acc^[d] (shift1 a) = shift1 (acc^[d] a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext n
    cases n with
    | zero => simp [acc_shift1_zero, shift1]
    | succ n => simp [acc_shift1_succ, shift1]

lemma content_sum_elim {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂]
    (b₁ : B₁ → ℕ) (b₂ : B₂ → ℕ) :
    content (Sum.elim b₁ (fun j => b₂ j + 1)) = content b₁ + shift1 (content b₂) := by
  funext n
  let b := Sum.elim b₁ (fun j => b₂ j + 1)
  simp only [Pi.add_apply, content, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart : (univ.filter fun v : B₁ ⊕ B₂ => b v = n).card =
      (univ.filter fun j : B₁ => b₁ j = n).card +
        (univ.filter fun j : B₂ => b₂ j + 1 = n).card := by
    rw [show (univ.filter fun v : B₁ ⊕ B₂ => b v = n) =
        (univ.filter fun j : B₁ => b₁ j = n).image Sum.inl ∪
        (univ.filter fun j : B₂ => b₂ j + 1 = n).image Sum.inr from by
      ext v; cases v <;> simp [b]]
    rw [card_union_of_disjoint (by
      rw [disjoint_left]
      rintro _ h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, h⟩
      cases h)]
    rw [card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]
  rw [hpart]
  congr 1
  cases n with
  | zero => simp [shift1]
  | succ n =>
    simp [shift1, content, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma free_hilbert {k A I B : Type} [Field k] [CommRing A] [Algebra k A]
    [Fintype I] [Fintype B] {b : B → ℕ} {f : I → A} {r : B → A} {G : Grading k A}
    (h : Free b f r G) :
    (fun n => finrank k (G.layer n)) = acc^[Fintype.card I] (content b) := by
  rw [← count_frame b I]
  funext n
  let _ := @Fintype.ofFinite _ (shell_finite b I n)
  rw [← h.spans n, generations, finrank_span_eq_card (h.indep n), Nat.card_eq_fintype_card]

end HilbertHelpers

section AdjoinY

variable {k : Type} [Field k]

theorem free_adjoin_Y {I I_face S S_pos S_face B₁ B₂ : Type}
    [Fintype I] [Fintype I_face] [Fintype S] [Fintype S_pos] [Fintype S_face]
    [Fintype B₁] [Fintype B₂]
    (C : SubCone I S) (C_pos : SubCone I S_pos) (C_face : SubCone I_face S_face)
    (t : I) (eI : Option I_face ≃ I) (_heI : eI none = t)
    (yIdx : S) (c : S → k) (c_pos : S_pos → k) (c_face : S_face → k) (hcy : c yIdx ≠ 0)
    (ins_pos : C_pos.cone →+ C.cone) (hpos_inj : Function.Injective ins_pos)
    (hpos_w : ∀ m, C.w (ins_pos m) = C_pos.w m)
    (hpos_mem : ∀ m : C.cone, 0 ≤ m.val t ↔ m ∈ Set.range ins_pos)
    (ins_face : C_face.cone →+ C.cone) (hface_inj : Function.Injective ins_face)
    (hface_w : ∀ m, C.w (ins_face m) = C_face.w m)
    (hface_mem : ∀ m : C.cone, m.val t = 0 ↔ m ∈ Set.range ins_face)
    (hy_t : C.ray yIdx t = -1)
    (hy_mul_pos : ∀ m : C.cone, 0 < m.val t → C.w (C.point yIdx + m) ≠ C.w (C.point yIdx) + C.w m)
    (hy_mul_nonpos : ∀ m : C.cone, m.val t ≤ 0 → C.w (C.point yIdx + m) = C.w (C.point yIdx) + C.w m)
    (hneg_split : ∀ m : C.cone, m.val t < 0 →
      ∃ (m₀ : C_face.cone) (b : ℕ), 1 ≤ b ∧ m = ins_face m₀ + b • C.point yIdx)
    (hderiv_pos : ∀ i : I,
      C.deriv c i = grMap ins_pos hpos_w (C_pos.deriv c_pos i) +
        ((C.ray yIdx i : k) * c yIdx) • grBasis k C (C.point yIdx))
    (hderiv_face : ∀ i : I_face,
      grBasis k C (C.point yIdx) * C.deriv c (eI (some i)) =
        grBasis k C (C.point yIdx) * grMap ins_face hface_w (C_face.deriv c_face i) +
        ((C.ray yIdx (eI (some i)) : k) * c yIdx) •
          (grBasis k C (C.point yIdx) * grBasis k C (C.point yIdx)))
    (hderiv_t :
      grBasis k C (C.point yIdx) * C.deriv c t =
        (-c yIdx) • (grBasis k C (C.point yIdx) * grBasis k C (C.point yIdx)))
    (r_pos : B₁ → C_pos.cone) (r_face : B₂ → C_face.cone)
    (hfree_pos : Free (C_pos.w ∘ r_pos) (C_pos.deriv c_pos)
      (grBasis k C_pos ∘ r_pos) (grGrading k C_pos))
    (hfree_face : Free (C_face.w ∘ r_face) (C_face.deriv c_face)
      (grBasis k C_face ∘ r_face) (grGrading k C_face)) :
    let r' : B₁ ⊕ B₂ → C.cone :=
      Sum.elim (fun j => ins_pos (r_pos j)) (fun j => ins_face (r_face j) + C.point yIdx)
    Free (C.w ∘ r') (C.deriv c) (grBasis k C ∘ r') (grGrading k C) := by
  intro r'
  let y : C.cone := C.point yIdx
  let Y : GrAlg k C := grBasis k C y
  let ι_pos : GrAlg k C_pos →ₐ[k] GrAlg k C := grMap ins_pos hpos_w
  let ι_face : GrAlg k C_face →ₐ[k] GrAlg k C := grMap ins_face hface_w
  let J : Ideal (GrAlg k C) := Ideal.span (Set.range (C.deriv c))
  let q : GrAlg k C →ₗ[k] (GrAlg k C ⧸ J) := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hface_t : ∀ m₀ : C_face.cone, (ins_face m₀).val t = 0 := fun m₀ =>
    (hface_mem (ins_face m₀)).mpr ⟨m₀, rfl⟩
  have hpos_t : ∀ m₁ : C_pos.cone, 0 ≤ (ins_pos m₁).val t := fun m₁ =>
    (hpos_mem (ins_pos m₁)).mpr ⟨m₁, rfl⟩
  have hface_y_t : ∀ (m₀ : C_face.cone) (b : ℕ),
      (ins_face m₀ + b • y).val t = -(b : ℤ) := by
    intro m₀ b
    change (ins_face m₀).val t + (b : ℤ) * y.val t = -(b : ℤ)
    rw [hface_t m₀, zero_add]
    change (b : ℤ) * C.ray yIdx t = -(b : ℤ)
    rw [hy_t]; ring
  have hY_mul_face : ∀ (m₀ : C_face.cone) (b : ℕ),
      C.w (ins_face m₀ + b • y) = C_face.w m₀ + b ∧
      Y ^ b * grBasis k C (ins_face m₀) = grBasis k C (ins_face m₀ + b • y) := by
    intro m₀ b
    induction b with
    | zero =>
      simp [hface_w]
    | succ b ih =>
      let m' := ins_face m₀ + b • y
      have hm't : m'.val t ≤ 0 := by rw [hface_y_t m₀ b]; omega
      have hadd_eq : ins_face m₀ + (b + 1) • y = y + m' := by
        dsimp [m']; rw [succ_nsmul]; abel
      have hw : C.w (y + m') = C.w y + C.w m' := hy_mul_nonpos m' hm't
      constructor
      · rw [hadd_eq, hw, C.w_point, ih.1]; omega
      · rw [pow_succ', mul_assoc, ih.2, hadd_eq]
        change grBasis k C y * grBasis k C m' = _
        rw [grBasis_mul, ite_eq_left hw]
  have hb_eq : C.w ∘ r' = Sum.elim (C_pos.w ∘ r_pos) (fun j => C_face.w (r_face j) + 1) := by
    funext v
    cases v with
    | inl j => exact hpos_w (r_pos j)
    | inr j =>
      change C.w (ins_face (r_face j) + y) = C_face.w (r_face j) + 1
      simpa only [one_smul] using (hY_mul_face (r_face j) 1).1
  have hY2_mem : Y * Y ∈ J := by
    have h1 : Y * C.deriv c t ∈ J := Ideal.mul_mem_left J Y (Ideal.subset_span ⟨t, rfl⟩)
    rw [hderiv_t] at h1
    have h2 : algebraMap k (GrAlg k C) (-c yIdx)⁻¹ * ((-c yIdx) • (Y * Y)) ∈ J :=
      Ideal.mul_mem_left J _ h1
    rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hcy), one_smul] at h2
    exact h2
  have hY_face_deriv : ∀ i : I_face, Y * ι_face (C_face.deriv c_face i) ∈ J := by
    intro i
    have h1 : Y * C.deriv c (eI (some i)) ∈ J :=
      Ideal.mul_mem_left J Y (Ideal.subset_span ⟨eI (some i), rfl⟩)
    have h2 : ((C.ray yIdx (eI (some i)) : k) * c yIdx) • (Y * Y) ∈ J := by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left J _ hY2_mem
    have hsub : Y * ι_face (C_face.deriv c_face i) =
        Y * C.deriv c (eI (some i)) - ((C.ray yIdx (eI (some i)) : k) * c yIdx) • (Y * Y) := by
      have := hderiv_face i
      exact eq_sub_of_add_eq this.symm
    rw [hsub]
    exact J.sub_mem h1 h2
  have hY_pos_zero : ∀ m : C.cone, 0 < m.val t → Y * grBasis k C m = 0 := by
    intro m hm
    change grBasis k C y * grBasis k C m = 0
    rw [grBasis_mul, ite_eq_right (hy_mul_pos m hm)]
  -- Step 1: Surjectivity of samples onto imageLayer
  have hsurj : ∀ n : ℕ,
      (samples (C.w ∘ r') (grBasis k C ∘ r') n).map q = imageLayer (grGrading k C) J n := by
    intro n
    let Sn : Submodule k (GrAlg k C ⧸ J) := (samples (C.w ∘ r') (grBasis k C ∘ r') n).map q
    refine le_antisymm ?_ ?_
    · refine Submodule.map_mono ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact slice_basic (grBasis k C) C.w j.property
    · have hstepA : ∀ x ∈ (grGrading k C_face).layer (n - 1), 1 ≤ n → q (Y * ι_face x) ∈ Sn := by
        intro x hx hn1
        rw [← hfree_face.spans (n - 1)] at hx
        unfold generations at hx
        induction hx using Submodule.span_induction with
        | mem _ hz =>
          obtain ⟨⟨⟨a, j⟩, hlev⟩, rfl⟩ := hz
          by_cases ha0 : a = 0
          · subst ha0
            have hbj : C.w (r' (.inr j)) = n := by
              rw [show C.w (r' (.inr j)) = (C.w ∘ r') (.inr j) from rfl, hb_eq]
              simp only [Sum.elim_inr]
              have hlev' : C_face.w (r_face j) = n - 1 := by
                simpa [level] using hlev
              omega
            have hval : Y * ι_face (raised (C_face.deriv c_face) (grBasis k C_face ∘ r_face) (0, j)) =
                grBasis k C (r' (.inr j)) := by
              simp only [raised, Pi.zero_apply, pow_zero, prod_const_one, one_mul,
                Function.comp_apply, ι_face, grMap_basis]
              simpa only [r', Sum.elim_inr, pow_one, one_smul] using (hY_mul_face (r_face j) 1).2
            rw [hval]
            exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨.inr j, hbj⟩, rfl⟩)
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
            have hi' : 0 < a i := Nat.pos_of_ne_zero (by simpa using hi)
            let a' := a - Pi.single i (1 : ℕ)
            have hstep : step i (a', j) = (a, j) := by
              refine Prod.ext (funext fun l => ?_) rfl
              change (Pi.single i 1 : I_face → ℕ) l + (a l - (Pi.single i 1 : I_face → ℕ) l) = _
              by_cases hl : l = i
              · subst l; simp; omega
              · simp [hl]
            change q (Y * ι_face (raised (C_face.deriv c_face) (grBasis k C_face ∘ r_face) (a, j))) ∈ Sn
            rw [← hstep, step_raised, map_mul ι_face, ← mul_assoc]
            have hmemJ : Y * ι_face (C_face.deriv c_face i) *
                ι_face (raised (C_face.deriv c_face) (grBasis k C_face ∘ r_face) (a', j)) ∈ J :=
              Ideal.mul_mem_right _ J (hY_face_deriv i)
            have hq0 : q (Y * ι_face (C_face.deriv c_face i) *
                ι_face (raised (C_face.deriv c_face) (grBasis k C_face ∘ r_face) (a', j))) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr hmemJ
            rw [hq0]
            exact Sn.zero_mem
        | zero => rw [map_zero, mul_zero, map_zero]; exact Sn.zero_mem
        | add _ _ _ _ hx1 hx2 => rw [map_add, mul_add, map_add]; exact Sn.add_mem hx1 hx2
        | smul r _ _ hx1 => rw [map_smul, mul_smul_comm, map_smul]; exact Sn.smul_mem r hx1
      have hY_pos : ∀ u ∈ (grGrading k C_pos).layer (n - 1), 1 ≤ n → q (Y * ι_pos u) ∈ Sn := by
        intro u hu hn1
        change u ∈ TgfqtShortProof.HilbertStep.slice (grBasis k C_pos) C_pos.w (n - 1) at hu
        unfold TgfqtShortProof.HilbertStep.slice at hu
        induction hu using Submodule.span_induction with
        | mem _ hm =>
          obtain ⟨⟨m₁, hm₁⟩, rfl⟩ := hm
          rw [show ι_pos (grBasis k C_pos m₁) = grBasis k C (ins_pos m₁) from
            grMap_basis ins_pos hpos_w m₁]
          by_cases hgt : 0 < (ins_pos m₁).val t
          · rw [hY_pos_zero _ hgt, map_zero]; exact Sn.zero_mem
          · have hzero : (ins_pos m₁).val t = 0 := le_antisymm (not_lt.mp hgt) (hpos_t m₁)
            obtain ⟨m₀, hm₀⟩ := (hface_mem (ins_pos m₁)).mp hzero
            have hm₀w : C_face.w m₀ = n - 1 := by
              rw [← hface_w, hm₀, hpos_w, hm₁]
            rw [← hm₀, ← grMap_basis (k := k) ins_face hface_w m₀]
            exact hstepA (grBasis k C_face m₀) (slice_basic (grBasis k C_face) C_face.w hm₀w) hn1
        | zero => rw [map_zero, mul_zero, map_zero]; exact Sn.zero_mem
        | add _ _ _ _ hu1 hu2 => rw [map_add, mul_add, map_add]; exact Sn.add_mem hu1 hu2
        | smul r _ _ hu1 => rw [map_smul, mul_smul_comm, map_smul]; exact Sn.smul_mem r hu1
      have hpos_gen : ∀ x ∈ generations (k := k) (C_pos.w ∘ r_pos) (C_pos.deriv c_pos)
          (grBasis k C_pos ∘ r_pos) n, q (ι_pos x) ∈ Sn := by
        intro x hx
        unfold generations at hx
        induction hx using Submodule.span_induction with
        | mem _ hz =>
          obtain ⟨⟨⟨a, j⟩, hlev⟩, rfl⟩ := hz
          change q (ι_pos (raised (C_pos.deriv c_pos) (grBasis k C_pos ∘ r_pos) (a, j))) ∈ Sn
          by_cases ha0 : a = 0
          · subst ha0
            have hbj : C.w (r' (.inl j)) = n := by
              rw [show C.w (r' (.inl j)) = (C.w ∘ r') (.inl j) from rfl, hb_eq]
              simpa [level] using hlev
            have hval : ι_pos (raised (C_pos.deriv c_pos) (grBasis k C_pos ∘ r_pos) (0, j)) =
                grBasis k C (r' (.inl j)) := by
              simp only [raised, Pi.zero_apply, pow_zero, prod_const_one, one_mul,
                Function.comp_apply, ι_pos, grMap_basis, r', Sum.elim_inl]
            rw [hval]
            exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨.inl j, hbj⟩, rfl⟩)
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
            have hi' : 0 < a i := Nat.pos_of_ne_zero (by simpa using hi)
            let a' := a - Pi.single i (1 : ℕ)
            have hstep : step i (a', j) = (a, j) := by
              refine Prod.ext (funext fun l => ?_) rfl
              change (Pi.single i 1 : I → ℕ) l + (a l - (Pi.single i 1 : I → ℕ) l) = _
              by_cases hl : l = i
              · subst l; simp; omega
              · simp [hl]
            have hn1 : 1 ≤ n := by
              have hsum := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
              have : (∑ x, a x) + C_pos.w (r_pos j) = n := hlev
              omega
            have hlev' : level (C_pos.w ∘ r_pos) (a', j) = n - 1 := by
              have hst := step_level (C_pos.w ∘ r_pos) i (a', j)
              rw [hstep, hlev] at hst
              omega
            let u := raised (C_pos.deriv c_pos) (grBasis k C_pos ∘ r_pos) (a', j)
            have hu_mem : u ∈ (grGrading k C_pos).layer (n - 1) := by
              rw [← hfree_pos.spans (n - 1)]
              exact Submodule.subset_span ⟨⟨(a', j), hlev'⟩, rfl⟩
            have hder_eq : ι_pos (C_pos.deriv c_pos i) =
                C.deriv c i - ((C.ray yIdx i : k) * c yIdx) • Y :=
              eq_sub_of_add_eq (hderiv_pos i).symm
            rw [← hstep, step_raised, map_mul, hder_eq, sub_mul, map_sub, smul_mul_assoc, map_smul]
            have hqJ : q (C.deriv c i * ι_pos u) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr
                (Ideal.mul_mem_right _ J (Ideal.subset_span ⟨i, rfl⟩))
            rw [hqJ, zero_sub]
            exact Sn.neg_mem (Sn.smul_mem _ (hY_pos u hu_mem hn1))
        | zero => rw [map_zero, map_zero]; exact Sn.zero_mem
        | add _ _ _ _ hx1 hx2 => rw [map_add, map_add]; exact Sn.add_mem hx1 hx2
        | smul r _ _ hx1 => rw [map_smul, map_smul]; exact Sn.smul_mem r hx1
      change (TgfqtShortProof.HilbertStep.slice (grBasis k C) C.w n).map q ≤ Sn
      rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨m, hm⟩, rfl⟩
      change q (grBasis k C m) ∈ Sn
      by_cases hmt : 0 ≤ m.val t
      · obtain ⟨m₁, rfl⟩ := (hpos_mem m).mp hmt
        have hm₁w : C_pos.w m₁ = n := by rwa [hpos_w] at hm
        have hmem_gen : grBasis k C_pos m₁ ∈
            generations (k := k) (C_pos.w ∘ r_pos) (C_pos.deriv c_pos) (grBasis k C_pos ∘ r_pos) n := by
          rw [hfree_pos.spans n]
          exact slice_basic (grBasis k C_pos) C_pos.w hm₁w
        rw [← grMap_basis (k := k) ins_pos hpos_w m₁]
        exact hpos_gen _ hmem_gen
      · have hlt : m.val t < 0 := not_le.mp hmt
        obtain ⟨m₀, b, hb1, rfl⟩ := hneg_split m hlt
        have hwm : C_face.w m₀ + b = n := by rw [← (hY_mul_face m₀ b).1, hm]
        rw [← (hY_mul_face m₀ b).2]
        by_cases hb2 : 2 ≤ b
        · have hpow : Y ^ b = (Y * Y) * Y ^ (b - 2) := by
            rw [← sq, ← pow_add, Nat.add_sub_cancel' hb2]
          rw [hpow, mul_assoc]
          have hmemJ : (Y * Y) * (Y ^ (b - 2) * grBasis k C (ins_face m₀)) ∈ J :=
            Ideal.mul_mem_right _ J hY2_mem
          have hq0 : q ((Y * Y) * (Y ^ (b - 2) * grBasis k C (ins_face m₀))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmemJ
          rw [hq0]
          exact Sn.zero_mem
        · have hb_eq1 : b = 1 := by omega
          subst hb_eq1
          rw [pow_one, ← grMap_basis (k := k) ins_face hface_w m₀]
          have hn1 : 1 ≤ n := by omega
          have hm₀w : C_face.w m₀ = n - 1 := by omega
          exact hstepA (grBasis k C_face m₀) (slice_basic (grBasis k C_face) C_face.w hm₀w) hn1
  -- Step 2: Exact Hilbert function match
  have hhilb : (fun n => finrank k ((grGrading k C).layer n)) =
      acc^[Fintype.card I] (content (C.w ∘ r')) := by
    have hpos_h := free_hilbert hfree_pos
    have hface_h := free_hilbert hfree_face
    have hcardI : Fintype.card I = Fintype.card I_face + 1 := by
      rw [← Fintype.card_congr eI, Fintype.card_option]
    rw [hb_eq, content_sum_elim, acc_iter_add, hcardI,
      Function.iterate_succ_apply' acc (Fintype.card I_face) (shift1 _),
      acc_iter_shift1, ← hcardI, ← hpos_h,
      show (fun j => C_face.w (r_face j)) = C_face.w ∘ r_face from rfl, ← hface_h]
    funext n
    rw [Pi.add_apply, grGrading_rank, grGrading_rank, acc_shift1_eq_sum]
    simp_rw [grGrading_rank]
    let e_n : {m : C.cone // C.w m = n} ≃
        {m : C_pos.cone // C_pos.w m = n} ⊕
          (Σ r : Fin n, {m : C_face.cone // C_face.w m = r.val}) :=
      { toFun := fun ⟨m, hm⟩ =>
          if hmt : 0 ≤ m.val t then
            let m₁ := ((hpos_mem m).mp hmt).choose
            .inl ⟨m₁, by
              have hspec := ((hpos_mem m).mp hmt).choose_spec
              rw [← hpos_w, hspec, hm]⟩
          else
            let hlt : m.val t < 0 := not_le.mp hmt
            let m₀ := (hneg_split m hlt).choose
            let h1 := (hneg_split m hlt).choose_spec
            let b := h1.choose
            have hspec := h1.choose_spec
            have hsum : C_face.w m₀ + b = n := by
              rw [← (hY_mul_face m₀ b).1, ← hspec.2, hm]
            .inr ⟨⟨C_face.w m₀, by omega⟩, ⟨m₀, rfl⟩⟩
        invFun := fun z =>
          match z with
          | .inl ⟨m₁, hm₁⟩ => ⟨ins_pos m₁, by rw [hpos_w, hm₁]⟩
          | .inr ⟨⟨r, hr⟩, ⟨m₀, hm₀⟩⟩ =>
              ⟨ins_face m₀ + (n - r) • y, by
                rw [(hY_mul_face m₀ (n - r)).1, hm₀, Nat.add_sub_cancel' hr.le]⟩
        left_inv := fun ⟨m, hm⟩ => by
          dsimp
          split_ifs with hmt
          · exact Subtype.ext ((hpos_mem m).mp hmt).choose_spec
          · apply Subtype.ext
            let hlt : m.val t < 0 := not_le.mp hmt
            let m₀ := (hneg_split m hlt).choose
            let h1 := (hneg_split m hlt).choose_spec
            let b := h1.choose
            have hspec := h1.choose_spec
            have hsum : C_face.w m₀ + b = n := by
              rw [← (hY_mul_face m₀ b).1, ← hspec.2, hm]
            have hbn : n - C_face.w m₀ = b := by omega
            change ins_face m₀ + (n - C_face.w m₀) • y = m
            rw [hbn, ← hspec.2]
        right_inv := fun z => by
          cases z with
          | inl u =>
            rcases u with ⟨m₁, hm₁⟩
            dsimp
            split_ifs with h
            · congr 1
              apply Subtype.ext
              exact hpos_inj ((hpos_mem (ins_pos m₁)).mp (hpos_t m₁)).choose_spec
            · exact absurd (hpos_t m₁) h
          | inr u =>
            rcases u with ⟨⟨r, hr⟩, ⟨m₀, hm₀⟩⟩
            have hlt : (ins_face m₀ + (n - r) • y).val t < 0 := by
              rw [hface_y_t m₀ (n - r)]; omega
            dsimp only
            split_ifs with hmt
            · exfalso
              have hmt' : 0 ≤ (ins_face m₀ + (n - r) • y).val t := hmt
              omega
            · congr 1
              let m := ins_face m₀ + (n - r) • y
              let m₀' := (hneg_split m hlt).choose
              let h1 := (hneg_split m hlt).choose_spec
              let b' := h1.choose
              have hspec := h1.choose_spec
              have hb_eq' : b' = n - r := by
                have ht1 := congrArg (fun x : C.cone => x.val t) hspec.2
                rw [hface_y_t m₀ (n - r), hface_y_t m₀' b'] at ht1
                omega
              have hm₀_eq : m₀' = m₀ := by
                apply hface_inj
                have heq : m = ins_face m₀' + b' • y := hspec.2
                rw [hb_eq'] at heq
                exact add_right_cancel heq.symm
              have hsub : ∀ {a b : Fin n} (_ : a = b)
                  (x : {u : C_face.cone // C_face.w u = a.val})
                  (z : {u : C_face.cone // C_face.w u = b.val}),
                  x.val = z.val → HEq x z := by
                rintro a _ rfl ⟨x, hx⟩ ⟨z, hz⟩ h; cases h; rfl
              refine Sigma.ext (Fin.ext (by change C_face.w m₀' = r; rw [hm₀_eq, hm₀])) ?_
              exact hsub (Fin.ext (by change C_face.w m₀' = r; rw [hm₀_eq, hm₀])) _ _ hm₀_eq }
    have hfin1 : Finite {m : C_pos.cone // C_pos.w m = n} := C_pos.tile_finite n
    have hfin2 : ∀ r : Fin n, Finite {m : C_face.cone // C_face.w m = r.val} :=
      fun r => C_face.tile_finite r.val
    rw [Nat.card_congr e_n, Nat.card_sum, Nat.card_sigma,
      Fin.sum_univ_eq_sum_range (fun r => Nat.card {m : C_face.cone // C_face.w m = r}) n]
  exact free_of_eq (C.w ∘ r') (C.deriv c) (grBasis k C ∘ r') (grGrading k C)
    (C.deriv_mem c) (fun j => slice_basic (grBasis k C) C.w rfl) hsurj hhilb

end AdjoinY

end F3bgcFourCorner

