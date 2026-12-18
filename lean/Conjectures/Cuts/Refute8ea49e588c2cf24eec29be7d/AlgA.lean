import Mathlib

namespace JacobsonRefute.Alg

noncomputable section

/-!
# Module A: Noncommutative Algebra Infrastructure

1. Noetherian transfer and opposite rings
2. Skew polynomial rings and Skew Hilbert Basis Theorem
3. Normal-generator Rees rings, Artin-Rees, adic separatedness, and Ore condition
4. Both-sided Ore localization properties
5. Idealizer Noetherianity criterion
6. Noncommutative bimodule tensor product and triangular matrix rings
-/

section NoetherianTransfer

theorem isNoetherianRing_of_surjective {R S : Type*} [Ring R] [Ring S] [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsNoetherianRing S := by
  have : RingHomSurjective f := ⟨hf⟩
  exact isNoetherian_of_surjective f.toSemilinearMap (LinearMap.range_eq_top.mpr hf)

def opLinearEquivOp (R : Type*) [Ring R] : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_add' := MulOpposite.op_add
  map_smul' r x := by
    change MulOpposite.op (x * MulOpposite.unop r) = r * MulOpposite.op x
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

theorem isNoetherian_op_iff_isNoetherianRing_op (R : Type*) [Ring R] :
    IsNoetherian Rᵐᵒᵖ R ↔ IsNoetherianRing Rᵐᵒᵖ :=
  ⟨fun _ => isNoetherian_of_linearEquiv (opLinearEquivOp R),
   fun _ => isNoetherian_of_linearEquiv (opLinearEquivOp R).symm⟩

theorem isNoetherian_op_of_surjective {R S : Type*} [Ring R] [Ring S] [IsNoetherian Rᵐᵒᵖ R]
    (f : R →+* S) (hf : Function.Surjective f) : IsNoetherian Sᵐᵒᵖ S := by
  have : IsNoetherianRing Rᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R).mp inferInstance
  have hsurj : Function.Surjective f.op := fun y => by
    obtain ⟨x, hx⟩ := hf (MulOpposite.unop y)
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa using hx)⟩
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_of_surjective f.op hsurj
  exact (isNoetherian_op_iff_isNoetherianRing_op S).mpr inferInstance

theorem isNoetherianRing_of_antiEquiv {R S : Type*} [Ring R] [Ring S] [IsNoetherian Rᵐᵒᵖ R]
    (e : R ≃+* Sᵐᵒᵖ) : IsNoetherianRing S := by
  have : IsNoetherianRing Rᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R).mp inferInstance
  let g : Rᵐᵒᵖ ≃+* S := e.op.trans (RingEquiv.opOp S).symm
  exact isNoetherianRing_of_surjective g.toRingHom g.surjective

theorem isNoetherian_op_of_antiEquiv {R S : Type*} [Ring R] [Ring S] [IsNoetherianRing R]
    (e : R ≃+* Sᵐᵒᵖ) : IsNoetherian Sᵐᵒᵖ S := by
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_of_surjective e.toRingHom e.surjective
  exact (isNoetherian_op_iff_isNoetherianRing_op S).mpr inferInstance

end NoetherianTransfer

section SkewPolySection

def iterEquiv {R : Type*} [Ring R] (e : R ≃+* R) : ℕ → (R ≃+* R)
  | 0 => RingEquiv.refl R
  | n + 1 => (iterEquiv e n).trans e

@[simp]
theorem iterEquiv_zero {R : Type*} [Ring R] (e : R ≃+* R) (x : R) :
    iterEquiv e 0 x = x := rfl

@[simp]
theorem iterEquiv_succ {R : Type*} [Ring R] (e : R ≃+* R) (n : ℕ) (x : R) :
    iterEquiv e (n + 1) x = e (iterEquiv e n x) := rfl

@[simp]
theorem iterEquiv_one {R : Type*} [Ring R] (e : R ≃+* R) (x : R) :
    iterEquiv e 1 x = e x := rfl

theorem iterEquiv_add {R : Type*} [Ring R] (e : R ≃+* R) (m n : ℕ) (x : R) :
    iterEquiv e (m + n) x = iterEquiv e n (iterEquiv e m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, iterEquiv_succ, ih, iterEquiv_succ]

theorem iterEquiv_comm {R : Type*} [Ring R] (e : R ≃+* R) (m n : ℕ) (x : R) :
    iterEquiv e m (iterEquiv e n x) = iterEquiv e n (iterEquiv e m x) := by
  rw [← iterEquiv_add, ← iterEquiv_add, Nat.add_comm]

theorem iterEquiv_succ' {R : Type*} [Ring R] (e : R ≃+* R) (n : ℕ) (x : R) :
    iterEquiv e (n + 1) x = iterEquiv e n (e x) := by
  rw [iterEquiv_succ, ← iterEquiv_one e (iterEquiv e n x), iterEquiv_comm, iterEquiv_one]

theorem iterEquiv_symm_cancel {R : Type*} [Ring R] (e : R ≃+* R) (n : ℕ) (x : R) :
    iterEquiv e n (iterEquiv e.symm n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterEquiv_succ', iterEquiv_succ, e.apply_symm_apply, ih]

theorem iterEquiv_cancel_symm {R : Type*} [Ring R] (e : R ≃+* R) (n : ℕ) (x : R) :
    iterEquiv e.symm n (iterEquiv e n x) = x := by
  simpa using iterEquiv_symm_cancel e.symm n x

structure SkewPoly (R : Type*) [Ring R] (e : R ≃+* R) where
  toFinsupp : ℕ →₀ R

namespace SkewPoly

variable {R : Type*} [Ring R] {e : R ≃+* R}

theorem ext {p q : SkewPoly R e} (h : p.toFinsupp = q.toFinsupp) : p = q := by
  cases p; cases q; congr 1

def coeff (p : SkewPoly R e) (n : ℕ) : R := p.toFinsupp n

theorem ext_coeff {p q : SkewPoly R e} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q
  congr 1
  exact Finsupp.ext h

instance : Zero (SkewPoly R e) := ⟨⟨0⟩⟩
instance : Add (SkewPoly R e) := ⟨fun p q => ⟨p.toFinsupp + q.toFinsupp⟩⟩
instance : Neg (SkewPoly R e) := ⟨fun p => ⟨-p.toFinsupp⟩⟩
instance : Sub (SkewPoly R e) := ⟨fun p q => ⟨p.toFinsupp - q.toFinsupp⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0 : SkewPoly R e).coeff n = 0 := rfl
@[simp] theorem coeff_add (p q : SkewPoly R e) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl
@[simp] theorem coeff_neg (p : SkewPoly R e) (n : ℕ) : (-p).coeff n = -p.coeff n := rfl
@[simp] theorem coeff_sub (p q : SkewPoly R e) (n : ℕ) :
    (p - q).coeff n = p.coeff n - q.coeff n := rfl

instance : AddCommGroup (SkewPoly R e) :=
  { zero_add := fun p => ext_coeff fun n => zero_add _
    , add_assoc := fun p q r => ext_coeff fun n => add_assoc _ _ _
    , add_zero := fun p => ext_coeff fun n => add_zero _
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun p => ext_coeff fun n => neg_add_cancel _
    , add_comm := fun p q => ext_coeff fun n => add_comm _ _
    sub_eq_add_neg := fun p q => ext_coeff fun n => sub_eq_add_neg _ _ }

def coeffAddHom (n : ℕ) : SkewPoly R e →+ R where
  toFun p := p.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewPoly R e) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (coeffAddHom (e := e) k) f s

def monomial (n : ℕ) (c : R) : SkewPoly R e := ⟨Finsupp.single n c⟩

@[simp]
theorem coeff_monomial (n k : ℕ) (c : R) :
    (monomial (e := e) n c).coeff k = if n = k then c else 0 := by
  simp [monomial, coeff, Finsupp.single_apply]

@[simp]
theorem monomial_zero (n : ℕ) : monomial (e := e) n 0 = 0 :=
  ext_coeff fun k => by simp

theorem monomial_add (n : ℕ) (a b : R) :
    monomial (e := e) n (a + b) = monomial n a + monomial n b :=
  ext_coeff fun k => by by_cases h : n = k <;> simp [h]

theorem induction_on {P : SkewPoly R e → Prop} (p : SkewPoly R e)
    (h0 : P 0) (hmono : ∀ n c, P (monomial n c))
    (hadd : ∀ p q, P p → P q → P (p + q)) : P p := by
  rcases p with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add n c g _ _ ih =>
    exact hadd (monomial n c) ⟨g⟩ (hmono n c) ih

def mul (p q : SkewPoly R e) : SkewPoly R e :=
  ⟨p.toFinsupp.sum fun i a =>
    q.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * iterEquiv e.symm i b)⟩

instance : One (SkewPoly R e) := ⟨monomial 0 1⟩
instance : Mul (SkewPoly R e) := ⟨mul⟩

theorem mul_def (p q : SkewPoly R e) :
    (p * q).toFinsupp =
      p.toFinsupp.sum fun i a =>
        q.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * iterEquiv e.symm i b) := rfl

theorem monomial_mul_monomial (i j : ℕ) (a b : R) :
    monomial (e := e) i a * monomial j b = monomial (i + j) (a * iterEquiv e.symm i b) := by
  apply SkewPoly.ext
  rw [mul_def]
  simp only [monomial]
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

private theorem zero_mul' (p : SkewPoly R e) : 0 * p = 0 := by
  apply SkewPoly.ext
  rw [mul_def]
  change (0 : ℕ →₀ R).sum _ = 0
  simp

private theorem mul_zero' (p : SkewPoly R e) : p * 0 = 0 := by
  apply SkewPoly.ext
  rw [mul_def]
  change p.toFinsupp.sum (fun i a => (0 : ℕ →₀ R).sum _) = 0
  simp

private theorem add_mul' (p q r : SkewPoly R e) : (p + q) * r = p * r + q * r := by
  apply SkewPoly.ext
  rw [mul_def]
  change (p.toFinsupp + q.toFinsupp).sum _ = (p * r).toFinsupp + (q * r).toFinsupp
  rw [Finsupp.sum_add_index']
  · rfl
  · intro i; simp
  · intro i a b
    rw [← Finsupp.sum_add]
    congr 1; ext j c
    rw [add_mul, Finsupp.single_add]

private theorem mul_add' (p q r : SkewPoly R e) : p * (q + r) = p * q + p * r := by
  apply SkewPoly.ext
  rw [mul_def]
  change p.toFinsupp.sum (fun i a => (q.toFinsupp + r.toFinsupp).sum _) =
    (p * q).toFinsupp + (p * r).toFinsupp
  rw [mul_def, mul_def, ← Finsupp.sum_add]
  congr 1; ext i a
  rw [Finsupp.sum_add_index']
  · intro j; simp
  · intro j b c
    rw [map_add, mul_add, Finsupp.single_add]

private theorem one_mul' (p : SkewPoly R e) : 1 * p = p := by
  apply SkewPoly.ext
  rw [mul_def]
  change (Finsupp.single 0 (1 : R)).sum _ = p.toFinsupp
  rw [Finsupp.sum_single_index (by simp)]
  simp

private theorem mul_one' (p : SkewPoly R e) : p * 1 = p := by
  apply SkewPoly.ext
  rw [mul_def]
  change p.toFinsupp.sum (fun i a => (Finsupp.single 0 (1 : R)).sum _) = p.toFinsupp
  have h : ∀ i a, (Finsupp.single 0 (1 : R)).sum
      (fun j b => Finsupp.single (i + j) (a * iterEquiv e.symm i b)) = Finsupp.single i a := by
    intro i a
    rw [Finsupp.sum_single_index (by simp)]
    simp
  simp_rw [h]
  exact Finsupp.sum_single p.toFinsupp

private theorem mul_assoc' (p q r : SkewPoly R e) : (p * q) * r = p * (q * r) := by
  refine induction_on (P := fun p => (p * q) * r = p * (q * r)) p ?_ ?_ ?_
  · rw [zero_mul', zero_mul', zero_mul']
  · intro i a
    refine induction_on (P := fun q => (monomial i a * q) * r = monomial i a * (q * r)) q ?_ ?_ ?_
    · rw [mul_zero', zero_mul', mul_zero']
    · intro j b
      refine induction_on (P := fun r => (monomial i a * monomial j b) * r =
          monomial i a * (monomial j b * r)) r ?_ ?_ ?_
      · rw [mul_zero', mul_zero', mul_zero']
      · intro k c
        rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
          monomial_mul_monomial, Nat.add_assoc, map_mul, mul_assoc, iterEquiv_add, iterEquiv_comm]
      · intro r₁ r₂ h₁ h₂
        rw [mul_add', mul_add', mul_add', h₁, h₂]
    · intro q₁ q₂ h₁ h₂
      rw [mul_add', add_mul', add_mul', mul_add', h₁, h₂]
  · intro p₁ p₂ h₁ h₂
    rw [add_mul', add_mul', add_mul', h₁, h₂]

instance : Ring (SkewPoly R e) where
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

def C : R →+* SkewPoly R e where
  toFun := monomial 0
  map_one' := rfl
  map_mul' a b := by rw [monomial_mul_monomial]; simp
  map_zero' := monomial_zero 0
  map_add' := monomial_add 0

def X : SkewPoly R e := monomial 1 1

theorem C_apply (c : R) : SkewPoly.C (e := e) c = monomial 0 c := rfl

theorem X_def : (SkewPoly.X : SkewPoly R e) = monomial 1 1 := rfl

theorem C_mul_X (c : R) : SkewPoly.C (e := e) c * SkewPoly.X = SkewPoly.X * SkewPoly.C (e c) := by
  rw [C_apply, C_apply, X_def, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem X_mul_C (c : R) : SkewPoly.X * SkewPoly.C (e := e) c = SkewPoly.C (e.symm c) * SkewPoly.X := by
  rw [C_mul_X, e.apply_symm_apply]

theorem X_pow (n : ℕ) : (SkewPoly.X : SkewPoly R e) ^ n = monomial n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, X_def, monomial_mul_monomial]
    simp

theorem C_mul_X_pow (c : R) (n : ℕ) : SkewPoly.C (e := e) c * SkewPoly.X ^ n = monomial n c := by
  rw [C_apply, X_pow, monomial_mul_monomial]
  simp

theorem monomial_mul_coeff (d : ℕ) (c : R) (p : SkewPoly R e) (k : ℕ) :
    (monomial d c * p).coeff k =
      if d ≤ k then c * iterEquiv e.symm d (p.coeff (k - d)) else 0 := by
  rw [coeff, mul_def]
  simp only [monomial]
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  change Finsupp.applyAddHom k _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases hdk : d ≤ k
  · simp only [hdk, ↓reduceIte]
    rw [Finset.sum_eq_single (k - d)]
    · have hadd : d + (k - d) = k := Nat.add_sub_of_le hdk
      simp [hadd, coeff]
    · intro j _ hj
      have hne : d + j ≠ k := by omega
      simp [hne]
    · intro hnot
      have h0 : p.toFinsupp (k - d) = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  · simp only [hdk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have hne : d + j ≠ k := by omega
    simp [hne]

theorem coeff_C_mul (c : R) (p : SkewPoly R e) (k : ℕ) :
    (SkewPoly.C (e := e) c * p).coeff k = c * p.coeff k := by
  rw [C_apply, monomial_mul_coeff]
  simp

theorem coeff_X_mul (p : SkewPoly R e) (k : ℕ) :
    (SkewPoly.X * p).coeff (k + 1) = e.symm (p.coeff k) := by
  rw [X_def, monomial_mul_coeff]
  simp

theorem coeff_X_mul_zero (p : SkewPoly R e) :
    (SkewPoly.X * p).coeff 0 = 0 := by
  rw [X_def, monomial_mul_coeff]
  simp

theorem ringHom_ext {D : Type*} [Ring D] {f g : SkewPoly R e →+* D}
    (hC : ∀ c, f (SkewPoly.C c) = g (SkewPoly.C c)) (hX : f SkewPoly.X = g SkewPoly.X) :
    f = g := by
  ext p
  refine induction_on (P := fun p => f p = g p) p ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro n c
    rw [← C_mul_X_pow, map_mul, map_mul, map_pow, map_pow, hC, hX]
  · intro p₁ p₂ h₁ h₂
    rw [map_add, map_add, h₁, h₂]

def lift {D : Type*} [Ring D] (f : R →+* D) (x : D) (h : ∀ c, f c * x = x * f (e c)) :
    SkewPoly R e →+* D where
  toFun p := p.toFinsupp.sum fun i a => f a * x ^ i
  map_one' := by
    change (Finsupp.single 0 (1 : R)).sum _ = 1
    rw [Finsupp.sum_single_index (by simp)]
    simp
  map_zero' := by
    change (0 : ℕ →₀ R).sum _ = 0
    simp
  map_add' p q := by
    change (p.toFinsupp + q.toFinsupp).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro i; simp
    · intro i a b; rw [map_add, add_mul]
  map_mul' p q := by
    have hadd : ∀ u v : SkewPoly R e,
        ((u + v).toFinsupp.sum fun i a => f a * x ^ i) =
          (u.toFinsupp.sum fun i a => f a * x ^ i) + (v.toFinsupp.sum fun i a => f a * x ^ i) := by
      intro u v
      change (u.toFinsupp + v.toFinsupp).sum _ = _
      rw [Finsupp.sum_add_index']
      · intro i; simp
      · intro i a b; rw [map_add, add_mul]
    have hzero : ((0 : SkewPoly R e).toFinsupp.sum fun i a => f a * x ^ i) = 0 := by
      change (0 : ℕ →₀ R).sum _ = 0; simp
    have hmono : ∀ n c, ((monomial (e := e) n c).toFinsupp.sum fun i a => f a * x ^ i) =
        f c * x ^ n := by
      intro n c
      change (Finsupp.single n c).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]
    have hpow : ∀ (i : ℕ) (c : R), x ^ i * f c = f (iterEquiv e.symm i c) * x ^ i := by
      intro i
      induction i with
      | zero => intro c; simp
      | succ i ih =>
        intro c
        calc
          x ^ (i + 1) * f c = x ^ i * (x * f c) := by rw [pow_succ, mul_assoc]
          _ = x ^ i * (f (e.symm c) * x) := by
            have hc := h (e.symm c)
            rw [e.apply_symm_apply] at hc
            rw [← hc]
          _ = (x ^ i * f (e.symm c)) * x := by rw [mul_assoc]
          _ = f (iterEquiv e.symm i (e.symm c)) * x ^ i * x := by rw [ih]
          _ = f (iterEquiv e.symm (i + 1) c) * x ^ (i + 1) := by
            rw [mul_assoc, ← pow_succ, iterEquiv_succ']
    refine induction_on (P := fun p => ((p * q).toFinsupp.sum fun i a => f a * x ^ i) =
        (p.toFinsupp.sum fun i a => f a * x ^ i) * (q.toFinsupp.sum fun i a => f a * x ^ i)) p ?_ ?_ ?_
    · rw [zero_mul, hzero, zero_mul]
    · intro i a
      refine induction_on (P := fun q =>
          (((monomial (e := e) i a * q).toFinsupp.sum fun k c => f c * x ^ k) =
            ((monomial (e := e) i a).toFinsupp.sum fun k c => f c * x ^ k) *
              (q.toFinsupp.sum fun k c => f c * x ^ k))) q ?_ ?_ ?_
      · rw [mul_zero, hzero, mul_zero]
      · intro j b
        rw [monomial_mul_monomial, hmono, hmono, hmono, map_mul, pow_add]
        calc
          f a * f (iterEquiv e.symm i b) * (x ^ i * x ^ j)
              = f a * (f (iterEquiv e.symm i b) * x ^ i) * x ^ j := by simp [mul_assoc]
          _ = f a * (x ^ i * f b) * x ^ j := by rw [← hpow]
          _ = f a * x ^ i * (f b * x ^ j) := by simp [mul_assoc]
      · intro q₁ q₂ h₁ h₂
        rw [mul_add, hadd, hadd, mul_add, h₁, h₂]
    · intro p₁ p₂ h₁ h₂
      rw [add_mul, hadd, hadd, add_mul, h₁, h₂]

@[simp]
theorem lift_C {D : Type*} [Ring D] (f : R →+* D) (x : D) (h : ∀ c, f c * x = x * f (e c))
    (c : R) : lift f x h (SkewPoly.C c) = f c := by
  change (Finsupp.single 0 c).sum (fun i a => f a * x ^ i) = f c
  rw [Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem lift_X {D : Type*} [Ring D] (f : R →+* D) (x : D) (h : ∀ c, f c * x = x * f (e c)) :
    lift f x h SkewPoly.X = x := by
  change (Finsupp.single 1 (1 : R)).sum (fun i a => f a * x ^ i) = x
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem isNoetherianRing [IsNoetherianRing R] : IsNoetherianRing (SkewPoly R e) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let J : ℕ → Ideal R := fun n =>
    { carrier := { c : R | ∃ p ∈ I, (∀ k > n, p.coeff k = 0) ∧ iterEquiv e n (p.coeff n) = c }
      zero_mem' := ⟨0, I.zero_mem, fun _ _ => rfl, by simp⟩
      , add_mem' := by
        rintro a b ⟨p, hp, hpd, rfl⟩ ⟨q, hq, hqd, rfl⟩
        exact ⟨p + q, I.add_mem hp hq, fun k hk => by simp [hpd k hk, hqd k hk], by simp⟩
      smul_mem' := by
        rintro r a ⟨p, hp, hpd, rfl⟩
        refine ⟨SkewPoly.C (iterEquiv e.symm n r) * p, I.mul_mem_left _ hp, ?_, ?_⟩
        · intro k hk
          rw [coeff_C_mul, hpd k hk, mul_zero]
        · rw [coeff_C_mul, map_mul, iterEquiv_symm_cancel]
          rfl }
  have hmono : Monotone J := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans fun c hc => ?_
      rcases hc with ⟨p, hp, hpd, rfl⟩
      refine ⟨SkewPoly.X * p, I.mul_mem_left _ hp, ?_, ?_⟩
      · intro j hj
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [coeff_X_mul, hpd j' (by omega), map_zero]
      · rw [coeff_X_mul, iterEquiv_succ', e.apply_symm_apply]
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨J, hmono⟩
  have hfg : ∀ d : ℕ, (J d).FG := fun d => IsNoetherian.noetherian (J d)
  choose S hS using hfg
  have hwit : ∀ (d : ℕ) (c : R), c ∈ S d →
      ∃ p ∈ I, (∀ k > d, p.coeff k = 0) ∧ iterEquiv e d (p.coeff d) = c := by
    intro d c hc
    have : c ∈ J d := by rw [← hS d]; exact Ideal.subset_span hc
    exact this
  let pick (d : ℕ) (c : R) : SkewPoly R e :=
    if h : c ∈ S d then Classical.choose (hwit d c h) else 0
  have hpick_mem : ∀ d c, c ∈ S d → pick d c ∈ I := fun d c h => by
    simp only [pick, h, ↓reduceDIte]
    exact (Classical.choose_spec (hwit d c h)).1
  have hpick_deg : ∀ d c, c ∈ S d → ∀ k > d, (pick d c).coeff k = 0 := fun d c h => by
    simp only [pick, h, ↓reduceDIte]
    exact (Classical.choose_spec (hwit d c h)).2.1
  have hpick_lead : ∀ d c, c ∈ S d → iterEquiv e d ((pick d c).coeff d) = c := fun d c h => by
    simp only [pick, h, ↓reduceDIte]
    exact (Classical.choose_spec (hwit d c h)).2.2
  let G : Finset (SkewPoly R e) := (Finset.range (N + 1)).biUnion fun d => (S d).image (pick d)
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro p hp
    simp only [G, Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Set.mem_iUnion,
      Set.mem_image, Finset.mem_coe] at hp
    rcases hp with ⟨d, _, c, hc, rfl⟩
    exact hpick_mem d c hc
  · have hbound : ∀ (n : ℕ) (p : SkewPoly R e), p ∈ I → (∀ k ≥ n, p.coeff k = 0) →
        p ∈ Ideal.span (G : Set (SkewPoly R e)) := by
      intro n
      induction n with
      | zero =>
        intro p _ hp0
        have : p = 0 := ext_coeff fun k => hp0 k (Nat.zero_le k)
        rw [this]
        exact Ideal.zero_mem _
      | succ n ih =>
        intro p hp hp0
        have hpdeg : ∀ k > n, p.coeff k = 0 := fun k hk => hp0 k hk
        let d := min n N
        have hd_le_n : d ≤ n := Nat.min_le_left n N
        have hd_le_N : d ≤ N := Nat.min_le_right n N
        have hJd : J n = J d := by
          by_cases h : n ≤ N
          · simp [d, Nat.min_eq_left h]
          · have h1 : N ≤ n := Nat.le_of_not_ge h
            simp only [d, Nat.min_eq_right h1]
            exact (hN n h1).symm
        have hc : iterEquiv e n (p.coeff n) ∈ Ideal.span (S d : Set R) := by
          rw [hS d, ← hJd]
          exact ⟨p, hp, hpdeg, rfl⟩
        rw [Submodule.mem_span_finset] at hc
        rcases hc with ⟨f, _, hf_sum⟩
        let q : SkewPoly R e :=
          ∑ a ∈ S d, monomial (n - d) (iterEquiv e.symm n (f a)) * pick d a
        have hq_mem : q ∈ Ideal.span (G : Set (SkewPoly R e)) := by
          refine Ideal.sum_mem _ fun a ha => ?_
          refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
          simp only [G, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          exact ⟨d, Nat.lt_succ_of_le hd_le_N, a, ha, rfl⟩
        have hq_in_I : q ∈ I := by
          refine Ideal.sum_mem _ fun a ha => I.mul_mem_left _ (hpick_mem d a ha)
        have hq_deg : ∀ k > n, q.coeff k = 0 := by
          intro k hk
          rw [coeff_sum]
          apply Finset.sum_eq_zero
          intro a ha
          have hle : n - d ≤ k := by omega
          rw [monomial_mul_coeff]
          simp only [hle, ↓reduceIte]
          rw [hpick_deg d a ha (k - (n - d)) (by omega), map_zero, mul_zero]
        have hq_lead : q.coeff n = p.coeff n := by
          apply (iterEquiv e n).injective
          rw [coeff_sum, map_sum]
          have hcomp : ∀ (k : ℕ) (x : R),
              iterEquiv e (d + k) (iterEquiv e.symm k x) = iterEquiv e d x := by
            intro k x
            rw [iterEquiv_add, iterEquiv_comm, iterEquiv_symm_cancel]
          have hterm : ∀ a ∈ S d,
              iterEquiv e n ((monomial (n - d) (iterEquiv e.symm n (f a)) * pick d a).coeff n) =
                f a * a := by
            intro a ha
            have hle : n - d ≤ n := by omega
            rw [monomial_mul_coeff]
            simp only [hle, ↓reduceIte]
            have hsub : n - (n - d) = d := by omega
            rw [hsub, map_mul, iterEquiv_symm_cancel]
            have hsplit : d + (n - d) = n := by omega
            have hstep := hcomp (n - d) ((pick d a).coeff d)
            rw [hsplit] at hstep
            rw [hstep, hpick_lead d a ha]
          rw [Finset.sum_congr rfl hterm]
          simpa [smul_eq_mul] using hf_sum
        have hpq : p - q ∈ Ideal.span (G : Set (SkewPoly R e)) := by
          apply ih (p - q) (I.sub_mem hp hq_in_I)
          intro k hk
          rw [coeff_sub]
          by_cases hkn : k = n
          · subst hkn; rw [hq_lead, sub_self]
          · rw [hpdeg k (by omega), hq_deg k (by omega), sub_self]
        have : p = (p - q) + q := by abel
        rw [this]
        exact Ideal.add_mem _ hpq hq_mem
    intro p hp
    let m := p.toFinsupp.support.sup id + 1
    apply hbound m p hp
    intro k hk
    by_contra hne
    have hmem : k ∈ p.toFinsupp.support := Finsupp.mem_support_iff.mpr hne
    have hle : k ≤ p.toFinsupp.support.sup id := Finset.le_sup (f := id) hmem
    omega

def opEquiv : SkewPoly Rᵐᵒᵖ e.symm.op ≃+* (SkewPoly R e)ᵐᵒᵖ := by
  let f : Rᵐᵒᵖ →+* (SkewPoly R e)ᵐᵒᵖ := (SkewPoly.C (e := e)).op
  let Φ : SkewPoly Rᵐᵒᵖ e.symm.op →+* (SkewPoly R e)ᵐᵒᵖ :=
    SkewPoly.lift f (MulOpposite.op SkewPoly.X) fun c => by
      apply MulOpposite.unop_injective
      change SkewPoly.X * SkewPoly.C (MulOpposite.unop c) =
        SkewPoly.C (e.symm (MulOpposite.unop c)) * SkewPoly.X
      exact X_mul_C (MulOpposite.unop c)
  let cToOp : R →+* (SkewPoly Rᵐᵒᵖ e.symm.op)ᵐᵒᵖ :=
    { toFun := fun c => MulOpposite.op (SkewPoly.C (MulOpposite.op c))
      map_one' := by simp
      map_mul' := fun a b => by
        apply MulOpposite.unop_injective
        change SkewPoly.C (MulOpposite.op (a * b)) =
          SkewPoly.C (MulOpposite.op b) * SkewPoly.C (MulOpposite.op a)
        rw [← map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by
        apply MulOpposite.unop_injective
        change SkewPoly.C (MulOpposite.op (a + b)) =
          SkewPoly.C (MulOpposite.op a) + SkewPoly.C (MulOpposite.op b)
        rw [← map_add, MulOpposite.op_add] }
  let Ψ' : SkewPoly R e →+* (SkewPoly Rᵐᵒᵖ e.symm.op)ᵐᵒᵖ :=
    SkewPoly.lift (e := e) cToOp (MulOpposite.op SkewPoly.X) fun c => by
      apply MulOpposite.unop_injective
      change SkewPoly.X * SkewPoly.C (MulOpposite.op c) =
        SkewPoly.C (MulOpposite.op (e c)) * SkewPoly.X
      rw [X_mul_C]
      rfl
  let Ψ : (SkewPoly R e)ᵐᵒᵖ →+* SkewPoly Rᵐᵒᵖ e.symm.op :=
    (RingEquiv.opOp _).symm.toRingHom.comp Ψ'.op
  refine
    { __ := Φ
      invFun := Ψ
      left_inv := ?_
      right_inv := ?_ }
  · have hleft : Ψ.comp Φ = RingHom.id _ := by
      apply SkewPoly.ringHom_ext
      · intro c
        change MulOpposite.unop (Ψ' (MulOpposite.unop (Φ (SkewPoly.C c)))) = SkewPoly.C c
        rw [lift_C]
        change MulOpposite.unop (Ψ' (SkewPoly.C (MulOpposite.unop c))) = SkewPoly.C c
        rw [lift_C]
        simp [cToOp]
      · change MulOpposite.unop (Ψ' (MulOpposite.unop (Φ SkewPoly.X))) = SkewPoly.X
        rw [lift_X]
        change MulOpposite.unop (Ψ' SkewPoly.X) = SkewPoly.X
        rw [lift_X]
        simp
    intro p
    exact RingHom.congr_fun hleft p
  · have hcomp : ((RingEquiv.opOp _).symm.toRingHom.comp Φ.op).comp Ψ' = RingHom.id _ := by
      apply SkewPoly.ringHom_ext
      · intro c
        change MulOpposite.unop (Φ (MulOpposite.unop (Ψ' (SkewPoly.C c)))) = SkewPoly.C c
        rw [lift_C]
        change MulOpposite.unop (Φ (SkewPoly.C (MulOpposite.op c))) = SkewPoly.C c
        rw [lift_C]
        rfl
      · change MulOpposite.unop (Φ (MulOpposite.unop (Ψ' SkewPoly.X))) = SkewPoly.X
        rw [lift_X]
        change MulOpposite.unop (Φ SkewPoly.X) = SkewPoly.X
        rw [lift_X]
        rfl
    intro x
    have hx := RingHom.congr_fun hcomp (MulOpposite.unop x)
    exact MulOpposite.unop_injective (by simpa [Ψ] using hx)

theorem isNoetherian_op [IsNoetherian Rᵐᵒᵖ R] :
    IsNoetherian (SkewPoly R e)ᵐᵒᵖ (SkewPoly R e) := by
  have : IsNoetherianRing Rᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R).mp inferInstance
  have : IsNoetherianRing (SkewPoly Rᵐᵒᵖ e.symm.op) := SkewPoly.isNoetherianRing
  exact isNoetherian_op_of_antiEquiv (opEquiv (R := R) (e := e))

end SkewPoly

end SkewPolySection

section ArtinReesAndOre

instance ideal_pow_isTwoSided {C : Type*} [Ring C] (I : Ideal C) [I.IsTwoSided] (n : ℕ) :
    (I ^ n).IsTwoSided := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact ⟨fun _ _ => Submodule.mem_top⟩
  | succ n ih =>
    rw [Submodule.pow_succ]
    refine ⟨fun b ha => ?_⟩
    exact Submodule.mul_induction_on ha
      (fun x hx y hy => by rw [mul_assoc]; exact Ideal.mul_mem_mul hx (I.mul_mem_right b hy))
      (fun x y hx hy => by rw [add_mul]; exact Ideal.add_mem _ hx hy)

theorem ideal_pow_mul_pow_le {C : Type*} [Ring C] (I : Ideal C) [I.IsTwoSided] (m n : ℕ) :
    I ^ m * I ^ n ≤ I ^ (m + n) := by
  by_cases hn : n = 0
  · subst hn
    rw [Nat.add_zero, Submodule.pow_zero, Ideal.one_eq_top]
    exact Ideal.mul_le_left
  · rw [Submodule.pow_add _ hn]

theorem ideal_pow_succ_eq_mul_pow {C : Type*} [Ring C] (I : Ideal C) [I.IsTwoSided] (n : ℕ) :
    I ^ (n + 1) = I * I ^ n := by
  by_cases hn : n = 0
  · subst hn
    rw [Submodule.pow_one, Submodule.pow_zero, Ideal.one_eq_top]
    exact le_antisymm (fun x hx => by simpa using Ideal.mul_mem_mul hx (Submodule.mem_top : (1 : C) ∈ ⊤))
      Ideal.mul_le_left
  · exact Submodule.pow_succ' I hn

theorem normal_span_isTwoSided {C : Type*} [Ring C] {k : ℕ} {q : Fin k → C}
    {σ : Fin k → (C ≃+* C)} (hnorm : ∀ i c, c * q i = q i * σ i c) :
    (Ideal.span (Set.range q)).IsTwoSided := by
  refine ⟨fun b ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    have hcomm : (σ i).symm b * q i = q i * b := by
      simpa using hnorm i ((σ i).symm b)
    rw [← hcomm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx =>
    change (r * x) * b ∈ Ideal.span (Set.range q)
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ r hx

def idealOp {C : Type*} [Ring C] (J : Ideal C) [J.IsTwoSided] : Ideal Cᵐᵒᵖ :=
  { carrier := { x : Cᵐᵒᵖ | MulOpposite.unop x ∈ J }
    zero_mem' := J.zero_mem
    , add_mem' := fun ha hb => J.add_mem ha hb
    smul_mem' := fun r x hx => by
      change MulOpposite.unop (r * x) ∈ J
      rw [MulOpposite.unop_mul]
      exact J.mul_mem_right (MulOpposite.unop r) hx }

@[simp]
theorem mem_idealOp {C : Type*} [Ring C] {J : Ideal C} [J.IsTwoSided] {x : Cᵐᵒᵖ} :
    x ∈ idealOp J ↔ MulOpposite.unop x ∈ J := Iff.rfl

instance idealOp_isTwoSided {C : Type*} [Ring C] (J : Ideal C) [J.IsTwoSided] :
    (idealOp J).IsTwoSided where
  mul_mem_of_left b ha := by
    change MulOpposite.unop (_ * b) ∈ J
    rw [MulOpposite.unop_mul]
    exact J.mul_mem_left (MulOpposite.unop b) ha

def ReesSubring {C : Type*} [Ring C] (I : Ideal C) [I.IsTwoSided] : Subring (Polynomial C) :=
  { carrier := { p : Polynomial C | ∀ n : ℕ, p.coeff n ∈ I ^ n }
    mul_mem' := fun {p q} hp hq n => by
      rw [Polynomial.coeff_mul]
      refine Ideal.sum_mem _ fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [← hx]
      exact ideal_pow_mul_pow_le I x.1 x.2 (Ideal.mul_mem_mul (hp x.1) (hq x.2))
    one_mem' := fun n => by
      cases n with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n => simp [Polynomial.coeff_one]
    , add_mem' := fun hp hq n => by
      rw [Polynomial.coeff_add]
      exact Ideal.add_mem _ (hp n) (hq n)
    zero_mem' := fun n => by simp
    neg_mem' := fun hp n => by
      rw [Polynomial.coeff_neg]
      exact Submodule.neg_mem _ (hp n) }

private def reesStage {C : Type*} [Ring C] {k : ℕ} (q : Fin k → C) (m : ℕ) :
    Subring (Polynomial C) :=
  Subring.closure (Set.range Polynomial.C ∪
    { p : Polynomial C | ∃ i : Fin k, (i : ℕ) < m ∧ p = Polynomial.C (q i) * Polynomial.X })

private theorem polynomial_mapEquiv_mem_reesStage {C : Type*} [Ring C] {k : ℕ} {q : Fin k → C}
    {σ : Fin k → (C ≃+* C)} (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (m : ℕ) (j : Fin k) (p : Polynomial C) (hp : p ∈ reesStage q m) :
    Polynomial.mapEquiv (σ j) p ∈ reesStage q m := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, hi, rfl⟩
    · apply Subring.subset_closure
      left
      exact ⟨σ j c, by simp⟩
    · rcases hunit i j with ⟨u, hu⟩
      have h1 : Polynomial.C (q i) * Polynomial.X ∈ reesStage q m :=
        Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩)
      have h2 : Polynomial.C (u : C) ∈ reesStage q m :=
        Subring.subset_closure (Or.inl ⟨(u : C), rfl⟩)
      have heq : Polynomial.mapEquiv (σ j) (Polynomial.C (q i) * Polynomial.X) =
          (Polynomial.C (q i) * Polynomial.X) * Polynomial.C (u : C) := by
        simp [hu, mul_assoc, Polynomial.commute_X (Polynomial.C (u : C)) |>.eq]
      rw [heq]
      exact Subring.mul_mem _ h1 h2
  | zero => simp
  | one => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | neg _ _ hx => rw [map_neg]; exact Subring.neg_mem _ hx
  | mul _ _ _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

private theorem polynomial_mapEquiv_symm_mem_reesStage {C : Type*} [Ring C] {k : ℕ} {q : Fin k → C}
    {σ : Fin k → (C ≃+* C)} (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (m : ℕ) (j : Fin k) (p : Polynomial C) (hp : p ∈ reesStage q m) :
    Polynomial.mapEquiv (σ j).symm p ∈ reesStage q m := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, hi, rfl⟩
    · apply Subring.subset_closure
      left
      exact ⟨(σ j).symm c, by simp⟩
    · rcases hunit i j with ⟨u, hu⟩
      have hsymm : (σ j).symm (q i) = q i * (σ j).symm (u⁻¹ : Cˣ) := by
        have h1 : q i = (σ j).symm (q i) * (σ j).symm (u : C) := by
          have := congr_arg (σ j).symm hu
          simpa using this
        calc
          (σ j).symm (q i) = (σ j).symm (q i) * ((σ j).symm (u : C) * (σ j).symm (u⁻¹ : Cˣ)) := by
            rw [← map_mul, Units.mul_inv, map_one, mul_one]
          _ = ((σ j).symm (q i) * (σ j).symm (u : C)) * (σ j).symm (u⁻¹ : Cˣ) := by rw [mul_assoc]
          _ = q i * (σ j).symm (u⁻¹ : Cˣ) := by rw [← h1]
      have h1 : Polynomial.C (q i) * Polynomial.X ∈ reesStage q m :=
        Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩)
      have h2 : Polynomial.C ((σ j).symm (u⁻¹ : Cˣ)) ∈ reesStage q m :=
        Subring.subset_closure (Or.inl ⟨(σ j).symm (u⁻¹ : Cˣ), rfl⟩)
      have heq : Polynomial.mapEquiv (σ j).symm (Polynomial.C (q i) * Polynomial.X) =
          (Polynomial.C (q i) * Polynomial.X) * Polynomial.C ((σ j).symm (u⁻¹ : Cˣ)) := by
        simp [hsymm, mul_assoc,
          Polynomial.commute_X (Polynomial.C ((σ j).symm (u⁻¹ : Cˣ))) |>.eq]
      rw [heq]
      exact Subring.mul_mem _ h1 h2
  | zero => simp
  | one => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | neg _ _ hx => rw [map_neg]; exact Subring.neg_mem _ hx
  | mul _ _ _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

private theorem reesStage_isNoetherianRing {C : Type*} [Ring C] [IsNoetherianRing C]
    {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (m : ℕ) (hm : m ≤ k) : IsNoetherianRing (reesStage q m) := by
  induction m with
  | zero =>
    let f : C →+* reesStage q 0 :=
      { toFun := fun c => ⟨Polynomial.C c, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp) }
    have hsurj : Function.Surjective f := by
      rintro ⟨p, hp⟩
      have hmem : p ∈ Set.range Polynomial.C := by
        induction hp using Subring.closure_induction with
        | mem x hx =>
          rcases hx with ⟨c, rfl⟩ | ⟨i, hi, _⟩
          · exact ⟨c, rfl⟩
          · exact (Nat.not_lt_zero _ hi).elim
        | zero => exact ⟨0, by simp⟩
        | one => exact ⟨1, by simp⟩
        | add _ _ _ _ hx hy =>
          rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
          exact ⟨a + b, by simp⟩
        | neg _ _ hx =>
          rcases hx with ⟨a, rfl⟩
          exact ⟨-a, by simp⟩
        | mul _ _ _ _ hx hy =>
          rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
          exact ⟨a * b, by simp⟩
      rcases hmem with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    exact isNoetherianRing_of_surjective f hsurj
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_le hm
    have : IsNoetherianRing (reesStage q m) := ih (Nat.le_of_lt hm')
    let idx : Fin k := ⟨m, hm'⟩
    let τ : reesStage q m ≃+* reesStage q m :=
      { toFun := fun p => ⟨Polynomial.mapEquiv (σ idx) p.1,
          polynomial_mapEquiv_mem_reesStage hunit m idx p.1 p.2⟩
        invFun := fun p => ⟨Polynomial.mapEquiv (σ idx).symm p.1,
          polynomial_mapEquiv_symm_mem_reesStage hunit m idx p.1 p.2⟩
        left_inv := fun p => Subtype.ext (by
          ext n; simp)
        right_inv := fun p => Subtype.ext (by
          ext n; simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp) }
    have hsub : reesStage q m ≤ reesStage q (m + 1) := by
      apply Subring.closure_mono
      intro x hx
      rcases hx with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩
    let incl : reesStage q m →+* reesStage q (m + 1) := Subring.inclusion hsub
    let xgen : reesStage q (m + 1) :=
      ⟨Polynomial.C (q idx) * Polynomial.X,
        Subring.subset_closure (Or.inr ⟨idx, Nat.lt_succ_self m, rfl⟩)⟩
    have hcomm : ∀ p : reesStage q m, incl p * xgen = xgen * incl (τ p) := by
      intro p
      apply Subtype.ext
      change p.1 * (Polynomial.C (q idx) * Polynomial.X) =
        (Polynomial.C (q idx) * Polynomial.X) * Polynomial.mapEquiv (σ idx) p.1
      have hpq : p.1 * Polynomial.C (q idx) =
          Polynomial.C (q idx) * Polynomial.mapEquiv (σ idx) p.1 := by
        ext n
        simp [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, hnorm idx]
      calc
        p.1 * (Polynomial.C (q idx) * Polynomial.X)
            = (p.1 * Polynomial.C (q idx)) * Polynomial.X := by rw [mul_assoc]
        _ = (Polynomial.C (q idx) * Polynomial.mapEquiv (σ idx) p.1) * Polynomial.X := by rw [hpq]
        _ = Polynomial.C (q idx) * (Polynomial.mapEquiv (σ idx) p.1 * Polynomial.X) := by
            rw [mul_assoc]
        _ = Polynomial.C (q idx) * (Polynomial.X * Polynomial.mapEquiv (σ idx) p.1) := by
            rw [Polynomial.commute_X (Polynomial.mapEquiv (σ idx) p.1) |>.eq]
        _ = (Polynomial.C (q idx) * Polynomial.X) * Polynomial.mapEquiv (σ idx) p.1 := by
            rw [mul_assoc]
    let Φ : SkewPoly (reesStage q m) τ →+* reesStage q (m + 1) :=
      SkewPoly.lift incl xgen hcomm
    have hsurj : Function.Surjective Φ := by
      rintro ⟨p, hp⟩
      have hrange : p ∈ (Φ.range.map (reesStage q (m + 1)).subtype) := by
        induction hp using Subring.closure_induction with
        | mem x hx =>
          rcases hx with ⟨c, rfl⟩ | ⟨i, hi, rfl⟩
          · refine ⟨⟨Polynomial.C c, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩, ?_, rfl⟩
            exact ⟨SkewPoly.C ⟨Polynomial.C c, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩,
              Subtype.ext (by simp [Φ, incl])⟩
          · by_cases him : (i : ℕ) < m
            · refine ⟨⟨Polynomial.C (q i) * Polynomial.X,
                Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩)⟩, ?_, rfl⟩
              exact ⟨SkewPoly.C ⟨Polynomial.C (q i) * Polynomial.X,
                Subring.subset_closure (Or.inr ⟨i, him, rfl⟩)⟩, Subtype.ext (by simp [Φ, incl])⟩
            · have hi_eq : i = idx := Fin.ext (by change (i : ℕ) = m; omega)
              subst hi_eq
              refine ⟨xgen, ⟨SkewPoly.X, by simp [Φ]⟩, rfl⟩
        | zero => exact Subring.zero_mem _
        | one => exact Subring.one_mem _
        | add _ _ _ _ hx hy => exact Subring.add_mem _ hx hy
        | neg _ _ hx => exact Subring.neg_mem _ hx
        | mul _ _ _ _ hx hy => exact Subring.mul_mem _ hx hy
      rcases hrange with ⟨y, ⟨z, hz⟩, hy⟩
      refine ⟨z, Subtype.ext ?_⟩
      simpa [hz] using hy
    have : IsNoetherianRing (SkewPoly (reesStage q m) τ) := SkewPoly.isNoetherianRing
    exact isNoetherianRing_of_surjective Φ hsurj

private theorem reesStage_eq_reesSubring {C : Type*} [Ring C] {k : ℕ} {q : Fin k → C}
    {σ : Fin k → (C ≃+* C)} (hnorm : ∀ i c, c * q i = q i * σ i c) :
    haveI : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
    reesStage q k = ReesSubring (Ideal.span (Set.range q)) := by
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  let I : Ideal C := Ideal.span (Set.range q)
  apply le_antisymm
  · rw [reesStage, Subring.closure_le]
    intro p hp
    rcases hp with ⟨c, rfl⟩ | ⟨i, _, rfl⟩
    · intro n
      cases n with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n => simp
    · intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [Polynomial.coeff_mul_X]
        cases n with
        | zero =>
          rw [Submodule.pow_one, Polynomial.coeff_C_zero]
          exact Ideal.subset_span ⟨i, rfl⟩
        | succ n =>
          simp
  · intro p hp
    have hmono : ∀ (n : ℕ) (a : C), a ∈ I ^ n →
        Polynomial.C a * Polynomial.X ^ n ∈ reesStage q k := by
      intro n
      induction n with
      | zero =>
        intro a _
        rw [pow_zero, mul_one]
        exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
      | succ n ih =>
        intro a ha
        rw [Submodule.pow_succ] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro b hb c hc
          have h1 : Polynomial.C b * Polynomial.X ^ n ∈ reesStage q k := ih b hb
          have h2 : Polynomial.C c * Polynomial.X ∈ reesStage q k := by
            induction hc using Submodule.span_induction with
            | mem x hx =>
              rcases hx with ⟨i, rfl⟩
              exact Subring.subset_closure (Or.inr ⟨i, i.2, rfl⟩)
            | zero => simp
            | add x y _ _ hx hy =>
              rw [map_add, add_mul]
              exact Subring.add_mem _ hx hy
            | smul r x _ hx =>
              change Polynomial.C (r * x) * Polynomial.X ∈ reesStage q k
              rw [map_mul, mul_assoc]
              exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨r, rfl⟩)) hx
          have heq : Polynomial.C (b * c) * Polynomial.X ^ (n + 1) =
              (Polynomial.C b * Polynomial.X ^ n) * (Polynomial.C c * Polynomial.X) := by
            rw [map_mul, pow_succ, mul_assoc (Polynomial.C b), ← mul_assoc (Polynomial.C c),
              ((Polynomial.commute_X (Polynomial.C c)).pow_left n).symm.eq,
              mul_assoc (Polynomial.X ^ n), ← mul_assoc (Polynomial.C b)]
          rw [heq]
          exact Subring.mul_mem _ h1 h2
        · intro x y hx hy
          rw [map_add, add_mul]
          exact Subring.add_mem _ hx hy
    rw [p.as_sum_support_C_mul_X_pow]
    exact Subring.sum_mem _ fun n _ => hmono n (p.coeff n) (hp n)

private structure PolyMod (C M : Type*) [Ring C] [AddCommGroup M] [Module C M] where
  toFinsupp : ℕ →₀ M

namespace PolyMod

variable {C M : Type*} [Ring C] [AddCommGroup M] [Module C M]

private def coeff (f : PolyMod C M) (n : ℕ) : M := f.toFinsupp n

private theorem ext_coeff {f g : PolyMod C M} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr 1; exact Finsupp.ext h

private instance : Zero (PolyMod C M) := ⟨⟨0⟩⟩
private instance : Add (PolyMod C M) := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩
private instance : Neg (PolyMod C M) := ⟨fun f => ⟨-f.toFinsupp⟩⟩
private instance : Sub (PolyMod C M) := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩

private instance : AddCommGroup (PolyMod C M) :=
  { zero_add := fun _ => ext_coeff fun _ => zero_add _
    , add_assoc := fun _ _ _ => ext_coeff fun _ => add_assoc _ _ _
    , add_zero := fun _ => ext_coeff fun _ => add_zero _
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun _ => ext_coeff fun _ => neg_add_cancel _
    , add_comm := fun _ _ => ext_coeff fun _ => add_comm _ _
    sub_eq_add_neg := fun _ _ => ext_coeff fun _ => sub_eq_add_neg _ _ }

@[simp] private theorem coeff_add (f g : PolyMod C M) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

private def single (n : ℕ) (x : M) : PolyMod C M := ⟨Finsupp.single n x⟩

private theorem coeff_single (n k : ℕ) (x : M) :
    (single (C := C) n x).coeff k = if n = k then x else 0 := by
  simp [single, coeff, Finsupp.single_apply]

private def coeffAddHom (n : ℕ) : PolyMod C M →+ M where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coeff_sum {ι : Type*} (s : Finset ι) (g : ι → PolyMod C M) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n :=
  map_sum (coeffAddHom (C := C) (M := M) n) g s

private def polySmul (p : Polynomial C) (f : PolyMod C M) : PolyMod C M :=
  ⟨∑ i ∈ p.support, f.toFinsupp.sum fun j x => Finsupp.single (i + j) (p.coeff i • x)⟩

private instance : SMul (Polynomial C) (PolyMod C M) := ⟨polySmul⟩

private theorem smul_def (p : Polynomial C) (f : PolyMod C M) :
    (p • f).toFinsupp =
      ∑ i ∈ p.support, f.toFinsupp.sum fun j x => Finsupp.single (i + j) (p.coeff i • x) := rfl

private theorem coeff_smul (p : Polynomial C) (f : PolyMod C M) (n : ℕ) :
    (p • f).coeff n =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff x.1 • f.coeff x.2 := by
  rw [coeff, smul_def]
  change Finsupp.applyAddHom n _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  have hinner : ∀ i : ℕ,
      (f.toFinsupp.sum fun j x => Finsupp.single (i + j) (p.coeff i • x)) n =
        if i ≤ n then p.coeff i • f.coeff (n - i) else 0 := by
    intro i
    rw [Finsupp.sum]
    change Finsupp.applyAddHom n _ = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hin : i ≤ n
    · simp only [hin, ↓reduceIte]
      rw [Finset.sum_eq_single (n - i)]
      · have hadd : i + (n - i) = n := Nat.add_sub_of_le hin
        simp [hadd, coeff]
      · intro j _ hj
        have hne : i + j ≠ n := by omega
        simp [hne]
      · intro hnot
        have h0 : f.toFinsupp (n - i) = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0]
    · simp only [hin, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i + j ≠ n := by omega
      simp [hne]
  simp_rw [hinner]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i • f.coeff j) n]
  trans ∑ i ∈ Finset.range (n + 1), if i ∈ p.support then p.coeff i • f.coeff (n - i) else 0
  · rw [← Finset.sum_filter, Finset.sum_ite_mem (Finset.range (n + 1)) p.support]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmem : i ∈ p.support
    · simp [hmem]
    · have hp0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hmem
      simp [hmem, hp0]

private theorem monomial_smul_single (i j : ℕ) (a : C) (x : M) :
    Polynomial.monomial i a • single (C := C) j x = single (i + j) (a • x) := by
  apply ext_coeff; intro n
  rw [coeff_smul, coeff_single]
  by_cases h : i + j = n
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (i, j)]
    · simp [coeff_single]
    · rintro ⟨a', b'⟩ hmem hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      by_cases ha' : a' = i
      · subst ha'
        have hb' : j ≠ b' := by intro hje; exact hne (Prod.ext rfl hje.symm)
        simp [coeff_single, hb']
      · simp [Polynomial.coeff_monomial, Ne.symm ha']
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    rintro ⟨a', b'⟩ hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    by_cases ha' : a' = i
    · subst ha'
      have hb' : j ≠ b' := by omega
      simp [coeff_single, hb']
    · simp [Polynomial.coeff_monomial, Ne.symm ha']

private instance : Module (Polynomial C) (PolyMod C M) :=
  { one_smul := fun f => ext_coeff fun n => by
      rw [coeff_smul, Finset.sum_eq_single (0, n)]
      · simp
      · rintro ⟨a, b⟩ hmem hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        have ha : a ≠ 0 := by intro ha0; subst ha0; exact hne (Prod.ext rfl (by omega))
        simp [Polynomial.coeff_one, ha]
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))).elim
    mul_smul := fun p q f => ext_coeff fun n => by
      rw [coeff_smul, coeff_smul]
      simp_rw [Polynomial.coeff_mul, coeff_smul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      let g : ℕ × ℕ × ℕ → M := fun t => p.coeff t.1 • (q.coeff t.2.1 • f.coeff t.2.2)
      have hlhs : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ y ∈ Finset.HasAntidiagonal.antidiagonal x.1, p.coeff y.1 • (q.coeff y.2 • f.coeff x.2)) =
          ∑ t ∈ (Finset.HasAntidiagonal.antidiagonal n).sigma
              (fun x => Finset.HasAntidiagonal.antidiagonal x.1),
            g (t.2.1, t.2.2, t.1.2) := by
        rw [Finset.sum_sigma]
      have hrhs : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ y ∈ Finset.HasAntidiagonal.antidiagonal x.2, p.coeff x.1 • (q.coeff y.1 • f.coeff y.2)) =
          ∑ t ∈ (Finset.HasAntidiagonal.antidiagonal n).sigma
              (fun x => Finset.HasAntidiagonal.antidiagonal x.2),
            g (t.1.1, t.2.1, t.2.2) := by
        rw [Finset.sum_sigma]
      rw [hlhs, hrhs]
      refine Finset.sum_bij
        (fun t _ => ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨a, c⟩, ⟨a₁, a₂⟩⟩ hmem
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hmem ⊢
        exact ⟨by omega, trivial⟩
      · rintro ⟨⟨a, c⟩, ⟨a₁, a₂⟩⟩ h₁ ⟨⟨b, d⟩, ⟨b₁, b₂⟩⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩
        have : a = b := by omega
        subst this
        rfl
      · rintro ⟨⟨a, b⟩, ⟨b₁, b₂⟩⟩ hmem
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        refine ⟨⟨(a + b₁, b₂), (a, b₁)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by omega, trivial⟩
        · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, true_and, and_true]
          omega
      · intro _ _; rfl
    smul_zero := fun p => ext_coeff fun n => by
      rw [coeff_smul]
      exact Finset.sum_eq_zero fun _ _ => by change p.coeff _ • (0 : M) = 0; rw [smul_zero]
    smul_add := fun p f g => ext_coeff fun n => by
      rw [coeff_smul, coeff_add, coeff_smul, coeff_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coeff_add, smul_add]
    , add_smul := fun p q f => ext_coeff fun n => by
      rw [coeff_smul, coeff_add, coeff_smul, coeff_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Polynomial.coeff_add, add_smul]
    zero_smul := fun f => ext_coeff fun n => by
      rw [coeff_smul]
      exact Finset.sum_eq_zero fun _ _ => by simp }

end PolyMod

theorem artinRees_left {C : Type*} [Ring C] [IsNoetherianRing C]
    {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (M : Type*) [AddCommGroup M] [Module C M] [Module.Finite C M]
    (N : Submodule C M) (n : ℕ) :
    ∃ m : ℕ, N ⊓ ((Ideal.span (Set.range q) ^ m) • (⊤ : Submodule C M)) ≤
      (Ideal.span (Set.range q) ^ n) • N := by
  classical
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  let I : Ideal C := Ideal.span (Set.range q)
  let R := ReesSubring I
  have hR_noeth : IsNoetherianRing R := by
    have hstage := reesStage_isNoetherianRing hnorm hunit k le_rfl
    have heq := reesStage_eq_reesSubring hnorm
    let eR : reesStage q k ≃+* R := RingEquiv.subringCongr heq
    exact isNoetherianRing_of_surjective eR.toRingHom eR.surjective
  let : Module R (PolyMod C M) := Module.compHom (PolyMod C M) R.subtype
  have hsmul_coeff : ∀ (r : R) (f : PolyMod C M) (p : ℕ),
      (r • f).coeff p =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal p, r.1.coeff x.1 • f.coeff x.2 :=
    fun r f p => PolyMod.coeff_smul r.1 f p
  let M_rees : Submodule R (PolyMod C M) :=
    { carrier := { f : PolyMod C M | ∀ p : ℕ, f.coeff p ∈ (I ^ p) • (⊤ : Submodule C M) }
      zero_mem' := fun _ => Submodule.zero_mem _
      , add_mem' := fun ha hb p => Submodule.add_mem _ (ha p) (hb p)
      smul_mem' := fun r f hf p => by
        rw [hsmul_coeff]
        refine Submodule.sum_mem _ fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hr : r.1.coeff x.1 ∈ I ^ x.1 := r.2 x.1
        have hfx : f.coeff x.2 ∈ (I ^ x.2) • (⊤ : Submodule C M) := hf x.2
        have hmem : r.1.coeff x.1 • f.coeff x.2 ∈ (I ^ x.1) • ((I ^ x.2) • (⊤ : Submodule C M)) :=
          Submodule.smul_mem_smul hr hfx
        rw [← Submodule.mul_smul] at hmem
        exact Submodule.smul_mono_left (hx ▸ ideal_pow_mul_pow_le I x.1 x.2) hmem }
  have hM_fg : M_rees.FG := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := C) (M := M)
    let G : Finset (PolyMod C M) := S.image (PolyMod.single (C := C) 0)
    refine ⟨G, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro f hf
      simp only [G, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hf
      rcases hf with ⟨x, _, rfl⟩
      intro p
      cases p with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
      | succ p => rw [PolyMod.coeff_single]; simp
    · intro f hf
      have hsingle : ∀ (p : ℕ) (y : M), y ∈ (I ^ p) • (⊤ : Submodule C M) →
          PolyMod.single (C := C) p y ∈ Submodule.span R (G : Set (PolyMod C M)) := by
        intro p y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro a ha m _
          have hm : m ∈ Submodule.span C (S : Set M) := by rw [hS]; exact Submodule.mem_top
          rw [Submodule.mem_span_finset] at hm
          rcases hm with ⟨c, _, hc_sum⟩
          rw [← hc_sum, Finset.smul_sum]
          have hsum_single : PolyMod.single (C := C) p (∑ x ∈ S, a • (c x • x)) =
              ∑ x ∈ S, PolyMod.single (C := C) p ((a * c x) • x) := by
            apply PolyMod.ext_coeff; intro j
            rw [PolyMod.coeff_sum, PolyMod.coeff_single]
            by_cases h : p = j
            · subst h
              simp only [↓reduceIte, PolyMod.coeff_single, mul_smul]
            · simp [PolyMod.coeff_single, h]
          rw [hsum_single]
          refine Submodule.sum_mem _ fun x hx => ?_
          have hac : a * c x ∈ I ^ p := (ideal_pow_isTwoSided I p).mul_mem_of_left (c x) ha
          have hmon_mem : Polynomial.monomial p (a * c x) ∈ R := by
            intro j
            rw [Polynomial.coeff_monomial]
            by_cases h : p = j
            · subst h; simp [hac]
            · simp [h]
          let r : R := ⟨Polynomial.monomial p (a * c x), hmon_mem⟩
          have heq : PolyMod.single (C := C) p ((a * c x) • x) =
              r • PolyMod.single (C := C) 0 x := by
            have hrsm : r • PolyMod.single (C := C) 0 x =
                Polynomial.monomial p (a * c x) • PolyMod.single (C := C) 0 x := rfl
            rw [hrsm, PolyMod.monomial_smul_single, Nat.add_zero]
          rw [heq]
          refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
        · intro x y hx hy
          have hadd : PolyMod.single (C := C) p (x + y) =
              PolyMod.single (C := C) p x + PolyMod.single (C := C) p y := by
            apply PolyMod.ext_coeff; intro j
            rw [PolyMod.coeff_add, PolyMod.coeff_single, PolyMod.coeff_single, PolyMod.coeff_single]
            by_cases h : p = j
            · subst h; simp
            · simp [h]
          rw [hadd]
          exact Submodule.add_mem _ hx hy
      have hf_eq : f = ∑ p ∈ f.toFinsupp.support, PolyMod.single (C := C) p (f.coeff p) := by
        apply PolyMod.ext_coeff; intro j
        rw [PolyMod.coeff_sum]
        simp_rw [PolyMod.coeff_single]
        rw [Finset.sum_ite_eq']
        by_cases hj : j ∈ f.toFinsupp.support
        · simp [hj]
        · have h0 : f.coeff j = 0 := Finsupp.notMem_support_iff.mp hj
          simp [hj, h0]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun p _ => hsingle p (f.coeff p) (hf p)
  have hM_noeth : IsNoetherian R M_rees := isNoetherian_of_fg_of_noetherian M_rees hM_fg
  let N_rees : Submodule R M_rees :=
    { carrier := { f : M_rees | ∀ p : ℕ, f.1.coeff p ∈ N }
      zero_mem' := fun _ => N.zero_mem
      , add_mem' := fun ha hb p => N.add_mem (ha p) (hb p)
      smul_mem' := fun r f hf p => by
        change (r • f.1).coeff p ∈ N
        rw [hsmul_coeff]
        exact Submodule.sum_mem _ fun x _ => N.smul_mem _ (hf x.2) }
  obtain ⟨F, hF⟩ := hM_noeth.noetherian N_rees
  let d : ℕ := F.sup fun g => g.1.toFinsupp.support.sup id
  refine ⟨d + n, fun y hy => ?_⟩
  rcases hy with ⟨hyN, hyI⟩
  have hsingle_M : PolyMod.single (C := C) (d + n) y ∈ M_rees := by
    intro p
    rw [PolyMod.coeff_single]
    by_cases h : d + n = p
    · subst h; simp only [↓reduceIte]; exact hyI
    · simp [h]
  have hsingle_N : (⟨PolyMod.single (C := C) (d + n) y, hsingle_M⟩ : M_rees) ∈ N_rees := by
    intro p
    change (PolyMod.single (C := C) (d + n) y).coeff p ∈ N
    rw [PolyMod.coeff_single]
    by_cases h : d + n = p
    · subst h; simp only [↓reduceIte]; exact hyN
    · simp [h]
  rw [← hF, Submodule.mem_span_finset] at hsingle_N
  rcases hsingle_N with ⟨c, _, hc_sum⟩
  have hcoeff : y = ∑ g ∈ F, ((c g • g.1 : PolyMod C M)).coeff (d + n) := by
    have h1 := congr_arg (fun z : M_rees => z.1.coeff (d + n)) hc_sum.symm
    have h2 : (PolyMod.single (C := C) (d + n) y).coeff (d + n) = y := by
      simp [PolyMod.coeff_single]
    rw [h2] at h1
    rw [h1]
    have hval : (∑ g ∈ F, c g • g).1 = ∑ g ∈ F, c g • g.1 := by
      change M_rees.subtype (∑ g ∈ F, c g • g) = _
      rw [map_sum]
      rfl
    rw [hval, PolyMod.coeff_sum]
  rw [hcoeff]
  refine Submodule.sum_mem _ fun g hg => ?_
  rw [hsmul_coeff]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hg0 : g.1.coeff x.2 = 0
  · rw [hg0, smul_zero]; exact Submodule.zero_mem _
  · have hx2_supp : x.2 ∈ g.1.toFinsupp.support := Finsupp.mem_support_iff.mpr hg0
    have hx2_le_g : x.2 ≤ g.1.toFinsupp.support.sup id := Finset.le_sup (f := id) hx2_supp
    have hg_le_d : g.1.toFinsupp.support.sup id ≤ d := Finset.le_sup (f := fun g : M_rees => g.1.toFinsupp.support.sup id) hg
    have hx1_ge : n ≤ x.1 := by omega
    have hrc : (c g).1.coeff x.1 ∈ I ^ n :=
      Ideal.pow_le_pow_right hx1_ge ((c g).2 x.1)
    have hgN : g.1.coeff x.2 ∈ N := by
      have hg_in : g ∈ N_rees := by rw [← hF]; exact Submodule.subset_span (Finset.mem_coe.mpr hg)
      exact hg_in x.2
    exact Submodule.smul_mem_smul hrc hgN

private theorem idealOp_span_normal {C : Type*} [Ring C] {k : ℕ} {q : Fin k → C}
    {σ : Fin k → (C ≃+* C)} (hnorm : ∀ i c, c * q i = q i * σ i c) :
    haveI : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
    idealOp (Ideal.span (Set.range q)) =
      Ideal.span (Set.range fun i => MulOpposite.op (q i)) := by
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  let q_op : Fin k → Cᵐᵒᵖ := fun i => MulOpposite.op (q i)
  let σ_op : Fin k → (Cᵐᵒᵖ ≃+* Cᵐᵒᵖ) := fun i => (σ i).symm.op
  have hnorm_op : ∀ i (c : Cᵐᵒᵖ), c * q_op i = q_op i * σ_op i c := by
    intro i c
    apply MulOpposite.unop_injective
    change q i * MulOpposite.unop c = (σ i).symm (MulOpposite.unop c) * q i
    simpa using (hnorm i ((σ i).symm (MulOpposite.unop c))).symm
  have h2_op : (Ideal.span (Set.range q_op)).IsTwoSided := normal_span_isTwoSided hnorm_op
  apply le_antisymm
  · intro x hx
    change MulOpposite.unop x ∈ Ideal.span (Set.range q) at hx
    have hmem : ∀ y : C, y ∈ Ideal.span (Set.range q) →
        MulOpposite.op y ∈ Ideal.span (Set.range q_op) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem a ha =>
        rcases ha with ⟨i, rfl⟩
        exact Ideal.subset_span ⟨i, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [MulOpposite.op_add]; exact Ideal.add_mem _ ha hb
      | smul r a _ ha =>
        change MulOpposite.op (r * a) ∈ Ideal.span (Set.range q_op)
        rw [MulOpposite.op_mul]
        exact h2_op.mul_mem_of_left (MulOpposite.op r) ha
    simpa using hmem (MulOpposite.unop x) hx
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩

theorem artinRees_right {C : Type*} [Ring C] [IsNoetherian Cᵐᵒᵖ C]
    {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (M : Type*) [AddCommGroup M] [Module Cᵐᵒᵖ M] [Module.Finite Cᵐᵒᵖ M]
    (N : Submodule Cᵐᵒᵖ M) (n : ℕ) :
    haveI : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
    ∃ m : ℕ, N ⊓ ((idealOp (Ideal.span (Set.range q)) ^ m) • (⊤ : Submodule Cᵐᵒᵖ M)) ≤
      (idealOp (Ideal.span (Set.range q)) ^ n) • N := by
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  have : IsNoetherianRing Cᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op C).mp inferInstance
  let q_op : Fin k → Cᵐᵒᵖ := fun i => MulOpposite.op (q i)
  let σ_op : Fin k → (Cᵐᵒᵖ ≃+* Cᵐᵒᵖ) := fun i => (σ i).symm.op
  have hnorm_op : ∀ i (c : Cᵐᵒᵖ), c * q_op i = q_op i * σ_op i c := by
    intro i c
    apply MulOpposite.unop_injective
    change q i * MulOpposite.unop c = (σ i).symm (MulOpposite.unop c) * q i
    simpa using (hnorm i ((σ i).symm (MulOpposite.unop c))).symm
  have hunit_op : ∀ i j, ∃ u : Cᵐᵒᵖˣ, σ_op j (q_op i) = q_op i * (u : Cᵐᵒᵖ) := by
    intro i j
    rcases hunit i j with ⟨u, hu⟩
    have hsymm : (σ j).symm (q i) = q i * (σ j).symm (u⁻¹ : Cˣ) := by
      have h1 : q i = (σ j).symm (q i) * (σ j).symm (u : C) := by
        have := congr_arg (σ j).symm hu
        simpa using this
      calc
        (σ j).symm (q i) = (σ j).symm (q i) * ((σ j).symm (u : C) * (σ j).symm (u⁻¹ : Cˣ)) := by
          rw [← map_mul, Units.mul_inv, map_one, mul_one]
        _ = ((σ j).symm (q i) * (σ j).symm (u : C)) * (σ j).symm (u⁻¹ : Cˣ) := by rw [mul_assoc]
        _ = q i * (σ j).symm (u⁻¹ : Cˣ) := by rw [← h1]
    let v : Cˣ := Units.map (σ j).symm.toMonoidHom u⁻¹
    let w : Cˣ := Units.map (σ i).symm.toMonoidHom v
    let w_op : Cᵐᵒᵖˣ :=
      { val := MulOpposite.op (w : C)
        inv := MulOpposite.op (w⁻¹ : Cˣ)
        val_inv := by rw [← MulOpposite.op_mul, Units.inv_mul]; rfl
        inv_val := by rw [← MulOpposite.op_mul, Units.mul_inv]; rfl }
    refine ⟨w_op, ?_⟩
    apply MulOpposite.unop_injective
    change (σ j).symm (q i) = (w : C) * q i
    rw [hsymm]
    have hw : (w : C) * q i = q i * (v : C) := by
      simpa [w] using hnorm i (w : C)
    exact hw.symm
  rw [idealOp_span_normal hnorm]
  exact artinRees_left hnorm_op hunit_op M N n

theorem adic_separated_left {C : Type*} [Ring C] [IsNoetherianRing C]
    {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (hJ : Ideal.span (Set.range q) ≤ Ring.jacobson C)
    (M : Type*) [AddCommGroup M] [Module C M] [Module.Finite C M] :
    (⨅ n : ℕ, (Ideal.span (Set.range q) ^ n) • (⊤ : Submodule C M)) = ⊥ := by
  let I : Ideal C := Ideal.span (Set.range q)
  let N : Submodule C M := ⨅ n : ℕ, (I ^ n) • (⊤ : Submodule C M)
  have hN_fg : N.FG := IsNoetherian.noetherian N
  obtain ⟨m, hm⟩ := artinRees_left hnorm hunit M N 1
  have hN_le : N ≤ (I ^ m) • (⊤ : Submodule C M) := iInf_le _ m
  have hle : N ≤ Ring.jacobson C • N := by
    calc
      N = N ⊓ ((I ^ m) • (⊤ : Submodule C M)) := (inf_eq_left.mpr hN_le).symm
      _ ≤ (I ^ 1) • N := hm
      _ = I • N := by rw [Submodule.pow_one]
      _ ≤ Ring.jacobson C • N := Submodule.smul_mono_left hJ
  exact hN_fg.eq_bot_of_le_jacobson_smul hle

private theorem left_ore_of_artinRees {C : Type*} [Ring C] [IsNoetherianRing C]
    {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (S : Submonoid C) (hS : ∀ a : C, a ∈ S ↔ a ∉ Ideal.span (Set.range q))
    (hunit_left : ∀ b ∈ S, ∃ c : C, 1 - c * b ∈ Ideal.span (Set.range q)) :
    ∀ (r : C) (s : S), ∃ (r' : C) (s' : S), (s' : C) * r = r' * (s : C) := by
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  let I : Ideal C := Ideal.span (Set.range q)
  intro r s
  let J : Ideal C := Ideal.span {(s : C)}
  let E := C ⧸ J
  have hE_fin : Module.Finite C E := Module.Finite.of_surjective J.mkQ J.mkQ_surjective
  have hIE : I • (⊤ : Submodule C E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := J.mkQ_surjective x
    obtain ⟨c, hc⟩ := hunit_left s s.2
    have hy : y = y * (1 - c * (s : C)) + (y * c) * (s : C) := by
      rw [mul_sub, mul_one, mul_assoc, sub_add_cancel]
    have hq_eq : J.mkQ y = J.mkQ (y * (1 - c * (s : C))) := by
      conv_lhs => rw [hy]
      rw [map_add]
      have hmem : (y * c) * (s : C) ∈ J := Ideal.mul_mem_left J (y * c) (Ideal.subset_span rfl)
      have hzero : J.mkQ ((y * c) * (s : C)) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hmem
      rw [hzero, add_zero]
    rw [hq_eq]
    have hsm : J.mkQ (y * (1 - c * (s : C))) = (y * (1 - c * (s : C))) • J.mkQ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsm]
    exact Submodule.smul_mem_smul (I.mul_mem_left y hc) Submodule.mem_top
  have hIpow : ∀ p : ℕ, (I ^ p) • (⊤ : Submodule C E) = ⊤ := by
    intro p
    induction p with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ p ih => rw [Submodule.pow_succ, Submodule.mul_smul, hIE, ih]
  let N : Submodule C E := Submodule.span C {J.mkQ r}
  obtain ⟨m, hm⟩ := artinRees_left hnorm hunit E N 1
  rw [hIpow m, inf_top_eq, Submodule.pow_one] at hm
  have hmem : J.mkQ r ∈ I • Submodule.span C {J.mkQ r} := hm (Submodule.subset_span rfl)
  obtain ⟨y, hyI, hy_eq⟩ := Submodule.mem_smul_span_singleton.mp hmem
  have hsub_mem : (1 - y) * r ∈ J := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change J.mkQ ((1 - y) * r) = 0
    rw [sub_mul, one_mul, map_sub]
    have : J.mkQ (y * r) = y • J.mkQ r := by rw [← map_smul]; rfl
    rw [this, hy_eq, sub_self]
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hsub_mem
  have hs'_mem : 1 - y ∈ S := by
    rw [hS]
    intro h1y
    have h1 : (1 : C) ∈ I := by
      have : (1 : C) = (1 - y) + y := by abel
      rw [this]
      exact I.add_mem h1y hyI
    exact (hS 1).mp S.one_mem h1
  exact ⟨r', ⟨1 - y, hs'_mem⟩, hr'.symm⟩

theorem ore_of_artinRees {C : Type*} [Ring C] [IsNoetherianRing C] [IsNoetherian Cᵐᵒᵖ C]
    [NoZeroDivisors C] {k : ℕ} {q : Fin k → C} {σ : Fin k → (C ≃+* C)}
    (hnorm : ∀ i c, c * q i = q i * σ i c)
    (hunit : ∀ i j, ∃ u : Cˣ, σ j (q i) = q i * (u : C))
    (S : Submonoid C) (hS : ∀ a : C, a ∈ S ↔ a ∉ Ideal.span (Set.range q))
    (hunit_mod : ∀ b ∈ S,
      (∃ c : C, 1 - c * b ∈ Ideal.span (Set.range q)) ∧
      (∃ c : C, 1 - b * c ∈ Ideal.span (Set.range q))) :
    (∀ (r : C) (s : S), ∃ (r' : C) (s' : S), (s' : C) * r = r' * (s : C)) ∧
    (∀ (r : C) (s : S), ∃ (r' : C) (s' : S), r * (s' : C) = (s : C) * r') := by
  refine ⟨left_ore_of_artinRees hnorm hunit S hS (fun b hb => (hunit_mod b hb).1), ?_⟩
  have h2 : (Ideal.span (Set.range q)).IsTwoSided := normal_span_isTwoSided hnorm
  have : IsNoetherianRing Cᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op C).mp inferInstance
  let q_op : Fin k → Cᵐᵒᵖ := fun i => MulOpposite.op (q i)
  let σ_op : Fin k → (Cᵐᵒᵖ ≃+* Cᵐᵒᵖ) := fun i => (σ i).symm.op
  have hnorm_op : ∀ i (c : Cᵐᵒᵖ), c * q_op i = q_op i * σ_op i c := by
    intro i c
    apply MulOpposite.unop_injective
    change q i * MulOpposite.unop c = (σ i).symm (MulOpposite.unop c) * q i
    simpa using (hnorm i ((σ i).symm (MulOpposite.unop c))).symm
  have hunit_op : ∀ i j, ∃ u : Cᵐᵒᵖˣ, σ_op j (q_op i) = q_op i * (u : Cᵐᵒᵖ) := by
    intro i j
    rcases hunit i j with ⟨u, hu⟩
    have hsymm : (σ j).symm (q i) = q i * (σ j).symm (u⁻¹ : Cˣ) := by
      have h1 : q i = (σ j).symm (q i) * (σ j).symm (u : C) := by
        have := congr_arg (σ j).symm hu
        simpa using this
      calc
        (σ j).symm (q i) = (σ j).symm (q i) * ((σ j).symm (u : C) * (σ j).symm (u⁻¹ : Cˣ)) := by
          rw [← map_mul, Units.mul_inv, map_one, mul_one]
        _ = ((σ j).symm (q i) * (σ j).symm (u : C)) * (σ j).symm (u⁻¹ : Cˣ) := by rw [mul_assoc]
        _ = q i * (σ j).symm (u⁻¹ : Cˣ) := by rw [← h1]
    let v : Cˣ := Units.map (σ j).symm.toMonoidHom u⁻¹
    let w : Cˣ := Units.map (σ i).symm.toMonoidHom v
    let w_op : Cᵐᵒᵖˣ :=
      { val := MulOpposite.op (w : C)
        inv := MulOpposite.op (w⁻¹ : Cˣ)
        val_inv := by rw [← MulOpposite.op_mul, Units.inv_mul]; rfl
        inv_val := by rw [← MulOpposite.op_mul, Units.mul_inv]; rfl }
    refine ⟨w_op, ?_⟩
    apply MulOpposite.unop_injective
    change (σ j).symm (q i) = (w : C) * q i
    rw [hsymm]
    have hw : (w : C) * q i = q i * (v : C) := by
      simpa [w] using hnorm i (w : C)
    exact hw.symm
  let S_op : Submonoid Cᵐᵒᵖ :=
    { carrier := { x : Cᵐᵒᵖ | MulOpposite.unop x ∈ S }
      mul_mem' := fun ha hb => S.mul_mem hb ha
      one_mem' := S.one_mem }
  have hS_op : ∀ a : Cᵐᵒᵖ, a ∈ S_op ↔ a ∉ Ideal.span (Set.range q_op) := by
    intro a
    rw [← idealOp_span_normal hnorm, mem_idealOp]
    exact hS (MulOpposite.unop a)
  have hunit_op_left : ∀ b ∈ S_op, ∃ c : Cᵐᵒᵖ, 1 - c * b ∈ Ideal.span (Set.range q_op) := by
    intro b hb
    obtain ⟨c, hc⟩ := (hunit_mod (MulOpposite.unop b) hb).2
    refine ⟨MulOpposite.op c, ?_⟩
    rw [← idealOp_span_normal hnorm, mem_idealOp]
    simpa [MulOpposite.unop_sub, MulOpposite.unop_mul] using hc
  intro r s
  obtain ⟨r', s', h⟩ := left_ore_of_artinRees hnorm_op hunit_op S_op hS_op hunit_op_left
    (MulOpposite.op r) ⟨MulOpposite.op (s : C), s.2⟩
  refine ⟨MulOpposite.unop r', ⟨MulOpposite.unop s'.1, s'.2⟩, ?_⟩
  have hun := congr_arg MulOpposite.unop h
  simpa [MulOpposite.unop_mul] using hun

end ArtinReesAndOre

section OreLocalizationProps

open OreLocalization

private theorem oreDiv_eq_zero_iff {A : Type*} [Ring A] [NoZeroDivisors A]
    {S : Submonoid A} [OreSet S] (hS0 : (0 : A) ∉ S) (r : A) (s : S) :
    r /ₒ s = 0 ↔ r = 0 := by
  constructor
  · intro h
    rw [OreLocalization.zero_def, oreDiv_eq_iff] at h
    rcases h with ⟨u, v, h1, h2⟩
    simp only [Submonoid.smul_def, smul_eq_mul, mul_zero, OneMemClass.coe_one, mul_one] at h1 h2
    have hu0 : (u : A) ≠ 0 := fun hu => hS0 (hu ▸ u.2)
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_mul] at h2
      exact hu0 h2
    exact (mul_eq_zero.mp h1.symm).resolve_left hv0
  · rintro rfl
    exact zero_oreDiv s

theorem ore_noZeroDivisors {A : Type*} [Ring A] [NoZeroDivisors A]
    {S : Submonoid A} [OreSet S] (hS0 : (0 : A) ∉ S) :
    NoZeroDivisors (OreLocalization S A) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    induction x using OreLocalization.ind with | _ r₁ s₁
    induction y using OreLocalization.ind with | _ r₂ s₂
    rw [oreDiv_mul_oreDiv, oreDiv_eq_zero_iff hS0] at hxy
    rcases mul_eq_zero.mp hxy with hnum | hr₂
    · left
      have heq := ore_eq r₁ s₂
      rw [hnum, zero_mul] at heq
      have hden0 : (oreDenom r₁ s₂ : A) ≠ 0 := fun h => hS0 (h ▸ (oreDenom r₁ s₂).2)
      have hr₁ : r₁ = 0 := (mul_eq_zero.mp heq).resolve_left hden0
      rw [hr₁, zero_oreDiv]
    · right
      rw [hr₂, zero_oreDiv]

theorem ore_right_frac {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (hRightOre : ∀ (r : A) (s : S), ∃ (r' : A) (s' : S), r * (s' : A) = (s : A) * r')
    (x : OreLocalization S A) :
    ∃ (a : A) (s : S), x * numeratorRingHom (s : A) = numeratorRingHom a := by
  induction x using OreLocalization.ind with | _ r t
  obtain ⟨a, s, hrs⟩ := hRightOre r t
  refine ⟨a, s, ?_⟩
  change (r /ₒ t) * ((s : A) /ₒ 1) = a /ₒ 1
  rw [mul_div_one, hrs]
  symm
  simpa [Submonoid.smul_def, smul_eq_mul] using OreLocalization.expand' a (1 : S) t

theorem ore_isNoetherianRing {A : Type*} [Ring A] [IsNoetherianRing A]
    (S : Submonoid A) [OreSet S] :
    IsNoetherianRing (OreLocalization S A) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let I : Ideal A := J.comap numeratorRingHom
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  refine ⟨F.image numeratorRingHom, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have haI : a ∈ I := by rw [← hF]; exact Ideal.subset_span ha
    exact haI
  · intro x hx
    induction x using OreLocalization.ind with | _ r s
    have hr_in : numeratorRingHom r ∈ J := by
      have hmul : ((s : A) /ₒ 1) * (r /ₒ s) = numeratorRingHom r := by
        change ((s : A) /ₒ 1) * (r /ₒ s) = r /ₒ 1
        exact OreLocalization.mul_cancel
      rw [← hmul]
      exact J.mul_mem_left _ hx
    have hrI : r ∈ Submodule.span A (F : Set A) := by rw [hF]; exact hr_in
    have hnum_span : ∀ y ∈ Submodule.span A (F : Set A),
        numeratorRingHom y ∈
          Ideal.span (↑(F.image (numeratorRingHom (S := S))) : Set (OreLocalization S A)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem a ha =>
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
      | smul c a _ ha =>
        change numeratorRingHom (c * a) ∈ _
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ ha
    have hfrac : r /ₒ s = ((1 : A) /ₒ s) * numeratorRingHom r := by
      change r /ₒ s = ((1 : A) /ₒ s) * (r /ₒ 1)
      rw [mul_div_one, one_mul]
    rw [hfrac]
    exact Ideal.mul_mem_left _ _ (hnum_span r hrI)

theorem ore_isNoetherian_op {A : Type*} [Ring A] [IsNoetherian Aᵐᵒᵖ A]
    {S : Submonoid A} [OreSet S]
    (hRightOre : ∀ (r : A) (s : S), ∃ (r' : A) (s' : S), r * (s' : A) = (s : A) * r') :
    IsNoetherian (OreLocalization S A)ᵐᵒᵖ (OreLocalization S A) := by
  classical
  constructor
  intro J
  let I : Submodule Aᵐᵒᵖ A :=
    { carrier := { a : A | numeratorRingHom a ∈ J }
      zero_mem' := by change numeratorRingHom 0 ∈ J; rw [map_zero]; exact J.zero_mem
      , add_mem' := fun ha hb => by
        change numeratorRingHom (_ + _) ∈ J; rw [map_add]; exact J.add_mem ha hb
      smul_mem' := fun r a ha => by
        change numeratorRingHom (a * MulOpposite.unop r) ∈ J
        rw [map_mul]
        exact J.smul_mem (MulOpposite.op (numeratorRingHom (MulOpposite.unop r))) ha }
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  refine ⟨F.image numeratorRingHom, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have haI : a ∈ I := by rw [← hF]; exact Submodule.subset_span ha
    exact haI
  · intro x hx
    obtain ⟨a, s, hxs⟩ := ore_right_frac hRightOre x
    have haI : a ∈ Submodule.span Aᵐᵒᵖ (F : Set A) := by
      rw [hF]
      change numeratorRingHom a ∈ J
      rw [← hxs]
      exact J.smul_mem (MulOpposite.op (numeratorRingHom (s : A))) hx
    have hnum_span : ∀ y ∈ Submodule.span Aᵐᵒᵖ (F : Set A),
        numeratorRingHom y ∈ Submodule.span (OreLocalization S A)ᵐᵒᵖ
          (↑(F.image (numeratorRingHom (S := S))) : Set (OreLocalization S A)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem b hb =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add b c _ _ hb hc => rw [map_add]; exact Submodule.add_mem _ hb hc
      | smul r b _ hb =>
        change numeratorRingHom (b * MulOpposite.unop r) ∈ _
        rw [map_mul]
        exact Submodule.smul_mem _ (MulOpposite.op (numeratorRingHom (MulOpposite.unop r))) hb
    have hinv : numeratorRingHom (s : A) * ((1 : A) /ₒ s) = 1 := by
      rw [OreLocalization.one_def]
      change ((s : A) /ₒ 1) * ((1 : A) /ₒ s) = 1 /ₒ 1
      exact OreLocalization.mul_cancel
    have hx_eq : x = MulOpposite.op ((1 : A) /ₒ s) • numeratorRingHom a := by
      change x = numeratorRingHom a * ((1 : A) /ₒ s)
      rw [← hxs, mul_assoc, hinv, mul_one]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (hnum_span a haI)

private def oreUnit {A : Type*} [Ring A] {S : Submonoid A} [OreSet S] (s : S) :
    (OreLocalization S A)ˣ where
  val := numeratorRingHom (s : A)
  inv := (1 : A) /ₒ s
  val_inv := by
    rw [OreLocalization.one_def]
    change ((s : A) /ₒ 1) * ((1 : A) /ₒ s) = 1 /ₒ 1
    exact OreLocalization.mul_cancel
  inv_val := by
    change ((1 : A) /ₒ s) * ((s : A) /ₒ 1) = 1
    rw [mul_div_one, one_mul, OreLocalization.div_eq_one]

private def oreUnitHom {A : Type*} [Ring A] {S : Submonoid A} [OreSet S] :
    S →* (OreLocalization S A)ˣ where
  toFun := oreUnit
  map_one' := Units.ext (by
    change numeratorRingHom (1 : A) = 1
    exact map_one numeratorRingHom)
  map_mul' s t := Units.ext (by
    change numeratorRingHom ((s : A) * (t : A)) = numeratorRingHom (s : A) * numeratorRingHom (t : A)
    exact map_mul (numeratorRingHom (S := S)) (s : A) (t : A))

private theorem ore_ringHom_eq_id {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (g : OreLocalization S A →+* OreLocalization S A)
    (hg : ∀ r : A, g (numeratorHom r) = numeratorRingHom r) : g = RingHom.id _ := by
  have h1 := OreLocalization.universalHom_unique (numeratorRingHom (S := S)) oreUnitHom
    (fun _ => rfl) g hg
  have h2 := OreLocalization.universalHom_unique (numeratorRingHom (S := S)) oreUnitHom
    (fun _ => rfl) (RingHom.id _) (fun _ => rfl)
  rw [h1, ← h2]

private def oreMapHom {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* A) (he : ∀ a, e a ∈ S ↔ a ∈ S) :
    OreLocalization S A →+* OreLocalization S A :=
  let fS : S →* (OreLocalization S A)ˣ :=
    { toFun := fun s => oreUnit ⟨e s, (he s).2 s.2⟩
      map_one' := Units.ext (by
        change numeratorRingHom (e 1) = 1
        rw [map_one, map_one])
      map_mul' := fun s t => Units.ext (by
        change numeratorRingHom (e (s * t)) = numeratorRingHom (e s) * numeratorRingHom (e t)
        rw [map_mul, map_mul]) }
  OreLocalization.universalHom (numeratorRingHom.comp e.toRingHom) fS (fun _ => rfl)

def ore_mapEquiv {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* A) (he : ∀ a, e a ∈ S ↔ a ∈ S) :
    OreLocalization S A ≃+* OreLocalization S A :=
  have he_symm : ∀ a, e.symm a ∈ S ↔ a ∈ S := fun a => by
    have := he (e.symm a)
    simpa using this.symm
  let Φ := oreMapHom e he
  let Ψ := oreMapHom e.symm he_symm
  have hΦ : ∀ a : A, Φ (numeratorHom a) = numeratorRingHom (e a) := fun a =>
    OreLocalization.universalHom_commutes _ _ (fun _ => rfl)
  have hΨ : ∀ a : A, Ψ (numeratorHom a) = numeratorRingHom (e.symm a) := fun a =>
    OreLocalization.universalHom_commutes _ _ (fun _ => rfl)
  have hleft : Ψ.comp Φ = RingHom.id _ := by
    apply ore_ringHom_eq_id
    intro r
    change Ψ (Φ (numeratorHom r)) = numeratorRingHom r
    rw [hΦ]
    change Ψ (numeratorHom (e r)) = numeratorRingHom r
    rw [hΨ, e.symm_apply_apply]
  have hright : Φ.comp Ψ = RingHom.id _ := by
    apply ore_ringHom_eq_id
    intro r
    change Φ (Ψ (numeratorHom r)) = numeratorRingHom r
    rw [hΨ]
    change Φ (numeratorHom (e.symm r)) = numeratorRingHom r
    rw [hΦ, e.apply_symm_apply]
  { __ := Φ
    invFun := Ψ
    left_inv := fun x => RingHom.congr_fun hleft x
    right_inv := fun x => RingHom.congr_fun hright x }

@[simp]
theorem ore_mapEquiv_num {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* A) (he : ∀ a, e a ∈ S ↔ a ∈ S) (a : A) :
    ore_mapEquiv e he (numeratorRingHom a) = numeratorRingHom (e a) :=
  OreLocalization.universalHom_commutes _ _ (fun _ => rfl)

private def oreAntiHom {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* Aᵐᵒᵖ) (he : ∀ a, MulOpposite.unop (e a) ∈ S ↔ a ∈ S) :
    OreLocalization S A →+* (OreLocalization S A)ᵐᵒᵖ :=
  let f : A →+* (OreLocalization S A)ᵐᵒᵖ := numeratorRingHom.op.comp e.toRingHom
  let fS : S →* (OreLocalization S A)ᵐᵒᵖˣ :=
    { toFun := fun s =>
        let s' : S := ⟨MulOpposite.unop (e s), (he s).2 s.2⟩
        { val := MulOpposite.op (oreUnit s' : OreLocalization S A)
          inv := MulOpposite.op ((oreUnit s')⁻¹ : (OreLocalization S A)ˣ)
          val_inv := by rw [← MulOpposite.op_mul, Units.inv_mul]; rfl
          inv_val := by rw [← MulOpposite.op_mul, Units.mul_inv]; rfl }
      map_one' := Units.ext (by
        change MulOpposite.op (numeratorRingHom (MulOpposite.unop (e 1))) = 1
        rw [map_one, MulOpposite.unop_one, map_one]; rfl)
      map_mul' := fun s t => Units.ext (by
        change MulOpposite.op (numeratorRingHom (MulOpposite.unop (e (s * t)))) =
          MulOpposite.op (numeratorRingHom (MulOpposite.unop (e s))) *
          MulOpposite.op (numeratorRingHom (MulOpposite.unop (e t)))
        rw [← MulOpposite.op_mul, ← map_mul, map_mul, MulOpposite.unop_mul]) }
  OreLocalization.universalHom f fS (fun _ => rfl)

def ore_mapAntiEquiv {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* Aᵐᵒᵖ) (he : ∀ a, MulOpposite.unop (e a) ∈ S ↔ a ∈ S) :
    OreLocalization S A ≃+* (OreLocalization S A)ᵐᵒᵖ :=
  let e_inv : A ≃+* Aᵐᵒᵖ := (RingEquiv.opOp A).trans e.symm.op
  have he_inv : ∀ a, MulOpposite.unop (e_inv a) ∈ S ↔ a ∈ S := fun a => by
    change e.symm (MulOpposite.op a) ∈ S ↔ a ∈ S
    have := he (e.symm (MulOpposite.op a))
    simpa using this.symm
  let Φ := oreAntiHom e he
  let Ψ' := oreAntiHom e_inv he_inv
  let Ψ : (OreLocalization S A)ᵐᵒᵖ →+* OreLocalization S A :=
    (RingEquiv.opOp _).symm.toRingHom.comp Ψ'.op
  have hΦ : ∀ a : A, Φ (numeratorHom a) =
      MulOpposite.op (numeratorRingHom (MulOpposite.unop (e a))) := fun a =>
    OreLocalization.universalHom_commutes _ _ (fun _ => rfl)
  have hΨ' : ∀ a : A, Ψ' (numeratorHom a) =
      MulOpposite.op (numeratorRingHom (e.symm (MulOpposite.op a))) := fun a =>
    OreLocalization.universalHom_commutes _ _ (fun _ => rfl)
  have hleft : Ψ.comp Φ = RingHom.id _ := by
    apply ore_ringHom_eq_id
    intro r
    change MulOpposite.unop (Ψ' (MulOpposite.unop (Φ (numeratorHom r)))) = numeratorRingHom r
    rw [hΦ]
    change MulOpposite.unop (Ψ' (numeratorHom (MulOpposite.unop (e r)))) = numeratorRingHom r
    rw [hΨ']
    simp
  have hcomp : ((RingEquiv.opOp _).symm.toRingHom.comp Φ.op).comp Ψ' = RingHom.id _ := by
    apply ore_ringHom_eq_id
    intro r
    change MulOpposite.unop (Φ (MulOpposite.unop (Ψ' (numeratorHom r)))) = numeratorRingHom r
    rw [hΨ']
    change MulOpposite.unop (Φ (numeratorHom (e.symm (MulOpposite.op r)))) = numeratorRingHom r
    rw [hΦ]
    simp
  { __ := Φ
    invFun := Ψ
    left_inv := fun x => RingHom.congr_fun hleft x
    right_inv := fun x => by
      have hx := RingHom.congr_fun hcomp (MulOpposite.unop x)
      exact MulOpposite.unop_injective (by simpa [Ψ] using hx) }

@[simp]
theorem ore_mapAntiEquiv_num {A : Type*} [Ring A] {S : Submonoid A} [OreSet S]
    (e : A ≃+* Aᵐᵒᵖ) (he : ∀ a, MulOpposite.unop (e a) ∈ S ↔ a ∈ S) (a : A) :
    ore_mapAntiEquiv e he (numeratorRingHom a) =
      MulOpposite.op (numeratorRingHom (MulOpposite.unop (e a))) :=
  OreLocalization.universalHom_commutes _ _ (fun _ => rfl)

end OreLocalizationProps

end

end JacobsonRefute.Alg
