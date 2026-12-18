import Mathlib

namespace U4ModesAux

noncomputable section

open scoped BigOperators

section BasicChars

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev V (p n : ℕ) := Fin n → ZMod p

def e (p : ℕ) [Fact p.Prime] (z : ZMod p) : ℂ :=
  ZMod.stdAddChar z

def dot (a x : V p n) : ZMod p :=
  ∑ i : Fin n, a i * x i

lemma p_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

lemma p_ne_zero_C : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma p_pow_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos p_pos n

lemma p_pow_ne_zero_C : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero n p_ne_zero_C

lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma card_V : Fintype.card (V p n) = p ^ n := by
  simp [V, ZMod.card]

lemma card_V_real : (Fintype.card (V p n) : ℝ) = (p : ℝ) ^ n := by
  exact_mod_cast card_V (p := p) (n := n)

lemma card_V_complex : (Fintype.card (V p n) : ℂ) = (p : ℂ) ^ n := by
  exact_mod_cast card_V (p := p) (n := n)

@[simp] lemma e_zero : e p 0 = 1 := AddChar.map_zero_eq_one _

lemma e_add (a b : ZMod p) : e p (a + b) = e p a * e p b :=
  AddChar.map_add_eq_mul _ a b

lemma e_neg (a : ZMod p) : e p (-a) = star (e p a) := by
  change (ZMod.toCircle (-a) : ℂ) = star (ZMod.toCircle a : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a)

lemma e_sub (a b : ZMod p) : e p (a - b) = e p a * star (e p b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

@[simp] lemma norm_e (a : ZMod p) : ‖e p a‖ = 1 := by
  change ‖(ZMod.toCircle a : ℂ)‖ = 1
  exact Circle.norm_coe _

lemma e_ne_one_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : e p a ≠ 1 := by
  intro h
  apply ha
  apply ZMod.injective_stdAddChar (N := p)
  simpa [e] using h

lemma sum_e_addHom {H : Type*} [AddCommGroup H] [Fintype H]
    {L : H →+ ZMod p} (hL : L ≠ 0) :
    ∑ x : H, e p (L x) = 0 := by
  have hex : ∃ x₀ : H, L x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL
    exact AddMonoidHom.ext fun x => hall x
  rcases hex with ⟨x₀, hx₀⟩
  set c : ℂ := e p (L x₀)
  have hc : c ≠ 1 := e_ne_one_of_ne_zero hx₀
  set S : ℂ := ∑ x : H, e p (L x)
  have hmul : c * S = S := by
    calc
      c * S = ∑ x : H, c * e p (L x) := by rw [Finset.mul_sum]
      _ = ∑ x : H, e p (L (x₀ + x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_add, e_add]
      _ = S := Fintype.sum_equiv (Equiv.addLeft x₀) _ _ (fun _ => rfl)
  have hsub : (c - 1) * S = 0 := by
    calc
      (c - 1) * S = c * S - S := by ring
      _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc)

lemma dot_add_right (a x y : V p n) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_neg_right (a x : V p n) : dot a (-x) = -dot a x := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_sub_right (a x y : V p n) : dot a (x - y) = dot a x - dot a y := by
  rw [sub_eq_add_neg, dot_add_right, dot_neg_right, ← sub_eq_add_neg]

lemma dot_comm (a x : V p n) : dot a x = dot x a := by
  simp only [dot, mul_comm]

lemma dot_add_left (a b x : V p n) : dot (a + b) x = dot a x + dot b x := by
  rw [dot_comm, dot_add_right, dot_comm a, dot_comm b]

lemma dot_sub_left (a b x : V p n) : dot (a - b) x = dot a x - dot b x := by
  rw [dot_comm, dot_sub_right, dot_comm a, dot_comm b]

lemma dot_neg_left (a x : V p n) : dot (-a) x = -dot a x := by
  rw [dot_comm, dot_neg_right, dot_comm]

lemma dot_smul_right (a x : V p n) (c : ZMod p) : dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_left (a x : V p n) (c : ZMod p) : dot (c • a) x = c * dot a x := by
  rw [dot_comm, dot_smul_right, dot_comm]

lemma dot_zero_left (x : V p n) : dot (0 : V p n) x = 0 := by simp [dot]

lemma dot_zero_right (a : V p n) : dot a (0 : V p n) = 0 := by simp [dot]

lemma sum_e_dot (ξ : V p n) :
    ∑ x : V p n, e p (dot ξ x) = if ξ = 0 then (p : ℂ) ^ n else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [dot]
  · simp only [hξ, ite_false]
    let L : V p n →+ ZMod p :=
      { toFun := fun x => dot ξ x
        map_zero' := dot_zero_right ξ
        map_add' := fun x y => dot_add_right ξ x y }
    have hL : L ≠ 0 := by
      intro h0
      apply hξ
      ext i
      have hi : L (Pi.single i 1) = 0 := by rw [h0]; rfl
      simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
      exact hi
    change ∑ x : V p n, e p (L x) = 0
    exact sum_e_addHom hL

lemma two_nsmul_eq_smul (p : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (x : M) :
    (2 : ℕ) • x = (2 : ZMod p) • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  norm_cast

lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma complex_re_ofReal_mul_sum {ι : Type*} (s : Finset ι) (r : ℝ) (f : ι → ℂ) :
    ((r : ℂ) * ∑ i ∈ s, f i).re = r * ∑ i ∈ s, (f i).re := by
  rw [Complex.re_ofReal_mul, Complex.re_sum]

end BasicChars

section AvgHelpers

variable {R : Type*} [Fintype R]

lemma card_R_pos [Nonempty R] : (0 : ℝ) < (Fintype.card R : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := R)

lemma card_R_ne_zero_C [Nonempty R] : (Fintype.card R : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero (α := R)

def avgRC (f : R → ℂ) : ℂ :=
  ((Fintype.card R : ℂ))⁻¹ * ∑ x : R, f x

def avgRR (f : R → ℝ) : ℝ :=
  ((Fintype.card R : ℝ))⁻¹ * ∑ x : R, f x

lemma avgRC_re (f : R → ℂ) : (avgRC f).re = avgRR (fun x => (f x).re) := by
  simp only [avgRC, avgRR]
  have hcast : ((Fintype.card R : ℂ))⁻¹ = (((Fintype.card R : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, complex_re_ofReal_mul_sum]

lemma avgRR_nonneg {f : R → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avgRR f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)

lemma avgRR_mono {f g : R → ℝ} (h : ∀ x, f x ≤ g x) : avgRR f ≤ avgRR g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma avgRR_const [Nonempty R] (c : ℝ) : avgRR (R := R) (fun _ => c) = c := by
  simp only [avgRR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt (card_R_pos (R := R))]

lemma avgRR_add (f g : R → ℝ) : avgRR (fun x => f x + g x) = avgRR f + avgRR g := by
  simp only [avgRR, Finset.sum_add_distrib, mul_add]

lemma avgRR_mul_left (c : ℝ) (f : R → ℝ) : avgRR (fun x => c * f x) = c * avgRR f := by
  simp only [avgRR, ← Finset.mul_sum]; ring

lemma norm_avgRC_le (f : R → ℂ) : ‖avgRC f‖ ≤ avgRR (fun x => ‖f x‖) := by
  simp only [avgRC, avgRR, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma sq_avgRR_le_avgRR_sq [Nonempty R] (f : R → ℝ) :
    (avgRR f) ^ 2 ≤ avgRR (fun x => (f x) ^ 2) := by
  have hM : (0 : ℝ) < (Fintype.card R : ℝ) := card_R_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset R)) (f := f)
  rw [Finset.card_univ] at hcs
  simp only [avgRR, mul_pow, inv_pow]
  have hM2 : (0 : ℝ) < (Fintype.card R : ℝ) ^ 2 := sq_pos_of_pos hM
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ hM2 hM]
  nlinarith

lemma avgRR_mul_sq_le [Nonempty R] (u v : R → ℝ) :
    (avgRR (fun x => u x * v x)) ^ 2 ≤ avgRR (fun x => (u x) ^ 2) * avgRR (fun x => (v x) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R) u v
  have hM : (0 : ℝ) < (Fintype.card R : ℝ) := card_R_pos
  simp only [avgRR]
  have hM2 : (0 : ℝ) < ((Fintype.card R : ℝ)⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hM)
  calc
    ((Fintype.card R : ℝ)⁻¹ * ∑ x : R, u x * v x) ^ 2
        = ((Fintype.card R : ℝ)⁻¹) ^ 2 * (∑ x : R, u x * v x) ^ 2 := by ring
    _ ≤ ((Fintype.card R : ℝ)⁻¹) ^ 2 * ((∑ x : R, (u x) ^ 2) * (∑ x : R, (v x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (le_of_lt hM2)
    _ = ((Fintype.card R : ℝ)⁻¹ * ∑ x : R, (u x) ^ 2) *
        ((Fintype.card R : ℝ)⁻¹ * ∑ x : R, (v x) ^ 2) := by ring

lemma avgRR_equiv (eqv : R ≃ R) (f : R → ℝ) : avgRR (fun x => f (eqv x)) = avgRR f := by
  simp only [avgRR]
  congr 1
  exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)

lemma avgRC_equiv (eqv : R ≃ R) (f : R → ℂ) : avgRC (fun x => f (eqv x)) = avgRC f := by
  simp only [avgRC]
  congr 1
  exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)

end AvgHelpers

section EquivHelpers

variable {p : ℕ} [Fact p.Prime] {R : Type*} [AddCommGroup R] [Module (ZMod p) R]

lemma inv2_smul_add_self (hp5 : 5 ≤ p) (u : R) : (2 : ZMod p)⁻¹ • (u + u) = u := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h : u + u = (2 : ZMod p) • u := by rw [← two_nsmul_eq_smul p, two_nsmul]
  rw [h, smul_smul, inv_mul_cancel₀ h2, one_smul]

lemma two_nsmul_inv2_smul (hp5 : 5 ≤ p) (u : R) :
    (2 : ℕ) • ((2 : ZMod p)⁻¹ • u) = u := by
  rw [two_nsmul_eq_smul p, smul_smul, mul_inv_cancel₀ (two_ne_zero_zmod hp5), one_smul]

def equivTwoSub (m : R) (hp5 : 5 ≤ p) : R ≃ R where
  toFun := fun x => (2 : ℕ) • x - m
  invFun := fun y => (2 : ZMod p)⁻¹ • (y + m)
  left_inv := fun x => by
    dsimp only
    rw [sub_add_cancel, two_nsmul_eq_smul p, smul_smul,
      inv_mul_cancel₀ (two_ne_zero_zmod hp5), one_smul]
  right_inv := fun y => by
    dsimp only
    rw [two_nsmul_inv2_smul hp5, add_sub_cancel_right]

def equivReflect (m : R) : R ≃ R where
  toFun := fun x => (2 : ℕ) • m - x
  invFun := fun x => (2 : ℕ) • m - x
  left_inv := fun x => by dsimp only; exact sub_sub_cancel ((2 : ℕ) • m) x
  right_inv := fun x => by dsimp only; exact sub_sub_cancel ((2 : ℕ) • m) x

def equivSubTwo (m : R) (hp5 : 5 ≤ p) : R ≃ R where
  toFun := fun d => m - (2 : ℕ) • d
  invFun := fun x => (2 : ZMod p)⁻¹ • (m - x)
  left_inv := fun d => by
    dsimp only
    rw [sub_sub_cancel, two_nsmul_eq_smul p, smul_smul,
      inv_mul_cancel₀ (two_ne_zero_zmod hp5), one_smul]
  right_inv := fun x => by
    dsimp only
    rw [two_nsmul_inv2_smul hp5, sub_sub_cancel]

def equivMidpoint3 (hp5 : 5 ≤ p) : (R × R × R) ≃ (R × R × R) where
  toFun := fun q => (q.1 + q.2.1 - q.2.2, q.1 - q.2.1 + q.2.2, -q.1 + q.2.1 + q.2.2)
  invFun := fun q =>
    ((2 : ZMod p)⁻¹ • (q.1 + q.2.1),
     (2 : ZMod p)⁻¹ • (q.1 + q.2.2),
     (2 : ZMod p)⁻¹ • (q.2.1 + q.2.2))
  left_inv := fun q => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      have h : q.1 + q.2.1 - q.2.2 + (q.1 - q.2.1 + q.2.2) = q.1 + q.1 := by abel
      rw [h, inv2_smul_add_self hp5]
    · dsimp only
      have h : q.1 + q.2.1 - q.2.2 + (-q.1 + q.2.1 + q.2.2) = q.2.1 + q.2.1 := by abel
      rw [h, inv2_smul_add_self hp5]
    · dsimp only
      have h : q.1 - q.2.1 + q.2.2 + (-q.1 + q.2.1 + q.2.2) = q.2.2 + q.2.2 := by abel
      rw [h, inv2_smul_add_self hp5]
  right_inv := fun q => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [← smul_add, ← smul_sub]
      have h : q.1 + q.2.1 + (q.1 + q.2.2) - (q.2.1 + q.2.2) = q.1 + q.1 := by abel
      rw [h, inv2_smul_add_self hp5]
    · dsimp only
      rw [← smul_sub, ← smul_add]
      have h : q.1 + q.2.1 - (q.1 + q.2.2) + (q.2.1 + q.2.2) = q.2.1 + q.2.1 := by abel
      rw [h, inv2_smul_add_self hp5]
    · dsimp only
      rw [← smul_neg, ← smul_add, ← smul_add]
      have h : -(q.1 + q.2.1) + (q.1 + q.2.2) + (q.2.1 + q.2.2) = q.2.2 + q.2.2 := by abel
      rw [h, inv2_smul_add_self hp5]

def equivPairMid (a : R) (hp5 : 5 ≤ p) : (R × R) ≃ (R × R) where
  toFun := fun q => ((2 : ZMod p)⁻¹ • (a + q.1) + q.2, (2 : ZMod p)⁻¹ • (a + q.1) - q.2)
  invFun := fun q => (q.1 + q.2 - a, (2 : ZMod p)⁻¹ • (q.1 - q.2))
  left_inv := fun q => by
    refine Prod.ext ?_ ?_
    · dsimp only
      have h1 : (2 : ZMod p)⁻¹ • (a + q.1) + q.2 + ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) =
          (2 : ZMod p)⁻¹ • ((a + q.1) + (a + q.1)) := by
        calc
          (2 : ZMod p)⁻¹ • (a + q.1) + q.2 + ((2 : ZMod p)⁻¹ • (a + q.1) - q.2)
              = (2 : ZMod p)⁻¹ • (a + q.1) + (2 : ZMod p)⁻¹ • (a + q.1) := by abel
          _ = (2 : ZMod p)⁻¹ • ((a + q.1) + (a + q.1)) := (smul_add _ _ _).symm
      rw [h1, inv2_smul_add_self hp5]; abel
    · dsimp only
      have h2' : (2 : ZMod p)⁻¹ • (a + q.1) + q.2 - ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) =
          q.2 + q.2 := by abel
      rw [h2', inv2_smul_add_self hp5]
  right_inv := fun q => by
    refine Prod.ext ?_ ?_
    · dsimp only
      have h1 : a + (q.1 + q.2 - a) = q.1 + q.2 := by abel
      rw [h1, ← smul_add]
      have h2' : q.1 + q.2 + (q.1 - q.2) = q.1 + q.1 := by abel
      rw [h2', inv2_smul_add_self hp5]
    · dsimp only
      have h1 : a + (q.1 + q.2 - a) = q.1 + q.2 := by abel
      rw [h1, ← smul_sub]
      have h2' : q.1 + q.2 - (q.1 - q.2) = q.2 + q.2 := by abel
      rw [h2', inv2_smul_add_self hp5]

end EquivHelpers

section SymBilinTheory

variable {p : ℕ} [Fact p.Prime] {R : Type*} [AddCommGroup R] [Module (ZMod p) R]

structure SymBilin (p : ℕ) [Fact p.Prime] (R : Type*) [AddCommGroup R] [Module (ZMod p) R] where
  B : R → R → ZMod p
  map_add_left : ∀ x y z, B (x + y) z = B x z + B y z
  smul_left : ∀ c x y, B (c • x) y = c * B x y
  symm : ∀ x y, B x y = B y x
  nondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0

lemma SymBilin.add_right {S : SymBilin p R} (x y z : R) :
    S.B x (y + z) = S.B x y + S.B x z := by
  rw [S.symm, S.map_add_left, S.symm y x, S.symm z x]

lemma SymBilin.smul_right {S : SymBilin p R} (c : ZMod p) (x y : R) :
    S.B x (c • y) = c * S.B x y := by
  rw [S.symm, S.smul_left, S.symm y x]

lemma SymBilin.zero_left {S : SymBilin p R} (y : R) : S.B 0 y = 0 := by
  have h := S.smul_left 0 0 y; simpa using h

lemma SymBilin.zero_right {S : SymBilin p R} (x : R) : S.B x 0 = 0 := by
  rw [S.symm, S.zero_left]

lemma SymBilin.neg_left {S : SymBilin p R} (x y : R) : S.B (-x) y = -S.B x y := by
  have h := S.smul_left (-1) x y; simpa using h

lemma SymBilin.neg_right {S : SymBilin p R} (x y : R) : S.B x (-y) = -S.B x y := by
  rw [S.symm, S.neg_left, S.symm]

lemma SymBilin.sub_left {S : SymBilin p R} (x y z : R) : S.B (x - y) z = S.B x z - S.B y z := by
  rw [sub_eq_add_neg, S.map_add_left, S.neg_left, ← sub_eq_add_neg]

lemma SymBilin.sub_right {S : SymBilin p R} (x y z : R) : S.B x (y - z) = S.B x y - S.B x z := by
  rw [sub_eq_add_neg, S.add_right, S.neg_right, ← sub_eq_add_neg]

end SymBilinTheory

section AbstractTriangle

variable {p : ℕ} [Fact p.Prime] {R : Type*} [AddCommGroup R] [Module (ZMod p) R]
  [Fintype R] [DecidableEq R]

lemma sum_e_B (S : SymBilin p R) (ξ : R) :
    ∑ x : R, e p (S.B ξ x) = if ξ = 0 then (Fintype.card R : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [S.zero_left]
  · simp only [hξ, ite_false]
    let L : R →+ ZMod p :=
      { toFun := fun x => S.B ξ x
        map_zero' := S.zero_right ξ
        map_add' := fun x y => S.add_right ξ x y }
    have hL : L ≠ 0 := by
      intro h0
      obtain ⟨y, hy⟩ := S.nondeg ξ hξ
      have : L y = 0 := by rw [h0]; rfl
      exact hy this
    change ∑ x : R, e p (L x) = 0
    exact sum_e_addHom hL

def ghat (S : SymBilin p R) (G : R → ℂ) (α : R) : ℂ :=
  avgRC (fun x => G x * e p (-S.B α x))

def wignerB (S : SymBilin p R) (G : R → ℂ) (m ζ : R) : ℂ :=
  avgRC (fun x => G ((2 : ℕ) • m - x) * star (G x) * e p (2 * S.B ζ (x - m)))

lemma fourier_inv_R (S : SymBilin p R) (G : R → ℂ) (x : R) :
    ∑ α : R, ghat S G α * e p (S.B α x) = G x := by
  have : Nonempty R := ⟨x⟩
  have hM : (Fintype.card R : ℂ) ≠ 0 := card_R_ne_zero_C
  have hterm : ∀ α : R,
      ghat S G α * e p (S.B α x) =
        (Fintype.card R : ℂ)⁻¹ * ∑ y : R, G y * e p (S.B (x - y) α) := fun α => by
    simp only [ghat, avgRC]
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((Fintype.card R : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => ?_)
    have hB : S.B (x - y) α = -S.B α y + S.B α x := by
      rw [S.sub_left, S.symm x α, S.symm y α]; ring
    rw [mul_assoc, ← e_add, ← hB]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∑ y : R, ∑ α : R, G y * e p (S.B (x - y) α) = G x * (Fintype.card R : ℂ) := by
    have hcongr :
        ∑ y : R, ∑ α : R, G y * e p (S.B (x - y) α) =
          ∑ y : R, if y = x then G y * (Fintype.card R : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, sum_e_B S (x - y)]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        simp [hyx, hne]
    rw [hcongr, Finset.sum_ite_eq']; simp
  rw [hinner]
  field_simp [hM]

lemma parseval_R (S : SymBilin p R) (G : R → ℂ) :
    ∑ α : R, ‖ghat S G α‖ ^ 2 = avgRR (fun x => ‖G x‖ ^ 2) := by
  have : Nonempty R := ⟨0⟩
  have hM : (Fintype.card R : ℂ) ≠ 0 := card_R_ne_zero_C
  have hcomplex :
      ∑ α : R, ghat S G α * star (ghat S G α) = avgRC (fun x => G x * star (G x)) := by
    have hstarM : star ((Fintype.card R : ℂ)⁻¹) = (Fintype.card R : ℂ)⁻¹ := by simp
    have hterm : ∀ α : R,
        ghat S G α * star (ghat S G α) =
        ((Fintype.card R : ℂ)⁻¹ * (Fintype.card R : ℂ)⁻¹) *
          ∑ x : R, ∑ y : R, G x * star (G y) * e p (S.B (y - x) α) := fun α => by
      simp only [ghat, avgRC]
      rw [star_mul', hstarM, star_sum]
      have hin : ∑ y : R, star (G y * e p (-S.B α y)) =
          ∑ y : R, star (G y) * e p (S.B α y) :=
        Finset.sum_congr rfl fun y _ => by rw [star_mul', ← e_neg, neg_neg]
      rw [hin]
      have hprod :
          (∑ x : R, G x * e p (-S.B α x)) * (∑ y : R, star (G y) * e p (S.B α y)) =
            ∑ x : R, ∑ y : R, G x * star (G y) * e p (S.B (y - x) α) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hB : S.B (y - x) α = -S.B α x + S.B α y := by
          rw [S.sub_left, S.symm y α, S.symm x α]; ring
        rw [hB, e_add]; ring
      rw [← hprod]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap2 :
        ∑ x : R, ∑ α : R, ∑ y : R, G x * star (G y) * e p (S.B (y - x) α) =
        ∑ x : R, G x * star (G x) * (Fintype.card R : ℂ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      have hcongr :
          ∑ y : R, ∑ α : R, G x * star (G y) * e p (S.B (y - x) α) =
            ∑ y : R, if y = x then G x * star (G y) * (Fintype.card R : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, sum_e_B S (y - x)]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
          simp [hyx, hne]
      rw [hcongr, Finset.sum_ite_eq']; simp
    rw [hswap2, ← Finset.sum_mul, avgRC]
    field_simp [hM]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum, avgRC_re] at hre
  have hlhs : ∑ α : R, (ghat S G α * star (ghat S G α)).re = ∑ α : R, ‖ghat S G α‖ ^ 2 :=
    Finset.sum_congr rfl fun α _ => by rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
  have hrhs : avgRR (fun x => (G x * star (G x)).re) = avgRR (fun x => ‖G x‖ ^ 2) :=
    congrArg avgRR (funext fun x => by rw [mul_star_self_eq_norm_sq, Complex.ofReal_re])
  linarith

omit [DecidableEq R] in
lemma wignerB_zero_star (S : SymBilin p R) (G : R → ℂ) (m : R) :
    star (wignerB S G m 0) = wignerB S G m 0 := by
  simp only [wignerB, S.zero_left, mul_zero, e_zero, mul_one, avgRC]
  have hstarM : star ((Fintype.card R : ℂ)⁻¹) = (Fintype.card R : ℂ)⁻¹ := by simp
  rw [star_mul', hstarM, star_sum]
  refine congrArg ((Fintype.card R : ℂ)⁻¹ * ·) ?_
  have h1 : ∑ x : R, star (G ((2 : ℕ) • m - x) * star (G x)) =
      ∑ x : R, G x * star (G ((2 : ℕ) • m - x)) :=
    Finset.sum_congr rfl fun x _ => by rw [star_mul', star_star, mul_comm]
  rw [h1]
  exact (Fintype.sum_equiv (equivReflect m) _ _ fun x => by
    simp only [equivReflect, Equiv.coe_fn_mk, sub_sub_cancel]).symm

omit [DecidableEq R] in
lemma norm_wignerB_zero_le (S : SymBilin p R) (G : R → ℂ)
    (hG2 : avgRR (fun x => ‖G x‖ ^ 2) ≤ 1) (m : R) :
    ‖wignerB S G m 0‖ ≤ 1 := by
  have h1 : ‖wignerB S G m 0‖ ≤ avgRR (fun x => ‖G ((2 : ℕ) • m - x)‖ * ‖G x‖) := by
    calc
      ‖wignerB S G m 0‖ ≤ avgRR (fun x => ‖G ((2 : ℕ) • m - x) * star (G x) * e p (2 * S.B 0 (x - m))‖) :=
        norm_avgRC_le _
      _ = avgRR (fun x => ‖G ((2 : ℕ) • m - x)‖ * ‖G x‖) :=
        congrArg avgRR (funext fun x => by rw [norm_mul, norm_mul, norm_star, norm_e, mul_one])
  have h2 : avgRR (fun x => ‖G ((2 : ℕ) • m - x)‖ * ‖G x‖) ≤
      avgRR (fun x => (‖G ((2 : ℕ) • m - x)‖ ^ 2 + ‖G x‖ ^ 2) / 2) :=
    avgRR_mono fun x => by nlinarith [sq_nonneg (‖G ((2 : ℕ) • m - x)‖ - ‖G x‖)]
  have h3 : avgRR (fun x => (‖G ((2 : ℕ) • m - x)‖ ^ 2 + ‖G x‖ ^ 2) / 2) =
      avgRR (fun x => ‖G x‖ ^ 2) := by
    have hrew : (fun x : R => (‖G ((2 : ℕ) • m - x)‖ ^ 2 + ‖G x‖ ^ 2) / 2) =
        fun x => (1 / 2 : ℝ) * ‖G ((2 : ℕ) • m - x)‖ ^ 2 + (1 / 2 : ℝ) * ‖G x‖ ^ 2 :=
      funext fun x => by ring
    rw [hrew, avgRR_add, avgRR_mul_left, avgRR_mul_left]
    have href : avgRR (fun x : R => ‖G ((2 : ℕ) • m - x)‖ ^ 2) = avgRR (fun x => ‖G x‖ ^ 2) :=
      avgRR_equiv (equivReflect m) (fun x => ‖G x‖ ^ 2)
    rw [href]; ring
  linarith

lemma wignerB_zero_fourier (S : SymBilin p R) (G : R → ℂ) (m : R) :
    wignerB S G m 0 =
      ∑ α : R, ghat S G α * star (ghat S G (-α)) * e p (2 * S.B α m) := by
  have : Nonempty R := ⟨0⟩
  have hM : (Fintype.card R : ℂ) ≠ 0 := card_R_ne_zero_C
  simp only [wignerB, S.zero_left, mul_zero, e_zero, mul_one, avgRC]
  have hexp : ∀ x : R,
      G ((2 : ℕ) • m - x) * star (G x) =
        ∑ α : R, ∑ β : R, ghat S G α * star (ghat S G β) *
          e p (2 * S.B α m) * e p (-S.B (α + β) x) := fun x => by
    conv_lhs => rw [← fourier_inv_R S G ((2 : ℕ) • m - x), ← fourier_inv_R S G x]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [star_mul', ← e_neg]
    have hB : S.B α ((2 : ℕ) • m - x) + (-S.B β x) = 2 * S.B α m + (-S.B (α + β) x) := by
      rw [S.sub_right, two_nsmul_eq_smul p, S.smul_right, S.map_add_left]; ring
    calc
      ghat S G α * e p (S.B α ((2 : ℕ) • m - x)) * (star (ghat S G β) * e p (-S.B β x))
          = ghat S G α * star (ghat S G β) *
              (e p (S.B α ((2 : ℕ) • m - x)) * e p (-S.B β x)) := by ring
      _ = ghat S G α * star (ghat S G β) * e p (2 * S.B α m) * e p (-S.B (α + β) x) := by
          rw [← e_add, hB, e_add]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  have hcongr :
      ∑ β : R, ∑ x : R,
        ghat S G α * star (ghat S G β) * e p (2 * S.B α m) * e p (-S.B (α + β) x) =
      ∑ β : R, if β = -α then
        ghat S G α * star (ghat S G β) * e p (2 * S.B α m) * (Fintype.card R : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun β _ => ?_
    have hneg : ∀ x : R, -S.B (α + β) x = S.B (-(α + β)) x := fun x => (S.neg_left _ x).symm
    simp_rw [hneg]
    rw [← Finset.mul_sum, sum_e_B S (-(α + β))]
    by_cases hβα : β = -α
    · subst hβα; simp
    · have hne : -(α + β) ≠ 0 := by
        intro h0
        exact hβα (eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h0))
      simp only [hβα, hne, ite_false, mul_zero]
  rw [hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  field_simp [hM]

lemma sum_norm_wignerB_fourier_le (S : SymBilin p R) (G : R → ℂ)
    (hG2 : avgRR (fun x => ‖G x‖ ^ 2) ≤ 1) :
    ∑ α : R, ‖ghat S G α * star (ghat S G (-α))‖ ≤ 1 := by
  have h1 : ∑ α : R, ‖ghat S G α * star (ghat S G (-α))‖ ≤
      ∑ α : R, (‖ghat S G α‖ ^ 2 + ‖ghat S G (-α)‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun α _ => by
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖ghat S G α‖ - ‖ghat S G (-α)‖)]
  have h2 : ∑ α : R, (‖ghat S G α‖ ^ 2 + ‖ghat S G (-α)‖ ^ 2) / 2 =
      ∑ α : R, ‖ghat S G α‖ ^ 2 := by
    have hsplit : ∑ α : R, (‖ghat S G α‖ ^ 2 + ‖ghat S G (-α)‖ ^ 2) / 2 =
        (1 / 2 : ℝ) * ∑ α : R, ‖ghat S G α‖ ^ 2 + (1 / 2 : ℝ) * ∑ α : R, ‖ghat S G (-α)‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hneg : ∑ α : R, ‖ghat S G (-α)‖ ^ 2 = ∑ α : R, ‖ghat S G α‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg R) _ _ (fun _ => rfl)
    rw [hsplit, hneg]; ring
  rw [parseval_R S G] at h2
  linarith

omit [DecidableEq R] in
lemma avgRC_wignerB_zero (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ) :
    avgRC (fun m => wignerB S G m 0) = ((‖avgRC G‖ ^ 2 : ℝ) : ℂ) := by
  simp only [wignerB, S.zero_left, mul_zero, e_zero, mul_one, avgRC]
  have hsum : ∑ m : R, ∑ x : R, G ((2 : ℕ) • m - x) * star (G x) =
      (∑ y : R, G y) * star (∑ x : R, G x) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : R,
        ∑ m : R, G ((2 : ℕ) • m - x) * star (G x) = (∑ y : R, G y) * star (G x) := fun x => by
      rw [← Finset.sum_mul]
      exact congrArg (· * star (G x)) (Fintype.sum_equiv (equivTwoSub x hp5) _ _ (fun _ => rfl))
    simp_rw [hinner]
    rw [← Finset.mul_sum, star_sum]
  have hstarM : star ((Fintype.card R : ℂ)⁻¹) = (Fintype.card R : ℂ)⁻¹ := by simp
  calc
    (Fintype.card R : ℂ)⁻¹ * ∑ m : R, (Fintype.card R : ℂ)⁻¹ * ∑ x : R, G ((2 : ℕ) • m - x) * star (G x)
        = (Fintype.card R : ℂ)⁻¹ * ((Fintype.card R : ℂ)⁻¹ *
            ∑ m : R, ∑ x : R, G ((2 : ℕ) • m - x) * star (G x)) := by rw [← Finset.mul_sum]
    _ = ((Fintype.card R : ℂ)⁻¹ * ∑ y : R, G y) *
          star ((Fintype.card R : ℂ)⁻¹ * ∑ x : R, G x) := by rw [hsum, star_mul', hstarM]; ring
    _ = ((‖(Fintype.card R : ℂ)⁻¹ * ∑ y : R, G y‖ ^ 2 : ℝ) : ℂ) := mul_star_self_eq_norm_sq _

lemma triangle_S_bound (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ)
    (hG2 : avgRR (fun x => ‖G x‖ ^ 2) ≤ 1)
    (a m₂ : R) (b : ℝ) (hb : 0 ≤ b)
    (hsmall : ∀ η : R, ‖wignerB S G m₂ η‖ < b) :
    let w := fun m => wignerB S G m 0
    let s := (2 : ZMod p)⁻¹ • (a + m₂)
    ‖avgRC (fun d : R => w (s + d) * w (s - d) *
        G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)))‖ ≤ b := by
  intro w s
  let cw : R → ℂ := fun α => ghat S G α * star (ghat S G (-α))
  have hw_exp : ∀ m : R, w m = ∑ α : R, cw α * e p (2 * S.B α m) :=
    fun m => wignerB_zero_fourier S G m
  have hcw_sum : ∑ α : R, ‖cw α‖ ≤ 1 := sum_norm_wignerB_fourier_le S G hG2
  have hinner : ∀ α β : R,
      avgRC (fun d : R => G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)) *
        e p (2 * S.B (α - β) d)) =
      wignerB S G m₂ (-((2 : ZMod p)⁻¹ • (α - β))) := by
    intro α β
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
    have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    simp only [wignerB]
    have heqv := avgRC_equiv (equivSubTwo m₂ hp5)
      (fun x : R => G ((2 : ℕ) • m₂ - x) * star (G x) *
        e p (2 * S.B (-((2 : ZMod p)⁻¹ • (α - β))) (x - m₂)))
    rw [← heqv]
    refine congrArg avgRC (funext fun d => ?_)
    simp only [equivSubTwo, Equiv.coe_fn_mk]
    have h1 : (2 : ℕ) • m₂ - (m₂ - (2 : ℕ) • d) = m₂ + (2 : ℕ) • d := by
      rw [two_nsmul]; abel
    have h2' : m₂ - (2 : ℕ) • d - m₂ = -((2 : ℕ) • d) := by abel
    rw [h1, h2']
    congr 2
    rw [S.neg_left, S.neg_right, neg_neg, S.smul_left, two_nsmul_eq_smul p, S.smul_right]
    calc
      2 * S.B (α - β) d = 2 * (2 * (2 : ZMod p)⁻¹) * S.B (α - β) d := by rw [h2mul, mul_one]
      _ = 2 * ((2 : ZMod p)⁻¹ * (2 * S.B (α - β) d)) := by ring
  have hdecomp :
      avgRC (fun d : R => w (s + d) * w (s - d) *
          G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d))) =
        ∑ α : R, ∑ β : R, cw α * cw β * e p (2 * S.B (α + β) s) *
          wignerB S G m₂ (-((2 : ZMod p)⁻¹ • (α - β))) := by
    simp_rw [← hinner]
    simp only [avgRC]
    have hpt : ∀ d : R,
        w (s + d) * w (s - d) * G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)) =
          ∑ α : R, ∑ β : R, cw α * cw β * e p (2 * S.B (α + β) s) *
            (G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)) * e p (2 * S.B (α - β) d)) := by
      intro d
      rw [hw_exp (s + d), hw_exp (s - d), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hB : 2 * S.B α (s + d) + 2 * S.B β (s - d) =
          2 * S.B (α + β) s + 2 * S.B (α - β) d := by
        rw [S.add_right, S.sub_right, S.map_add_left, S.sub_left]; ring
      calc
        cw α * e p (2 * S.B α (s + d)) * (cw β * e p (2 * S.B β (s - d))) *
            G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d))
            = cw α * cw β * (e p (2 * S.B α (s + d)) * e p (2 * S.B β (s - d))) *
                (G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d))) := by ring
        _ = cw α * cw β * (e p (2 * S.B (α + β) s) * e p (2 * S.B (α - β) d)) *
                (G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d))) := by
            rw [← e_add, hB, e_add]
        _ = _ := by ring
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by rw [← Finset.mul_sum]; ring
  rw [hdecomp]
  calc
    ‖∑ α : R, ∑ β : R, cw α * cw β * e p (2 * S.B (α + β) s) *
        wignerB S G m₂ (-((2 : ZMod p)⁻¹ • (α - β)))‖
        ≤ ∑ α : R, ‖∑ β : R, cw α * cw β * e p (2 * S.B (α + β) s) *
            wignerB S G m₂ (-((2 : ZMod p)⁻¹ • (α - β)))‖ := norm_sum_le _ _
    _ ≤ ∑ α : R, ∑ β : R, ‖cw α * cw β * e p (2 * S.B (α + β) s) *
            wignerB S G m₂ (-((2 : ZMod p)⁻¹ • (α - β)))‖ :=
        Finset.sum_le_sum fun α _ => norm_sum_le _ _
    _ ≤ ∑ α : R, ∑ β : R, ‖cw α‖ * ‖cw β‖ * b := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_e, mul_one]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hsmall _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ α : R, ‖cw α‖) * (∑ β : R, ‖cw β‖) * b := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 1 * 1 * b := by
        have h0 : 0 ≤ ∑ α : R, ‖cw α‖ := Finset.sum_nonneg fun α _ => norm_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul hcw_sum hcw_sum h0 zero_le_one) hb
    _ = b := by ring

omit [DecidableEq R] in
lemma triangle_weighted_sq_ge (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ)
    (hG2 : avgRR (fun x => ‖G x‖ ^ 2) ≤ 1)
    (t : ℝ) (ht : 0 < t) (htG : t ≤ ‖avgRC G‖) :
    let w : R → ℂ := fun m => wignerB S G m 0
    let H : R → ℂ := fun a => avgRC (fun m => w m * G ((2 : ℕ) • m - a))
    t ^ 8 ≤ avgRR (fun a => ‖G a‖ * ‖H a‖ ^ 2) := by
  have : Nonempty R := ⟨0⟩
  intro w H
  have hG1_le : avgRR (fun x => ‖G x‖) ≤ 1 := by
    have hsq : (avgRR (fun x => ‖G x‖)) ^ 2 ≤ 1 :=
      le_trans (sq_avgRR_le_avgRR_sq (fun x => ‖G x‖)) hG2
    have h0 : 0 ≤ avgRR (fun x => ‖G x‖) := avgRR_nonneg fun x => norm_nonneg _
    nlinarith
  have hw_star : ∀ m, star (w m) = w m := fun m => wignerB_zero_star S G m
  have hw2_ge : t ^ 4 ≤ avgRR (fun m => ‖w m‖ ^ 2) := by
    have havg_w : ‖avgRC w‖ = ‖avgRC G‖ ^ 2 := by
      rw [show avgRC w = ((‖avgRC G‖ ^ 2 : ℝ) : ℂ) from avgRC_wignerB_zero hp5 S G,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : t ^ 2 ≤ ‖avgRC w‖ := by rw [havg_w]; exact pow_le_pow_left₀ (le_of_lt ht) htG 2
    have h2 : ‖avgRC w‖ ≤ avgRR (fun m => ‖w m‖) := norm_avgRC_le w
    have h3 : (avgRR (fun m => ‖w m‖)) ^ 2 ≤ avgRR (fun m => ‖w m‖ ^ 2) :=
      sq_avgRR_le_avgRR_sq (fun m => ‖w m‖)
    have h0 : 0 ≤ avgRR (fun m => ‖w m‖) := avgRR_nonneg fun m => norm_nonneg _
    nlinarith [sq_nonneg t]
  have hGH_eq : avgRC (fun a => star (G a) * H a) = ((avgRR (fun m => ‖w m‖ ^ 2) : ℝ) : ℂ) := by
    have hcomplex : avgRC (fun a => star (G a) * H a) = avgRC (fun m => w m * star (w m)) := by
      simp only [H, avgRC]
      congr 1
      have hL :
          ∑ a : R, star (G a) * ((Fintype.card R : ℂ)⁻¹ * ∑ m : R, w m * G ((2 : ℕ) • m - a)) =
          (Fintype.card R : ℂ)⁻¹ * ∑ a : R, ∑ m : R, w m * (G ((2 : ℕ) • m - a) * star (G a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_comm (star (G a)), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by ring
      have hR :
          ∑ m : R, w m * star (w m) =
          (Fintype.card R : ℂ)⁻¹ * ∑ m : R, ∑ a : R, w m * (G ((2 : ℕ) • m - a) * star (G a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hw_star m, ← Finset.mul_sum]
        simp only [w, wignerB, S.zero_left, mul_zero, e_zero, mul_one, avgRC]
        ring
      rw [hL, hR, Finset.sum_comm]
    rw [hcomplex]
    simp only [avgRC, avgRR]
    have hsum : ∑ m : R, w m * star (w m) = ((∑ m : R, ‖w m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ => mul_star_self_eq_norm_sq (w m)
    rw [hsum]; push_cast; rfl
  have ht4_le : t ^ 4 ≤ avgRR (fun a => ‖G a‖ * ‖H a‖) := by
    have hre := congrArg Complex.re hGH_eq
    rw [avgRC_re, Complex.ofReal_re] at hre
    calc
      t ^ 4 ≤ avgRR (fun m => ‖w m‖ ^ 2) := hw2_ge
      _ = avgRR (fun a => (star (G a) * H a).re) := hre.symm
      _ ≤ avgRR (fun a => ‖G a‖ * ‖H a‖) :=
        avgRR_mono fun a => by
          calc
            (star (G a) * H a).re ≤ ‖star (G a) * H a‖ := Complex.re_le_norm _
            _ = ‖G a‖ * ‖H a‖ := by rw [norm_mul, norm_star]
  have hcs := avgRR_mul_sq_le (fun a => Real.sqrt ‖G a‖) (fun a => Real.sqrt ‖G a‖ * ‖H a‖)
  have hlhs : avgRR (fun a => Real.sqrt ‖G a‖ * (Real.sqrt ‖G a‖ * ‖H a‖)) =
      avgRR (fun a => ‖G a‖ * ‖H a‖) :=
    congrArg avgRR (funext fun a => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)])
  have hrhs1 : avgRR (fun a => (Real.sqrt ‖G a‖) ^ 2) = avgRR (fun a => ‖G a‖) :=
    congrArg avgRR (funext fun a => Real.sq_sqrt (norm_nonneg _))
  have hrhs2 : avgRR (fun a => (Real.sqrt ‖G a‖ * ‖H a‖) ^ 2) =
      avgRR (fun a => ‖G a‖ * ‖H a‖ ^ 2) :=
    congrArg avgRR (funext fun a => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq_t : t ^ 8 ≤ (avgRR (fun a => ‖G a‖ * ‖H a‖)) ^ 2 := by
    calc
      t ^ 8 = (t ^ 4) ^ 2 := by ring
      _ ≤ (avgRR (fun a => ‖G a‖ * ‖H a‖)) ^ 2 := pow_le_pow_left₀ (by positivity) ht4_le 2
  have h0' : 0 ≤ avgRR (fun a => ‖G a‖ * ‖H a‖ ^ 2) :=
    avgRR_nonneg fun a => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  nlinarith

omit [DecidableEq R] in
lemma triangle_H_sq_expand (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ) (a : R) :
    let w : R → ℂ := fun m => wignerB S G m 0
    let H : R → ℂ := fun a => avgRC (fun m => w m * G ((2 : ℕ) • m - a))
    let Sa : R → ℂ := fun m₂ =>
      let s := (2 : ZMod p)⁻¹ • (a + m₂)
      avgRC (fun d : R => w (s + d) * w (s - d) *
        G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)))
    ((‖H a‖ ^ 2 : ℝ) : ℂ) = avgRC Sa := by
  intro w H Sa
  have hw_star : ∀ m, star (w m) = w m := fun m => wignerB_zero_star S G m
  rw [← mul_star_self_eq_norm_sq]
  simp only [H, Sa, avgRC]
  have hstarM : star ((Fintype.card R : ℂ)⁻¹) = (Fintype.card R : ℂ)⁻¹ := by simp
  rw [star_mul', hstarM, star_sum]
  have hL :
      ((Fintype.card R : ℂ)⁻¹ * ∑ m₀ : R, w m₀ * G ((2 : ℕ) • m₀ - a)) *
        ((Fintype.card R : ℂ)⁻¹ * ∑ m₁ : R, star (w m₁ * G ((2 : ℕ) • m₁ - a))) =
      (Fintype.card R : ℂ)⁻¹ * ((Fintype.card R : ℂ)⁻¹ *
        ∑ q : R × R, w q.1 * w q.2 * G ((2 : ℕ) • q.1 - a) * star (G ((2 : ℕ) • q.2 - a))) := by
    rw [Fintype.sum_prod_type]
    have hprod :
        (∑ m₀ : R, w m₀ * G ((2 : ℕ) • m₀ - a)) *
          (∑ m₁ : R, star (w m₁ * G ((2 : ℕ) • m₁ - a))) =
        ∑ m₀ : R, ∑ m₁ : R,
          w m₀ * w m₁ * G ((2 : ℕ) • m₀ - a) * star (G ((2 : ℕ) • m₁ - a)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => by rw [star_mul', hw_star m₁]; ring
    rw [← hprod]; ring
  have hR :
      (Fintype.card R : ℂ)⁻¹ * ∑ m₂ : R, (Fintype.card R : ℂ)⁻¹ *
        ∑ d : R, w ((2 : ZMod p)⁻¹ • (a + m₂) + d) * w ((2 : ZMod p)⁻¹ • (a + m₂) - d) *
          G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)) =
      (Fintype.card R : ℂ)⁻¹ * ((Fintype.card R : ℂ)⁻¹ *
        ∑ q : R × R, w ((2 : ZMod p)⁻¹ • (a + q.1) + q.2) * w ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) *
          G (q.1 + (2 : ℕ) • q.2) * star (G (q.1 - (2 : ℕ) • q.2))) := by
    rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [hL, hR]
  refine congrArg (fun s : ℂ => (Fintype.card R : ℂ)⁻¹ * ((Fintype.card R : ℂ)⁻¹ * s)) ?_
  exact (Fintype.sum_equiv (equivPairMid a hp5) _ _ fun q => by
    simp only [equivPairMid, Equiv.coe_fn_mk]
    have h2m : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1)) = a + q.1 := two_nsmul_inv2_smul hp5 _
    have h1 : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1) + q.2) - a = q.1 + (2 : ℕ) • q.2 := by
      rw [smul_add, h2m]; abel
    have h2' : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) - a = q.1 - (2 : ℕ) • q.2 := by
      rw [smul_sub, h2m]; abel
    rw [h1, h2']).symm

lemma triangle_trip_upper (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ)
    (Aset C2set : Finset R) :
    let w : R → ℂ := fun m => wignerB S G m 0
    let Sa : R → R → ℂ := fun a m₂ =>
      let s := (2 : ZMod p)⁻¹ • (a + m₂)
      avgRC (fun d : R => w (s + d) * w (s - d) *
        G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)))
    let tripProd : R × R × R → ℝ := fun q =>
      ‖G (q.1 + q.2.1 - q.2.2)‖ * ‖G (q.1 - q.2.1 + q.2.2)‖ * ‖G (-q.1 + q.2.1 + q.2.2)‖
    avgRR (fun a => if a ∈ Aset then
        ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) ≤
      ((Fintype.card R : ℝ) ^ 3)⁻¹ *
        ∑ q : R × R × R,
          if (q.1 + q.2.1 - q.2.2) ∈ Aset ∧ q.2.2 ∈ C2set then
            ‖w q.1‖ * ‖w q.2.1‖ * tripProd q else 0 := by
  have : Nonempty R := ⟨0⟩
  intro w Sa tripProd
  have hM_pos : (0 : ℝ) < (Fintype.card R : ℝ) := card_R_pos
  have hpt_a : ∀ a : R,
      (if a ∈ Aset then ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) ≤
      ((Fintype.card R : ℝ) ^ 2)⁻¹ * ∑ m₀ : R, ∑ m₁ : R,
        if a ∈ Aset ∧ (m₀ + m₁ - a) ∈ C2set then
          ‖G a‖ * (‖w m₀‖ * ‖w m₁‖ * ‖G ((2 : ℕ) • m₀ - a)‖ * ‖G ((2 : ℕ) • m₁ - a)‖) else 0 := by
    intro a
    have hinner_m2 : ∀ m₂ : R,
        (if m₂ ∈ C2set then (Sa a m₂).re else 0) ≤
        (Fintype.card R : ℝ)⁻¹ * ∑ d : R,
          if m₂ ∈ C2set then
            ‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + m₂) - d)‖ *
            ‖G (m₂ + (2 : ℕ) • d)‖ * ‖G (m₂ - (2 : ℕ) • d)‖ else 0 := fun m₂ => by
      by_cases hm : m₂ ∈ C2set
      · simp only [hm, ite_true]
        calc
          (Sa a m₂).re ≤ ‖Sa a m₂‖ := Complex.re_le_norm _
          _ ≤ avgRR (fun d : R => ‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d) *
                w ((2 : ZMod p)⁻¹ • (a + m₂) - d) *
                G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d))‖) := norm_avgRC_le _
          _ = (Fintype.card R : ℝ)⁻¹ * ∑ d : R,
                ‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + m₂) - d)‖ *
                ‖G (m₂ + (2 : ℕ) • d)‖ * ‖G (m₂ - (2 : ℕ) • d)‖ := by
              simp only [avgRR]
              exact congrArg ((Fintype.card R : ℝ)⁻¹ * ·)
                (Finset.sum_congr rfl fun d _ => by rw [norm_mul, norm_mul, norm_mul, norm_star])
      · simp [hm]
    have h1 :
        (if a ∈ Aset then ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) ≤
        ((Fintype.card R : ℝ) ^ 2)⁻¹ * ∑ q : R × R,
          if a ∈ Aset ∧ q.1 ∈ C2set then
            ‖G a‖ * (‖w ((2 : ZMod p)⁻¹ • (a + q.1) + q.2)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + q.1) - q.2)‖ *
              ‖G (q.1 + (2 : ℕ) • q.2)‖ * ‖G (q.1 - (2 : ℕ) • q.2)‖) else 0 := by
      by_cases ha : a ∈ Aset
      · simp only [ha, true_and, ite_true]
        have hmul := mul_le_mul_of_nonneg_left (avgRR_mono hinner_m2) (norm_nonneg (G a))
        have hrhs :
            ‖G a‖ * avgRR (fun m₂ => (Fintype.card R : ℝ)⁻¹ * ∑ d : R,
              if m₂ ∈ C2set then
                ‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + m₂) - d)‖ *
                ‖G (m₂ + (2 : ℕ) • d)‖ * ‖G (m₂ - (2 : ℕ) • d)‖ else 0) =
            ((Fintype.card R : ℝ) ^ 2)⁻¹ * ∑ q : R × R,
              if q.1 ∈ C2set then
                ‖G a‖ * (‖w ((2 : ZMod p)⁻¹ • (a + q.1) + q.2)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + q.1) - q.2)‖ *
                  ‖G (q.1 + (2 : ℕ) • q.2)‖ * ‖G (q.1 - (2 : ℕ) • q.2)‖) else 0 := by
          rw [Fintype.sum_prod_type]
          simp only [avgRR, ← Finset.mul_sum]
          have hdist :
              ‖G a‖ * ∑ m₂ : R, ∑ d : R,
                (if m₂ ∈ C2set then
                  ‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + m₂) - d)‖ *
                  ‖G (m₂ + (2 : ℕ) • d)‖ * ‖G (m₂ - (2 : ℕ) • d)‖ else 0) =
              ∑ m₂ : R, ∑ d : R,
                (if m₂ ∈ C2set then
                  ‖G a‖ * (‖w ((2 : ZMod p)⁻¹ • (a + m₂) + d)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + m₂) - d)‖ *
                  ‖G (m₂ + (2 : ℕ) • d)‖ * ‖G (m₂ - (2 : ℕ) • d)‖) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by by_cases hm : m₂ ∈ C2set <;> simp [hm]
          rw [← hdist]
          ring
        linarith
      · simp [ha]
    have h2 :
        ∑ q : R × R,
          (if a ∈ Aset ∧ q.1 ∈ C2set then
            ‖G a‖ * (‖w ((2 : ZMod p)⁻¹ • (a + q.1) + q.2)‖ * ‖w ((2 : ZMod p)⁻¹ • (a + q.1) - q.2)‖ *
              ‖G (q.1 + (2 : ℕ) • q.2)‖ * ‖G (q.1 - (2 : ℕ) • q.2)‖) else 0) =
        ∑ m₀ : R, ∑ m₁ : R,
          if a ∈ Aset ∧ (m₀ + m₁ - a) ∈ C2set then
            ‖G a‖ * (‖w m₀‖ * ‖w m₁‖ * ‖G ((2 : ℕ) • m₀ - a)‖ * ‖G ((2 : ℕ) • m₁ - a)‖) else 0 := by
      have hprodR :
          ∑ m₀ : R, ∑ m₁ : R,
            (if a ∈ Aset ∧ (m₀ + m₁ - a) ∈ C2set then
              ‖G a‖ * (‖w m₀‖ * ‖w m₁‖ * ‖G ((2 : ℕ) • m₀ - a)‖ * ‖G ((2 : ℕ) • m₁ - a)‖) else 0) =
          ∑ q : R × R,
            (if a ∈ Aset ∧ (q.1 + q.2 - a) ∈ C2set then
              ‖G a‖ * (‖w q.1‖ * ‖w q.2‖ * ‖G ((2 : ℕ) • q.1 - a)‖ * ‖G ((2 : ℕ) • q.2 - a)‖) else 0) :=
        (Fintype.sum_prod_type (fun q : R × R =>
          if a ∈ Aset ∧ (q.1 + q.2 - a) ∈ C2set then
            ‖G a‖ * (‖w q.1‖ * ‖w q.2‖ * ‖G ((2 : ℕ) • q.1 - a)‖ * ‖G ((2 : ℕ) • q.2 - a)‖) else 0)).symm
      rw [hprodR]
      exact Fintype.sum_equiv (equivPairMid a hp5) _ _ fun q => by
        simp only [equivPairMid, Equiv.coe_fn_mk]
        have h2m : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1)) = a + q.1 := two_nsmul_inv2_smul hp5 _
        have hs : ((2 : ZMod p)⁻¹ • (a + q.1) + q.2) + ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) - a = q.1 := by
          have hadd : ((2 : ZMod p)⁻¹ • (a + q.1) + q.2) + ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) =
              (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1)) := by rw [two_nsmul]; abel
          rw [hadd, h2m]; abel
        have h1' : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1) + q.2) - a = q.1 + (2 : ℕ) • q.2 := by
          rw [smul_add, h2m]; abel
        have h3' : (2 : ℕ) • ((2 : ZMod p)⁻¹ • (a + q.1) - q.2) - a = q.1 - (2 : ℕ) • q.2 := by
          rw [smul_sub, h2m]; abel
        simp only [hs, h1', h3']
    rw [h2] at h1
    exact h1
  have havg_a := avgRR_mono hpt_a
  have hrhs_eq :
      avgRR (fun a : R => ((Fintype.card R : ℝ) ^ 2)⁻¹ * ∑ m₀ : R, ∑ m₁ : R,
        if a ∈ Aset ∧ (m₀ + m₁ - a) ∈ C2set then
          ‖G a‖ * (‖w m₀‖ * ‖w m₁‖ * ‖G ((2 : ℕ) • m₀ - a)‖ * ‖G ((2 : ℕ) • m₁ - a)‖) else 0) =
      ((Fintype.card R : ℝ) ^ 3)⁻¹ *
        ∑ q : R × R × R,
          if (q.1 + q.2.1 - q.2.2) ∈ Aset ∧ q.2.2 ∈ C2set then
            ‖w q.1‖ * ‖w q.2.1‖ * tripProd q else 0 := by
    simp only [avgRR, ← Finset.mul_sum]
    have hinv : (Fintype.card R : ℝ)⁻¹ * ((Fintype.card R : ℝ) ^ 2)⁻¹ =
        ((Fintype.card R : ℝ) ^ 3)⁻¹ := by field_simp [ne_of_gt hM_pos]
    rw [← mul_assoc, hinv]
    refine congrArg (((Fintype.card R : ℝ) ^ 3)⁻¹ * ·) ?_
    let eqv3 : (R × R × R) ≃ (R × R × R) :=
      { toFun := fun q => (q.2.1, q.2.2, q.2.1 + q.2.2 - q.1)
        invFun := fun q => (q.1 + q.2.1 - q.2.2, q.1, q.2.1)
        left_inv := fun q => by dsimp only; exact Prod.ext (by abel) (Prod.ext rfl rfl)
        right_inv := fun q => by dsimp only; exact Prod.ext rfl (Prod.ext rfl (by abel)) }
    have hprodL :
        ∑ a : R, ∑ m₀ : R, ∑ m₁ : R,
          (if a ∈ Aset ∧ (m₀ + m₁ - a) ∈ C2set then
            ‖G a‖ * (‖w m₀‖ * ‖w m₁‖ * ‖G ((2 : ℕ) • m₀ - a)‖ * ‖G ((2 : ℕ) • m₁ - a)‖) else 0) =
        ∑ q : R × R × R,
          (if q.1 ∈ Aset ∧ (q.2.1 + q.2.2 - q.1) ∈ C2set then
            ‖G q.1‖ * (‖w q.2.1‖ * ‖w q.2.2‖ * ‖G ((2 : ℕ) • q.2.1 - q.1)‖ * ‖G ((2 : ℕ) • q.2.2 - q.1)‖)
          else 0) := by
      symm
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
    rw [hprodL]
    exact Fintype.sum_equiv eqv3 _ _ fun q => by
      simp only [eqv3, Equiv.coe_fn_mk, tripProd]
      have ha : q.2.1 + q.2.2 - (q.2.1 + q.2.2 - q.1) = q.1 := by abel
      have hb' : q.2.1 - q.2.2 + (q.2.1 + q.2.2 - q.1) = (2 : ℕ) • q.2.1 - q.1 := by
        rw [two_nsmul]; abel
      have hc' : -q.2.1 + q.2.2 + (q.2.1 + q.2.2 - q.1) = (2 : ℕ) • q.2.2 - q.1 := by
        rw [two_nsmul]; abel
      simp only [ha, hb', hc']
      by_cases hcond : q.1 ∈ Aset ∧ q.2.1 + q.2.2 - q.1 ∈ C2set
      · simp only [hcond.1, hcond.2, and_self, ite_true]; ring
      · simp only [hcond, ite_false]
  linarith

lemma abstract_triangle_theorem (hp5 : 5 ≤ p) (S : SymBilin p R) (G : R → ℂ)
    (hG2 : avgRR (fun x => ‖G x‖ ^ 2) ≤ 1)
    (t : ℝ) (ht : 0 < t) (htG : t ≤ ‖avgRC G‖) :
    let b := t ^ 8 / 8
    let ρ := t ^ 16 / 4
    let good := fun q : R × R × R =>
      b ≤ ‖wignerB S G q.1 0‖ ∧ b ≤ ‖wignerB S G q.2.1 0‖ ∧
      (∃ η : R, b ≤ ‖wignerB S G q.2.2 η‖) ∧ b ≤ ‖G (q.1 + q.2.1 - q.2.2)‖
    ρ * (Fintype.card R : ℝ) ^ 3 ≤ ((Finset.univ.filter good).card : ℝ) := by
  classical
  have : Nonempty R := ⟨0⟩
  intro b ρ good
  have hM_pos : (0 : ℝ) < (Fintype.card R : ℝ) := card_R_pos
  have hM3_pos : (0 : ℝ) < (Fintype.card R : ℝ) ^ 3 := pow_pos hM_pos 3
  have hb_nonneg : 0 ≤ b := by positivity
  have hG1_le : avgRR (fun x => ‖G x‖) ≤ 1 := by
    have hsq : (avgRR (fun x => ‖G x‖)) ^ 2 ≤ 1 :=
      le_trans (sq_avgRR_le_avgRR_sq (fun x => ‖G x‖)) hG2
    have h0 : 0 ≤ avgRR (fun x => ‖G x‖) := avgRR_nonneg fun x => norm_nonneg _
    nlinarith
  let w : R → ℂ := fun m => wignerB S G m 0
  have hw_le : ∀ m, ‖w m‖ ≤ 1 := fun m => norm_wignerB_zero_le S G hG2 m
  let H : R → ℂ := fun a => avgRC (fun m => w m * G ((2 : ℕ) • m - a))
  have hH_le : ∀ a, ‖H a‖ ≤ 1 := fun a => by
    calc
      ‖H a‖ ≤ avgRR (fun m => ‖w m * G ((2 : ℕ) • m - a)‖) := norm_avgRC_le _
      _ ≤ avgRR (fun m => ‖G ((2 : ℕ) • m - a)‖) :=
        avgRR_mono fun m => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw_le m)
      _ = avgRR (fun y => ‖G y‖) := avgRR_equiv (equivTwoSub a hp5) (fun y => ‖G y‖)
      _ ≤ 1 := hG1_le
  have hH2_le : avgRR (fun a => ‖H a‖ ^ 2) ≤ 1 := by
    calc
      avgRR (fun a => ‖H a‖ ^ 2) ≤ avgRR (R := R) (fun _ => (1 : ℝ)) :=
        avgRR_mono fun a => by have h0 := norm_nonneg (H a); have h1 := hH_le a; nlinarith
      _ = 1 := avgRR_const 1
  have hweighted_ge : t ^ 8 ≤ avgRR (fun a => ‖G a‖ * ‖H a‖ ^ 2) :=
    triangle_weighted_sq_ge hp5 S G hG2 t ht htG
  let Sa : R → R → ℂ := fun a m₂ =>
    let s := (2 : ZMod p)⁻¹ • (a + m₂)
    avgRC (fun d : R => w (s + d) * w (s - d) *
      G (m₂ + (2 : ℕ) • d) * star (G (m₂ - (2 : ℕ) • d)))
  have hH_sq_eq : ∀ a : R, ((‖H a‖ ^ 2 : ℝ) : ℂ) = avgRC (fun m₂ => Sa a m₂) :=
    fun a => triangle_H_sq_expand hp5 S G a
  let Aset : Finset R := Finset.univ.filter (fun a => b ≤ ‖G a‖)
  let C2set : Finset R := Finset.univ.filter (fun m₂ => ∃ η : R, b ≤ ‖wignerB S G m₂ η‖)
  have h_after_A : t ^ 8 - b ≤ avgRR (fun a => if a ∈ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) := by
    have hsplit : avgRR (fun a => ‖G a‖ * ‖H a‖ ^ 2) =
        avgRR (fun a => if a ∈ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) +
        avgRR (fun a => if a ∉ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) := by
      rw [← avgRR_add]
      exact congrArg avgRR (funext fun a => by by_cases ha : a ∈ Aset <;> simp [ha])
    have htail : avgRR (fun a => if a ∉ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) ≤ b := by
      calc
        avgRR (fun a => if a ∉ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0)
            ≤ avgRR (fun a => b * ‖H a‖ ^ 2) :=
              avgRR_mono fun a => by
                by_cases ha : a ∉ Aset
                · simp only [ha]
                  have hlt : ‖G a‖ < b := by
                    have hnot : ¬ b ≤ ‖G a‖ := by simpa [Aset] using ha
                    linarith
                  exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (sq_nonneg _)
                · simp only [ha, ite_false]; exact mul_nonneg hb_nonneg (sq_nonneg _)
        _ = b * avgRR (fun a => ‖H a‖ ^ 2) := avgRR_mul_left b _
        _ ≤ b * 1 := mul_le_mul_of_nonneg_left hH2_le hb_nonneg
        _ = b := mul_one b
    linarith
  have h_after_C2 :
      t ^ 8 - 2 * b ≤
        avgRR (fun a => if a ∈ Aset then
          ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) := by
    have hsplit : ∀ a : R, ‖H a‖ ^ 2 =
        avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) +
        avgRR (fun m₂ => if m₂ ∉ C2set then (Sa a m₂).re else 0) := fun a => by
      have hre := congrArg Complex.re (hH_sq_eq a)
      rw [Complex.ofReal_re, avgRC_re] at hre
      rw [hre, ← avgRR_add]
      exact congrArg avgRR (funext fun m₂ => by by_cases hm : m₂ ∈ C2set <;> simp [hm])
    have htail_a : ∀ a : R, avgRR (fun m₂ => if m₂ ∉ C2set then (Sa a m₂).re else 0) ≤ b := fun a => by
      calc
        avgRR (fun m₂ => if m₂ ∉ C2set then (Sa a m₂).re else 0)
            ≤ avgRR (R := R) (fun _ => b) :=
              avgRR_mono fun m₂ => by
                by_cases hm : m₂ ∉ C2set
                · simp only [hm]
                  have hsm : ∀ η : R, ‖wignerB S G m₂ η‖ < b := by
                    intro η
                    have hnot : ¬ ∃ η' : R, b ≤ ‖wignerB S G m₂ η'‖ := by simpa [C2set] using hm
                    push Not at hnot
                    exact hnot η
                  exact le_trans (Complex.re_le_norm _) (triangle_S_bound hp5 S G hG2 a m₂ b hb_nonneg hsm)
                · simp only [hm, ite_false]; exact hb_nonneg
        _ = b := avgRR_const b
    have hsum_split :
        avgRR (fun a => if a ∈ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) ≤
          avgRR (fun a => if a ∈ Aset then
            ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) + b := by
      have hpt : ∀ a : R,
          (if a ∈ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0) ≤
          (if a ∈ Aset then ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) +
          b * ‖G a‖ := fun a => by
        by_cases ha : a ∈ Aset
        · simp only [ha, ite_true]
          rw [hsplit a, mul_add]
          linarith [mul_le_mul_of_nonneg_left (htail_a a) (norm_nonneg (G a))]
        · simp only [ha, ite_false, zero_add]; exact mul_nonneg hb_nonneg (norm_nonneg _)
      calc
        avgRR (fun a => if a ∈ Aset then ‖G a‖ * ‖H a‖ ^ 2 else 0)
            ≤ avgRR (fun a => (if a ∈ Aset then
                ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) + b * ‖G a‖) :=
              avgRR_mono hpt
        _ = avgRR (fun a => if a ∈ Aset then
                ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) +
              b * avgRR (fun a => ‖G a‖) := by rw [avgRR_add, avgRR_mul_left]
        _ ≤ _ := by nlinarith
    linarith
  let tripProd : R × R × R → ℝ := fun q =>
    ‖G (q.1 + q.2.1 - q.2.2)‖ * ‖G (q.1 - q.2.1 + q.2.2)‖ * ‖G (-q.1 + q.2.1 + q.2.2)‖
  have htrip_upper :
      avgRR (fun a => if a ∈ Aset then
          ‖G a‖ * avgRR (fun m₂ => if m₂ ∈ C2set then (Sa a m₂).re else 0) else 0) ≤
        ((Fintype.card R : ℝ) ^ 3)⁻¹ *
          ∑ q : R × R × R,
            if (q.1 + q.2.1 - q.2.2) ∈ Aset ∧ q.2.2 ∈ C2set then
              ‖w q.1‖ * ‖w q.2.1‖ * tripProd q else 0 :=
    triangle_trip_upper hp5 S G Aset C2set
  have htrip1_le : ((Fintype.card R : ℝ) ^ 3)⁻¹ * ∑ q : R × R × R, tripProd q ≤ 1 := by
    have hsum : ∑ q : R × R × R, tripProd q = (∑ x : R, ‖G x‖) ^ 3 := by
      have heqv := Fintype.sum_equiv (equivMidpoint3 hp5) tripProd
        (fun q : R × R × R => ‖G q.1‖ * ‖G q.2.1‖ * ‖G q.2.2‖) (fun _ => rfl)
      rw [heqv, Fintype.sum_prod_type]
      have h1 : ∑ x : R, ∑ q : R × R, ‖G x‖ * ‖G q.1‖ * ‖G q.2‖ =
          (∑ x : R, ‖G x‖) * ((∑ y : R, ‖G y‖) * (∑ z : R, ‖G z‖)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [h1]; ring
    rw [hsum]
    have hpow : ((Fintype.card R : ℝ) ^ 3)⁻¹ * (∑ x : R, ‖G x‖) ^ 3 =
        (avgRR (fun x => ‖G x‖)) ^ 3 := by simp only [avgRR]; ring
    rw [hpow]
    exact pow_le_one₀ (avgRR_nonneg fun x => norm_nonneg _) hG1_le
  have htrip2_le : ((Fintype.card R : ℝ) ^ 3)⁻¹ * ∑ q : R × R × R, (tripProd q) ^ 2 ≤ 1 := by
    have hsum : ∑ q : R × R × R, (tripProd q) ^ 2 = (∑ x : R, ‖G x‖ ^ 2) ^ 3 := by
      have heqv := Fintype.sum_equiv (equivMidpoint3 hp5) (fun q => (tripProd q) ^ 2)
        (fun q : R × R × R => ‖G q.1‖ ^ 2 * ‖G q.2.1‖ ^ 2 * ‖G q.2.2‖ ^ 2)
        (fun q => by simp only [equivMidpoint3, Equiv.coe_fn_mk, tripProd]; ring)
      rw [heqv, Fintype.sum_prod_type]
      have h1 : ∑ x : R, ∑ q : R × R, ‖G x‖ ^ 2 * ‖G q.1‖ ^ 2 * ‖G q.2‖ ^ 2 =
          (∑ x : R, ‖G x‖ ^ 2) * ((∑ y : R, ‖G y‖ ^ 2) * (∑ z : R, ‖G z‖ ^ 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [h1]; ring
    rw [hsum]
    have hpow : ((Fintype.card R : ℝ) ^ 3)⁻¹ * (∑ x : R, ‖G x‖ ^ 2) ^ 3 =
        (avgRR (fun x => ‖G x‖ ^ 2)) ^ 3 := by simp only [avgRR]; ring
    rw [hpow]
    exact pow_le_one₀ (avgRR_nonneg fun x => sq_nonneg _) hG2
  have hgood_sum :
      t ^ 8 / 2 ≤ ((Fintype.card R : ℝ) ^ 3)⁻¹ *
        ∑ q ∈ Finset.univ.filter good, tripProd q := by
    have hpt : ∀ q : R × R × R,
        (if (q.1 + q.2.1 - q.2.2) ∈ Aset ∧ q.2.2 ∈ C2set then
          ‖w q.1‖ * ‖w q.2.1‖ * tripProd q else 0) ≤
        (if good q then tripProd q else 0) + 2 * b * tripProd q := by
      intro q
      have htp : 0 ≤ tripProd q := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      by_cases hAC : (q.1 + q.2.1 - q.2.2) ∈ Aset ∧ q.2.2 ∈ C2set
      · simp only [hAC.1, hAC.2, and_self, ite_true]
        by_cases hw0 : b ≤ ‖w q.1‖
        · by_cases hw1 : b ≤ ‖w q.2.1‖
          · have hgq : good q :=
              ⟨hw0, hw1, (Finset.mem_filter.mp hAC.2).2, (Finset.mem_filter.mp hAC.1).2⟩
            simp only [hgq, ite_true]
            have hww : ‖w q.1‖ * ‖w q.2.1‖ ≤ 1 := by
              calc
                ‖w q.1‖ * ‖w q.2.1‖ ≤ 1 * 1 := mul_le_mul (hw_le _) (hw_le _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [mul_le_mul_of_nonneg_right hww htp]
          · have hww : ‖w q.1‖ * ‖w q.2.1‖ ≤ b := by
              calc
                ‖w q.1‖ * ‖w q.2.1‖ ≤ 1 * b := mul_le_mul (hw_le _) (by linarith) (norm_nonneg _) zero_le_one
                _ = b := one_mul b
            have h2 : 0 ≤ (if good q then tripProd q else 0) := by split_ifs <;> linarith
            nlinarith [mul_le_mul_of_nonneg_right hww htp]
        · have hww : ‖w q.1‖ * ‖w q.2.1‖ ≤ b := by
            calc
              ‖w q.1‖ * ‖w q.2.1‖ ≤ b * 1 := mul_le_mul (by linarith) (hw_le _) (norm_nonneg _) hb_nonneg
              _ = b := mul_one b
          have h2 : 0 ≤ (if good q then tripProd q else 0) := by split_ifs <;> linarith
          nlinarith [mul_le_mul_of_nonneg_right hww htp]
      · simp only [hAC, ite_false]
        have h2 : 0 ≤ (if good q then tripProd q else 0) := by split_ifs <;> linarith
        nlinarith
    have hsum_le := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hpt q
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hfg : ∑ q : R × R × R, (if good q then tripProd q else 0) =
        ∑ q ∈ Finset.univ.filter good, tripProd q := (Finset.sum_filter _ _).symm
    rw [hfg] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hM3_pos))
    rw [mul_add] at hmul
    have hb_eq : t ^ 8 - 2 * b - 2 * b = t ^ 8 / 2 := by simp only [b]; ring
    have h2b : ((Fintype.card R : ℝ) ^ 3)⁻¹ * (2 * b * ∑ q : R × R × R, tripProd q) ≤ 2 * b := by
      have : ((Fintype.card R : ℝ) ^ 3)⁻¹ * (2 * b * ∑ q : R × R × R, tripProd q) =
          2 * b * (((Fintype.card R : ℝ) ^ 3)⁻¹ * ∑ q : R × R × R, tripProd q) := by ring
      rw [this]; nlinarith
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.filter good) (f := tripProd)
  have hsub : ∑ q ∈ Finset.univ.filter good, (tripProd q) ^ 2 ≤
      ∑ q : R × R × R, (tripProd q) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hsum_sq_le : ∑ q : R × R × R, (tripProd q) ^ 2 ≤ (Fintype.card R : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left htrip2_le (le_of_lt hM3_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM3_pos), one_mul, mul_one] at h1
    exact h1
  have hsum_ge : (t ^ 8 / 2) * (Fintype.card R : ℝ) ^ 3 ≤
      ∑ q ∈ Finset.univ.filter good, tripProd q := by
    have h1 := mul_le_mul_of_nonneg_left hgood_sum (le_of_lt hM3_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM3_pos), one_mul] at h1
    linarith
  have hsq_ge : ((t ^ 8 / 2) * (Fintype.card R : ℝ) ^ 3) ^ 2 ≤
      (∑ q ∈ Finset.univ.filter good, tripProd q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hcard_mul : ((t ^ 8 / 2) * (Fintype.card R : ℝ) ^ 3) ^ 2 ≤
      ((Finset.univ.filter good).card : ℝ) * (Fintype.card R : ℝ) ^ 3 := by
    have h2 : ((Finset.univ.filter good).card : ℝ) *
        ∑ q ∈ Finset.univ.filter good, (tripProd q) ^ 2 ≤
        ((Finset.univ.filter good).card : ℝ) * (Fintype.card R : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (le_trans hsub hsum_sq_le) (Nat.cast_nonneg _)
    linarith
  have hfinal : ρ * (Fintype.card R : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 ≤
      ((Finset.univ.filter good).card : ℝ) * (Fintype.card R : ℝ) ^ 3 := by
    have hlhs : ρ * (Fintype.card R : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 =
        ((t ^ 8 / 2) * (Fintype.card R : ℝ) ^ 3) ^ 2 := by simp only [ρ]; ring
    rw [hlhs]; exact hcard_mul
  exact le_of_mul_le_mul_right hfinal hM3_pos

end AbstractTriangle

end

end U4ModesAux
