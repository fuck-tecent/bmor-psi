import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part050

open IntermediateField

namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R] {b x y : R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.add (hx : FinPart C b x) (hy : FinPart C b y) : FinPart C b (x + y) :=
  fun v hv hb => (hv.1 x y).trans (sup_le (hx v hv hb) (hy v hv hb))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.add (hx : InfPart C b x) (hy : InfPart C b y) : InfPart C b (x + y) :=
  fun v hv hb => (hv.1 x y).trans (sup_le (hx v hv hb) (hy v hv hb))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.mul (hx : FinPart C b x) (hy : FinPart C b y) : FinPart C b (x * y) := by
  intro v hv hb
  rw [map_mul]
  exact mul_le_one₀ (hx v hv hb) (v.nonneg y) (hy v hv hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.mul (hx : InfPart C b x) (hy : InfPart C b y) : InfPart C b (x * y) := by
  intro v hv hb
  rw [map_mul]
  exact mul_le_one₀ (hx v hv hb) (v.nonneg y) (hy v hv hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.smul (hx : FinPart C b x) (c : C) : FinPart C b (c • x) := by
  intro v hv hb
  by_cases hc : c = 0
  · simp [hc]
  rw [Algebra.smul_def, map_mul, hv.2 c hc, one_mul]
  exact hx v hv hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.smul (hx : InfPart C b x) (c : C) : InfPart C b (c • x) := by
  intro v hv hb
  by_cases hc : c = 0
  · simp [hc]
  rw [Algebra.smul_def, map_mul, hv.2 c hc, one_mul]
  exact hx v hv hb
section
variable (C) (b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.zero : FinPart C b 0 := by
  intro v _ _
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.zero : InfPart C b 0 := by
  intro v _ _
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.one : FinPart C b 1 := fun v _ _ => (map_one v).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.one : InfPart C b 1 := fun v _ _ => (map_one v).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.self : FinPart C b b := fun _ _ hb => hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InfPart.inv : InfPart C b b⁻¹ := by
  intro v _ hb
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ hb.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.algebraMap (c : C) : FinPart C b (algebraMap C R c) := by
  simpa only [Algebra.smul_def, mul_one] using (FinPart.one C b).smul c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem FinPart.aeval (p : Polynomial C) : FinPart C b (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    exact FinPart.algebraMap C b c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact h.mul (FinPart.self C b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finSub : Submodule C R := {
  carrier := {x | FinPart C b x}
  zero_mem' := FinPart.zero C b
  , add_mem' := fun hx hy => FinPart.add hx hy
  smul_mem' := fun c _ hx => FinPart.smul hx c }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def infSub : Submodule C R := {
  carrier := {x | InfPart C b x}
  zero_mem' := InfPart.zero C b
  , add_mem' := fun hx hy => InfPart.add hx hy
  smul_mem' := fun c _ hx => InfPart.smul hx c }
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_separating_form {z : R}
    (hz : ¬ ∃ x y, FinPart C b x ∧ InfPart C b y ∧ x + y = z) :
    ∃ ℓ : R →ₗ[C] C, (∀ x, FinPart C b x → ℓ x = 0) ∧
      (∀ y, InfPart C b y → ℓ y = 0) ∧ ℓ z ≠ 0 := by
  have h : z ∉ finSub C b ⊔ infSub C b := by
    intro hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
    exact hz ⟨x, y, hx, hy, hxy⟩
  obtain ⟨ℓ, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have kill : ∀ w ∈ finSub C b ⊔ infSub C b, ℓ w = 0 := by
    intro w hw
    rw [← Submodule.mem_bot C, ← hzero]
    exact Submodule.mem_map_of_mem hw
  exact ⟨ℓ, fun x hx => kill x (Submodule.mem_sup_left hx),
    fun y hy => kill y (Submodule.mem_sup_right hy), hne⟩
end Curve322
namespace Curve322
open Tree322 Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_pole_or_separating_form [CharZero C] (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R]
    (v : AbsoluteValue R ℝ) (z : R) (hv : Place C v) (hb2 : v b = 2)
    (hz : 1 < v z) (hmin : ∀ x : R, 1 < v x → v z ≤ v x)
    (hother : ∀ w : AbsoluteValue R ℝ, Place C w → w b = 2 → w ≠ v → w z ≤ 1) :
    (∃ t : R, 1 < v t ∧ (∀ x : R, 1 < v x → v t ≤ v x) ∧
      ∀ w : AbsoluteValue R ℝ, Place C w → 1 < w t → v.IsEquiv w) ∨
    (∃ ℓ : R →ₗ[C] C, (∀ x, FinPart C b x → ℓ x = 0) ∧
      (∀ y, InfPart C b y → ℓ y = 0) ∧
      ∃ x : R, ∃ n : ℕ, FinPart C b x ∧ ℓ (x / b ^ (n+1)) ≠ 0) := by
  obtain ⟨p, hp, hpz⟩ := exists_finPart_den C b z
  let x := aeval b (p * X) * z
  let u := x / b ^ (p.natDegree + 1)
  by_cases hsum : ∃ t y, FinPart C b t ∧ InfPart C b y ∧ t + y = u
  · left
    obtain ⟨t, y, ht, hy, hty⟩ := hsum
    have ht' : t = u + -y := by rw [← hty, add_neg_cancel_right]
    obtain ⟨v0⟩ := (finite_level hb).1
    have hu (w : AbsoluteValue R ℝ) (hw : Place C w) (hwb : w b = 2) : w u = w z := by
      let a : Space C (fun _ : Fin 4 => b) :=
        ⟨⇑w, ⟨w, hw.1, rfl⟩, hw.2, fun _ => hwb.le, 0, hwb⟩
      have he := av_aeval_mul_div_pow v0 (p * X) (mul_ne_zero hp X_ne_zero) z a
      rw [av_eq, av_eq, natDegree_mul_X hp] at he
      exact he
    have hvt : v t = v z := by
      have hlt : v (-y) < v u := by
        rw [v.map_neg, hu v hv hb2]
        exact (hy v hv (one_lt_two.trans_eq hb2.symm)).trans_lt hz
      rw [ht', hv.1.add_eq_left_of_lt v.map_neg hlt, hu v hv hb2]
    refine ⟨t, hz.trans_eq hvt.symm, fun r hr => hvt.le.trans (hmin r hr), ?_⟩
    intro w hw hwt
    have hwb : 1 < w b := lt_of_not_ge fun h => hwt.not_ge (ht w hw h)
    obtain ⟨a, ha⟩ := inf_equiv_space hw hwb
    obtain ⟨_, hs⟩ := a.property.sat
    have hab : av a b = 2 := (av_eq a b).trans hs
    have hav : Place C (av a) :=
      ⟨av_nonarch a, fun c hc => (av_eq a _).trans (a.property.triv c hc)⟩
    by_contra he
    have hn : av a ≠ v := by
      intro e
      rw [e] at ha
      exact he ha.symm
    apply (ha.one_lt_iff.mp hwt).not_ge
    rw [ht']
    refine (hav.1 _ _).trans (max_le ?_ ?_)
    · exact (hu _ hav hab).le.trans (hother _ hav hab hn)
    · rw [(av a).map_neg]
      exact hy _ hav (one_lt_two.trans_eq hab.symm)
  · right
    obtain ⟨ℓ, hfin, hinf, hne⟩ := exists_separating_form hsum
    refine ⟨ℓ, hfin, hinf, x, p.natDegree, ?_, hne⟩
    unfold x
    rw [map_mul, aeval_X, mul_comm _ b, mul_assoc]
    exact (FinPart.self C b).mul hpz
end Curve322
namespace Curve322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_inf (b : R) (hb : Transcendental C b)
    (hden : ∀ z : R, ∃ p : C[X], p ≠ 0 ∧ FinPart C b (aeval b p * z))
    (ℓ : R →ₗ[C] C) (hB : ∀ z, InfPart C b z → ℓ z = 0)
    (P : R →ₗ[C] C[X]) (hP : ∀ x n, (P x).coeff n = ℓ (x / b ^ (n + 1)))
    (T : R →ₗ[IntermediateField.adjoin C {b}] (IntermediateField.adjoin C {b}))
    (hT : ∀ x, FinPart C b x → (T x : R) = aeval b (P x)) :
    ∀ z : R, InfPart C b z → ∀ v, Place C v → 1 < v b → v (b * (T z : R)) < 1 := by
  intro z hz v hv hvb
  obtain ⟨p, hp, hx⟩ := hden z
  let x := aeval b p * z
  have hpos : 0 < v (aeval b p) := v.pos (fun h => hb ⟨p, hp, h⟩)
  have he : aeval b p * (T z : R) = aeval b (P x) := by
    let t : IntermediateField.adjoin C {b} :=
      ⟨aeval b p, (IntermediateField.mem_adjoin_simple_iff C _).mpr
        ⟨p, 1, by rw [map_one, div_one]⟩⟩
    change ((t • T z : IntermediateField.adjoin C {b}) : R) = _
    rw [← T.map_smul]
    exact hT x hx
  apply (mul_lt_mul_iff_right₀ hpos).mp
  rw [mul_one, ← map_mul, mul_left_comm, he]
  by_cases hq : P x = 0
  · rw [hq, map_zero, mul_zero, map_zero]
    exact hpos
  have hd : (P x).natDegree + 1 < p.natDegree := by
    by_contra! hle
    apply (leadingCoeff_ne_zero.mpr hq)
    rw [leadingCoeff, hP]
    apply hB
    intro w hw hwb
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_one.trans hwb) _)]
    unfold x
    rw [map_mul, inf_aeval hw hwb p hp]
    exact (mul_le_of_le_one_right (pow_nonneg (w.nonneg b) _) (hz w hw hwb)).trans
      (pow_le_pow_right₀ hwb.le hle)
  rw [map_mul, inf_aeval hv hvb _ hq, inf_aeval hv hvb p hp, ← pow_succ']
  exact pow_lt_pow_right₀ hvb hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_ne_zero (b : R) (hb : Transcendental C b)
    (ℓ : R →ₗ[C] C) (P : R →ₗ[C] C[X])
    (hP : ∀ x n, (P x).coeff n = ℓ (x / b ^ (n + 1)))
    (T : R →ₗ[IntermediateField.adjoin C {b}] (IntermediateField.adjoin C {b}))
    (hT : ∀ x, FinPart C b x → (T x : R) = aeval b (P x))
    (hne : ∃ x : R, ∃ n : ℕ, FinPart C b x ∧ ℓ (x / b ^ (n + 1)) ≠ 0) :
    T ≠ 0 := by
  obtain ⟨x, n, hx, hn⟩ := hne
  have hq : P x ≠ 0 := by
    intro h
    apply hn
    rw [← hP, h, coeff_zero]
  intro h
  apply hb
  refine ⟨P x, hq, ?_⟩
  rw [← hT x hx, h]
  rfl
end Curve322
namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_finpart_linear (b : R) (hb : Transcendental C b)
    (hden : ∀ z : R, ∃ p : Polynomial C, p ≠ 0 ∧ FinPart C b (Polynomial.aeval b p * z))
    (P : R →ₗ[C] Polynomial C)
    (hP : ∀ (p : Polynomial C) (x : R), FinPart C b x →
      P (Polynomial.aeval b p * x) = p * P x) :
    ∃ T : R →ₗ[IntermediateField.adjoin C {b}] IntermediateField.adjoin C {b},
      ∀ x, FinPart C b x → (T x : R) = Polynomial.aeval b (P x) := by
  let L := IntermediateField.adjoin C {b}
  let e : Polynomial C →ₐ[C] R := Polynomial.aeval b
  have he (p : Polynomial C) (hp : p ≠ 0) : e p ≠ 0 :=
    fun h => hp ((transcendental_iff.mp hb) p h)
  choose d hd hfin using hden
  let f : R → R := fun x => e (P (e (d x) * x)) / e (d x)
  have hclear (x : R) (q : Polynomial C) (hq : d x ∣ q) :
      e q * f x = e (P (e q * x)) := by
    obtain ⟨p, rfl⟩ := hq
    rw [mul_comm (d x) p, map_mul, mul_assoc, mul_assoc, hP p _ (hfin x), map_mul]
    exact congrArg (e p * ·) (mul_div_cancel₀ _ (he _ (hd x)))
  have hadd (x y : R) : f (x + y) = f x + f y := by
    let q := d x * d y * d (x + y)
    have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero (hd x) (hd y)) (hd _)
    apply mul_left_cancel₀ (he q hq)
    rw [mul_add, hclear (x + y) q (dvd_mul_left _ _),
      hclear x q (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
      hclear y q (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), mul_add, map_add, map_add]
  have hpoly (p : Polynomial C) (x : R) : f (e p * x) = e p * f x := by
    let q := d x * d (e p * x)
    have hq : q ≠ 0 := mul_ne_zero (hd x) (hd _)
    apply mul_left_cancel₀ (he q hq)
    rw [hclear _ q (dvd_mul_left _ _), ← mul_assoc, ← mul_assoc, ← map_mul,
      hclear x (q * p) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)]
  have hscalar (a : L) (x : R) : f ((a : R) * x) = (a : R) * f x := by
    obtain ⟨p, s, ha⟩ :=
      (IntermediateField.mem_adjoin_simple_iff C (α := b) (a : R)).mp a.property
    change (a : R) = e p / e s at ha
    by_cases hs : e s = 0
    · simp [ha, hs, f]
    have has : e s * (a : R) = e p := by rw [ha, mul_div_cancel₀ _ hs]
    apply mul_left_cancel₀ hs
    rw [← hpoly, ← mul_assoc, has, hpoly, ← mul_assoc, has]
  have hmem (x : R) : f x ∈ L :=
    (IntermediateField.mem_adjoin_simple_iff C (α := b) _).mpr
      ⟨P (e (d x) * x), d x, rfl⟩
  let T : R →ₗ[L] L := {
    toFun := fun x => ⟨f x, hmem x⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      exact hadd x y
    map_smul' := by
      intro a x
      apply Subtype.ext
      exact hscalar a x
  }
  refine ⟨T, ?_⟩
  intro x hx
  change f x = e (P x)
  apply mul_left_cancel₀ (he _ (hd x))
  rw [hclear x _ (dvd_refl _), hP _ _ hx, map_mul]
end Curve322
namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_curve_poly (b : R) (hb : Transcendental C b) (ℓ : R →ₗ[C] C)
    (ha : ∀ x, FinPart C b x → ℓ x = 0)
    (he : ∀ x : R, ∀ᶠ n : ℕ in Filter.atTop, ℓ (x / b ^ (n + 1)) = 0) :
    ∃ P : R →ₗ[C] Polynomial C,
      (∀ x n, (P x).coeff n = ℓ (x / b ^ (n + 1))) ∧
      ∀ (p : Polynomial C) (x : R), FinPart C b x →
        P (Polynomial.aeval b p * x) = p * P x := by
  have hq : ∀ x : R, ∃ q : Polynomial C,
      ∀ n : ℕ, q.coeff n = ℓ (x / b ^ (n + 1)) := by
    intro x
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (he x)
    refine ⟨∑ i ∈ Finset.range k, Polynomial.monomial i (ℓ (x / b ^ (i + 1))), ?_⟩
    intro n
    rw [Polynomial.finsetSum_coeff]
    by_cases h : n < k
    · simp [Polynomial.coeff_monomial, Finsupp.single_apply, h]
    · simp [Polynomial.coeff_monomial, Finsupp.single_apply, h, hk n (Nat.le_of_not_gt h)]
  choose q hcoeff using hq
  let P : R →ₗ[C] Polynomial C :=
    { toFun := q
      map_add' := by
        intro x y
        apply Polynomial.ext
        intro n
        rw [Polynomial.coeff_add, hcoeff, hcoeff, hcoeff, add_div, map_add]
      map_smul' := by
        intro a x
        apply Polynomial.ext
        intro n
        rw [RingHom.id_apply, Polynomial.coeff_smul, hcoeff, hcoeff, smul_div_assoc, map_smul] }
  have hP : ∀ x n, (P x).coeff n = ℓ (x / b ^ (n + 1)) := hcoeff
  have hX : ∀ y : R, FinPart C b y → P (b * y) = Polynomial.X * P y := by
    intro y hy
    apply Polynomial.ext
    intro n
    cases n with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, hP, zero_add, pow_one, mul_div_cancel_left₀ _ hb.ne_zero,
        ha y hy]
    | succ n =>
      rw [Polynomial.coeff_X_mul, hP, hP, pow_succ' b (n + 1),
        mul_div_mul_left _ _ hb.ne_zero]
  refine ⟨P, hP, ?_⟩
  intro p x hx
  have hpow : ∀ n : ℕ, P (b ^ n * x) = Polynomial.X ^ n * P x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : FinPart C b (b ^ n * x) := by
        intro v hv hvb
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (v.nonneg x) (pow_le_one₀ (v.nonneg b) hvb)).trans
          (hx v hv hvb)
      rw [pow_succ', pow_succ', mul_assoc, hX _ hn, ih, mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (Polynomial.aeval b),
      Polynomial.aeval_C, map_pow (Polynomial.aeval b),
      Polynomial.aeval_X, mul_assoc, ← Algebra.smul_def, map_smul, hpow, mul_assoc,
      Polynomial.C_mul']
end Curve322
namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R] [CharZero C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_curve_trace_form (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R]
    (ℓ : R →ₗ[C] C) (hA : ∀ x, FinPart C b x → ℓ x = 0)
    (hB : ∀ y, InfPart C b y → ℓ y = 0)
    (hne : ∃ x : R, ∃ n : ℕ, FinPart C b x ∧ ℓ (x / b ^ (n + 1)) ≠ 0) :
    ∃ h : R, h ≠ 0 ∧
      (∀ x, FinPart C b x → ∃ p : Polynomial C,
        (Algebra.trace (IntermediateField.adjoin C {b}) R (h * x) : R) = Polynomial.aeval b p) ∧
      (∀ z, InfPart C b z → ∀ v, Place C v → 1 < v b →
        v (b * (Algebra.trace (IntermediateField.adjoin C {b}) R (h * z) : R)) < 1) := by
  have he (x : R) : ∀ᶠ n : ℕ in Filter.atTop, ℓ (x / b ^ (n + 1)) = 0 :=
    (eventually_infPart_div_pow b hb x).mono fun _ hx => hB _ hx
  obtain ⟨P, hP, hmul⟩ := exists_curve_poly b hb ℓ hA he
  obtain ⟨T, hT⟩ := extend_finpart_linear b hb (exists_finPart_den C b) P hmul
  have ht := upper_ne_zero b hb ℓ P hP T hT hne
  let L := IntermediateField.adjoin C {b}
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  let e := (Algebra.traceForm L R).toDual (traceForm_nondegenerate L R)
  obtain ⟨h, hh⟩ := e.surjective T
  have htrace (x : R) : Algebra.trace L R (h * x) = T x := DFunLike.congr_fun hh x
  refine ⟨h, ?_, ?_, ?_⟩
  · intro h0
    apply ht
    rw [← hh, h0, map_zero]
  · intro x hx
    refine ⟨P x, ?_⟩
    rw [htrace]
    exact hT x hx
  · intro z hz v hv hvb
    rw [htrace]
    exact upper_inf b hb (exists_finPart_den C b) ℓ hB P hP T hT z hz v hv hvb
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_unit_peak {L R : Type} [Field L] [Field R] [CharZero L]
    [Algebra L R] [FiniteDimensional L R]
    (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : R) = 1)
    (e : R) (he : v (e - 1) < 1)
    (hsmall : ∀ w : AbsoluteValue R ℝ, IsNonarchimedean w →
      (∀ a : L, w (algebraMap L R a) = v (algebraMap L R a)) → w ≠ v → w e < 1) :
    v (algebraMap L R (Algebra.trace L R e)) = 1 := by
  classical
  let E := AlgebraicClosure R
  obtain ⟨u, hu, huR⟩ := Tree322.norm_extends R E v hv
  let W (σ : R →ₐ[L] E) := u.comp σ.toRingHom.injective
  let P (σ : R →ₐ[L] E) := W σ = v
  let ι : R →ₐ[L] E := IsScalarTower.toAlgHom L R E
  have hi : P ι := AbsoluteValue.ext huR
  have hne : (Finset.univ.filter P).Nonempty :=
    ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let c (σ : R →ₐ[L] E) : E := if P σ then 1 else 0
  have hc : u (∑ σ, c σ) = 1 := by
    unfold c
    rw [Finset.sum_boole, ← map_natCast (algebraMap R E), huR]
    exact hn _ (Finset.card_pos.mpr hne).ne'
  have herr (σ : R →ₐ[L] E) : u (σ e - c σ) < 1 := by
    by_cases h : P σ
    · unfold c
      rw [if_pos h, ← map_one σ, ← map_sub σ]
      change W σ (e - 1) < 1
      exact (DFunLike.congr_fun (show W σ = v from h) (e - 1)).trans_lt he
    · unfold c
      rw [if_neg h, sub_zero]
      refine hsmall (W σ) ?_ ?_ h
      · intro x y
        change u (σ (x + y)) ≤ max (u (σ x)) (u (σ y))
        rw [map_add]
        exact hu _ _
      · intro a
        change u (σ (algebraMap L R a)) = _
        rw [σ.commutes, IsScalarTower.algebraMap_apply L R E, huR]
  obtain ⟨σ, _, hσ⟩ := hu.finset_image_add_of_nonempty
    (fun σ : R →ₐ[L] E => σ e - c σ)
    (show (Finset.univ : Finset (R →ₐ[L] E)).Nonempty from ⟨ι, Finset.mem_univ _⟩)
  have hlt := hσ.trans_lt (herr σ)
  rw [Finset.sum_sub_distrib] at hlt
  have heq := hu.add_eq_right_of_lt u.map_neg (hlt.trans_eq hc.symm)
  rw [sub_add_cancel, hc] at heq
  rw [← huR, ← IsScalarTower.algebraMap_apply L R E, trace_eq_sum_embeddings E]
  exact heq
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_trace_unit {L R : Type} [Field L] [Field R] [CharZero L] [CharZero R]
    [Algebra L R] [FiniteDimensional L R]
    (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : R) = 1)
    (b : L) (hb : 1 < v (algebraMap L R b)) (d : R) (hd : 1 ≤ v d)
    (hf : Set.Finite {w : AbsoluteValue R ℝ | IsNonarchimedean w ∧
      ∀ a : L, w (algebraMap L R a) = v (algebraMap L R a)}) :
    ∃ z : R, (∀ w : AbsoluteValue R ℝ, IsNonarchimedean w →
        (∀ a : L, w (algebraMap L R a) = v (algebraMap L R a)) → w z ≤ 1) ∧
      v (algebraMap L R (Algebra.trace L R (d * z))) = 1 := by
  let S := {w : AbsoluteValue R ℝ | IsNonarchimedean w ∧
    ∀ a : L, w (algebraMap L R a) = v (algebraMap L R a)}
  have hmem : v ∈ S := ⟨hv, fun _ => rfl⟩
  have hd0 : d ≠ 0 := v.pos_iff.mp (zero_lt_one.trans_le hd)
  obtain ⟨w₀, _, hmin⟩ := Set.exists_min_image S (fun w => w d) hf ⟨v, hmem⟩
  obtain ⟨e, he, hsmall⟩ := finite_approx S hf v hmem (algebraMap L R b) hb
    (fun _ hw => hw.2 b) (min 1 (w₀ d)) (lt_min zero_lt_one (w₀.pos hd0))
  have he1 := he.trans_le (min_le_left _ _)
  refine ⟨e / d, ?_, ?_⟩
  · intro w hw hwL
    rw [map_div₀, div_le_one₀ (w.pos hd0)]
    by_cases h : w = v
    · subst w
      have hunit := hv.add_eq_right_of_lt v.map_neg (he1.trans_eq v.map_one.symm)
      rw [sub_add_cancel, v.map_one] at hunit
      exact hunit.trans_le hd
    · have hmw : w ∈ S := ⟨hw, hwL⟩
      exact ((hsmall w hmw h).le.trans (min_le_right _ _)).trans (hmin w hmw)
  · rw [mul_div_cancel₀ _ hd0]
    exact trace_unit_peak v hv hn e he1 fun w hw hwL h =>
      (hsmall w ⟨hw, hwL⟩ h).trans_le (min_le_left _ _)
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_extensions {L R : Type} [Field L] [Field R] [CharZero L] [Algebra L R]
    [FiniteDimensional L R] (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) :
    Set.Finite {w : AbsoluteValue R ℝ | IsNonarchimedean w ∧
      ∀ a : L, w (algebraMap L R a) = v (algebraMap L R a)} := by
  let φ := IsAlgClosed.lift (M := AlgebraicClosure L) (R := L) (S := R)
  letI : Algebra R (AlgebraicClosure L) := φ.toRingHom.toAlgebra
  letI : IsScalarTower L R (AlgebraicClosure L) := IsScalarTower.of_algHom φ
  let M := ↥(IntermediateField.normalClosure L R (AlgebraicClosure L))
  letI : FiniteDimensional R M := FiniteDimensional.right L R M
  obtain ⟨u, hu, huv⟩ := Tree322.norm_extends R M v hv
  let restrict (g : M ≃ₐ[L] M) : AbsoluteValue R ℝ :=
    u.comp (g.toRingEquiv.toRingHom.comp (algebraMap R M)).injective
  apply (Set.finite_range restrict).subset
  rintro w ⟨hw, hwv⟩
  obtain ⟨t, ht, htw⟩ := Tree322.norm_extends R M w hw
  have he (a : L) : u (algebraMap L M a) = t (algebraMap L M a) := by
    rw [IsScalarTower.algebraMap_apply L R M, huv, htw, hwv]
  obtain ⟨g, hg⟩ := Tree322.exists_galois_conjugate hu ht he
  exact ⟨g, DFunLike.ext _ _ fun x => (hg (algebraMap R M x)).trans (htw x)⟩
end Curve322
namespace Curve322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_trace_chart [CharZero C] [CharZero R]
    (K : IntermediateField C R) [FiniteDimensional K R]
    (t : R) (hK : K = IntermediateField.adjoin C {t})
    (v : AbsoluteValue R ℝ) (hv : Place C v) (ht : 1 < v t)
    (d : R) (hd : 1 ≤ v d) :
    ∃ z : R, InfPart C t z ∧ v (Algebra.trace K R (d * z) : R) = 1 := by
  have hspace (u : Tree322.Space C (fun _ : Fin 4 => t)) :
      Place C (Tree322.av u) ∧ Tree322.av u t = 2 := by
    obtain ⟨i, hi⟩ := u.property.sat
    exact ⟨⟨Tree322.av_nonarch u, fun a ha =>
      (Tree322.av_eq u _).trans (u.property.triv a ha)⟩, (Tree322.av_eq u t).trans hi⟩
  obtain ⟨u, hu⟩ := inf_equiv_space hv ht
  obtain ⟨huP, hut⟩ := hspace u
  have hn (n : ℕ) (hn : n ≠ 0) : Tree322.av u (n : R) = 1 := by
    rw [← map_natCast (algebraMap C R)]
    exact huP.2 _ (Nat.cast_ne_zero.mpr hn)
  have htm : t ∈ K := by rw [hK]; exact IntermediateField.mem_adjoin_simple_self C t
  obtain ⟨z, hz, hzv⟩ := exists_trace_unit (Tree322.av u) huP.1 hn (⟨t, htm⟩ : K)
    (one_lt_two.trans_eq hut.symm) d (hu.one_le_iff.mp hd)
    (finite_extensions (L := K) _ huP.1)
  refine ⟨z, ?_, hu.eq_one_iff.mpr hzv⟩
  intro w hw hwt
  obtain ⟨y, hy⟩ := inf_equiv_space hw hwt
  obtain ⟨hyP, hyt⟩ := hspace y
  apply hy.le_one_iff.mpr
  apply hz _ hyP.1
  intro a
  have ha : (a : R) ∈ IntermediateField.adjoin C {t} := hK ▸ a.property
  exact inf_adjoin_eq hyP huP (one_lt_two.trans_eq hut.symm) (hyt.trans hut.symm) a ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_mul_scalar (K : IntermediateField C R) (a x : R) (ha : a ∈ K) :
    (Algebra.trace K R (a * x) : R) = a * (Algebra.trace K R x : R) := by
  let c : K := ⟨a, ha⟩
  have hcx : a * x = c • x := (Algebra.smul_def c x).symm
  rw [hcx, map_smul, smul_eq_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aeval_unit_at {v : AbsoluteValue R ℝ} (hv : Place C v)
    {b : R} {a : C} (hs : v (b - algebraMap C R a) < 1)
    {p : C[X]} (hp : p.eval a ≠ 0) : v (aeval b p) = 1 := by
  have ha : v (algebraMap C R a) ≤ 1 := by
    by_cases h : a = 0
    · simp [h]
    exact (hv.2 a h).le
  have hb : v b ≤ 1 := by
    have h := (hv.1 _ _).trans (max_le hs.le ha)
    rwa [sub_add_cancel] at h
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  have hdiff := congrArg (aeval b) hq
  rw [map_sub, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at hdiff
  have hlt : v (aeval b p - algebraMap C R (p.eval a)) < 1 := by
    rw [hdiff, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (finPart_den_poly C b q v hv hb)).trans_lt hs
  have hc := hv.2 _ hp
  have h := hv.1.add_eq_right_of_lt v.map_neg (hlt.trans_eq hc.symm)
  rwa [sub_add_cancel, hc] at h
end Curve322
namespace Curve322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R] [CharZero C] [CharZero R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_trace_finite (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R]
    (v : AbsoluteValue R ℝ) (hv : Place C v)
    (a : C) (ha : v (b - algebraMap C R a) < 1)
    (d : R) (hd : 1 ≤ v d) :
    ∃ x : R, FinPart C b x ∧
      v (Algebra.trace (IntermediateField.adjoin C {b}) R (d * x) : R) = 1 := by
  let K := IntermediateField.adjoin C {b}
  let s := b - algebraMap C R a
  have hs : s ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ isAlgebraic_algebraMap a)
  have hK : K = IntermediateField.adjoin C {s⁻¹} := by
    let M := IntermediateField.adjoin C {s⁻¹}
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      have h : s ∈ M := by
        simpa only [inv_inv] using M.inv_mem (IntermediateField.mem_adjoin_simple_self C s⁻¹)
      simpa only [s, sub_add_cancel] using M.add_mem h (M.algebraMap_mem a)
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact K.inv_mem (K.sub_mem (IntermediateField.mem_adjoin_simple_self C b)
        (K.algebraMap_mem a))
  have ht (w : AbsoluteValue R ℝ) (hw : w s < 1) : 1 < w s⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (w.pos hs)).mpr hw
  obtain ⟨z, hz, htr⟩ := exists_trace_chart K s⁻¹ hK v hv (ht v ha) d hd
  obtain ⟨p, hp, hpz⟩ := exists_finPart_den_at C b a z
    (fun w hw hwa => hz w hw (ht w hwa))
  have hpK : aeval b p ∈ K :=
    (IntermediateField.mem_adjoin_simple_iff C _).mpr ⟨p, 1, by simp⟩
  refine ⟨aeval b p * z, hpz, ?_⟩
  rw [mul_left_comm d, trace_mul_scalar K _ _ hpK, map_mul, aeval_unit_at hv ha hp,
    one_mul, htr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_of_trace (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R] (h : R)
    (hFin : ∀ x, FinPart C b x → ∃ p : C[X],
      (Algebra.trace (IntermediateField.adjoin C {b}) R (h * x) : R) = aeval b p)
    (hInf : ∀ z, InfPart C b z → ∀ v : AbsoluteValue R ℝ, Place C v → 1 < v b →
      v (b * (Algebra.trace (IntermediateField.adjoin C {b}) R (h * z) : R)) < 1) :
    Regular C b h := by
  intro v hv
  let K := IntermediateField.adjoin C {b}
  have hbK : b ∈ K := IntermediateField.mem_adjoin_simple_self C b
  constructor
  · intro hgt
    by_contra! hd
    obtain ⟨z, hz, ht⟩ := exists_trace_chart K b rfl v hv hgt (b * h) hd
    rw [mul_assoc, trace_mul_scalar K _ _ hbK] at ht
    exact (hInf z hz v hv hgt).ne ht
  · intro a ha
    by_contra! hd
    obtain ⟨x, hx, ht⟩ := exists_trace_finite b hb v hv a ha _ hd
    obtain ⟨p, hp⟩ := hFin x hx
    have hsK := K.sub_mem hbK (K.algebraMap_mem a)
    rw [mul_assoc, trace_mul_scalar K _ _ hsK, hp, map_mul] at ht
    have hb' : v b ≤ 1 := by
      have hc : v (algebraMap C R a) ≤ 1 := by
        by_cases h0 : a = 0
        · simp [h0]
        exact (hv.2 a h0).le
      have hle := (hv.1 _ _).trans (max_le ha.le hc)
      rwa [sub_add_cancel] at hle
    exact ((mul_le_of_le_one_right (v.nonneg _)
      (finPart_den_poly C b p v hv hb')).trans_lt ha).ne ht
end Curve322
namespace Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem thin_of_ratFunc_algebraic {C M : Type} [Field C] [Field M]
    [Algebra C M] [Algebra C (RatFunc M)]
    (ht : ∀ a : C, algebraMap C (RatFunc M) a = RatFunc.C (algebraMap C M a))
    (hfg : (⊤ : IntermediateField C M).FG)
    {r : ℕ} (hr : r ≤ 2) (y : Fin r → RatFunc M)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range y)) (RatFunc M)) :
    Tree322.Thin C M := by
  have htw := IsScalarTower.of_algebraMap_eq (R := C) (S := M) (A := RatFunc M)
    (fun a => by rw [ht, RatFunc.algebraMap_eq_C])
  have : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range y)) (RatFunc M) :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hdim : Algebra.trdeg C M ≤ 1 := by
    apply Cardinal.add_one_le_add_one_iff.mp
    calc
      Algebra.trdeg C M + 1 ≤ Algebra.trdeg C M + Algebra.trdeg M (RatFunc M) :=
        (add_le_add_right) (Cardinal.one_le_iff_pos.mpr (trdeg_pos M (RatFunc M))) _
      _ = Algebra.trdeg C (RatFunc M) := trdeg_add_eq C M
      _ ≤ Cardinal.mk (Set.range y) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk C (Set.range y)
      _ ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
      _ = (r : Cardinal) := by simp
      _ ≤ 1 + 1 := by exact_mod_cast hr
  intro c hc
  have hi : AlgebraicIndependent C (fun _ : Unit => c) :=
    algebraicIndependent_unique_type_iff.mpr hc
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hdim)
  have he : Set.range (fun _ : Unit => c) = {c} := by ext x; simp [eq_comm]
  have : Algebra.IsAlgebraic (IntermediateField.adjoin C {c}) M := by
    rw [← he]
    exact hb.isAlgebraic_field
  have : Algebra.EssFiniteType C M := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType (IntermediateField.adjoin C {c}) M := .of_comp C _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
end Param322
namespace Param322
open Polynomial IntermediateField
variable {C M : Type} [Field C] [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param_emb_ne_C (p : M[X]) (hp : 0 < p.natDegree) :
    ¬ ∃ c : M, Tree322.emb p = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have he : p = Polynomial.C c := RatFunc.algebraMap_injective M hc
  rw [he, natDegree_C] at hp
  exact (lt_irrefl _ hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param_finite_of_contains {N : Type} [Field N] [Algebra N (RatFunc M)]
    (U : IntermediateField N (RatFunc M)) (hu : ∀ m : M, RatFunc.C m ∈ U)
    (p : M[X]) (hp : 0 < p.natDegree) (hm : Tree322.emb p ∈ U) :
    FiniteDimensional U (RatFunc M) := by
  let E : IntermediateField M (RatFunc M) := U.toSubfield.toIntermediateField hu
  have hE : E ≠ ⊥ := by
    intro he
    have h : Tree322.emb p ∈ E := hm
    rw [he, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact param_emb_ne_C p hp ⟨c, hc.symm⟩
  exact (PowerBasis.ofAdjoinSimpleEqTop
    (RatFunc.IntermediateField.isAlgebraic_X hE).isIntegral
    (RatFunc.IntermediateField.adjoin_X E)).finite
variable [Algebra C M] [Algebra C (RatFunc M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param_transcendental
    (ht : ∀ a : C, algebraMap C (RatFunc M) a = RatFunc.C (algebraMap C M a))
    (P : Fin 4 → M[X]) (hp : Tree322.climbs P) :
    ∃ i, Transcendental C (Tree322.emb (P i)) := by
  have hT := IsScalarTower.of_algebraMap_eq (S := M) ht
  obtain ⟨i, hi⟩ := hp
  exact ⟨i, Transcendental.of_tower_top C
    (RatFunc.transcendental_of_ne_C _ (param_emb_ne_C (P i) hi))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param_finite
    (ht : ∀ a : C, algebraMap C (RatFunc M) a = RatFunc.C (algebraMap C M a))
    (P : Fin 4 → M[X]) (hp : Tree322.climbs P)
    (S : Set M) (hs : S.Finite) (hg : IntermediateField.adjoin C S = ⊤)
    (ha : ∀ c ∈ S, IsAlgebraic (IntermediateField.adjoin C (Set.range (Tree322.emb ∘ P)))
      (RatFunc.C c)) :
    FiniteDimensional (IntermediateField.adjoin C (Set.range (Tree322.emb ∘ P)))
      (RatFunc M) := by
  let K := IntermediateField.adjoin C (Set.range (Tree322.emb ∘ P))
  let U := IntermediateField.adjoin K (RatFunc.C '' S)
  have : Finite (RatFunc.C '' S) := (hs.image RatFunc.C).to_subtype
  have : FiniteDimensional K U := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨c, hc, rfl⟩
    exact (ha c hc).isIntegral
  have hKU : ∀ x ∈ K, x ∈ U := fun x hx => U.algebraMap_mem ⟨x, hx⟩
  have hC : ∀ a : C, RatFunc.C (algebraMap C M a) ∈ U := by
    intro a
    rw [← ht]
    exact hKU _ (K.algebraMap_mem a)
  let V : IntermediateField C M :=
    (U.toSubfield.comap (RatFunc.C : M →+* RatFunc M)).toIntermediateField
      (fun a => Subfield.mem_comap.mpr (hC a))
  have hV : IntermediateField.adjoin C S ≤ V := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro c hc
    exact IntermediateField.subset_adjoin K (RatFunc.C '' S) ⟨c, hc, rfl⟩
  rw [hg] at hV
  have hu : ∀ m : M, RatFunc.C m ∈ U := fun m => hV (IntermediateField.mem_top (x := m))
  obtain ⟨i, hi⟩ := hp
  have : FiniteDimensional U (RatFunc M) :=
    param_finite_of_contains U hu (P i) hi
      (hKU _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  exact FiniteDimensional.trans K U (RatFunc M)
end Param322
namespace Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algebraic_over_selected_of_finite {C L : Type} [Field C] [Field L] [Algebra C L]
    (x : Fin 4 → L) {r : ℕ} (z : Fin r → Fin 4)
    (hf : FiniteDimensional (IntermediateField.adjoin C (Set.range x)) L)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range (x ∘ z))) (x i)) :
    Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range (x ∘ z))) L := by
  refine ⟨fun a ↦ ?_⟩
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x) ?_ ?_
  · rintro _ ⟨⟨i, rfl⟩, _⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (h i)
  · exact IntermediateField.isAlgebraic_adjoin_iff.mp
      (IsAlgebraic.of_finite (IntermediateField.adjoin C (Set.range x)) a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinates_algebraic_over_basis {k F : Type} [Field k] [Field F] [Algebra k F]
    (x : Fin 4 → F) {r : ℕ} (z : Fin r → Fin 4)
    (h : IsTranscendenceBasis k (x ∘ z)) :
    ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range (x ∘ z))) (x i) :=
  fun i ↦ h.isAlgebraic_field.1 (x i)
end Param322
namespace Param322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffFieldRatEmbedding {C M E : Type} [Field C] [Field M] [Field E]
    [Algebra C M] [Algebra C E] [Algebra C (RatFunc M)] [Algebra C (RatFunc E)]
    (hM : ∀ c : C, algebraMap C (RatFunc M) c = RatFunc.C (algebraMap C M c))
    (hE : ∀ c : C, algebraMap C (RatFunc E) c = RatFunc.C (algebraMap C E c))
    (f : M →ₐ[C] E) :
    ∃ i : RatFunc M →ₐ[C] RatFunc E,
      (∀ a : M, i (RatFunc.C a) = RatFunc.C (f a)) ∧
      ∀ p : M[X], i (Tree322.emb p) = Tree322.emb (p.map f.toRingHom) := by
  let g : M[X] →+* RatFunc E := Tree322.emb.comp (Polynomial.mapRingHom f.toRingHom)
  have hg : Function.Injective g :=
    (RatFunc.algebraMap_injective E).comp (Polynomial.map_injective f.toRingHom f.injective)
  have hden := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective g hg
  let j := RatFunc.liftRingHom g hden
  have hj (a : M) : j (RatFunc.C a) = RatFunc.C (f a) := by
    rw [show j = RatFunc.liftRingHom g hden from rfl, RatFunc.liftRingHom_C]
    change Tree322.emb ((Polynomial.C a).map f.toRingHom) = _
    rw [Polynomial.map_C]
    rfl
  have hcomm (c : C) : j (algebraMap C (RatFunc M) c) = algebraMap C (RatFunc E) c := by
    rw [hM, hE, hj, f.commutes]
  exact ⟨{ j with commutes' := hcomm }, hj, fun p => RatFunc.liftRingHom_algebraMap g hden p⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descendCoefficients {C E : Type} [Field C] [Field E] [Algebra C E]
    [Algebra C (RatFunc E)]
    (ht : ∀ c : C, algebraMap C (RatFunc E) c = RatFunc.C (algebraMap C E c))
    (P : Fin 4 → E[X]) (hp : Tree322.climbs P) (S : Set E) (hS : S.Finite)
    (hc : ∀ i n, (P i).coeff n ∈ S) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra C M) (_ : Algebra C (RatFunc M))
      (i : RatFunc M →ₐ[C] RatFunc E) (T : Set M) (P' : Fin 4 → M[X]),
      (∀ c : C, algebraMap C (RatFunc M) c = RatFunc.C (algebraMap C M c)) ∧
      T.Finite ∧ IntermediateField.adjoin C T = ⊤ ∧
      (∀ a ∈ T, ∃ b ∈ S, i (RatFunc.C a) = RatFunc.C b) ∧
      Tree322.climbs P' ∧ ∀ j, i (Tree322.emb (P' j)) = Tree322.emb (P j) := by
  let M := IntermediateField.adjoin C S
  letI : Algebra C (RatFunc M) := (RatFunc.C.comp (algebraMap C M)).toAlgebra
  have hM (c : C) : algebraMap C (RatFunc M) c = RatFunc.C (algebraMap C M c) := rfl
  obtain ⟨i, hi, hiP⟩ := coeffFieldRatEmbedding hM ht M.val
  let T : Set M := Subtype.val ⁻¹' S
  have hsub : S ⊆ Set.range (Subtype.val : M → E) :=
    fun b hb => ⟨⟨b, IntermediateField.subset_adjoin C S hb⟩, rfl⟩
  have himg : Subtype.val '' T = S := Set.image_preimage_eq_of_subset hsub
  have htop : IntermediateField.adjoin C T = ⊤ := by
    apply IntermediateField.lift_injective M
    rw [IntermediateField.lift_adjoin, himg, IntermediateField.lift_top]
  have hpoly (j : Fin 4) : ∃ q : M[X], q.map M.val.toRingHom = P j := by
    apply (Polynomial.mem_lifts (P j)).mp
    exact (Polynomial.lifts_iff_coeff_lifts (P j)).mpr fun n => hsub (hc j n)
  choose P' hP' using hpoly
  refine ⟨M, inferInstance, inferInstance, inferInstance, i, T, P', hM,
    hS.preimage Subtype.val_injective.injOn, htop, fun a ha => ⟨a.val, ha, hi a⟩, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hp
    refine ⟨j, ?_⟩
    rw [← hP' j, Polynomial.natDegree_map_eq_of_injective M.val.toRingHom.injective] at hj
    exact hj
  · intro j
    rw [hiP, hP']
end Param322
namespace Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull_adjoin_algebraic {k C L H : Type} [Field k] [Field C] [Field L] [Field H]
    [Algebra k H] [Algebra C L] (i : L →+* H) (Y : Set L) (T : Set H)
    (hk : ∀ a : k, algebraMap k H a ∈ Set.range (i.comp (algebraMap C L)))
    (hT : T ⊆ Set.range (i.comp (algebraMap C L))) (x : L)
    (h : IsAlgebraic (IntermediateField.adjoin k (i '' Y ∪ T)) (i x)) :
    IsAlgebraic (IntermediateField.adjoin C Y) x := by
  let A := IntermediateField.adjoin C Y
  let B := IntermediateField.adjoin k (i '' Y ∪ T)
  let f := i.comp (algebraMap A L)
  have hC : Set.range (i.comp (algebraMap C L)) ⊆ f.fieldRange := by
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap C A a, rfl⟩
  have hle : B.toSubfield ≤ f.fieldRange := by
    apply IntermediateField.adjoin_le_subfield k (i '' Y ∪ T)
    · rintro _ ⟨a, rfl⟩
      exact hC (hk a)
    · refine Set.union_subset ?_ (hT.trans hC)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, IntermediateField.subset_adjoin C Y hy⟩, rfl⟩
  let j : B →+* A := f.rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion hle)
  have hcomp : f.comp j = algebraMap B H := by
    apply RingHom.ext
    intro b
    exact f.rangeRestrictFieldEquiv_apply_symm_apply (Subfield.inclusion hle b)
  obtain ⟨p, hp, hroot⟩ := h
  refine ⟨p.map j, (Polynomial.map_ne_zero_iff j.injective).mpr hp, i.injective ?_⟩
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
  change p.eval₂ (f.comp j) (i x) = 0
  rw [hcomp]
  exact hroot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_adjoin_algebraic {k F H : Type} [Field k] [Field F] [Field H]
    [Algebra k F] [Algebra k H] (i : F →ₐ[k] H) (Y : Set F) (x : F)
    (h : IsAlgebraic (IntermediateField.adjoin k Y) x) :
    IsAlgebraic (IntermediateField.adjoin k (i '' Y)) (i x) := by
  rw [← IntermediateField.adjoin_map]
  let e := (IntermediateField.adjoin k Y).equivMap i
  exact h.ringHom_of_comp_eq e i e.injective rfl
end Param322
namespace Geo322.Safe
open Filter
section Transfer
variable {F K : Type} [Field F] [Field K] (u : Ultrafilter ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mapGerms (φ : F →+* K) : Germ (u : Filter ℕ) F →+* Germ (u : Filter ℕ) K where
  toFun := Germ.map φ
  map_zero' := by
    change ((φ 0 : K) : Germ (u : Filter ℕ) K) = ((0 : K) : Germ (u : Filter ℕ) K)
    rw [map_zero]
  map_one' := by
    change ((φ 1 : K) : Germ (u : Filter ℕ) K) = ((1 : K) : Germ (u : Filter ℕ) K)
    rw [map_one]
  map_add' a b := by
    refine Germ.inductionOn₂ a b ?_
    intro f g
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add φ (f n) (g n))
  map_mul' a b := by
    refine Germ.inductionOn₂ a b ?_
    intro f g
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul φ (f n) (g n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mapGerms_splits (φ : F →+* K) (h : SplitsConics φ) :
    SplitsConics (mapGerms u φ) := by
  intro a b c d e g
  have hs : Function.Surjective (Germ.coeRingHom (u : Filter ℕ) (R := F)) :=
    fun w => Germ.inductionOn w fun f => ⟨f, rfl⟩
  obtain ⟨A, rfl⟩ := hs a
  obtain ⟨B, rfl⟩ := hs b
  obtain ⟨C, rfl⟩ := hs c
  obtain ⟨D, rfl⟩ := hs d
  obtain ⟨E, rfl⟩ := hs e
  obtain ⟨G, rfl⟩ := hs g
  choose X Y Z hw using fun n => h (A n) (B n) (C n) (D n) (E n) (G n)
  refine ⟨↑X, ↑Y, ↑Z, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨hx, hy, hz⟩ := hn
    have ex : ∀ᶠ n in u, X n = 0 := Germ.coe_eq.mp hx
    have ey : ∀ᶠ n in u, Y n = 0 := Germ.coe_eq.mp hy
    have ez : ∀ᶠ n in u, Z n = 0 := Germ.coe_eq.mp hz
    obtain ⟨n, hx, hy, hz⟩ := (ex.and (ey.and ez)).exists
    exact (hw n).1.elim (· hx) fun h' => h'.elim (· hy) (· hz)
  · change (↑(fun n => φ (A n) * X n ^ 2 + φ (B n) * Y n ^ 2 + φ (C n) * Z n ^ 2 +
        φ (D n) * X n * Y n + φ (E n) * X n * Z n + φ (G n) * Y n * Z n) :
        Germ (u : Filter ℕ) K) = ↑(fun _ : ℕ => (0 : K))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (hw n).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_germ_embedding {L : Type} [Field L] (h : Safe F)
    (e : L →+* Germ (u : Filter ℕ) F) : Safe L := by
  obtain ⟨K, _, _, φ, hf, hs⟩ := h
  letI : CharZero (Germ (u : Filter ℕ) K) :=
    ⟨fun {m n} h => Nat.cast_injective (show (m : K) = n from Germ.const_inj.mp h)⟩
  refine ⟨Germ (u : Filter ℕ) K, inferInstance, inferInstance, (mapGerms u φ).comp e,
    ultraFree u hf, ?_⟩
  exact fun a b c d g k => mapGerms_splits u φ hs (e a) (e b) (e c) (e d) (e g) (e k)
end Transfer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rationalGerm (F : Type) [Field F] [CharZero F] :
    RatFunc F →+* Germ (hyperfilter ℕ : Filter ℕ) F := by
  let ev : Polynomial F →+* (ℕ → F) := RingHom.pi fun n => Polynomial.evalRingHom (n : F)
  refine RatFunc.liftRingHom ((Germ.coeRingHom _).comp ev) ?_
  intro p hp
  apply Submonoid.mem_comap.mpr
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have ht : Set.Finite {n : ℕ | p.IsRoot (n : F)} :=
    (Polynomial.finite_setOfPred_isRoot (nonZeroDivisors.ne_zero hp)).preimage
      (Nat.cast_injective (R := F)).injOn
  exact ht.notMem_hyperfilter (Germ.coe_eq.mp h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoin_one {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    (h : Safe F) (x : L) (hx : Transcendental F x)
    (hg : IntermediateField.adjoin F {x} = ⊤) : Safe L := by
  let e : RatFunc F ≃ₐ[F] L := (RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hg).trans IntermediateField.topEquiv)
  exact of_germ_embedding (hyperfilter ℕ) h ((rationalGerm F).comp e.symm.toRingEquiv.toRingHom)
end Geo322.Safe
namespace Geo322.Safe
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_embedding {F L : Type} [Field F] [Field L] (h : Geo322.Safe L)
    (i : F →+* L) : Geo322.Safe F := by
  obtain ⟨K, _, _, φ, hf, hs⟩ := h
  exact ⟨K, inferInstance, inferInstance, φ.comp i, hf,
    fun a b c d e g => hs (i a) (i b) (i c) (i d) (i e) (i g)⟩
end Geo322.Safe
namespace Param322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe_adjoin_transcendental {F H : Type} [Field F] [Field H] [CharZero F]
    [Algebra F H] (h : Geo322.Safe F) (a : H) (ha : Transcendental F a) :
    Geo322.Safe (adjoin F {a}) := by
  refine h.adjoin_one (AdjoinSimple.gen F a) ?_ ?_
  · exact fun h' => ha (h'.algHom (adjoin F {a}).val)
  · apply lift_injective (adjoin F {a})
    rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_safe_subset {k H : Type} [Field k] [Field H] [CharZero k] [Algebra k H]
    (Y S : Set H) (hs : S.Finite) (hf : Geo322.Safe (adjoin k Y)) :
    ∃ T : Set H, T ⊆ S ∧ Geo322.Safe (adjoin k (Y ∪ T)) ∧
      ∀ a ∈ S, IsAlgebraic (adjoin k (Y ∪ T)) a := by
  let A : Set (Set H) := {T | T ⊆ S ∧ Geo322.Safe (adjoin k (Y ∪ T))}
  have hfin : A.Finite := hs.powerset.subset fun _ h => h.1
  have hne : A.Nonempty := by
    refine ⟨∅, Set.empty_subset S, ?_⟩
    rw [Set.union_empty]
    exact hf
  obtain ⟨T, ⟨hT, hSafe⟩, hmax⟩ := hfin.exists_maximal hne
  refine ⟨T, hT, hSafe, ?_⟩
  intro a ha
  by_contra htrans
  let U := adjoin k (Y ∪ T)
  let _ : CharZero U := charZero_of_injective_algebraMap (algebraMap k U).injective
  have hmore : T ∪ {a} ∈ A := by
    refine ⟨Set.union_subset hT (Set.singleton_subset_iff.mpr ha), ?_⟩
    rw [← Set.union_assoc, ← adjoin_adjoin_left]
    exact safe_adjoin_transcendental hSafe a htrans
  have hat : a ∈ T := hmax hmore Set.subset_union_left (Or.inr rfl)
  exact htrans (isAlgebraic_algebraMap (A := H) (⟨a, subset_adjoin k (Y ∪ T) (Or.inr hat)⟩ : U))
end Param322
namespace Param322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_safe_constants {k E : Type} [Field k] [Field E] [CharZero k]
    [Algebra k E] [Algebra k (RatFunc E)]
    (ht : ∀ a : k, algebraMap k (RatFunc E) a = RatFunc.C (algebraMap k E a))
    (Y : Set (RatFunc E)) (S : Set E) (hs : S.Finite) (hy : Geo322.Safe (adjoin k Y)) :
    ∃ (T : Set E) (D : IntermediateField k E), D = adjoin k T ∧
      Geo322.Safe (adjoin k (Y ∪ RatFunc.C '' T)) ∧
      (∀ c ∈ S, IsAlgebraic (adjoin k (Y ∪ RatFunc.C '' T)) (RatFunc.C c)) ∧
      (∀ d : D, RatFunc.C d.val ∈ adjoin k (Y ∪ RatFunc.C '' T)) := by
  obtain ⟨R, hR, hsafe, halg⟩ :=
    exists_safe_subset Y (RatFunc.C '' S) (hs.image RatFunc.C) hy
  let T := S ∩ RatFunc.C ⁻¹' R
  have heq : RatFunc.C '' T = R := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy'
      obtain ⟨x, hx, rfl⟩ := hR hy'
      exact ⟨x, ⟨hx, hy'⟩, rfl⟩
  refine ⟨T, adjoin k T, rfl, ?_, ?_, ?_⟩
  · rw [heq]
    exact hsafe
  · rw [heq]
    exact fun c hc => halg _ ⟨c, hc, rfl⟩
  · let f : E →ₐ[k] RatFunc E :=
      { toRingHom := RatFunc.C, commutes' := fun a => (ht a).symm }
    let U := adjoin k (Y ∪ RatFunc.C '' T)
    have hle : adjoin k T ≤ U.comap f := by
      apply adjoin_le_iff.mpr
      intro t ht'
      exact subset_adjoin k (Y ∪ RatFunc.C '' T) (Or.inr ⟨t, ht', rfl⟩)
    exact fun d => hle d.property
end Param322
namespace Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed_of_aeval_iff {k F H : Type} [Field k] [Field F] [Field H]
    [Algebra k F] [Algebra k H] (x : Fin 4 → F) (y : Fin 4 → H)
    (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hk : ∀ q : MvPolynomial (Fin 4) k, MvPolynomial.aeval x q = 0 ↔
      MvPolynomial.aeval y q = 0) :
    ∃ e : F →ₐ[k] H, ∀ i, e (x i) = y i := by
  let f : MvPolynomial (Fin 4) k →ₐ[k] F := MvPolynomial.aeval x
  let g : MvPolynomial (Fin 4) k →ₐ[k] H := MvPolynomial.aeval y
  have hfg : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro q hq
    apply (hk q).mp
    exact congrArg (fun z : f.range => (z : F)) (RingHom.mem_ker.mp hq)
  let u : f.range →ₐ[k] H :=
    AlgHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective g hfg
  have hu (q) : u (f.rangeRestrict q) = g q :=
    AlgHom.liftOfSurjective_apply _ _ _ _ q
  have hi : Function.Injective u := by
    intro a b hab
    obtain ⟨p, rfl⟩ := f.rangeRestrict_surjective a
    obtain ⟨q, rfl⟩ := f.rangeRestrict_surjective b
    rw [hu, hu] at hab
    apply Subtype.ext
    change f p = f q
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (hk (p - q)).mpr
    change g (p - q) = 0
    rw [map_sub, hab, sub_self]
  letI : IsFractionRing f.range F := by
    refine IsFractionRing.of_field _ _ fun t => ?_
    have ht : t ∈ IntermediateField.adjoin k (Set.range x) := by
      rw [hx]
      trivial
    obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_range_iff k x t).mp ht
    exact ⟨f.rangeRestrict p, f.rangeRestrict q, h⟩
  refine ⟨IsFractionRing.liftAlgHom (g := u) hi, ?_⟩
  intro i
  let q : MvPolynomial (Fin 4) k := MvPolynomial.X i
  have hfq : algebraMap f.range F (f.rangeRestrict q) = x i :=
    MvPolynomial.aeval_X (R := k) x i
  rw [← hfq, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (hu q).trans (MvPolynomial.aeval_X (R := k) y i)
end Param322
namespace Param322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relations_emb_iff {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Algebra k (RatFunc E)]
    (ht : ∀ c : k, algebraMap k (RatFunc E) c = RatFunc.C (algebraMap k E c))
    (x : Fin 4 → F) (P : Fin 4 → E[X])
    (h0 : ∀ i, (P i).eval 0 = algebraMap F E (x i))
    (hq : ∀ q : MvPolynomial (Fin 4) k,
      MvPolynomial.aeval x q = 0 → MvPolynomial.aeval P q = 0) :
    ∀ q : MvPolynomial (Fin 4) k, MvPolynomial.aeval x q = 0 ↔
      MvPolynomial.aeval (Tree322.emb ∘ P) q = 0 := by
  have hC : Tree322.emb.comp (algebraMap k E[X]) = algebraMap k (RatFunc E) :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, Polynomial.algebraMap_apply, ht]
      exact RatFunc.algebraMap_C _
  let ev : E[X] →ₐ[k] E :=
    { Polynomial.evalRingHom (0 : E) with
      commutes' := fun c => by
        change (algebraMap k E[X] c).eval 0 = algebraMap k E c
        rw [Polynomial.algebraMap_apply, Polynomial.eval_C] }
  have hev : (fun i => ev (P i)) = algebraMap F E ∘ x := funext h0
  intro q
  have hi : Tree322.emb (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (Tree322.emb ∘ P) q := by
    rw [MvPolynomial.map_aeval, hC]
    rfl
  rw [← hi, map_eq_zero_iff Tree322.emb (RatFunc.algebraMap_injective E)]
  refine ⟨hq q, fun h => ?_⟩
  apply (MvPolynomial.aeval_algebraMap_eq_zero_iff E x q).mp
  rw [← hev, ← MvPolynomial.comp_aeval_apply P ev, h, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_C_of_not_climbs {F E : Type} [Field F] [Field E] [Algebra F E]
    (x : Fin 4 → F) (P : Fin 4 → E[X])
    (h0 : ∀ i, (P i).eval 0 = algebraMap F E (x i))
    (hn : ¬ Tree322.climbs P) :
    ∀ i, P i = Polynomial.C (algebraMap F E (x i)) := by
  intro i
  have h : (P i).natDegree ≤ 0 := le_of_not_gt (fun h => hn ⟨i, h⟩)
  rw [← h0 i, ← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.eq_C_of_natDegree_le_zero h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_coeff_set {E : Type} [Field E] (P : Fin 4 → E[X]) :
    ∃ S : Set E, S.Finite ∧ ∀ i n, (P i).coeff n ∈ S :=
  ⟨⋃ i, Set.range (P i).coeff, Set.finite_iUnion fun i => (P i).finite_range_coeff,
    fun i n => Set.mem_iUnion.mpr ⟨i, n, rfl⟩⟩
end Param322
namespace Param322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe_algebraic_sum_of_family {k F E : Type} [Field k] [Field F] [Field E]
    [CharZero k] [CharZero F] [CharZero E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Algebra k (RatFunc E)]
    (ht : ∀ c : k, algebraMap k (RatFunc E) c = RatFunc.C (algebraMap k E c))
    (x : Fin 4 → F) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hsafe : Geo322.Safe F) {r : ℕ} (z : Fin r → Fin 4)
    (hz : IsTranscendenceBasis k (x ∘ z))
    (n : k) (hsum : (∑ i, x i ^ 4) = algebraMap k F n)
    (P : Fin 4 → E[X])
    (h0 : ∀ i, (P i).eval 0 = algebraMap F E (x i))
    (hq : ∀ q : MvPolynomial (Fin 4) k,
      MvPolynomial.aeval x q = 0 → MvPolynomial.aeval P q = 0) :
    let y := Tree322.emb ∘ P
    Geo322.Safe (IntermediateField.adjoin k (Set.range y)) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range (y ∘ z))) (y i)) ∧
      (∑ i, y i ^ 4) = algebraMap k (RatFunc E) n := by
  intro y
  obtain ⟨e, he⟩ := embed_of_aeval_iff x y hx (relations_emb_iff ht x P h0 hq)
  have heq : e ∘ x = y := funext he
  have hrange : e.fieldRange = IntermediateField.adjoin k (Set.range y) := by
    rw [AlgHom.fieldRange_eq_map, ← hx, IntermediateField.adjoin_map, ← Set.range_comp, heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    exact hsafe.of_embedding e.equivFieldRange.symm.toAlgHom.toRingHom
  · intro i
    have ha := push_adjoin_algebraic e (Set.range (x ∘ z)) (x i)
      (coordinates_algebraic_over_basis x z hz i)
    have hev : e ∘ (x ∘ z) = y ∘ z := funext fun j => he (z j)
    rw [← Set.range_comp, hev, he] at ha
    exact ha
  · simpa only [map_sum, map_pow, he, AlgHom.commutes] using congrArg e hsum
end Param322
namespace Param322
open Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NoFamily : Prop :=
  ∀ (D C M : Type) [Field D] [Field C] [Field M]
    [CharZero D] [CharZero C] [CharZero M] [IsAlgClosed C]
    [Algebra D C] [Algebra.IsAlgebraic D C] [Algebra C M]
    [Algebra C (RatFunc M)] [Algebra D (RatFunc M)]
    (_ : ∀ d : D, algebraMap D (RatFunc M) d = algebraMap C (RatFunc M) (algebraMap D C d))
    (_ : ∀ a:C, algebraMap C (RatFunc M) a = RatFunc.C (algebraMap C M a))
    (P : Fin 4 → Polynomial M),
    climbs P → Thin C M →
    FiniteDimensional (IntermediateField.adjoin C (Set.range (emb ∘ P))) (RatFunc M) →
    Geo322.Safe (IntermediateField.adjoin D (Set.range (emb ∘ P))) →
    ∀ n : C, (∑ i, emb (P i) ^ 4) = algebraMap C (RatFunc M) n → False
end Param322
namespace Param322
open Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noFamily_of_selected (hf : NoFamily)
    (D C M : Type) [Field D] [Field C] [Field M]
    [CharZero D] [CharZero C] [CharZero M] [IsAlgClosed C]
    [Algebra D C] [Algebra.IsAlgebraic D C] [Algebra C M]
    [Algebra C (RatFunc M)] [Algebra D (RatFunc M)]
    (hcomp : ∀ d : D, algebraMap D (RatFunc M) d = algebraMap C (RatFunc M) (algebraMap D C d))
    (ht : ∀ a : C, algebraMap C (RatFunc M) a = RatFunc.C (algebraMap C M a))
    (P : Fin 4 → Polynomial M) (hp : climbs P)
    (S : Set M) (hs : S.Finite) (hg : IntermediateField.adjoin C S = ⊤)
    (ha : ∀ c ∈ S, IsAlgebraic (IntermediateField.adjoin C (Set.range (emb ∘ P)))
      (RatFunc.C c))
    {r : ℕ} (hr : r ≤ 2) (z : Fin r → Fin 4)
    (hz : ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range ((emb ∘ P) ∘ z)))
      (emb (P i)))
    (safe : Geo322.Safe (IntermediateField.adjoin D (Set.range (emb ∘ P))))
    (n : C) (hsum : (∑ i, emb (P i) ^ 4) = algebraMap C (RatFunc M) n) :
    False := by
  have hfin := param_finite ht P hp S hs hg ha
  have halg := algebraic_over_selected_of_finite (C := C) (emb ∘ P) z hfin hz
  have hfg : (⊤ : IntermediateField C M).FG :=
    IntermediateField.fg_def.mpr ⟨S, hs, hg⟩
  have hthin := thin_of_ratFunc_algebraic ht hfg hr ((emb ∘ P) ∘ z) halg
  exact hf D C M hcomp ht P hp hthin hfin safe n hsum
end Param322
namespace Param322
open Set Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_adjoin_safe {k D L H : Type} [Field k] [Field D] [Field L] [Field H]
    [Algebra k H] [Algebra D L] (i : L →+* H) (Y : Set L) (T : Set H)
    (h : Geo322.Safe (IntermediateField.adjoin k (i '' Y ∪ T)))
    (hd : ∀ d : D, i (algebraMap D L d) ∈ IntermediateField.adjoin k (i '' Y ∪ T)) :
    Geo322.Safe (IntermediateField.adjoin D Y) := by
  let V := IntermediateField.adjoin D Y
  let U := IntermediateField.adjoin k (i '' Y ∪ T)
  have hm : ∀ a ∈ V, i a ∈ U := by
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => exact IntermediateField.subset_adjoin k _ (Or.inl (mem_image_of_mem i ha))
    | algebraMap a => exact hd a
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact U.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact U.inv_mem hx
  exact h.of_embedding ((i.comp (algebraMap V L)).codRestrict U.toSubfield (fun a => hm a a.property))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduce_constants (hf : NoFamily) {k E : Type} [Field k] [Field E]
    [Algebra k (RatFunc E)] (D C : Type) [Field D] [Field C] [CharZero D] [CharZero C]
    [Algebra D C] [Algebra.IsAlgebraic D C] [IsAlgClosed C]
    [Algebra C E] [Algebra C (RatFunc E)]
    (ht : ∀ c:C, algebraMap C (RatFunc E) c = RatFunc.C (algebraMap C E c))
    (P : Fin 4 → Polynomial E) (hp : climbs P)
    (S : Set E) (hs : S.Finite) (hS : ∀ i n, (P i).coeff n ∈ S)
    (T : Set (RatFunc E)) (hk : ∀ a : k, algebraMap k (RatFunc E) a ∈ range (algebraMap C (RatFunc E)))
    (hT : T ⊆ range (algebraMap C (RatFunc E)))
    (h : Geo322.Safe (IntermediateField.adjoin k (range (emb ∘ P) ∪ T)))
    (hd : ∀ d : D, algebraMap C (RatFunc E) (algebraMap D C d) ∈
        IntermediateField.adjoin k (range (emb ∘ P) ∪ T))
    (ha : ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin k (range (emb ∘ P) ∪ T)) (RatFunc.C a))
    {r : ℕ} (hr : r ≤ 2) (z : Fin r → Fin 4)
    (hz : ∀ i, IsAlgebraic (IntermediateField.adjoin k (range ((emb ∘ P) ∘ z))) (emb (P i)))
    (n : k) (hsum : (∑ i, emb (P i) ^ 4) = algebraMap k (RatFunc E) n) :
    False := by
  obtain ⟨M, _, _, _, i, U, Q, hM, hU, hg, hi, hQ, hq⟩ := descendCoefficients ht P hp S hs hS
  let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap C M).injective
  let _ : Algebra D (RatFunc M) :=
    ((algebraMap C (RatFunc M)).comp (algebraMap D C)).toAlgebra
  have ie : i.toRingHom.comp (algebraMap C (RatFunc M)) = algebraMap C (RatFunc E) :=
    RingHom.ext i.commutes
  have iq : i.toRingHom '' range (emb ∘ Q) = range (emb ∘ P) := by
    rw [← range_comp]
    exact congrArg range (funext hq)
  have iz : i.toRingHom '' range ((emb ∘ Q) ∘ z) = range ((emb ∘ P) ∘ z) := by
    rw [← range_comp]
    exact congrArg range (funext (fun a => hq (z a)))
  obtain ⟨c,hc⟩ := hk n
  refine noFamily_of_selected hf D C M (fun _ => rfl) hM Q hQ U hU hg ?_ hr z ?_ ?_ c ?_
  · intro a h
    obtain ⟨b,hb,hb'⟩ := hi a h
    refine pull_adjoin_algebraic i.toRingHom _ T (by rw [ie]; exact hk)
      (by rw [ie]; exact hT) _ ?_
    rw [iq, show i.toRingHom (RatFunc.C a) = _ from hb']
    exact ha b hb
  · intro a
    refine pull_adjoin_algebraic i.toRingHom _ ∅ (k := k) (by rw [ie]; exact hk)
      (empty_subset _) _ ?_
    rw [iz, union_empty, show i.toRingHom (emb (Q a)) = _ from hq a]
    exact hz a
  · refine small_adjoin_safe (k := k) i.toRingHom _ T ?_ ?_
    · rw [iq]
      exact h
    intro d
    rw [iq]
    change i (algebraMap C (RatFunc M) (algebraMap D C d)) ∈ _
    rw [i.commutes]
    exact hd d
  · apply i.injective
    change i (∑ j, emb (Q j) ^ 4) = i (algebraMap C (RatFunc M) c)
    rw [map_sum, i.commutes, hc]
    simp only [map_pow, hq]
    exact hsum
end Param322
namespace Param322
open Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_climb (hf : NoFamily) {k F E : Type} [Field k] [Field F] [Field E]
    [CharZero k] [CharZero F] [IsAlgClosed E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    (x : Fin 4 → F) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hsafe : Geo322.Safe F) {r : ℕ} (hr : r ≤ 2) (z : Fin r → Fin 4)
    (hz : IsTranscendenceBasis k (x ∘ z))
    (n : k) (hsum : (∑ i, x i ^ 4) = algebraMap k F n)
    (P : Fin 4 → Polynomial E)
    (h0 : ∀ i, (P i).eval 0 = algebraMap F E (x i))
    (hq : ∀ q : MvPolynomial (Fin 4) k,
      MvPolynomial.aeval x q = 0 → MvPolynomial.aeval P q = 0) :
    ∀ i, P i = Polynomial.C (algebraMap F E (x i)) := by
  apply eq_C_of_not_climbs x P h0
  intro hp
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let _ : Algebra k (RatFunc E) := (RatFunc.C.comp (algebraMap k E)).toAlgebra
  have ht (a : k) : algebraMap k (RatFunc E) a = RatFunc.C (algebraMap k E a) := rfl
  obtain ⟨hY, hZ, hN⟩ := safe_algebraic_sum_of_family ht x hx hsafe z hz n hsum P h0 hq
  obtain ⟨S,hs,hS⟩ := exists_finite_coeff_set P
  obtain ⟨T,D,hD,hsf,ha,hd⟩ := exists_safe_constants ht _ S hs hY
  let C := algebraicClosure D E
  let _ : IsAlgClosed C := IsAlgClosure.isAlgClosed D
  let _ : Algebra C (RatFunc E) := (RatFunc.C.comp (algebraMap C E)).toAlgebra
  have ht' (a : C) : algebraMap C (RatFunc E) a = RatFunc.C (algebraMap C E a) := rfl
  refine reduce_constants hf D C ht' P hp S hs hS (RatFunc.C '' T) ?_ ?_ hsf ?_ ha hr z hZ n hN
  · intro a
    exact ⟨algebraMap D C (algebraMap k D a),rfl⟩
  · rintro _ ⟨t,m,rfl⟩
    have hm : t ∈ D := by rw [hD]; exact IntermediateField.subset_adjoin k T m
    exact ⟨algebraMap D C ⟨t,hm⟩,rfl⟩
  · exact hd
end Param322
namespace Curve322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R]
open scoped IntermediateField.algebraAdjoinAdjoin in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pole_adjoin {t : R} [Algebra.IsAlgebraic (IntermediateField.adjoin C {t}) R]
    (h : ∀ x : R, FinPart C t x → x ∈ IntermediateField.adjoin C {t}) :
    IntermediateField.adjoin C {t} = ⊤ := by
  apply top_unique
  intro x _
  have hx : IsAlgebraic (Algebra.adjoin C {t}) x :=
    (IsFractionRing.isAlgebraic_iff _ (IntermediateField.adjoin C {t}) R).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨c,hc,hi⟩ := hx.exists_integral_multiple
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval C t c
  have hf := finPart_den_integral C t _ hi
  have hm := h _ hf
  have hcp : (c : R) ∈ IntermediateField.adjoin C {t} := by
    rw [← hp]
    exact (IntermediateField.mem_adjoin_simple_iff C _).mpr ⟨p,1,by simp⟩
  have hcn : (c : R) ≠ 0 := fun h => hc (Subtype.ext h)
  change (c : R) * x ∈ _ at hm
  have hd := (IntermediateField.adjoin C {t}).div_mem hm hcp
  rwa [mul_div_cancel_left₀ _ hcn] at hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_exists [CharZero C] [IsAlgClosed C] (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R] (hn : Irrat C R) :
    ∃ h : R, h ≠ 0 ∧ Regular C b h := by
  let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap C R).injective
  obtain ⟨v,z,hv,hb2,hz,hmin,hother⟩ := exists_single_pole b hb
  rcases single_pole_or_separating_form b hb v z hv hb2 hz hmin hother with
    ⟨t,ht,hmin',hone⟩ | ⟨ℓ,hA,hB,hne⟩
  · have ht' : Transcendental C t := by
      intro ha
      have hm : t ∈ (⊥ : IntermediateField C R) := by
        rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C R),
          mem_algebraicClosure_iff]
        exact ha
      obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hm
      by_cases he : c = 0
      · norm_num [he] at ht
      exact (hv.2 c he).not_gt ht
    let _ := algebraic_change_generator b hb t ht'
    exact (hn ⟨t, ht', pole_adjoin (pole_cancel (algebraic_change_generator b hb)
      (constant_of_bounded b hb) v hv t ht hmin' hone)⟩).elim
  obtain ⟨h,h0,hFin,hInf⟩ := exists_curve_trace_form b hb ℓ hA hB hne
  exact ⟨h, h0, regular_of_trace b hb h hFin hInf⟩
end Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ac322.from_family (h : Param322.NoFamily) : Ac322.Rigidity := by
  intro k F _ _ _ _ _ _ u e x r hr z hz hg n _ hsum E _ _ _ _ _ P h0 hq
  exact Param322.no_climb h x hg (Geo322.safe_of_embedding u e) hr z hz n hsum P h0 hq
namespace Diff322
open Set
variable {H : Type} [Field H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pairOrbit (K : Set H) (B G : H) : Set (H × H) :=
  {p | ∃ σ : H ≃+* H, (∀ x ∈ K, σ x = x) ∧ p = (σ B, σ G)}
end Diff322
namespace Diff322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairOrbit_sum_mem {C M H : Type} [Field C] [Field M] [Field H]
    [CharZero H] [IsAlgClosed H] [Algebra M H] [Algebra C H]
    {t : H} [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    {K : Set H} (hK : K ⊆ (IntermediateField.adjoin M {t} : Set H))
    (B G : H) (S : Finset (H × H)) (hs : (S : Set (H × H)) = pairOrbit K B G)
    (τ : H ≃+* H) (hτ : ∀ a ∈ K, τ a ∈ K) (D : Derivation C H H)
    (hd : ∀ σ : H ≃ₐ[IntermediateField.adjoin M {t}] H, ∀ y, D (σ y) = σ (D y)) :
    (∑ p ∈ S, τ p.2 * D (τ p.1)) ∈ IntermediateField.adjoin M {t} := by
  let L := IntermediateField.adjoin M {t}
  letI : IsAlgClosure L H := ⟨inferInstance, inferInstance⟩
  suffices (∑ p ∈ S, τ p.2 * D (τ p.1)) ∈ Set.range (algebraMap L H) by
    obtain ⟨z, hz⟩ := this
    rw [← hz]
    exact z.property
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let ρ := (τ.trans σ.toRingEquiv).trans τ.symm
  have hρ (a : H) (ha : a ∈ K) : ρ a = a := by
    have e : σ (τ a) = τ a := σ.commutes (⟨τ a, hK (hτ a ha)⟩ : L)
    change τ.symm (σ (τ a)) = a
    rw [e, τ.symm_apply_apply]
  have perm (ω : H ≃+* H) (hω : ∀ a ∈ K, ω a = a) (p : H × H) (hp : p ∈ S) :
      (ω p.1, ω p.2) ∈ S := by
    rw [← Finset.mem_coe, hs] at hp ⊢
    obtain ⟨γ, hγ, rfl⟩ := hp
    exact ⟨γ.trans ω, fun a ha => (congrArg ω (hγ a ha)).trans (hω a ha), rfl⟩
  have hinv (a : H) (ha : a ∈ K) : ρ.symm a = a :=
    ρ.symm_apply_eq.mpr (hρ a ha).symm
  rw [map_sum]
  refine Finset.sum_nbij' (fun p => (ρ p.1, ρ p.2)) (fun p => (ρ.symm p.1, ρ.symm p.2))
    (perm ρ hρ) (perm ρ.symm hinv) ?_ ?_ ?_
  · intro p _
    simp
  · intro p _
    simp
  · intro p _
    have h (y : H) : τ (ρ y) = σ (τ y) := τ.apply_symm_apply _
    simp only [map_mul, h, hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairOrbit_exists_finset {k H : Type} [Field k] [Field H] [Algebra k H]
    [Algebra.IsAlgebraic k H] {K : Set H}
    (hK : Set.range (algebraMap k H) ⊆ K) (B G : H) :
    ∃ S : Finset (H × H), (S : Set (H × H)) = pairOrbit K B G := by
  have hf : (pairOrbit K B G).Finite := by
    refine (((minpoly k B).rootSet_finite H).prod ((minpoly k G).rootSet_finite H)).subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    let γ : H ≃ₐ[k] H := AlgEquiv.ofRingEquiv (f := σ)
      (fun x => hσ _ (hK ⟨x, rfl⟩))
    have h (y : H) : γ y ∈ (minpoly k y).rootSet H := by
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)),
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact ⟨h B, h G⟩
  exact ⟨hf.toFinset, hf.coe_toFinset⟩
end Diff322
namespace Diff322
variable {C H : Type} [Field C] [Field H] [Algebra C H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_chain_zero (t B : H) (Dt Db : Derivation C H H)
    (hchain : ∀ D : Derivation C H H, ∀ x : H, D x = D t * Dt x + D B * Db x)
    (S : Finset (H × H)) (τ : H ≃+* H)
    (hc : ∀ c : C, τ (algebraMap C H c) ∈ Set.range (algebraMap C H))
    (hz : (∑ p ∈ S, p.2 * Dt p.1) = 0)
    (hn : (∑ p ∈ S, p.2 * Db p.1) ≠ 0)
    (ht : (∑ p ∈ S, τ p.2 * Dt (τ p.1)) = 0) : Dt (τ B) = 0 := by
  have hconst (c : C) : Dt (τ (algebraMap C H c)) = 0 := by
    obtain ⟨a, ha⟩ := hc c
    rw [← ha, Dt.map_algebraMap]
  let D : Derivation C H H :=
    { toFun := fun x => τ.symm (Dt (τ x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro c x
        change τ.symm (Dt (τ (c • x))) = c • τ.symm (Dt (τ x))
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, Dt.leibniz, hconst c,
          smul_zero, add_zero, smul_eq_mul, map_mul, τ.symm_apply_apply]
      map_one_eq_zero' := by
        change τ.symm (Dt (τ 1)) = 0
        rw [map_one, Dt.map_one_eq_zero, map_zero]
      leibniz' := by
        intro x y
        change τ.symm (Dt (τ (x * y))) =
          x • τ.symm (Dt (τ y)) + y • τ.symm (Dt (τ x))
        simp only [map_mul, Dt.leibniz, smul_eq_mul, map_add, τ.symm_apply_apply] }
  have hsum : (∑ p ∈ S, p.2 * D p.1) = 0 := by
    change (∑ p ∈ S, p.2 * τ.symm (Dt (τ p.1))) = 0
    simpa only [map_sum, map_mul, τ.symm_apply_apply, map_zero] using congrArg τ.symm ht
  have h : D t * (∑ p ∈ S, p.2 * Dt p.1) + D B * (∑ p ∈ S, p.2 * Db p.1) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [hchain D p.1]
    ring
  rw [hz, mul_zero, zero_add] at h
  apply τ.symm.injective
  rw [map_zero]
  exact (mul_eq_zero.mp h).resolve_right hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_db_ne_zero [CharZero C] (B : H) (Db : Derivation C H H)
    (S : Finset (H × H)) (v : AbsoluteValue H ℝ) (hv : Curve322.Place C v)
    (hD : ∀ x : H, v (Db x) ≤ v x) (hB : Db B = 1)
    (G : H) (hG : v G = 1) (hne : S.Nonempty)
    (he : ∀ p ∈ S, v (p.1 - B) < 1 ∧ v (p.2 - G) < 1) :
    (∑ p ∈ S, p.2 * Db p.1) ≠ 0 := by
  obtain ⟨p, hp, hmax⟩ := hv.1.finset_image_add_of_nonempty
    (fun p : H × H => p.2 * Db p.1 - G) hne
  obtain ⟨ha, hb⟩ := he p hp
  have hd := (hD (p.1 - B)).trans_lt ha
  rw [map_sub, hB] at hd
  have hunit : v p.2 = 1 := by
    have hl : v (p.2 - G) < v G := hb.trans_eq hG.symm
    simpa only [sub_add_cancel, hG] using hv.1.add_eq_right_of_lt v.map_neg hl
  have herr : v (p.2 * Db p.1 - G) < 1 := by
    rw [show p.2 * Db p.1 - G = p.2 * (Db p.1 - 1) + (p.2 - G) by ring]
    apply (hv.1 _ _).trans_lt
    apply max_lt _ hb
    rw [map_mul, hunit, one_mul]
    exact hd
  have hn : v (S.card : H) = 1 := by
    have hcard : (S.card : C) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    simpa only [map_natCast] using hv.2 _ hcard
  intro hz
  have hlt := hmax.trans_lt herr
  rw [Finset.sum_sub_distrib, hz, zero_sub, v.map_neg, Finset.sum_const,
    nsmul_eq_mul, map_mul, hn, hG, one_mul] at hlt
  exact lt_irrefl _ hlt
end Diff322
namespace Diff322
variable {C M H : Type} [CommRing C] [Field M] [Field H] [Algebra C H] [Algebra M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def kernel_over_base (D : Derivation C H H)
    (h0 : ∀ a : M, D (algebraMap M H a) = 0) : Derivation M H H where
  toFun := D
  map_add' := D.map_add
  map_smul' := by
    intro a x
    change D (a • x) = a • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_of_algebraic [CharZero M] (D : Derivation C H H)
    (h0 : ∀ a : M, D (algebraMap M H a) = 0) (y : H) (hy : IsAlgebraic M y) :
    D y = 0 := by
  have hp := (minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval M y)
  have h := (kernel_over_base D h0).map_aeval (minpoly M y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_of_generator [CharZero H] (t : H)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (D : Derivation C H H) (h0 : ∀ a : M, D (algebraMap M H a) = 0)
    (ht : D t = 0) (y : H) : D y = 0 := by
  let K := IntermediateField.adjoin M {t}
  have hz (a : K) : D (algebraMap K H a) = 0 := by
    obtain ⟨p, q, ha⟩ := (IntermediateField.mem_adjoin_simple_iff M (a : H)).mp a.property
    let E := kernel_over_base D h0
    have he : E t = 0 := ht
    change E (a : H) = 0
    rw [ha, E.leibniz_div, E.map_aeval, E.map_aeval, he]
    simp
  exact kernel_of_algebraic D hz y (Algebra.IsAlgebraic.isAlgebraic y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_constant [CharZero M] [CharZero H] (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (Dt : Derivation C H H) (h1 : Dt t = 1)
    (h0 : ∀ a : M, Dt (algebraMap M H a) = 0) (y : H) :
    Dt y = 0 ↔ IsAlgebraic M y := by
  refine ⟨fun hy => ?_, kernel_of_algebraic Dt h0 y⟩
  by_contra ha
  haveI := Curve322.algebraic_change_generator t ht y ha
  exact one_ne_zero (h1.symm.trans (kernel_of_generator y Dt h0 hy t))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_commute [CharZero H] (t : H)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (Dt : Derivation C H H) (h1 : Dt t = 1)
    (h0 : ∀ a : M, Dt (algebraMap M H a) = 0)
    (σ : H ≃+* H) (hM : ∀ a : M, σ (algebraMap M H a) = algebraMap M H a)
    (ht : σ t = t) (y : H) : Dt (σ y) = σ (Dt y) := by
  letI : Differential H := ⟨Dt.restrictScalars ℤ⟩
  let F := (Differential.equiv σ).deriv - Dt.restrictScalars ℤ
  have hF (x : H) : F x = σ.symm (Dt (σ x)) - Dt x := rfl
  have hFM (a : M) : F (algebraMap M H a) = 0 := by
    rw [hF, hM, h0, map_zero, sub_self]
  have hFt : F t = 0 := by rw [hF, ht, h1, map_one, sub_self]
  have hy := kernel_of_generator t F hFM hFt y
  rw [hF, sub_eq_zero] at hy
  exact σ.symm_apply_eq.mp hy
end Diff322
namespace Diff322
open Polynomial
variable {M H : Type} [Field M] [Field H] [Algebra M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_cancel_root (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (A : H) (hr : Curve322.Regular M t A) (a : M) (p r : M[X])
    (he : aeval t p = A * ((t - algebraMap M H a) * aeval t r)) :
    IsRoot p a := by
  have hs : Transcendental M (t - algebraMap M H a)⁻¹ := by
    intro h
    apply ht
    have hd := (IsAlgebraic.inv_iff.mp h).isIntegral
    have hc : IsIntegral M (algebraMap M H a) := isIntegral_algebraMap
    simpa only [sub_add_cancel] using (hd.add hc).isAlgebraic
  let _ := Curve322.algebraic_change_generator t ht _ hs
  obtain ⟨v, hv, hv2⟩ := Curve322.exists_place_two _ hs
  have hsmall : v (t - algebraMap M H a) < 1 := by
    have h := congrArg Inv.inv hv2
    rw [map_inv₀, inv_inv] at h
    rw [h]
    norm_num
  have hb : v t ≤ 1 := by
    have hc : v (algebraMap M H a) ≤ 1 := by
      by_cases ha : a = 0
      · simp [ha]
      exact (hv.2 a ha).le
    have h := (hv.1 _ _).trans (max_le hsmall.le hc)
    rwa [sub_add_cancel] at h
  have hp : v (aeval t p) < 1 := by
    rw [he, ← mul_assoc, mul_comm A, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (Curve322.finPart_den_poly M t r v hv hb)).trans_lt
      ((hr v hv).2 a hsmall)
  by_contra h
  exact hp.ne (Curve322.aeval_unit_at hv hsmall h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_adjoin_zero [IsAlgClosed M] (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (A : H) (ha : A ∈ IntermediateField.adjoin M {t}) (hr : Curve322.Regular M t A) :
    A = 0 := by
  by_contra hA
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff M A).mp ha
  have hq : aeval t q ≠ 0 := fun h => hA (by rw [he, h, div_zero])
  have h : aeval t p = A * aeval t q := (eq_div_iff hq).mp he |>.symm
  clear he
  induction e : q.natDegree using Nat.strong_induction_on generalizing p q with | _ _ ih
  subst e
  by_cases hd : q.natDegree = 0
  · obtain ⟨v, hv, hv2⟩ := Curve322.exists_place_two t ht
    have ht' : 1 < v t := one_lt_two.trans_eq hv2.symm
    have hp : p ≠ 0 := by
      intro h0
      exact mul_ne_zero hA hq (by rw [← h, h0, map_zero])
    have hq' : q ≠ 0 := fun h0 => hq (by rw [h0, map_zero])
    have h1 : 1 ≤ v A := by
      have h' := congrArg v h
      rw [Curve322.inf_aeval hv ht' p hp, map_mul, Curve322.inf_aeval hv ht' q hq',
        hd, pow_zero, mul_one] at h'
      exact (one_le_pow₀ ht'.le).trans_eq h'
    have hlt := (hr v hv).1 ht'
    rw [map_mul] at hlt
    exact hlt.not_ge (one_le_mul_of_one_le_of_one_le ht'.le h1)
  obtain ⟨a, ha'⟩ := IsAlgClosed.exists_root q
    (fun h0 => hd (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
  obtain ⟨r, hqr⟩ := dvd_iff_isRoot.mpr ha'
  have hl : r.natDegree < q.natDegree := by
    have hr0 : r ≠ 0 := fun h0 => hq (by rw [hqr, h0, mul_zero, map_zero])
    rw [hqr, natDegree_mul (X_sub_C_ne_zero a) hr0, natDegree_X_sub_C]
    exact Nat.lt_add_of_pos_left Nat.one_pos
  rw [hqr, map_mul, map_sub, aeval_X, aeval_C] at hq h
  obtain ⟨s, hps⟩ := dvd_iff_isRoot.mpr (regular_cancel_root t ht A hr a p r h)
  rw [hps, map_mul, map_sub, aeval_X, aeval_C, mul_left_comm A] at h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hq
  exact ih _ hl s r h₂ (mul_left_cancel₀ h₁ h) rfl
end Diff322
namespace Diff322
open Port322.OAI.NumberTheory.Transcendence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem partials_singleton_basis {F E : Type} [Field F] [Field E] [Algebra F E]
    {y : E} (hy : Transcendental F y)
    [halg : Algebra.IsAlgebraic (IntermediateField.adjoin F {y}) E] :
    IsTranscendenceBasis F (fun _ : Unit => y) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨algebraicIndependent_unique_type_iff.mpr hy, ?_⟩
  rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  exact halg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_partials {C M H : Type} [Field C] [Field M] [Field H]
    [CharZero M] [CharZero H] [Algebra C M] [Algebra M H] [Algebra C H]
    [IsScalarTower C M H] {t : H} (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (b : M) (hb : Transcendental C b)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C {b}) M] :
    ∃ Dt Db : Derivation C H H,
      Dt t = 1 ∧ Dt (algebraMap M H b) = 0 ∧
      Db t = 0 ∧ Db (algebraMap M H b) = 1 ∧
      (∀ a : M, Dt (algebraMap M H a) = 0) ∧
      (∀ a : M, Db (algebraMap M H a) ∈ Set.range (algebraMap M H)) ∧
      (∀ D : Derivation C H H, ∀ x : H,
        D x = D t * Dt x + D (algebraMap M H b) * Db x) := by
  have tb := partials_singleton_basis ht
  have bb := partials_singleton_basis hb
  obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent bb.1 (fun _ => 1)
  obtain ⟨Dt, hDt, hDt'⟩ := FieldDerivation.extend_derivation tb.1
    (0 : Derivation C M M) (fun _ => 1)
  obtain ⟨Db, hDb, hDb'⟩ := FieldDerivation.extend_derivation tb.1 d (fun _ => 0)
  have hdt : Dt t = 1 := hDt' ()
  have hbt : Db t = 0 := hDb' ()
  have htM (a : M) : Dt (algebraMap M H a) = 0 := by
    rw [hDt, Derivation.zero_apply, map_zero]
  have hdb : Db (algebraMap M H b) = 1 := by
    rw [hDb, show d b = 1 from hd (), map_one]
  refine ⟨Dt, Db, hdt, htM b, hbt, hdb, htM, fun a => ⟨d a, (hDb a).symm⟩, ?_⟩
  intro D x
  have hD : D = D t • Dt + D (algebraMap M H b) • Db := by
    apply Fields.deriv_ext (bb.sumElim_comp tb)
    rintro (i | i)
    · simp only [Sum.elim_inl, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
        hdt, hbt, mul_one, mul_zero, add_zero]
    · simp only [Sum.elim_inr, Function.comp_apply, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, htM, hdb, mul_one, mul_zero, zero_add]
  exact DFunLike.congr_fun hD x
end Diff322
namespace Diff322
open Port322.OAI.NumberTheory.Vojta.Geometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_lift {C M H : Type} [Field C] [Field M] [Field H] [CharZero C] [CharZero H]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    [Algebra.IsAlgebraic M H] (D : Derivation C H H) (v : AbsoluteValue H ℝ)
    (hv : Curve322.Place C v)
    (h : ∀ a : M, v (D (algebraMap M H a)) ≤ v (algebraMap M H a)) :
    ∀ x : H, v (D x) ≤ v x := by
  let V : ValuationSubring H := {
    carrier := {x | v x ≤ 1}
    zero_mem' := by change v 0 ≤ 1; simp
    one_mem' := by change v 1 ≤ 1; simp
    , add_mem' := fun {a b} ha hb => (hv.1 a b).trans (max_le ha hb)
    neg_mem' := fun {a} ha => by
      change v (-a) ≤ 1
      rwa [v.map_neg]
    mul_mem' := fun {a b} ha hb => by
      change v (a * b) ≤ 1
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg b) ha).trans hb
    mem_or_inv_mem' := fun a => by
      change v a ≤ 1 ∨ v a⁻¹ ≤ 1
      rcases le_or_gt (v a) 1 with ha | ha
      · exact .inl ha
      · rw [map_inv₀]
        exact .inr (inv_le_one_of_one_le₀ ha.le)
  }
  have hC (a : C) : algebraMap C H a ∈ V := by
    change v (algebraMap C H a) ≤ 1
    by_cases ha : a = 0
    · simp [ha]
    exact (hv.2 a ha).le
  have hV (w : Ω[H⁄C])
      (hw : w ∈ Submodule.span V (Set.range (fun a => dlog C (algebraMap M H a)))) :
      D.liftKaehlerDifferential w ∈ V := by
    induction hw using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨a, rfl⟩ := ha
      change D.liftKaehlerDifferential ((algebraMap M H a)⁻¹ •
        KaehlerDifferential.D C H (algebraMap M H a)) ∈ V
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
        mul_comm, ← div_eq_mul_inv]
      change v (D (algebraMap M H a) / algebraMap M H a) ≤ 1
      by_cases ha : algebraMap M H a = 0
      · simp [ha]
      rw [map_div₀, div_le_one₀ (v.pos_iff.mpr ha)]
      exact h a
    | zero => rw [map_zero]; exact V.zero_mem
    | add _ _ _ _ hu hw => rw [map_add]; exact V.add_mem _ _ hu hw
    | smul a w _ hw =>
      rw [← IsScalarTower.algebraMap_smul H, map_smul, smul_eq_mul]
      exact V.mul_mem _ _ a.property hw
  intro x
  have hx := hV _ (dlogIsometry.restrict C M V hC _ (dlog_mem C V x) (by
    rw [span_dlog_of_algebraic]
    trivial))
  change v (D.liftKaehlerDifferential (dlog C x)) ≤ 1 at hx
  rw [← Derivation.liftKaehlerDifferential_comp_D D x, ← self_smul_dlog,
    map_smul, smul_eq_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg x) hx
end Diff322
namespace Diff322
open Polynomial
variable {C M H : Type} [Field C] [Field M] [Field H] [Algebra C H] [Algebra M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_bound_mul (D : Derivation C H H) (v : AbsoluteValue H ℝ)
    (hv : IsNonarchimedean v) {x y : H} (hx : v (D x) ≤ v x) (hy : v (D y) ≤ v y) :
    v (D (x * y)) ≤ v (x * y) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, v.map_mul]
  refine (hv _ _).trans (sup_le ?_ ?_)
  · rw [v.map_mul]
    exact mul_le_mul_of_nonneg_left hy (v.nonneg x)
  · rw [v.map_mul, mul_comm (v x)]
    exact mul_le_mul_of_nonneg_left hx (v.nonneg y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_bound_div (D : Derivation C H H) (v : AbsoluteValue H ℝ)
    (hv : IsNonarchimedean v) {x y : H} (hx : v (D x) ≤ v x) (hy : v (D y) ≤ v y) :
    v (D (x / y)) ≤ v (x / y) := by
  rw [div_eq_mul_inv]
  apply log_bound_mul D v hv hx
  by_cases h : y = 0
  · simp [h]
  rw [D.leibniz_inv, smul_eq_mul, v.map_mul, v.map_neg]
  calc
    _ ≤ v (y⁻¹ ^ 2) * v y := mul_le_mul_of_nonneg_left hy (v.nonneg _)
    _ = v y⁻¹ := by rw [← v.map_mul, sq, mul_assoc, inv_mul_cancel₀ h, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_on_rational [IsAlgClosed M] (t : H) (D : Derivation C H H)
    (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v)
    (hd : ∀ a : M, D (algebraMap M H a) = 0)
    (hl : ∀ a : M, v (D t) ≤ v (t - algebraMap M H a)) :
    ∀ x ∈ IntermediateField.adjoin M {t}, v (D x) ≤ v x := by
  have hf : ∀ s : Multiset M,
      v (D (aeval t (s.map (X - Polynomial.C ·)).prod)) ≤
      v (aeval t (s.map (X - Polynomial.C ·)).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      refine log_bound_mul D v hv.1 ?_ ih
      rw [map_sub, aeval_X, aeval_C, map_sub, hd, sub_zero]
      exact hl a
  have hp : ∀ p : M[X], v (D (aeval t p)) ≤ v (aeval t p) := by
    intro p
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
    refine log_bound_mul D v hv.1 ?_ (hf p.roots)
    rw [hd, map_zero]
    exact v.nonneg _
  intro x hx
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff M x).mp hx
  exact log_bound_div D v hv.1 (hp p) (hp q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_linear_infty (t : H) (D : Derivation C H H)
    (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v) (hD : D t = t) (ht : 1 < v t) :
    ∀ a : M, v (D t) ≤ v (t - algebraMap M H a) := by
  intro a
  rw [hD]
  by_cases ha : a = 0
  · simp [ha]
  by_contra! h
  have hh := hv.1 (t - algebraMap M H a) (algebraMap M H a)
  rw [sub_add_cancel, hv.2 a ha] at hh
  exact (lt_irrefl _) (hh.trans_lt (max_lt h ht))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_linear_finite (t : H) (D : Derivation C H H)
    (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v) (a : M)
    (hD : D t = t - algebraMap M H a) (ht : v (t - algebraMap M H a) < 1) :
    ∀ b : M, v (D t) ≤ v (t - algebraMap M H b) := by
  intro b
  rw [hD]
  by_cases hab : a = b
  · rw [hab]
  by_contra! h
  have hh := hv.1 (t - algebraMap M H b) (-(t - algebraMap M H a))
  rw [v.map_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_left, ← map_sub,
    hv.2 (a - b) (sub_ne_zero.mpr hab)] at hh
  exact (lt_irrefl _) (hh.trans_lt (max_lt (h.trans ht) ht))
end Diff322
namespace Diff322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_pullback_lt_one {C R H : Type} [Field C] [Field R] [Field H]
    [IsAlgClosed C] [Algebra C R] [Algebra C H]
    (b h : R) (hb : Transcendental C b)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C {b}) R]
    (hr : Curve322.Regular C b h) (i : R →+* H)
    (hi : ∀ c : C, i (algebraMap C R c) ∈ Set.range (algebraMap C H))
    (D : Derivation C H H) (v : AbsoluteValue H ℝ) (hv : Curve322.Place C v)
    (hD : ∀ x, v (D x) ≤ v x) (hu : ∀ x, v x ≤ 1 → v (D x) < 1) :
    v (i h * D (i b)) < 1 := by
  let w : AbsoluteValue R ℝ := v.comp i.injective
  have hw : Curve322.Place C w := by
    constructor
    · intro x y
      change v (i (x + y)) ≤ max (v (i x)) (v (i y))
      rw [map_add]
      exact hv.1 _ _
    · intro c hc
      obtain ⟨d, hd⟩ := hi c
      change v (i (algebraMap C R c)) = 1
      rw [← hd]
      apply hv.2 d
      intro hd0
      apply hc
      apply (algebraMap C R).injective
      apply i.injective
      rw [← hd, hd0, map_zero, map_zero, map_zero]
  have bound (x : R) (hx : w (x * h) < 1) (he : D (i x) = D (i b)) :
      v (i h * D (i b)) < 1 := by
    change v (i (x * h)) < 1 at hx
    rw [mul_comm x h, map_mul, map_mul] at hx
    rw [← he, map_mul]
    exact (mul_le_mul_of_nonneg_left (hD (i x)) (v.nonneg _)).trans_lt hx
  rcases lt_or_ge 1 (w b) with hp | hf
  · exact bound b ((hr w hw).1 hp) rfl
  rcases le_or_gt (w h) 1 with hh | hh
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hh).trans_lt (hu (i b) hf)
  obtain ⟨c, hc⟩ := Curve322.exists_residue (Curve322.algebraic_change_generator b hb)
    w hw ⟨h, hh⟩ b hf
  apply bound (b - algebraMap C R c) ((hr w hw).2 c hc)
  obtain ⟨d, hd⟩ := hi c
  rw [map_sub, map_sub, ← hd, D.map_algebraMap, sub_zero]
end Diff322
namespace Diff322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_pullback {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
    [CharZero C] [CharZero H] [IsAlgClosed C] [IsAlgClosed M]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H] [Algebra C R]
    (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (D : Derivation C H H) (hDt : D t = 1) (hDM : ∀ a : M, D (algebraMap M H a) = 0)
    (b h : R) (hb : Transcendental C b)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C {b}) R]
    (hr : Curve322.Regular C b h) (i : R →+* H)
    (hi : ∀ c : C, i (algebraMap C R c) ∈ Set.range (algebraMap C H)) :
    Curve322.Regular M t (i h * D (i b)) := by
  intro v hv
  have hvC : Curve322.Place C v := by
    refine ⟨hv.1, fun c hc => ?_⟩
    rw [IsScalarTower.algebraMap_apply C M H]
    exact hv.2 _ ((map_ne_zero (algebraMap C M)).mpr hc)
  have hscale (s : H) : (s • D) t = s := by
    rw [Derivation.smul_apply, hDt, smul_eq_mul, mul_one]
  have bound (s : H) (hn : ∃ u, 1 < v u)
      (hl : ∀ a : M, v ((s • D) t) ≤ v (t - algebraMap M H a)) :
      v (s * (i h * D (i b))) < 1 := by
    have hd (a : M) : (s • D) (algebraMap M H a) = 0 := by
      rw [Derivation.smul_apply, hDM, smul_zero]
    have hrat := log_on_rational t (s • D) v hv hd hl
    letI : IsScalarTower C (↥(IntermediateField.adjoin M {t})) H :=
      ⟨fun c x y => smul_assoc c (x : H) y⟩
    have hlog := log_lift (M := ↥(IntermediateField.adjoin M {t})) (s • D) v hvC
      (fun a => hrat a a.property)
    have hu (x : H) (hx : v x ≤ 1) : v ((s • D) x) < 1 := by
      obtain ⟨a, ha⟩ := Curve322.exists_residue (Curve322.algebraic_change_generator t ht)
        v hv hn x hx
      have hstrict := (hlog _).trans_lt ha
      rw [map_sub, hd, sub_zero] at hstrict
      exact hstrict
    have hp := regular_pullback_lt_one b h hb hr i hi (s • D) v hvC hlog hu
    rw [Derivation.smul_apply, smul_eq_mul, mul_left_comm] at hp
    exact hp
  constructor
  · intro hlarge
    exact bound t ⟨t, hlarge⟩ (log_linear_infty t (t • D) v hv (hscale t) hlarge)
  · intro a hsmall
    by_cases hz : t - algebraMap M H a = 0
    · simp [hz]
    have hn : 1 < v (t - algebraMap M H a)⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (v.pos hz)).mpr hsmall
    exact bound _ ⟨_, hn⟩ (log_linear_finite t _ v hv a (hscale _) hsmall)
end Diff322
namespace Diff322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_adjoin_bound {C M H : Type} [Field C] [Field M] [Field H]
    [Algebra M H] [Algebra C H]
    (t : H) (D : Derivation C H H) (v : AbsoluteValue H ℝ)
    (hv : Curve322.Place M v) (ht : 1 < v t)
    (hd : ∀ a : M, v (D (algebraMap M H a)) ≤ v (algebraMap M H a))
    (hdt : D t = 0) :
    ∀ x ∈ IntermediateField.adjoin M {t}, v (D x) ≤ v x := by
  have hdeg (p : M[X]) : v (D (aeval t p)) ≤ (v t) ^ p.natDegree := by
    induction p using Polynomial.recOnHorner with
    | M0 => simp
    | MC p a _ ha ih =>
      rw [map_add, aeval_C, map_add, natDegree_add_C]
      refine (hv.1 _ _).trans (max_le ih ((hd a).trans ?_))
      rw [hv.2 a ha]
      exact one_le_pow₀ ht.le
    | MX p hp ih =>
      rw [map_mul, aeval_X, D.leibniz, hdt, smul_zero, zero_add, smul_eq_mul,
        map_mul, natDegree_mul_X hp, pow_succ']
      exact mul_le_mul_of_nonneg_left ih (v.nonneg _)
  have hpoly (p : M[X]) : v (D (aeval t p)) ≤ v (aeval t p) := by
    by_cases hp : p = 0
    · simp [hp]
    rw [Curve322.inf_aeval hv ht p hp]
    exact hdeg p
  intro x hx
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff M x).mp hx
  let a := aeval t p
  let b := aeval t q
  have hsub : v (b * D a - a * D b) ≤ v b * v a := by
    rw [sub_eq_add_neg]
    refine (hv.1 _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left (hpoly p) (v.nonneg b)
    · rw [v.map_neg, map_mul, mul_comm (v b)]
      exact mul_le_mul_of_nonneg_left (hpoly q) (v.nonneg a)
  change v (D (a / b)) ≤ v (a / b)
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_div₀]
  refine (mul_le_mul_of_nonneg_left hsub (v.nonneg _)).trans_eq ?_
  have he := mul_self_mul_inv (v b)⁻¹
  rw [inv_inv] at he
  rw [map_pow, map_inv₀, sq, ← mul_assoc, he, div_eq_mul_inv, mul_comm]
end Diff322
namespace Diff322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_log_bound {C M H : Type} [Field C] [Field M] [Field H]
    [CharZero C] [CharZero H] [Algebra C M] [Algebra M H] [Algebra C H]
    [IsScalarTower C M H] (t : H)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (D : Derivation C H H)
    (hd : ∀ a : M, D (algebraMap M H a) ∈ Set.range (algebraMap M H))
    (hdt : D t = 0) (v : AbsoluteValue H ℝ)
    (hv : Curve322.Place M v) (ht : 1 < v t) :
    ∀ x : H, v (D x) ≤ v x := by
  have hc : Curve322.Place C v := by
    refine ⟨hv.1, fun a ha => ?_⟩
    rw [IsScalarTower.algebraMap_apply C M H]
    exact hv.2 _ ((map_ne_zero _).mpr ha)
  have hm (a : M) : v (D (algebraMap M H a)) ≤ v (algebraMap M H a) := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨b, hb⟩ := hd a
    rw [hv.2 a ha, ← hb]
    by_cases h : b = 0
    · simp [h]
    exact (hv.2 b h).le
  let K := IntermediateField.adjoin M {t}
  letI : IsScalarTower C K H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact log_lift (M := K) D v hc (fun a =>
    inf_adjoin_bound t D v hv ht hm hdt a.val a.property)
end Diff322
namespace Diff322
open Curve322 Set
variable {C M H : Type} [Field C] [Field M] [Field H]
    [CharZero C] [CharZero M] [CharZero H] [IsAlgClosed C] [IsAlgClosed M] [IsAlgClosed H]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_sum {ι : Type} (s : Finset ι) (t : H) (f : ι → H)
    (hr : ∀ i ∈ s, Regular M t (f i)) : Regular M t (∑ i ∈ s, f i) := by
  intro v hv
  have hmul (a:H) (h : ∀ i ∈ s, v (a * f i) < 1) : v (a * ∑ i ∈ s, f i) < 1 := by
    rw [Finset.mul_sum]
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨i,hi,he⟩ := hv.1.finset_image_add_of_nonempty (fun i => a * f i) hne
    exact he.trans_lt (h i hi)
  exact ⟨fun h => hmul _ (fun i hi => (hr i hi v hv).1 h),
    fun a h => hmul _ (fun i hi => (hr i hi v hv).2 a h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conjugate_sum_zero (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (K : Set H) (hk : K ⊆ (IntermediateField.adjoin M {t} : Set H))
    (hck : range (algebraMap C H) ⊆ K)
    (D : Derivation C H H) (hDt : D t = 1) (hDM : ∀ a : M, D (algebraMap M H a) = 0)
    (U : IntermediateField C M) (b g : U) (hb : Transcendental C b)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C {b}) U] (hr : Regular C b g)
    (S : Finset (H × H))
    (hs : (S : Set (H × H)) = pairOrbit K (algebraMap M H b) (algebraMap M H g))
    (τ : H ≃+* H) (hτ : ∀ a ∈ K, τ a ∈ K)
    (hc : ∀ c:C, τ (algebraMap C H c) ∈ range (algebraMap C H)) :
    (∑ p ∈ S, τ p.2 * D (τ p.1)) = 0 := by
  refine regular_adjoin_zero t ht _ (pairOrbit_sum_mem hk _ _ S hs τ hτ D ?_)
    (regular_sum S t _ ?_)
  · intro σ
    let L := IntermediateField.adjoin M {t}
    exact kernel_commute t D hDt hDM σ.toRingEquiv
      (fun a => σ.commutes (algebraMap M L a)) (σ.commutes
        (⟨t, IntermediateField.mem_adjoin_simple_self M t⟩ : L))
  · intro p hp
    rw [← Finset.mem_coe, hs] at hp
    obtain ⟨γ,hγ,rfl⟩ := hp
    let i := (γ.trans τ).toRingHom.comp ((algebraMap M H).comp U.val.toRingHom)
    refine regular_pullback t ht D hDt hDM b g hb hr i ?_
    intro c
    change τ (γ (algebraMap M H (algebraMap C M c))) ∈ _
    rw [← IsScalarTower.algebraMap_apply C M H, hγ _ (hck (mem_range_self _))]
    exact hc c
end Diff322
namespace Vert322
variable {C M : Type} [Field C] [Field M] [Algebra C M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem thin_adjoin_range
    (hm : ∀ a : M, Transcendental C a → Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M)
    (y : Fin 4 → M) : Tree322.Thin C (IntermediateField.adjoin C (Set.range y)) := by
  let U := IntermediateField.adjoin C (Set.range y)
  intro b hb
  let F := IntermediateField.adjoin C {b}
  have htr : Transcendental C (b : M) := fun h ↦ hb (IntermediateField.isAlgebraic_iff.mpr h)
  haveI : Algebra.IsAlgebraic (F.map U.val) M := by
    unfold F
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact hm _ htr
  haveI : Algebra.IsAlgebraic F U :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (F.equivMap U.val) U.val
      (F.equivMap U.val).surjective U.val.injective rfl
  haveI : Algebra.EssFiniteType C U :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range y))
  haveI : Algebra.EssFiniteType F U := .of_comp C _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algebraic_of_thin {N : Type} [Field N] [Algebra C N] [Algebra N M]
    [IsScalarTower C N M] [Algebra.IsAlgebraic N M] (hthin : Tree322.Thin C N)
    (a : M) (ha : Transcendental C a) :
    Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M := by
  have hdim : Algebra.trdeg C M ≤ 1 := by
    rw [← trdeg_add_eq C N, trdeg_eq_zero (R := N) (A := M), add_zero]
    by_cases h : Algebra.IsAlgebraic C N
    · rw [trdeg_eq_zero]
      exact zero_le_one
    obtain ⟨b, hb⟩ := Algebra.transcendental_iff_not_isAlgebraic.mpr h |>.transcendental
    haveI := hthin b hb
    haveI : Algebra.IsAlgebraic (Algebra.adjoin C {b}) N :=
      IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk C ({b} : Set N)
  have hi : AlgebraicIndependent C (fun _ : Unit ↦ a) :=
    algebraicIndependent_unique_type_iff.mpr ha
  have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hdim)
  have he : Set.range (fun _ : Unit ↦ a) = {a} := by ext x; simp [eq_comm]
  rw [← he]
  exact ht.isAlgebraic_field
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem close_adjoin {C M H : Type} [Field C] [Field M] [Field H]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v) (γ : H ≃+* H)
    (hg : ∀ c : C, γ (algebraMap C H c) = algebraMap C H c)
    (y : Fin 4 → M)
    (hy : ∀ i, v (γ (algebraMap M H (y i)) - algebraMap M H (y i)) < 1) :
    ∀ z ∈ IntermediateField.adjoin C (Set.range y),
      v (γ (algebraMap M H z) - algebraMap M H z) < 1 := by
  let j := algebraMap M H
  have unit_j (a : M) (ha : a ≠ 0) : v (j a) = 1 := hv.2 a ha
  have unit_image (a : M) (ha : a ≠ 0) (h : v (γ (j a) - j a) < 1) :
      v (γ (j a)) = 1 := by
    have ht : v (γ (j a) - j a) < v (j a) := h.trans_eq (hv.2 a ha).symm
    have he := hv.1.add_eq_right_of_lt v.map_neg ht
    rw [sub_add_cancel] at he
    exact he.trans (hv.2 a ha)
  intro z hz
  refine IntermediateField.adjoin_induction C (motive := fun a _ => v (γ (j a) - j a) < 1)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    exact hy i
  · intro c
    dsimp only [j]
    rw [← IsScalarTower.algebraMap_apply C M H, hg, sub_self, map_zero]
    exact zero_lt_one
  · intro a b _ _ ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact (hv.1 _ _).trans_lt (max_lt ha hb)
  · intro a _ ha
    by_cases h : a = 0
    · simp [h]
    have hn : j a ≠ 0 := (map_ne_zero j).mpr h
    rw [map_inv₀, map_inv₀, inv_sub_inv ((map_ne_zero γ).mpr hn) hn, map_div₀, map_mul,
      unit_image a h ha, unit_j a h, one_mul, div_one, ← neg_sub (γ (j a)) (j a), v.map_neg]
    exact ha
  · intro a b _ _ ha hb
    by_cases h : a = 0
    · simp [h]
    by_cases k : b = 0
    · simp [k]
    rw [map_mul, map_mul, show γ (j a) * γ (j b) - j a * j b =
        γ (j a) * (γ (j b) - j b) + (γ (j a) - j a) * j b by ring]
    refine (hv.1 _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, unit_image a h ha, one_mul]
      exact hb
    · rw [map_mul, unit_j b k, mul_one]
      exact ha
end Vert322
namespace Diff322
open Curve322 Set
variable {C M H : Type} [Field C] [Field M] [Field H]
    [CharZero C] [CharZero M] [CharZero H] [IsAlgClosed C] [IsAlgClosed M] [IsAlgClosed H]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conjugate_fixed {K : Type} [Field K] [Algebra K H] [Algebra.IsAlgebraic K H]
    (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (hk : range (algebraMap K H) ⊆ (IntermediateField.adjoin M {t} : Set H))
    (hck : range (algebraMap C H) ⊆ range (algebraMap K H))
    (hthin : ∀ a : M, Transcendental C a → Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M)
    (v : AbsoluteValue H ℝ) (hv : Place M v) (hvt : 1 < v t)
    (y : Fin 4 → M) (hn : Irrat C (IntermediateField.adjoin C (range y)))
    (he : ∀ (γ : H ≃+* H), (∀ a ∈ range (algebraMap K H), γ a = a) →
      ∀ i, v (γ (algebraMap M H (y i)) - algebraMap M H (y i)) < 1)
    (τ : H ≃+* H) (hτ : ∀ a ∈ range (algebraMap K H), τ a ∈ range (algebraMap K H))
    (hc : ∀ c:C, τ (algebraMap C H c) ∈ range (algebraMap C H))
    (hτy : ∀ i, v (τ (algebraMap M H (y i)) - algebraMap M H (y i)) < 1)
    (i : Fin 4) :
    τ (algebraMap M H (y i)) = algebraMap M H (y i) := by
  let U := IntermediateField.adjoin C (range y)
  let b : U := ⟨y i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have hm : τ (algebraMap M H (y i)) ∈ range (algebraMap M H) := by
    by_cases ht0 : IsAlgebraic C (y i)
    · have hbot : y i ∈ (⊥ : IntermediateField C M) := by
        rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C M),
          mem_algebraicClosure_iff]
        exact ht0
      obtain ⟨c,he⟩ := IntermediateField.mem_bot.mp hbot
      rw [← he, ← IsScalarTower.algebraMap_apply C M H]
      obtain ⟨d,hd⟩ := hc c
      exact ⟨algebraMap C M d,(IsScalarTower.algebraMap_apply C M H d).symm.trans hd⟩
    have hb : Transcendental C b := fun h => ht0 (IntermediateField.isAlgebraic_iff.mp h)
    let _ := hthin (y i) ht0
    let _ : FiniteDimensional (IntermediateField.adjoin C {b}) U :=
      Vert322.thin_adjoin_range hthin y b hb
    obtain ⟨g,hg,hr⟩ := regular_exists b hb hn
    obtain ⟨Dt,Db,hDt,_,hbt,hbb,hDM,hBM,hchain⟩ := exists_partials ht (y i) ht0
    let B := algebraMap M H (y i)
    let G := algebraMap M H g
    obtain ⟨S,hs⟩ := pairOrbit_exists_finset (k := K) (K := range (algebraMap K H))
      (Set.Subset.refl _) B G
    have core := conjugate_sum_zero t ht _ hk hck Dt hDt hDM U b g hb hr S hs
    have h1 : (∑ p ∈ S, p.2 * Dt p.1) = 0 :=
      core (RingEquiv.refl H) (fun _ h => h) (fun c => mem_range_self _)
    have hcv : Place C v := by
      refine ⟨hv.1, fun c h => ?_⟩
      rw [IsScalarTower.algebraMap_apply C M H]
      exact hv.2 _ ((map_ne_zero (algebraMap C M)).mpr h)
    have h2 : (∑ p ∈ S, p.2 * Db p.1) ≠ 0 := by
      refine trace_db_ne_zero B Db S v hcv (inf_log_bound t Db hBM hbt v hv hvt)
        hbb G (hv.2 _ (fun h => hg (Subtype.ext h))) ?_ ?_
      · refine ⟨(B,G),?_⟩
        rw [← Finset.mem_coe, hs]
        exact ⟨RingEquiv.refl H,fun _ _ => rfl,rfl⟩
      intro p hp
      rw [← Finset.mem_coe, hs] at hp
      obtain ⟨γ,hγ,rfl⟩ := hp
      exact ⟨he γ hγ i,Vert322.close_adjoin v hv γ (fun c => hγ _ (hck (mem_range_self c)))
        y (he γ hγ) g g.property⟩
    have h3 := trace_chain_zero t B Dt Db hchain S τ hc h1 h2 (core τ hτ hc)
    apply IntermediateField.mem_bot.mp
    rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure M H),
      mem_algebraicClosure_iff]
    exact (kernel_constant t ht Dt hDt hDM _).mp h3
  obtain ⟨a,ha⟩ := hm
  have hl := hτy i
  rw [← ha, ← map_sub] at hl
  have he : a = y i := sub_eq_zero.mp (by
    by_contra h
    exact (hv.2 _ h).not_lt hl)
  rw [← ha,he]
end Diff322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_mem_of_not_place {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H] [Algebra C R]
    [IsAlgClosed C] {v : AbsoluteValue H ℝ} {ρ : H → R}
    (hv : Curve322.Place C v) (hr : Tree322.Red v ρ)
    (hc : ∀ c : C, ρ (algebraMap C H c) = algebraMap C R c)
    (hthin : ∀ a : M, Transcendental C a →
      Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M)
    (h : ¬Curve322.Place M v) :
    ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R) := by
  let w : AbsoluteValue M ℝ := v.comp (algebraMap M H).injective
  have he (c : C) : algebraMap M H (algebraMap C M c) = algebraMap C H c :=
    (IsScalarTower.algebraMap_apply C M H c).symm
  have hw : Curve322.Place C w := by
    constructor
    · intro a b
      change v (algebraMap M H (a + b)) ≤ max (v (algebraMap M H a)) (v (algebraMap M H b))
      rw [map_add]
      exact hv.1 _ _
    · intro c hcz
      change v (algebraMap M H (algebraMap C M c)) = 1
      rw [he]
      exact hv.2 c hcz
  have hn : ∃ b : M, 1 < w b := by
    by_contra! hle
    apply h
    refine ⟨hv.1, ?_⟩
    intro b hb
    change w b = 1
    have hi := hle b⁻¹
    rw [map_inv₀] at hi
    exact le_antisymm (hle b) ((inv_le_one₀ (w.pos hb)).mp hi)
  intro a ha
  obtain ⟨c, hs⟩ := Curve322.exists_residue hthin w hw hn a ha
  change v (algebraMap M H (a - algebraMap C M c)) < 1 at hs
  rw [map_sub, he] at hs
  have hcb : v (algebraMap C H c) ≤ 1 := by
    by_cases hz : c = 0
    · simp [hz]
    exact (hv.2 c hz).le
  have hz := (hr.ker hs.le).mpr hs
  rw [hr.sub ha hcb, hc] at hz
  exact ⟨c, (sub_eq_zero.mp hz).symm⟩
end Vert322
namespace Vert322
open Polynomial
variable {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
  [Algebra M H] [Algebra C R] {v : AbsoluteValue H ℝ} {ρ : H → R} {z : H}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vval_trans [IsAlgClosed M]
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    (hz : v z ≤ 1) (htr : Transcendental C (ρ z)) :
    Transcendental M z := by
  intro h
  obtain ⟨a, rfl⟩ := h.isIntegral.mem_range_algebraMap_of_minpoly_splits
    (K := M) (IsAlgClosed.splits _)
  obtain ⟨c, hc⟩ := hm a hz
  apply htr
  rw [← hc]
  exact isAlgebraic_algebraMap c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vval_sub (hv : IsNonarchimedean v) (hr : Tree322.Red v ρ)
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    (hz : v z ≤ 1) (htr : Transcendental C (ρ z)) (a : M) :
    v (z - algebraMap M H a) = max 1 (v (algebraMap M H a)) := by
  rcases le_or_gt (v (algebraMap M H a)) 1 with ha | ha
  · rw [max_eq_left ha]
    have hd : v (z - algebraMap M H a) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hv _ _).trans (max_le hz (by rw [v.map_neg]; exact ha))
    apply le_antisymm hd
    by_contra! h
    have he := (hr.ker hd).mpr h
    rw [hr.sub hz ha, sub_eq_zero] at he
    obtain ⟨c, hc⟩ := hm a ha
    apply htr
    rw [he, ← hc]
    exact isAlgebraic_algebraMap c
  · have hlt : v z < v (-algebraMap M H a) := by rw [v.map_neg]; exact hz.trans_lt ha
    rw [sub_eq_add_neg, hv.add_eq_right_of_lt v.map_neg hlt, v.map_neg, max_eq_right ha.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vval_adjoin [IsAlgClosed M] (hv : IsNonarchimedean v) (hr : Tree322.Red v ρ)
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    (hz : v z ≤ 1) (htr : Transcendental C (ρ z))
    (y : H) (hy : y ∈ IntermediateField.adjoin M {z}) :
    ∃ a : M, v y = v (algebraMap M H a) := by
  have hlin (a : M) : ∃ b : M, v (z - algebraMap M H a) = v (algebraMap M H b) := by
    rw [vval_sub hv hr hm hz htr]
    rcases le_total (v (algebraMap M H a)) 1 with ha | ha
    · exact ⟨1, by rw [max_eq_left ha, map_one, map_one]⟩
    · exact ⟨a, max_eq_right ha⟩
  have hprod (s : Multiset M) :
      ∃ b : M, v (aeval z (s.map (X - Polynomial.C ·)).prod) = v (algebraMap M H b) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | cons a s ih =>
      obtain ⟨b, hb⟩ := hlin a
      obtain ⟨c, hc⟩ := ih
      refine ⟨b * c, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_sub,
        aeval_X, aeval_C, hb, hc, map_mul, map_mul]
  have hpoly (p : M[X]) : ∃ b : M, v (aeval z p) = v (algebraMap M H b) := by
    obtain ⟨b, hb⟩ := hprod p.roots
    refine ⟨p.leadingCoeff * b, ?_⟩
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [map_mul, map_mul, aeval_C, hb, map_mul, map_mul]
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff M y).mp hy
  obtain ⟨b, hb⟩ := hpoly p
  obtain ⟨c, hc⟩ := hpoly q
  refine ⟨b / c, ?_⟩
  rw [map_div₀, hb, hc, map_div₀, map_div₀]
end Vert322
namespace Vert322
variable {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
  [Algebra M H] [Algebra C H] [Algebra C R] {v : AbsoluteValue H ℝ} {ρ : H → R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_reduction_mem (hv : Curve322.Place C v) (hr : Tree322.Red v ρ)
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    {u : H} (hu : v u = 1) (ht : Transcendental C (ρ u)) (b c : M)
    (hw : v (algebraMap M H b * u + algebraMap M H c) = 1) :
    ρ (algebraMap M H b * u + algebraMap M H c) ∈
      IntermediateField.adjoin C {ρ u} := by
  let j := algebraMap M H
  let w := j b * u + j c
  change v w = 1 at hw
  have hb : v (j b) ≤ 1 := by
    by_contra! h
    have hn : j b ≠ 0 := by
      intro he
      rw [he, map_zero] at h
      exact not_lt_of_ge zero_le_one h
    have hs : v (w / j b) < 1 := by
      rw [map_div₀, hw, div_lt_one (zero_lt_one.trans h)]
      exact h
    have he : j (-c / b) = u - w / j b := by
      rw [map_div₀, map_neg]
      dsimp only [w]
      field_simp
      ring
    have hb' : v (j (-c / b)) ≤ 1 := by
      rw [he, sub_eq_add_neg]
      exact (hv.1 _ _).trans (max_le hu.le (by rw [v.map_neg]; exact hs.le))
    obtain ⟨z, hz⟩ := hm _ hb'
    change algebraMap C R z = ρ (j (-c / b)) at hz
    rw [he, hr.sub hu.le hs.le, (hr.ker hs.le).mpr hs, sub_zero] at hz
    exact ht (hz ▸ isAlgebraic_algebraMap (A := R) z)
  have hbu : v (j b * u) ≤ 1 := by
    rw [map_mul, hu, mul_one]
    exact hb
  have hc : v (j c) ≤ 1 := by
    have he : j c = w + -(j b * u) := by dsimp only [w]; ring
    rw [he]
    exact (hv.1 _ _).trans (max_le hw.le (by rw [v.map_neg]; exact hbu))
  let L := IntermediateField.adjoin C {ρ u}
  have hmem (a : M) (ha : v (j a) ≤ 1) : ρ (j a) ∈ L := by
    obtain ⟨z, hz⟩ := hm a ha
    exact hz ▸ L.algebraMap_mem z
  change ρ (j b * u + j c) ∈ L
  rw [hr.add hbu hc, hr.mul hb hu.le]
  exact L.add_mem (L.mul_mem (hmem b hb)
    (IntermediateField.mem_adjoin_simple_self C (ρ u))) (hmem c hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_reduction_mem (hv : Curve322.Place C v) (hr : Tree322.Red v ρ)
    (hm : ∀ b : M, v (algebraMap M H b) ≤ 1 →
      ρ (algebraMap M H b) ∈ Set.range (algebraMap C R))
    (t : H) (a d : M) (hu : v ((t - algebraMap M H a) / algebraMap M H d) = 1)
    (ht : Transcendental C (ρ ((t - algebraMap M H a) / algebraMap M H d))) :
    ∀ p q : M, v ((t - algebraMap M H p) / algebraMap M H q) = 1 →
      ρ ((t - algebraMap M H p) / algebraMap M H q) ∈
        IntermediateField.adjoin C {ρ ((t - algebraMap M H a) / algebraMap M H d)} := by
  intro p q hw
  have hd : algebraMap M H d ≠ 0 := by intro hz; simp [hz] at hu
  have hq : algebraMap M H q ≠ 0 := by intro hz; simp [hz] at hw
  have he : (t - algebraMap M H p) / algebraMap M H q =
      algebraMap M H (d / q) * ((t - algebraMap M H a) / algebraMap M H d) +
        algebraMap M H ((a - p) / q) := by
    rw [map_div₀, map_div₀, map_sub]
    field_simp
    ring
  rw [he] at hw ⊢
  exact affine_reduction_mem hv hr hm hu ht (d / q) ((a - p) / q) hw
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_in_base {M H : Type} [Field M] [Field H] [Algebra M H] [IsAlgClosed M]
    (z : H) [Algebra.IsAlgebraic (IntermediateField.adjoin M {z}) H]
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (hr : ∀ y ∈ IntermediateField.adjoin M {z}, ∃ a : M, v y = v (algebraMap M H a)) :
    ∀ y : H, ∃ a : M, v y = v (algebraMap M H a) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero (algebraMap M H)]⟩
  obtain ⟨V, hV⟩ := Tree322.exists_valuationSubring_of_nonarchimedean H H v hv
  have hmem (t : H) : t ∈ V ↔ v t ≤ 1 := hV t
  obtain ⟨n, b, hn, hb, hl, hu⟩ :=
    Tree322.val_pow (IntermediateField.adjoin M {z}) V y hy
  rw [hmem, map_div₀, div_le_one₀ (v.pos ((map_ne_zero _).mpr hb))] at hl
  rw [hmem, map_div₀, div_le_one₀ (v.pos (pow_ne_zero _ hy))] at hu
  obtain ⟨a, ha⟩ := hr b b.property
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  refine ⟨c, (pow_left_inj₀ (v.nonneg y) (v.nonneg _) hn.ne').mp ?_⟩
  rw [← map_pow, ← map_pow, ← map_pow, hc]
  exact (le_antisymm hl hu).trans ha
end Vert322

