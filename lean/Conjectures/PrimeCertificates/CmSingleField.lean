import Mathlib
import Conjectures.PrimeCertificates.CmSingleField.Eis
import Conjectures.PrimeCertificates.CmSingleField.Vieta
import Conjectures.PrimeCertificates.CmSingleField.Jacobi

namespace CmSingleFieldAux

open Eis

namespace Curve

noncomputable section

def Dmap {R : Type*} [CommRing R] (z : R × R) : R × R :=
  (z.1 * (z.1 - 8 * z.2) ^ 3, 64 * z.2 * (z.1 + z.2) ^ 3)

def Jmap {R : Type*} [CommRing R] (z : R × R) : R × R :=
  (-(z.1 + 4 * z.2) ^ 3, 27 * z.1 ^ 2 * z.2)

theorem map_Dmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R × R) :
    (f (Dmap z).1, f (Dmap z).2) = Dmap (f z.1, f z.2) := by
  simp only [Dmap, map_mul, map_sub, map_add, map_pow, map_ofNat]

theorem map_Jmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R × R) :
    (f (Jmap z).1, f (Jmap z).2) = Jmap (f z.1, f z.2) := by
  simp only [Jmap, map_neg, map_mul, map_add, map_pow, map_ofNat]

theorem map_Dmap_iter {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (z : R × R) :
    (f (Dmap^[n] z).1, f (Dmap^[n] z).2) = Dmap^[n] (f z.1, f z.2) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_Dmap]

theorem map_Jmap_iter {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (z : R × R) :
    (f (Jmap^[n] z).1, f (Jmap^[n] z).2) = Jmap^[n] (f z.1, f z.2) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_Jmap]

section FieldQ

variable {q : ℕ} [Fact q.Prime]

private theorem two_ne_zero_of_six_dvd (hq6 : 6 ∣ q - 1) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  have hq7 : 7 ≤ q := by
    have hp := (Fact.out : q.Prime).two_le
    obtain ⟨r, hr⟩ := hq6
    omega
  have := Nat.le_of_dvd (by decide) hd
  omega

private theorem three_ne_zero_of_six_dvd (hq6 : 6 ∣ q - 1) : (3 : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h
  have hq7 : 7 ≤ q := by
    have hp := (Fact.out : q.Prime).two_le
    obtain ⟨r, hr⟩ := hq6
    omega
  have := Nat.le_of_dvd (by decide) hd
  omega

def ProjEq (u v : ZMod q × ZMod q) : Prop :=
  u ≠ (0, 0) ∧ v ≠ (0, 0) ∧ u.1 * v.2 = v.1 * u.2

theorem projEq_refl {u : ZMod q × ZMod q} (hu : u ≠ (0, 0)) : ProjEq u u :=
  ⟨hu, hu, rfl⟩

theorem projEq_symm {u v : ZMod q × ZMod q} (h : ProjEq u v) : ProjEq v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem projEq_trans {u v w : ZMod q × ZMod q} (h1 : ProjEq u v) (h2 : ProjEq v w) :
    ProjEq u w := by
  refine ⟨h1.1, h2.2.1, ?_⟩
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h0 => h1.2.1 (Prod.ext hv1 h0)
    have hmul : v.2 * (u.1 * w.2) = v.2 * (w.1 * u.2) := by
      have ha : u.1 * v.2 = v.1 * u.2 := h1.2.2
      have hb : v.1 * w.2 = w.1 * v.2 := h2.2.2
      linear_combination w.2 * ha + u.2 * hb
    exact mul_left_cancel₀ hv2 hmul
  · have hmul : v.1 * (u.1 * w.2) = v.1 * (w.1 * u.2) := by
      have ha : u.1 * v.2 = v.1 * u.2 := h1.2.2
      have hb : v.1 * w.2 = w.1 * v.2 := h2.2.2
      linear_combination u.1 * hb + w.1 * ha
    exact mul_left_cancel₀ hv1 hmul

theorem projEq_iff_scale {u v : ZMod q × ZMod q} :
    ProjEq u v ↔ u ≠ (0, 0) ∧ ∃ c : ZMod q, c ≠ 0 ∧ v = (c * u.1, c * u.2) := by
  constructor
  · rintro ⟨hu, hv, heq⟩
    refine ⟨hu, ?_⟩
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := fun h0 => hu (Prod.ext hu1 h0)
      have hv1 : v.1 = 0 := by
        rw [hu1, zero_mul] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_right hu2
      have hv2 : v.2 ≠ 0 := fun h0 => hv (Prod.ext hv1 h0)
      refine ⟨v.2 * u.2⁻¹, mul_ne_zero hv2 (inv_ne_zero hu2), Prod.ext ?_ ?_⟩
      · rw [hu1, mul_zero, hv1]
      · field_simp [hu2]
    · have hv1 : v.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at heq
        have hv2 : v.2 = 0 := (mul_eq_zero.mp heq).resolve_left hu1
        exact hv (Prod.ext h0 hv2)
      refine ⟨v.1 * u.1⁻¹, mul_ne_zero hv1 (inv_ne_zero hu1), Prod.ext ?_ ?_⟩
      · field_simp [hu1]
      · apply mul_left_cancel₀ hu1
        calc u.1 * v.2 = v.1 * u.2 := heq
          _ = u.1 * (v.1 * u.1⁻¹ * u.2) := by field_simp [hu1]
  · rintro ⟨hu, c, hc, rfl⟩
    refine ⟨hu, ?_, by ring⟩
    intro h0
    apply hu
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [mul_eq_zero] at h1 h2
    exact Prod.ext (h1.resolve_left hc) (h2.resolve_left hc)

theorem Dmap_ne_zero (hq6 : 6 ∣ q - 1) {u : ZMod q × ZMod q} (hu : u ≠ (0, 0)) :
    Dmap u ≠ (0, 0) := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  intro h0
  have h1 : u.1 * (u.1 - 8 * u.2) ^ 3 = 0 := congrArg Prod.fst h0
  have h2' : 64 * u.2 * (u.1 + u.2) ^ 3 = 0 := congrArg Prod.snd h0
  have h64 : (64 : ZMod q) ≠ 0 := by
    rw [show (64 : ZMod q) = 2 ^ 6 by norm_num]; exact pow_ne_zero 6 h2
  have h9 : (9 : ZMod q) ≠ 0 := by
    rw [show (9 : ZMod q) = 3 ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  rcases mul_eq_zero.mp h1 with ha0 | ha8
  · have hb0 : u.2 ≠ 0 := fun h => hu (Prod.ext ha0 h)
    rw [ha0, zero_add] at h2'
    have : (64 : ZMod q) * u.2 ^ 4 = 0 := by linear_combination h2'
    exact (mul_eq_zero.mp this).elim h64 (pow_ne_zero 4 hb0)
  · have ha : u.1 = 8 * u.2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ha8)
    have hb0 : u.2 ≠ 0 := fun h => hu (Prod.ext (by rw [ha, h, mul_zero]) h)
    rw [ha] at h2'
    have hrew : 64 * u.2 * (8 * u.2 + u.2) ^ 3 = 64 * 9 ^ 3 * u.2 ^ 4 := by ring
    rw [hrew] at h2'
    exact (mul_eq_zero.mp h2').elim (mul_ne_zero h64 (pow_ne_zero 3 h9)) (pow_ne_zero 4 hb0)

theorem Jmap_ne_zero (hq6 : 6 ∣ q - 1) {u : ZMod q × ZMod q} (hu : u ≠ (0, 0)) :
    Jmap u ≠ (0, 0) := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  intro h0
  have h1 : -(u.1 + 4 * u.2) ^ 3 = 0 := congrArg Prod.fst h0
  have h2' : 27 * u.1 ^ 2 * u.2 = 0 := congrArg Prod.snd h0
  have h27 : (27 : ZMod q) ≠ 0 := by
    rw [show (27 : ZMod q) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have ha : u.1 + 4 * u.2 = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp h1)
  rcases mul_eq_zero.mp h2' with h27a | hb0
  · have ha0 : u.1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h27a).resolve_left h27)
    rw [ha0, zero_add] at ha
    exact hu (Prod.ext ha0 ((mul_eq_zero.mp ha).resolve_left h4))
  · rw [hb0, mul_zero, add_zero] at ha
    exact hu (Prod.ext ha hb0)

theorem Dmap_projEq (hq6 : 6 ∣ q - 1) {u v : ZMod q × ZMod q} (h : ProjEq u v) :
    ProjEq (Dmap u) (Dmap v) := by
  obtain ⟨hu, c, hc, rfl⟩ := projEq_iff_scale.mp h
  rw [projEq_iff_scale]
  refine ⟨Dmap_ne_zero hq6 hu, c ^ 4, pow_ne_zero 4 hc, Prod.ext ?_ ?_⟩
  · dsimp only [Dmap]; ring
  · dsimp only [Dmap]; ring

theorem Jmap_projEq (hq6 : 6 ∣ q - 1) {u v : ZMod q × ZMod q} (h : ProjEq u v) :
    ProjEq (Jmap u) (Jmap v) := by
  obtain ⟨hu, c, hc, rfl⟩ := projEq_iff_scale.mp h
  rw [projEq_iff_scale]
  refine ⟨Jmap_ne_zero hq6 hu, c ^ 3, pow_ne_zero 3 hc, Prod.ext ?_ ?_⟩
  · dsimp only [Jmap]; ring
  · dsimp only [Jmap]; ring

theorem Dmap_iter_projEq (hq6 : 6 ∣ q - 1) (n : ℕ) {u v : ZMod q × ZMod q} (h : ProjEq u v) :
    ProjEq (Dmap^[n] u) (Dmap^[n] v) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact Dmap_projEq hq6 ih

theorem Jmap_iter_projEq (hq6 : 6 ∣ q - 1) (n : ℕ) {u v : ZMod q × ZMod q} (h : ProjEq u v) :
    ProjEq (Jmap^[n] u) (Jmap^[n] v) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact Jmap_projEq hq6 ih

def curveB (B : ZMod q) : WeierstrassCurve (ZMod q) := ⟨0, 0, 0, 0, B⟩

theorem curveB_equation_iff (B x y : ZMod q) :
    (curveB B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + B ↔ _
  simp only [zero_mul, add_zero]

theorem curveB_nonsingular_iff (hq6 : 6 ∣ q - 1) {B : ZMod q} (hB : B ≠ 0) (x y : ZMod q) :
    (curveB B).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + B := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', curveB_equation_iff]
  change (y ^ 2 = x ^ 3 + B ∧ (0 * y - (3 * x ^ 2 + 2 * 0 * x + 0) ≠ 0 ∨ 2 * y + 0 * x + 0 ≠ 0)) ↔ _
  simp only [zero_mul, zero_sub, add_zero, mul_zero, neg_ne_zero]
  constructor
  · exact And.left
  · intro heq
    refine ⟨heq, ?_⟩
    by_contra hboth
    push Not at hboth
    have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
    have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
    have hx : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hboth.1).resolve_left h3)
    have hy : y = 0 := (mul_eq_zero.mp hboth.2).resolve_left h2
    rw [hx, hy] at heq
    simp at heq
    exact hB heq.symm

noncomputable def fintypePoint (B : ZMod q) : Fintype (curveB B).toAffine.Point := by
  classical
  let _ : Fintype (WithZero {xy : ZMod q × ZMod q // (curveB B).toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option _))
  exact Fintype.ofEquiv _ (curveB B).toAffine.nonsingularPointEquiv.symm

theorem card_curveB_point (hq6 : 6 ∣ q - 1) {B : ZMod q} (hB : B ≠ 0)
    [Fintype (curveB B).toAffine.Point] :
    Fintype.card (curveB B).toAffine.Point =
      1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + B)).card := by
  classical
  let _ : Fintype (WithZero {xy : ZMod q × ZMod q // (curveB B).toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option _))
  rw [Fintype.card_congr (curveB B).toAffine.nonsingularPointEquiv]
  change Fintype.card (Option {xy : ZMod q × ZMod q // (curveB B).toAffine.Nonsingular xy.1 xy.2}) = _
  rw [Fintype.card_option, add_comm]
  congr 1
  rw [Fintype.card_subtype]
  congr 1
  ext ⟨x, y⟩
  simp [curveB_nonsingular_iff hq6 hB]

private theorem exists_omega_q (hq6 : 6 ∣ q - 1) :
    ∃ ωq : ZMod q, ωq ^ 2 + ωq + 1 = 0 ∧ ωq ≠ 1 ∧ ωq ≠ 0 ∧ ωq ^ 3 = 1 := by
  obtain ⟨g, _, hord⟩ := Jacobi.exists_gen_units (q := q)
  set d := (q - 1) / 3
  have hd3 : 3 * d = q - 1 := by obtain ⟨r, hr⟩ := hq6; omega
  have hdpos : 0 < d := by
    obtain ⟨r, hr⟩ := hq6
    have hp := (Fact.out : q.Prime).two_le
    omega
  set u : (ZMod q)ˣ := g ^ d
  set ωq : ZMod q := (u : ZMod q)
  have hω3 : ωq ^ 3 = 1 := by
    have hu3 : u ^ 3 = 1 := by
      dsimp only [u]; rw [← pow_mul, mul_comm, hd3, ← hord, pow_orderOf_eq_one]
    calc ωq ^ 3 = ((u ^ 3 : (ZMod q)ˣ) : ZMod q) := by dsimp only [ωq]; push_cast; rfl
      _ = 1 := by rw [hu3]; rfl
  have hω1 : ωq ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    have hdvd : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have := Nat.le_of_dvd hdpos hdvd
    omega
  have hω0 : ωq ≠ 0 := u.ne_zero
  have hωsq : ωq ^ 2 + ωq + 1 = 0 := by
    have hfac : (ωq - 1) * (ωq ^ 2 + ωq + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  exact ⟨ωq, hωsq, hω1, hω0, hω3⟩

def mulOmegaFun {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0) (hω3 : ωq ^ 3 = 1) :
    (curveB B).toAffine.Point → (curveB B).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (ωq * x) y (by
      rw [curveB_nonsingular_iff hq6 hB] at h ⊢
      rw [mul_pow, hω3, one_mul]; exact h)

private theorem curveB_addX (B x₁ x₂ ℓ : ZMod q) :
    (curveB B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX]
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = _
  ring

private theorem curveB_addY (B x₁ x₂ y₁ ℓ : ZMod q) :
    (curveB B).toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, curveB_addX]
  change -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) - 0 * (ℓ ^ 2 - x₁ - x₂) - 0 = _
  ring

noncomputable def mulOmegaHom {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) :
    (curveB B).toAffine.Point →+ (curveB B).toAffine.Point where
  toFun := mulOmegaFun hq6 hB hω3
  map_zero' := rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rfl
    · rcases Q with _ | ⟨x₂, y₂, h₂⟩
      · rfl
      · have hneg : ∀ x y : ZMod q, (curveB B).toAffine.negY x y = -y := fun x y => by
          simp [WeierstrassCurve.Affine.negY, curveB]
        by_cases hxy : x₁ = x₂ ∧ y₁ = (curveB B).toAffine.negY x₂ y₂
        · have hxy' : ωq * x₁ = ωq * x₂ ∧ y₁ = (curveB B).toAffine.negY (ωq * x₂) y₂ := by
            rw [hneg] at hxy ⊢; exact ⟨congrArg (ωq * ·) hxy.1, hxy.2⟩
          dsimp only [mulOmegaFun]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
              WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          rfl
        · have hxy' : ¬ (ωq * x₁ = ωq * x₂ ∧ y₁ = (curveB B).toAffine.negY (ωq * x₂) y₂) := by
            intro h'
            rw [hneg] at h'
            exact hxy ⟨mul_left_cancel₀ hω0 h'.1, by rw [hneg]; exact h'.2⟩
          dsimp only [mulOmegaFun]
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
              WeierstrassCurve.Affine.Point.add_some hxy']
          dsimp only [mulOmegaFun]
          congr 1
          · let ℓ := (curveB B).toAffine.slope x₁ x₂ y₁ y₂
            let ℓ' := (curveB B).toAffine.slope (ωq * x₁) (ωq * x₂) y₁ y₂
            have hℓ : ℓ' = ωq ^ 2 * ℓ := by
              dsimp only [ℓ, ℓ']
              by_cases hx : x₁ = x₂
              · have hy : y₁ ≠ (curveB B).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
                have hy' : y₁ ≠ (curveB B).toAffine.negY (ωq * x₂) y₂ := by
                  rw [hneg] at hy ⊢; exact hy
                rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy,
                    WeierstrassCurve.Affine.slope_of_Y_ne (congrArg (ωq * ·) hx) hy']
                change (3 * (ωq * x₁) ^ 2 + 2 * 0 * (ωq * x₁) + 0 - 0 * y₁) / (y₁ - (-y₁ - 0 * (ωq * x₁) - 0)) =
                  ωq ^ 2 * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + 0 - 0 * y₁) / (y₁ - (-y₁ - 0 * x₁ - 0)))
                ring
              · have hx' : ωq * x₁ ≠ ωq * x₂ := fun h => hx (mul_left_cancel₀ hω0 h)
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
                    WeierstrassCurve.Affine.slope_of_X_ne hx']
                have hsub : ωq * x₁ - ωq * x₂ = ωq * (x₁ - x₂) := by ring
                rw [hsub]
                have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
                field_simp [hω0, hdiff]
                linear_combination (y₁ - y₂) * hω3.symm
            rw [curveB_addX, curveB_addX]
            change ωq * (ℓ ^ 2 - x₁ - x₂) = ℓ' ^ 2 - ωq * x₁ - ωq * x₂
            rw [hℓ]
            linear_combination ℓ ^ 2 * ωq * hω3.symm
          · let ℓ := (curveB B).toAffine.slope x₁ x₂ y₁ y₂
            let ℓ' := (curveB B).toAffine.slope (ωq * x₁) (ωq * x₂) y₁ y₂
            have hℓ : ℓ' = ωq ^ 2 * ℓ := by
              dsimp only [ℓ, ℓ']
              by_cases hx : x₁ = x₂
              · have hy : y₁ ≠ (curveB B).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
                have hy' : y₁ ≠ (curveB B).toAffine.negY (ωq * x₂) y₂ := by
                  rw [hneg] at hy ⊢; exact hy
                rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy,
                    WeierstrassCurve.Affine.slope_of_Y_ne (congrArg (ωq * ·) hx) hy']
                change (3 * (ωq * x₁) ^ 2 + 2 * 0 * (ωq * x₁) + 0 - 0 * y₁) / (y₁ - (-y₁ - 0 * (ωq * x₁) - 0)) =
                  ωq ^ 2 * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + 0 - 0 * y₁) / (y₁ - (-y₁ - 0 * x₁ - 0)))
                ring
              · have hx' : ωq * x₁ ≠ ωq * x₂ := fun h => hx (mul_left_cancel₀ hω0 h)
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
                    WeierstrassCurve.Affine.slope_of_X_ne hx']
                have hsub : ωq * x₁ - ωq * x₂ = ωq * (x₁ - x₂) := by ring
                rw [hsub]
                have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
                field_simp [hω0, hdiff]
                linear_combination (y₁ - y₂) * hω3.symm
            rw [curveB_addY, curveB_addY]
            change -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) = -(ℓ' * (ℓ' ^ 2 - ωq * x₁ - ωq * x₂ - ωq * x₁) + y₁)
            rw [hℓ]
            linear_combination (ℓ ^ 3 * (ωq ^ 3 + 1) - ℓ * (2 * x₁ + x₂)) * hω3

private theorem mulOmega_sq_add {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (P : (curveB B).toAffine.Point) :
    let φ := mulOmegaHom hq6 hB hω0 hω3
    φ (φ P) + φ P + P = 0 := by
  intro φ
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hneg : ∀ a b : ZMod q, (curveB B).toAffine.negY a b = -b := fun a b => by
      simp [WeierstrassCurve.Affine.negY, curveB]
    have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
    by_cases hx : x = 0
    · subst hx
      have hφP : φ (.some 0 y h) = .some 0 y h := by
        change WeierstrassCurve.Affine.Point.some (ωq * 0) y _ = _
        congr 1; ring
      rw [hφP, hφP]
      have hy0 : y ≠ 0 := by
        intro h0
        have heq := (curveB_nonsingular_iff hq6 hB 0 y).mp h
        rw [h0] at heq; simp at heq; exact hB heq.symm
      have hy_ne : y ≠ (curveB B).toAffine.negY 0 y := by
        rw [hneg]; intro heq
        exact (mul_eq_zero.mp (by linear_combination heq : (2 : ZMod q) * y = 0)).elim h2 hy0
      have hadd : WeierstrassCurve.Affine.Point.some 0 y h + .some 0 y h =
          -WeierstrassCurve.Affine.Point.some 0 y h := by
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
            WeierstrassCurve.Affine.Point.neg_some]
        have hslope0 : (curveB B).toAffine.slope 0 0 y y = 0 := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
          change (3 * 0 ^ 2 + 2 * 0 * 0 + 0 - 0 * y) / (y - (-y - 0 * 0 - 0)) = 0
          simp
        congr 1
        · simp only [WeierstrassCurve.Affine.addX, hslope0]
          change 0 ^ 2 + 0 * 0 - 0 - 0 - 0 = 0; ring
        · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.addX, hslope0, WeierstrassCurve.Affine.negY]
          change -(0 * (0 ^ 2 + 0 * 0 - 0 - 0 - 0 - 0) + y) - 0 * (0 ^ 2 + 0 * 0 - 0 - 0 - 0) - 0 =
            -y - 0 * 0 - 0
          ring
      rw [hadd, neg_add_cancel]
    · have hne : ωq * x ≠ x := by
        intro heq
        have : (ωq - 1) * x = 0 := by linear_combination heq
        exact (mul_eq_zero.mp this).elim (sub_ne_zero.mpr hω1) hx
      have hadd : φ (.some x y h) + .some x y h = -(φ (φ (.some x y h))) := by
        change WeierstrassCurve.Affine.Point.some (ωq * x) y _ + .some x y h =
          -WeierstrassCurve.Affine.Point.some (ωq * (ωq * x)) y _
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne, WeierstrassCurve.Affine.Point.neg_some]
        have hslope0 : (curveB B).toAffine.slope (ωq * x) x y y = 0 := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hne, sub_self, zero_div]
        congr 1
        · simp only [WeierstrassCurve.Affine.addX, hslope0]
          change 0 ^ 2 + 0 * 0 - 0 - ωq * x - x = ωq * (ωq * x)
          linear_combination -x * hωsq
        · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            hslope0, WeierstrassCurve.Affine.negY]
          change -(0 * (_ - ωq * x) + y) - 0 * _ - 0 = -y - 0 * (ωq * (ωq * x)) - 0
          ring
      rw [add_assoc, hadd, add_neg_cancel]

noncomputable def act {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (z : Eis) (P : (curveB B).toAffine.Point) :
    (curveB B).toAffine.Point :=
  z.a • P + z.b • mulOmegaHom hq6 hB hω0 hω3 P

private theorem act_zero {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 0 P = 0 := by
  simp [act]

private theorem act_one {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 1 P = P := by
  simp [act]

private theorem act_two {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 2 P = P + P := by
  simp [act, two_zsmul]

private theorem act_lam {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 lam P = P - mulOmegaHom hq6 hB hω0 hω3 P := by
  simp [act, lam, sub_eq_add_neg]

private theorem act_natCast {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (n : ℕ) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 (n : Eis) P = n • P := by
  simp [act]

private theorem act_add_left {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (x y : Eis) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 (x + y) P = act hq6 hB hω0 hω3 x P + act hq6 hB hω0 hω3 y P := by
  simp only [act, add_a, add_b, add_zsmul]
  abel

private theorem act_add_right {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (z : Eis) (P Q : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 z (P + Q) = act hq6 hB hω0 hω3 z P + act hq6 hB hω0 hω3 z Q := by
  simp only [act, map_add, zsmul_add]
  abel

private theorem act_zero_right {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (z : Eis) :
    act hq6 hB hω0 hω3 z 0 = 0 := by
  simp only [act, map_zero, zsmul_zero, add_zero]

private theorem act_mul {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (x y : Eis) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 (x * y) P = act hq6 hB hω0 hω3 x (act hq6 hB hω0 hω3 y P) := by
  set φ := mulOmegaHom hq6 hB hω0 hω3
  have hφ2 : φ (φ P) = -φ P - P := by
    have h0 := mulOmega_sq_add hq6 hB hωsq hω1 hω0 hω3 P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h0]
      _ = -φ P - P := by abel
  dsimp only [act]
  change (x * y).a • P + (x * y).b • φ P =
    x.a • (y.a • P + y.b • φ P) + x.b • φ (y.a • P + y.b • φ P)
  simp only [map_add, map_zsmul, hφ2, zsmul_add, zsmul_sub, zsmul_neg, mul_a, mul_b,
    sub_zsmul, add_zsmul, mul_zsmul]
  abel

private theorem act_pow_iter {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (z : Eis) (n : ℕ) (P : (curveB B).toAffine.Point) :
    act hq6 hB hω0 hω3 (z ^ n) P = (act hq6 hB hω0 hω3 z)^[n] P := by
  induction n with
  | zero => simp [act_one]
  | succ n ih =>
    rw [pow_succ', act_mul hq6 hB hωsq hω1 hω0 hω3, ih, Function.iterate_succ_apply']

noncomputable def actPointHom {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    Eis →+ (curveB B).toAffine.Point where
  toFun z := act hq6 hB hω0 hω3 z P
  map_zero' := act_zero hq6 hB hω0 hω3 P
  map_add' x y := act_add_left hq6 hB hω0 hω3 x y P

noncomputable def actElemHom {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (z : Eis) :
    (curveB B).toAffine.Point →+ (curveB B).toAffine.Point where
  toFun P := act hq6 hB hω0 hω3 z P
  map_zero' := act_zero_right hq6 hB hω0 hω3 z
  map_add' P Q := act_add_right hq6 hB hω0 hω3 z P Q

def πB (B : ZMod q) : (curveB B).toAffine.Point → ZMod q × ZMod q
  | .zero => (1, 0)
  | .some x _ _ => (x ^ 3, B)

private theorem πB_ne_zero {B : ZMod q} (hB : B ≠ 0) (P : (curveB B).toAffine.Point) :
    πB B P ≠ (0, 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · intro h0; exact one_ne_zero (congrArg Prod.fst h0)
  · intro h0; exact hB (congrArg Prod.snd h0)

private theorem πB_act_two {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1) (P : (curveB B).toAffine.Point) :
    ProjEq (πB B (act hq6 hB hω0 hω3 2 P)) (Dmap (πB B P)) := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  rw [act_two]
  rcases P with _ | ⟨x, y, h⟩
  · change ProjEq (1, 0) (Dmap (1, 0))
    refine ⟨by intro h0; exact one_ne_zero (congrArg Prod.fst h0),
            Dmap_ne_zero hq6 (by intro h0; exact one_ne_zero (congrArg Prod.fst h0)), ?_⟩
    simp [Dmap]
  · have heq : y ^ 2 = x ^ 3 + B := (curveB_nonsingular_iff hq6 hB x y).mp h
    have hneg : (curveB B).toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, curveB]
    by_cases hy0 : y = 0
    · have hyneg : y = (curveB B).toAffine.negY x y := by rw [hneg, hy0, neg_zero]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hyneg]
      refine ⟨πB_ne_zero hB 0, Dmap_ne_zero hq6 (πB_ne_zero hB (.some x y h)), ?_⟩
      change (1 : ZMod q) * (64 * B * (x ^ 3 + B) ^ 3) = (x ^ 3 * (x ^ 3 - 8 * B) ^ 3) * 0
      rw [← heq, hy0]; ring
    · have hy_ne : y ≠ (curveB B).toAffine.negY x y := by
        rw [hneg]; intro h'
        exact (mul_eq_zero.mp (by linear_combination h' : (2 : ZMod q) * y = 0)).elim h2 hy0
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
      refine ⟨πB_ne_zero hB _, Dmap_ne_zero hq6 (πB_ne_zero hB (.some x y h)), ?_⟩
      change ((curveB B).toAffine.addX x x ((curveB B).toAffine.slope x x y y)) ^ 3 *
        (64 * B * (x ^ 3 + B) ^ 3) = (x ^ 3 * (x ^ 3 - 8 * B) ^ 3) * B
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
      have hslope_eq : (curveB B).toAffine.addX x x
          ((3 * x ^ 2 + 2 * (curveB B).toAffine.a₂ * x + (curveB B).toAffine.a₄ - (curveB B).toAffine.a₁ * y) /
            (y - (curveB B).toAffine.negY x y)) = ((3 * x ^ 2) / (2 * y)) ^ 2 - x - x := by
        change ((3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - (-y - 0 * x - 0))) ^ 2 +
          0 * ((3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - (-y - 0 * x - 0))) - 0 - x - x = _
        have h2y : y - (-y - 0 * x - 0) = 2 * y := by ring
        rw [h2y]; ring
      rw [hslope_eq]
      have h4ne : (4 : ZMod q) ≠ 0 := by
        rw [show (4 : ZMod q) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
      have hx3B : x ^ 3 + B ≠ 0 := by rw [← heq]; exact pow_ne_zero 2 hy0
      have hx2 : ((3 * x ^ 2) / (2 * y)) ^ 2 - x - x =
          (x * (x ^ 3 - 8 * B)) / (4 * (x ^ 3 + B)) := by
        field_simp [h2, hy0, h4ne, hx3B]
        rw [heq]; ring
      rw [hx2]
      field_simp [h4ne, hx3B]
      ring

private theorem πB_act_lam {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (P : (curveB B).toAffine.Point) :
    ProjEq (πB B (act hq6 hB hω0 hω3 lam P)) (Jmap (πB B P)) := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  rw [act_lam, sub_eq_add_neg]
  rcases P with _ | ⟨x, y, h⟩
  · change ProjEq (1, 0) (Jmap (1, 0))
    refine ⟨πB_ne_zero hB 0, Jmap_ne_zero hq6 (πB_ne_zero hB 0), ?_⟩
    simp [Jmap]
  · have heq : y ^ 2 = x ^ 3 + B := (curveB_nonsingular_iff hq6 hB x y).mp h
    by_cases hx0 : x = 0
    · subst hx0
      have hφP : mulOmegaHom hq6 hB hω0 hω3 (.some 0 y h) = .some 0 y h := by
        change WeierstrassCurve.Affine.Point.some (ωq * 0) y _ = _
        congr 1; ring
      rw [hφP, add_neg_cancel]
      refine ⟨πB_ne_zero hB 0, Jmap_ne_zero hq6 (πB_ne_zero hB (.some 0 y h)), ?_⟩
      simp [πB, Jmap]
    · have hne : x ≠ ωq * x := by
        intro heq'
        have : (ωq - 1) * x = 0 := by linear_combination -heq'
        exact (mul_eq_zero.mp this).elim (sub_ne_zero.mpr hω1) hx0
      change ProjEq (πB B (WeierstrassCurve.Affine.Point.some x y h +
        -WeierstrassCurve.Affine.Point.some (ωq * x) y _)) (Jmap (x ^ 3, B))
      rw [WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.add_of_X_ne hne]
      refine ⟨πB_ne_zero hB _, Jmap_ne_zero hq6 (πB_ne_zero hB (.some x y h)), ?_⟩
      change ((curveB B).toAffine.addX x (ωq * x)
        ((curveB B).toAffine.slope x (ωq * x) y ((curveB B).toAffine.negY (ωq * x) y))) ^ 3 *
        (27 * (x ^ 3) ^ 2 * B) = (-(x ^ 3 + 4 * B) ^ 3) * B
      rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
      have hadd_eq : (curveB B).toAffine.addX x (ωq * x)
          ((y - (curveB B).toAffine.negY (ωq * x) y) / (x - ωq * x)) =
          ((2 * y) / (x * (1 - ωq))) ^ 2 - x - ωq * x := by
        change ((y - (-y - 0 * (ωq * x) - 0)) / (x - ωq * x)) ^ 2 +
          0 * ((y - (-y - 0 * (ωq * x) - 0)) / (x - ωq * x)) - 0 - x - ωq * x = _
        have h1 : y - (-y - 0 * (ωq * x) - 0) = 2 * y := by ring
        have h2' : x - ωq * x = x * (1 - ωq) := by ring
        rw [h1, h2']; ring
      rw [hadd_eq]
      have h1mω0 : 1 - ωq ≠ 0 := sub_ne_zero.mpr hω1.symm
      have hx3 : ((2 * y) / (x * (1 - ωq))) ^ 2 - x - ωq * x =
          -(x ^ 3 + 4 * B) / (3 * ωq * x ^ 2) := by
        have h1mω : (1 - ωq) ^ 2 = -3 * ωq := by linear_combination hωsq
        field_simp [hx0, h1mω0, h3, hω0]
        rw [heq, h1mω]
        linear_combination (9 * ωq * x ^ 3) * hωsq
      rw [hx3]
      field_simp [h3, hω0, hx0]
      rw [hω3]; ring

private theorem πB_act_combo {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (k m : ℕ) (P : (curveB B).toAffine.Point) :
    ProjEq (πB B (act hq6 hB hω0 hω3 ((2 : Eis) ^ k * lam ^ m) P))
      (Dmap^[k] (Jmap^[m] (πB B P))) := by
  rw [act_mul hq6 hB hωsq hω1 hω0 hω3, act_pow_iter hq6 hB hωsq hω1 hω0 hω3,
      act_pow_iter hq6 hB hωsq hω1 hω0 hω3]
  have hJ : ∀ n : ℕ, ∀ R : (curveB B).toAffine.Point,
      ProjEq (πB B ((act hq6 hB hω0 hω3 lam)^[n] R)) (Jmap^[n] (πB B R)) := by
    intro n
    induction n with
    | zero => intro R; exact projEq_refl (πB_ne_zero hB R)
    | succ n ih =>
      intro R
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact projEq_trans (πB_act_lam hq6 hB hωsq hω1 hω0 hω3 _) (Jmap_projEq hq6 (ih R))
  have hD : ∀ n : ℕ, ∀ R : (curveB B).toAffine.Point,
      ProjEq (πB B ((act hq6 hB hω0 hω3 2)^[n] R)) (Dmap^[n] (πB B R)) := by
    intro n
    induction n with
    | zero => intro R; exact projEq_refl (πB_ne_zero hB R)
    | succ n ih =>
      intro R
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact projEq_trans (πB_act_two hq6 hB hω0 hω3 _) (Dmap_projEq hq6 (ih R))
  exact projEq_trans (hD k _) (Dmap_iter_projEq hq6 k (hJ m P))

private theorem projEq_eight_one_iff {B ωq : ZMod q} (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    (Q : (curveB B).toAffine.Point) :
    ProjEq (πB B Q) (8, 1) ↔
      act hq6 hB hω0 hω3 (2 * lam) Q = 0 ∧
      act hq6 hB hω0 hω3 2 Q ≠ 0 ∧
      act hq6 hB hω0 hω3 lam Q ≠ 0 := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  have h8 : (8 : ZMod q) ≠ 0 := by
    rw [show (8 : ZMod q) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h9 : (9 : ZMod q) ≠ 0 := by
    rw [show (9 : ZMod q) = 3 ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  have hzero_iff : ∀ R : (curveB B).toAffine.Point, R = 0 ↔ (πB B R).2 = 0 := by
    intro R
    rcases R with _ | ⟨x, y, h⟩
    · simp [πB]; rfl
    · simp [πB, hB, WeierstrassCurve.Affine.Point.some_ne_zero]
  have h2_iff : ∀ R : (curveB B).toAffine.Point,
      act hq6 hB hω0 hω3 2 R = 0 ↔ (Dmap (πB B R)).2 = 0 := by
    intro R
    rw [hzero_iff]
    obtain ⟨_, c, hc, heq⟩ := projEq_iff_scale.mp (πB_act_two hq6 hB hω0 hω3 R)
    have h2' := congrArg Prod.snd heq
    dsimp only at h2'
    rw [h2', mul_eq_zero]
    simp [hc]
  have hlam_iff : ∀ R : (curveB B).toAffine.Point,
      act hq6 hB hω0 hω3 lam R = 0 ↔ (Jmap (πB B R)).2 = 0 := by
    intro R
    rw [hzero_iff]
    obtain ⟨_, c, hc, heq⟩ := projEq_iff_scale.mp (πB_act_lam hq6 hB hωsq hω1 hω0 hω3 R)
    have h2' := congrArg Prod.snd heq
    dsimp only at h2'
    rw [h2', mul_eq_zero]
    simp [hc]
  have h2lam_iff : act hq6 hB hω0 hω3 (2 * lam) Q = 0 ↔
      (Jmap (Dmap (πB B Q))).2 = 0 := by
    rw [mul_comm, act_mul hq6 hB hωsq hω1 hω0 hω3, hlam_iff]
    obtain ⟨_, c, hc, heq⟩ := projEq_iff_scale.mp (Jmap_projEq hq6 (πB_act_two hq6 hB hω0 hω3 Q))
    have h2' := congrArg Prod.snd heq
    dsimp only at h2'
    rw [h2', mul_eq_zero]
    simp [hc]
  constructor
  · intro h81
    rcases Q with _ | ⟨x, y, h⟩
    · exfalso
      have := h81.2.2
      simp [πB] at this
    · have hx3 : x ^ 3 = 8 * B := by
        have := h81.2.2
        simp [πB] at this
        exact this
      refine ⟨?_, ?_, ?_⟩
      · rw [h2lam_iff]
        simp only [πB, Dmap, Jmap, hx3]
        ring
      · rw [ne_eq, h2_iff]
        simp only [πB, Dmap, hx3]
        have h64 : (64 : ZMod q) ≠ 0 := by
          rw [show (64 : ZMod q) = 2 ^ 6 by norm_num]; exact pow_ne_zero 6 h2
        have hrew : 64 * B * (8 * B + B) ^ 3 = 64 * 9 ^ 3 * B ^ 4 := by ring
        rw [hrew]
        exact mul_ne_zero (mul_ne_zero h64 (pow_ne_zero 3 h9)) (pow_ne_zero 4 hB)
      · rw [ne_eq, hlam_iff]
        simp only [πB, Jmap, hx3]
        have h27 : (27 : ZMod q) ≠ 0 := by
          rw [show (27 : ZMod q) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
        have hrew : 27 * (8 * B) ^ 2 * B = 27 * 8 ^ 2 * B ^ 3 := by ring
        rw [hrew]
        exact mul_ne_zero (mul_ne_zero h27 (pow_ne_zero 2 h8)) (pow_ne_zero 3 hB)
  · rintro ⟨h2lam0, h2ne, hlamne⟩
    rcases Q with _ | ⟨x, y, h⟩
    · exfalso; exact h2ne (act_zero_right hq6 hB hω0 hω3 2)
    · rw [h2lam_iff] at h2lam0
      rw [ne_eq, h2_iff] at h2ne
      rw [ne_eq, hlam_iff] at hlamne
      simp only [πB, Dmap, Jmap] at h2lam0 h2ne hlamne
      have h27 : (27 : ZMod q) ≠ 0 := by
        rw [show (27 : ZMod q) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
      have h64 : (64 : ZMod q) ≠ 0 := by
        rw [show (64 : ZMod q) = 2 ^ 6 by norm_num]; exact pow_ne_zero 6 h2
      have hx0 : x ^ 3 ≠ 0 := fun h0 => hlamne (by rw [h0]; ring)
      have h1 : x ^ 3 * (x ^ 3 - 8 * B) ^ 3 = 0 := by
        rcases mul_eq_zero.mp h2lam0 with hleft | hright
        · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hleft).resolve_left h27)
        · exact absurd hright h2ne
      have hx3 : x ^ 3 = 8 * B := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hx0))
      refine ⟨πB_ne_zero hB _, by intro h0; exact one_ne_zero (congrArg Prod.snd h0), ?_⟩
      simp [πB, hx3]

private theorem dvd_prime_pow_drop {p b g : Eis} (hp : Prime p) (hcop : IsRelPrime p b) :
    ∀ n : ℕ, g ∣ p ^ n * b → ¬ p ^ n ∣ g → g ∣ p ^ (n - 1) * b := by
  intro n hdiv hndiv
  cases n with
  | zero => exact absurd (by simpa using one_dvd g) hndiv
  | succ n =>
    obtain ⟨w, hw⟩ := hdiv
    by_cases hpw : p ∣ w
    · obtain ⟨w', rfl⟩ := hpw
      refine ⟨w', ?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      calc p * (p ^ n * b) = p ^ (n + 1) * b := by rw [pow_succ']; ring
        _ = g * (p * w') := hw
        _ = p * (g * w') := by ring
    · exfalso
      have hcpw : IsRelPrime p w := (hp.irreducible.isRelPrime_iff_not_dvd).mpr hpw
      have hcpnw : IsRelPrime (p ^ (n + 1)) w := hcpw.pow_left
      have hpd : p ^ (n + 1) ∣ g * w := ⟨b, hw.symm⟩
      exact hndiv (hcpnw.dvd_of_dvd_mul_right hpd)

private theorem ann_eq_alpha {a c : ℕ} (ha : 1 ≤ a) {B ωq : ZMod q}
    (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    {P : (curveB B).toAffine.Point}
    (hQ : ProjEq (πB B (act hq6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P)) (8, 1)) :
    ∀ z : Eis, act hq6 hB hω0 hω3 z P = 0 ↔ (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) ∣ z := by
  have ⟨h2lam0, h2ne, hlamne⟩ := (projEq_eight_one_iff hq6 hB hωsq hω1 hω0 hω3 _).mp hQ
  set m : Eis := (2 : Eis) ^ a * lam ^ (2 * c + 1)
  have h2a_pow : (2 : Eis) ^ a = (2 : Eis) ^ (a - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have hm_eq : m = (2 * lam) * ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) := by
    dsimp only [m]
    rw [pow_succ lam (2 * c), h2a_pow]
    ring
  have hm0 : act hq6 hB hω0 hω3 m P = 0 := by
    rw [hm_eq, act_mul hq6 hB hωsq hω1 hω0 hω3, h2lam0]
  have hassoc := alpha_associated a c
  intro z
  rw [hassoc.dvd_iff_dvd_left]
  constructor
  · intro hz0
    set g := EuclideanDomain.gcd z m
    have hg0 : act hq6 hB hω0 hω3 g P = 0 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab z m
      rw [show g = z * EuclideanDomain.gcdA z m + m * EuclideanDomain.gcdB z m from hbez,
          act_add_left, mul_comm z, act_mul hq6 hB hωsq hω1 hω0 hω3, hz0, act_zero_right,
          mul_comm m, act_mul hq6 hB hωsq hω1 hω0 hω3, hm0, act_zero_right, add_zero]
    have hgm : g ∣ m := EuclideanDomain.gcd_dvd_right z m
    have h2a : (2 : Eis) ^ a ∣ g := by
      by_contra hnd
      have hdrop : g ∣ (2 : Eis) ^ (a - 1) * lam ^ (2 * c + 1) :=
        dvd_prime_pow_drop two_prime (isRelPrime_two_lam.pow_right) a hgm hnd
      obtain ⟨w, hw⟩ := hdrop
      have h0 : act hq6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c + 1)) P = 0 := by
        rw [hw, mul_comm, act_mul hq6 hB hωsq hω1 hω0 hω3, hg0, act_zero_right]
      have hrew : (2 : Eis) ^ (a - 1) * lam ^ (2 * c + 1) =
          lam * ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) := by rw [pow_succ]; ring
      rw [hrew, act_mul hq6 hB hωsq hω1 hω0 hω3] at h0
      exact hlamne h0
    have hlamc : lam ^ (2 * c + 1) ∣ g := by
      by_contra hnd
      have hgm' : g ∣ lam ^ (2 * c + 1) * (2 : Eis) ^ a := by rwa [mul_comm]
      have hdrop : g ∣ lam ^ (2 * c) * (2 : Eis) ^ a :=
        dvd_prime_pow_drop lam_prime (isRelPrime_two_lam.symm.pow_right) (2 * c + 1) hgm' hnd
      obtain ⟨w, hw⟩ := hdrop
      have h0 : act hq6 hB hω0 hω3 (lam ^ (2 * c) * (2 : Eis) ^ a) P = 0 := by
        rw [hw, mul_comm, act_mul hq6 hB hωsq hω1 hω0 hω3, hg0, act_zero_right]
      have hrew : lam ^ (2 * c) * (2 : Eis) ^ a =
          2 * ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) := by
        rw [h2a_pow]; ring
      rw [hrew, act_mul hq6 hB hωsq hω1 hω0 hω3] at h0
      exact h2ne h0
    have hcop : IsRelPrime ((2 : Eis) ^ a) (lam ^ (2 * c + 1)) :=
      (isRelPrime_two_lam.pow_left).pow_right
    have hmg : m ∣ g := hcop.mul_dvd h2a hlamc
    exact hmg.trans (EuclideanDomain.gcd_dvd_left z m)
  · rintro ⟨w, rfl⟩
    rw [mul_comm, act_mul hq6 hB hωsq hω1 hω0 hω3, hm0, act_zero_right]

private theorem H_dvd_card_curveB {a c : ℕ} (ha : 1 ≤ a) {B ωq : ZMod q}
    (hq6 : 6 ∣ q - 1) (hB : B ≠ 0)
    (hωsq : ωq ^ 2 + ωq + 1 = 0) (hω1 : ωq ≠ 1) (hω0 : ωq ≠ 0) (hω3 : ωq ^ 3 = 1)
    {P : (curveB B).toAffine.Point}
    (hQ : ProjEq (πB B (act hq6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P)) (8, 1)) :
    3 * (2 ^ a * 3 ^ c) ^ 2 ∣
      1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + B)).card := by
  classical
  letI : Fintype (curveB B).toAffine.Point := fintypePoint B
  rw [← card_curveB_point hq6 hB]
  set t : ℕ := 2 ^ a * 3 ^ c
  set α : Eis := (t : Eis) * lam
  have htpos : 0 < t := by positivity
  have hann := ann_eq_alpha ha hq6 hB hωsq hω1 hω0 hω3 hQ
  let S : AddSubgroup (curveB B).toAffine.Point := (actPointHom hq6 hB hω0 hω3 P).range
  have hbij : Function.Bijective (fun p : Fin (3 * t) × Fin t =>
      (⟨act hq6 hB hω0 hω3 ⟨(p.1.1 : ℤ), (p.2.1 : ℤ)⟩ P, ⟨_, rfl⟩⟩ : S)) := by
    constructor
    · intro p₁ p₂ heq
      have h0 : act hq6 hB hω0 hω3 (⟨(p₁.1.1 : ℤ) - (p₂.1.1 : ℤ), (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)⟩ : Eis) P = 0 := by
        have hval : act hq6 hB hω0 hω3 ⟨(p₁.1.1 : ℤ), (p₁.2.1 : ℤ)⟩ P =
            act hq6 hB hω0 hω3 ⟨(p₂.1.1 : ℤ), (p₂.2.1 : ℤ)⟩ P := congrArg Subtype.val heq
        have hsub : (⟨(p₁.1.1 : ℤ) - (p₂.1.1 : ℤ), (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)⟩ : Eis) =
            ⟨(p₁.1.1 : ℤ), (p₁.2.1 : ℤ)⟩ + -⟨(p₂.1.1 : ℤ), (p₂.2.1 : ℤ)⟩ := by
          apply Eis.ext <;> (simp; ring)
        rw [hsub, act_add_left]
        have hneg : act hq6 hB hω0 hω3 (-⟨(p₂.1.1 : ℤ), (p₂.2.1 : ℤ)⟩) P =
            -act hq6 hB hω0 hω3 ⟨(p₂.1.1 : ℤ), (p₂.2.1 : ℤ)⟩ P := by
          exact map_neg (actPointHom hq6 hB hω0 hω3 P) _
        rw [hneg, hval, add_neg_cancel]
      obtain ⟨w, hw⟩ := (hann _).mp h0
      have hw' : (⟨(p₁.1.1 : ℤ) - (p₂.1.1 : ℤ), (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)⟩ : Eis) =
          (t : Eis) * lam * w := hw
      have ha_eq := congrArg Eis.a hw'
      have hb_eq := congrArg Eis.b hw'
      simp only [mul_a, mul_b, natCast_a, natCast_b, lam] at ha_eq hb_eq
      have h1 : (p₁.1.1 : ℤ) < 3 * (t : ℤ) := by exact_mod_cast p₁.1.2
      have h2 : (p₂.1.1 : ℤ) < 3 * (t : ℤ) := by exact_mod_cast p₂.1.2
      have h3 : (p₁.2.1 : ℤ) < (t : ℤ) := by exact_mod_cast p₁.2.2
      have h4 : (p₂.2.1 : ℤ) < (t : ℤ) := by exact_mod_cast p₂.2.2
      have ha_clean : (p₁.1.1 : ℤ) - (p₂.1.1 : ℤ) = (t : ℤ) * (w.a + w.b) := by
        change _ = (((t : ℕ) : ℤ) * 1 - 0 * -1) * w.a - (((t : ℕ) : ℤ) * -1 + 0 * 1 - 0 * -1) * w.b at ha_eq
        linarith
      have hdb : (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ) = (t : ℤ) * (2 * w.b - w.a) := by
        change _ = (((t : ℕ) : ℤ) * 1 - 0 * -1) * w.b + (((t : ℕ) : ℤ) * -1 + 0 * 1 - 0 * -1) * w.a -
          (((t : ℕ) : ℤ) * -1 + 0 * 1 - 0 * -1) * w.b at hb_eq
        linarith
      have hw0 : 2 * w.b - w.a = 0 := by
        by_contra hne
        have h1le : 1 ≤ |2 * w.b - w.a| := Int.one_le_abs hne
        have hlt : |(p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)| < (t : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        rw [hdb, abs_mul, abs_of_pos (Int.natCast_pos.mpr htpos)] at hlt
        nlinarith
      have hwa : w.a = 2 * w.b := by linarith
      have hda : (p₁.1.1 : ℤ) - (p₂.1.1 : ℤ) = 3 * (t : ℤ) * w.b := by
        rw [ha_clean, hwa]; ring
      have hwb0 : w.b = 0 := by
        by_contra hne
        have h1le : 1 ≤ |w.b| := Int.one_le_abs hne
        have hlt : |(p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)| < 3 * (t : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        rw [hda, abs_mul, abs_of_pos (by have := Int.natCast_pos.mpr htpos; omega : (0 : ℤ) < 3 * (t : ℤ))] at hlt
        nlinarith
      have heq1 : (p₁.1.1 : ℤ) = (p₂.1.1 : ℤ) := by rw [hwb0] at hda; linarith
      have heq2 : (p₁.2.1 : ℤ) = (p₂.2.1 : ℤ) := by rw [hw0] at hdb; linarith
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨Q, z, rfl⟩
      set tZ : ℤ := (t : ℤ)
      have htZ : (0 : ℤ) < tZ := Int.natCast_pos.mpr htpos
      set jZ := z.b % tZ
      set q2 := z.b / tZ
      have hj_nn : 0 ≤ jZ := Int.emod_nonneg z.b htZ.ne'
      have hj_lt : jZ < tZ := Int.emod_lt_of_pos z.b htZ
      set iZ := (z.a + tZ * q2) % (3 * tZ)
      set wb := (z.a + tZ * q2) / (3 * tZ)
      have hi_nn : 0 ≤ iZ := Int.emod_nonneg _ (by omega)
      have hi_lt : iZ < 3 * tZ := Int.emod_lt_of_pos _ (by omega)
      refine ⟨(⟨iZ.toNat, by omega⟩, ⟨jZ.toNat, by omega⟩), Subtype.ext ?_⟩
      set w : Eis := ⟨2 * wb - q2, wb⟩
      have hdiff : z + -⟨(iZ.toNat : ℤ), (jZ.toNat : ℤ)⟩ = α * w := by
        have h1 : tZ * q2 + jZ = z.b := Int.mul_ediv_add_emod z.b tZ
        have h2 : 3 * tZ * wb + iZ = z.a + tZ * q2 := Int.mul_ediv_add_emod _ (3 * tZ)
        have hi_eq : (iZ.toNat : ℤ) = iZ := Int.toNat_of_nonneg hi_nn
        have hj_eq : (jZ.toNat : ℤ) = jZ := Int.toNat_of_nonneg hj_nn
        apply Eis.ext
        · simp only [add_a, neg_a, α, w, mul_a, mul_b, natCast_a, natCast_b, lam, hi_eq]
          linarith
        · simp only [add_b, neg_b, α, w, mul_a, mul_b, natCast_a, natCast_b, lam, hj_eq]
          linarith
      have h0 : act hq6 hB hω0 hω3 (z + -⟨(iZ.toNat : ℤ), (jZ.toNat : ℤ)⟩) P = 0 :=
        (hann _).mpr ⟨w, hdiff⟩
      rw [act_add_left] at h0
      have hneg : act hq6 hB hω0 hω3 (-⟨(iZ.toNat : ℤ), (jZ.toNat : ℤ)⟩) P =
          -act hq6 hB hω0 hω3 ⟨(iZ.toNat : ℤ), (jZ.toNat : ℤ)⟩ P :=
        map_neg (actPointHom hq6 hB hω0 hω3 P) _
      rw [hneg] at h0
      exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm
  have hcardS : Fintype.card S = 3 * t ^ 2 := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [← hcardS, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact AddSubgroup.card_addSubgroup_dvd_card S

end FieldQ

private theorem prime_of_prime_normN {z : Eis} (hp : (normN z).Prime) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_normN_eq_one]; exact hp.ne_one, ?_⟩
  intro x y hxy
  have hn : normN x * normN y = normN z := by rw [← normN_mul, ← hxy]
  rcases (Nat.dvd_prime hp).mp ⟨normN y, hn.symm⟩ with hx | hx
  · left; exact isUnit_iff_normN_eq_one.mpr hx
  · right
    have hy1 : normN y = 1 := by
      have hppos := hp.pos
      nlinarith
    exact isUnit_iff_normN_eq_one.mpr hy1

private theorem normN_one_add_alpha_pow4 (a c : ℕ) :
    let t : ℕ := 2 ^ a * 3 ^ c
    let H : ℕ := 3 * t ^ 2
    normN (1 + (((t : Eis) * lam) ^ 4)) = H ^ 4 - H ^ 2 + 1 := by
  intro t H
  have hα2 : ((t : Eis) * lam) ^ 2 = -(H : Eis) * ω := by
    rw [mul_pow, lam_sq]
    dsimp only [H]
    push_cast; ring
  have hα4 : ((t : Eis) * lam) ^ 4 = (H : Eis) ^ 2 * ω ^ 2 := by
    calc ((t : Eis) * lam) ^ 4 = (((t : Eis) * lam) ^ 2) ^ 2 := by ring
      _ = (-(H : Eis) * ω) ^ 2 := by rw [hα2]
      _ = (H : Eis) ^ 2 * ω ^ 2 := by ring
  rw [hα4]
  have hle : H ^ 2 ≤ H ^ 4 := by
    have h1 : H ^ 2 ≤ (H ^ 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (H ^ 2)
    rwa [← pow_mul] at h1
  zify [hle]
  rw [normN_cast]
  dsimp only [normZ]
  simp [ω, sq]
  ring

private theorem six_dvd_pred_of_dvd_N {a c q : ℕ} (ha : 2 ≤ a) (hq : q.Prime)
    (hqN : q ∣ (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 4 - (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 2 + 1) :
    6 ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  set H : ℕ := 3 * (2 ^ a * 3 ^ c) ^ 2
  have hH_ge : 48 ≤ H := by
    have h4 : 4 ≤ 2 ^ a := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
    have ht : 4 ≤ 2 ^ a * 3 ^ c := by nlinarith
    dsimp only [H]; nlinarith
  have h2H : 2 ∣ H := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left h2 _) (by decide)) _
  have h3H : 3 ∣ H := dvd_mul_right 3 _
  have hle : H ^ 2 ≤ H ^ 4 := by
    have h1 : H ^ 2 ≤ (H ^ 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (H ^ 2)
    rwa [← pow_mul] at h1
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqN
    obtain ⟨m, hm⟩ := h2H
    have hmle : 2 * m ^ 2 ≤ 8 * m ^ 4 := by
      have h1 : m ^ 2 ≤ (m ^ 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (m ^ 2)
      rw [← pow_mul, show 2 * 2 = 4 from rfl] at h1; nlinarith
    have : (H ^ 4 - H ^ 2 + 1) % 2 = 1 := by
      have hsub : H ^ 4 - H ^ 2 = 2 * (8 * m ^ 4 - 2 * m ^ 2) := by
        zify [hle, hmle]
        rw [hm]; push_cast; ring
      omega
    omega
  have hq_ne3 : q ≠ 3 := by
    intro h3
    rw [h3] at hqN
    obtain ⟨m, hm⟩ := h3H
    have hmle : 3 * m ^ 2 ≤ 27 * m ^ 4 := by
      have h1 : m ^ 2 ≤ (m ^ 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (m ^ 2)
      rw [← pow_mul, show 2 * 2 = 4 from rfl] at h1; nlinarith
    have : (H ^ 4 - H ^ 2 + 1) % 3 = 1 := by
      have hsub : H ^ 4 - H ^ 2 = 3 * (27 * m ^ 4 - 3 * m ^ 2) := by
        zify [hle, hmle]
        rw [hm]; push_cast; ring
      omega
    omega
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h; exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have h3_ne0 : (3 : ZMod q) ≠ 0 := by
    intro h; exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)))
  have hN0 : ((H ^ 4 - H ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hqN
  have hH_eq : (H : ZMod q) ^ 4 - (H : ZMod q) ^ 2 + 1 = 0 := by
    push_cast [Nat.cast_sub hle] at hN0
    exact hN0
  have hH6 : (H : ZMod q) ^ 6 = -1 := by
    have hfac : ((H : ZMod q) ^ 2 + 1) * ((H : ZMod q) ^ 4 - (H : ZMod q) ^ 2 + 1) = 0 := by
      rw [hH_eq, mul_zero]
    linear_combination hfac
  have hH_ne0 : (H : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 6 ≠ 0)] at hH6
    exact one_ne_zero (neg_eq_zero.mp hH6.symm)
  set u : (ZMod q)ˣ := Units.mk0 (H : ZMod q) hH_ne0
  have hu12 : u ^ 12 = 1 := by
    apply Units.ext; push_cast
    calc (H : ZMod q) ^ 12 = ((H : ZMod q) ^ 6) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hH6]
      _ = 1 := by ring
  have hu6 : u ^ 6 ≠ 1 := by
    intro h
    have h1 : (H : ZMod q) ^ 6 = 1 := by simpa [u] using congrArg Units.val h
    rw [hH6] at h1
    exact h2_ne0 (by linear_combination -h1)
  have hu4 : u ^ 4 ≠ 1 := by
    intro h
    have h1 : (H : ZMod q) ^ 4 = 1 := by simpa [u] using congrArg Units.val h
    have h2' : (H : ZMod q) ^ 2 = 2 := by linear_combination -hH_eq + h1
    have h3' : (3 : ZMod q) = 0 := by
      have h41 : (4 : ZMod q) = 1 := by
        calc (4 : ZMod q) = 2 ^ 2 := by norm_num
          _ = ((H : ZMod q) ^ 2) ^ 2 := by rw [h2']
          _ = (H : ZMod q) ^ 4 := by ring
          _ = 1 := h1
      linear_combination h41
    exact h3_ne0 h3'
  have hord12 : orderOf u = 12 := by
    have hd12 : orderOf u ∣ 12 := orderOf_dvd_of_pow_eq_one hu12
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle12 : orderOf u ≤ 12 := Nat.le_of_dvd (by decide) hd12
    have hnd6 : ¬ orderOf u ∣ 6 := fun hd => hu6 (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hnd4 : ¬ orderOf u ∣ 4 := fun hd => hu4 (orderOf_dvd_iff_pow_eq_one.mp hd)
    interval_cases h : orderOf u <;> simp_all
  have hd_card : 12 ∣ q - 1 := by
    rw [← hord12, ← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  exact (by decide : 6 ∣ 12).trans hd_card

theorem backward_prime {a c : ℕ} (ha : 2 ≤ a)
    (hW : ∃ W : ZMod ((3 * (2 ^ a * 3 ^ c) ^ 2) ^ 4 - (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 2 + 1),
      let z := Dmap^[a - 1] (Jmap^[2 * c] (W, 1))
      z.1 = 8 * z.2) :
    Nat.Prime ((3 * (2 ^ a * 3 ^ c) ^ 2) ^ 4 - (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 2 + 1) := by
  set t : ℕ := 2 ^ a * 3 ^ c
  set H : ℕ := 3 * t ^ 2
  set N : ℕ := H ^ 4 - H ^ 2 + 1
  set α : Eis := (t : Eis) * lam
  have hH_ge : 48 ≤ H := by
    have h4 : 4 ≤ 2 ^ a := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
    have ht : 4 ≤ t := by dsimp only [t]; nlinarith
    dsimp only [H]; nlinarith
  have hN_gt1 : 1 < N := by
    have hle : H ^ 2 ≤ H ^ 4 := by
      have h1 : H ^ 2 ≤ (H ^ 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (H ^ 2)
      rwa [← pow_mul] at h1
    have hlt : H ^ 2 < H ^ 4 := by
      have : H ^ 2 * 1 < H ^ 2 * H ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by nlinarith)
      calc H ^ 2 = H ^ 2 * 1 := (mul_one _).symm
        _ < H ^ 2 * H ^ 2 := this
        _ = H ^ 4 := by ring
    dsimp only [N]; omega
  by_contra hnotp
  set q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  haveI : Fact q.Prime := ⟨hq⟩
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hq_lt_N : q < N := by
    have hle := Nat.le_of_dvd (by omega) hqN
    have hne : q ≠ N := fun h => hnotp (h ▸ hq)
    omega
  have hq6 : 6 ∣ q - 1 := six_dvd_pred_of_dvd_N ha hq hqN
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_six_dvd hq6
  have h3 : (3 : ZMod q) ≠ 0 := three_ne_zero_of_six_dvd hq6
  obtain ⟨W, hWz⟩ := hW
  let f : ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  set w : ZMod q := f W
  set zq : ZMod q × ZMod q := Dmap^[a - 1] (Jmap^[2 * c] (w, 1))
  have hzq_eq : zq.1 = 8 * zq.2 := by
    have hcomm : (f (Dmap^[a - 1] (Jmap^[2 * c] (W, 1))).1,
        f (Dmap^[a - 1] (Jmap^[2 * c] (W, 1))).2) = zq := by
      dsimp only [zq, w]
      rw [map_Dmap_iter, map_Jmap_iter, map_one]
    have h1 := congrArg f hWz
    simp only [map_mul, map_ofNat] at h1
    rw [← congrArg Prod.fst hcomm, ← congrArg Prod.snd hcomm]
    exact h1
  have hw1_ne : (w, (1 : ZMod q)) ≠ (0, 0) := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hzq_ne : zq ≠ (0, 0) := by
    have hJ : ∀ n : ℕ, Jmap^[n] (w, (1 : ZMod q)) ≠ (0, 0) := by
      intro n; induction n with
      | zero => exact hw1_ne
      | succ n ih => rw [Function.iterate_succ_apply']; exact Jmap_ne_zero hq6 ih
    have hD : ∀ n : ℕ, ∀ u : ZMod q × ZMod q, u ≠ (0, 0) → Dmap^[n] u ≠ (0, 0) := by
      intro n; induction n with
      | zero => intro u hu; exact hu
      | succ n ih => intro u hu; rw [Function.iterate_succ_apply']; exact Dmap_ne_zero hq6 (ih u hu)
    exact hD (a - 1) _ (hJ (2 * c))
  have hzq_81 : ProjEq zq (8, 1) :=
    ⟨hzq_ne, fun h0 => one_ne_zero (congrArg Prod.snd h0), by rw [mul_one]; exact hzq_eq⟩
  have hD_fix10 : ∀ n : ℕ, ProjEq (Dmap^[n] ((1 : ZMod q), 0)) (1, 0) := by
    intro n; induction n with
    | zero => exact projEq_refl (fun h0 => one_ne_zero (congrArg Prod.fst h0))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine projEq_trans (Dmap_projEq hq6 ih) ?_
      refine ⟨Dmap_ne_zero hq6 (fun h0 => one_ne_zero (congrArg Prod.fst h0)),
              fun h0 => one_ne_zero (congrArg Prod.fst h0), by simp [Dmap]⟩
  have hJ_fix10 : ∀ n : ℕ, ProjEq (Jmap^[n] ((1 : ZMod q), 0)) (1, 0) := by
    intro n; induction n with
    | zero => exact projEq_refl (fun h0 => one_ne_zero (congrArg Prod.fst h0))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine projEq_trans (Jmap_projEq hq6 ih) ?_
      refine ⟨Jmap_ne_zero hq6 (fun h0 => one_ne_zero (congrArg Prod.fst h0)),
              fun h0 => one_ne_zero (congrArg Prod.fst h0), by simp [Jmap]⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have hD01 : ∀ n : ℕ, ProjEq (Dmap^[n] ((0 : ZMod q), 1)) (0, 1) := by
        intro n; induction n with
        | zero => exact projEq_refl (fun h => one_ne_zero (congrArg Prod.snd h))
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          refine projEq_trans (Dmap_projEq hq6 ih) ?_
          refine ⟨Dmap_ne_zero hq6 (fun h => one_ne_zero (congrArg Prod.snd h)),
                  fun h => one_ne_zero (congrArg Prod.snd h), by simp [Dmap]⟩
      have hbad : ProjEq ((0 : ZMod q), 1) (8, 1) := by
        have h1 : ProjEq zq (0, 1) := by dsimp only [zq]; rw [h0]; simpa using hD01 (a - 1)
        exact projEq_trans (projEq_symm h1) hzq_81
      have h8 : (8 : ZMod q) = 0 := by have := hbad.2.2; simpa using this.symm
      exact pow_ne_zero 3 h2 (by rw [show (2 : ZMod q) ^ 3 = 8 by norm_num]; exact h8)
    · have hJ01 : ProjEq (Jmap^[2 * c] ((0 : ZMod q), 1)) (1, 0) := by
        rw [show 2 * c = (2 * c - 1) + 1 by omega, Function.iterate_succ_apply]
        have hstep : ProjEq (Jmap ((0 : ZMod q), 1)) (1, 0) :=
          ⟨Jmap_ne_zero hq6 (fun h => one_ne_zero (congrArg Prod.snd h)),
           fun h => one_ne_zero (congrArg Prod.fst h), by simp [Jmap]⟩
        exact projEq_trans (Jmap_iter_projEq hq6 (2 * c - 1) hstep) (hJ_fix10 (2 * c - 1))
      have hbad : ProjEq ((1 : ZMod q), 0) (8, 1) := by
        have h1 : ProjEq zq (1, 0) := by
          dsimp only [zq]; rw [h0]
          exact projEq_trans (Dmap_iter_projEq hq6 (a - 1) hJ01) (hD_fix10 (a - 1))
        exact projEq_trans (projEq_symm h1) hzq_81
      have := hbad.2.2; simp at this
  have hw_m1 : w + 1 ≠ 0 := by
    intro h0
    have hwm1 : w = -1 := by linear_combination h0
    have hJ_m1 : ∀ n : ℕ, ProjEq (Jmap^[n] ((-1 : ZMod q), 1)) (-1, 1) := by
      intro n; induction n with
      | zero => exact projEq_refl (fun h => one_ne_zero (congrArg Prod.snd h))
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine projEq_trans (Jmap_projEq hq6 ih) ?_
        refine ⟨Jmap_ne_zero hq6 (fun h => one_ne_zero (congrArg Prod.snd h)),
                fun h => one_ne_zero (congrArg Prod.snd h), ?_⟩
        simp [Jmap]; ring
    have hDm1 : ProjEq (Dmap ((-1 : ZMod q), 1)) (1, 0) :=
      ⟨Dmap_ne_zero hq6 (fun h => one_ne_zero (congrArg Prod.snd h)),
       fun h => one_ne_zero (congrArg Prod.fst h), by simp [Dmap]⟩
    have h1 : ProjEq zq (1, 0) := by
      dsimp only [zq]; rw [hwm1]
      have h2' : ProjEq (Dmap^[a - 1] (Jmap^[2 * c] ((-1 : ZMod q), 1))) (Dmap^[a - 1] ((-1 : ZMod q), 1)) :=
        Dmap_iter_projEq hq6 (a - 1) (hJ_m1 (2 * c))
      have h3' : ProjEq (Dmap^[a - 1] ((-1 : ZMod q), 1)) (1, 0) := by
        rw [show a - 1 = (a - 2) + 1 by omega, Function.iterate_succ_apply]
        exact projEq_trans (Dmap_iter_projEq hq6 (a - 2) hDm1) (hD_fix10 (a - 2))
      exact projEq_trans h2' h3'
    have hbad := projEq_trans (projEq_symm h1) hzq_81
    have := hbad.2.2; simp at this
  set B : ZMod q := w ^ 2 * (w + 1) ^ 3
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero 2 hw0) (pow_ne_zero 3 hw_m1)
  obtain ⟨ωq, hωsq, hω1, hω0, hω3⟩ := exists_omega_q (q := q) hq6
  have hPns : (curveB B).toAffine.Nonsingular (w * (w + 1)) (w * (w + 1) ^ 2) := by
    rw [curveB_nonsingular_iff hq6 hB]; dsimp only [B]; ring
  set P : (curveB B).toAffine.Point := .some (w * (w + 1)) (w * (w + 1) ^ 2) hPns
  have hπP : ProjEq (πB B P) (w, 1) := by
    refine ⟨πB_ne_zero hB P, hw1_ne, ?_⟩
    dsimp only [P, πB, B]; ring
  have hQ81 : ProjEq (πB B (act hq6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P)) (8, 1) := by
    have h1 := πB_act_combo hq6 hB hωsq hω1 hω0 hω3 (a - 1) (2 * c) P
    have h2' := Dmap_iter_projEq hq6 (a - 1) (Jmap_iter_projEq hq6 (2 * c) hπP)
    exact projEq_trans (projEq_trans h1 h2') hzq_81
  have hHdvd : H ∣ 1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + B)).card :=
    H_dvd_card_curveB (by omega) hq6 hB hωsq hω1 hω0 hω3 hQ81
  obtain ⟨J, hJnorm, hJall, _⟩ := Jacobi.exists_jacobi_prime (q := q) hq6
  obtain ⟨u, hunorm, hcard_eq⟩ := hJall (Units.mk0 B hB)
  simp only [Units.val_mk0] at hcard_eq
  set ρ : Eis := u * (-J)
  have hρnorm : normN ρ = q := by
    dsimp only [ρ]; rw [normN_mul, hunorm, one_mul, normN_neg, hJnorm]
  have hcard_eq' : 1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + B)).card =
      normN (u * (-J) - 1) := by
    rw [← hcard_eq]
    congr 2
  rw [hcard_eq'] at hHdvd
  have hα_dvd_ρ : α ∣ ρ - 1 := alpha_dvd_of_normN hHdvd
  have hα_dvd_cρ : α ∣ conj ρ - 1 := by
    obtain ⟨v, hv⟩ := hα_dvd_ρ
    have h1 : conj ρ - 1 = conj α * conj v := by
      have := congrArg conj hv
      rw [conj_sub, show conj (1 : Eis) = 1 by apply Eis.ext <;> simp [conj], Eis.conj_mul α v] at this
      exact this
    have hcα : conj α = -(ω ^ 2) * α := by
      dsimp only [α]
      rw [Eis.conj_mul, show conj (t : Eis) = (t : Eis) by apply Eis.ext <;> simp [conj], conj_lam]
      ring
    exact ⟨-(ω ^ 2) * conj v, by rw [h1, hcα]; ring⟩
  have hρprime : Prime ρ := prime_of_prime_normN (hρnorm ▸ hq)
  set πN : Eis := 1 + α ^ 4
  have hπN_norm : normN πN = N := normN_one_add_alpha_pow4 a c
  have hq_dvd_N_Eis : (q : Eis) ∣ (N : Eis) := by
    obtain ⟨m, hm⟩ := hqN
    exact ⟨(m : Eis), by rw [hm]; push_cast; rfl⟩
  have hρ_dvd_prod : ρ ∣ πN * conj πN := by
    have hN_eq : πN * conj πN = (N : Eis) := by
      rw [mul_conj, ← normN_cast, hπN_norm]; apply Eis.ext <;> simp
    have hq_eq : ρ * conj ρ = (q : Eis) := by
      rw [mul_conj, ← normN_cast, hρnorm]; apply Eis.ext <;> simp
    rw [hN_eq]
    have hρq : ρ ∣ (q : Eis) := ⟨conj ρ, hq_eq.symm⟩
    exact hρq.trans hq_dvd_N_Eis
  obtain ⟨π₁, hπ₁_norm, hα_π₁, hπ₁_dvd⟩ :
      ∃ π₁ : Eis, normN π₁ = q ∧ α ∣ π₁ - 1 ∧ π₁ ∣ πN := by
    rcases hρprime.dvd_or_dvd hρ_dvd_prod with h1 | h2'
    · exact ⟨ρ, hρnorm, hα_dvd_ρ, h1⟩
    · refine ⟨conj ρ, by rw [normN_conj, hρnorm], hα_dvd_cρ, ?_⟩
      obtain ⟨w, hw⟩ := h2'
      refine ⟨conj w, ?_⟩
      have := congrArg conj hw
      rw [conj_conj, Eis.conj_mul] at this
      exact this
  obtain ⟨x, hx⟩ := hα_π₁
  have hπ₁_eq : π₁ = 1 + α * x := by linear_combination hx
  obtain ⟨γ, hγ⟩ := hπ₁_dvd
  have hfac_eq : (1 + α * x) * γ = 1 + α ^ 4 := by rw [← hπ₁_eq, ← hγ]
  have hα_γ : α ∣ γ - 1 := by
    refine ⟨α ^ 3 - x * γ, ?_⟩
    linear_combination hfac_eq
  obtain ⟨y, hy⟩ := hα_γ
  have hγ_eq : γ = 1 + α * y := by linear_combination hy
  have hπ₁_nu : ¬ IsUnit (1 + α * x) := by
    rw [← hπ₁_eq, isUnit_iff_normN_eq_one, hπ₁_norm]
    exact hq.ne_one
  have hγ_nu : ¬ IsUnit (1 + α * y) := by
    rw [← hγ_eq, isUnit_iff_normN_eq_one]
    intro h1
    have hn : normN π₁ * normN γ = N := by rw [← normN_mul, ← hγ, hπN_norm]
    rw [hπ₁_norm, h1, mul_one] at hn
    omega
  rw [hγ_eq] at hfac_eq
  exact Vieta.no_proper_congruent_factor ha hπ₁_nu hγ_nu hfac_eq

private theorem card_ker_comp_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G →+ G) :
    (Finset.univ.filter (fun x : G => g (f x) = 0)).card ≤
      (Finset.univ.filter (fun x : G => f x = 0)).card *
      (Finset.univ.filter (fun y : G => g y = 0)).card := by
  let S := Finset.univ.filter (fun x : G => g (f x) = 0)
  let T := Finset.univ.filter (fun y : G => g y = 0)
  let K := Finset.univ.filter (fun x : G => f x = 0)
  have himg : S.image f ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hfib : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ K.card := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, K] at hx ⊢
      rw [map_sub, hx.2, sub_self]
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
  calc S.card = ∑ y ∈ S.image f, (S.filter (fun x => f x = y)).card :=
        Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _y ∈ S.image f, K.card := Finset.sum_le_sum hfib
    _ = (S.image f).card * K.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.card * K.card := Nat.mul_le_mul_right _ (Finset.card_le_card himg)
    _ = K.card * T.card := mul_comm _ _

private theorem card_ker_iter_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G →+ G) {M : ℕ} (hM : (Finset.univ.filter (fun x : G => f x = 0)).card ≤ M) :
    ∀ k : ℕ, (Finset.univ.filter (fun x : G => f^[k] x = 0)).card ≤ M ^ k := by
  have hfk_zero : ∀ n : ℕ, f^[n] 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_zero]
  have hfk_add : ∀ n : ℕ, ∀ x y : G, f^[n] (x + y) = f^[n] x + f^[n] y := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ihn =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihn, map_add]
  intro k
  induction k with
  | zero =>
    have hfilt : Finset.univ.filter (fun x : G => f^[0] x = 0) = {0} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp
    rw [hfilt, Finset.card_singleton, pow_zero]
  | succ k ih =>
    let fk : G →+ G :=
      { toFun := f^[k]
        map_zero' := hfk_zero k
        map_add' := hfk_add k }
    have hstep := card_ker_comp_le f fk
    have heq : Finset.univ.filter (fun x : G => f^[k + 1] x = 0) =
        Finset.univ.filter (fun x : G => fk (f x) = 0) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [fk, Function.iterate_succ_apply]
    rw [heq, pow_succ']
    exact hstep.trans (Nat.mul_le_mul hM ih)

private theorem card_ker_nsmul_dvd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m n : ℕ} (hcop : Nat.Coprime m n) (hcard : Fintype.card G = m * n) :
    (Finset.univ.filter (fun x : G => n • x = 0)).card ∣ n := by
  let H : AddSubgroup G :=
    { carrier := {x : G | n • x = 0}
      , add_mem' := fun {x y} hx hy => by simp only [Set.mem_setOf_eq, smul_add] at hx hy ⊢; rw [hx, hy, add_zero]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp only [Set.mem_setOf_eq, smul_neg] at hx ⊢; rw [hx, neg_zero] }
  have hH_card : Fintype.card H = (Finset.univ.filter (fun x : G => n • x = 0)).card := by
    rw [Fintype.card_subtype]; rfl
  have hdvd : Fintype.card H ∣ m * n := by
    rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_addSubgroup_dvd_card H
  have hcopH : Nat.Coprime (Fintype.card H) m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (Fintype.card H) m).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpH : p ∣ Fintype.card H := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpH
    have hx_ord : addOrderOf x.1 = p := by
      rw [AddSubgroup.addOrderOf_coe]; exact hx
    have hpn : p ∣ n := by
      rw [← hx_ord]
      exact addOrderOf_dvd_of_nsmul_eq_zero x.2
    have hp1 : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hp1
    exact hp.not_dvd_one hp1
  rw [← hH_card]
  exact hcopH.dvd_of_dvd_mul_left hdvd

private theorem exists_exact_step {G : Type*} [Zero G] (f : G → G) (hf0 : f 0 = 0)
    {k₀ k₁ : ℕ} {R : G} (h0 : f^[k₀] R ≠ 0) (h1 : f^[k₁] R = 0) :
    ∃ k : ℕ, k₀ ≤ k ∧ f^[k] R ≠ 0 ∧ f^[k + 1] R = 0 := by
  have hiter0 : ∀ n : ℕ, f^[n] 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hf0]
  have haux : ∀ d : ℕ, ∀ k : ℕ, k₁ - k = d → f^[k] R ≠ 0 →
      ∃ j : ℕ, k ≤ j ∧ f^[j] R ≠ 0 ∧ f^[j + 1] R = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hd hkne
      have hle : k₁ ≤ k := by omega
      have h0' : f^[k] R = 0 := by
        rw [show k = (k - k₁) + k₁ by omega, Function.iterate_add_apply, h1, hiter0]
      exact absurd h0' hkne
    | succ d ih =>
      intro k hd hkne
      by_cases hnext : f^[k + 1] R = 0
      · exact ⟨k, le_refl _, hkne, hnext⟩
      · obtain ⟨j, hj, hjne, hj0⟩ := ih (k + 1) (by omega) hnext
        exact ⟨j, by omega, hjne, hj0⟩
  exact haux (k₁ - k₀) k₀ rfl h0

theorem forward_exists_W {a c : ℕ} (ha : 2 ≤ a)
    (hp : Nat.Prime ((3 * (2 ^ a * 3 ^ c) ^ 2) ^ 4 - (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 2 + 1)) :
    ∃ W : ZMod ((3 * (2 ^ a * 3 ^ c) ^ 2) ^ 4 - (3 * (2 ^ a * 3 ^ c) ^ 2) ^ 2 + 1),
      let z := Dmap^[a - 1] (Jmap^[2 * c] (W, 1))
      z.1 = 8 * z.2 := by
  classical
  set t : ℕ := 2 ^ a * 3 ^ c
  set H : ℕ := 3 * t ^ 2
  set N : ℕ := H ^ 4 - H ^ 2 + 1
  set α : Eis := (t : Eis) * lam
  haveI : Fact N.Prime := ⟨hp⟩
  have hN6 : 6 ∣ N - 1 := six_dvd_pred_of_dvd_N ha hp (dvd_refl N)
  obtain ⟨J, hJnorm, _, hJsurj⟩ := Jacobi.exists_jacobi_prime (q := N) hN6
  set πN : Eis := 1 + α ^ 4
  have hπN_norm : normN πN = N := normN_one_add_alpha_pow4 a c
  have hnegJ_prime : Prime (-J) := prime_of_prime_normN (by rw [normN_neg, hJnorm]; exact hp)
  have hprod_eq : (-J) * conj (-J) = πN * conj πN := by
    rw [mul_conj, mul_conj, ← normN_cast, ← normN_cast, normN_neg, hJnorm, hπN_norm]
  obtain ⟨u, hunorm, hu_card⟩ : ∃ u : Eis, normN u = 1 ∧ normN (u * (-J) - 1) = H ^ 4 := by
    have hdvd : (-J) ∣ πN * conj πN := ⟨conj (-J), hprod_eq.symm⟩
    rcases hnegJ_prime.dvd_or_dvd hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hun : normN u = 1 := by
        have hn : normN (-J) * normN u = N := by rw [← normN_mul, ← hu, hπN_norm]
        rw [normN_neg, hJnorm] at hn
        have hppos := hp.pos
        nlinarith
      refine ⟨u, hun, ?_⟩
      rw [mul_comm, ← hu]
      dsimp only [πN]
      rw [add_sub_cancel_left, normN_pow, normN_mul, normN_natCast, normN_lam, mul_comm]
    · have hun : normN u = 1 := by
        have hn : normN (-J) * normN u = N := by rw [← normN_mul, ← hu, normN_conj, hπN_norm]
        rw [normN_neg, hJnorm] at hn
        have hppos := hp.pos
        nlinarith
      refine ⟨u, hun, ?_⟩
      rw [mul_comm, ← hu]
      dsimp only [πN]
      rw [conj_add, show conj (1 : Eis) = 1 by apply Eis.ext <;> simp [conj], add_sub_cancel_left,
          normN_conj, normN_pow, normN_mul, normN_natCast, normN_lam, mul_comm]
  obtain ⟨Bu, hBu_card⟩ := hJsurj u hunorm
  set B : ZMod N := (Bu : ZMod N)
  have hB : B ≠ 0 := Bu.ne_zero
  letI : Fintype (curveB B).toAffine.Point := fintypePoint B
  have hcardG : Fintype.card (curveB B).toAffine.Point = 2 ^ (8 * a) * 3 ^ (8 * c + 4) := by
    rw [card_curveB_point hN6 hB, hBu_card, hu_card]
    dsimp only [H, t]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h1 : (3 : ℕ) ^ 4 * (2 ^ (a * (2 * 4)) * 3 ^ (c * (2 * 4))) =
        2 ^ (8 * a) * 3 ^ (8 * c + 4) := by
      rw [show a * (2 * 4) = 8 * a by ring, show c * (2 * 4) = 8 * c by ring, pow_add]; ring
    exact h1
  obtain ⟨ωq, hωsq, hω1, hω0, hω3⟩ := exists_omega_q (q := N) hN6
  have h2 : (2 : ZMod N) ≠ 0 := two_ne_zero_of_six_dvd hN6
  have hker2 : (Finset.univ.filter (fun P : (curveB B).toAffine.Point =>
      act hN6 hB hω0 hω3 2 P = 0)).card ≤ 4 := by
    let p3 : Polynomial (ZMod N) := Polynomial.X ^ 3 + Polynomial.C B
    have hp3_ne : p3 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial (ZMod N) => p.coeff 3) h0
      simp [p3] at this
    have hp3_deg : p3.natDegree ≤ 3 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
    let S := Finset.univ.filter (fun P : (curveB B).toAffine.Point => act hN6 hB hω0 hω3 2 P = 0)
    have hsplit : S.card ≤ 1 + (S.erase 0).card := by
      by_cases h0 : (0 : (curveB B).toAffine.Point) ∈ S
      · rw [← Finset.card_erase_add_one h0, add_comm]
      · rw [Finset.erase_eq_of_notMem h0]; omega
    have hinj : (S.erase 0).card ≤ p3.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun P => match P with | .zero => 0 | .some x _ _ => x) ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hP
        rcases P with _ | ⟨x, y, h⟩
        · exact absurd rfl hP.1
        · have hy0 : y = 0 := by
            by_contra hyne
            have hy_ne : y ≠ (curveB B).toAffine.negY x y := by
              simp only [WeierstrassCurve.Affine.negY, curveB, zero_mul, sub_zero]
              intro heq; exact (mul_eq_zero.mp (by linear_combination heq : (2 : ZMod N) * y = 0)).elim h2 hyne
            have h2P := hP.2
            rw [act_two, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at h2P
            exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2P
          have heq : y ^ 2 = x ^ 3 + B := (curveB_nonsingular_iff hN6 hB x y).mp h
          rw [hy0] at heq; simp at heq
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp3_ne,
              Polynomial.IsRoot.def]
          simp [p3, ← heq]
      · intro P₁ hP₁ P₂ hP₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hP₁ hP₂
        rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
        · exact absurd rfl hP₁.1
        · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
          · exact absurd rfl hP₂.1
          · dsimp only at heq
            have hy₁ : y₁ = 0 := by
              by_contra hyne
              have hy_ne : y₁ ≠ (curveB B).toAffine.negY x₁ y₁ := by
                simp only [WeierstrassCurve.Affine.negY, curveB, zero_mul, sub_zero]
                intro h'; exact (mul_eq_zero.mp (by linear_combination h' : (2 : ZMod N) * y₁ = 0)).elim h2 hyne
              have h2P := hP₁.2; rw [act_two, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at h2P
              exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2P
            have hy₂ : y₂ = 0 := by
              by_contra hyne
              have hy_ne : y₂ ≠ (curveB B).toAffine.negY x₂ y₂ := by
                simp only [WeierstrassCurve.Affine.negY, curveB, zero_mul, sub_zero]
                intro h'; exact (mul_eq_zero.mp (by linear_combination h' : (2 : ZMod N) * y₂ = 0)).elim h2 hyne
              have h2P := hP₂.2; rw [act_two, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at h2P
              exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2P
            subst heq; subst hy₁; subst hy₂; rfl
    have hroots : p3.roots.toFinset.card ≤ 3 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p3).trans hp3_deg)
    change S.card ≤ 4
    omega
  have hkerlam : (Finset.univ.filter (fun P : (curveB B).toAffine.Point =>
      act hN6 hB hω0 hω3 lam P = 0)).card ≤ 3 := by
    let p2 : Polynomial (ZMod N) := Polynomial.X ^ 2 - Polynomial.C B
    have hp2_ne : p2 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial (ZMod N) => p.coeff 2) h0
      simp [p2] at this
    have hp2_deg : p2.natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2) (by simp))
    let S := Finset.univ.filter (fun P : (curveB B).toAffine.Point => act hN6 hB hω0 hω3 lam P = 0)
    have hsplit : S.card ≤ 1 + (S.erase 0).card := by
      by_cases h0 : (0 : (curveB B).toAffine.Point) ∈ S
      · rw [← Finset.card_erase_add_one h0, add_comm]
      · rw [Finset.erase_eq_of_notMem h0]; omega
    have hinj : (S.erase 0).card ≤ p2.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun P => match P with | .zero => 0 | .some _ y _ => y) ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hP
        rcases P with _ | ⟨x, y, h⟩
        · exact absurd rfl hP.1
        · have hx0 : x = 0 := by
            have h1 := hP.2
            rw [act_lam, sub_eq_zero] at h1
            change WeierstrassCurve.Affine.Point.some x y h = .some (ωq * x) y _ at h1
            have hx := (WeierstrassCurve.Affine.Point.some.inj h1).1
            exact (mul_eq_zero.mp (by linear_combination -hx : (ωq - 1) * x = 0)).resolve_left (sub_ne_zero.mpr hω1)
          have heq : y ^ 2 = x ^ 3 + B := (curveB_nonsingular_iff hN6 hB x y).mp h
          rw [hx0] at heq; simp at heq
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp2_ne,
              Polynomial.IsRoot.def]
          simp [p2, heq]
      · intro P₁ hP₁ P₂ hP₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hP₁ hP₂
        rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
        · exact absurd rfl hP₁.1
        · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
          · exact absurd rfl hP₂.1
          · dsimp only at heq
            have hx₁ : x₁ = 0 := by
              have h1 := hP₁.2; rw [act_lam, sub_eq_zero] at h1
              have hx := (WeierstrassCurve.Affine.Point.some.inj h1).1
              exact (mul_eq_zero.mp (by linear_combination -hx : (ωq - 1) * x₁ = 0)).resolve_left (sub_ne_zero.mpr hω1)
            have hx₂ : x₂ = 0 := by
              have h1 := hP₂.2; rw [act_lam, sub_eq_zero] at h1
              have hx := (WeierstrassCurve.Affine.Point.some.inj h1).1
              exact (mul_eq_zero.mp (by linear_combination -hx : (ωq - 1) * x₂ = 0)).resolve_left (sub_ne_zero.mpr hω1)
            subst heq; subst hx₁; subst hx₂; rfl
    have hroots : p2.roots.toFinset.card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p2).trans hp2_deg)
    change S.card ≤ 3
    omega
  have hcop23 : Nat.Coprime (2 ^ (8 * a)) (3 ^ (8 * c + 4)) :=
    ((by decide : Nat.Coprime 2 3).pow_left (8 * a)).pow_right (8 * c + 4)
  have hiter_hom : ∀ (z : Eis) (n : ℕ) (P : (curveB B).toAffine.Point),
      (actElemHom hN6 hB hω0 hω3 z)^[n] P = (act hN6 hB hω0 hω3 z)^[n] P := by
    intro z n
    induction n with
    | zero => intro P; rfl
    | succ n ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have hP₂ : ∃ P₂ : (curveB B).toAffine.Point,
      act hN6 hB hω0 hω3 ((2 : Eis) ^ a) P₂ = 0 ∧
      act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1)) P₂ ≠ 0 := by
    let f3 : (curveB B).toAffine.Point →+ (curveB B).toAffine.Point :=
      actElemHom hN6 hB hω0 hω3 ((3 ^ (8 * c + 4) : ℕ) : Eis)
    let f2 : (curveB B).toAffine.Point →+ (curveB B).toAffine.Point :=
      actElemHom hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1))
    have hker_f3 : (Finset.univ.filter (fun P => f3 P = 0)).card ≤ 3 ^ (8 * c + 4) := by
      have h1 := card_ker_nsmul_dvd hcop23 hcardG
      have heq : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f3 P = 0) =
          Finset.univ.filter (fun P : (curveB B).toAffine.Point => (3 ^ (8 * c + 4)) • P = 0) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change act hN6 hB hω0 hω3 ((3 ^ (8 * c + 4) : ℕ) : Eis) P = 0 ↔ _
        rw [act_natCast]
      rw [heq]
      exact Nat.le_of_dvd (by positivity) h1
    have hker_f2 : (Finset.univ.filter (fun P => f2 P = 0)).card ≤ 4 ^ (a - 1) := by
      have h1 := card_ker_iter_le (actElemHom hN6 hB hω0 hω3 2) hker2 (a - 1)
      have heq : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f2 P = 0) =
          Finset.univ.filter (fun P : (curveB B).toAffine.Point =>
            (actElemHom hN6 hB hω0 hω3 2)^[a - 1] P = 0) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiter_hom]
        change act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1)) P = 0 ↔ _
        rw [act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      rw [heq]; exact h1
    have hcomp := card_ker_comp_le f3 f2
    have hlt : (Finset.univ.filter (fun P => f2 (f3 P) = 0)).card <
        Fintype.card (curveB B).toAffine.Point := by
      have hpow_lt : 4 ^ (a - 1) < 2 ^ (8 * a) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      rw [hcardG]
      calc (Finset.univ.filter (fun P => f2 (f3 P) = 0)).card
          ≤ 3 ^ (8 * c + 4) * 4 ^ (a - 1) := hcomp.trans (Nat.mul_le_mul hker_f3 hker_f2)
        _ = 4 ^ (a - 1) * 3 ^ (8 * c + 4) := mul_comm _ _
        _ < 2 ^ (8 * a) * 3 ^ (8 * c + 4) := Nat.mul_lt_mul_of_pos_right hpow_lt (by positivity)
    have hex : ∃ R : (curveB B).toAffine.Point, f2 (f3 R) ≠ 0 := by
      by_contra hall
      push Not at hall
      have huniv : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f2 (f3 P) = 0) = Finset.univ := by
        ext P; simp [hall P]
      rw [huniv, Finset.card_univ] at hlt
      omega
    obtain ⟨R, hR⟩ := hex
    set R₂ := f3 R
    have hR₂_hi : (act hN6 hB hω0 hω3 2)^[8 * a] R₂ = 0 := by
      rw [← act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      change act hN6 hB hω0 hω3 ((2 : Eis) ^ (8 * a))
        (act hN6 hB hω0 hω3 ((3 ^ (8 * c + 4) : ℕ) : Eis) R) = 0
      rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, show (2 : Eis) ^ (8 * a) * ((3 ^ (8 * c + 4) : ℕ) : Eis) =
          ((2 ^ (8 * a) * 3 ^ (8 * c + 4) : ℕ) : Eis) by push_cast; ring, act_natCast, ← hcardG]
      exact card_nsmul_eq_zero (x := R)
    have hR₂_lo : (act hN6 hB hω0 hω3 2)^[a - 1] R₂ ≠ 0 := by
      rw [← act_pow_iter hN6 hB hωsq hω1 hω0 hω3]; exact hR
    obtain ⟨k, hk, hkne, hk0⟩ := exists_exact_step (act hN6 hB hω0 hω3 2)
      (act_zero_right hN6 hB hω0 hω3 2) hR₂_lo hR₂_hi
    refine ⟨act hN6 hB hω0 hω3 ((2 : Eis) ^ (k - (a - 1))) R₂, ?_, ?_⟩
    · rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, ← pow_add, show a + (k - (a - 1)) = k + 1 by omega,
          act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      exact hk0
    · rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, ← pow_add, show a - 1 + (k - (a - 1)) = k by omega,
          act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      exact hkne
  have hP₃ : ∃ P₃ : (curveB B).toAffine.Point,
      act hN6 hB hω0 hω3 (lam ^ (2 * c + 1)) P₃ = 0 ∧
      act hN6 hB hω0 hω3 (lam ^ (2 * c)) P₃ ≠ 0 := by
    let f2 : (curveB B).toAffine.Point →+ (curveB B).toAffine.Point :=
      actElemHom hN6 hB hω0 hω3 ((2 ^ (8 * a) : ℕ) : Eis)
    let f3 : (curveB B).toAffine.Point →+ (curveB B).toAffine.Point :=
      actElemHom hN6 hB hω0 hω3 (lam ^ (2 * c))
    have hker_f2 : (Finset.univ.filter (fun P => f2 P = 0)).card ≤ 2 ^ (8 * a) := by
      have h1 := card_ker_nsmul_dvd hcop23.symm (by rw [mul_comm]; exact hcardG)
      have heq : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f2 P = 0) =
          Finset.univ.filter (fun P : (curveB B).toAffine.Point => (2 ^ (8 * a)) • P = 0) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change act hN6 hB hω0 hω3 ((2 ^ (8 * a) : ℕ) : Eis) P = 0 ↔ _
        rw [act_natCast]
      rw [heq]
      exact Nat.le_of_dvd (by positivity) h1
    have hker_f3 : (Finset.univ.filter (fun P => f3 P = 0)).card ≤ 3 ^ (2 * c) := by
      have h1 := card_ker_iter_le (actElemHom hN6 hB hω0 hω3 lam) hkerlam (2 * c)
      have heq : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f3 P = 0) =
          Finset.univ.filter (fun P : (curveB B).toAffine.Point =>
            (actElemHom hN6 hB hω0 hω3 lam)^[2 * c] P = 0) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiter_hom]
        change act hN6 hB hω0 hω3 (lam ^ (2 * c)) P = 0 ↔ _
        rw [act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      rw [heq]; exact h1
    have hcomp := card_ker_comp_le f2 f3
    have hlt : (Finset.univ.filter (fun P => f3 (f2 P) = 0)).card <
        Fintype.card (curveB B).toAffine.Point := by
      have hpow_lt : 3 ^ (2 * c) < 3 ^ (8 * c + 4) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      rw [hcardG]
      calc (Finset.univ.filter (fun P => f3 (f2 P) = 0)).card
          ≤ 2 ^ (8 * a) * 3 ^ (2 * c) := hcomp.trans (Nat.mul_le_mul hker_f2 hker_f3)
        _ < 2 ^ (8 * a) * 3 ^ (8 * c + 4) := Nat.mul_lt_mul_of_pos_left hpow_lt (by positivity)
    have hex : ∃ R : (curveB B).toAffine.Point, f3 (f2 R) ≠ 0 := by
      by_contra hall
      push Not at hall
      have huniv : Finset.univ.filter (fun P : (curveB B).toAffine.Point => f3 (f2 P) = 0) = Finset.univ := by
        ext P; simp [hall P]
      rw [huniv, Finset.card_univ] at hlt
      omega
    obtain ⟨R, hR⟩ := hex
    set R₃ := f2 R
    have hR₃_hi : (act hN6 hB hω0 hω3 lam)^[2 * (8 * c + 4)] R₃ = 0 := by
      rw [← act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      have hlam3 : lam ^ (2 * (8 * c + 4)) = (-ω) ^ (8 * c + 4) * ((3 ^ (8 * c + 4) : ℕ) : Eis) := by
        have h1 : lam ^ 2 = (-ω) * (3 : Eis) := by rw [lam_sq]; ring
        rw [pow_mul, h1, mul_pow]
        push_cast; ring
      rw [hlam3, act_mul hN6 hB hωsq hω1 hω0 hω3]
      change act hN6 hB hω0 hω3 ((-ω) ^ (8 * c + 4))
        (act hN6 hB hω0 hω3 ((3 ^ (8 * c + 4) : ℕ) : Eis)
          (act hN6 hB hω0 hω3 ((2 ^ (8 * a) : ℕ) : Eis) R)) = 0
      rw [← act_mul hN6 hB hωsq hω1 hω0 hω3 ((3 ^ (8 * c + 4) : ℕ) : Eis),
          show ((3 ^ (8 * c + 4) : ℕ) : Eis) * ((2 ^ (8 * a) : ℕ) : Eis) =
          ((2 ^ (8 * a) * 3 ^ (8 * c + 4) : ℕ) : Eis) by push_cast; ring, act_natCast, ← hcardG,
          card_nsmul_eq_zero, act_zero_right]
    have hR₃_lo : (act hN6 hB hω0 hω3 lam)^[2 * c] R₃ ≠ 0 := by
      rw [← act_pow_iter hN6 hB hωsq hω1 hω0 hω3]; exact hR
    obtain ⟨k, hk, hkne, hk0⟩ := exists_exact_step (act hN6 hB hω0 hω3 lam)
      (act_zero_right hN6 hB hω0 hω3 lam) hR₃_lo hR₃_hi
    refine ⟨act hN6 hB hω0 hω3 (lam ^ (k - 2 * c)) R₃, ?_, ?_⟩
    · rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, ← pow_add, show 2 * c + 1 + (k - 2 * c) = k + 1 by omega,
          act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      exact hk0
    · rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, ← pow_add, show 2 * c + (k - 2 * c) = k by omega,
          act_pow_iter hN6 hB hωsq hω1 hω0 hω3]
      exact hkne
  obtain ⟨P₂, hP₂0, hP₂ne⟩ := hP₂
  obtain ⟨P₃, hP₃0, hP₃ne⟩ := hP₃
  set P := P₂ + P₃
  set Q₂ := act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P₂
  set Q₃ := act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P₃
  set Q := act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) P
  have hQ_eq : Q = Q₂ + Q₃ := act_add_right hN6 hB hω0 hω3 _ P₂ P₃
  have h2a_pow : (2 : Eis) ^ a = (2 : Eis) ^ (a - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have h3lam : ((3 : ℕ) : Eis) = (-(ω ^ 2) * lam) * lam := by
    rw [Nat.cast_ofNat, three_eq_lam_sq]; ring
  have h2Q₂ : act hN6 hB hω0 hω3 2 Q₂ = 0 := by
    dsimp only [Q₂]
    rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, show 2 * ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) =
        lam ^ (2 * c) * (2 : Eis) ^ a by rw [h2a_pow]; ring,
        act_mul hN6 hB hωsq hω1 hω0 hω3, hP₂0, act_zero_right]
  have hlamQ₃ : act hN6 hB hω0 hω3 lam Q₃ = 0 := by
    dsimp only [Q₃]
    rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, show lam * ((2 : Eis) ^ (a - 1) * lam ^ (2 * c)) =
        (2 : Eis) ^ (a - 1) * lam ^ (2 * c + 1) by rw [pow_succ]; ring,
        act_mul hN6 hB hωsq hω1 hω0 hω3, hP₃0, act_zero_right]
  have h2lamQ : act hN6 hB hω0 hω3 (2 * lam) Q = 0 := by
    rw [hQ_eq, act_add_right, mul_comm 2 lam, act_mul hN6 hB hωsq hω1 hω0 hω3, h2Q₂, act_zero_right,
        zero_add, mul_comm lam 2, act_mul hN6 hB hωsq hω1 hω0 hω3, hlamQ₃, act_zero_right]
  have hcop_kill : ∀ {m n : ℕ} {X : (curveB B).toAffine.Point},
      Nat.Coprime m n → m • X = 0 → n • X = 0 → X = 0 := by
    intro m n X hcop hm hn
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero hm
    have h2' := addOrderOf_dvd_of_nsmul_eq_zero hn
    have h3 : addOrderOf X ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1 h2'
    have h1x : 1 • X = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h3
    simpa using h1x
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    set X := act hN6 hB hω0 hω3 ((2 : Eis) ^ (a - 1)) P₂
    have h2X : 2 • X = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, show ((2 : ℕ) : Eis) = 2 by rfl]
      dsimp only [X]
      rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, show (2 : Eis) * (2 : Eis) ^ (a - 1) = (2 : Eis) ^ a by
        rw [h2a_pow]; ring]
      exact hP₂0
    have h3X : (3 ^ c) • X = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3]
      have h3c : ((3 ^ c : ℕ) : Eis) = (-(ω ^ 2)) ^ c * lam ^ (2 * c) := by
        push_cast; rw [three_eq_lam_sq, mul_pow, ← pow_mul]
      rw [h3c, act_mul hN6 hB hωsq hω1 hω0 hω3]
      have hlamX : act hN6 hB hω0 hω3 (lam ^ (2 * c)) X = Q₂ := by
        dsimp only [X, Q₂]; rw [← act_mul hN6 hB hωsq hω1 hω0 hω3, mul_comm]
      rw [hlamX, h0, act_zero_right]
    exact hP₂ne (hcop_kill ((by decide : Nat.Coprime 2 3).pow_right c) h2X h3X)
  have hQ₃_ne : Q₃ ≠ 0 := by
    intro h0
    set X := act hN6 hB hω0 hω3 (lam ^ (2 * c)) P₃
    have h3X : 3 • X = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, h3lam, act_mul hN6 hB hωsq hω1 hω0 hω3]
      dsimp only [X]
      rw [← act_mul hN6 hB hωsq hω1 hω0 hω3 lam (lam ^ (2 * c)), ← pow_succ', hP₃0, act_zero_right]
    have h2X : (2 ^ (a - 1)) • X = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, show ((2 ^ (a - 1) : ℕ) : Eis) = (2 : Eis) ^ (a - 1) by push_cast; rfl]
      dsimp only [X]
      rw [← act_mul hN6 hB hωsq hω1 hω0 hω3]
      exact h0
    exact hP₃ne (hcop_kill ((by decide : Nat.Coprime 2 3).pow_left (a - 1)) h2X h3X)
  have h2Q_ne : act hN6 hB hω0 hω3 2 Q ≠ 0 := by
    rw [hQ_eq, act_add_right, h2Q₂, zero_add]
    intro h2Q₃
    have h2' : 2 • Q₃ = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, show ((2 : ℕ) : Eis) = 2 by rfl]; exact h2Q₃
    have h3' : 3 • Q₃ = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, h3lam, act_mul hN6 hB hωsq hω1 hω0 hω3, hlamQ₃, act_zero_right]
    exact hQ₃_ne (hcop_kill (by decide : Nat.Coprime 2 3) h2' h3')
  have hlamQ_ne : act hN6 hB hω0 hω3 lam Q ≠ 0 := by
    rw [hQ_eq, act_add_right, hlamQ₃, add_zero]
    intro hlamQ₂
    have h2' : 2 • Q₂ = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, show ((2 : ℕ) : Eis) = 2 by rfl]; exact h2Q₂
    have h3' : 3 • Q₂ = 0 := by
      rw [← act_natCast hN6 hB hω0 hω3, h3lam, act_mul hN6 hB hωsq hω1 hω0 hω3, hlamQ₂, act_zero_right]
    exact hQ₂_ne (hcop_kill (by decide : Nat.Coprime 2 3) h2' h3')
  have hQ81 : ProjEq (πB B Q) (8, 1) :=
    (projEq_eight_one_iff hN6 hB hωsq hω1 hω0 hω3 Q).mpr ⟨h2lamQ, h2Q_ne, hlamQ_ne⟩
  rcases hP : P with _ | ⟨x, y, h⟩
  · exfalso
    have hQ0 : Q = 0 := by
      dsimp only [Q]
      rw [hP, ← WeierstrassCurve.Affine.Point.zero_def, act_zero_right]
    rw [hQ0, act_zero_right] at h2Q_ne
    exact h2Q_ne rfl
  · set W : ZMod N := x ^ 3 * B⁻¹
    refine ⟨W, ?_⟩
    have hπP : ProjEq (πB B P) (W, 1) := by
      rw [hP]
      refine ⟨πB_ne_zero hB _, fun h0 => one_ne_zero (congrArg Prod.snd h0), ?_⟩
      dsimp only [πB, W]
      field_simp [hB]
    have h1 : ProjEq (πB B Q) (Dmap^[a - 1] (Jmap^[2 * c] (W, 1))) :=
      projEq_trans (πB_act_combo hN6 hB hωsq hω1 hω0 hω3 (a - 1) (2 * c) P)
        (Dmap_iter_projEq hN6 (a - 1) (Jmap_iter_projEq hN6 (2 * c) hπP))
    have h2' := projEq_trans (projEq_symm h1) hQ81
    have h3' := h2'.2.2
    simpa using h3'

end

end Curve

end CmSingleFieldAux

theorem Conjectures.PrimeCertificates.CmSingleField :
  by
    classical
    exact
      ∀ (a c : ℕ), 2 ≤ a →
        let t : ℕ := 2 ^ a * 3 ^ c
        let H : ℕ := 3 * t ^ 2
        let N : ℕ := H ^ 4 - H ^ 2 + 1
        let D := fun z : ZMod N × ZMod N =>
          (z.1 * (z.1 - 8 * z.2) ^ 3, 64 * z.2 * (z.1 + z.2) ^ 3)
        let J := fun z : ZMod N × ZMod N =>
          (-(z.1 + 4 * z.2) ^ 3, 27 * z.1 ^ 2 * z.2)
        Nat.Prime N ↔ ∃ W : ZMod N,
          let z := D^[a - 1] (J^[2 * c] (W, 1))
          z.1 = 8 * z.2 := by
  intro a c ha
  exact ⟨CmSingleFieldAux.Curve.forward_exists_W ha, CmSingleFieldAux.Curve.backward_prime ha⟩

