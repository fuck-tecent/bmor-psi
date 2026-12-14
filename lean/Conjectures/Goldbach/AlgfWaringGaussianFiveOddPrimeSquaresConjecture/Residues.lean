import Mathlib
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations

section

/-!
# Local part of the five odd Gaussian prime squares theorem

This file proves the parity obstruction and, conversely, its sufficiency for a
representation by units modulo *every* nonzero Gaussian integer.  All square
roots used below are either explicit or obtained by elementary lifting.
-/

namespace GaussianFive

open Finset

/-- The exact parity obstruction. -/
def Admissible (z : GaussianInt) : Prop := Odd z.re ∧ (4 : ℤ) ∣ z.im

/-- The local condition includes the coprimality of each summand. -/
def LocalRep (z q : GaussianInt) : Prop :=
  ∃ r : Fin 5 → GaussianInt, (∀ j, IsCoprime (r j) q) ∧ q ∣ z - ∑ j, (r j)^2

theorem square_admissible {p : GaussianInt} (h : Odd (p.re + p.im)) :
    Admissible (p^2) := by
  have hd : Odd (p.re - p.im) := by
    rw [Int.odd_iff] at *
    omega
  have he : Even (p.re * p.im) := by
    rcases Int.even_or_odd p.re with h₁ | h₁
    · exact h₁.mul_right _
    · have h₂ : Even p.im := by
        simpa using h.sub_odd h₁
      exact h₂.mul_left _
  obtain ⟨k, hk⟩ := he
  unfold Admissible
  rw [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  constructor
  · convert hd.mul h using 1
    ring
  · refine ⟨k, ?_⟩
    linear_combination 2 * hk

theorem Admissible.add3 {x y z : GaussianInt}
    (hx : Admissible x) (hy : Admissible y) (hz : Admissible z) :
    Admissible (x + y + z) :=
  ⟨(hx.1.add_odd hy.1).add_odd hz.1, dvd_add (dvd_add hx.2 hy.2) hz.2⟩

theorem necessary {z p₁ p₂ p₃ p₄ p₅ : GaussianInt}
    (h₁ : Odd (p₁.re + p₁.im)) (h₂ : Odd (p₂.re + p₂.im))
    (h₃ : Odd (p₃.re + p₃.im)) (h₄ : Odd (p₄.re + p₄.im))
    (h₅ : Odd (p₅.re + p₅.im)) (hz : p₁^2 + p₂^2 + p₃^2 + p₄^2 + p₅^2 = z) :
    Odd z.re ∧ (4 : ℤ) ∣ z.im := by
  subst z
  exact ((square_admissible h₁).add3 (square_admissible h₂) (square_admissible h₃)).add3
    (square_admissible h₄) (square_admissible h₅)

private theorem localRep_intro {z q x y u v w : GaussianInt}
    (hx : IsCoprime x q) (hy : IsCoprime y q) (hu : IsCoprime u q)
    (hv : IsCoprime v q) (hw : IsCoprime w q)
    (he : q ∣ z - (x^2 + y^2 + u^2 + v^2 + w^2)) : LocalRep z q := by
  refine ⟨![x,y,u,v,w], ?_, ?_⟩
  · intro j
    fin_cases j <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using he

/-- The standard Gaussian unit of square -1. -/
def gi : GaussianInt := ⟨0,1⟩

theorem gi_sq : gi ^ 2 = -1 := by decide

theorem gi_coprime (q : GaussianInt) : IsCoprime gi q := by
  refine ⟨-gi, 0, ?_⟩
  rw [neg_mul, ← pow_two, gi_sq]
  ring

private theorem odd_prime_shift {p : GaussianInt} (hp : Prime p) (h2 : ¬p ∣ 2)
    (z : GaussianInt) :
    ∃ t : GaussianInt, (t = z ∨ t = z - 2 ∨ t = z - 4) ∧ ¬p ∣ t ∧ ¬p ∣ t + 2 := by
  have h4 : ¬p ∣ 4 := fun h => h2 (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h))
  by_cases hz : p ∣ z
  · refine ⟨z - 4, Or.inr (Or.inr rfl), ?_, ?_⟩
    · intro h
      exact h4 (by simpa using dvd_sub hz h)
    · intro h
      apply h2
      convert dvd_sub hz h using 1
      ring
  by_cases hz' : p ∣ z + 2
  · refine ⟨z - 2, Or.inr (Or.inl rfl), ?_, by simpa using hz⟩
    intro h
    apply h4
    convert dvd_sub hz' h using 1
    ring
  · exact ⟨z, Or.inl rfl, hz, hz'⟩

/-- Three of the five squares can be chosen in {1,-1} at any odd Gaussian prime. -/
theorem localRep_odd_prime_pow (z : GaussianInt) {p : GaussianInt}
    (hp : Prime p) (h2 : ¬p ∣ 2) (k : ℕ) : LocalRep z (p ^ (k+1)) := by
  obtain ⟨t, ht, h₀, h₁⟩ := odd_prime_shift hp h2 z
  have hcop : IsCoprime (p^(k+1)) 2 := (hp.irreducible.coprime_iff_not_dvd.mpr h2).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  let y := b * t
  have hmod : p^(k+1) ∣ t - 2*y := by
    refine ⟨a*t, ?_⟩
    dsimp [y]
    linear_combination -t * hab
  have hpmod := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hmod
  have hcy : IsCoprime y (p^(k+1)) := by
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    apply hp.irreducible.coprime_iff_not_dvd.mpr
    intro h
    exact h₀ (by simpa using dvd_add hpmod (dvd_mul_of_dvd_right h 2))
  have hcx : IsCoprime (y+1) (p^(k+1)) := by
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    apply hp.irreducible.coprime_iff_not_dvd.mpr
    intro h
    apply h₁
    convert dvd_add hpmod (dvd_mul_of_dvd_right h 2) using 1
    ring
  have hi := gi_coprime (p^(k+1))
  have hiy := hi.mul_left hcy
  have hone : IsCoprime 1 (p^(k+1)) := isCoprime_one_left
  rcases ht with ht | ht | ht
  · apply localRep_intro hcx hiy hone hi hi
    rw [mul_pow, gi_sq]
    convert hmod using 1
    rw [ht]
    ring
  · apply localRep_intro hcx hiy hone hone hi
    rw [mul_pow, gi_sq]
    convert hmod using 1
    rw [ht]
    ring
  · apply localRep_intro hcx hiy hone hone hone
    rw [mul_pow, gi_sq]
    convert hmod using 1
    rw [ht]
    ring

/-- The prime above 2 used in the lifting step. -/
def ram : GaussianInt := 1 + gi

theorem ram_sq : ram ^ 2 = 2 * gi := by decide

private theorem ram_five_dvd (t : GaussianInt) (h₄ : (4 : ℤ) ∣ t.im)
    (h₈ : (8 : ℤ) ∣ t.re - t.im) : ram ^ 5 ∣ t := by
  have h : ram ^ 5 = ⟨-4,-4⟩ := by decide
  refine ⟨⟨-(t.re+t.im)/8, (t.re-t.im)/8⟩, ?_⟩
  rw [h]
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-- Each number congruent to 1 modulo (1+i)^5 has a square root modulo
    every power of 1+i.  The square root stays 1 modulo 1+i. -/
theorem ram_square_lift {w : GaussianInt} (hw : ram ^ 5 ∣ w - 1) (n : ℕ) :
    ∃ x : GaussianInt, ram ∣ x - 1 ∧ ram ^ (n+5) ∣ w - x^2 := by
  induction n with
  | zero => exact ⟨1, by simp, by simpa using hw⟩
  | succ n ih =>
    obtain ⟨x, hx, c, hc⟩ := ih
    obtain ⟨d, hd⟩ := hx
    refine ⟨x + gi * ram^(n+3) * c, ?_, ?_⟩
    · refine ⟨d + gi * ram^(n+2) * c, ?_⟩
      rw [show ram^(n+3) = ram^(n+2)*ram from pow_succ _ _]
      linear_combination hd
    · refine ⟨-d*c - ram^n * gi^2 * c^2, ?_⟩
      rw [show n.succ + 5 = n + 6 by omega, pow_add ram n 6, pow_add ram n 3]
      rw [pow_add ram n 5] at hc
      linear_combination hc + x * ram^n * ram^3 * c * ram_sq - ram^n * ram^5 * c * hd

private theorem ram_local_aux {z u v w t : GaussianInt} (n : ℕ)
    (hu : IsCoprime u ram) (hv : IsCoprime v ram)
    (hw : IsCoprime w ram) (ht : IsCoprime t ram)
    (h : ram^5 ∣ z - (u^2 + v^2 + w^2 + t^2) - 1) : LocalRep z (ram^n) := by
  obtain ⟨x, hx, hpow⟩ := ram_square_lift h n
  have hcx : IsCoprime x ram := by
    simpa using IsCoprime.add_one_left_of_dvd hx
  apply localRep_intro hu.pow_right hv.pow_right hw.pow_right ht.pow_right hcx.pow_right
  rw [← sub_sub]
  exact dvd_trans (pow_dvd_pow ram (show n ≤ n + 5 by omega)) hpow

/-- The parity obstruction is sufficient at the ramified prime, to all orders. -/
theorem localRep_ram_pow {z : GaussianInt} (hz : Admissible z) (n : ℕ) :
    LocalRep z (ram^n) := by
  obtain ⟨hr, hi⟩ := hz
  rw [Int.odd_iff] at hr
  have h : (8 : ℤ) ∣ z.re - z.im + 3 ∨ (8 : ℤ) ∣ z.re - z.im + 1 ∨
      (8 : ℤ) ∣ z.re - z.im - 1 ∨ (8 : ℤ) ∣ z.re - z.im - 3 := by omega
  have h₁ : IsCoprime 1 ram := isCoprime_one_left
  have hᵢ := gi_coprime ram
  rcases h with h | h | h | h
  · apply ram_local_aux n hᵢ hᵢ hᵢ hᵢ
    apply ram_five_dvd <;> simp [gi_sq] <;> omega
  · apply ram_local_aux n h₁ hᵢ hᵢ hᵢ
    apply ram_five_dvd <;> simp [gi_sq] <;> omega
  · apply ram_local_aux n h₁ h₁ hᵢ hᵢ
    apply ram_five_dvd <;> simp [gi_sq] <;> omega
  · apply ram_local_aux n h₁ h₁ h₁ hᵢ
    apply ram_five_dvd <;> simp [gi_sq] <;> omega

theorem LocalRep.of_dvd {z q d : GaussianInt}
    (h : LocalRep z q) (hdiv : d ∣ q) : LocalRep z d := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, ?_, dvd_trans hdiv he⟩
  obtain ⟨a, rfl⟩ := hdiv
  exact fun j => (hr j).of_mul_right_left

private theorem coprime_lift {x y q : GaussianInt}
    (hy : IsCoprime y q) (h : q ∣ x - y) : IsCoprime x q := by
  obtain ⟨k, hk⟩ := h
  rw [sub_eq_iff_eq_add.mp hk, IsCoprime.mul_add_left_left_iff]
  exact hy

private theorem squares_lift {z q : GaussianInt} {r t : Fin 5 → GaussianInt}
    (hr : q ∣ z - ∑ j, (r j)^2) (h : ∀ j, q ∣ t j - r j) :
    q ∣ z - ∑ j, (t j)^2 := by
  have hdiff : q ∣ ∑ j, ((t j)^2 - (r j)^2) :=
    Finset.dvd_sum fun j _ => dvd_trans (h j) (sub_dvd_pow_sub_pow _ _ 2)
  rw [Finset.sum_sub_distrib] at hdiff
  convert dvd_sub hr hdiff using 1
  ring

/-- Chinese remaindering of five local unit-square representations. -/
theorem LocalRep.mul {z q d : GaussianInt}
    (hr : LocalRep z q) (hs : LocalRep z d) (hcp : IsCoprime q d) :
    LocalRep z (q*d) := by
  obtain ⟨r, hr, er⟩ := hr
  obtain ⟨s, hs, es⟩ := hs
  obtain ⟨a, b, hab⟩ := hcp
  let t := fun j => s j * a * q + r j * b * d
  have hq (j : Fin 5) : q ∣ t j - r j := by
    refine ⟨a * (s j - r j), ?_⟩
    dsimp [t]
    linear_combination r j * hab
  have hd (j : Fin 5) : d ∣ t j - s j := by
    refine ⟨b * (r j - s j), ?_⟩
    dsimp [t]
    linear_combination s j * hab
  have hc : IsCoprime q d := ⟨a, b, hab⟩
  exact ⟨t, fun j => (coprime_lift (hr j) (hq j)).mul_right (coprime_lift (hs j) (hd j)),
    hc.mul_dvd (squares_lift er hq) (squares_lift es hd)⟩

/-- All congruence conditions, including at composite moduli. -/
theorem localRep {z : GaussianInt} (hz : Admissible z) (q : GaussianInt)
    (hq : q ≠ 0) : LocalRep z q := by
  revert hq
  induction q using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => (h rfl).elim
  | h1 h => exact fun _ => ⟨fun _ => 1, fun _ => isCoprime_one_left, h.dvd⟩
  | @hpr p k hp =>
    intro _
    by_cases h2 : p ∣ 2
    · have hd : p ∣ ram := hp.dvd_of_dvd_pow (n := 2) (by
        rw [ram_sq]
        exact dvd_mul_of_dvd_left h2 gi)
      exact (localRep_ram_pow hz k).of_dvd (pow_dvd_pow_of_dvd hd k)
    · cases k with
      | zero => exact ⟨fun _ => 1, fun _ => isCoprime_one_left, by simp⟩
      | succ k => exact localRep_odd_prime_pow z hp h2 k
  | hcp h hr hs =>
    intro hne
    exact (hr (left_ne_zero_of_mul hne)).mul (hs (right_ne_zero_of_mul hne)) h.isCoprime

end GaussianFive

end

section

/-!
# Additive characters on Gaussian residue rings
-/

namespace GaussianFive

open Finset
open scoped Classical
noncomputable section

abbrev Residue (q : GaussianInt) := GaussianInt ⧸ Ideal.span ({q} : Set GaussianInt)

def proj (q : GaussianInt) : GaussianInt →+* Residue q :=
  Ideal.Quotient.mk _

theorem proj_surjective (q : GaussianInt) : Function.Surjective (proj q) :=
  Ideal.Quotient.mk_surjective

theorem proj_eq_iff {x y q : GaussianInt} :
    proj q x = proj q y ↔ q ∣ x - y := by
  rw [proj, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem proj_zero_iff {x q : GaussianInt} :
    proj q x = 0 ↔ q ∣ x := by
  rw [proj, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

def liftRep (q : GaussianInt) (x : Residue q) : GaussianInt :=
  Classical.choose (proj_surjective q x)

@[simp] theorem proj_liftRep (q : GaussianInt) (x : Residue q) :
    proj q (liftRep q x) = x :=
  Classical.choose_spec (proj_surjective q x)

theorem isUnit_proj_iff {q x : GaussianInt} :
    IsUnit (proj q x) ↔ IsCoprime x q := by
  rw [isUnit_iff_exists_inv']
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := proj_surjective q b
    rw [← map_mul, ← map_one (proj q), proj_eq_iff] at hb
    obtain ⟨k,hk⟩ := hb
    exact ⟨a, -k, by linear_combination hk⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨proj q a, ?_⟩
    rw [← map_mul, ← map_one (proj q), proj_eq_iff]
    exact ⟨-b, by linear_combination hab⟩

theorem coprime_liftRep (q : GaussianInt) (a : (Residue q)ˣ) :
    IsCoprime (liftRep q a) q := by
  rw [← isUnit_proj_iff, proj_liftRep]
  exact a.isUnit

private def zgCoord : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re,z.im]
  invFun t := ⟨t 0,t 1⟩
  left_inv _ := rfl
  right_inv t := by ext j; fin_cases j <;> rfl
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' a x := by
    ext j
    fin_cases j <;> simp [zsmul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]

private theorem zgCoord_apply (x : GaussianInt) : zgCoord x = ![x.re,x.im] := rfl

private theorem zgCoord_symm_apply (x : Fin 2 → ℤ) : zgCoord.symm x = ⟨x 0,x 1⟩ := rfl

private def zgBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  (Pi.basisFun ℤ (Fin 2)).map zgCoord.symm

theorem algebra_norm_eq (q : GaussianInt) :
    Algebra.norm ℤ q = q.norm := by
  rw [Algebra.norm_eq_matrix_det zgBasis, Matrix.det_fin_two, Algebra.leftMulMatrix_apply]
  simp [LinearMap.toMatrix_apply, zgBasis, zgCoord_apply, zgCoord_symm_apply,
    Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem nat_card_residue (q : GaussianInt) :
    Nat.card (Residue q) = q.norm.natAbs := by
  let := Module.Free.of_basis zgBasis
  let := Module.Finite.of_basis zgBasis
  rw [← algebra_norm_eq, ← Ideal.absNorm_span_singleton, Ideal.absNorm_apply]
  rfl

instance residueFinite (q : GaussianInt) [NeZero q] : Finite (Residue q) :=
  Nat.finite_of_card_ne_zero (by
    rw [nat_card_residue]
    simpa [GaussianInt.norm_eq_zero] using (NeZero.ne q))

instance residueFintype (q : GaussianInt) [NeZero q] : Fintype (Residue q) :=
  Fintype.ofFinite _

theorem card_residue (q : GaussianInt) [NeZero q] :
    Fintype.card (Residue q) = q.norm.natAbs := by
  rw [← Nat.card_eq_fintype_card, nat_card_residue]

theorem gaussian_cast_ne_zero {q : GaussianInt} (h : q ≠ 0) : (q : ℂ) ≠ 0 := by
  intro he
  exact h (GaussianInt.toComplex_injective (he.trans GaussianInt.toComplex_zero.symm))

theorem phase_div_mul (q : GaussianInt) [NeZero q] (a x : GaussianInt) :
    phase ((a : ℂ) / q) (q*x) = 1 := by
  have hq := gaussian_cast_ne_zero (NeZero.ne q)
  have h : (a : ℂ) / q * ((q*x : GaussianInt) : ℂ) = a * (x : ℂ) := by
    rw [GaussianInt.toComplex_mul, ← mul_assoc, div_mul_cancel₀ _ hq]
  simpa only [phase, h] using (phase_cast a x)

theorem phase_div_eq (q : GaussianInt) [NeZero q] {x y : GaussianInt}
    (h : proj q x = proj q y) (a : GaussianInt) :
    phase ((a : ℂ) / q) x = phase ((a : ℂ) / q) y := by
  obtain ⟨b, hb⟩ := proj_eq_iff.mp h
  rw [sub_eq_iff_eq_add.mp hb, phase_add, phase_div_mul, one_mul]

def resPhase (q : GaussianInt) [NeZero q] : AddChar (Residue q) ℂ where
  toFun x := phase ((1 : GaussianInt) / (q : ℂ)) (liftRep q x)
  map_zero_eq_one' := by
    rw [phase_div_eq q (y := 0) (by simp) 1, phase_zero]
  map_add_eq_mul' x y := by
    rw [phase_div_eq q (y := liftRep q x + liftRep q y) (by simp) 1, phase_add]

theorem resPhase_proj (q : GaussianInt) [NeZero q] (x : GaussianInt) :
    resPhase q (proj q x) = phase ((1 : ℂ) / q) x := by
  change phase ((1 : GaussianInt) / (q : ℂ)) (liftRep q (proj q x)) = _
  rw [phase_div_eq q (proj_liftRep q (proj q x)) 1, GaussianInt.toComplex_one]

theorem resPhase_mul_proj (q : GaussianInt) [NeZero q] (a x : GaussianInt) :
    resPhase q (proj q a * proj q x) = phase ((a : ℂ) / q) x := by
  rw [← map_mul, resPhase_proj, phase, phase, GaussianInt.toComplex_mul]
  rw [show (1 : ℂ) / q * (a * (x : ℂ)) = (a : ℂ) / q * x by ring]

theorem resPhase_norm (q : GaussianInt) [NeZero q] (x : Residue q) :
    ‖resPhase q x‖ = 1 := phase_norm _ _

theorem phase_eq_one_iff (α : ℂ) (x : GaussianInt) :
    phase α x = 1 ↔ ∃ n : ℤ, (α * (x : ℂ)).re = n := by
  rw [phase, Complex.exp_eq_one_iff]
  have h : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    rw [mul_comm] at hn
    have eq := mul_right_cancel₀ h hn
    exact ⟨n, by exact_mod_cast eq⟩
  · rintro ⟨n,hn⟩
    exact ⟨n, by rw [hn, Complex.ofReal_intCast, mul_comm]⟩

theorem phase_trivial_iff (α : ℂ) :
    (∀ x : GaussianInt, phase α x = 1) ↔ ∃ z : GaussianInt, α = (z : ℂ) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (phase_eq_one_iff α 1).mp (h 1)
    obtain ⟨b,hb⟩ := (phase_eq_one_iff α gi).mp (h gi)
    rw [GaussianInt.toComplex_one, mul_one] at ha
    have hgi : (gi : ℂ) = Complex.I := by simp [gi, GaussianInt.toComplex_def']
    rw [hgi, Complex.mul_I_re] at hb
    refine ⟨⟨a,-b⟩, ?_⟩
    apply Complex.ext
    · simpa using ha
    · rw [GaussianInt.im_toComplex, Int.cast_neg, ← hb, neg_neg]
  · rintro ⟨z,rfl⟩
    exact phase_cast z

theorem resPhase_primitive (q : GaussianInt) [NeZero q] :
    (resPhase q).IsPrimitive := by
  intro a ha h
  obtain ⟨b,rfl⟩ := proj_surjective q a
  have hall (x : GaussianInt) : phase ((b : ℂ)/q) x = 1 := by
    rw [← resPhase_mul_proj q b x, ← AddChar.mulShift_apply, h]
    rfl
  obtain ⟨u, hu⟩ := (phase_trivial_iff _).mp hall
  apply ha
  rw [proj_zero_iff]
  refine ⟨u, GaussianInt.toComplex_injective ?_⟩
  rw [GaussianInt.toComplex_mul, mul_comm]
  exact (div_eq_iff (gaussian_cast_ne_zero (NeZero.ne q))).mp hu

theorem sum_resPhase_mul (q : GaussianInt) [NeZero q] (a : Residue q) :
    (∑ x, resPhase q (a*x)) = if a = 0 then (q.norm.natAbs : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, card_residue]
  · rw [ite_eq_right ha]
    exact AddChar.sum_eq_zero_of_ne_one (resPhase_primitive q ha)

/-- Number of units in a Gaussian quotient. -/
def unitCount (q : GaussianInt) : ℕ := Nat.card (Residue q)ˣ

theorem card_units (q : GaussianInt) [NeZero q] :
    Fintype.card (Residue q)ˣ = unitCount q := by
  rw [unitCount, Nat.card_eq_fintype_card]

theorem unitCount_pos (q : GaussianInt) [NeZero q] : 0 < unitCount q := by
  rw [← card_units]
  exact Fintype.card_pos

theorem sum_units_eq_sum_ite {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    {A : Type*} [AddCommMonoid A] (f : R → A) :
    (∑ u : Rˣ, f (u : R)) = ∑ x : R, if IsUnit x then f x else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun u _ => u.val)
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
  · exact fun u _ v _ h => Units.ext h
  · intro x hx
    have hu := (Finset.mem_filter.mp hx).2
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  · intro u _
    rfl

theorem prime_isUnit_iff {p : GaussianInt} (hp : Prime p) (r : Residue p) :
    IsUnit r ↔ r ≠ 0 := by
  obtain ⟨x,rfl⟩ := proj_surjective p r
  rw [isUnit_proj_iff, isCoprime_comm, hp.irreducible.coprime_iff_not_dvd,
    ne_eq, proj_zero_iff]

theorem sum_units_prime {p : GaussianInt} [NeZero p] (hp : Prime p)
    {A : Type*} [AddCommMonoid A] (f : Residue p → A) :
    (∑ u : (Residue p)ˣ, f (u : Residue p)) + f 0 = ∑ x : Residue p, f x := by
  rw [sum_units_eq_sum_ite]
  simp_rw [prime_isUnit_iff hp]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun x : Residue p => x ≠ 0) = Finset.univ.erase 0 := by
    ext x
    simp
  rw [he, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

theorem unitCount_prime {p : GaussianInt} (hp : Prime p) :
    unitCount p + 1 = p.norm.natAbs := by
  let := NeZero.mk hp.ne_zero
  simpa [card_units, card_residue] using (sum_units_prime hp (fun _ => (1 : ℕ)))

end
end GaussianFive

end

section

/-!
# The normalized Gaussian rational coefficients
-/

namespace GaussianFive

open Finset
open scoped Classical
noncomputable section

def denRep (d : Associates GaussianInt) : GaussianInt := Quot.out d

@[simp] theorem mk_denRep (d : Associates GaussianInt) : Associates.mk (denRep d) = d :=
  Associates.quot_out d

theorem denRep_mk (q : GaussianInt) : Associated (denRep (Associates.mk q)) q :=
  Associates.mk_quot_out q

theorem denRep_injective : Function.Injective denRep :=
  Function.LeftInverse.injective mk_denRep

@[simp] theorem denRep_zero : denRep 0 = 0 := Associates.quot_out_zero

@[simp] theorem denRep_eq_zero {d : Associates GaussianInt} : denRep d = 0 ↔ d = 0 := by
  rw [← Associates.mk_eq_zero, mk_denRep]

theorem denRep_ne_zero {d : Associates GaussianInt} (h : d ≠ 0) : denRep d ≠ 0 :=
  mt denRep_eq_zero.mp h

instance denRepNeZero (d : Associates GaussianInt) [NeZero d] : NeZero (denRep d) :=
  ⟨denRep_ne_zero (NeZero.ne d)⟩

theorem denRep_norm_mk (q : GaussianInt) :
    (denRep (Associates.mk q)).norm = q.norm :=
  Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ) ≤ 0) (denRep_mk q)

theorem denRep_prime {d : Associates GaussianInt} (h : Prime d) : Prime (denRep d) := by
  rwa [← Associates.prime_mk, mk_denRep]

def center (q : GaussianInt) (a : Residue q) : ℂ := (liftRep q a : ℂ) / q

/-- Quadratic sum over the units, including all four associates when distinct. -/
def unitGauss (q : GaussianInt) [NeZero q] (a : Residue q) : ℂ :=
  ∑ u : (Residue q)ˣ, resPhase q (a * (u : Residue q)^2)

def gaussMean (q : GaussianInt) [NeZero q] (a : Residue q) : ℂ :=
  unitGauss q a / (unitCount q : ℂ)

def singularTerm (z q : GaussianInt) [NeZero q] (a : Residue q) : ℂ :=
  gaussMean q a ^ 5 * resPhase q (a * proj q (-z))

def primCoeff (z q : GaussianInt) [NeZero q] : ℂ :=
  ∑ a : (Residue q)ˣ, singularTerm z q a

def allCoeff (z q : GaussianInt) [NeZero q] : ℂ :=
  ∑ a : Residue q, singularTerm z q a

def assocCoeff (z : GaussianInt) (d : Associates GaussianInt) : ℂ :=
  if h : d = 0 then 0 else
    let := NeZero.mk h
    primCoeff z (denRep d)

@[simp] theorem assocCoeff_zero (z : GaussianInt) : assocCoeff z 0 = 0 := by
  simp [assocCoeff]

theorem assocCoeff_eq (z : GaussianInt) (d : Associates GaussianInt) [NeZero d] :
    assocCoeff z d = primCoeff z (denRep d) := by
  simp [assocCoeff, NeZero.ne d]

theorem resPhase_center (q : GaussianInt) [NeZero q] (a : Residue q) (x : GaussianInt) :
    resPhase q (a * proj q x) = phase (center q a) x := by
  simpa only [proj_liftRep, center] using resPhase_mul_proj q (liftRep q a) x

theorem gaussMean_eq (q : GaussianInt) [NeZero q] (a : Residue q) :
    gaussMean q a =
      (∑ r : (Residue q)ˣ, phase (center q a) ((liftRep q r)^2)) / (unitCount q : ℂ) := by
  simp only [gaussMean, unitGauss, ← resPhase_center, map_pow, proj_liftRep]

theorem singularTerm_eq (z q : GaussianInt) [NeZero q] (a : Residue q) :
    singularTerm z q a = gaussMean q a ^ 5 * phase (center q a) (-z) := by
  rw [singularTerm, resPhase_center]

theorem unitCount_ne_zero (q : GaussianInt) [NeZero q] : (unitCount q : ℂ) ≠ 0 := by
  exact_mod_cast (unitCount_pos q).ne'

@[simp] theorem unitGauss_zero (q : GaussianInt) [NeZero q] :
    unitGauss q 0 = unitCount q := by
  simp [unitGauss, card_units]

@[simp] theorem gaussMean_zero (q : GaussianInt) [NeZero q] : gaussMean q 0 = 1 := by
  rw [gaussMean, unitGauss_zero, div_self (unitCount_ne_zero q)]

@[simp] theorem singularTerm_zero (z q : GaussianInt) [NeZero q] : singularTerm z q 0 = 1 := by
  simp [singularTerm]

theorem unitGauss_norm_le (q : GaussianInt) [NeZero q] (a : Residue q) :
    ‖unitGauss q a‖ ≤ unitCount q := by
  unfold unitGauss
  refine (norm_sum_le _ _).trans ?_
  simp [card_units]

theorem gaussMean_norm_le (q : GaussianInt) [NeZero q] (a : Residue q) :
    ‖gaussMean q a‖ ≤ 1 := by
  rw [gaussMean, norm_div, Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast unitCount_pos q)).mpr (unitGauss_norm_le q a)

theorem primCoeff_one (z : GaussianInt) : primCoeff z 1 = 1 := by
  have hs : ∀ x : Residue 1, x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := proj_surjective 1 x
    exact proj_zero_iff.mpr (one_dvd _)
  let : Subsingleton (Residue 1) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  rw [primCoeff, Fintype.sum_unique]
  exact (congrArg (singularTerm z 1) (hs _)).trans (singularTerm_zero z 1)

end
end GaussianFive

end

section

/- The auxiliary weight and the lattice count are on the same closed integer
rectangle, clipped to the original box. This avoids any area discrepancy.
-/
namespace GaussianFive
open Filter Finset
open scoped Classical
noncomputable section

def inRect (a b c d : ℤ) (z : GaussianInt) : Prop :=
  a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d

def rectCount (X : ℕ) (a b c d : ℤ) : ℕ := ((box X).filter (inRect a b c d)).card

def primeRectLog (X : ℕ) (q : GaussianInt) (r : (Residue q)ˣ) (a b c d : ℤ) : ℝ :=
  ∑ z ∈ (primeBox X).filter (fun z => inRect a b c d z ∧ proj q z = r),
    Real.log (‖(z : ℂ)‖ ^ 2)

def RectSW (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q : GaussianInt, q ≠ 0 →
    ‖(q : ℂ)‖ ≤ (Real.log X) ^ A → ∀ r : (Residue q)ˣ, ∀ a b c d : ℤ,
      |primeRectLog X q r a b c d - κ * rectCount X a b c d / unitCount q| ≤
        (X : ℝ) ^ 2 / (Real.log X) ^ B

end
end GaussianFive

end
