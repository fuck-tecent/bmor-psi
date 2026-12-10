import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeScalarLevel
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeProjectivePackets

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem totient_divisor_cover (q : ℕ) (hq : 0 < q) : q ≤ q.divisors.card*q.totient := by
  calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := Finset.sum_le_sum (fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = _ := by simp

theorem unit_orbit_card_bound {A q k : ℕ} (hq : 0 < q) (h : A*q.totient ≤ q^(k+1)) :
    A ≤ q^k*q.divisors.card := by
  apply Nat.le_of_mul_le_mul_right (c := q) _ hq
  calc
    A*q ≤ A*(q.divisors.card*q.totient) := Nat.mul_le_mul_left _ (totient_divisor_cover q hq)
    _ = (A*q.totient)*q.divisors.card := by ring
    _ ≤ q^(k+1)*q.divisors.card := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_succ]; ring

noncomputable def lineUnitVector {R : Type*} [CommRing R] (a : RingLine R × Rˣ) : R × R :=
  ((a.2:R)*a.1.out.val 0 0,(a.2:R)*a.1.out.val 1 0)

theorem line_unit_vector_injective {R : Type*} [CommRing R] : Function.Injective (lineUnitVector (R := R)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  have h0 := congrArg Prod.fst he
  have h1 := congrArg Prod.snd he
  change (u:R)*x.out.val 0 0 = (v:R)*y.out.val 0 0 at h0
  change (u:R)*x.out.val 1 0 = (v:R)*y.out.val 1 0 at h1
  have hxy : x=y := by
    rw [← QuotientGroup.out_eq' x,← QuotientGroup.out_eq' y]
    apply (ring_line_eq _ _).mpr
    apply u.isUnit.mul_right_inj.mp
    rw [mul_zero]
    linear_combination y.out.val 1 0*h0-y.out.val 0 0*h1
  subst y
  have hdet := x.out.det_coe
  rw [Matrix.det_fin_two] at hdet
  have huv : u=v := by
    apply Units.ext
    linear_combination x.out.val 1 1*h0-x.out.val 0 1*h1-((u:R)-(v:R))*hdet
  exact Prod.ext rfl huv

theorem ring_line_card (q : ℕ) [NeZero q] : Nat.card (RingLine (ZMod q)) ≤ q*q.divisors.card := by
  have hh := Nat.card_le_card_of_injective (lineUnitVector (R := ZMod q)) line_unit_vector_injective
  have h : Nat.card (RingLine (ZMod q))*q.totient ≤ q^(1+1) := by
    change Nat.card (RingLine (ZMod q))*q.totient ≤ q^2
    simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units_eq_totient,
      Nat.card_eq_fintype_card (α := ZMod q),ZMod.card,pow_two] using hh
  simpa only [pow_one] using unit_orbit_card_bound (Nat.pos_of_ne_zero (NeZero.ne q)) h

theorem special_linear_card (q : ℕ) [NeZero q] : Nat.card SL(2,ZMod q) ≤ q^3*q.divisors.card := by
  have hh := Nat.card_le_card_of_injective (fun u : GL (Fin 2) (ZMod q) => u.val) Units.val_injective
  rw [Matrix.card_matrix] at hh
  have h : Nat.card SL(2,ZMod q)*q.totient ≤ q^(3+1) := by
    have he := Matrix.card_SL_mul_card_units (n := Fin 2) (R := ZMod q)
    rw [← he] at hh
    simpa only [Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units_eq_totient,
      Nat.card_eq_fintype_card (α := ZMod q),ZMod.card,Nat.card_fin] using hh
  exact unit_orbit_card_bound (Nat.pos_of_ne_zero (NeZero.ne q)) h

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

def affineSmallUnit {R : Type*} [CommRing R] (b h : R) (hb : b ^ 2 = 0) : Rˣ where
  val := 1 + b * h
  inv := 1 - b * h
  val_inv := by linear_combination -(h ^ 2) * hb
  inv_val := by linear_combination -(h ^ 2) * hb

noncomputable def residuePhase {c : ℕ} [NeZero c] (m n : ZMod c) (u : (ZMod c)ˣ) : ℂ :=
  ZMod.stdAddChar (m * (u : ZMod c) + n * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))

theorem residue_phase_shift {c : ℕ} [NeZero c] (m n b h : ZMod c) (hb : b ^ 2 = 0)
    (u : (ZMod c)ˣ) :
    residuePhase m n (u * affineSmallUnit b h hb) = residuePhase m n u *
      ZMod.stdAddChar ((b * (m * (u : ZMod c) - n * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))) * h) := by
  simp only [residuePhase, ← AddChar.map_add_eq_mul]
  congr 1
  change m * ((u : ZMod c) * (1 + b * h)) + n * ((1 - b * h) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) = _
  ring

theorem frozenKernel_stationary {c : ℕ} [NeZero c] (m n : ℕ) (b : ZMod c) (hb : b ^ 2 = 0) :
    frozenKernel c m n = ∑ u ∈ (Finset.univ : Finset (ZMod c)ˣ).filter
      (fun (u : (ZMod c)ˣ) => b * ((m : ZMod c) * (u : ZMod c) ^ 2 - n) = 0),
      residuePhase (m : ZMod c) (n : ZMod c) u := by
  classical
  let f := residuePhase (m : ZMod c) (n : ZMod c)
  let G (u : (ZMod c)ˣ) : ZMod c := b * ((m : ZMod c) * u - (n : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
  have hf : frozenKernel c m n = ∑ u, f u := by
    simp only [frozenKernel_as_characters, f, residuePhase, AddChar.map_add_eq_mul]
  have hrow (u : (ZMod c)ˣ) : (∑ h, ZMod.stdAddChar (G u * h)) = if G u = 0 then (c : ℂ) else 0 := by
    by_cases he : G u = 0
    · simp [he, ZMod.card]
    · simpa only [ite_eq_right he, AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar c he)
  have hcond (u : (ZMod c)ˣ) : G u = 0 ↔ b * ((m : ZMod c) * (u : ZMod c) ^ 2 - n) = 0 := by
    have he : G u * (u : ZMod c) = b * ((m : ZMod c) * (u : ZMod c) ^ 2 - n) := by
      dsimp only [G]
      linear_combination -b * (n : ZMod c) * (Units.inv_mul u)
    rw [← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h
      calc
        G u = (G u * (u : ZMod c)) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := by simp [mul_assoc]
        _ = 0 := by rw [h, zero_mul]
  have hsum (h : ZMod c) : (∑ u, f u) = ∑ u, f u * ZMod.stdAddChar (G u * h) := by
    have he := Equiv.sum_comp (Equiv.mulRight (affineSmallUnit b h hb)) f
    rw [← he]
    apply Finset.sum_congr rfl
    intro u _
    exact residue_phase_shift _ _ _ _ hb u
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne c)
  apply mul_left_cancel₀ hc
  rw [hf, Finset.sum_filter]
  calc
    _ = ∑ _h : ZMod c, ∑ u, f u := by simp [ZMod.card]
    _ = ∑ h : ZMod c, ∑ u, f u * ZMod.stdAddChar (G u * h) := Finset.sum_congr rfl (fun h _ => hsum h)
    _ = ∑ u, f u * ∑ h, ZMod.stdAddChar (G u * h) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [hrow]
      by_cases he : G u = 0
      · simp [he, (hcond u).mp he, f, mul_comm]
      · have hn : b * ((m : ZMod c) * (u : ZMod c) ^ 2 - n) ≠ 0 := fun h => he ((hcond u).mpr h)
        rw [ite_eq_right he, ite_eq_right hn, mul_zero, mul_zero]

theorem zmod_cancel_factor {d k : ℕ} (hk : 0 < k) (z : ℤ) :
    (k : ZMod (d * k)) * (z : ZMod (d * k)) = 0 ↔ (z : ZMod d) = 0 := by
  have hki : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Int.cast_natCast k, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul, mul_comm (d : ℤ) (k : ℤ)]
  exact mul_dvd_mul_iff_left hki

/-- For d² dividing c, the phases outside m·u² = n (mod d) cancel exactly. -/
theorem frozenKernel_square_support (d k : ℕ) [NeZero d] [NeZero k] (hdk : d ∣ k) (m n : ℕ) :
    frozenKernel (d * k) m n = ∑ u ∈ (Finset.univ : Finset (ZMod (d * k))ˣ).filter
      (fun (u : (ZMod (d * k))ˣ) => (m : ZMod d) * (ZMod.castHom (dvd_mul_right d k) (ZMod d) (u : ZMod (d * k))) ^ 2 = n),
      residuePhase (m : ZMod (d * k)) (n : ZMod (d * k)) u := by
  let b : ZMod (d * k) := k
  let π := ZMod.castHom (dvd_mul_right d k) (ZMod d)
  have hb : b ^ 2 = 0 := by
    change (k : ZMod (d * k)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_two]
    exact mul_dvd_mul_right hdk k
  rw [frozenKernel_stationary m n b hb]
  congr 1
  apply Finset.filter_congr
  intro u _
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective ((m : ZMod (d * k)) * (u : ZMod (d * k)) ^ 2 - (n : ZMod (d * k)))
  have he := congrArg π hz
  simp only [map_intCast, map_sub, map_mul, map_natCast, map_pow] at he
  change (k : ZMod (d * k)) * _ = 0 ↔ (m : ZMod d) * π (u : ZMod (d * k)) ^ 2 = n
  rw [← hz, zmod_cancel_factor (Nat.pos_of_ne_zero (NeZero.ne k)), he, sub_eq_zero]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem equal_line_scaled_column {R : Type*} [CommRing R] (g h : SL(2,R))
    (he : (QuotientGroup.mk g : RingLine R)=QuotientGroup.mk h) :
    ∃ u : Rˣ, ∀ i : Fin 2, h.val i 0 = (u:R)*g.val i 0 := by
  let b := g⁻¹*h
  have hb : b.val 1 0 = 0 := (QuotientGroup.eq.mp he : g⁻¹*h ∈ lineStabilizer R)
  have hdet := b.det_coe
  rw [Matrix.det_fin_two,hb,mul_zero,sub_zero] at hdet
  have hu : IsUnit (b.val 0 0) := isUnit_of_mul_isUnit_left (by rw [hdet]; exact isUnit_one : IsUnit (b.val 0 0*b.val 1 1))
  have hh : g*b=h := by dsimp only [b]; group
  refine ⟨hu.unit,fun i => ?_⟩
  rw [← hh,IsUnit.unit_spec]
  change (g.val*b.val) i 0 = b.val 0 0*g.val i 0
  simp [Matrix.mul_apply, Fin.sum_univ_two,hb, mul_comm]

def tangentDet {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (x y : R) :=
  x*(A 1 0*x+A 1 1*y)-y*(A 0 0*x+A 0 1*y)

theorem tangent_det_scaled {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (w x y : R) :
    tangentDet A (w*x) (w*y)=w^2*tangentDet A x y := by dsimp only [tangentDet]; ring

theorem cancel_large_modulus {e d : ℕ} [NeZero d] (z : ZMod (e*d)) :
    (d : ZMod (e*d))*z=0 ↔ ZMod.castHom (dvd_mul_right e d) (ZMod e) z=0 := by
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast]
  exact zmod_cancel_factor (Nat.pos_of_ne_zero (NeZero.ne d)) w

def largeReduction (e d : ℕ) : ZMod (e*d) →+* ZMod d := ZMod.castHom (dvd_mul_left d e) _
def smallReduction (e d : ℕ) : ZMod (e*d) →+* ZMod e := ZMod.castHom (dvd_mul_right e d) _

theorem kernel_entry_lift {e d : ℕ} (z : ZMod (e*d)) (hz : largeReduction e d z=0) :
    ∃ a : ZMod (e*d), z=(d : ZMod (e*d))*a := by
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨a,ha⟩ := hz
  exact ⟨a,by rw [ha,Int.cast_mul,Int.cast_natCast]⟩

def principalReduction (e d : ℕ) : SL(2,ZMod (e*d)) →* SL(2,ZMod d) :=
  SpecialLinearGroup.map (largeReduction e d)

theorem principal_matrix_entries (e d : ℕ) (g : (principalReduction e d).ker) :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod (e*d)), ∀ i j, g.val.val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (e*d))) i j +
      (d : ZMod (e*d))*A i j := by
  have hg := g.property
  change principalReduction e d g.val = 1 at hg
  have hh (i j : Fin 2) := congrArg (fun x : SL(2,ZMod d) => x.val i j) hg
  have h (i j : Fin 2) : ∃ a : ZMod (e*d),
      g.val.val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (e*d))) i j + (d : ZMod (e*d))*a := by
    have he := hh i j
    change largeReduction e d (g.val.val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod d)) i j at he
    have hz : largeReduction e d (g.val.val i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (e*d))) i j)=0 := by
      rw [map_sub,he]
      by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
    obtain ⟨a,ha⟩ := kernel_entry_lift _ hz
    exact ⟨a,by linear_combination ha⟩
  choose A hA using h
  exact ⟨A,hA⟩

noncomputable def principalMatrix (e d : ℕ) (g : (principalReduction e d).ker) :=
  (principal_matrix_entries e d g).choose

theorem principal_matrix_spec {e d : ℕ} (g : (principalReduction e d).ker) (i j : Fin 2) :
    g.val.val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (e*d))) i j + (d:ZMod (e*d))*principalMatrix e d g i j :=
  (principal_matrix_entries e d g).choose_spec i j

end BlomerPascadiResearch

end
