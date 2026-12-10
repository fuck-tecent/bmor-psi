import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuadraticResidueFibers
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem quadratic_root_bound_by_content {q t F : ℕ} [NeZero q] (A B C : ℤ)
    (ht : ∀ k : ℕ, k ∣ q → (k:ℤ) ∣ A → (k:ℤ) ∣ B → (k:ℤ) ∣ C → k ∣ t)
    (hF : ∀ z : ℕ, z^2 ∣ q*t → z ≤ F)
    (S : Finset (ZMod q)) (hS : ∀ x ∈ S, quadraticValue A B C x=0) :
    S.card ≤ q.divisors.card * F := by
  classical
  obtain h0 | hne := S.eq_empty_or_nonempty
  · simp [h0]
  obtain ⟨x₀,hx₀⟩ := hne
  let z (x : ZMod q) : ℤ := x.val
  let f (x : ZMod q) := q.gcd (z x-z x₀).natAbs
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hval (x : ZMod q) (hx : x ∈ S) : (q:ℤ) ∣ A*(z x)^2+B*z x+C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa [z,quadraticValue] using hS x hx
  have hprod (x : ZMod q) (hx : x ∈ S) :
      (q:ℤ) ∣ (z x-z x₀)*(A*(z x+z x₀)+B) := by
    convert dvd_sub (hval x hx) (hval x₀ hx₀) using 1 <;> ring
  have hmaps (x : ZMod q) (_ : x ∈ S) : f x ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  have layer (u : ℕ) (hu : u ∈ q.divisors) : (S.filter fun x => f x=u).card ≤ F := by
    let E := S.filter fun x => f x=u
    obtain he | hne := E.eq_empty_or_nonempty
    · change E.card ≤ F; simp [he]
    obtain ⟨y,hy⟩ := hne
    let v := q/u
    let k := v.gcd A.natAbs
    let w := v/k
    have hud := Nat.dvd_of_mem_divisors hu
    have hup := Nat.pos_of_mem_divisors hu
    have huv : u*v=q := Nat.mul_div_cancel' hud
    have hvp : 0<v := Nat.div_pos (Nat.le_of_dvd hq hud) hup
    have hkw : k*w=v := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hkq : k ∣ q := (Nat.gcd_dvd_left ..).trans (huv ▸ dvd_mul_left v u)
    have hka : (k:ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
    have hkv : (k:ℤ) ∣ (v:ℤ) := by exact_mod_cast (Nat.gcd_dvd_left v A.natAbs)
    have h₁ (x : ZMod q) (hx : x ∈ E) : (u:ℤ) ∣ z x-z x₀ := by
      rw [← (Finset.mem_filter.mp hx).2]
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
    have h₂ (x : ZMod q) (hx : x ∈ E) : (v:ℤ) ∣ A*(z x+z x₀)+B := by
      have h := cancel_integer_factor hq (z x-z x₀) (A*(z x+z x₀)+B) (hprod x (Finset.mem_filter.mp hx).1)
      change ((q/f x:ℕ):ℤ) ∣ _ at h
      simpa only [v,(Finset.mem_filter.mp hx).2] using h
    have hkb : (k:ℤ) ∣ B := by
      convert dvd_sub (hkv.trans (h₂ y hy)) (dvd_mul_of_dvd_left hka (z y+z x₀)) using 1 <;> ring
    have hkc : (k:ℤ) ∣ C := by
      have hqk : (k:ℤ) ∣ (q:ℤ) := by exact_mod_cast hkq
      convert dvd_sub (hqk.trans (hval x₀ hx₀)) (dvd_add (dvd_mul_of_dvd_left hka ((z x₀)^2))
        (dvd_mul_of_dvd_left hkb (z x₀))) using 1 <;> ring
    have hkt := ht k hkq hka hkb hkc
    apply (quadratic_layer_size hup hvp huv A B (z x₀) E h₁ h₂).trans
    apply hF
    calc
      (k*u.gcd w)^2 = (k*k)*(u.gcd w*u.gcd w) := by ring
      _ ∣ (k*k)*(u*w) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
      _ = q*k := by rw [← huv,← hkw]; ring
      _ ∣ q*t := Nat.mul_dvd_mul_left _ hkt
  calc
    S.card = ∑ u ∈ q.divisors, (S.filter fun x => f x=u).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _u ∈ q.divisors, F := Finset.sum_le_sum layer
    _ = _ := by simp

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

def isRingScalar {R : Type*} [CommRing R] (g : SL(2,R)) : Prop :=
  ∃ a : R, g.val=a • (1 : Matrix (Fin 2) (Fin 2) R)

def scalarAtDivisor {q k : ℕ} (hk : k ∣ q) (g : SL(2,ZMod q)) : Prop :=
  isRingScalar (SpecialLinearGroup.map (ZMod.castHom hk (ZMod k)) g)

theorem ring_scalar_iff_entries {R : Type*} [CommRing R] (g : SL(2,R)) :
    isRingScalar g ↔ g.val 1 0=0 ∧ g.val 1 1-g.val 0 0=0 ∧ g.val 0 1=0 := by
  constructor
  · rintro ⟨a,ha⟩
    simp [ha]
  · rintro ⟨h10,hd,h01⟩
    refine ⟨g.val 0 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10,h01,sub_eq_zero.mp hd]

theorem conjugate_ring_scalar {R : Type*} [CommRing R] (h g : SL(2,R)) (hg : isRingScalar g) :
    isRingScalar (h*g*h⁻¹) := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨a,?_⟩
  have hhi : h.val*(h⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel h)
  change h.val*g.val*(h⁻¹).val = a • 1
  rw [ha,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hhi]

theorem conjugate_scalar_at_divisor {q k : ℕ} (hk : k ∣ q) (h g : SL(2,ZMod q)) :
    scalarAtDivisor hk (h*g*h⁻¹) ↔ scalarAtDivisor hk g := by
  let π : SL(2,ZMod q) →* SL(2,ZMod k) := SpecialLinearGroup.map (ZMod.castHom hk (ZMod k))
  change isRingScalar (π (h*g*h⁻¹)) ↔ isRingScalar (π g)
  rw [map_mul,map_mul,map_inv]
  constructor
  · intro hc
    have hh := conjugate_ring_scalar (π h)⁻¹ _ hc
    simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel,one_mul,mul_one] using hh
  · exact conjugate_ring_scalar (π h) (π g)

def liftEntry {q : ℕ} (g : SL(2,ZMod q)) (i j : Fin 2) : ℤ := (g.val i j).val

theorem lift_entry_reduction {q k : ℕ} [NeZero q] (hk : k ∣ q) (g : SL(2,ZMod q)) (i j : Fin 2) :
    (liftEntry g i j : ZMod k) = (SpecialLinearGroup.map (ZMod.castHom hk (ZMod k)) g).val i j := by
  simp only [liftEntry,Int.cast_natCast]
  change (((g.val i j).val:ℕ):ZMod k)=ZMod.castHom hk (ZMod k) (g.val i j)
  rw [← map_natCast (ZMod.castHom hk (ZMod k)),ZMod.natCast_zmod_val]

theorem lift_entry_self {q : ℕ} [NeZero q] (g : SL(2,ZMod q)) (i j : Fin 2) :
    (liftEntry g i j : ZMod q)=g.val i j := by simp [liftEntry]

def scalarModulus {q : ℕ} (g : SL(2,ZMod q)) : ℕ :=
  q.gcd ((liftEntry g 1 0).natAbs.gcd
    ((liftEntry g 1 1-liftEntry g 0 0).natAbs.gcd (liftEntry g 0 1).natAbs))

theorem scalar_divisibility {q k : ℕ} [NeZero q] (hk : k ∣ q) (g : SL(2,ZMod q)) :
    scalarAtDivisor hk g ↔ k ∣ scalarModulus g := by
  change isRingScalar (SpecialLinearGroup.map _ g) ↔ _
  rw [ring_scalar_iff_entries]
  simp only [← lift_entry_reduction hk g, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    scalarModulus, Nat.dvd_gcd_iff, hk, true_and,Int.natCast_dvd]

theorem scalar_modulus_dvd {q : ℕ} (g : SL(2,ZMod q)) : scalarModulus g ∣ q := Nat.gcd_dvd_left ..

theorem scalar_modulus_realized {q : ℕ} [NeZero q] (g : SL(2,ZMod q)) :
    scalarAtDivisor (scalar_modulus_dvd g) g := (scalar_divisibility _ g).mpr dvd_rfl

theorem conjugate_scalar_modulus {q : ℕ} [NeZero q] (h g : SL(2,ZMod q)) :
    scalarModulus (h*g*h⁻¹)=scalarModulus g := by
  apply Nat.dvd_antisymm
  · let hd := scalar_modulus_dvd (h*g*h⁻¹)
    exact (scalar_divisibility hd g).mp ((conjugate_scalar_at_divisor hd h g).mp (scalar_modulus_realized _))
  · let hd := scalar_modulus_dvd g
    exact (scalar_divisibility hd _).mp ((conjugate_scalar_at_divisor hd h g).mpr (scalar_modulus_realized _))

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem affine_fixed_polynomial {R : Type*} [CommRing R] (g : SL(2,R)) (z : R)
    (hz : g • affineRingPoint z = affineRingPoint z) :
    g.val 1 0*z^2+(g.val 1 1-g.val 0 0)*z-g.val 0 1=0 := by
  change (QuotientGroup.mk (g*ringStep z) : RingLine R) = QuotientGroup.mk (ringStep z) at hz
  have h := (ring_line_eq _ _).mp hz
  change -((g.val*!![z,-1;1,0]) 1 0)*z+((g.val*!![z,-1;1,0]) 0 0)*1=0 at h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at h
  linear_combination -h

theorem affine_fixed_bound {q F : ℕ} [NeZero q] (g : SL(2,ZMod q))
    (hF : ∀ m : ℕ, m^2 ∣ q*scalarModulus g → m≤F) :
    (Finset.univ.filter (fun z : ZMod q => g • affineRingPoint z = affineRingPoint z)).card ≤ q.divisors.card*F := by
  refine quadratic_root_bound_by_content (t := scalarModulus g)
    (liftEntry g 1 0) (liftEntry g 1 1-liftEntry g 0 0) (-(liftEntry g 0 1)) ?_ hF _ ?_
  · intro k hk hA hB hC
    simp only [scalarModulus,Nat.dvd_gcd_iff]
    exact ⟨hk,Int.natCast_dvd.mp hA,Int.natCast_dvd.mp hB,Int.natCast_dvd.mp (dvd_neg.mp hC)⟩
  · intro z hz
    simpa only [quadraticValue,Int.cast_sub,Int.cast_neg,lift_entry_self,← sub_eq_add_neg] using
      affine_fixed_polynomial g z (Finset.mem_filter.mp hz).2

noncomputable def fixedRingLines {q : ℕ} [Fintype (RingLine (ZMod q))] (g : SL(2,ZMod q)) :=
  Finset.univ.filter (fun x : RingLine (ZMod q) => g • x=x)

theorem projective_fixed_count {q F : ℕ} [NeZero q] [Fintype (RingLine (ZMod q))] (g : SL(2,ZMod q))
    (hF : ∀ m : ℕ, m^2 ∣ q*scalarModulus g → m≤F) :
    (fixedRingLines g).card ≤ q.divisors.card^2*F := by
  classical
  let D (h : ℕ) := lowerTranslation (h:ZMod q)
  let E (h : ℕ) := Finset.univ.filter (fun z : ZMod q =>
    (D h*g*(D h)⁻¹) • affineRingPoint z = affineRingPoint z)
  let t (h : ℕ) := (E h).image (fun z => (D h)⁻¹ • affineRingPoint z)
  have hcov : fixedRingLines g ⊆ q.divisors.biUnion t := by
    intro x hx
    have hg : g • x=x := (Finset.mem_filter.mp hx).2
    obtain ⟨h,hh,z,hz⟩ := cover_by_residue_charts x
    change D h • x=affineRingPoint z at hz
    have hfix : (D h*g*(D h)⁻¹) • affineRingPoint z = affineRingPoint z := by rw [← hz,mul_smul,inv_smul_smul,mul_smul,hg]
    exact Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfix⟩,
      by rw [← hz,inv_smul_smul]⟩⟩
  have hb (h : ℕ) : (t h).card ≤ q.divisors.card*F := by
    apply Finset.card_image_le.trans
    apply affine_fixed_bound
    simpa only [conjugate_scalar_modulus] using hF
  calc
    _ ≤ (q.divisors.biUnion t).card := Finset.card_le_card hcov
    _ ≤ ∑ h ∈ q.divisors,(t h).card := Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ q.divisors,q.divisors.card*F := Finset.sum_le_sum fun h _ => hb h
    _ = _ := by simp [pow_two,mul_assoc]

end BlomerPascadiResearch

end
