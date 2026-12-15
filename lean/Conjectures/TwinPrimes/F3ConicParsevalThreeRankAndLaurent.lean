import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Polynomial coordinates, determinant and Frobenius identities. Repeated formal differentiation separates the three residue classes.
namespace TwRank15
open Polynomial Finset
noncomputable section

abbrev K := ZMod 3
abbrev R := Polynomial K

def poly (n : ℕ) (c : Fin n → K) : R := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
def mono (n : ℕ) (c : Fin n → K) : R := X ^ n + poly n c
def box (n : ℕ) : Finset R := univ.image (poly n)
def mons (n : ℕ) : Finset R := univ.image (mono n)

theorem three : (3 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 3)

theorem two : (2 : R) ≠ 0 := by
  intro h
  have he : (1 : R) = 0 := by linear_combination three - h
  exact one_ne_zero he

theorem dcube (u : R) : derivative (u ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K 3, map_zero, zero_mul, zero_mul]

theorem cube_inj : Function.Injective (fun u : R => u ^ 3) :=
  frobenius_inj R 3

theorem cube_sub (u v : R) : (u - v) ^ 3 = u ^ 3 - v ^ 3 :=
  sub_pow_char u v

theorem poly_ofFn (n : ℕ) (c : Fin n → K) : poly n c = ofFn n c := by
  simp only [poly, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

theorem poly_inj (n : ℕ) : Function.Injective (poly n) := by
  intro c d h
  rw [poly_ofFn, poly_ofFn] at h
  exact injective_ofFn n h

theorem mono_inj (n : ℕ) : Function.Injective (mono n) :=
  fun _ _ h => poly_inj n (add_left_cancel h)

theorem card_vec (n : ℕ) : Fintype.card (Fin n → K) = 3 ^ n := by
  simp [K, ZMod.card]

theorem card_box (n : ℕ) : (box n).card = 3 ^ n := by
  rw [box, card_image_of_injective _ (poly_inj n), card_univ, card_vec]

theorem card_mons (n : ℕ) : (mons n).card = 3 ^ n := by
  rw [mons, card_image_of_injective _ (mono_inj n), card_univ, card_vec]

theorem deg_poly {n : ℕ} (c : Fin n → K) : (poly n c).degree < n := by
  rw [poly_ofFn]
  exact ofFn_degree_lt _

theorem mem_box {n : ℕ} {u : R} : u ∈ box n ↔ u.degree < n := by
  rw [box, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact deg_poly c
  · intro h
    refine ⟨toFn n u, mem_univ _, ?_⟩
    rw [poly_ofFn]
    by_cases hu : u = 0
    · simp [hu]
    exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hu).mpr h)

theorem deg_box {n : ℕ} {u : R} (hn : 0 < n) (h : u ∈ box n) : u.natDegree < n := by
  by_cases hu : u = 0
  · simpa [hu] using hn
  exact (natDegree_lt_iff_degree_lt hu).mpr (mem_box.mp h)

theorem box_of_deg {n : ℕ} {u : R} (h : u.natDegree < n) : u ∈ box n := by
  apply mem_box.mpr
  by_cases hu : u = 0
  · simp [hu]
  exact (natDegree_lt_iff_degree_lt hu).mp h

theorem box_add {n : ℕ} {u v : R} (hu : u ∈ box n) (hv : v ∈ box n) :
    u + v ∈ box n :=
  mem_box.mpr <| (degree_add_le _ _).trans_lt (max_lt (mem_box.mp hu) (mem_box.mp hv))

theorem box_sub {n : ℕ} {u v : R} (hu : u ∈ box n) (hv : v ∈ box n) :
    u - v ∈ box n :=
  mem_box.mpr <| (degree_sub_le _ _).trans_lt (max_lt (mem_box.mp hu) (mem_box.mp hv))

theorem box_mono {a b : ℕ} (h : a ≤ b) : box a ⊆ box b := by
  intro u hu
  exact mem_box.mpr ((mem_box.mp hu).trans_le (by exact_mod_cast h))

theorem monic_mono {n : ℕ} (c : Fin n → K) : (mono n c).Monic :=
  monic_X_pow_add (deg_poly c)

theorem deg_mono {n : ℕ} (c : Fin n → K) : (mono n c).natDegree = n := by
  have hd : (poly n c).degree < (X ^ n : R).degree := by
    rw [degree_X_pow]
    exact deg_poly c
  exact (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hd)).trans
    (natDegree_X_pow n)

theorem mem_mons {n : ℕ} {u : R} : u ∈ mons n ↔ u.Monic ∧ u.natDegree = n := by
  rw [mons, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact ⟨monic_mono c, deg_mono c⟩
  · rintro ⟨hm, rfl⟩
    have hv : u - X ^ u.natDegree ∈ box u.natDegree := by
      apply mem_box.mpr
      rw [← degree_eq_natDegree hm.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hm.ne_zero]) hm.ne_zero
        (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
    obtain ⟨c, _, hc⟩ := mem_image.mp hv
    refine ⟨c, mem_univ _, ?_⟩
    rw [mono, hc, add_sub_cancel]

theorem mons_add {n : ℕ} {u v : R} (hu : u ∈ mons n) (hv : v ∈ box n) :
    u + v ∈ mons n := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hu
  have h : poly n c + v ∈ box n := box_add (mem_box.mpr (deg_poly c)) hv
  obtain ⟨d, _, hd⟩ := mem_image.mp h
  exact mem_image.mpr ⟨d, mem_univ d, by rw [mono, hd, mono, add_assoc]⟩

theorem det_zero_aux (a b c : R) (h : X ^ 2 * a ^ 3 + X * b ^ 3 + c ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd := congrArg derivative h
  simp only [map_add, derivative_mul, derivative_X_pow, derivative_X, dcube, map_zero,
    mul_zero, add_zero, one_mul] at hd
  norm_num [C_ofNat] at hd
  have hd' := congrArg derivative hd
  simp only [map_add, derivative_mul, derivative_X, derivative_ofNat, dcube, map_zero,
    mul_zero, zero_mul, zero_add, add_zero, mul_one] at hd'
  have ha := pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp ((mul_eq_zero.mp hd').resolve_left two)
  subst a
  simp at hd
  subst b
  simp at h
  exact ⟨rfl, rfl, h⟩

theorem rank_det (w₀ w₁ w₂ u₀ u₁ u₂ : R) :
    let S : R := X;
    let M : Matrix (Fin 3) (Fin 3) R :=
      ![![w₀, w₁, w₂], ![w₁, w₂, S * w₀], ![w₂, S * w₀, S * w₁]];
    (Matrix.det M = -(S ^ 2 * w₀ ^ 3 + S * w₁ ^ 3 + w₂ ^ 3)) ∧
    (Matrix.det M = 0 ↔ w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0) ∧
    (let tau : R := u₀.comp (X ^ 3) + X * u₁.comp (X ^ 3) + X ^ 2 * u₂.comp (X ^ 3);
     let A₀ : R := u₀ ^ 2 + 2 * S * u₁ * u₂;
     let A₁ : R := 2 * u₀ * u₁ + S * u₂ ^ 2;
     let A₂ : R := u₁ ^ 2 + 2 * u₀ * u₂;
     tau ^ 2 = A₀.comp (X ^ 3) + X * A₁.comp (X ^ 3) + X ^ 2 * A₂.comp (X ^ 3)) := by
  dsimp only
  have hd : Matrix.det ![![w₀,w₁,w₂], ![w₁,w₂,X*w₀], ![w₂,X*w₀,X*w₁]] =
      -(X ^ 2 * w₀ ^ 3 + X * w₁ ^ 3 + w₂ ^ 3) := by
    refine Eq.trans (Matrix.det_fin_three (R := R) ![![w₀,w₁,w₂], ![w₁,w₂,X*w₀], ![w₂,X*w₀,X*w₁]]) ?_
    change w₀*w₂*(X*w₁) - w₀*(X*w₀)*(X*w₀) - w₁*w₁*(X*w₁) +
      w₁*(X*w₀)*w₂ + w₂*w₁*(X*w₀) - w₂*w₂*w₂ = _
    linear_combination X * w₀ * w₁ * w₂ * three
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, neg_eq_zero]
    refine ⟨det_zero_aux _ _ _, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    simp
  · simp only [add_comp, pow_comp, mul_comp, X_comp, ofNat_comp]
    ring

end
end TwRank15

-- For the local bound slide the conic along a direction with unit quadratic term. A prime-power root pair gives two possible congruence classes; there cannot be three distinct roots in a short box.
namespace TwRank15
open Polynomial Finset
noncomputable section

theorem split_pow_aux {p : R} (hp : Prime p) (l k : ℕ) {a b : R}
    (h : p ^ (l + k) ∣ a * b) : p ^ (k + 1) ∣ a ∨ p ^ l ∣ b := by
  induction k generalizing a with
  | zero =>
    by_cases hpa : p ∣ a
    · exact Or.inl (by simpa)
    exact Or.inr (hp.pow_dvd_of_dvd_mul_left l hpa (by simpa using h))
  | succ k ih =>
    by_cases hpa : p ∣ a
    · obtain ⟨a, rfl⟩ := hpa
      rw [← Nat.add_assoc, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      rcases ih h with h'|h'
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left p h')
      exact Or.inr h'
    exact Or.inr (hp.pow_dvd_of_dvd_mul_left l hpa
      ((pow_dvd_pow p (Nat.le_add_right _ _)).trans h))

theorem split_pow {p a b : R} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (h : p ^ e ∣ a * b) : p ^ ((e+1)/2) ∣ a ∨ p ^ ((e+1)/2) ∣ b := by
  let l := (e + 1) / 2
  have ht := split_pow_aux hp l (l - 1) ((pow_dvd_pow p
    (show l + (l-1) ≤ e from by dsimp [l]; omega)).trans h)
  rw [Nat.sub_add_cancel (by dsimp [l]; omega : 1 ≤ l)] at ht
  exact ht

theorem nondiv_box {p x y : R} {k : ℕ} (hx : x ∈ box (k * p.natDegree))
    (hy : y ∈ box (k * p.natDegree)) (hxy : x ≠ y) : ¬p ^ k ∣ x - y := by
  intro hd
  have he := natDegree_le_of_dvd hd (sub_ne_zero.mpr hxy)
  rw [natDegree_pow] at he
  exact (not_lt.mpr he)
    ((natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hxy)).mpr (mem_box.mp (box_sub hx hy)))

theorem quad_separate {p A B D x y : R} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (hx : x ∈ box (((e+1)/2) * p.natDegree))
    (hy : y ∈ box (((e+1)/2) * p.natDegree))
    (hxy : x ≠ y) (hxq : p ^ e ∣ A*x^2+B*x+D) (hyq : p ^ e ∣ A*y^2+B*y+D) :
    p ^ ((e+1)/2) ∣ A*(x+y)+B := by
  have hd : p ^ e ∣ (x-y)*(A*(x+y)+B) := by
    rw [show (x-y)*(A*(x+y)+B) = A*x^2+B*x+D - (A*y^2+B*y+D) by ring]
    exact dvd_sub hxq hyq
  exact (split_pow hp he hd).resolve_left (nondiv_box hx hy hxy)

theorem quad_three {p A B D x y z : R} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (ha : ¬p ∣ A)
    (hx : x ∈ box (((e+1)/2) * p.natDegree))
    (hy : y ∈ box (((e+1)/2) * p.natDegree))
    (hz : z ∈ box (((e+1)/2) * p.natDegree))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxq : p ^ e ∣ A*x^2+B*x+D) (hyq : p ^ e ∣ A*y^2+B*y+D)
    (hzq : p ^ e ∣ A*z^2+B*z+D) : False := by
  have hd := dvd_sub (quad_separate hp he hx hy hxy hxq hyq)
    (quad_separate hp he hx hz hxz hxq hzq)
  rw [show A*(x+y)+B - (A*(x+z)+B) = A*(y-z) by ring] at hd
  exact nondiv_box hy hz hyz (hp.pow_dvd_of_dvd_mul_left _ ha hd)

abbrev T := R × R × R

def Q (P : T) (u : T) : R :=
  P.1 * (u.1 ^ 2 + 2 * X * u.2.1 * u.2.2) +
  P.2.1 * (2 * u.1 * u.2.1 + X * u.2.2 ^ 2) +
  P.2.2 * (u.2.1 ^ 2 + 2 * u.1 * u.2.2)

theorem dir_exists {p : R} {P : T} (hp : Prime p)
    (h : ¬p ∣ P.1 ∨ ¬p ∣ P.2.1 ∨ ¬p ∣ P.2.2) :
    ∃ a b : R, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ ¬p ∣ Q P (a, b, 0) := by
  by_cases h1 : p ∣ P.1
  · by_cases h2 : p ∣ P.2.2
    · have hn : ¬p ∣ P.2.1 := (h.resolve_left (not_not.mpr h1)).resolve_right
        (not_not.mpr h2)
      refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
      intro hd
      have hd' : p ∣ 2 * P.2.1 := by
        rw [show 2 * P.2.1 = Q P (1,1,0) - P.1 - P.2.2 by dsimp [Q]; ring]
        exact dvd_sub (dvd_sub hd h1) h2
      have ht := (hp.dvd_or_dvd hd').resolve_right hn
      have hunit : p ∣ (1 : R) := by
        rw [show (1 : R) = -2 by linear_combination three]
        exact dvd_neg.mpr ht
      exact hp.not_isUnit (isUnit_of_dvd_one hunit)
    exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa [Q]⟩
  exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa [Q]⟩

def shift (a b : R) (s : T × R) : T :=
  (s.1.1 + a*s.2, s.1.2.1 + b*s.2, s.1.2.2)

def B (P v : T) (a b : R) : R :=
  -2 * (P.1 * (v.1*a + X*b*v.2.2) + P.2.1 * (v.1*b + v.2.1*a) +
      P.2.2 * (v.2.1*b + a*v.2.2))

set_option maxHeartbeats 800000 in
theorem Q_shift (P : T) (a b : R) (s : T × R) {v : T} (hs : shift a b s = v) :
    Q P s.1 = Q P (a,b,0) * s.2^2 + B P v a b * s.2 + Q P v := by
  subst v
  dsimp [Q, shift, B]
  ring

theorem shift_inj {a b : R} {s t : T × R} (h : shift a b s = shift a b t)
    (hne : s ≠ t) : s.2 ≠ t.2 := by
  intro hst
  simp only [shift, hst, Prod.mk.injEq, add_left_inj] at h
  exact hne (Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) hst)

def cubeBox (d : ℕ) : Finset T := box d ×ˢ box d ×ˢ box d

theorem card_cubeBox (d : ℕ) : (cubeBox d).card = 3 ^ (3*d) := by
  rw [cubeBox, card_product, card_product, card_box, ← pow_add, ← pow_add]
  congr 1
  omega

theorem shift_mem {a b : R} {s : T × R} {d k : ℕ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hk : k ≤ d)
    (hs : s.1 ∈ cubeBox d) (hx : s.2 ∈ box k) :
    shift a b s ∈ cubeBox d := by
  have h1 := box_mono hk hx
  simp only [cubeBox, mem_product, shift] at hs ⊢
  refine ⟨?_, ?_, hs.2.2⟩
  · rcases ha with rfl|rfl
    · simpa using hs.1
    simpa using box_add hs.1 h1
  · rcases hb with rfl|rfl
    · simpa using hs.2.1
    simpa using box_add hs.2.1 h1

set_option maxHeartbeats 600000 in
theorem conic_count {p : R} {P : T} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (hP : ¬p ∣ P.1 ∨ ¬p ∣ P.2.1 ∨ ¬p ∣ P.2.2) :
    let d := e * p.natDegree
    let k := ((e+1)/2) * p.natDegree
    (@Finset.filter T (fun u => p ^ e ∣ Q P u) (Classical.decPred _) (cubeBox d)).card ≤ 2 * 3 ^ (3*d-k) := by
  classical
  intro d k
  obtain ⟨a, b, ha, hb, hab⟩ := dir_exists hp hP
  have hk : k ≤ d := Nat.mul_le_mul_right _ (show (e+1)/2 ≤ e by omega)
  let S := (cubeBox d).filter (fun u => p ^ e ∣ Q P u)
  have maps : ∀ s ∈ S ×ˢ box k, shift a b s ∈ cubeBox d := by
    intro s hs
    obtain ⟨hu, hx⟩ := mem_product.mp hs
    exact shift_mem ha hb hk (mem_filter.mp hu).1 hx
  have hbd : (S ×ˢ box k).card ≤ (cubeBox d).card * 2 := by
    by_contra! hi
    obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps hi
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hv
    simp only [S, mem_filter, mem_product] at hx hy hz
    have h1 := hx.1.1.2
    have h2 := hy.1.1.2
    have h3 := hz.1.1.2
    rw [Q_shift P a b x hx.2] at h1
    rw [Q_shift P a b y hy.2] at h2
    rw [Q_shift P a b z hz.2] at h3
    exact quad_three hp he hab hx.1.2 hy.1.2 hz.1.2
      (shift_inj (hx.2.trans hy.2.symm) hxy)
      (shift_inj (hx.2.trans hz.2.symm) hxz)
      (shift_inj (hy.2.trans hz.2.symm) hyz) h1 h2 h3
  rw [card_product, card_box, card_cubeBox] at hbd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 ^ k by positivity)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : k ≤ 3*d), mul_comm 2]
  exact hbd

theorem conic_final (p P₀ P₁ P₂ : R) (e : ℕ)
    (_hm : p.Monic) (hp : Irreducible p) (he : 1 ≤ e)
    (hP : ¬p ∣ P₀ ∨ ¬p ∣ P₁ ∨ ¬p ∣ P₂) :
    let d := e * p.natDegree
    let k := ((e+1)/2) * p.natDegree
    (@Finset.filter ((Fin d → K) × (Fin d → K) × (Fin d → K))
      (fun u => p ^ e ∣ Q (P₀,P₁,P₂) (poly d u.1, poly d u.2.1, poly d u.2.2))
      (Classical.decPred _) univ).card ≤ 2 * 3 ^ (3*d-k) := by
  classical
  intro d k
  refine le_trans ?_ (conic_count (P := (P₀,P₁,P₂)) hp.prime he hP)
  apply card_le_card_of_injOn
    (fun u => (poly d u.1, poly d u.2.1, poly d u.2.2))
  · intro u hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_box.mpr (deg_poly _),
      mem_product.mpr ⟨mem_box.mpr (deg_poly _), mem_box.mpr (deg_poly _)⟩⟩,
      (mem_filter.mp hu).2⟩
  · intro u _ v _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (poly_inj _ h.1) (Prod.ext (poly_inj _ h.2.1) (poly_inj _ h.2.2))

end
end TwRank15

-- The squarefree denominator costs at most a factor of two, by a union bound over nonconstant monic square divisors.
namespace TwRank15
open Polynomial Finset
noncomputable section

theorem norm_dvd (u : R) (hu : u ≠ 0) : u * C u.leadingCoeff⁻¹ ∣ u :=
  (dvd_mul_leadingCoeff_inv hu).mp (dvd_refl _)

def star (c : ℕ) : R :=
  (range (c+1)).lcm (fun d => (univ : Finset (Fin d → K)).lcm
    (fun v => (mono d v)^3))

theorem cube_dvd_star {c : ℕ} {u : R} (h : u.natDegree ≤ c) (hu : u ≠ 0) :
    u ^ 3 ∣ star c := by
  let d := u.natDegree
  have hm : u * C u.leadingCoeff⁻¹ ∈ mons d :=
    mem_mons.mpr ⟨monic_mul_leadingCoeff_inv hu, natDegree_mul_leadingCoeff_self_inv _⟩
  obtain ⟨v, hv, he⟩ := mem_image.mp hm
  have hd : u ^ 3 ∣ mono d v ^ 3 := by
    rw [he]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  apply hd.trans
  apply dvd_trans (dvd_lcm (f := fun x => mono d x ^ 3) hv)
  exact dvd_lcm (f := fun n => (univ : Finset (Fin n → K)).lcm
    (fun x => mono n x ^ 3)) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem sq_decomp {r : ℕ} {u : R} (hu : u ∈ mons r) (hs : ¬Squarefree u) :
    ∃ i ∈ range (r/2), ∃ v ∈ mons (i+1), ∃ w ∈ mons (r-2*(i+1)), v ^ 2 * w = u := by
  obtain ⟨hm, hd⟩ := mem_mons.mp hu
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨p, hdv, hp⟩ := hs
  have hp0 : p ≠ 0 := by
    intro he
    simp [he, hm.ne_zero] at hdv
  have hpos : 0 < p.natDegree := by
    by_contra! hn
    exact hp (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hp0, Nat.eq_zero_of_le_zero hn, Nat.cast_zero]))
  let q := p * C p.leadingCoeff⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp0
  have hqdeg : q.natDegree = p.natDegree := natDegree_mul_leadingCoeff_self_inv _
  have hqdiv : q ^ 2 ∣ u :=
    (pow_dvd_pow_of_dvd (norm_dvd p hp0) 2).trans (by simpa only [pow_two] using hdv)
  obtain ⟨w, hw⟩ := hqdiv
  have hwmon : w.Monic := (hq.pow 2).of_mul_monic_left (show (q^2 * w).Monic by rwa [← hw])
  rw [hw, (hq.pow 2).natDegree_mul hwmon, hq.natDegree_pow, hqdeg] at hd
  exact ⟨p.natDegree-1, mem_range.mpr (by omega), q, mem_mons.mpr ⟨hq, by omega⟩,
    w, mem_mons.mpr ⟨hwmon, by omega⟩, hw.symm⟩

theorem sq_sum (n a : ℕ) (ha : a ≤ n) :
    2 * (∑ i ∈ range a, (3:ℕ) ^ (n-(i+1))) + 3 ^ (n-a) = 3 ^ n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have ht := ih (by omega)
    rw [show n-a = n-(a+1)+1 by omega, pow_succ] at ht
    omega

def good (r : ℕ) : Finset R :=
  @Finset.filter R Squarefree (Classical.decPred _) (mons r)

theorem good_card (r : ℕ) : 3 ^ r ≤ 2 * (good r).card := by
  classical
  let bad := (mons r).filter (fun u => ¬Squarefree u)
  let D := fun i => (mons (i+1) ×ˢ mons (r-2*(i+1))).image
    (fun p => p.1 ^ 2 * p.2)
  have hinc : bad ⊆ (range (r/2)).biUnion D := by
    intro u hu
    obtain ⟨hm, hs⟩ := mem_filter.mp hu
    obtain ⟨i, hi, v, hv, w, hw, h⟩ := sq_decomp hm hs
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr
      ⟨(v,w), mem_product.mpr ⟨hv,hw⟩, h⟩⟩
  have hbound : bad.card ≤ ∑ i ∈ range (r/2), (3:ℕ) ^ (r-(i+1)) := by
    apply (card_le_card hinc).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hi
    apply card_image_le.trans
    rw [card_product, card_mons, card_mons, ← pow_add]
    rw [show i+1+(r-2*(i+1)) = r-(i+1) by have := mem_range.mp hi; omega]
  have ht : (good r).card + bad.card = 3 ^ r := by
    rw [← card_mons r]
    exact card_filter_add_card_filter_not Squarefree
  have ht' := sq_sum r (r/2) (by omega)
  have H : 2 * bad.card ≤ 3 ^ r :=
    (Nat.mul_le_mul_left 2 hbound).trans ((Nat.le_add_right _ _).trans ht'.le)
  omega

def omegaSet (r : ℕ) : Finset (Fin r → K) :=
  @Finset.filter (Fin r → K) (fun c => Squarefree (mono r c)) (Classical.decPred _) univ

theorem omega_card (r : ℕ) : 3 ^ r ≤ 2 * (omegaSet r).card := by
  classical
  apply (good_card r).trans
  apply Nat.mul_le_mul_left
  have hinc : good r ⊆ (omegaSet r).image (mono r) := by
    intro u hu
    obtain ⟨hm,hs⟩ := mem_filter.mp hu
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨c, mem_filter.mpr ⟨hc,hs⟩, rfl⟩
  exact (card_le_card hinc).trans card_image_le

end
end TwRank15

-- An antiderivative is X U + X^2 U′. The squarefree modulus has bijective Frobenius, so we can correct the antiderivative by a cube.
namespace TwRank15
open Polynomial Finset
noncomputable section

theorem cube_mod {r : ℕ} {π : R} (hπ : π ∈ mons r) (hs : Squarefree π) (w : R) :
    ∃ t ∈ box r, π ∣ w - t^3 := by
  obtain ⟨hm, hd⟩ := mem_mons.mp hπ
  have hlow (u : R) : u %ₘ π ∈ box r := by
    rw [mem_box, ←hd, ← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm
  let f : R → R := fun t => t^3 %ₘ π
  have hi : Set.InjOn f (box r) := by
    intro x hx y hy he
    have hdv : π ∣ (x-y)^3 := by
      rw [cube_sub, ← modByMonic_eq_zero_iff_dvd hm, sub_modByMonic]
      exact sub_eq_zero.mpr he
    have hdiv := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hdv
    by_contra hne
    have hle := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hne)
    rw [hd] at hle
    exact (not_lt.mpr hle)
      ((natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr (mem_box.mp (box_sub hx hy)))
  have heq : (box r).image f = box r := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun x _ => hlow (x^3))
    exact (card_image_iff.mpr hi).symm.le
  have hw : w %ₘ π ∈ (box r).image f := heq.symm ▸ hlow w
  obtain ⟨t,ht,hwt⟩ := mem_image.mp hw
  refine ⟨t,ht,?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hm, sub_modByMonic]
  exact sub_eq_zero.mpr hwt.symm

def primitive (U : R) : R := X * U + X^2 * derivative U

theorem dd_zero {U : R} (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) :
    derivative (derivative U) = 0 := by
  ext i
  rw [coeff_derivative, coeff_derivative, coeff_zero, ← Nat.cast_succ, ← Nat.cast_succ]
  rcases (show (i+1+1) % 3 = 2 ∨ 3 ∣ i+1+1 ∨ 3 ∣ i+1 by omega) with ht|ht|ht
  · rw [hU _ ht, zero_mul, zero_mul]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr ht, mul_zero, zero_mul]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr ht, mul_zero]

theorem primitive_eq {U : R} (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) :
    derivative (primitive U) = U := by
  rw [primitive, map_add, derivative_mul, derivative_mul, derivative_X, derivative_X_sq,
    C_ofNat, dd_zero hU]
  linear_combination X * derivative U * three

theorem primitive_deg (U : R) : (primitive U).natDegree ≤ U.natDegree + 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := natDegree_derivative_le U
    omega

theorem primitive_dvd {d U : R} (hd : d^3 ∣ U) : d^3 ∣ primitive U := by
  obtain ⟨w,rfl⟩ := hd
  refine ⟨primitive w, ?_⟩
  rw [primitive, primitive, derivative_mul, dcube]
  ring

theorem derivative_lift {n r c : ℕ} {π d U : R}
    (hπ : π ∈ mons r) (hs : Squarefree π) (hc : 1 ≤ c) (hr : 10*c ≤ r)
    (hn : 100*r ≤ n) (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) (hUn : U ≠ 0)
    (hd : d^3 ∣ U) (hdeg : U.natDegree + 60*c ≤ n+r-1) :
    ∃ g : R, g.natDegree + 30*c ≤ n ∧ derivative (π * (d^3 * g)) = U := by
  obtain ⟨w,hw⟩ := primitive_dvd hd
  obtain ⟨t,ht,g,hg⟩ := cube_mod hπ hs w
  have kw : w.natDegree ≤ U.natDegree+2 := by
    apply le_trans _ (primitive_deg U)
    apply natDegree_le_of_dvd (hw.symm ▸ dvd_mul_left w (d^3))
    intro h
    have he := primitive_eq hU
    rw [h, map_zero] at he
    exact hUn he.symm
  refine ⟨g, ?_, ?_⟩
  · by_cases hgn : g = 0
    · rw [hgn, natDegree_zero]
      omega
    have ht' := deg_box (by omega : 0 < r) ht
    have hh := natDegree_sub_le w (t^3)
    obtain ⟨hmon, hdp⟩ := mem_mons.mp hπ
    rw [hg, natDegree_mul hmon.ne_zero hgn, hdp, natDegree_pow] at hh
    omega
  · have he : π * (d^3 * g) = primitive U - (d*t)^3 := by
      rw [hw, mul_pow, mul_left_comm, ← hg]
      ring
    rw [he, map_sub, dcube, sub_zero, primitive_eq hU]

end
end TwRank15

-- A density bound via two pigeonhole arguments. Short increments of the shape X^b y^3 give a four-point configuration; the larger increment pays for selecting the smaller one.
namespace TwRank15
open Polynomial Finset
noncomputable section

def inc (b : ℕ) (u : R) : R := X ^ b * u ^ 3

theorem inc_mem {b h r : ℕ} {u : R} (hu : u ∈ box (h+1)) (hb : b + 3*h < r) :
    inc b u ∈ box r := by
  apply box_of_deg
  have hd := deg_box (by omega) hu
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X_pow, natDegree_pow]
  omega

theorem increment {r b h : ℕ} {S : Finset R} (hs : S ⊆ mons r)
    (hb : b + 3*h < r) (hn : 3 ^ (r-(h+1)) < S.card) :
    ∃ y ∈ box (h+1), y ≠ 0 ∧ ∃ t ∈ S, t + inc b y ∈ S := by
  let f : R × R → R := fun p => p.1 + inc b p.2
  have hm : Set.MapsTo f (S ×ˢ box (h+1) : Finset (R × R)) (mons r) := by
    intro p hp
    obtain ⟨hs',hu⟩ := mem_product.mp hp
    exact mons_add (hs hs') (inc_mem hu hb)
  have hc : (mons r).card < (S ×ˢ box (h+1)).card := by
    rw [card_mons, card_product, card_box]
    have ht := Nat.mul_lt_mul_of_pos_right hn (show 0 < 3 ^ (h+1) by positivity)
    rw [← pow_add, Nat.sub_add_cancel (by omega : h+1 ≤ r)] at ht
    exact ht
  obtain ⟨p, hp, q, hq, hpq, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  have hnz : p.2 ≠ q.2 := by
    intro h
    dsimp only [f] at he
    rw [h] at he
    exact hpq (Prod.ext (add_right_cancel he) h)
  refine ⟨p.2-q.2, box_sub hp₂ hq₂, sub_ne_zero.mpr hnz, p.1, hp₁, ?_⟩
  have hfix : p.1 + inc b (p.2-q.2) = q.1 := by
    dsimp only [f, inc] at he ⊢
    rw [cube_sub, mul_sub, ← add_sub_assoc, he, add_sub_cancel_right]
  rwa [hfix]

def paired (S : Finset R) (b : ℕ) (y : R) : Finset R :=
  S.filter (fun t => y ≠ 0 ∧ t + inc b y ∈ S)

theorem direction {r b h : ℕ} {S : Finset R} (hs : S ⊆ mons r)
    (hb : b + 6*h + 2 < r) (hn : 2 * 3 ^ (r-h) < S.card) :
    ∃ y ∈ box (h+1), 3 ^ (r-(2*h+1)) < (paired S b y).card := by
  let D := (box (h+1)).biUnion (paired S b)
  have he : (S \ D).card ≤ 3 ^ (r-(h+1)) := by
    by_contra! hbig
    obtain ⟨y,hy,hy0,t,ht,ht'⟩ :=
      increment (h := h) (b := b) (sdiff_subset.trans hs) (by omega) hbig
    have htD : t ∈ D := mem_biUnion.mpr ⟨y, hy,
      mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hy0, (mem_sdiff.mp ht').1⟩⟩
    exact (mem_sdiff.mp ht).2 htD
  by_contra! hsmall
  have hD : D.card ≤ 3 ^ (r-h) := by
    have ht := card_biUnion_le_card_mul (box (h+1)) (paired S b)
      (3 ^ (r-(2*h+1))) hsmall
    rw [card_box, ← pow_add, show h+1+(r-(2*h+1)) = r-h by omega] at ht
    exact ht
  have he' : (S \ D).card ≤ 3 ^ (r-h) :=
    he.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : S.card ≤ (S \ D).card + D.card :=
    (card_le_card (show S ⊆ S \ D ∪ D by
      intro x hx
      by_cases hd : x ∈ D
      · exact mem_union.mpr (Or.inr hd)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, hd⟩)))).trans (card_union_le _ _)
  omega

theorem corners {r b h : ℕ} {S : Finset R} (hs : S ⊆ mons r)
    (hb : b + 6*h + 2 < r) (hn : 2 * 3 ^ (r-h) < S.card) (a : ℕ) (ha : a < 3) :
    ∃ y z t : R, y ≠ 0 ∧ z ≠ 0 ∧ y.natDegree ≤ h ∧ z.natDegree ≤ 2*h ∧
      t ∈ S ∧ t + inc b y ∈ S ∧ t + inc (b+a) z ∈ S ∧
      t + inc (b+a) z + inc b y ∈ S := by
  obtain ⟨y,hy,hlarge⟩ := direction hs hb hn
  have hi : paired S b y ⊆ mons r := (filter_subset _ _).trans hs
  obtain ⟨z,hz,hz0,t,ht,ht'⟩ := increment (h := 2*h) (b := b+a) hi (by omega) hlarge
  obtain ⟨ht,hy0,hty⟩ := mem_filter.mp ht
  obtain ⟨ht',_,htz⟩ := mem_filter.mp ht'
  exact ⟨y,z,t,hy0,hz0, Nat.le_of_lt_succ (deg_box (by omega) hy),
    Nat.le_of_lt_succ (deg_box (by omega) hz), ht, hty, ht', htz⟩

end
end TwRank15

-- Polarize the four corners. Use separate low and high intervals, three residue classes per interval. The product of the six annihilators has degree at most 18h and its cube annihilates all required coefficients.
namespace TwRank15
open Polynomial Finset
noncomputable section

abbrev Lin := R →ₗ[K] K

def survives (φ : Lin) (m : ℕ) (u : R) : Prop :=
  ∀ j : ℕ, j < m → φ (u^2 * X^(3*j)) = 0

def annul (φ : Lin) (m s : ℕ) (d : R) : Prop :=
  ∀ j : ℕ, j < m → φ (d^3 * X^(s+3*j)) = 0

theorem polar {φ : Lin} {m : ℕ} {t y z : R}
    (ht : survives φ m t) (hy : survives φ m (t+y)) (hz : survives φ m (t+z))
    (hw : survives φ m (t+z+y)) {j : ℕ} (hj : j < m) :
    φ (y*z*X^(3*j)) = 0 := by
  have he : y*z*X^(3*j) =
      (t+y)^2 * X^(3*j) + (t+z)^2 * X^(3*j) - t^2 * X^(3*j) -
        (t+z+y)^2 * X^(3*j) := by
    linear_combination y*z*X^(3*j)*three
  rw [he, map_sub, map_sub, map_add, ht j hj, hy j hj, hz j hj, hw j hj]
  simp

theorem make_ann {φ : Lin} {m r h b : ℕ} {S : Finset R}
    (hs : S ⊆ mons r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hb : b + 6*h + 2 < r) (hn : 2 * 3 ^ (r-h) < S.card) (a : ℕ) (ha : a < 3) :
    ∃ d : R, d ≠ 0 ∧ d.natDegree ≤ 3*h ∧ annul φ m (2*b+a) d := by
  obtain ⟨y,z,t,hy,hz,dy,dz,ht,hty,htz,htyz⟩ := corners hs hb hn a ha
  refine ⟨y*z, mul_ne_zero hy hz, natDegree_mul_le.trans (by omega), ?_⟩
  intro j hj
  have he : (y*z)^3 * X^(2*b+a+3*j) = inc b y * inc (b+a) z * X^(3*j) := by
    rw [show 2*b+a+3*j = b+(b+a)+3*j by omega, pow_add, pow_add, pow_add, mul_pow]
    dsimp only [inc]
    ring
  rw [he]
  exact polar (hvalid _ ht) (hvalid _ hty) (hvalid _ htz) (hvalid _ htyz) hj

theorem ann_mul {φ : Lin} {m s j : ℕ} {d : R}
    (hd : annul φ m s d) (w : R) (hj : j+w.natDegree < m) :
    φ ((d*w)^3 * X^(s+3*j)) = 0 := by
  have hw : w^3 = ∑ i ∈ range (w.natDegree + 1), (C (w.coeff i) * X ^ i)^3 := by
    rw [← sum_pow_char, ← w.as_sum_range_C_mul_X_pow]
  rw [mul_pow, hw, mul_sum, sum_mul, map_sum]
  apply sum_eq_zero
  intro i hi
  have ht : j+i < m := by have := mem_range.mp hi; omega
  have he : d^3 * (C (w.coeff i) * X ^ i)^3 * X^(s+3*j) =
      (w.coeff i)^3 • (d^3 * X^(s+3*(j+i))) := by
    rw [smul_eq_C_mul, map_pow, mul_pow, ← pow_mul,
      show s+3*(j+i) = i*3 + (s+3*j) by omega, pow_add]
    ring
  rw [he, map_smul, hd _ ht, smul_zero]

theorem ann_extend {φ : Lin} {m s j : ℕ} {d D : R}
    (hd : annul φ m s d) (hD : D ≠ 0) (hdiv : d ∣ D)
    (hj : j+D.natDegree < m) : φ (D^3 * X^(s+3*j)) = 0 := by
  obtain ⟨w,rfl⟩ := hdiv
  apply ann_mul hd
  have := natDegree_le_of_dvd (dvd_mul_left w d) hD
  omega

theorem make_block {φ : Lin} {m r h b : ℕ} {S : Finset R}
    (hs : S ⊆ mons r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hb : b + 6*h + 2 < r) (hn : 2 * 3 ^ (r-h) < S.card) :
    ∃ d : R, d ≠ 0 ∧ d.natDegree ≤ 9*h ∧
      ∀ D : R, D ≠ 0 → d ∣ D → ∀ k : ℕ,
        2*b ≤ k → k+3*D.natDegree < 2*b+3*m → φ (D^3 * X^k) = 0 := by
  obtain ⟨u,hu,du,au⟩ := make_ann hs hvalid hb hn 0 (by decide)
  obtain ⟨v,hv,dv,av⟩ := make_ann hs hvalid hb hn 1 (by decide)
  obtain ⟨w,hw,dw,aw⟩ := make_ann hs hvalid hb hn 2 (by decide)
  have hd : (u*v*w).natDegree ≤ 9*h := by
    rw [natDegree_mul (mul_ne_zero hu hv) hw, natDegree_mul hu hv]
    omega
  refine ⟨u*v*w, mul_ne_zero (mul_ne_zero hu hv) hw, hd, ?_⟩
  intro D hD hdiv k hk hk'
  let j := (k-2*b)/3
  have hj : j+D.natDegree < m := by unfold j; omega
  have cases : k = 2*b+0+3*j ∨ k = 2*b+1+3*j ∨ k = 2*b+2+3*j := by
    unfold j; omega
  rcases cases with hk0|hk1|hk2
  · rw [hk0]
    exact ann_extend au hD (dvd_trans ((dvd_mul_right u v).mul_right w) hdiv) hj
  · rw [hk1]
    exact ann_extend av hD (dvd_trans ((dvd_mul_left v u).mul_right w) hdiv) hj
  · rw [hk2]
    exact ann_extend aw hD (dvd_trans (dvd_mul_left w (u*v)) hdiv) hj

theorem make_total {φ : Lin} {n m r c h : ℕ} {S : Finset R}
    (hs : S ⊆ mons r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hm : m = (n-2*r+2)/3) (hc : 1 ≤ c) (hr : 10*c ≤ r)
    (hnr : 100*r ≤ n) (hh : h = c / 18)
    (hn : 2 * 3 ^ (r-h) < S.card) :
    ∃ D : R, D ≠ 0 ∧ D.natDegree ≤ c ∧
      ∀ k : ℕ, k + 30*c ≤ n → φ (D^3 * X^k) = 0 := by
  let b := r - (6*h+3)
  have hb : b + 6*h + 2 < r := by unfold b; omega
  obtain ⟨u,hu,du,au⟩ := make_block (b := 0) hs hvalid (by omega) hn
  obtain ⟨v,hv,dv,av⟩ := make_block hs hvalid hb hn
  have hd : (u*v).natDegree ≤ c := by
    rw [natDegree_mul hu hv]
    omega
  refine ⟨u*v, mul_ne_zero hu hv, hd, ?_⟩
  intro k hk
  by_cases hkt : 2*b ≤ k
  · exact av _ (mul_ne_zero hu hv) (dvd_mul_left _ _) k hkt (by unfold b; omega)
  exact au _ (mul_ne_zero hu hv) (dvd_mul_right _ _) k (by omega) (by unfold b at hkt; omega)

theorem total_poly {φ : Lin} {n c : ℕ} {d : R}
    (hd : ∀ k : ℕ, k + 30*c ≤ n → φ (d^3 * X^k) = 0)
    (u : R) (hu : u.natDegree + 30*c ≤ n) : φ (d^3 * u) = 0 := by
  rw [u.as_sum_range_C_mul_X_pow]
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro i hi
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hd i (by have := mem_range.mp hi; omega),
    smul_zero]

end
end TwRank15

-- Transfer the coefficient estimate to the collision ratio with explicit constants.
namespace TwRank15
open Polynomial Finset
noncomputable section

def pull (π : R) (ξ : Lin) : Lin := ξ.comp (derivative.comp (LinearMap.mulLeft K π))

def pool (r m : ℕ) (π : R) (ξ : Lin) : Finset (Fin r → K) :=
  @Finset.filter (Fin r → K) (fun τc => ∀ x : Fin m → K,
    ξ (derivative (π * mono r τc ^ 2 * poly m x ^ 3)) = 0)
    (Classical.decPred _) (omegaSet r)

theorem pool_survive {r m : ℕ} {π : R} {ξ : Lin} {t : R}
    (ht : t ∈ (pool r m π ξ).image (mono r)) : survives (pull π ξ) m t := by
  classical
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  intro j hj
  have hm : X^j ∈ box m := box_of_deg (by rwa [natDegree_X_pow])
  obtain ⟨u,_,hu⟩ := mem_image.mp hm
  simp only [pool, mem_filter] at hv
  have hf := hv.2 u
  rw [hu, ← pow_mul, Nat.mul_comm j 3, mul_assoc] at hf
  exact hf

set_option maxHeartbeats 500000 in
theorem pool_card {n r c m : ℕ} {π : R} {ξ : Lin}
    (hm : m = (n-2*r+2)/3) (hc : 1 ≤ c) (hr : 10*c ≤ r) (hnr : 100*r ≤ n)
    (hπ : π ∈ mons r) (hs : Squarefree π)
    (hξ : ∃ U : R, ((U = 0 ∨ U.natDegree < n+r-1) ∧ ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0)
      ∧ star c ∣ U ∧ (U = 0 ∨ U.natDegree + 60*c ≤ n+r-1) ∧ ξ U ≠ 0) :
    (pool r m π ξ).card ≤ 2 * 3^(r-c/18) := by
  classical
  by_contra! hlarge
  let S := (pool r m π ξ).image (mono r)
  have hS : S ⊆ mons r := image_mono (mono r) (subset_univ _)
  have hn : 2 * 3^(r-c/18) < S.card := by
    unfold S
    rw [card_image_of_injective _ (mono_inj _)]
    exact hlarge
  obtain ⟨D,hD,hdeg,ha⟩ := make_total hS (φ := pull π ξ)
    (fun _ ht => pool_survive ht) hm hc hr hnr rfl hn
  obtain ⟨U,hu,hsu,hdu,hne⟩ := hξ
  have hun : U ≠ 0 := by intro h; exact hne (by rw [h,map_zero])
  have hd : D^3 ∣ U := (cube_dvd_star hdeg hD).trans hsu
  obtain ⟨g,hg,hgg⟩ := derivative_lift hπ hs hc hr hnr hu.2 hun hd (hdu.resolve_left hun)
  exact hne (hgg ▸ (show ξ (derivative (π*(D^3*g))) = 0 from total_poly ha g hg))

theorem ratio_estimate {s t r c : ℕ} (hc : c/18 ≤ r)
    (hs : s ≤ 2 * 3^(r-c/18)) (ht : 3^r ≤ 2*t) :
    (s:ℝ) / (t:ℝ) ≤ 12 * (3:ℝ) ^ (-(1/18:ℝ) * (c:ℝ)) := by
  let h := c/18
  have hn : s * 3^h ≤ 4*t := by
    have he := Nat.mul_le_mul_right (3^h) hs
    rw [mul_assoc, ←pow_add, Nat.sub_add_cancel hc] at he
    exact he.trans ((Nat.mul_le_mul_left 2 ht).trans (by omega))
  have hreal : (s:ℝ) * 3^h ≤ 4*t := by exact_mod_cast hn
  have htpos : 0 < (t:ℝ) := by
    have : 0 < t := by
      have : 0 < 3^r := by positivity
      omega
    exact_mod_cast this
  have hfloor : (c:ℝ) ≤ 18 * (h:ℝ) + 18 := by
    exact_mod_cast (by unfold h; omega : c ≤ 18*h+18)
  calc
    (s:ℝ) / (t:ℝ) ≤ 4 * (3:ℝ) ^ (-(h:ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), Real.rpow_natCast, ←div_eq_mul_inv]
      exact (div_le_div_iff₀ htpos (by positivity : (0:ℝ) < 3^h)).mpr hreal
    _ ≤ 4 * (3:ℝ) ^ (1 + -(1/18:ℝ) * (c:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 3), Real.rpow_one]
      ring

end
end TwRank15

open TwRank15


theorem Conjectures.TwinPrimes.F3ConicParsevalThreeRankAndLaurent : ((
  let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial (ZMod 3) := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → ZMod 3)).lcm (fun c => (monicPoly d c) ^ 3));
  (∀ (w₀ w₁ w₂ u₀ u₁ u₂ : Polynomial (ZMod 3)),
    let S : Polynomial (ZMod 3) := Polynomial.X;
    let M : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod 3)) :=
      ![![w₀, w₁, w₂], ![w₁, w₂, S * w₀], ![w₂, S * w₀, S * w₁]];
    (Matrix.det M = -(S ^ 2 * w₀ ^ 3 + S * w₁ ^ 3 + w₂ ^ 3)) ∧
    (Matrix.det M = 0 ↔ w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0) ∧
    (let tau : Polynomial (ZMod 3) :=
      u₀.comp (Polynomial.X ^ 3) + Polynomial.X * u₁.comp (Polynomial.X ^ 3) +
        Polynomial.X ^ 2 * u₂.comp (Polynomial.X ^ 3);
     let A₀ : Polynomial (ZMod 3) := u₀ ^ 2 + 2 * S * u₁ * u₂;
     let A₁ : Polynomial (ZMod 3) := 2 * u₀ * u₁ + S * u₂ ^ 2;
     let A₂ : Polynomial (ZMod 3) := u₁ ^ 2 + 2 * u₀ * u₂;
     tau ^ 2 = A₀.comp (Polynomial.X ^ 3) + Polynomial.X * A₁.comp (Polynomial.X ^ 3) +
       Polynomial.X ^ 2 * A₂.comp (Polynomial.X ^ 3))) ∧
  (∀ (p P₀ P₁ P₂ : Polynomial (ZMod 3)) (e : ℕ),
    p.Monic → Irreducible p → 1 ≤ e → (¬(p ∣ P₀) ∨ ¬(p ∣ P₁) ∨ ¬(p ∣ P₂)) →
    let dp : ℕ := p.natDegree;
    let Qp : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
      fun u₀ u₁ u₂ =>
        P₀ * (u₀ ^ 2 + 2 * Polynomial.X * u₁ * u₂) +
        P₁ * (2 * u₀ * u₁ + Polynomial.X * u₂ ^ 2) +
        P₂ * (u₁ ^ 2 + 2 * u₀ * u₂);
    (@Finset.filter ((Fin (e * dp) → ZMod 3) × (Fin (e * dp) → ZMod 3) × (Fin (e * dp) → ZMod 3))
      (fun u => p ^ e ∣ Qp (poly (e * dp) u.1) (poly (e * dp) u.2.1) (poly (e * dp) u.2.2))
      (Classical.decPred _) Finset.univ).card
      ≤ 2 * 3 ^ (3 * e * dp - ((e + 1) / 2) * dp)) ∧
  (∃ (c₁ A₁ : ℝ) (cTop : ℕ), 0 < c₁ ∧ 0 < A₁ ∧ 1 ≤ cTop ∧
    ∀ (C : ℕ), 1 ≤ C → ∃ (n₀ : ℕ), ∀ (n r : ℕ), n₀ ≤ n →
      100 * r ≤ n → 10 * C ≤ r → ¬(3 ∣ n + r) →
      let N : ℕ := n + r - 1;
      let m : ℕ := (n - 2 * r + 2) / 3;
      let Qstar : Polynomial (ZMod 3) := QstarOf C;
      let isV : Polynomial (ZMod 3) → Prop :=
        fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
      let Omega : Finset (Fin r → ZMod 3) :=
        @Finset.filter (Fin r → ZMod 3) (fun c => Squarefree (monicPoly r c))
          (Classical.decPred _) Finset.univ;
      ∀ (πc : Fin r → ZMod 3), πc ∈ Omega →
        ∀ (ξ : Polynomial (ZMod 3) →ₗ[ZMod 3] ZMod 3),
          (∃ U : Polynomial (ZMod 3), isV U ∧ Qstar ∣ U ∧
            (U = 0 ∨ U.natDegree + cTop * C ≤ N) ∧ ξ U ≠ 0) →
          (((@Finset.filter (Fin r → ZMod 3)
              (fun τc => ∀ x : Fin m → ZMod 3,
                ξ (Polynomial.derivative (monicPoly r πc * monicPoly r τc ^ 2 * poly m x ^ 3)) = 0)
              (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ))
            ≤ A₁ * (3 : ℝ) ^ (-c₁ * (C : ℝ)))
)) := by
  classical
  refine ⟨rank_det, ?_, (1/18:ℝ), 12, 60, by norm_num, by norm_num, by decide, ?_⟩
  · intro p p₀ p₁ p₂ e h1 h2 h3 h4 dp Qp
    rw [Nat.mul_assoc 3 e dp]
    exact conic_final p p₀ p₁ p₂ e h1 h2 h3 h4
  intro c hc
  refine ⟨0, ?_⟩
  intro n r _ hn hr _ N m Qstar isV Omega πc hπ ξ hξ
  have hπ' : mono r πc ∈ mons r := Finset.mem_image.mpr ⟨πc,Finset.mem_univ _,rfl⟩
  have hsq : Squarefree (mono r πc) :=
    (Finset.mem_filter.mp (show πc ∈ omegaSet r from hπ)).2
  exact ratio_estimate (by omega : c/18 ≤ r)
    (pool_card (π := mono r πc) (ξ := ξ) (m := m) rfl hc hr hn hπ' hsq hξ)
    (omega_card r)
