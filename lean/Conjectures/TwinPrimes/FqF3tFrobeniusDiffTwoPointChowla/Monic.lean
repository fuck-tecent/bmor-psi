import Conjectures.TwinPrimes.FqLiouvilleSquareDivisorExpansion
import Conjectures.TwinPrimes.FqLamFrobeniusDiffReduction

/-
Reduction to the unit shift and translations of monic polynomials.
-/

section

open Polynomial Wave151A
open scoped Classical

namespace F3Chowla

abbrev Poly := Polynomial (ZMod 3)

noncomputable def expanded (P : Poly) : ℤ :=
  ∑ m ∈ Finset.range (P.natDegree / 2 + 1),
    ∑ c ∈ @Finset.filter (Fin m → ZMod 3) (fun c => (polyOf m c) ^ 2 ∣ P)
        (Classical.decPred _) Finset.univ,
      UniqueFactorizationMonoid.moebius (P / (polyOf m c) ^ 2)

theorem expanded_eq {P : Poly} (hp : P.Monic) : expanded P = liou P :=
  Conjectures.TwinPrimes.FqLiouvilleSquareDivisorExpansion (ZMod 3) P hp

theorem liou_sq (P : Poly) : liou P * liou P = 1 := by
  rw [liou, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem liou_mul {P Q : Poly} (hp : P ≠ 0) (hq : Q ≠ 0) : liou (P * Q) = liou P * liou Q := by
  rw [liou, UniqueFactorizationMonoid.normalizedFactors_mul hp hq, Multiset.card_add, pow_add]
  rfl

theorem add_mem {n : ℕ} {P H : Poly} (hp : P ∈ MD n) (hh : H.natDegree < n) :
    P + H ∈ MD n := by
  obtain ⟨hpm,hpd⟩ := mem_MD.mp hp
  rw [← hpd] at hh
  exact mem_MD.mpr ⟨hpm.add_of_left (degree_lt_degree hh),
    (natDegree_add_eq_left_of_natDegree_lt hh).trans hpd⟩

theorem sub_mem {n : ℕ} {P H : Poly} (hp : P ∈ MD n) (hh : H.natDegree < n) :
    P - H ∈ MD n := by
  rw [sub_eq_add_neg]
  exact add_mem hp (by rwa [natDegree_neg])

theorem translate {n : ℕ} {H : Poly} (hh : H.natDegree < n) (g : Poly → ℤ) :
    ∑ P ∈ MD n, g (P + H) = ∑ P ∈ MD n, g P := by
  exact Finset.sum_nbij' (· + H) (· - H) (fun _ hp => add_mem hp hh)
    (fun _ hp => sub_mem hp hh) (fun _ _ => add_sub_cancel_right _ _)
    (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)

noncomputable def corr (n : ℕ) (H : Poly) : ℤ :=
  ∑ P ∈ MD n, liou P * liou (P + H)

theorem frobenius {n : ℕ} (hn : 1 ≤ n) {P : Poly} (hp : P ∈ MD n) :
    expanded P * expanded (P ^ 3 - P) = liou (P + 1) * liou (P + 1 + 1) := by
  obtain ⟨hpm,hpd⟩ := mem_MD.mp hp
  have h : expanded P * expanded (P ^ 3 - P) =
      ∏ c ∈ (Finset.univ : Finset (ZMod 3)).erase 0, expanded (P - C c) :=
    Conjectures.TwinPrimes.FqLamFrobeniusDiffReduction 3 P hpm (by omega)
  have he : (Finset.univ : Finset (ZMod 3)).erase 0 = {2, 1} := by decide
  have htwo : C (2 : ZMod 3) = (-1 : Poly) := by
    rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  have hsum : (-1 : Poly) = 1 + 1 := by
    rw [← htwo, show (2 : ZMod 3) = 1 + 1 by decide, map_add, map_one]
  have h1 := add_mem hp (H := 1) (by rw [natDegree_one]; omega)
  have h2 := add_mem h1 (H := 1) (by rw [natDegree_one]; omega)
  rw [h, he, Finset.prod_insert (by decide), Finset.prod_singleton, htwo, map_one,
    sub_neg_eq_add, sub_eq_add_neg, hsum, ← add_assoc, expanded_eq (mem_MD.mp h1).1,
    expanded_eq (mem_MD.mp h2).1]

theorem reduce {n : ℕ} (hn : 1 ≤ n) :
    (∑ c : Fin n → ZMod 3, expanded (polyOf n c) * expanded (polyOf n c ^ 3 - polyOf n c)) =
      corr n 1 := by
  rw [← sum_MD_eq_sum_polyOf n (fun P : Poly => expanded P * expanded (P ^ 3 - P))]
  refine Eq.trans ?_ (translate (H := 1) (n := n) (by rw [natDegree_one]; omega)
    (fun P => liou P * liou (P + 1)))
  exact Finset.sum_congr rfl fun _ hp => frobenius hn hp

end F3Chowla

end

section

open Polynomial Wave151A
open scoped Classical

namespace F3Chowla

theorem cancel_sign {P Q D : Poly} (hp : P ≠ 0) (hq : Q ≠ 0) (hd : D ≠ 0) :
    liou (D * P) * liou (D * Q) = liou P * liou Q := by
  rw [liou_mul hd hp, liou_mul hd hq, mul_mul_mul_comm, liou_sq, one_mul]

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

theorem card_monic (n : ℕ) : (MD (F := ZMod 3) n).card = 3 ^ n := by
  rw [card_MD, ZMod.card]

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable def ball (r : ℕ) : Finset Poly := (MD r).image fun P => P - X ^ r

theorem monic_degree {r : ℕ} {D : Poly} (hd : D ∈ MD r) : D.degree = (r : WithBot ℕ) := by
  obtain ⟨hm,hr⟩ := mem_MD.mp hd
  rw [degree_eq_natDegree hm.ne_zero, hr]

theorem diff_small {r : ℕ} {P Q : Poly} (hp : P ∈ MD r) (hq : Q ∈ MD r) :
    (P - Q).degree < (r : WithBot ℕ) := by
  have hd := (monic_degree hp).trans (monic_degree hq).symm
  have h := degree_sub_lt_left hd (mem_MD.mp hp).1.ne_zero
    ((mem_MD.mp hp).1.leadingCoeff.trans (mem_MD.mp hq).1.leadingCoeff.symm)
  rwa [monic_degree hp] at h

theorem add_short {r : ℕ} {P H : Poly} (hp : P ∈ MD r) (hh : H.degree < (r : WithBot ℕ)) :
    P + H ∈ MD r := by
  rw [← monic_degree hp] at hh
  exact mem_MD.mpr ⟨(mem_MD.mp hp).1.add_of_left hh,
    natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt hh).trans (monic_degree hp))⟩

theorem power_mem (r : ℕ) : (X : Poly) ^ r ∈ MD r :=
  mem_MD.mpr ⟨monic_X_pow r, natDegree_X_pow r⟩

theorem mem_ball {r : ℕ} {H : Poly} : H ∈ ball r ↔ H.degree < (r : WithBot ℕ) := by
  rw [ball, mem_image]
  constructor
  · rintro ⟨P,hp,rfl⟩
    exact diff_small hp (power_mem r)
  · intro hh
    exact ⟨X ^ r + H, add_short (power_mem r) hh, add_sub_cancel_left _ _⟩

end F3Chowla

end
