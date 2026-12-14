import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace AsymCoef

variable {S M D J : Finset ℕ}

def n (S D : Finset ℕ) := (D ∩ S).card
def w (S M D : Finset ℕ) := n S D + 2*n M D
def kernel (S M D : Finset ℕ) : ℤ := (if D = ∅ then 1 else 0) +
      (if w S M D ≤ 3 then (∑ E ∈ D.powerset.filter (fun E => 3 ≤ w S M (D \ E)),
          (-1 : ℤ)^E.card) else 0)
def coeff (S M D : Finset ℕ) := ∑ J ∈ D.powerset, (-1 : ℤ)^(D \ J).card * kernel S M J
def basis (i j x y : ℕ) : ℤ := if i=x ∧ j=y then 1 else 0

theorem split_set (hD : D ⊆ S ∪ M) : (D ∩ S) ∪ (D ∩ M) = D := by
  ext p
  simp only [mem_union,mem_inter]
  have h := fun hp : p ∈ D => mem_union.mp (hD hp)
  tauto

theorem size (hd : Disjoint S M) (hD : D ⊆ S ∪ M) : D.card = n S D + n M D := by
  exact (congrArg card (split_set hD)).symm.trans (card_union_of_disjoint
    ((hd.mono_left inter_subset_right).mono_right inter_subset_right))

theorem sum_basis (hd : Disjoint S M) (hD : D ⊆ S ∪ M) (x y : ℕ) :
    (∑ J ∈ D.powerset, basis (n S J) (n M J) x y) =
      ((n S D).choose x:ℤ) * ((n M D).choose y:ℤ) := by
  let T := (D ∩ S).powersetCard x ×ˢ (D ∩ M).powersetCard y
  let U := D.powerset.filter fun J => n S J = x ∧ n M J = y
  have inv {P Q : Finset ℕ} (hp : P ⊆ D ∩ S) (hq : Q ⊆ D ∩ M) :
      (P ∪ Q) ∩ S = P ∧ (P ∪ Q) ∩ M = Q := by
    have p1 : ∀ z ∈ P, z ∈ S := fun _ h => (mem_inter.mp (hp h)).2
    have q1 : ∀ z ∈ Q, z ∈ M := fun _ h => (mem_inter.mp (hq h)).2
    have hn := disjoint_left.mp hd
    constructor <;> ext z <;> simp only [mem_inter,mem_union] <;> grind
  have eq : U.card = T.card := by
    apply card_bij (fun J _ => (J ∩ S,J ∩ M))
    · intro J h
      obtain ⟨hj,hx,hy⟩ := mem_filter.mp h
      have h' := mem_powerset.mp hj
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter h' (Subset.refl _),hx⟩,
        mem_powersetCard.mpr ⟨inter_subset_inter h' (Subset.refl _),hy⟩⟩
    · intro J hj K hk he
      rw [← split_set ((mem_powerset.mp (mem_filter.mp hj).1).trans hD),
        ← split_set ((mem_powerset.mp (mem_filter.mp hk).1).trans hD)]
      exact congrArg₂ (· ∪ ·) (Prod.mk.inj he).1 (Prod.mk.inj he).2
    · rintro ⟨P,Q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨hp,hx⟩ := mem_powersetCard.mp hp
      obtain ⟨hq,hy⟩ := mem_powersetCard.mp hq
      obtain ⟨h1,h2⟩ := inv hp hq
      refine ⟨P ∪ Q,mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (hp.trans inter_subset_left) (hq.trans inter_subset_left)),?_,?_⟩,Prod.ext h1 h2⟩
      · exact (congrArg card h1).trans hx
      · exact (congrArg card h2).trans hy
  unfold basis
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,eq]
  simp [T,n,card_powersetCard]

theorem kernel_eq (hd : Disjoint S M) (hD : D ⊆ S ∪ M) :
    kernel S M D = if w S M D = 0 ∨ w S M D = 3 then 1 else 0 := by
  have hz : D = ∅ ↔ w S M D = 0 := by
    rw [←card_eq_zero,size hd hD,w]
    omega
  unfold kernel
  by_cases h : w S M D ≤ 3
  · have eq : D.powerset.filter (fun E => 3 ≤ w S M (D \ E)) =
        if w S M D = 3 then {∅} else ∅ := by
      ext E
      by_cases he : E = ∅
      · subst E
        split <;> simp <;> omega
      · have hne : 0 < E.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        have hem : n M (D \ E) ≤ n M D :=
          card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))
        have hn : E ⊆ D → ¬3 ≤ w S M (D \ E) := by
          intro he'
          have hs := card_sdiff_add_card_eq_card he'
          rw [size hd (sdiff_subset.trans hD),size hd hD] at hs
          unfold w at h ⊢
          omega
        split <;> simp [he] <;> exact fun h => lt_of_not_ge (hn h)
    simp only [ite_eq_left h,eq,hz]
    split_ifs <;> simp <;> omega
  · simp only [ite_eq_right h,hz]
    split_ifs <;> omega

theorem three (x y : ℕ) :
    (-1:ℤ)^(x+y)*(if x+2*y=0 ∨ x+2*y=3 then 1 else 0) =
      basis x y 0 0 + basis x y 1 1 - basis x y 3 0 := by
  by_cases h : x+2*y=0 ∨ x+2*y=3
  · have cases : (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x=3 ∧ y=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [basis]
  · rw [ite_eq_right h,mul_zero]
    unfold basis
    split_ifs <;> omega

theorem coeff_eq (hd : Disjoint S M) (hD : D ⊆ S ∪ M) :
    coeff S M D = (-1:ℤ)^(n S D+n M D) *
        (1 + (n S D : ℤ)*(n M D : ℤ) - (Nat.choose (n S D) 3 : ℤ)) := by
  have hsign (J : Finset ℕ) (hj : J ∈ D.powerset) :
      (-1:ℤ)^(D \ J).card * kernel S M J =
      (-1:ℤ)^(n S D+n M D)*(basis (n S J) (n M J) 0 0 + basis (n S J) (n M J) 1 1 -
        basis (n S J) (n M J) 3 0) := by
    have h := mem_powerset.mp hj
    have hJ := h.trans hD
    have he : (-1:ℤ)^(D \ J).card = (-1:ℤ)^D.card * (-1:ℤ)^J.card := by
      rw [←card_sdiff_add_card_eq_card h,pow_add,mul_assoc,←mul_pow]
      norm_num
    rw [he,size hd hD,size hd hJ,mul_assoc,kernel_eq hd hJ,← three]
    rfl
  rw [coeff,sum_congr rfl hsign,←mul_sum,sum_sub_distrib,sum_add_distrib,
    sum_basis hd hD,sum_basis hd hD,sum_basis hd hD]
  simp

theorem four (x y : ℕ) :
  (if x + 2*y ≤ 4 then (-1:ℤ)^(x+y)*(1+(x:ℤ)*y-(x.choose 3:ℤ)) else 0) =
      basis x y 0 0 - basis x y 1 0 - basis x y 0 1 + basis x y 2 0 +
        2*basis x y 1 1 + basis x y 0 2 - 3*basis x y 2 1 - 3*basis x y 4 0 := by
  by_cases h : x + 2*y ≤ 4
  · have h1 : x ≤ 4 := by omega
    have h2 : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> norm_num [basis,Nat.choose]
  · rw [ite_eq_right h]
    have hz (u v : ℕ) (hu : u+2*v ≤ 4) : basis x y u v = 0 :=
      ite_eq_right (by omega)
    rw [hz 0 0 (by decide),hz 1 0 (by decide),hz 0 1 (by decide),hz 2 0 (by decide),
      hz 1 1 (by decide),hz 0 2 (by decide),hz 2 1 (by decide),hz 4 0 (by decide)]
    norm_num

def poly (i j : ℕ) : ℤ :=
    1 - (i : ℤ) - (j : ℤ) + (Nat.choose i 2 : ℤ) + 2*(i : ℤ)*j +
      (Nat.choose j 2 : ℤ) - 3*(j : ℤ)*(Nat.choose i 2 : ℤ) - 3*(Nat.choose i 4 : ℤ)

theorem total (hd : Disjoint S M) :
    (∑ D ∈ (S ∪ M).powerset.filter (fun D => w S M D ≤ 4), coeff S M D) =
    poly S.card M.card := by
  have he (D : Finset ℕ) (h : D ∈ (S ∪ M).powerset) :
      (if w S M D ≤ 4 then coeff S M D else 0) =
       basis (n S D) (n M D) 0 0 - basis (n S D) (n M D) 1 0 -
       basis (n S D) (n M D) 0 1 + basis (n S D) (n M D) 2 0 +
       2*basis (n S D) (n M D) 1 1 + basis (n S D) (n M D) 0 2 -
       3*basis (n S D) (n M D) 2 1 - 3*basis (n S D) (n M D) 4 0 := by
    rw [coeff_eq hd (mem_powerset.mp h)]
    exact four _ _
  have ht := sum_basis hd (Subset.refl (S ∪ M))
  have h1 : n S (S ∪ M) = S.card := by simp [n]
  have h2 : n M (S ∪ M) = M.card := by simp [n]
  rw [sum_filter,sum_congr rfl he]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,ht,h1,h2,Nat.choose_one_right,
    Nat.choose_zero_right,Nat.cast_one,poly]
  ring

end AsymCoef
end
open AsymCoef

theorem Conjectures.Goldbach.FixedEvenAsymmetricSignedSubsetCoefficientPolynomial : (by
  classical
  exact ∀ (S M : Finset ℕ), Disjoint S M →
    let I := S ∪ M
    let a := fun D : Finset ℕ => (D ∩ S).card
    let b := fun D : Finset ℕ => (D ∩ M).card
    let q := fun D : Finset ℕ => a D + 2*b D
    let K := fun D : Finset ℕ => (if D = ∅ then (1 : ℤ) else 0) +
      (if q D ≤ 3 then (∑ E ∈ D.powerset.filter (fun E => 3 ≤ q (D \ E)),
          (-1 : ℤ)^E.card) else 0)
    let C := fun D : Finset ℕ =>
      ∑ J ∈ D.powerset, (-1 : ℤ)^(D \ J).card * K J
    let H := ∑ D ∈ I.powerset.filter (fun D => q D ≤ 4), C D
    let i := S.card
    let j := M.card
    (∀ D ∈ I.powerset,
      K D = (if q D = 0 ∨ q D = 3 then 1 else 0) ∧
      C D = (-1 : ℤ)^(a D + b D) *
        (1 + (a D : ℤ)*(b D : ℤ) - (Nat.choose (a D) 3 : ℤ))) ∧
    H = 1 - (i : ℤ) - (j : ℤ) + (Nat.choose i 2 : ℤ) + 2*(i : ℤ)*j +
      (Nat.choose j 2 : ℤ) - 3*(j : ℤ)*(Nat.choose i 2 : ℤ) - 3*(Nat.choose i 4 : ℤ) ∧
    ((i,j) = (1,3) → H = 6) ∧
    ((i,j) = (3,2) → H = -6) ∧
    ((i,j) = (5,1) → H = -30) ∧
    ((i,j) = (7,0) → H = -90)) := by
  classical
  intro S M hd I a b q K C H i j
  have ht : H = poly i j := total hd
  refine ⟨fun D h => ⟨kernel_eq hd (mem_powerset.mp h),coeff_eq hd (mem_powerset.mp h)⟩,
    ht,?_,?_,?_,?_⟩ <;> intro he <;>
    obtain ⟨hi,hj⟩ := Prod.mk.inj he <;>
    rw [ht,hi,hj] <;> norm_num [poly,Nat.choose]
