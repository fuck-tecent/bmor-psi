import Conjectures.Goldbach.Anon16Fermat5p19.Cluster015
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster014

section
namespace Fermat519.C19
open Polynomial
noncomputable section
variable {R D S : Type*} [CommRing R] [CommRing D] [CommRing S]
variable {b : D} {n i : ℕ} {E : R[X]}

def weighted (ι : R →+* D) (b : D) (n : ℕ) (E : R[X]) : D :=
  ∑ j ∈ Finset.range (n+1), ι (E.coeff j)*(-5)^j*b^(2*(n-j))

theorem weighted_eval {K : Type*} [CommRing K] (ι : R →+* D) (l : D →+* K) (t : K)
    (ht : (l b)^2*t= -5) (hd : E.natDegree ≤ n) :
    l (weighted ι b n E) = (l b)^(2*n)*E.eval₂ (l.comp ι) t := by
  rw [weighted,map_sum,eval₂_eq_sum_range' _ (show E.natDegree < n+1 by omega),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,← ht,mul_pow,
    ← pow_mul,show 2*n=2*j+2*(n-j) by omega,pow_add]
  ring

structure Dyadic (ι : R →+* D) (φ : R →+* S) (b : D) : Prop where
  prime : Prime b
  two : b^19=2
  zero : ∀ x, φ x = 0 → 2 ∣ ι x
  unit : ∀ x, φ x ≠ 0 → ¬ b ∣ ι x

variable {ι : R →+* D} {φ : R →+* S}

theorem Dyadic.odd (h : Dyadic ι φ b) : ¬ b ∣ (-5:D) := by
  intro ht
  have h2 : b ∣ (2:D) := h.two ▸ dvd_pow_self b (by decide : 19 ≠ 0)
  have h1 : b ∣ (1:D) := by
    rw [show (1:D) = -5+2*3 by ring]
    exact dvd_add ht (dvd_mul_of_dvd_left h2 _)
  exact h.prime.not_isUnit (isUnit_of_dvd_one h1)

theorem Dyadic.high (h : Dyadic ι φ b)
    (hz : ∀ j, n ≤ j+9 → (E.map φ).coeff j = 0) :
    b^19 ∣ weighted ι b n E := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj : n ≤ j+9
  · have hd := hz j hj
    rw [coeff_map] at hd
    rw [h.two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.zero _ hd) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _

theorem Dyadic.low [IsDomain D] (h : Dyadic ι φ b) (hi : i ≤ 9)
    (hh : E.map φ ≠ 0) (hd : (E.map φ).natDegree+i=n) :
    ∃ d : D, weighted ι b n E = b^(2*i)*d ∧ ¬ b ∣ d := by
  let m := (E.map φ).natDegree
  let q (j : ℕ) := ι (E.coeff j)*(-5)^j*b^(2*(n-j))
  have hm : m+i=n := hd
  have hs : b^(2*i+1) ∣ ∑ j ∈ (Finset.range (n+1)).erase m, q j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    unfold q
    rcases lt_or_gt_of_ne hj' with hlt|hgt
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
    · have hz : φ (E.coeff j) = 0 := by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hgt
      have h2 := h.zero _ hz
      rw [← h.two] at h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 2*i+1 ≤ 19 by omega)).trans h2) _) _
  obtain ⟨u,hu⟩ := hs
  refine ⟨ι (E.coeff m)*(-5)^m+b*u,?_,?_⟩
  · change ∑ j ∈ Finset.range (n+1), q j = _
    rw [←Finset.add_sum_erase _ q (show m ∈ Finset.range (n+1) by
      exact Finset.mem_range.mpr (by omega)),hu]
    unfold q
    rw [show n-m=i by omega,pow_succ]
    ring
  · intro ht
    have ha : b ∣ ι (E.coeff m)*(-5)^m := by
      simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b u)
    rcases h.prime.dvd_or_dvd ha with h1|h2
    · apply h.unit _ _ h1
      rw [← coeff_map,show m = (E.map φ).natDegree from rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hh
    · exact h.odd (h.prime.dvd_of_dvd_pow h2)

theorem Dyadic.profile [IsDomain D] (h : Dyadic ι φ b) (hE : E.natDegree ≤ n)
    {z x : D} (hz : z=x^2+2*weighted ι b n E) {r : ℕ}
    (hr : r<19) (hg : Gap b r z) :
    E.map φ ≠ 0 ∧ (E.map φ).natDegree+(r-9)=n ∧ 9 ≤ r := by
  by_cases ha : ∀ j, n ≤ j+9 → (E.map φ).coeff j=0
  · have hs : b^(2*r+2) ∣ x^2-z := by
      rw [hz,sub_add_cancel_left,←h.two]
      apply dvd_neg.mpr
      apply (pow_dvd_pow b (show 2*r+2 ≤ 19+19 by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul_left _ (h.high ha)
    exact ((hg.shift hs).no_square h.prime h.two hr x rfl).elim
  push Not at ha
  obtain ⟨j,hj,hne⟩ := ha
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hE
  have hm' : j ≤ (E.map φ).natDegree := le_natDegree_of_ne_zero hne
  have hne' : E.map φ ≠ 0 := fun hh => hne (by rw [hh,coeff_zero])
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n) (i:=n-(E.map φ).natDegree) (by omega) hne' (by omega)
  have hgap : Gap b (9+(n-(E.map φ).natDegree)) z := by
    refine ⟨x,d,?_,hnd⟩
    rw [hz,hd,←h.two,←mul_assoc,←pow_add]
    congr 3
    omega
  have := hg.unique hgap h.prime h.two hr (by omega)
  exact ⟨hne',by omega,by omega⟩

end
end Fermat519.C19

namespace Fermat519.C19
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S] [Field K]
variable {b : D} {n : ℕ} {t : K} {l : D →+* K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem weighted_half (ι : R →+* D) (ht : (l b)^2*t= -5)
    {e : ℕ} (hd : A=0 ∨ 2*A.natDegree+e ≤ n) :
    ∃ u : D, l b ^ n*A.eval₂ (l.comp ι) t = (l b)^e*l u := by
  rcases hd with rfl|hd
  · exact ⟨0,by simp⟩
  refine ⟨∑ j ∈ Finset.range (A.natDegree+1),
    ι (A.coeff j)*(-5)^j*b^(n-(2*j+e)),?_⟩
  rw [map_sum,eval₂_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,←ht,mul_pow,
    ←pow_mul]
  calc
    _ = l b ^ (2*j+e+(n-(2*j+e))) * (l (ι (A.coeff j))*t^j) := by
      rw [show 2*j+e+(n-(2*j+e))=n by omega]
    _ = _ := by rw [pow_add,pow_add];ring

theorem weighted_norm (ι : R →+* D) (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (he : b^19=2) (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n) (hB : B=0 ∨ 2*B.natDegree+19 ≤ n)
    (hn : q=A^2-5^9*A*B-(X^19+5^18)*B^2+2*E) :
    ∃ x : D, weighted ι b n q = x^2+2*weighted ι b n E := by
  obtain ⟨u,hu⟩ := weighted_half ι ht hA
  obtain ⟨v,hv⟩ := weighted_half ι ht hB
  have h2 : l b ^ 19 = 2 := by rw [←map_pow,he,map_ofNat]
  have hθ : 4*(t^19+5^18)+5^18=0 := by
    have hp := congrArg (fun x : K => x^19) ht
    simp only [mul_pow,←pow_mul,show 2*19=19*2 by decide,pow_mul (l b) 19 2,h2] at hp
    linear_combination hp
  rw [pow_zero,one_mul] at hu
  rw [h2] at hv
  refine ⟨u-5^9*v,hl ?_⟩
  rw [map_add,map_pow,map_sub,map_mul,map_pow,map_ofNat,map_mul,map_ofNat,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hE,hn]
  let f := eval₂RingHom (l.comp ι) t
  change l b ^ (2*n)*f _ = _ + 2*(l b ^ (2*n)* f E)
  change l b ^ n * f A = l u at hu
  change l b ^ n * f B = 2*l v at hv
  rw [map_add,map_sub,map_sub,map_pow,map_mul,map_mul,map_pow,map_ofNat,map_mul,
    map_add,map_pow,map_pow,map_ofNat,map_pow,map_mul,map_ofNat,
    show f X=t from eval₂_X _ _,mul_comm 2 n,pow_mul]
  calc
    _ = (l b^n*f A)^2-5^9*(l b^n*f A)*(l b^n*f B)-
        (t^19+5^18)*(l b^n*f B)^2+2*((l b^n)^2*f E) := by ring
    _ = _ := by rw [hu,hv];linear_combination -(l v)^2*hθ


end
end Fermat519.C19
end

section
namespace Fermat519.C19
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S]
  [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {n : ℕ} {t : K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem class_to_local {z c : D}
    (hl : Function.Injective (algebraMap D K))
    (hu : ¬b ∣ z) (hc : IsUnit c)
    (hx : ∃ x : K, algebraMap D K z = algebraMap D K c*x^2) :
    ∃ x : D, z=c*x^2 ∧ ¬b ∣ x := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  have hi : IsIntegral D (x^2) := by
    apply IsIntegrallyClosedIn.isIntegral_iff.mpr
    refine ⟨z*d,?_⟩
    rw [map_mul,hx,mul_right_comm,← map_mul,hd,map_one,one_mul]
  obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  have he : z=c*a^2 := hl (by rw [map_mul,map_pow,ha,hx])
  refine ⟨a,he,fun h => hu ?_⟩
  rw [he,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _


end
end Fermat519.C19
end

section
namespace Fermat519.C19
open Polynomial F519Profile
variable {D : Type*} [CommRing D] {b z : D}

/-- Third order correction for the exceptional norm-one unit. -/
def Patch (b z : D) : Prop := ∃ t : D, b^26 ∣ z - (1+2*b^2)*t^2
def U (b : D) : D := -7-50*b-16*b^2+40*b^3+35*b^4-20*b^5-41*b^6+39*b^8+20*b^9-26*b^10-30*b^11+11*b^12+34*b^13+6*b^14-28*b^15-18*b^16+18*b^17+26*b^18
def delta (b : D) : D := 5*(1+b^2)

theorem patch_U (he : b^19=2) : Patch b (U b) := by
  refine ⟨1+b^2+b^3+b^4+b^6+b^10+b^11+b^12,-5+13*b+7*b^2-18*b^3-18*b^4-b^5+13*b^6-5*b^7-20*b^8-17*b^9+4*b^10+8*b^11-4*b^12-15*b^13-6*b^14+7*b^15+4*b^16-10*b^17-15*b^18,?_⟩
  unfold U
  linear_combination (4+25*b+10*b^2-19*b^3-14*b^4+13*b^5+26*b^6+3*b^7-13*b^8-7*b^9+18*b^10+18*b^11+b^12-13*b^13+5*b^14+20*b^15+17*b^16-4*b^17-8*b^18+4*b^19+15*b^20+6*b^21-7*b^22-4*b^23+10*b^24+15*b^25)*he

theorem gap_delta (hp : Prime b) (he : b^19=2) : Gap b 14 (delta b) := by
  refine ⟨1+b+b^10,-1-b+b^9-b^10+b^11,?_,?_⟩
  · unfold delta
    linear_combination (-2+b-2*b^2+b^10+b^11-b^19+b^20-b^21)*he
  · intro h
    have hh : b ∣ -1 := by
      convert dvd_sub h (dvd_mul_right b (-1+b^8-b^9+b^10)) using 1
      ring
    exact hp.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp hh))

theorem Patch.mul_square (h : Patch b z) (x : D) : Patch b (z*x^2) := by
  obtain ⟨t,d,hd⟩ := h
  exact ⟨t*x,d*x^2,by linear_combination x^2*hd⟩

theorem Patch.mul_delta (h : Patch b z) (hp : Prime b) (he : b^19=2) :
    Patch b (z*delta b) := by
  obtain ⟨x,v,hv,_⟩ := gap_delta hp he
  obtain ⟨t,d,hd⟩ := h.mul_square x
  refine ⟨t,d+b^3*z*v,?_⟩
  rw [hv]
  linear_combination hd

theorem Patch.gap (h : Patch b z) (hp : Prime b) (he : b^19=2) (hz : ¬b ∣ z) :
    Gap b 10 z := by
  obtain ⟨t,d,hd⟩ := h
  have ht : ¬b ∣ t := by
    intro hh
    apply hz
    rw [sub_eq_iff_eq_add.mp hd]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 26 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_pow hh (by decide : 2 ≠ 0)) _)
  have h1 : Gap b 10 (1+2*b^2) := by
    refine ⟨1,1,?_,fun hh => hp.not_isUnit (isUnit_of_dvd_one hh)⟩
    linear_combination -b^2*he
  exact (h1.mul_square hp ht).shift
    (hd.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow b (by decide : 2*10+2 ≤ 26)) d)

section
variable {R : Type*} [CommRing R] {ι : R →+* D} {φ : R →+* ZMod 2} {n : ℕ}
variable {E G : R[X]} {s : D}

theorem Patch.weight (h : Patch b (s^2+2*weighted ι b n E)) (he : b^19=2)
    (hw : weighted ι b (n+1) (X*E-G) =
       -5*weighted ι b n E-b^2*s^2) :
    ∃ t : D, b^26 ∣ s^2+2*weighted ι b (n+1) (X*E-G)-t^2 := by
  obtain ⟨t,d,hd⟩ := h
  let f := weighted ι b n E
  have h4 : b^38=(2:D)^2 := by rw [show 38=19*2 by decide,pow_mul,he]
  refine ⟨t,(1-2*b^2)*d+b^12*(-3*f+b^2*f-b^4*t^2),?_⟩
  rw [hw]
  unfold f
  linear_combination (1-2*b^2)*hd - (-3*weighted ι b n E+b^2*weighted ι b n E-b^4*t^2)*h4

theorem Dyadic.quiet [IsDomain D] (h : Dyadic ι φ b) (hd : E.natDegree ≤ n)
    (hh : ∃ t : D, b^26 ∣ s^2+2*weighted ι b n E-t^2) :
    Low n (E.map φ) := by
  obtain ⟨t,ht⟩ := hh
  by_cases hz : E.map φ=0
  · exact Or.inl hz
  right
  by_contra! hf
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hd
  let i := n-(E.map φ).natDegree
  have hi : i ≤ 3 := by unfold i;omega
  obtain ⟨d,hd,hb⟩ := h.low (n:=n) (i:=i) (by omega) hz (by unfold i;omega)
  have hg : Gap b (9+i) (s^2+2*weighted ι b n E) := by
    refine ⟨s,d,?_,hb⟩
    rw [hd,←h.two,←mul_assoc,←pow_add]
    congr 3;omega
  have hd' : b^(2*(9+i)+2) ∣ t^2-(s^2+2*weighted ι b n E) := by
    rw [←neg_sub]
    exact dvd_neg.mpr ((pow_dvd_pow b (by omega)).trans ht)
  exact (hg.shift hd').no_square h.prime h.two (by omega) t rfl

theorem weighted_X_sub [Nontrivial R] {K : Type*} [Field K] (ι : R →+* D)
    (l : D →+* K) (hl : Function.Injective l) {t : K} (ht : (l b)^2*t= -5)
    (hE : E.natDegree ≤ n) (hG : G.natDegree ≤ n) (hs : weighted ι b n G=s^2) :
    weighted ι b (n+1) (X*E-G) = -5*weighted ι b n E-b^2*s^2 := by
  have hh : (X*E-G).natDegree ≤ n+1 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_X];omega)) (by omega))
  apply hl
  rw [←hs,map_sub,map_mul,map_mul,map_pow,map_neg,map_ofNat,weighted_eval _ _ _ ht hh,
    weighted_eval _ _ _ ht hE,weighted_eval _ _ _ ht hG,eval₂_sub,eval₂_mul,eval₂_X,
    mul_add,mul_one,pow_add,←ht]
  ring

theorem Dyadic.jet [Nontrivial R] [IsDomain D] {K : Type*} [Field K] (h : Dyadic ι φ b)
    (l : D →+* K) (hl : Function.Injective l) {t : K} (ht : (l b)^2*t= -5)
    {q : R[X]} (hq : q=G+2*E)
    (hE : E.natDegree ≤ n) (hG : G.natDegree ≤ n)
    (hs : weighted ι b n G=s^2)
    (hp : Patch b (s^2+2*weighted ι b n E)) :
    Jet φ 1 n 1 q G X 1 := by
  have hh : (X*E-G).natDegree ≤ n+1 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_X];omega)) (by omega))
  have hw := weighted_X_sub ι l hl ht hE hG hs
  have hl' := h.quiet hh (hp.weight h.two hw)
  rw [Polynomial.map_sub,Polynomial.map_mul,map_X,mul_comm X] at hl'
  exact ⟨E,by rw [pow_one,hq],by rw [mul_one];exact hl'⟩

end
end Fermat519.C19
end
