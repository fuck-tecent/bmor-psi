import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part002.
   The degree-17 generators and identities are verified below formally. -/





/-!
For the 2-adic square-class test on the genus-eight curve.
All identities are local in a completely arbitrary domain in which b is prime and b^17=2.
-/
namespace Fermat517.C17
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

/-- Distance to a square of exact order 2r+1. -/
def Gap (b : R) (r : ℕ) (z : R) : Prop :=
  ∃ x u : R, z = x^2 + b^(2*r+1)*u ∧ ¬ b ∣ u

private theorem cancelProduct [IsDomain R] (hb : Prime b) (n : ℕ) {x y u : R}
    (he : x*y = b^(2*n+1)*u) (hd : b^(n+1) ∣ x-y) : b ∣ u := by
  induction n generalizing x y with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at he hd
    have h : b ∣ x*y := ⟨u,he⟩
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    refine ⟨a*c,mul_left_cancel₀ hb.ne_zero ?_⟩
    rw [←he];ring
  | succ n ih =>
    have h : b ∣ x*y := by rw [he,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : b ∣ x-y := dvd_trans (dvd_pow_self b (Nat.succ_ne_zero _)) hd
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd'⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd' hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    apply ih (x:=a) (y:=c)
    · apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne_zero)
      rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add,mul_assoc (b^2)] at he
      rw [←he];ring
    · obtain ⟨d,hd⟩ := hd
      refine ⟨d,mul_left_cancel₀ hb.ne_zero ?_⟩
      rw [pow_succ' b (n+1),mul_assoc] at hd
      rw [←hd];ring

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^17=2)
    (hr : r < 17) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring, ←he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow b hr) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^17=2)
    (hr : r < 17) (hs : s < 17) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · obtain ⟨x,u,hu,_⟩ := h'
    have hd : b^(2*r+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h.shift hd).no_square hb he hr x rfl).elim
  · exact heq
  · obtain ⟨x,u,hu,_⟩ := h
    have hd : b^(2*s+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h'.shift hd).no_square hb he hs x rfl).elim

theorem Gap.mul_square (h : Gap b r z) (hb : Prime b) {x : R} (hx : ¬ b ∣ x) :
    Gap b r (z*x^2) := by
  obtain ⟨w,u,hu,hn⟩ := h
  refine ⟨w*x,u*x^2,by rw [hu]; ring,fun ht => ?_⟩
  rcases hb.dvd_or_dvd ht with hd|hd
  · exact hn hd
  · exact hx (hb.dvd_of_dvd_pow hd)


end Fermat517.C17
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part024.
   The degree-17 generators and identities are verified below formally. -/






namespace Fermat517.C17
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
  two : b^17=2
  zero : ∀ x, φ x = 0 → 2 ∣ ι x
  unit : ∀ x, φ x ≠ 0 → ¬ b ∣ ι x

variable {ι : R →+* D} {φ : R →+* S}

theorem Dyadic.odd (h : Dyadic ι φ b) : ¬ b ∣ (-5:D) := by
  intro ht
  have h2 : b ∣ (2:D) := h.two ▸ dvd_pow_self b (by decide : 17 ≠ 0)
  have h1 : b ∣ (1:D) := by
    rw [show (1:D) = -5+2*3 by ring]
    exact dvd_add ht (dvd_mul_of_dvd_left h2 _)
  exact h.prime.not_isUnit (isUnit_of_dvd_one h1)

theorem Dyadic.high (h : Dyadic ι φ b)
    (hz : ∀ j, n ≤ j+8 → (E.map φ).coeff j = 0) :
    b^17 ∣ weighted ι b n E := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj : n ≤ j+8
  · have hd := hz j hj
    rw [coeff_map] at hd
    rw [h.two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.zero _ hd) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _

theorem Dyadic.low [IsDomain D] (h : Dyadic ι φ b) (hi : i ≤ 8)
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
        ((pow_dvd_pow b (show 2*i+1 ≤ 17 by omega)).trans h2) _) _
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
    (hr : r<17) (hg : Gap b r z) :
    E.map φ ≠ 0 ∧ (E.map φ).natDegree+(r-8)=n ∧ 8 ≤ r := by
  by_cases ha : ∀ j, n ≤ j+8 → (E.map φ).coeff j=0
  · have hs : b^(2*r+2) ∣ x^2-z := by
      rw [hz,sub_add_cancel_left,←h.two]
      apply dvd_neg.mpr
      apply (pow_dvd_pow b (show 2*r+2 ≤ 17+17 by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul_left _ (h.high ha)
    exact ((hg.shift hs).no_square h.prime h.two hr x rfl).elim
  push Not at ha
  obtain ⟨j,hj,hne⟩ := ha
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hE
  have hm' : j ≤ (E.map φ).natDegree := le_natDegree_of_ne_zero hne
  have hne' : E.map φ ≠ 0 := fun hh => hne (by rw [hh,coeff_zero])
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n) (i:=n-(E.map φ).natDegree) (by omega) hne' (by omega)
  have hgap : Gap b (8+(n-(E.map φ).natDegree)) z := by
    refine ⟨x,d,?_,hnd⟩
    rw [hz,hd,←h.two,←mul_assoc,←pow_add]
    congr 3
    omega
  have := hg.unique hgap h.prime h.two hr (by omega)
  exact ⟨hne',by omega,by omega⟩

end
end Fermat517.C17

namespace Fermat517.C17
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
    (he : b^17=2) (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n) (hB : B=0 ∨ 2*B.natDegree+17 ≤ n)
    (hn : q=A^2-5^8*A*B-(X^17+5^16)*B^2+2*E) :
    ∃ x : D, weighted ι b n q = x^2+2*weighted ι b n E := by
  obtain ⟨u,hu⟩ := weighted_half ι ht hA
  obtain ⟨v,hv⟩ := weighted_half ι ht hB
  have h2 : l b ^ 17 = 2 := by rw [←map_pow,he,map_ofNat]
  have hθ : 4*(t^17+5^16)+5^16=0 := by
    have hp := congrArg (fun x : K => x^17) ht
    simp only [mul_pow,←pow_mul,show 2*17=17*2 by decide,pow_mul (l b) 17 2,h2] at hp
    linear_combination hp
  rw [pow_zero,one_mul] at hu
  rw [h2] at hv
  refine ⟨u-5^8*v,hl ?_⟩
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
    _ = (l b^n*f A)^2-5^8*(l b^n*f A)*(l b^n*f B)-
        (t^17+5^16)*(l b^n*f B)^2+2*((l b^n)^2*f E) := by ring
    _ = _ := by rw [hu,hv];linear_combination -(l v)^2*hθ


end
end Fermat517.C17
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part025.
   The degree-17 generators and identities are verified below formally. -/



section
namespace Fermat517.C17
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat517.C17

namespace Fermat517.UnitCert
open Fermat517.C17

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def level (r : ℕ) := if r < 7 then r else r+1

theorem level_lt {r i : ℕ} (hi : r+1 ≤ i) (_hu : i ≤ 8) : level r < level i := by
  unfold level
  split_ifs <;> omega

theorem level_prop {r : ℕ} (hi : r ≤ 8) : level r ≤ 9 := by
  unfold level
  split_ifs <;> omega

def Family (b : R) (r : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ (9-r) ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ n ≤ 8 ∧ Gap b (level n) ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 9 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add (hb : Prime b) (hr : r ≤ 8)
    (h : ∃ u : Rˣ, Gap b (level r) (u:R)) (hf : Family b (r+1) I) : Family b r (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Gap b (level r) ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,hn6,g⟩ := hs i j he
    exact hu.mul_of_lt g hb (unit_not_dvd hb (f i*f j)) (level_lt hn hn6)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,←pow_succ',show 9-(r+1)+1=9-r by omega]
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b (level r) ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b (level r) ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b (level n) ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open Fermat517.C17
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

set_option maxHeartbeats 3000000 in
theorem generator0 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 0 (u:R) := by
  let z := (-b^10 - b^9 + b^2 + b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^13 + b^11 - b^7 + b^6 + b^4 + b^3 + b - 1,?_⟩
    unfold z
    linear_combination (-b^6 - b^5 - b^4 - b^3 + 1) * he
  refine ⟨hz.unit,1,1+b*(-b^8 - b^7 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (0) * he

set_option maxHeartbeats 3000000 in
theorem generator1 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) := by
  let z := (b^16 + b^12 - b^10 + b^9 - b^7 - b^3 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^16 + b^14 + b^12 - 2*b^10 + 2*b^6 - b^4 + b^3 - b^2 + 1,?_⟩
    unfold z
    linear_combination (-b^15 + b^13 - b^8 + 2*b^6 - b^5 + b^3 - b^2 + 1) * he
  refine ⟨hz.unit,b + 1,1+b*(-b^16 - b^14 - b^13 + b^12 + b^8 - b^6 + b^5 - b^3),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^3 + b + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator2 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) := by
  let z := (-b^14 - b^13 - b^10 + b^8 + b^5 + b^4 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^16 + b^15 - 2*b^13 + 3*b^12 - 2*b^11 + 2*b^9 - 2*b^8 + 2*b^6 - 3*b^5 + b^4 + 2*b^3 - 4*b^2 + 4*b - 1,?_⟩
    unfold z
    linear_combination (b^13 - b^11 + 2*b^10 - 2*b^8 + b^7 + b^6 - 3*b^5 + b^4 + b^3 - 2*b^2 + 2*b) * he
  refine ⟨hz.unit,b^2 + 1,1+b*(-b^13 - b^11 - b^8 - b^7 - b^4 + b^2),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^2 + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator3 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) := by
  let z := (-b^16 + b^15 + b^14 - b^13 + b^12 - b^11 - 2*b^10 + 3*b^9 - b^7 + b^6 - 2*b^5 + 2*b^3 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^16 + b^15 + 2*b^14 + b^13 - b^11 - b^9 - 2*b^8 - 3*b^7 - b^6 + 2*b^2 + 4*b + 3,?_⟩
    unfold z
    linear_combination (-b^15 + b^12 + 3*b^11 - 3*b^9 + 2*b^6 + b^5 - 4*b^4 - 3*b^3 + b^2 + 2*b + 2) * he
  refine ⟨hz.unit,b^3 + 1,1+b*(-b^16 - b^14 - b^9 - b^8 + b^7 + b^6 - b^5 + b^4 - b^3 - 2*b^2 + 3*b),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^7 + b^5 + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator4 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 4 (u:R) := by
  let z := (b^16 + b^15 + b^14 + b^13 + b^12 + b^11 + b^10 + b^9 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^16 - b^15 + b^14 + b^13 - b^12 - b^11 + b^10 + b^9 - 2*b^7 + 2*b^5 - 2*b^3 + 2*b + 1,?_⟩
    unfold z
    linear_combination (-b^15 - 2*b^14 - b^13 - b^11 - 2*b^10 - b^9 + b^7 - b^5 + b^3 - b) * he
  refine ⟨hz.unit,1,1+b*(b^6 + b^5 + b^4 + b^3 + b^2 + b + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (0) * he

set_option maxHeartbeats 3000000 in
theorem generator5 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) := by
  let z := (-2*b^16 + 3*b^15 - b^14 + b^12 - 3*b^11 + 4*b^10 - 2*b^9 + 2*b^8 - 3*b^6 + 4*b^5 - 3*b^4 + 4*b^3 - b^2 - 2*b + 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨4*b^16 + 4*b^15 + 3*b^14 + 2*b^13 + b^12 - b^11 - 3*b^10 - 4*b^9 - 5*b^8 - 6*b^7 - 6*b^6 - 4*b^5 - 2*b^4 + 3*b^2 + 6*b + 7,?_⟩
    unfold z
    linear_combination (-8*b^15 + 4*b^14 + 2*b^13 + b^12 + 5*b^11 - 5*b^10 + 9*b^9 + b^8 + 8*b^7 + 7*b^6 - 7*b^5 + 3*b^4 - 8*b^3 + 5*b^2 - 2*b - 10) * he
  refine ⟨hz.unit,b^3 + b^2 + b + 1,1+b*(-2*b^16 + 2*b^15 - b^14 + b^13 - 2*b^11 + b^10 - 3*b^9 - 2*b^7 - 2*b^6 + b^5 - 2*b^4 + 3*b^3 - b^2 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^11 - 2*b^10 + b^9 - b^8 + 2*b^6 - b^5 + 3*b^4 + 2*b^2 + 2*b - 1) * he

set_option maxHeartbeats 3000000 in
theorem generator6 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) := by
  let z := (-b^16 + b^14 + b^13 + b^12 - b^6 + b^4 + 2*b^3 + 2*b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^16 + b^13 - b^12 + b^8 - 2*b^7 + b^6 + b^4 - 2*b^3 + 2*b^2 - 2*b + 3,?_⟩
    unfold z
    linear_combination (b^15 - b^13 - 2*b^12 + b^10 - 2*b^7 + 2*b^6 + b^5 - b^4 - 2*b^3 - 2*b^2 - b + 2) * he
  refine ⟨hz.unit,b^6 + b^3 + b^2 + 1,1+b*(-b^12 - b^11 - 2*b^9 - b^8 - b^3 - b^2 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^9 + b^8 + 2*b^6 + b^5 + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator7 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 8 (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,1,1+b*(-b^16),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^17 + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator8 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, Gap b 9 (u:R) := by
  let z := (2*b^16 + 2*b^15 + 4*b^14 + 4*b^13 + 3*b^12 - 2*b^8 - 6*b^7 - 5*b^6 - 4*b^5 - 3*b^4 - 4*b^3 - 3*b^2 + 2*b + 5 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-4*b^16 - 4*b^15 + 10*b^14 + 2*b^13 - 9*b^12 + 6*b^11 + 9*b^10 - 8*b^9 - b^8 + 14*b^7 - 2*b^6 - 10*b^5 + 12*b^4 + 8*b^3 - 13*b^2 + 4*b + 17,?_⟩
    unfold z
    linear_combination (-8*b^15 - 16*b^14 - 4*b^13 - 8*b^12 - 2*b^11 + 30*b^10 + 32*b^9 - 4*b^8 + 23*b^7 + 80*b^6 + 39*b^5 - 24*b^4 + 33*b^3 + 54*b^2 - 27*b - 42) * he
  refine ⟨hz.unit,b^6 + b^3 + b^2 + b + 1,1+b*(-2*b^16 + b^14 + b^13 + b^12 + 2*b^11 + 2*b^10 + b^9 - b^6 - 2*b^5 - 4*b^4 - 4*b^3 - 3*b^2 - 3*b - 4),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^19 - b^17 - b^16 - b^15 - 2*b^14 - 2*b^13 - b^12 + b^9 + 2*b^8 + 4*b^7 + 4*b^6 + 3*b^5 + 3*b^4 + 4*b^3 + 3*b^2 - 2) * he

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^17=2) : Family b 0 Code := by
  apply family_add (r:=0) hb (by decide) (generator0 hb he)
  apply family_add (r:=1) hb (by decide) (generator1 hb he)
  apply family_add (r:=2) hb (by decide) (generator2 hb he)
  apply family_add (r:=3) hb (by decide) (generator3 hb he)
  apply family_add (r:=4) hb (by decide) (generator4 hb he)
  apply family_add (r:=5) hb (by decide) (generator5 hb he)
  apply family_add (r:=6) hb (by decide) (generator6 hb he)
  apply family_add (r:=7) hb (by decide) (generator7 hb he)
  apply family_add (r:=8) hb (by decide) (generator8 hb he)
  exact family_empty b

end Fermat517.UnitCert

end
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part040.
   The degree-17 generators and identities are verified below formally. -/



namespace Fermat517.C17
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
end Fermat517.C17
end

section
namespace Fermat517.C17
open Polynomial
noncomputable section
variable {R D D' S K : Type*} [CommRing R] [CommRing D] [CommRing D'] [CommRing S] [Field K]
variable {b z : D} {n i : ℕ} {E q : R[X]}
variable {ι : R →+* D} {φ : R →+* S} {l : D →+* K} {t : K}

/-- The two global possibilities at leading gap 9, truncated at order 28. -/
def Word (b z : D) : Prop :=
  ∃ a y : D, (a=b^2+b^6+b^10 ∨ a=b^2+b^6) ∧ b^28 ∣ z-(1+2*a)*y^2

theorem Word.map (h : Word b z) (f : D →+* D') : Word (f b) (f z) := by
  obtain ⟨a,y,ha,hd⟩ := h
  refine ⟨f a, f y,?_,?_⟩
  · rcases ha with rfl|rfl <;> simp only [map_add,map_pow] <;> tauto
  · simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat] using map_dvd f hd

theorem Word.mul_square (h : Word b z) (x : D) : Word b (z*x^2) := by
  obtain ⟨a,y,ha,w,hw⟩ := h
  refine ⟨a,y*x,ha,w*x^2,?_⟩
  linear_combination x^2 * hw

def Profile (φ : R →+* S) (n : ℕ) (q E : R[X]) : Prop :=
  ∃ T : R[X], (T=X^4+X^2+1 ∨ T=X^4+X^2) ∧
    ∀ j, n ≤ j → ((E*X^5-q*T).map φ).coeff j = 0

private theorem check_word (h : Word b z) (ι : R →+* D) :
    ∃ T : R[X], (T=X^4+X^2+1 ∨ T=X^4+X^2) ∧
      T.natDegree ≤ 5 ∧ ∃ a y d, b^28 ∣ z-(1+2*a)*y^2 ∧ weighted ι b 5 T = a+2*d := by
  obtain ⟨a,y,ha,hd⟩ := h
  rcases ha with rfl|rfl
  · refine ⟨X^4+X^2+1,Or.inl rfl,by compute_degree!,_,y,312*b^2+12*b^6,hd,?_⟩
    norm_num [weighted,Finset.sum_range_succ,coeff_add,coeff_X_pow,coeff_one]
    ring
  · refine ⟨X^4+X^2,Or.inr rfl,by compute_degree!,_,y,312*b^2+12*b^6,hd,?_⟩
    norm_num [weighted,Finset.sum_range_succ,coeff_add,coeff_X_pow]
    ring

private theorem weighted_difference (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n) {T : R[X]} (hT : T.natDegree ≤ 5)
    (ι : R →+* D) :
    weighted ι b (n+5) (E*X^5-q*T) =
      (-5)^5*weighted ι b n E-weighted ι b n q*weighted ι b 5 T := by
  have hX : (X^5 : R[X]).natDegree ≤ 5 := by compute_degree!
  have hd : (E*X^5-q*T).natDegree ≤ n+5 := natDegree_sub_le _ _ |>.trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hE hX))
       (natDegree_mul_le.trans (Nat.add_le_add hq hT)))
  apply hl
  rw [weighted_eval _ _ _ ht hd,map_sub,map_mul,map_mul,weighted_eval _ _ _ ht hE,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hT,map_pow,map_neg,map_ofNat,
    eval₂_sub,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_X,mul_add,pow_add,← ht]
  ring

private theorem zero_top [IsDomain D] (h : Dyadic ι φ b) {f : R[X]}
    (hf : f.natDegree ≤ n+5) {x y : D}
    (he : b^28 ∣ x^2+2*weighted ι b (n+5) f-y^2) :
    ∀ j, n ≤ j → (f.map φ).coeff j = 0 := by
  intro j hj
  by_contra ha
  have hm : (f.map φ).natDegree ≤ n+5 := natDegree_map_le.trans hf
  have hm' := le_natDegree_of_ne_zero ha
  have hn : f.map φ ≠ 0 := fun hh => ha (by rw [hh,coeff_zero])
  let i := n+5-(f.map φ).natDegree
  have hi : i ≤ 5 := by unfold i;omega
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n+5) (i:=i) (by omega) hn (by unfold i;omega)
  have hg : Gap b (8+i) (x^2+2*weighted ι b (n+5) f) := by
    refine ⟨x,d,?_,hnd⟩
    rw [hd,←h.two,←mul_assoc,←pow_add,show 17+2*i=2*(8+i)+1 by omega]
  have hdv : b^(2*(8+i)+2) ∣ y^2-(x^2+2*weighted ι b (n+5) f) :=
    (pow_dvd_pow b (show 2*(8+i)+2 ≤ 28 by omega)).trans (by rw [←neg_sub];exact dvd_neg.mpr he)
  exact (hg.shift hdv).no_square h.prime h.two (by omega) y rfl

theorem Dyadic.word_profile [IsDomain D] (h : Dyadic ι φ b)
    (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n) {x : D}
    (hz : weighted ι b n q=x^2+2*weighted ι b n E) (hw : Word b (weighted ι b n q)) :
    Profile φ n q E := by
  obtain ⟨T,hc,hT,a,y,d,hw',ht'⟩ := check_word hw ι
  have hX : (X^5 : R[X]).natDegree ≤ 5 := by compute_degree!
  have hd : (E*X^5-q*T).natDegree ≤ n+5 := natDegree_sub_le _ _ |>.trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hE hX))
      (natDegree_mul_le.trans (Nat.add_le_add hq hT)))
  refine ⟨T,hc,zero_top h hd (x:=x) (y:=y) ?_⟩
  rw [weighted_difference hl ht hq hE hT,ht']
  have h4 : b^28 ∣ (4:D) := by
    rw [show (4:D)=2^2 by ring,←h.two,←pow_mul]
    exact pow_dvd_pow b (by decide)
  have heq :
      x^2+2*((-5)^5*weighted ι b n E-weighted ι b n q*(a+2*d))-y^2 =
      (weighted ι b n q-(1+2*a)*y^2)*(1-2*a)+
      4*(-1563*weighted ι b n E-weighted ι b n q*d-a^2*y^2) := by
    rw [hz];ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left hw' _) (dvd_mul_of_dvd_left h4 _)

end
end Fermat517.C17
end
