import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactLayer
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactIncidence
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleEnergyPartial

namespace RectangleExactResidue
open Finset RectangleQuotientControl
open scoped Classical

theorem primeDilateFiber_le_two (A : Finset ℕ) (D : Finset ℤ) {K : ℕ}
    (hK : 0 < K) (hA : ∀ a ∈ A, a.Prime ∧ K ≤ a) {x : ℤ}
    (hx : x ≠ 0) (hsmall : x.natAbs < K^3) :
    ((A.product D).filter (fun t => (t.1 : ℤ) * t.2 = x)).card ≤ 2 := by
  classical
  let S := (A.product D).filter (fun t => (t.1 : ℤ) * t.2 = x)
  let P := A.filter (fun a => a ∣ x.natAbs)
  have hc : S.card ≤ P.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro u hu
      obtain ⟨hm,he⟩ := mem_filter.mp (show u ∈ S from hu)
      have hdiv : (u.1 : ℤ) ∣ x := ⟨u.2, he.symm⟩
      apply mem_filter.mpr
      exact ⟨(mem_product.mp hm).1, by simpa using Int.natAbs_dvd_natAbs.mpr hdiv⟩
    · intro u hu v hv heq
      have hu' := mem_filter.mp (show u ∈ S from hu)
      have hv' := (mem_filter.mp (show v ∈ S from hv)).2
      change u.1 = v.1 at heq
      have ha := (hA u.1 (mem_product.mp hu'.1).1).1.ne_zero
      have ha' : (u.1 : ℤ) ≠ 0 := by exact_mod_cast ha
      have hs := hu'.2.trans hv'.symm
      rw [← heq] at hs
      exact Prod.ext heq (mul_left_cancel₀ ha' hs)
  refine hc.trans (RectangleEnergyLocal.large_prime_divisors_le_two P hK (Int.natAbs_pos.mpr hx) hsmall ?_)
  intro a ha
  have hp := mem_filter.mp ha
  exact ⟨(hA _ hp.1).1,(hA _ hp.1).2,hp.2⟩

def mass (V : Finset ℤ) (a r : ℤ) : ℕ :=
  (V.filter (fun y => y % a = r)).card

def tier (V : Finset ℤ) (a : ℤ) (T : ℕ) : Finset ℤ :=
  (V.image (fun y => y % a)).filter (fun r => r ≠ 0 ∧ T  ≤  mass V a r ∧ mass V a r  <  2*T)

theorem sum_mass_le (V : Finset ℤ) (a : ℤ) (C : Finset ℤ) :
    (∑ r ∈ C, mass V a r)  ≤  V.card := by
  unfold mass
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

theorem tier_budget (V : Finset ℤ) (A : Finset ℤ) (T M : ℕ)
    (hA : A.card  ≤  M) (hV : V.card  ≤  M^2) :
    T*(∑ a ∈ A,(tier V a T).card)  ≤  M^3 := by
  rw [Finset.mul_sum]
  calc
    _  ≤  ∑ a ∈ A, V.card := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hh : T*(tier V a T).card  ≤  ∑ r ∈ tier V a T,mass V a r := by
        have hsum : (∑ r ∈ tier V a T,T) ≤ ∑ r ∈ tier V a T,mass V a r :=
          Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.2.1
        simpa [Nat.mul_comm] using hsum
      exact hh.trans (sum_mass_le V a _)
    _ = A.card * V.card := by simp
    _  ≤  M*M^2 := Nat.mul_le_mul hA hV
    _ = _ := by ring

theorem tier_range (V : Finset ℤ) {a r : ℤ} {T : ℕ} (ha : 0 < a)
    (hr : r∈tier V a T) : 0  ≤  r ∧ r  <  a := by
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
  exact ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩

def dilate (z : ℕ × ℤ) : ℤ := (z.1:ℤ)*z.2

def index (a : ℤ) (z : ℕ × ℤ) : ℤ := -((-dilate z)/a)


theorem class_budget {K : ℕ} (P : Finset ℕ) (H B V : Finset ℤ) (S : Finset (ℕ×ℤ))
    (a r : ℤ) (C : ℕ) (hK : 0 < K) (ha : 0 < a) (hr0 : 0 ≤ r) (hr : r < a)
    (hP : ∀ p∈P,p.Prime ∧ K ≤ p) (hS : S ⊆ P.product H)
    (hrS : ∀ z∈S, (-dilate z) % a=r)
    (hd : ∀ z∈S, dilate z ≠ 0 ∧ (dilate z).natAbs < K^3)
    (hB : ∀ U D : Finset ℤ, (∑ d∈D, ((addRow B U d).card)^3) ≤ C*U.card^2) :
    (∑ z∈S, ((row B V a (dilate z)).card)^3)  ≤  2*C*(mass V a r)^2 := by
  let D := S.image (index a)
  have eq (z : ℕ×ℤ) (hz : z∈S) : dilate z=a*(index a z)-r := by
    have hh := key_quotient (a:=a) (D:=dilate z)
    rw [hrS z hz] at hh
    exact hh
  have hf (d : ℤ) (hdD : d∈D) : (S.filter (fun z => index a z=d)).card ≤ 2 := by
    obtain ⟨z,hz,hdz⟩ := Finset.mem_image.mp hdD
    have hz' : dilate z=a*d-r := by rw [eq z hz,hdz]
    have hh := hd z hz
    rw [hz'] at hh
    have hs : S.filter (fun w => index a w=d) ⊆ (P.product H).filter
        (fun w => (w.1:ℤ)*w.2=a*d-r) := by
      intro w hw
      obtain ⟨hw,hw'⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hS hw,?_⟩
      change dilate w=a*d-r
      rw [eq w hw,hw']
    exact (Finset.card_le_card hs).trans
      (primeDilateFiber_le_two P H hK hP hh.1 hh.2)
  have hsum := RectangleExactLayer.fiber_weight_bound S D (index a)
    (fun z => ((row B V a (dilate z)).card)^3)
    (fun d => ((row B V a (a*d-r)).card)^3) 2
    (fun z hz => Finset.mem_image_of_mem _ hz)
    (fun z hz => by rw [eq z hz]) hf
  calc
    _  ≤  2*∑ d∈D, ((row B V a (a*d-r)).card)^3 := hsum
    _  ≤  2*(C*(mass V a r)^2) := Nat.mul_le_mul_left _
      (control_per_class B V ha hr0 hr D C hB)
    _ = _ := by ring


theorem cubic_tier_budget {K : ℕ} (A B V H : Finset ℤ) (P : Finset ℕ) (T C M : ℕ)
    (S : ℤ → ℤ → Finset (ℕ×ℤ)) (hK : 0 < K) (hA : ∀ a∈A,0 < a)
    (hMA : A.card ≤ M) (hMV : V.card ≤ M^2) (hP : ∀ p∈P,p.Prime ∧ K ≤ p)
    (hS : ∀ a∈A,∀ r∈tier V a T,S a r ⊆ P.product H)
    (hrS : ∀ a∈A,∀ r∈tier V a T,∀ z∈S a r,(-dilate z) % a=r)
    (hd : ∀ a∈A,∀ r∈tier V a T,∀ z∈S a r,dilate z ≠ 0 ∧ (dilate z).natAbs < K^3)
    (hB : ∀ U D : Finset ℤ, (∑ d∈D, ((addRow B U d).card)^3) ≤ C*U.card^2) :
    (∑ a∈A, ∑ r∈tier V a T, ∑ z∈S a r, ((row B V a (dilate z)).card)^3)  ≤ 
      4*C*T*M^3 := by
  calc
    _  ≤  ∑ a∈A, ∑ r∈tier V a T, 2*C*(mass V a r)^2 := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hr0,hra⟩ := tier_range V (hA a ha) hr
      exact class_budget P H B V (S a r) a r C hK (hA a ha) hr0 hra hP
        (hS a ha r hr) (hrS a ha r hr) (hd a ha r hr) hB
    _  ≤  ∑ a∈A, ∑ r∈tier V a T, (4*C*T)*mass V a r := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun r hr => ?_
      have h := (Finset.mem_filter.mp hr).2.2.2.le
      calc
        _ = (2*C*mass V a r)*mass V a r := by ring
        _  ≤  (2*C*(2*T))*mass V a r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = _ := by ring
    _ = (4*C*T)*∑ a∈A, ∑ r∈tier V a T, mass V a r := by
      simp only [Finset.mul_sum]
    _  ≤  _ := by
      apply Nat.mul_le_mul_left
      calc
        _  ≤  ∑ a∈A, V.card := Finset.sum_le_sum fun a _ => sum_mass_le V a _
        _ = A.card*V.card := by simp
        _  ≤  M*M^2 := Nat.mul_le_mul hMA hMV
        _ = _ := by ring

end RectangleExactResidue
