import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6FiniteCore
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp

open Polynomial
open scoped ComplexConjugate

namespace AR.MX6

noncomputable def numPoly (l : List ℂ) : Polynomial ℂ :=
  (l.map fun a => Polynomial.X-Polynomial.C a).prod

noncomputable def denPoly (l : List ℂ) : Polynomial ℂ :=
  (l.map fun a => 1-Polynomial.C (conj a)*Polynomial.X).prod

theorem linear_coprime (a b c d : ℂ) (h : a*d-b*c ≠ 0) :
    IsCoprime (C a*X+C b) (C c*X+C d) := by
  let u := -c/(a*d-b*c)
  let v := a/(a*d-b*c)
  have hx : u*a+v*c=0 := by dsimp [u,v]; field_simp; ring
  have hc : u*b+v*d=1 := by
    dsimp [u,v]
    calc
      _ = (a*d-b*c)/(a*d-b*c) := by ring
      _ = 1 := div_self h
  refine ⟨C u, C v, ?_⟩
  calc
    _ = C (u*a+v*c)*X+C (u*b+v*d) := by simp only [map_add, map_mul]; ring
    _ = 1 := by rw [hx,hc]; simp

theorem inside_outside_coprime {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    IsCoprime (X-C a) (1-C (conj b)*X) := by
  have hnorm : ‖a*conj b‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)).trans_lt (by simpa using hb)
  have hne : 1-a*conj b ≠ 0 := by
    intro hh
    have he := sub_eq_zero.mp hh
    rw [← he, norm_one] at hnorm
    exact (lt_irrefl _ hnorm)
  have h := linear_coprime 1 (-a) (-conj b) 1 (by simpa using hne)
  simpa only [map_one, one_mul, map_neg, map_one, mul_one, sub_eq_add_neg,
    neg_mul, add_comm] using h

theorem denominator_coprime {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (1-C (conj a)*X) (1-C (conj b)*X) := by
  have hne : -conj a*1-1*(-conj b) ≠ 0 := by
    intro h
    have he : conj a = conj b := by linear_combination -h
    exact hab (starRingEnd ℂ |>.injective he)
  have h := linear_coprime (-conj a) 1 (-conj b) 1 hne
  simpa only [map_neg, map_one, sub_eq_add_neg, neg_mul, add_comm] using h

theorem list_product_coprime_right {R : Type*} [CommSemiring R] {β : Type*}
    (x : R) (g : β → R) (r : List β) (h : ∀ b ∈ r, IsCoprime x (g b)) :
    IsCoprime x (r.map g).prod := by
  induction r with
  | nil => simpa using (isCoprime_one_right : IsCoprime x (1:R))
  | cons b r ih =>
    exact (h b (by simp)).mul_right (ih (fun c hc => h c (by simp [hc])))

theorem list_product_coprime {R : Type*} [CommSemiring R]
    {α β : Type*} (f : α → R) (g : β → R) (l : List α) (r : List β)
    (h : ∀ a ∈ l, ∀ b ∈ r, IsCoprime (f a) (g b)) :
    IsCoprime (l.map f).prod (r.map g).prod := by
  induction l with
  | nil => simpa using (isCoprime_one_left : IsCoprime (1:R) (r.map g).prod)
  | cons a l ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    have hh := list_product_coprime_right (f a) g r (h a (by simp))
    simpa using hh.mul_left ht

theorem disjoint_cross_coprime (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (hd : ∀ a ∈ l, a ∉ r) :
    IsCoprime (numPoly l*denPoly r) (denPoly l*numPoly r) := by
  have hnd (s t : List ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1) (ht : ∀ a ∈ t, ‖a‖ < 1) :
      IsCoprime (numPoly s) (denPoly t) :=
    list_product_coprime _ _ s t (fun a ha b hb => inside_outside_coprime (hs a ha) (ht b hb))
  have hnn : IsCoprime (numPoly l) (numPoly r) := by
    apply list_product_coprime
    intro a ha b hb
    apply isCoprime_X_sub_C_of_isUnit_sub
    apply IsUnit.mk0
    exact sub_ne_zero.mpr (fun he => hd a ha (he ▸ hb))
  have hdd : IsCoprime (denPoly r) (denPoly l) := by
    apply list_product_coprime
    intro b hb a ha
    exact denominator_coprime (fun he => hd a ha (he ▸ hb))
  exact ((hnd l l hl hl).mul_right hnn).mul_left
    (hdd.mul_right (hnd r r hr hr).symm)

theorem numPoly_ne_zero (l : List ℂ) : numPoly l ≠ 0 := by
  induction l with
  | nil => simp [numPoly]
  | cons a l ih => simpa [numPoly] using mul_ne_zero (X_sub_C_ne_zero a) ih

theorem denPoly_ne_zero (l : List ℂ) : denPoly l ≠ 0 := by
  have hh : (denPoly l).coeff 0 = 1 := by
    induction l with
    | nil => simp [denPoly]
    | cons a l ih => simpa [denPoly] using ih
  intro h
  rw [h] at hh
  simpa using hh

theorem disjoint_common_polynomial (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (hd : ∀ a ∈ l, a ∉ r) (p q : Polynomial ℂ)
    (he : denPoly l*numPoly r*p = numPoly l*denPoly r*q) :
    ∃ H : Polynomial ℂ, p=numPoly l*denPoly r*H ∧ q=denPoly l*numPoly r*H := by
  let A := numPoly l*denPoly r
  let B := denPoly l*numPoly r
  have hc : IsCoprime A B := disjoint_cross_coprime l r hl hr hd
  have hn : A ≠ 0 := mul_ne_zero (numPoly_ne_zero l) (denPoly_ne_zero r)
  have hp : A ∣ p := hc.dvd_of_dvd_mul_left ⟨q, he⟩
  obtain ⟨H, hH⟩ := hp
  refine ⟨H, hH, ?_⟩
  apply (mul_left_cancel₀ hn)
  calc
    A*q = B*p := he.symm
    _ = A*(B*H) := by rw [hH]; ring

@[simp] theorem numPoly_cons (a : ℂ) (l : List ℂ) :
    numPoly (a::l) = (X-C a)*numPoly l := by simp [numPoly]

@[simp] theorem denPoly_cons (a : ℂ) (l : List ℂ) :
    denPoly (a::l) = (1-C (conj a)*X)*denPoly l := by simp [denPoly]

theorem reduce_common_roots (l r : List ℂ) (p q : Polynomial ℂ)
    (he : denPoly l*numPoly r*p = numPoly l*denPoly r*q) :
    ∃ u v : List ℂ, u ⊆ l ∧ v ⊆ r ∧ u.length+v.length ≤ l.length+r.length ∧
      (∀ a ∈ u, a ∉ v) ∧ denPoly u*numPoly v*p = numPoly u*denPoly v*q := by
  classical
  induction l generalizing r p q with
  | nil => exact ⟨[], r, by simp, by simp, le_rfl, by simp, he⟩
  | cons a l ih =>
    by_cases ha : a ∈ r
    · have hn : numPoly r = (X-C a)*numPoly (r.erase a) :=
        (List.prod_map_erase (fun b : ℂ => X-C b) ha).symm
      have hd : denPoly r = (1-C (conj a)*X)*denPoly (r.erase a) :=
        (List.prod_map_erase (fun b : ℂ => 1-C (conj b)*X) ha).symm
      have hne : (X-C a)*(1-C (conj a)*X) ≠ 0 := by
        apply mul_ne_zero (X_sub_C_ne_zero a)
        simpa [denPoly] using denPoly_ne_zero [a]
      have he0 : denPoly l*numPoly (r.erase a)*p = numPoly l*denPoly (r.erase a)*q := by
        apply mul_left_cancel₀ hne
        rw [denPoly_cons, numPoly_cons, hn, hd] at he
        linear_combination he
      obtain ⟨u,v,hu,hv,hlen,hdj,hrel⟩ := ih (r.erase a) p q he0
      refine ⟨u,v,?_,?_,?_,hdj,hrel⟩
      · intro b hb
        exact List.mem_cons_of_mem a (hu hb)
      · intro b hb
        exact List.mem_of_mem_erase (hv hb)
      · have hh := List.length_erase_add_one ha
        simp only [List.length_cons]
        omega
    · have he0 : denPoly l*numPoly r*((1-C (conj a)*X)*p) =
          numPoly l*denPoly r*((X-C a)*q) := by
        rw [denPoly_cons, numPoly_cons] at he
        linear_combination he
      obtain ⟨u,v,hu,hv,hlen,hdj,hrel⟩ := ih r _ _ he0
      refine ⟨a::u,v,?_,hv,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · exact List.mem_cons_of_mem a (hu hb)
      · simp only [List.length_cons]
        omega
      · intro b hb hvb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha (hv hvb)
        · exact hdj b hb hvb
      · rw [denPoly_cons, numPoly_cons]
        linear_combination hrel

theorem common_factor_after_reduction (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (p q : Polynomial ℂ)
    (he : denPoly l*numPoly r*p = numPoly l*denPoly r*q) :
    ∃ u v : List ℂ, ∃ H : Polynomial ℂ,
      u.length+v.length ≤ l.length+r.length ∧
      (∀ a ∈ u, ‖a‖ < 1) ∧ (∀ a ∈ v, ‖a‖ < 1) ∧
      p=numPoly u*denPoly v*H ∧ q=denPoly u*numPoly v*H := by
  obtain ⟨u,v,hu,hv,hlen,hdj,hrel⟩ := reduce_common_roots l r p q he
  have huu : ∀ a ∈ u, ‖a‖ < 1 := fun a ha => hl a (hu ha)
  have hvv : ∀ a ∈ v, ‖a‖ < 1 := fun a ha => hr a (hv ha)
  obtain ⟨H,hp,hq⟩ := disjoint_common_polynomial u v huu hvv hdj p q hrel
  exact ⟨u,v,H,hlen,huu,hvv,hp,hq⟩


end AR.MX6
