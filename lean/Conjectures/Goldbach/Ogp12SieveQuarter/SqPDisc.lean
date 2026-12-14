import Conjectures.Goldbach.Ogp12SieveQuarter.SqPCrt
import Conjectures.Goldbach.Ogp12SieveShift.SsPCount

/-!
SPDX-License-Identifier: Apache-2.0
The finite expansion follows the proof of SRay.disc_iter in
Conjectures.Goldbach.Ogp12SieveShift.SsPRays, with a fixed mod-eight condition.
-/

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
namespace QRay
open SRay Finset GaussianChen
open scoped Classical
noncomputable section
variable {p X : ℕ} {S : Finset ℕ}

def joint (S : Finset ℕ) (f : Tests) (x : GMod (mod8G S)) : Prop :=
  condition S f (proj S x) ∧ band8 (pt8 S x)

lemma joint_unit (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p))
    (f : Tests) (x : GMod (mod8G S)) (hx : joint S f x) : IsUnit x :=
  unit_glue hs h x (cond_unit hs f _ hx.1) (band_unit _ hx.2)

lemma joint_mul (hs : ∀ p ∈ S, Nat.Prime p)
    (f : Tests) (hf : ∀ p ∈ S, Simple (f p)) (x y z t : GMod (mod8G S))
    (hx : joint S f x) (hy : joint S f y) (hz : joint S f z) (h : x*y = z*t) :
    joint S f t :=
  ⟨cond_mul hs f hf _ _ _ _ hx.1 hy.1 hz.1 (by rw [← map_mul,h,map_mul]),
    band_mul _ _ _ _ hx.2 hy.2 hz.2 (by rw [← pt8_mul,h,pt8_mul])⟩

lemma joint_ratio (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p))
    (X : ℕ) (f : Tests) :
    4 * gTheta X * (Nat.card {u : (GMod (mod8G S))ˣ // joint S f u.val} : ℝ) /
      (Nat.card (GMod (mod8G S))ˣ : ℝ) = gTheta X * ∏ p ∈ S, frac (f p) := by
  unfold joint
  rw [parts_card hs h (condition S f) band8 band_unit,band8_card,QRay.all_card hs h,
    Nat.cast_mul,Nat.cast_mul,cond_card hs,SRay.all_card hs]
  simp only [frac,prod_div_distrib]
  push_cast
  rw [div_eq_mul_inv, mul_inv_rev,div_eq_mul_inv]
  ring

def quarter (X : ℕ) : Finset GaussianInt :=
  (gPrimeBall X).filter (fun w => ¬ (2:ℤ) ∣ w.re ∧ gnorm w % 8 = 5)

def mass8 (X : ℕ) (S : Finset ℕ) (f : Tests) : ℝ :=
  ∑ w ∈ quarter X, Real.log (gnorm w : ℝ) * ∏ p ∈ S, select (f p) (pt p w)

def disc8 (X : ℕ) (S : Finset ℕ) (f : Tests) : ℝ :=
  mass8 X S f - gTheta X*(∏ p ∈ S, frac (f p))

lemma mass8_eq (X : ℕ) (S : Finset ℕ) (f : Tests) :
    mass8 X S f = ∑ w ∈ (quarter X).filter
      (fun w => ∀ p ∈ S, nrm (pt p w) ≠ 0 ∧ f p (pt p w)), Real.log (gnorm w : ℝ) := by
  rw [mass8,sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · next h =>
    have h' : (∏ p ∈ S, select (f p) (pt p w)) = 1 :=
      prod_eq_one (fun p hp => ite_eq_left (h p hp))
    rw [h',mul_one]
  · next h =>
    push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    have hz : select (f p) (pt p w) = 0 := by
      apply ite_eq_right
      exact fun t => hp' t.1 t.2
    rw [prod_eq_zero hp hz,mul_zero]

lemma disc8_expand (hs : ∀ p ∈ S, Nat.Prime p) (hp : p ∈ S) (f : Tests)
    {A B C : Pair p → Prop}
    (h : ∀ x, select (f p) x = select A x + select B x - select C x) :
    disc8 X S f = disc8 X S (Function.update f p A) + disc8 X S (Function.update f p B) -
      disc8 X S (Function.update f p C) := by
  have hm : mass8 X S f = mass8 X S (Function.update f p A) + mass8 X S (Function.update f p B) -
      mass8 X S (Function.update f p C) := by
    unfold mass8
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    have he := prod_expand hp f (fun q T => select T (pt q w)) (A:=A) (B:=B) (C:=C) (h _)
    rw [he,mul_sub,mul_add]
  have he := prod_expand hp f (fun _ T => frac T) (A:=A) (B:=B) (C:=C) (frac_expand (hs p hp) h)
  unfold disc8
  rw [hm,he]
  ring

lemma disc8_iter (hs : ∀ p ∈ S, Nat.Prime p) {V : ℝ}
    (h : ∀ f : Tests, (∀ p ∈ S, Simple (f p)) → |disc8 X S f| ≤ V)
    (R : Finset ℕ) (hr : R ⊆ S) (f : Tests)
    (hm : ∀ p ∈ R, Mix (f p)) (h₀ : ∀ p ∈ S, p ∉ R → Simple (f p)) :
    |disc8 X S f| ≤ 3^R.card * V := by
  induction R using Finset.induction_on generalizing f with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    exact h _ (fun p hp => h₀ p hp (notMem_empty _))
  | @insert p R hp ih =>
    have hps := hr (mem_insert_self _ _)
    obtain ⟨A,B,C,hA,hB,hC,hf⟩ := hm p (mem_insert_self _ _)
    have hi (D : Pair p → Prop) (hD : Simple D) :
        |disc8 X S (Function.update f p D)| ≤ 3^R.card * V := by
      apply ih (fun q hq => hr (mem_insert_of_mem hq))
      · intro q hq
        have hqp : q ≠ p := by rintro rfl; contradiction
        rw [Function.update_of_ne hqp]
        exact hm q (mem_insert_of_mem hq)
      · intro q hq hqr
        by_cases hqp : q = p
        · subst q; rw [Function.update_self]; exact hD
        · rw [Function.update_of_ne hqp]
          exact h₀ q hq (by simp [hqp,hqr])
    rw [disc8_expand hs hps f hf,card_insert_of_notMem hp,pow_succ',mul_assoc]
    exact abs_three (hi A hA) (hi B hB) (hi C hC)

lemma disc8_mix (hs : ∀ p ∈ S, Nat.Prime p) {V : ℝ}
    (h : ∀ f : Tests, (∀ p ∈ S, Simple (f p)) → |disc8 X S f| ≤ V)
    (f : Tests) (hm : ∀ p ∈ S, Mix (f p)) : |disc8 X S f| ≤ 3^S.card * V :=
  disc8_iter hs h S (Subset.refl _) f hm (fun _ hp h => (h hp).elim)

lemma joint_mass (hs : ∀ p ∈ S, Nat.Prime p) (X : ℕ) (f : Tests) :
    (∑ w ∈ (gPrimeBall X).filter (fun w => joint S f (gModMk (mod8G S) w)),
      Real.log (gnorm w:ℝ)) = mass8 X S f := by
  rw [mass8_eq,quarter,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro w _
  rw [joint,proj_mk,pt8_mk,band_pt,and_comm]
  simp only [condition,lift_mk hs,Subtype.forall]

end
end QRay
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
