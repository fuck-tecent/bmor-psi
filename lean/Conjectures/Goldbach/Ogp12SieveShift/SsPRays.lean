import Conjectures.Goldbach.Ogp12SieveShift.SsPCrt
import Conjectures.Goldbach.Ogp12SieveShift.SsLocal

/-!
SPDX-License-Identifier: Apache-2.0

Local density calculations for the shifted sieve.
The finite range conversion in `range_mod` and the prime density simplification
in `local_away` adapt the Goldbach-Proofs modules
`Conjectures.Goldbach.Ogp12ErdosTotal.EkConic` (FiDiag.rangeZ) and
`Conjectures.Goldbach.Ogp12ErdosTotal.EkLocalDensity` (law_prime).
-/

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SRay
open Finset GaussianChen Ogp12ErdosTotal_aux
open scoped Classical
noncomputable section

variable {p : ℕ}

def select (F : Pair p → Prop) (x : Pair p) : ℝ :=
  if nrm x ≠ 0 ∧ F x then 1 else 0

def num (F : Pair p → Prop) : ℝ := Nat.card {x : Pair p // nrm x ≠ 0 ∧ F x}

def frac (F : Pair p → Prop) := num F / num (fun _ : Pair p => True)

def axis (x : Pair p) : Prop := x.1 = 0
def level (c : ℤ) (x : Pair p) : Prop := nrm x = c
def both (c : ℤ) (x : Pair p) : Prop := axis x ∧ level c x
def away (c : ℤ) (x : Pair p) : Prop := ¬ axis x ∧ level c x

lemma num_sum [NeZero p] (F : Pair p → Prop) :
    num F = ∑ x : Pair p, select F x := by
  rw [num,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [select,sum_boole]

lemma range_mod [NeZero p] (f : ZMod p → ℝ) :
    (∑ i ∈ range p, f i) = ∑ i : ZMod p, f i := by
  refine sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
  · intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩

lemma root_signal [NeZero p] : (roots p : ℝ) =
    ∑ y : ZMod p, if 1+y^2 = 0 then (1 : ℝ) else 0 := by
  rw [← range_mod (fun y : ZMod p => if 1+y^2 = 0 then (1:ℝ) else 0),roots,←sum_boole]
  apply sum_congr rfl
  intro i _
  have h : form 1 i % p = 0 ↔ 1+(i:ZMod p)^2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff]
    simp [form]
  simp only [h]

lemma nz_signal [NeZero p] :
    (∑ x : ZMod p, if x ≠ 0 then (1:ℝ) else 0) = (p:ℝ)-1 := by
  have e (x : ZMod p) :
      (if x ≠ 0 then (1:ℝ) else 0) = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [hx]
  simp only [e,sum_sub_distrib]
  simp [ZMod.card]

lemma axis_num [Fact p.Prime] :
    num (@axis p) = (p:ℝ)-1 := by
  rw [num_sum,Fintype.sum_prod_type,← nz_signal,sum_eq_single 0]
  · apply sum_congr rfl
    intro y _
    simp [select,nrm,axis]
  · intro x _ hx
    simp [select,axis,hx]
  · simp

lemma base_signal [NeZero p] :
    (∑ y : ZMod p, if 1+y^2 ≠ 0 then (1 : ℝ) else 0) = (p:ℝ)-roots p := by
  have e (y : ZMod p) :
      (if 1+y^2 ≠ 0 then (1:ℝ) else 0) = 1 - (if 1+y^2 = 0 then 1 else 0) := by
    by_cases h : 1+y^2 = 0 <;> simp [h]
  simp only [e,sum_sub_distrib,← root_signal]
  simp [ZMod.card]

lemma row [Fact p.Prime] (x : ZMod p) (hx : x ≠ 0) :
    (∑ y : ZMod p, select (fun _ => True) (x,y)) = (p:ℝ) - roots p := by
  rw [← base_signal]
  let e := Equiv.mulLeft₀ x hx
  rw [← Equiv.sum_comp e (fun y : ZMod p => select (fun _ => True) (x,y))]
  apply sum_congr rfl
  intro y _
  have he : e y = x*y := rfl
  have hm : nrm (x,e y) = x^2 * (1+y^2) := by rw [he]; simp only [nrm]; ring
  simp [select,hm,hx]

lemma all_num [Fact p.Prime] (hp : p.Prime) :
    num (fun _ : Pair p => True) = ((p:ℝ)-1) * ((p:ℝ) - ZMod.χ₄ p) := by
  have hr : (roots p : ℝ) = (ZMod.χ₄ p : ℝ)+1 := by exact_mod_cast roots_eq hp
  have e (x : ZMod p) : (∑ y : ZMod p, select (fun _ => True) (x,y)) =
      (∑ y : ZMod p, select axis (x,y)) +
        (if x ≠ 0 then 1 else 0) * ((p:ℝ) - roots p) := by
    by_cases hx : x = 0
    · subst x; simp [select,axis]
    · rw [row x hx]
      simp [select,axis,hx]
  rw [num_sum,Fintype.sum_prod_type]
  simp_rw [e]
  rw [sum_add_distrib,← sum_mul,nz_signal,← Fintype.sum_prod_type,← num_sum,axis_num,hr]
  ring

lemma local_axis (hp : p.Prime) : frac (@axis p) = ssH0 p := by
  let : Fact p.Prime := ⟨hp⟩
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₁ := sub_pos.mpr hp'
  have h₂ : 0 < (p:ℝ) - ZMod.χ₄ p := by linarith [(ssChi p).2]
  rw [frac,axis_num,all_num hp,ssH0]
  field_simp

lemma cast_res (hp : p.Prime) (c : ℤ) : (ssRes c p : ZMod p) = c := by
  rw [← Int.cast_natCast,ssRes_cast c hp.pos]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq _ _)

lemma conic_signal [Fact p.Prime] (hp : p.Prime) (c : ℤ) :
    (conic p (ssRes c p) : ℝ) =
      ∑ x : Pair p, if away c x then (1:ℝ) else 0 := by
  let f : Pair p → ℝ := fun x => if away c x then 1 else 0
  have e (i j : ℕ) : (i.Coprime p ∧ form i j % p = ssRes c p % p) ↔
      away c ((i : ZMod p), (j : ZMod p)) := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,
      ← ZMod.natCast_eq_natCast_iff',cast_res hp]
    simp [away,axis,level,nrm,form]
  change _ = ∑ x : Pair p, f x
  rw [conic,← sum_boole,sum_product,Fintype.sum_prod_type]
  rw [← range_mod (fun i : ZMod p => ∑ j : ZMod p, f (i,j))]
  apply sum_congr rfl
  intro i _
  rw [← range_mod (fun j : ZMod p => f (i,j))]
  apply sum_congr rfl
  intro j _
  simp only [e,f]

lemma local_away (hp : p.Prime) (c : ℤ) (hc : Even c) :
    frac (@away p c) = (1 - ssH0 p) * ssG c p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [ssG_law hc hp]
  by_cases h : (ssRes c p).Coprime p
  · have hne : (c : ZMod p) ≠ 0 := by
      rw [← cast_res hp c,ne_eq,ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp h.symm
    have he : num (@away p c) = conic p (ssRes c p) := by
      rw [num_sum,conic_signal hp]
      apply sum_congr rfl
      intro x _
      by_cases hx : away c x
      · have h₁ : nrm x ≠ 0 := hx.2.trans_ne hne
        simp [select,hx,h₁]
      · simp [select,hx]
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have h₀ := psi_one.1
    have h₁ := sub_pos.mpr hp'
    have h₂ : 0 < (p:ℝ) - ZMod.χ₄ p := by linarith [(ssChi p).2]
    have h₃ : 0 < (p:ℝ) - 1 - ZMod.χ₄ p := by
      by_cases ht : p = 2
      · subst p; norm_num [ZMod.χ₄_nat_eq_if_mod_four]
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
      linarith [(ssChi p).2]
    rw [frac,he,all_num hp,ssH0,law,density,ite_eq_left h,(psi_formula hp.pos).1,
      deleted,hp.primeFactors,prod_singleton,factor_eq hp,Nat.totient_prime hp,
      Nat.cast_sub hp.one_le,Nat.cast_one,
      show 1-(ZMod.χ₄ p:ℝ)/(p-1:ℝ) = ((p:ℝ)-1-ZMod.χ₄ p)/(p-1) by field_simp]
    field_simp
    ring
  · have hc0 : (c : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact not_not.mp (fun h' => h ((ssRes_coprime hp c).mpr h'))
    have he : num (@away p c) = 0 := by
      rw [num_sum]
      apply sum_eq_zero
      intro x _
      have h₁ : ¬ (nrm x ≠ 0 ∧ away c x) := fun hu => hu.1 (hu.2.2.trans hc0)
      exact ite_eq_right h₁
    rw [frac,he,law,density,ite_eq_right h,zero_div,zero_div,mul_zero]

end
end SRay
end Conjectures.Goldbach.Ogp12SieveShift_aux

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SRay
open Finset GaussianChen
open scoped Classical
noncomputable section

variable {p : ℕ} {S : Finset ℕ}

abbrev Tests := (p : ℕ) → Pair p → Prop

def Simple (F : Pair p → Prop) : Prop :=
  ∀ x y z t : Pair p, nrm z ≠ 0 → F x → F y → F z → times x y = times z t → F t

lemma simple_axis (hp : p.Prime) : Simple (@axis p) := by
  let : Fact p.Prime := ⟨hp⟩
  intro x y z t hz hx hy hz' he
  unfold axis at *
  have hi : z.2 ≠ 0 := by intro h; apply hz; simp [nrm,h,hz']
  have h := congrArg Prod.snd he
  simp [times,hx,hy,hz',hi] at h
  exact h

lemma simple_level (hp : p.Prime) (c : ℤ) : Simple (@level p c) := by
  let : Fact p.Prime := ⟨hp⟩
  intro x y z t hz hx hy hz' he
  unfold level at *
  have h := congrArg nrm he
  rw [nrm_times,nrm_times,hx,hy,← hz'] at h
  exact (mul_left_cancel₀ hz h.symm).trans hz'

lemma simple_both (hp : p.Prime) (c : ℤ) : Simple (@both p c) := by
  intro x y z t hz hx hy hz' he
  exact ⟨simple_axis hp x y z t hz hx.1 hy.1 hz'.1 he,
    simple_level hp c x y z t hz hx.2 hy.2 hz'.2 he⟩

def condition (S : Finset ℕ) (f : Tests) (x : GMod (modG S)) :=
  ∀ i : ↥S, nrm (liftPt S x i) ≠ 0 ∧ f i.val (liftPt S x i)

lemma cond_unit (hs : ∀ p ∈ S, Nat.Prime p) (f : Tests) (x : GMod (modG S))
    (h : condition S f x) : IsUnit x := (lift_unit hs x).2 (fun i => (h i).1)

lemma cond_mul (hs : ∀ p ∈ S, Nat.Prime p) (f : Tests)
    (hf : ∀ p ∈ S, Simple (f p)) (x y z t : GMod (modG S))
    (hx : condition S f x) (hy : condition S f y) (hz : condition S f z) (h : x*y = z*t) :
    condition S f t := by
  intro i
  let : Fact i.val.Prime := ⟨hs _ i.property⟩
  have he := congrArg (fun w => liftPt S w i) h
  change liftPt S (x*y) i = liftPt S (z*t) i at he
  rw [lift_mul hs,lift_mul hs] at he
  refine ⟨?_,hf _ i.property _ _ _ _ (hz i).1 (hx i).2 (hy i).2 (hz i).2 he⟩
  have hn := congrArg nrm he
  rw [nrm_times,nrm_times] at hn
  intro ht
  rw [ht,mul_zero] at hn
  exact mul_ne_zero (hx i).1 (hy i).1 hn

lemma cond_card (hs : ∀ p ∈ S, Nat.Prime p) (f : Tests) :
    (Nat.card {u : (GMod (modG S))ˣ // condition S f u.val} : ℝ) =
      ∏ p ∈ S, num (f p) := by
  let B (i : ↥S) := {x : Pair i.val // nrm x ≠ 0 ∧ f i.val x}
  let F : {u : (GMod (modG S))ˣ // condition S f u.val} → ((i : ↥S) → B i) :=
    fun u i => ⟨liftPt S u.val.val i,u.property i⟩
  have hb : Function.Bijective F := by
    constructor
    · intro u v h
      apply Subtype.ext
      apply Units.ext
      apply lift_inj hs
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro y
      obtain ⟨x,hx⟩ := (lift_bij hs).2 (fun i => (y i).val)
      have he (i : ↥S) : liftPt S x i = (y i).val := congrFun hx i
      have h : condition S f x := by
        intro i
        rw [he i]
        exact (y i).property
      have hu := cond_unit hs f x h
      refine ⟨⟨hu.unit,by rwa [hu.unit_spec]⟩,?_⟩
      funext i
      apply Subtype.ext
      change liftPt S hu.unit.val i = (y i).val
      rw [hu.unit_spec,he]
  rw [Nat.card_congr (Equiv.ofBijective F hb),Nat.card_pi,Nat.cast_prod]
  exact Finset.prod_coe_sort S (fun p => num (f p))

lemma all_card (hs : ∀ p ∈ S, Nat.Prime p) :
    (Nat.card (GMod (modG S))ˣ : ℝ) = ∏ p ∈ S, num (fun _ : Pair p => True) := by
  let f : Tests := fun _ _ => True
  have h (u : (GMod (modG S))ˣ) : condition S f u.val :=
    fun i => ⟨(lift_unit hs _).mp u.isUnit i,trivial⟩
  let e : (GMod (modG S))ˣ ≃ {u : (GMod (modG S))ˣ // condition S f u.val} :=
    ⟨fun u => ⟨u,h u⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,cond_card hs]

def mass (X : ℕ) (S : Finset ℕ) (f : Tests) : ℝ :=
  ∑ w ∈ gPrimeBall X, Real.log (gnorm w : ℝ) * ∏ p ∈ S, select (f p) (pt p w)

def disc (X : ℕ) (S : Finset ℕ) (f : Tests) : ℝ :=
  mass X S f - 4*gTheta X*(∏ p ∈ S, frac (f p))

lemma mass_eq (X : ℕ) (S : Finset ℕ) (f : Tests) :
    mass X S f = ∑ w ∈ (gPrimeBall X).filter
      (fun w => ∀ p ∈ S, nrm (pt p w) ≠ 0 ∧ f p (pt p w)), Real.log (gnorm w : ℝ) := by
  rw [mass,sum_filter]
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

lemma cond_mass (hs : ∀ p ∈ S, Nat.Prime p) (X : ℕ) (f : Tests) :
    (∑ w ∈ (gPrimeBall X).filter (fun w => condition S f (gModMk (modG S) w)),
      Real.log (gnorm w:ℝ)) = mass X S f := by
  rw [mass_eq]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro w _
  simp only [condition,lift_mk hs,Subtype.forall]

end
end SRay
end Conjectures.Goldbach.Ogp12SieveShift_aux

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SRay
open Finset GaussianChen
open scoped Classical
noncomputable section

variable {p X : ℕ} {S : Finset ℕ}

def Mix (F : Pair p → Prop) : Prop :=
  ∃ A B C : Pair p → Prop, Simple A ∧ Simple B ∧ Simple C ∧
    ∀ x, select F x = select A x + select B x - select C x

lemma frac_expand (hp : p.Prime) {F A B C : Pair p → Prop}
    (h : ∀ x, select F x = select A x + select B x - select C x) :
    frac F = frac A + frac B - frac C := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : num F = num A + num B - num C := by
    simp only [num_sum,h,sum_sub_distrib,sum_add_distrib]
  rw [frac,he,frac,frac,frac,sub_div,add_div]

lemma prod_expand (hp : p ∈ S) (f : Tests)
    (w : (q : ℕ) → (Pair q → Prop) → ℝ) {A B C : Pair p → Prop}
    (h : w p (f p) = w p A + w p B - w p C) :
    (∏ q ∈ S, w q (f q)) = (∏ q ∈ S, w q (Function.update f p A q)) +
      (∏ q ∈ S, w q (Function.update f p B q)) -
      (∏ q ∈ S, w q (Function.update f p C q)) := by
  have he (D : Pair p → Prop) :
      (∏ q ∈ S, w q (Function.update f p D q)) =
        w p D * ∏ q ∈ S.erase p, w q (f q) := by
    rw [← mul_prod_erase _ _ hp,Function.update_self]
    apply congrArg (w p D * ·)
    apply prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (mem_erase.mp hq).1]
  rw [he A,he B,he C,← mul_prod_erase _ _ hp,h,sub_mul,add_mul]

lemma disc_expand (hs : ∀ p ∈ S, Nat.Prime p) (hp : p ∈ S) (f : Tests)
    {A B C : Pair p → Prop}
    (h : ∀ x, select (f p) x = select A x + select B x - select C x) :
    disc X S f = disc X S (Function.update f p A) + disc X S (Function.update f p B) -
      disc X S (Function.update f p C) := by
  have hm : mass X S f = mass X S (Function.update f p A) + mass X S (Function.update f p B) -
      mass X S (Function.update f p C) := by
    unfold mass
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    have he := prod_expand hp f (fun q T => select T (pt q w)) (A:=A) (B:=B) (C:=C) (h _)
    rw [he,mul_sub,mul_add]
  have he := prod_expand hp f (fun _ T => frac T) (A:=A) (B:=B) (C:=C) (frac_expand (hs p hp) h)
  unfold disc
  rw [hm,he]
  ring

lemma abs_three {x y z T : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) (hz : |z| ≤ T) :
    |x+y-z| ≤ 3*T :=
  (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz).trans
    (by linarith))

lemma disc_iter (hs : ∀ p ∈ S, Nat.Prime p) {V : ℝ}
    (h : ∀ f : Tests, (∀ p ∈ S, Simple (f p)) → |disc X S f| ≤ V)
    (R : Finset ℕ) (hr : R ⊆ S) (f : Tests)
    (hm : ∀ p ∈ R, Mix (f p)) (h₀ : ∀ p ∈ S, p ∉ R → Simple (f p)) :
    |disc X S f| ≤ 3^R.card * V := by
  induction R using Finset.induction_on generalizing f with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    exact h _ (fun p hp => h₀ p hp (notMem_empty _))
  | @insert p R hp ih =>
    have hps := hr (mem_insert_self _ _)
    obtain ⟨A,B,C,hA,hB,hC,hf⟩ := hm p (mem_insert_self _ _)
    have hi (D : Pair p → Prop) (hD : Simple D) :
        |disc X S (Function.update f p D)| ≤ 3^R.card * V := by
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
    rw [disc_expand hs hps f hf,card_insert_of_notMem hp,pow_succ',mul_assoc]
    exact abs_three (hi A hA) (hi B hB) (hi C hC)

lemma disc_mix (hs : ∀ p ∈ S, Nat.Prime p) {V : ℝ}
    (h : ∀ f : Tests, (∀ p ∈ S, Simple (f p)) → |disc X S f| ≤ V)
    (f : Tests) (hm : ∀ p ∈ S, Mix (f p)) : |disc X S f| ≤ 3^S.card * V :=
  disc_iter hs h S (Subset.refl _) f hm (fun _ hp h => (h hp).elim)

end
end SRay
end Conjectures.Goldbach.Ogp12SieveShift_aux
