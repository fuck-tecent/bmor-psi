import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate
namespace Balance
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def middle (p : ℕ) [NeZero p] :=
  univ.filter fun a : ZMod p => p < 3*a.val ∧ 3*a.val < 2*p

lemma zero_out : (0 : ZMod p) ∉ middle p := by simp [middle]

lemma neg_closed {a : ZMod p} (ha : a ∈ middle p) : -a ∈ middle p := by
  have _ : NeZero a := ⟨fun h => zero_out (h ▸ ha)⟩
  simp only [middle,mem_filter,mem_univ,true_and,ZMod.val_neg_of_ne_zero] at *
  omega

lemma double_out {a : ZMod p} (ha : a ∈ middle p) : 2 • a ∉ middle p := by
  simp only [middle,mem_filter,mem_univ,true_and,two_smul] at *
  rcases lt_or_ge (a.val+a.val) p with h|h
  · rw [ZMod.val_add_of_lt h]
    omega
  · rw [ZMod.val_add_of_le h]
    omega

lemma many (h : 5 ≤ p) : p ≤ 4 * (middle p).card + 1 := by
  let S := Ioc (p/3) ((2*p-1)/3)
  have hi (i) (h : i ∈ S) : (i:ZMod p).val = i := by
    apply ZMod.val_natCast_of_lt
    unfold S at h
    rw [mem_Ioc] at h
    omega
  have hc : S.card ≤ (middle p).card := by
    refine card_le_card_of_injOn (fun i : ℕ => (i:ZMod p)) ?_ ?_
    · intro i h
      change i ∈ S at h
      simp only [middle,mem_coe,mem_filter,mem_univ,true_and,hi i h]
      unfold S at h
      rw [mem_Ioc] at h
      omega
    · intro i hi' j hj' e
      have he := congrArg ZMod.val e
      rw [hi i hi',hi j hj'] at he
      exact he
  have hn : p ≠ 6 := by intro hh; exact (by decide : ¬Nat.Prime 6) (hh ▸ hp.out)
  unfold S at hc
  rw [Nat.card_Ioc] at hc
  omega

def ch (a x : ZMod p) := ZMod.stdAddChar (a*x)
lemma norm_ch (a x : ZMod p) : ‖ch a x‖ = 1 := by simp [ch,ZMod.stdAddChar_apply]
lemma csum (a : ZMod p) : (∑ x, ch a x) = if a = 0 then (p:ℂ) else 0 := by
  split
  · subst a
    simp [ch,AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hn)

def total (x : ZMod p) := ∑ a ∈ middle p, ch a x

lemma real_sum (x : ZMod p) : ((total x).re:ℂ) = total x := by
  apply Complex.conj_eq_iff_re.mp
  rw [total,map_sum]
  refine sum_bij (fun a _ => -a) (fun _ ha => neg_closed ha)
    (fun _ _ _ _ he => neg_injective he) (fun a ha => ⟨-a,neg_closed ha,neg_neg a⟩) ?_
  intro a _
  rw [← Complex.inv_eq_conj (norm_ch a x),ch,ch,neg_mul,AddChar.map_neg_eq_inv]

def wt (x : ZMod p) := (1 - (total x).re/(middle p).card) / p

lemma nn (hm : 0 < ((middle p).card:ℝ)) (x : ZMod p) : 0 ≤ wt x := by
  have hh : ‖total x‖ ≤ (middle p).card := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ch]
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm).mpr
    (by rw [one_mul]; exact (Complex.re_le_norm _).trans hh))) (by positivity)

lemma van (hm : 0 < ((middle p).card:ℝ)) : wt (0:ZMod p) = 0 := by
  simp [wt,total,ch,AddChar.map_zero_eq_one,div_self hm.ne']

def fourier (z : ZMod p) := ∑ x, (wt x:ℂ) * ch (-z) x

lemma w_eq (x : ZMod p) : (wt x:ℂ) = (1 - total x/(middle p).card) / p := by
  simp only [wt,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_natCast,real_sum]

lemma spec (z : ZMod p) : fourier z = (if z = 0 then 1 else 0) -
    (if z ∈ middle p then ((middle p).card:ℂ)⁻¹ else 0) := by
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have he : (∑ x, total x * ch (-z) x) = if z ∈ middle p then (p:ℂ) else 0 := by
    simp only [total,sum_mul]
    rw [sum_comm]
    have ht (a x : ZMod p) : ch a x * ch (-z) x = ch (a-z) x := by
      rw [ch,ch,ch,sub_eq_add_neg,add_mul,AddChar.map_add_eq_mul]
    simp only [ht,csum,sub_eq_zero]
    rw [sum_ite_eq']
  unfold fourier
  simp only [w_eq,div_mul_eq_mul_div,sub_mul,one_mul,← sum_div,sum_sub_distrib]
  rw [he,csum,sub_div,div_right_comm]
  simp only [neg_eq_zero]
  split_ifs <;> simp [h0]

lemma mass : ∑ x : ZMod p, wt x = 1 := by
  have ht := spec (0 : ZMod p)
  apply Complex.ofReal_injective
  simpa [fourier,ch,AddChar.map_zero_eq_one,zero_out] using ht

lemma second (hm : 0 < ((middle p).card:ℝ)) :
    (p:ℝ) * (∑ x : ZMod p, (wt x)^2) = 1 + ((middle p).card:ℝ)⁻¹ := by
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : ((middle p).card:ℂ) ≠ 0 := by exact_mod_cast (show (middle p).card ≠ 0 by exact_mod_cast hm.ne')
  have hu (a : ZMod p) (ha : a ∈ middle p) :
      (∑ x, (wt x:ℂ) * ch a x) = -((middle p).card:ℂ)⁻¹ := by
    have he := spec (-a)
    rw [ite_eq_left (neg_closed ha),ite_eq_right (show -a ≠ 0 from
      neg_ne_zero.mpr (fun e => zero_out (e ▸ ha))),zero_sub] at he
    simpa only [fourier,neg_neg] using he
  have ht : ∑ x : ZMod p, (wt x:ℂ) * total x = -1 := by
    simp only [total,mul_sum]
    rw [sum_comm,sum_congr rfl hu,sum_const,nsmul_eq_mul,mul_neg,mul_inv_cancel₀ hc]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_inv]
  have hx (x : ZMod p) : (p:ℂ)*(wt x:ℂ)^2 = (wt x:ℂ) - (wt x:ℂ)*total x/(middle p).card := by
    rw [sq,← mul_assoc,w_eq]
    field_simp
  rw [mul_sum,sum_congr rfl (fun x _ => hx x),sum_sub_distrib,← sum_div,ht,
    ← Complex.ofReal_sum,mass,Complex.ofReal_one]
  ring

lemma energy_bound (h : 5 ≤ p) (hm : 0 < ((middle p).card:ℝ)) (n : ℕ) :
    (p:ℝ)^n * (∑ x : ZMod p, (wt x)^2)^n ≤
      Real.exp (4*n*Real.log ((p:ℝ)/((p:ℝ)-1))) := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast h
  have hq : 0 < (p:ℝ)-1 := by linarith
  have hm' : (p:ℝ) ≤ 4 * ((middle p).card:ℝ) + 1 := by exact_mod_cast many h
  have he : ((middle p).card:ℝ)⁻¹ ≤ 4 * ((p:ℝ)-1)⁻¹ := by field_simp; linarith
  have ht : 1 + ((middle p).card:ℝ)⁻¹ ≤ ((p:ℝ)/((p:ℝ)-1))^4 := by
    rw [show (p:ℝ)/((p:ℝ)-1) = 1 + ((p:ℝ)-1)⁻¹ by field_simp; ring]
    have h₁ := one_add_mul_le_pow (a := ((p:ℝ)-1)⁻¹) (by linarith [inv_pos.mpr hq]) 4
    norm_num at h₁
    linarith
  rw [← mul_pow,second hm,
    show 4 * (n:ℝ) * Real.log ((p:ℝ)/((p:ℝ)-1)) =
      (n:ℝ) * ((4:ℕ) * Real.log ((p:ℝ)/((p:ℝ)-1))) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  exact pow_le_pow_left₀ (by positivity) ht _

lemma product_ch {n : ℕ} (s : Finset (Fin n)) (z x : Fin n → ZMod p) :
    ZMod.stdAddChar (-(∑ i ∈ s, z i*x i)) = ∏ i ∈ s, ch (-z i) (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,neg_add,AddChar.map_add_eq_mul,ih,ch,neg_mul]

lemma product_fourier {n : ℕ} (z : Fin n → ZMod p) :
    (∑ x : Fin n → ZMod p, ((∏ i, wt (x i):ℝ):ℂ) * ZMod.stdAddChar (-(∑ i, z i * x i))) =
      ∏ i, fourier (z i) := by
  simp only [Complex.ofReal_prod,product_ch,← prod_mul_distrib,fourier]
  exact (Fintype.prod_sum (fun i x => (wt x:ℂ) * ch (-z i) x)).symm

end
end Balance
open Balance

theorem Conjectures.BenGreen.U4Balance : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
     (∀ x, (∃ i, x i = 0) → w x = 0) ∧
     N * (∑ x, (w x)^2) ≤ Real.exp (4*n*Real.log ((p : ℝ) / ((p : ℝ)-1))) ∧
     let F := fun z : V => ∑ x : V, (w x : ℂ) * e (-dot z x)
     ∀ z : V, z ≠ 0 → F z * F (2 • z) = 0) := by
  intro p _ hp n V N dot e
  have hm : 0 < ((middle p).card:ℝ) := by
    have := many hp
    exact_mod_cast (show 0 < (middle p).card by omega)
  let w (x : V) := ∏ i, wt (x i)
  refine ⟨w,fun x => prod_nonneg (fun i _ => nn hm _),?_,?_,?_,?_⟩
  · simpa only [mass,prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin n) (a : ZMod p) => wt a)).symm
  · rintro x ⟨i,hi⟩
    exact prod_eq_zero (mem_univ i) (by rw [hi,van hm])
  · have hu : ∑ x, w x^2 = (∑ a : ZMod p, wt a^2)^n := by
      unfold w
      simp only [← prod_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod p) => wt a^2)]
      simp
    rw [hu]
    exact energy_bound hp hm n
  · intro F z hz
    have he (u : V) : F u = ∏ i, fourier (u i) := product_fourier u
    rw [he,he,← prod_mul_distrib]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    change z i ≠ 0 at hi
    apply prod_eq_zero (mem_univ i)
    rw [Pi.smul_apply,spec,spec,ite_eq_right hi]
    by_cases hh : z i ∈ middle p
    · have ht : 2 • z i ≠ 0 := by
        rw [two_smul,← two_mul]
        apply mul_ne_zero _ hi
        have hval : ((2:ℕ):ZMod p).val = 2 := ZMod.val_natCast_of_lt (by omega)
        norm_num at hval
        intro h
        rw [h,ZMod.val_zero] at hval
        omega
      rw [ite_eq_right (double_out hh),ite_eq_right ht,sub_zero,mul_zero]
    · rw [ite_eq_right hh,sub_zero,zero_mul]
