import Mathlib


/- Circle characters separate index pairs up to swapping. The swapped
   and original pair coincide precisely on the diagonal. -/
noncomputable section
namespace PairPhase
open MeasureTheory Finset
open scoped ComplexConjugate Classical
variable {m : ℕ}

def box (m : ℕ) := Set.Icc (0 : Fin m → ℝ) 1

def char (n : Fin m → ℤ) (x : Fin m → ℝ) :=
  ∏ i, Complex.exp ((n i:ℂ)*(2*Real.pi*Complex.I)*(x i:ℂ))

def d (i : Fin m) (k : Fin m) : ℤ := if i=k then 1 else 0

def v (i j : Fin m) := d i + d j

lemma char_add (n r : Fin m → ℤ) (x : Fin m → ℝ) :
    char n x * char r x = char (n+r) x := by
  unfold char
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_add, Pi.add_apply]
  push_cast
  congr 1
  ring

lemma char_sub (n r : Fin m → ℤ) (x : Fin m → ℝ) :
    char n x * conj (char r x) = char (n-r) x := by
  unfold char
  rw [map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_conj,map_mul,map_mul,map_mul,map_mul,
      Complex.conj_I,Complex.conj_ofReal,map_intCast,Complex.conj_ofReal,map_ofNat,
      ← Complex.exp_add, Pi.sub_apply]
  push_cast
  congr 1
  ring

lemma char_d (i : Fin m) (x : Fin m → ℝ) :
    char (d i) x = Complex.exp ((2*Real.pi*Complex.I)*(x i:ℂ)) := by
  unfold char
  rw [prod_eq_single i]
  · simp [d]
  · intro j _ h
    simp [d,Ne.symm h]
  · simp

lemma char_v (i j : Fin m) (x : Fin m → ℝ) :
    char (v i j) x = Complex.exp (Complex.I * ((2*Real.pi*(x i+x j):ℝ):ℂ)) := by
  rw [v,← char_add,char_d,char_d,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma int_one (n : ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, Complex.exp ((n:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))) =
    if n=0 then (1:ℂ) else 0 := by
  split
  · next h => simp [h,Real.volume_real_Icc]
  · next h =>
    have hc : (n:ℂ)*(2*Real.pi*Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
      integral_exp_mul_complex hc]
    simp [Complex.exp_int_mul_two_pi_mul_I]

lemma int_char (n : Fin m → ℤ) :
    (∫ x in box m, char n x) = if n=0 then (1:ℂ) else 0 := by
  let f := fun (j : Fin m) (t : ℝ) => Complex.exp ((n j:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))
  have h : (∫ x in box m, char n x) = ∏ j, ∫ u in Set.Icc (0:ℝ) 1, f j u := by
    rw [box,volume_pi,← Set.pi_univ_Icc,Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod f
  rw [h]
  simp only [f,int_one]
  split
  · next hn => simp [hn]
  · next hn =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma v_ne (i j : Fin m) : v i j ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp [v,d] at h'
  split at h' <;> omega

lemma vv_ne (i j k l : Fin m) : v i j + v k l ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp only [v,d,Pi.add_apply,Pi.zero_apply] at h'
  split_ifs at h' <;> omega

lemma d_inj {i j : Fin m} (h : d i = d j) : i = j := by
  have h' := congrFun h j
  simpa [d] using h'

lemma v_eq (i j k l : Fin m) :
    v i j = v k l ↔ (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  unfold v
  constructor
  · intro h
    by_cases h₁ : i = k
    · subst k
      exact Or.inl ⟨rfl,d_inj (add_left_cancel h)⟩
    by_cases h₂ : i = l
    · subst l
      rw [add_comm (d k)] at h
      exact Or.inr ⟨rfl,d_inj (add_left_cancel h)⟩
    have h' := congrFun h i
    simp [d, Ne.symm h₁,Ne.symm h₂] at h'
    split at h' <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring

end PairPhase
end


noncomputable section
namespace PairPhase
open MeasureTheory Finset
open scoped ComplexConjugate Classical
variable {m : ℕ}

def T (G : Fin m → Fin m → ℂ) (x : Fin m → ℝ) := ∑ i, ∑ j, G i j * char (v i j) x

lemma char_ct (n : Fin m → ℤ) : Continuous (char n) := by unfold char;fun_prop

lemma T_ct (G : Fin m → Fin m → ℂ) : Continuous (T G) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (char_ct (v i j))

lemma int_mul (G : Fin m → Fin m → ℂ) (f : (Fin m → ℝ) → ℂ) (hf : Continuous f) :
    (∫ x in box m, T G x * f x) =
      ∑ i, ∑ j, G i j * ∫ x in box m, char (v i j) x * f x := by
  let h := fun i j x => G i j * (char (v i j) x * f x)
  have ht (i j : Fin m) : Continuous (h i j) :=
    continuous_const.mul ((char_ct _).mul hf)
  have hc (i : Fin m) : Continuous (fun x => ∑ j, h i j x) :=
    continuous_finsetSum _ fun j _ => ht i j
  simp only [T,sum_mul,mul_assoc,box]
  change (∫ x in Set.Icc (0:Fin m → ℝ) 1, ∑ i, ∑ j, h i j x) = _
  rw [integral_finsetSum _ (fun i _ => (hc i).integrableOn_Icc)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (ht i j).integrableOn_Icc)]
  simp only [h, integral_const_mul]

lemma mean (G : Fin m → Fin m → ℂ) : (∫ x in box m, T G x) = 0 := by
  simpa only [mul_one,int_char,ite_eq_right (v_ne _ _),mul_zero,sum_const_zero] using
    int_mul G (fun _ => 1) continuous_const

lemma square (G : Fin m → Fin m → ℂ) : (∫ x in box m, (T G x)^2) = 0 := by
  simp_rw [sq]
  rw [int_mul G _ (T_ct G)]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [show (fun x => char (v i j) x * T G x) = (fun x => T G x * char (v i j) x)
    from funext fun _ => mul_comm _ _,int_mul G _ (char_ct _)]
  simp only [char_add,int_char,ite_eq_right (vv_ne _ _ _ _),mul_zero,sum_const_zero]

lemma coeff (G : Fin m → Fin m → ℂ) (hG : ∀ i j, G i j = G j i) (i j : Fin m) :
    (∫ x in box m, T G x * conj (char (v i j) x)) =
      G i j + if i=j then 0 else G i j := by
  have hc : Continuous (fun x => conj (char (v i j) x)) := (char_ct _).star
  rw [int_mul G _ hc]
  simp only [char_sub,int_char,sub_eq_zero,v_eq]
  by_cases h : i=j
  · subst j
    simp [ite_and,mul_ite]
  · have he (k l : Fin m) :
        G k l * (if (k=i ∧ l=j) ∨ (k=j ∧ l=i) then 1 else 0) =
        (if k=i then (if l=j then G k l else 0) else 0) +
        (if k=j then (if l=i then G k l else 0) else 0) := by
      split_ifs <;> simp_all
    simp_rw [he,sum_add_distrib]
    simp [h,hG i j]

lemma energy (G : Fin m → Fin m → ℂ) (hG : ∀ i j, G i j = G j i) :
    (∫ x in box m, T G x * conj (T G x)) =
      ((2*(∑ i, ∑ j, ‖G i j‖^2) - (∑ i, ‖G i i‖^2) : ℝ):ℂ) := by
  have hc : Continuous (fun x => conj (T G x)) := (T_ct _).star
  rw [int_mul G _ hc]
  have he (i j : Fin m) :
      G i j * (∫ x in box m, char (v i j) x * conj (T G x)) =
        2*((‖G i j‖^2:ℝ):ℂ) - if i=j then ((‖G i i‖^2:ℝ):ℂ) else 0 := by
    have hh : (fun x => char (v i j) x * conj (T G x)) =
      (fun x => conj (T G x * conj (char (v i j) x))) := by
      ext x
      rw [map_mul,starRingEnd_self_apply,mul_comm]
    rw [hh,integral_conj,coeff G hG]
    by_cases h : i=j
    · subst j
      simp [Complex.mul_conj,Complex.sq_norm]
      ring
    · rw [ite_eq_right h,ite_eq_right h,map_add,mul_add,Complex.mul_conj,Complex.sq_norm]
      ring
  simp_rw [he,sum_sub_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum]
  push_cast
  rfl

end PairPhase
end


noncomputable section
namespace PairPhase
open MeasureTheory Finset
open scoped ComplexConjugate Classical
variable {m : ℕ}

lemma both (G : Fin m → Fin m → ℂ) (hG : ∀ i j, G i j = G j i) :
    (∫ x in box m, 2*(T G x).re) = 0 ∧
    (∫ x in box m, (2*(T G x).re)^2) =
      4*(∑ i, ∑ j, ‖G i j‖^2) - 2*(∑ i, ‖G i i‖^2) := by
  have h := T_ct G
  have hc : Continuous (fun x => conj (T G x)) := h.star
  unfold box
  constructor
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [← Complex.add_conj]
    rw [integral_add h.integrableOn_Icc hc.integrableOn_Icc,integral_conj]
    erw [mean]
    simp
  · have hs : Continuous (fun x => T G x ^ 2) := h.pow _
    have hsc : Continuous (fun x => conj (T G x ^ 2)) := hs.star
    have hm : Continuous (fun x => (2:ℂ)*(T G x*conj (T G x))) :=
      continuous_const.mul (h.mul hc)
    have he (z : ℂ) : (((2*z.re)^2:ℝ):ℂ) =
        (z^2 + conj (z^2)) + 2*(z*conj z) := by
      rw [Complex.ofReal_pow,← Complex.add_conj,map_pow]
      ring
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [he]
    have ht : Continuous (fun x => (T G x)^2 + conj ((T G x)^2)) := hs.add hsc
    rw [integral_add ht.integrableOn_Icc hm.integrableOn_Icc,
      integral_add hs.integrableOn_Icc hsc.integrableOn_Icc,
      integral_conj,integral_const_mul]
    erw [square,energy G hG,map_zero]
    push_cast
    ring

end PairPhase
end

theorem Conjectures.TriangleLogSaving.Am26 : (
open MeasureTheory in
open scoped Classical in
let e := fun x : ℝ => Complex.exp (Complex.I * x)

∀ (m : ℕ) (G : Fin m → Fin m → ℂ), (∀ i j, G i j = G j i) →
let Z := fun x : Fin m → ℝ =>
  2 * (∑ i, ∑ j, G i j * e (2*Real.pi*(x i+x j))).re
let B := Set.Icc (0 : Fin m → ℝ) 1
(∫ x in B, Z x) = 0 ∧
(∫ x in B, (Z x)^2) =
  4*(∑ i, ∑ j, ‖G i j‖^2) - 2*(∑ i, ‖G i i‖^2)) := by
  intro _ m G hG
  have h := PairPhase.both G hG
  simp only [PairPhase.T,PairPhase.char_v,PairPhase.box] at h
  exact h
