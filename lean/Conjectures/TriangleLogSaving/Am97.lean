import Mathlib

namespace Offset97
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section

def r (t : ℝ) := t - (⌊t/Real.pi⌋:ℝ) * Real.pi
def g (t u : ℝ) : ℂ :=
  (Set.Ioc 0 (r t)).indicator (fun _ => (1:ℂ)) u - ((r t/Real.pi:ℝ):ℂ)
abbrev I := Set.Ioc (0:ℝ) Real.pi

lemma rem (t : ℝ) : 0 ≤ r t ∧ r t < Real.pi := by
  have ha := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (t/Real.pi))
  have hb := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (t/Real.pi))
  unfold r
  constructor <;> linarith

lemma value (t u : ℝ) (hu : u ∈ I) :
    g t u = ((⌊(t-u)/Real.pi⌋:ℝ):ℂ) - ((t/Real.pi:ℝ):ℂ) + 1 := by
  have hr := rem t
  have hp := Real.pi_pos
  obtain ⟨ha,hb⟩ := hu
  by_cases h : u ≤ r t
  · have hf : ⌊(t-u)/Real.pi⌋ = ⌊t/Real.pi⌋ := by
      rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
      unfold r at *
      constructor <;> linarith
    rw [g,Set.indicator_of_mem (show u ∈ Set.Ioc 0 (r t) from ⟨ha,h⟩),hf,r]
    push_cast
    have hz := ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring
  · have hf : ⌊(t-u)/Real.pi⌋ = ⌊t/Real.pi⌋ - 1 := by
      rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
      unfold r at *
      push_cast
      constructor <;> linarith
    rw [g,Set.indicator_of_notMem (show u ∉ Set.Ioc 0 (r t) from fun h' => h h'.2),hf,r]
    push_cast
    have hz := ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring

def f {n : ℕ} (a b : Fin n → ℝ) (u : ℝ) : ℂ := ∑ i, (g (b i) u-g (a i) u)

lemma eval {n : ℕ} (a b : Fin n → ℝ) (u : ℝ) (hu : u ∈ I) :
    ‖f a b u‖^2 =
    ((∑ i, ((⌊(b i-u)/Real.pi⌋:ℝ)-(⌊(a i-u)/Real.pi⌋:ℝ))) -
      (∑ i, (b i-a i))/Real.pi)^2 := by
  have he : f a b u =
      (((∑ i, ((⌊(b i-u)/Real.pi⌋:ℝ)-(⌊(a i-u)/Real.pi⌋:ℝ))) -
      (∑ i, (b i-a i))/Real.pi:ℝ):ℂ) := by
    rw [Finset.sum_div,← Finset.sum_sub_distrib,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [value _ _ hu,value _ _ hu]
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma lp (t : ℝ) : MemLp (g t) 2 (volume.restrict I) :=
  (MemLp.indicator measurableSet_Ioc.nullMeasurableSet (memLp_const (1:ℂ))).sub (memLp_const _)

lemma flp {n : ℕ} (a b : Fin n → ℝ) : MemLp (f a b) 2 (volume.restrict I) :=
  memLp_finsetSum Finset.univ (fun i _ => (lp (b i)).sub (lp (a i)))

def c (k : ℤ) : ℂ := (-2:ℂ) * Complex.I * k
def E (k : ℤ) (t : ℝ) : ℂ := Complex.exp (c k * (t:ℂ))

lemma c0 (k : ℤ) (hk : k ≠ 0) : c k ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hk)

lemma period (k m : ℤ) :
    E k ((m:ℝ)*Real.pi) = 1 := by
  unfold E c
  convert Complex.exp_int_mul_two_pi_mul_I (-k*m) using 2
  push_cast
  ring

lemma int_E (k : ℤ) (hk : k ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in Set.Ioc (0:ℝ) t, E k u) = (E k t - 1) / c k := by
  rw [← intervalIntegral.integral_of_le ht]
  unfold E
  rw [integral_exp_mul_complex (c0 k hk)]
  simp

lemma int_g (k : ℤ) (t : ℝ) :
    IntegrableOn (fun u => E k u*g t u) I ∧
    (∫ u in I, E k u*g t u) = (E k t - 1) / c k := by
  have he : (fun u => E k u*g t u) = fun u =>
      (Set.Ioc 0 (r t)).indicator (E k) u - E k u * ((r t/Real.pi:ℝ):ℂ) := by
    funext u
    by_cases hu : u ∈ Set.Ioc (0:ℝ) (r t) <;> simp [g,Set.indicator,hu,mul_sub]
  have hω : Continuous (E k) := by unfold E;fun_prop
  have h₁ : IntegrableOn ((Set.Ioc 0 (r t)).indicator (E k)) I :=
    hω.integrableOn_Ioc.indicator measurableSet_Ioc
  have h₂ : IntegrableOn (fun u => E k u * ((r t/Real.pi:ℝ):ℂ)) I :=
    hω.integrableOn_Ioc.mul_const _
  rw [he]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr
    (Set.Ioc_subset_Ioc_right (rem t).2.le),integral_mul_const]
  by_cases hk : k = 0
  · subst k
    simp only [E,c,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,I,
      setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (rem t).1,
      max_eq_left Real.pi_pos.le,real_smul,mul_one,sub_self,zero_div]
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have ht : E k (r t) = E k t := by
    unfold r
    rw [E,Complex.ofReal_sub,mul_sub,Complex.exp_sub,
      show Complex.exp (c k * (((⌊t/Real.pi⌋:ℝ)*Real.pi:ℝ):ℂ)) = 1 from period k _,div_one]
    rfl
  have hp : E k Real.pi = 1 := by simpa using period k 1
  unfold I
  rw [int_E k hk _ (rem t).1,int_E k hk _ Real.pi_pos.le,ht,hp,sub_self,zero_div,zero_mul,sub_zero]

variable {n : ℕ} (a b : Fin n → ℝ)
def R (k : ℤ) : ℂ := ∑ j, (E k (b j)-E k (a j))
def W (k : ℤ) : ℝ := ‖R a b k / c k / (Real.pi:ℂ)‖^2

lemma coeff (k : ℤ) :
    fourierCoeffOn Real.pi_pos (f a b) k = R a b k / c k / (Real.pi:ℂ) := by
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Real.pi_pos.le,sub_zero,
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div,inv_mul_eq_div]
  have hm (x : ℝ) : fourier (-k) (x : AddCircle Real.pi) = E k x := by
    rw [fourier_coe_apply,E,c]
    simp only [Int.cast_neg]
    congr 1
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  simp_rw [hm,smul_eq_mul,f,Finset.mul_sum,mul_sub]
  have hfi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => E k x * g (b i) x - E k x * g (a i) x)
        (volume.restrict (Set.Ioc 0 Real.pi)) := (int_g k (b i)).1.sub (int_g k (a i)).1
  rw [integral_finsetSum Finset.univ hfi,R]
  apply congrArg (· / (Real.pi:ℂ))
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_sub (int_g k (b j)).1 (int_g k (a j)).1,(int_g k (b j)).2,
    (int_g k (a j)).2]
  ring

lemma Wsym (k : ℤ) : W a b (-k) = W a b k := by
  have ht : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]
  have hh (u : ℝ) : E (-k) u = conj (E k u) := by
    rw [E,E,← Complex.exp_conj]
    simp [c,ht]
  have hr : R a b (-k) = conj (R a b k) := by simp [R,hh]
  have hc : c (-k) = conj (c k) := by simp [c,ht]
  rw [W,W,hr,hc]
  simp only [norm_div,Complex.norm_conj]

lemma symmetric (w : ℤ → ℝ) (h0 : w 0 = 0) (hs : ∀ k : ℤ, w (-k) = w k)
    {v : ℝ} (h : HasSum w v) :
    HasSum (fun j : ℕ => w (-(↑(j+1):ℤ)) + w (-(↑(j+1):ℤ))) v := by
  have ha := (summable_int_iff_summable_nat_and_neg.mp h.summable).1.hasSum
  let s := ∑' j : ℕ, w j
  have hb : HasSum (fun j : ℕ => w (↑(j+1):ℤ)) s := by
    rw [hasSum_nat_add_iff (f:=fun j : ℕ => w j) 1]
    simpa only [Finset.sum_range_one,Nat.cast_zero,h0,add_zero] using ha
  have hc : HasSum (fun j : ℕ => w (-(↑(j+1):ℤ))) s :=
    hb.congr_fun (fun j => hs _)
  have hd : HasSum w (s+s) := by
    refine (ha.int_rec hc).congr_fun ?_
    rintro (j|j) <;> rfl
  exact hd.unique h ▸ hc.add hc

lemma target (j : ℕ) :
    let e := fun u : ℝ => Complex.exp (Complex.I*u)
    let r := (j:ℝ)+1
    let m := -(↑(j+1):ℤ)
    ‖∑ i, (e (2*r*b i)-e (2*r*a i))‖^2 / (2*Real.pi^2*r^2) =
    W a b m + W a b m := by
  intro e r m
  have he (t : ℝ) : e (2*r*t) = E m t := by
    unfold e E c m r
    push_cast
    congr 1
    ring
  have hc : ‖c m‖ = 2*r := by
    unfold m
    rw [c,norm_mul,norm_mul,norm_neg,Complex.norm_I,Int.cast_neg,norm_neg,
      Int.cast_natCast,Complex.norm_natCast]
    norm_num [r]
  simp_rw [he]
  rw [W,norm_div,norm_div,hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  unfold R
  field_simp
  ring

end
end Offset97
open Offset97 MeasureTheory in
theorem Conjectures.TriangleLogSaving.Am97 : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ (n : ℕ) (a b : Fin n → ℝ), (∀ j, a j ≤ b j) →
 let N := fun u : ℝ => ∑ j, ((⌊(b j-u)/Real.pi⌋:ℝ)-(⌊(a j-u)/Real.pi⌋:ℝ))
 let m := (∑ j, (b j-a j))/Real.pi
 let V := fun u => (N u-m)^2
 IntegrableOn V (Set.Icc 0 Real.pi) ∧
 HasSum (fun k : ℕ => ‖∑ j, (e (2*((k:ℝ)+1)*b j)-e (2*((k:ℝ)+1)*a j))‖^2 /
  (2*Real.pi^2*((k:ℝ)+1)^2)) ((∫ u in Set.Icc (0:ℝ) Real.pi, V u)/Real.pi)) := by
  intro e n a b _ N m V
  have hLp := flp a b
  have hEq : V =ᵐ[volume.restrict (Set.Ioc 0 Real.pi)] fun x => ‖f a b x‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (Offset97.eval a b x hx).symm
  have hi := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  constructor
  · unfold IntegrableOn
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hi.congr hEq.symm
  have hp := hasSum_sq_fourierCoeffOn Real.pi_pos hLp
  simp_rw [coeff a b] at hp
  rw [integral_Icc_eq_integral_Ioc,integral_congr_ae hEq]
  rw [sub_zero,intervalIntegral.integral_of_le Real.pi_pos.le,smul_eq_mul,inv_mul_eq_div] at hp
  have hz : W a b 0 = 0 := by simp [W,c]
  exact (symmetric (W a b) hz (Wsym a b) hp).congr_fun (target a b)
