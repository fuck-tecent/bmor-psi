import Mathlib

/-!
Linear observations of the Gamma quadratic form.

Scale the matrix by T. Its squared Hilbert-Schmidt norm is bounded below by
a constant times T via the reflection formula. To bound the operator norm,
shift both arguments of the beta integral up by one. The factors on the two
sides can be chosen as sqrt(1-t) exp(i y log t) and the reflected functions.
Their Gram entries are 1/((1+i d)(2+i d)), absolutely summable in d.

On the kernel of the observations maximize the energy gain subject to unit
coordinate bounds on both input and output. A two-sided perturbation together
with the trace estimate forces linearly many coordinates to saturate, giving
a witness of large output energy. Polarization against its conjugate finishes.
-/

noncomputable section
namespace GammaSketch
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

def ρ (y : ℝ) := (1/2:ℂ)+(y:ℂ)*Complex.I
def E (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def K (N y v : ℝ) := Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
  E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
def ht {T : ℕ} (i : Fin T) : ℝ := (T:ℝ)+i.val
def G (T : ℕ) (i j : Fin T) := (T:ℂ) * K ((T:ℝ)^3) (ht i) (ht j)
def en {T : ℕ} (x : Fin T → ℂ) : ℝ := ∑ i, ‖x i‖^2
def act {T : ℕ} (A : Fin T → Fin T → ℂ) (x : Fin T → ℂ) (i : Fin T) :=
  ∑ j, A i j * x j

end GammaSketch
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

open Complex

def atom (y t : ℝ) := (Real.sqrt (1-t):ℂ) * E (y * Real.log t)
def delta (d : ℝ) : ℂ := 1 + (d:ℂ) * I
def kern (d : ℝ) : ℂ := 1 / (delta d * (delta d + 1))

lemma phase (a : ℝ) : ‖E a‖ = 1 := by rw [E,mul_comm,norm_exp_ofReal_mul_I]

lemma comp (a b : ℝ) : E a * E b = E (a+b) := by
  simp only [E,ofReal_add,mul_add,Complex.exp_add]

lemma mul_conj_phase (a b : ℝ) : E a * conj (E b) = E (a-b) := by
  rw [E,E,E,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  rw [map_mul,conj_I,conj_ofReal,ofReal_sub]
  ring

lemma as_pow {t : ℝ} (ht : 0 < t) (y : ℝ) :
    E (y * Real.log t) = (t:ℂ)^((y:ℂ)*I) := by
  rw [E,cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),← ofReal_log ht.le,ofReal_mul]
  congr 1
  ring

lemma half_pow {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (t:ℂ)^(ρ y) = (Real.sqrt t:ℂ) * E (y*Real.log t) := by
  rw [ρ,cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),as_pow ht,
    Real.sqrt_eq_rpow,ofReal_cpow ht.le]
  push_cast
  rfl

lemma overlap (y v : ℝ) :
    (∫ t in (0:ℝ)..1, atom y t * conj (atom v t)) = kern (y-v) := by
  have h : 0 < (delta (y-v)).re := by simp [delta]
  have he : Complex.betaIntegral (delta (y-v)) (1+1) = kern (y-v) := by
    simpa [Finset.prod_range_succ,kern] using betaIntegral_eval_nat_add_one_right h 1
  rw [← he,Complex.betaIntegral]
  apply intervalIntegral.integral_congr_ae
  apply Eventually.of_forall
  intro t ht
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  rw [atom,atom,map_mul,conj_ofReal,mul_mul_mul_comm,
    ← ofReal_mul,← sq,Real.sq_sqrt (sub_nonneg.mpr ht.2),mul_conj_phase,← sub_mul,
    as_pow ht.1,delta,add_sub_cancel_left,add_sub_cancel_right,cpow_one]
  push_cast
  ring

lemma beta (y v : ℝ) :
    (∫ t in (0:ℝ)..1, atom y t * atom v (1-t)) =
      Complex.betaIntegral (ρ y+1) (ρ v+1) := by
  rw [Complex.betaIntegral]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff]] with t hn ht
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  have hp := sub_pos.mpr (lt_of_le_of_ne ht.2 hn)
  rw [atom,atom,sub_sub_cancel,add_sub_cancel_right,add_sub_cancel_right,
    ← ofReal_one,← ofReal_sub,half_pow ht.1,half_pow hp]
  ring

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

open Complex

variable {T : ℕ}

lemma rn (y : ℝ) : (T:ℝ) ≤ y → (T:ℝ) ≤ ‖ρ y‖ := by
  intro h
  apply h.trans
  simpa [ρ] using Complex.im_le_norm (ρ y)

lemma beta_factor (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.Gamma z * Complex.Gamma w / Complex.Gamma (1+z+w) =
      (1/z + (1+1/z) * (1/w)) * Complex.betaIntegral (z+1) (w+1) := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have hw' : w ≠ 0 := fun h => by simp [h] at hw
  have hs : 0 < (1+z+w).re := by simp; linarith
  have hs' : 1+z+w ≠ 0 := fun h => by rw [h] at hs; exact lt_irrefl _ hs
  have hg := Complex.Gamma_ne_zero_of_re_pos hs
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
    Complex.Gamma_add_one z hz',Complex.Gamma_add_one w hw',
    show z+1+(w+1) = (1+z+w)+1 by ring,Complex.Gamma_add_one _ hs']
  field_simp
  ring

def v (i : Fin T) := E (ht i * Real.log ((T:ℝ)^3))
def u (i : Fin T) := v i * (T:ℂ)/ρ (ht i)
def p (i : Fin T) := v i * (1+1/ρ (ht i))

lemma g_eq (i j : Fin T) :
    G T i j = (u i * v j + p i * u j) *
      Complex.betaIntegral (ρ (ht i)+1) (ρ (ht j)+1) := by
  rw [G,K,add_mul,← comp,show E (ht i * Real.log ((T:ℝ)^3)) = v i from rfl,
    show E (ht j * Real.log ((T:ℝ)^3)) = v j from rfl,show
    Complex.Gamma (ρ (ht i)) * Complex.Gamma (ρ (ht j)) *
      (v i * v j) / Complex.Gamma (1+ρ (ht i)+ρ (ht j)) =
    (Complex.Gamma (ρ (ht i)) * Complex.Gamma (ρ (ht j)) /
      Complex.Gamma (1+ρ (ht i)+ρ (ht j))) * (v i * v j) by ring,
    beta_factor _ _ (by norm_num [ρ]) (by norm_num [ρ])]
  unfold u p
  ring

lemma bv (i : Fin T) : ‖v i‖ ≤ 2 := by rw [v,phase]; norm_num

lemma bu (i : Fin T) : ‖u i‖ ≤ 2 := by
  rw [u,norm_div,norm_mul,v,phase,one_mul,Complex.norm_natCast]
  have hz := rn (T:=T) (ht i) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact (div_le_one_of_le₀ hz (norm_nonneg _)).trans (by norm_num)

lemma bp (i : Fin T) : ‖p i‖ ≤ 2 := by
  rw [p,norm_mul,v,phase,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_one]
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T from Nat.pos_of_ne_zero (by intro H; have := i.isLt; omega))
  have hz := rn (T:=T) (ht i) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  linarith [div_le_one_of_le₀ (hT.trans hz) (norm_nonneg _)]

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

variable {T : ℕ}

def packet (x : Fin T → ℂ) (t : ℝ) := ∑ i, x i * atom (ht i) t

lemma measurable_atom (y : ℝ) : Measurable (atom y) := by
  unfold atom E
  fun_prop

lemma measurable_packet (x : Fin T → ℂ) : Measurable (packet x) := by
  unfold packet
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_atom _)

lemma small {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (y : ℝ) : ‖atom y t‖ ≤ 1 := by
  rw [atom,norm_mul,phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (by linarith [h.1])

lemma flip {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : 1-t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma pbound (x : Fin T → ℂ) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    ‖packet x t‖ ≤ ∑ i, ‖x i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (small h _)

lemma integ {α : Type} [NormedAddCommGroup α] [MeasurableSpace α] [BorelSpace α] {f : ℝ → α} [SecondCountableTopology α]
    (hf : Measurable f) (C : ℝ) (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  apply (intervalIntegrable_const (c:=C)).mono_fun' hf.aestronglyMeasurable
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t (Set.Ioc_subset_Icc_self ht)

lemma ai (y v : ℝ) :
    IntervalIntegrable (fun t => atom y t * conj (atom v t)) volume 0 1 := by
  refine integ ((measurable_atom y).mul (Complex.continuous_conj.measurable.comp (measurable_atom v))) 1 ?_
  intro t ht
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (small ht _)).trans (small ht _)

lemma bi (y v : ℝ) :
    IntervalIntegrable (fun t => atom y t * atom v (1-t)) volume 0 1 := by
  refine integ ((measurable_atom y).mul ((measurable_atom v).comp (measurable_const.sub measurable_id))) 1 ?_
  intro t ht
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (small (flip ht) _)).trans (small ht _)

lemma pi2 (x : Fin T → ℂ) :
    IntervalIntegrable (fun t => ‖packet x t‖^2) volume 0 1 := by
  refine integ ((measurable_packet x).norm.pow_const _) ((∑ i, ‖x i‖)^2) ?_
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (pbound _ ht) _

lemma pij (x y : Fin T → ℂ) :
    IntervalIntegrable (fun t => packet x t * packet y (1-t)) volume 0 1 := by
  refine integ ((measurable_packet x).mul
    ((measurable_packet y).comp (measurable_const.sub measurable_id)))
    ((∑ i, ‖x i‖) * (∑ i, ‖y i‖)) ?_
  intro t ht
  rw [norm_mul]
  exact mul_le_mul (pbound x ht) (pbound y (flip ht)) (norm_nonneg _) (by positivity)

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

variable {T : ℕ}

lemma sum2int {f : Fin T → Fin T → ℝ → ℂ}
    (h : ∀ i j, IntervalIntegrable (f i j) volume 0 1) :
    (∫ t in (0:ℝ)..1, ∑ i, ∑ j, f i j t) = ∑ i, ∑ j, ∫ t in (0:ℝ)..1, f i j t := by
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j, f i j t)]
  · exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => h i j)
  · intro i _
    rw [show (fun t => ∑ j, f i j t) = ∑ j, f i j by ext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ (fun j _ => h i j)

lemma norm_mul_conj (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma l2 (x : Fin T → ℂ) :
    (↑(∫ t in (0:ℝ)..1, ‖packet x t‖^2):ℂ) =
    ∑ i, ∑ j, (x i * conj (x j)) * kern (ht i-ht j) := by
  rw [← intervalIntegral.integral_ofReal]
  let f := fun i j t => (x i * conj (x j)) * (atom (ht i) t * conj (atom (ht j) t))
  have he (t : ℝ) : (↑(‖packet x t‖^2):ℂ) = ∑ i, ∑ j, f i j t := by
    rw [norm_mul_conj,packet,map_sum]
    simp_rw [sum_mul,mul_sum,map_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [sum2int (f:=f) (fun i j => (ai (ht i) (ht j)).const_mul _)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    unfold f
    rw [intervalIntegral.integral_const_mul,overlap]

lemma mix (x y : Fin T → ℂ) :
    (∫ t in (0:ℝ)..1, packet x t * packet y (1-t)) =
    ∑ i, ∑ j, (x i * y j) * Complex.betaIntegral (ρ (ht i)+1) (ρ (ht j)+1) := by
  let f := fun i j t => (x i * y j) * (atom (ht i) t * atom (ht j) (1-t))
  have he (t : ℝ) : packet x t * packet y (1-t) = ∑ i, ∑ j, f i j t := by
    unfold packet
    simp_rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [sum2int (f:=f) (fun i j => (bi (ht i) (ht j)).const_mul _)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    unfold f
    rw [intervalIntegral.integral_const_mul,beta]

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

def w (z : ℤ) : ℝ := (if z = 0 then 1 else 0) + 1/(z:ℝ)^2

lemma summable_w : Summable w := by
  exact (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable.add
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))

def total := ∑' z, w z

lemma w_nonneg (z) : 0 ≤ w z := by unfold w; split <;> positivity
lemma total_nonneg : 0 ≤ total := tsum_nonneg w_nonneg

lemma row (T : ℕ) (i : Fin T) :
    (∑ j : Fin T, w ((i.val:ℤ)-j.val)) ≤ total := by
  let f (j : Fin T) := (i.val:ℤ)-j.val
  have hf : Function.Injective f := fun j k h => Fin.ext (by unfold f at h; omega)
  simpa only [sum_image hf.injOn, f, total] using
    (summable_w.sum_le_tsum (univ.image f) (fun z _ => w_nonneg z))

lemma w_symm (x y : ℤ) : w (x-y) = w (y-x) := by
  rw [← neg_sub y x]
  simp only [w,neg_eq_zero,Int.cast_neg,neg_sq]

lemma control (z : ℤ) : ‖kern z‖ ≤ w z := by
  by_cases hz : z = 0
  · subst z
    norm_num [kern,w,delta,←Complex.ofReal_one,← Complex.ofReal_add]
  have hp : (0:ℝ) < (z:ℝ)^2 := by positivity
  have h₁ : |(z:ℝ)| ≤ ‖delta z‖ := by
    simpa [delta] using Complex.abs_im_le_norm (delta z)
  have h₂ : |(z:ℝ)| ≤ ‖delta z+1‖ := by
    simpa [delta] using Complex.abs_im_le_norm (delta z+1)
  rw [w,ite_eq_right hz,zero_add,kern,norm_div,norm_one,norm_mul]
  apply one_div_le_one_div_of_le hp
  simpa [←sq] using mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)

variable {T : ℕ}
lemma entry (i j : Fin T) : ‖kern (ht i-ht j)‖ ≤ w ((i.val:ℤ)-j.val) := by
  simpa only [ht,add_sub_add_left_eq_sub, Int.cast_sub, Int.cast_natCast] using
    control ((i.val:ℤ)-j.val)

lemma majorant (x : Fin T → ℂ) :
    (∑ i, ∑ j, w ((i.val:ℤ)-j.val) * (‖x i‖^2 + ‖x j‖^2)) ≤ 2*total*en x := by
  have h : (∑ i, ∑ j : Fin T, w ((i.val:ℤ)-j.val) * ‖x i‖^2) ≤ total * en x := by
    rw [en,mul_sum]
    exact sum_le_sum fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row T i) (sq_nonneg _)
  have h' : (∑ i : Fin T, ∑ j, w ((i.val:ℤ)-j.val) * ‖x j‖^2) ≤ total * en x := by
    rw [sum_comm]
    simpa only [w_symm] using h
  simp_rw [mul_add,sum_add_distrib]
  linarith

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

variable {T : ℕ}

lemma l2_bound (x : Fin T → ℂ) :
    (∫ t in (0:ℝ)..1, ‖packet x t‖^2) ≤ 2*total*en x := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,l2]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun i _ => (norm_sum_le _ _)) ?_)
  refine le_trans ?_ (majorant x)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,mul_comm]
  exact mul_le_mul (entry i j) (by nlinarith [sq_nonneg (‖x i‖-‖x j‖)]) (by positivity)
    (w_nonneg _)

def mixSum (x y : Fin T → ℂ) :=
  ∑ i, ∑ j, (x i * y j) * Complex.betaIntegral (ρ (ht i)+1) (ρ (ht j)+1)

lemma mix_bound (x y : Fin T → ℂ) :
    ‖mixSum x y‖ ≤ 2*total*(en x + en y) := by
  have hf : IntervalIntegrable (fun t => ‖packet y (1-t)‖^2) volume 0 1 := by
    simpa using ((pi2 y).comp_sub_left 1).symm
  rw [mixSum,← mix]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (pij x y).norm ((pi2 x).add hf) (fun t _ => by
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖packet x t‖ - ‖packet y (1-t)‖),
        sq_nonneg ‖packet x t‖,sq_nonneg ‖packet y (1-t)‖])
  refine hu.trans ?_
  rw [intervalIntegral.integral_add (pi2 x) hf,
    intervalIntegral.integral_comp_sub_left (fun t => ‖packet y t‖^2) 1,sub_self,sub_zero,
    mul_add]
  exact add_le_add (l2_bound x) (l2_bound y)

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

variable {T : ℕ}

lemma en_nonneg (x : Fin T → ℂ) : 0 ≤ en x := sum_nonneg fun _ _ => sq_nonneg _

lemma adjust (x f : Fin T → ℂ) (h : ∀ i, ‖f i‖ ≤ 2) :
    en (fun i => x i * f i) ≤ 4 * en x := by
  rw [en,en,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h i,norm_nonneg (f i)]) (sq_nonneg _)

def C := 16 * total + 1
lemma C_pos : 0 < C := by unfold C; linarith [total_nonneg]

lemma scale_mix (x y f g : Fin T → ℂ) (hf : ∀ i, ‖f i‖ ≤ 2) (hg : ∀ i, ‖g i‖ ≤ 2) :
    ‖mixSum (fun i => x i*f i) (fun j => y j*g j)‖ ≤ 8*total*(en x+en y) := by
  apply (mix_bound _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (adjust x f hf) (adjust y g hg))
    (show 0 ≤ 2 * total by linarith [total_nonneg])).trans_eq
  ring

lemma weak (x y : Fin T → ℂ) :
    ‖∑ i, x i * act (G T) y i‖ ≤ C * (en x + en y) := by
  have he : (∑ i, x i * act (G T) y i) =
      mixSum (fun i => x i*u i) (fun j => y j*v j) +
      mixSum (fun i => x i*p i) (fun j => y j*u j) := by
    rw [mixSum,mixSum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [act,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [g_eq]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  unfold C
  linarith only [scale_mix x y u v bu bv,scale_mix x y p u bp bu,en_nonneg x,en_nonneg y]

lemma op (x : Fin T → ℂ) : en (act (G T) x) ≤ (4*C^2)*en x := by
  let y := act (G T) x
  let d := 2*C
  have hc := C_pos
  have hd : 0 < d := by unfold d; positivity
  let z := fun i => conj (y i)/(d:ℂ)
  have hsum : (∑ i, z i * act (G T) x i) = (↑(en y/d):ℂ) := by
    rw [en,sum_div]
    push_cast
    apply sum_congr rfl
    intro i _
    change conj (y i)/(d:ℂ) * y i = _
    rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hz : en z = en y / d^2 := by
    unfold en z
    simp_rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hd,div_pow,← sum_div]
  have h := weak z x
  rw [hsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (en_nonneg y) hd.le),hz] at h
  unfold d at h
  field_simp at h
  change en y ≤ _
  linarith

end GammaSketch.Wave
end

noncomputable section
namespace GammaSketch.GD
open scoped ComplexConjugate Real

private lemma half_norm (y : ℝ) :
    ‖Complex.Gamma (ρ y)‖ ^ 2 = π / Real.cosh (π*y) := by
  have hρ : 1 - ρ y = conj (ρ y) := by
    simp [ρ, map_ofNat]
    ring
  have hs : Complex.sin (π * ρ y) = (Real.cosh (π*y) : ℂ) := by
    rw [show (π:ℂ) * ρ y = ((π*y:ℝ):ℂ)*Complex.I+(π:ℂ)/2 by
      unfold ρ; push_cast; ring, Complex.sin_add_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  have h := congrArg (fun z : ℂ => ‖z‖) (Complex.Gamma_mul_Gamma_one_sub (ρ y))
  rw [hρ, Complex.Gamma_conj, hs, norm_mul, Complex.norm_conj, ← sq, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)] at h
  exact h

private lemma two_norm (t : ℝ) (ht : 0 < t) :
    ‖Complex.Gamma ((t:ℂ)*Complex.I+1+1)‖ ^ 2 =
      (1+t^2) * (t * (π / Real.sinh (π*t))) := by
  let z := (t:ℂ)*Complex.I
  have hn : ‖z‖ = t := by
    rw [show z = (t:ℂ)*Complex.I from rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ≠ 0 := norm_pos_iff.mp (hn.symm ▸ ht)
  have hz₁ : z+1 ≠ 0 := by
    intro h
    have hv := congrArg Complex.re h
    simp [z] at hv
  have hn₁ : ‖z+1‖^2 = 1+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, pow_two]
  have hc : 1 - z = conj (z+1) := by simp [z]; ring
  have hs : Complex.sin (π*z) = (Real.sinh (π*t):ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ((π*t:ℝ):ℂ)*Complex.I by
      unfold z; push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
  have h := congrArg (fun w : ℂ => ‖w‖) (Complex.Gamma_mul_Gamma_one_sub z)
  rw [hc, Complex.Gamma_conj, hs, norm_mul, Complex.norm_conj, norm_div,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))] at h
  have he : ‖Complex.Gamma (z+1)‖ = t*‖Complex.Gamma z‖ := by
    rw [Complex.Gamma_add_one z hz, norm_mul, hn]
  change ‖Complex.Gamma (z+1+1)‖ ^ 2 = _
  rw [Complex.Gamma_add_one _ hz₁, norm_mul, mul_pow, hn₁, ← h, he]
  ring

lemma size_K (N y v : ℝ) (ht : 0 < y+v) :
    ‖K N y v‖ ^ 2 =
      (π / Real.cosh (π*y) * (π / Real.cosh (π*v))) /
      ((1+(y+v)^2) * ((y+v) * (π / Real.sinh (π*(y+v))))) := by
  rw [K, E, norm_div, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    div_pow, mul_pow, half_norm, half_norm,
    show (1:ℂ)+ρ y+ρ v = ((y+v:ℝ):ℂ)*Complex.I+1+1 by
      unfold ρ; push_cast; ring, two_norm _ ht]

end GammaSketch.GD
end

noncomputable section
namespace GammaSketch
open scoped Real

namespace GD

private lemma half_cosh {x : ℝ} (hx : 2 ≤ x) :
    Real.cosh x / 2 ≤ Real.sinh x := by
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith [Real.add_one_le_exp x, Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]

private lemma ratio {y v : ℝ} (hy : 1 ≤ y) (hv : 1 ≤ v) :
    1 ≤ Real.sinh (π*(y+v)) / (Real.cosh (π*y)*Real.cosh (π*v)) := by
  have hy' := Real.cosh_pos (π*y)
  have hv' := Real.cosh_pos (π*v)
  have ha : 2 ≤ π*y := by nlinarith [Real.pi_gt_three]
  have hb : 2 ≤ π*v := by nlinarith [Real.pi_gt_three]
  rw [le_div_iff₀ (mul_pos hy' hv'), one_mul, mul_add, Real.sinh_add]
  linarith only [mul_le_mul_of_nonneg_right (half_cosh ha) hv'.le,
    mul_le_mul_of_nonneg_left (half_cosh hb) hy'.le]

private lemma degree {T t : ℝ} (hT : 1 ≤ T) (ht : 0 < t) (hu : t ≤ 4*T) :
    1 / 68 ≤ T^3 / ((1+t^2)*t) := by
  have hv : 1+t^2 ≤ 17*T^2 := by
    nlinarith [pow_le_pow_left₀ ht.le hu 2]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul hv hu ht.le (by positivity)]

lemma scaled {T y v N : ℝ} (hT : 1 ≤ T) (hy : 1 ≤ y) (hv : 1 ≤ v)
    (hu : y+v ≤ 4*T) : π/68 ≤ T*(T^2 * ‖K N y v‖^2) := by
  have ht : 0 < y+v := by linarith
  have hy' := Real.cosh_pos (π*y)
  have hv' := Real.cosh_pos (π*v)
  have hs := Real.sinh_pos_iff.mpr (show 0 < π*(y+v) by positivity)
  calc
    _ = π*(1/68)*1 := by ring
    _ ≤ π*(T^3/((1+(y+v)^2)*(y+v))) *
        (Real.sinh (π*(y+v)) / (Real.cosh (π*y)*Real.cosh (π*v))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (degree hT ht hu) Real.pi_pos.le)
        (ratio hy hv) zero_le_one (by positivity)
    _ = _ := by
      rw [size_K _ _ _ ht]
      field_simp

end GD

theorem size_lower : ∃ b : ℝ, 0 < b ∧ ∀ T : ℕ, 100 ≤ T → ∀ i j : Fin T,
    b ≤ (T:ℝ) * ‖G T i j‖^2 := by
  refine ⟨π/68, by positivity, ?_⟩
  intro T hT i j
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hi : (i.val:ℝ) < T := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < T := by exact_mod_cast j.isLt
  rw [G, norm_mul, Complex.norm_natCast, mul_pow]
  apply GD.scaled hT'
  · exact hT'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · exact hT'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · unfold ht
    linarith

end GammaSketch
end

noncomputable section
namespace GammaSketch
open Filter Finset Topology
open scoped Classical

namespace Maximal
variable {T r : ℕ}

def feasible (A : Fin T → Fin T → ℂ) (W : Fin r → Fin T → ℂ) :
    Set (Fin T → ℂ) :=
  {x | (∀ j, ‖x j‖ ≤ 1) ∧ (∀ j, ‖act A x j‖ ≤ 1) ∧
    ∀ i, (∑ j, W i j * x j) = 0}

lemma compact (A : Fin T → Fin T → ℂ) (W : Fin r → Fin T → ℂ) :
    IsCompact (feasible A W) := by
  refine (isCompact_closedBall (0 : Fin T → ℂ) 1).of_isClosed_subset ?_ ?_
  · simp only [feasible, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun j => ?_) (isClosed_iInter fun i => ?_))
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by unfold act; fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hx.1

def step (x v : Fin T → ℂ) (t : ℝ) := fun i => x i + (t:ℂ) * v i

lemma linear (u x v : Fin T → ℂ) (t : ℝ) :
    (∑ j, u j * step x v t j) = (∑ j, u j*x j) + (t:ℂ)*(∑ j, u j*v j) := by
  simp only [step, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

lemma act_step (A : Fin T → Fin T → ℂ) (x v : Fin T → ℂ) (t : ℝ) :
    act A (step x v t) = step (act A x) (act A v) t := by
  funext i
  exact linear (A i) x v t

lemma small {x v : Fin T → ℂ} (hx : ∀ j, ‖x j‖ ≤ 1)
    (hv : ∀ j, ‖x j‖ = 1 → v j = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ‖step x v t j‖ ≤ 1 := by
  rw [eventually_all]
  intro j
  rcases lt_or_eq_of_le (hx j) with hl | he
  · have hc : Continuous (fun t : ℝ => ‖step x v t j‖) := by unfold step; fun_prop
    have hh : ‖step x v 0 j‖ < 1 := by simpa [step] using hl
    exact ((hc.tendsto 0).eventually (gt_mem_nhds hh)).mono fun _ h => le_of_lt h
  · exact Eventually.of_forall (fun t => by simp [step, hv j he, he])

lemma both {A : Fin T → Fin T → ℂ} {W : Fin r → Fin T → ℂ} {x v : Fin T → ℂ}
    (hx : x ∈ feasible A W) (hw : ∀ i, (∑ j, W i j * v j) = 0)
    (hv : ∀ j, ‖x j‖ = 1 → v j = 0)
    (ha : ∀ j, ‖act A x j‖ = 1 → act A v j = 0) :
    ∃ t : ℝ, 0 < t ∧ step x v t ∈ feasible A W ∧ step x v (-t) ∈ feasible A W := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), step x v t ∈ feasible A W := by
    filter_upwards [small hx.1 hv, small hx.2.1 ha] with t h h'
    refine ⟨h, by rwa [act_step], ?_⟩
    intro i
    rw [linear, hx.2.2 i, hw i, mul_zero, add_zero]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hb := (hn.and (hneg.eventually hn)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact ((eventually_mem_nhdsWithin).and hb).exists

lemma double (x v : Fin T → ℂ) (t : ℝ) :
    en (step x v t) + en (step x v (-t)) = 2 * (en x + t^2 * en v) := by
  simp only [en, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show step x v t i = x i + (t:ℂ)*v i from rfl,
    show step x v (-t) i = x i - (t:ℂ)*v i by simp [step, sub_eq_add_neg],
    parallelogram_law_with_norm ℂ, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

end Maximal

open GammaSketch.Maximal in
theorem saturated {T r : ℕ} (A : Fin T → Fin T → ℂ) (W : Fin r → Fin T → ℂ) (a : ℝ) :
    ∃ x : Fin T → ℂ, (∀ j, ‖x j‖ ≤ 1) ∧ (∀ j, ‖act A x j‖ ≤ 1) ∧
      (∀ i, (∑ j, W i j * x j) = 0) ∧ a * en x ≤ en (act A x) ∧
      ∀ v : Fin T → ℂ, (∀ i, (∑ j, W i j * v j) = 0) →
        (∀ j, ‖x j‖ = 1 → v j = 0) →
        (∀ j, ‖act A x j‖ = 1 → act A v j = 0) → en (act A v) ≤ a * en v := by
  have hz : 0 ∈ feasible A W := by simp [feasible, act]
  have hc : Continuous (fun x => en (act A x) - a * en x) := by
    unfold en act
    fun_prop
  obtain ⟨x, hx, hm⟩ := (compact A W).exists_isMaxOn ⟨0,hz⟩ hc.continuousOn
  have hmax : ∀ y ∈ feasible A W, en (act A y) - a * en y ≤ en (act A x) - a * en x :=
    fun _ h => hm h
  refine ⟨x, hx.1, hx.2.1, hx.2.2, ?_, ?_⟩
  · apply sub_nonneg.mp
    have hh := hmax _ hz
    simpa [en, act] using hh
  intro v hw hv ha
  obtain ⟨t, ht, h₁, h₂⟩ := both hx hw hv ha
  have h₃ := hmax _ h₁
  have h₄ := hmax _ h₂
  rw [act_step] at h₃ h₄
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith only [h₃, h₄, Maximal.double (act A x) (act A v) t,
    congrArg (fun z => a*z) (Maximal.double x v t)]

end GammaSketch
end

noncomputable section
namespace GammaSketch
open Finset Module
open scoped Classical InnerProductSpace

private def ghrow {T : ℕ} (w : Fin T → ℂ) : EuclideanSpace ℂ (Fin T) :=
  WithLp.toLp 2 (star w)

private theorem ghrow_norm {T : ℕ} (w : Fin T → ℂ) :
    ‖ghrow w‖ ^ 2 = en w := by
  simp [ghrow, EuclideanSpace.norm_sq_eq, en]

private theorem ghrow_inner {T : ℕ} (w : Fin T → ℂ) (x : EuclideanSpace ℂ (Fin T)) :
    inner ℂ (ghrow w) x = ∑ j, w j * x j := by
  simp [ghrow, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

set_option maxHeartbeats 600000 in
private theorem gh_project {T : ℕ} (A : Fin T → Fin T → ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin T))) (b : ℝ)
    (h : ∀ x : S, en (act A x.val) ≤ b * en x.val) :
    ∑ i, ‖S.orthogonalProjectionOnto (ghrow (A i))‖^2 ≤ b * finrank ℂ S := by
  let B := stdOrthonormalBasis ℂ S
  calc
    _ = ∑ i, ∑ j, ‖inner ℂ (S.orthogonalProjectionOnto (ghrow (A i))) (B j)‖^2 := by
      simp_rw [B.sum_sq_norm_inner_left]
    _ = ∑ j, en (act A (B j).val) := by
      rw [sum_comm]
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ghrow_inner, en, act]
    _ ≤ ∑ _ : Fin (finrank ℂ S), b := by
      refine sum_le_sum fun j _ => ?_
      have h1 : en (B j).val = 1 := by
        change (∑ i, ‖(B j).val i‖ ^ 2) = 1
        rw [← EuclideanSpace.norm_sq_eq]
        change ‖B j‖^2 = 1
        rw [B.orthonormal.1 j, one_pow]
      simpa only [h1, mul_one] using h (B j)
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 800000 in
theorem escape {T : ℕ} (A : Fin T → Fin T → ℂ) {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hA : ∀ x, en (act A x) ≤ R * en x)
    (U : Type) [Fintype U] (F : U → Fin T → ℂ)
    (htrace : a*T + R*(Fintype.card U:ℝ) < ∑ i, ∑ j, ‖A i j‖^2) :
    ∃ x : Fin T → ℂ, (∀ u, (∑ j, F u j * x j) = 0) ∧ a * en x < en (act A x) := by
  let L : EuclideanSpace ℂ (Fin T) →ₗ[ℂ] (U → ℂ) :=
    { toFun := fun x u => ∑ j, F u j * x j
      map_add' := by intros; ext; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum, mul_left_comm] }
  let S := LinearMap.ker L
  have hS : finrank ℂ S + finrank ℂ Sᗮ = T := by
    rw [S.finrank_add_finrank_orthogonal]
    simp
  have hU : finrank ℂ Sᗮ ≤ Fintype.card U := by
    have h1 : finrank ℂ (LinearMap.range L) + finrank ℂ S = T := by
      simp only [S, L.finrank_range_add_finrank_ker]
      simp
    have h2 : finrank ℂ (LinearMap.range L) ≤ Fintype.card U := by
      simpa using (LinearMap.range L).finrank_le
    omega
  by_contra! h
  have hz (x : S) : en (act A x.val) ≤ a * en x.val := by
    have hx : L x.val = 0 := x.property
    exact h x.val (fun u => congrFun hx u)
  apply htrace.not_ge
  calc
    _ = ∑ i, ‖ghrow (A i)‖^2 := by simp_rw [ghrow_norm, en]
    _ = (∑ i, ‖S.orthogonalProjectionOnto (ghrow (A i))‖^2) +
        ∑ i, ‖Sᗮ.orthogonalProjectionOnto (ghrow (A i))‖^2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Submodule.norm_sq_eq_add_norm_sq_projection _ S
    _ ≤ a * finrank ℂ S + R * finrank ℂ Sᗮ := by
      exact add_le_add (gh_project A S a hz) (gh_project A Sᗮ R fun x => hA x.val)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show finrank ℂ S ≤ T by omega)) ha)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hR)

end GammaSketch
end

noncomputable section
namespace GammaSketch
open Finset
open scoped Classical

namespace Shield

def full {T : ℕ} (x : Fin T → ℂ) := univ.filter (fun j => ‖x j‖ = 1)

lemma count {T : ℕ} (x : Fin T → ℂ) : ((full x).card : ℝ) ≤ en x := by
  calc
    _ = ∑ _ ∈ full x, (1:ℝ) := by simp
    _ = ∑ j ∈ full x, ‖x j‖^2 := by
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2, one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma trace_le {T r : ℕ} (A : Fin T → Fin T → ℂ) (W : Fin r → Fin T → ℂ)
    {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hA : ∀ x, en (act A x) ≤ R * en x)
    (x : Fin T → ℂ) (hs : ∀ v : Fin T → ℂ, (∀ i, (∑ j, W i j * v j) = 0) →
      (∀ j, ‖x j‖ = 1 → v j = 0) →
      (∀ j, ‖act A x j‖ = 1 → act A v j = 0) → en (act A v) ≤ a * en v) :
    (∑ i, ∑ j, ‖A i j‖^2) ≤ a*T + R*((r:ℝ) + ((full x).card + ((full (act A x)).card:ℝ))) := by
  let U := Fin r ⊕ (↥(full x) ⊕ ↥(full (act A x)))
  let F : U → Fin T → ℂ :=
    Sum.elim W (Sum.elim (fun i j => if j = i.val then 1 else 0) (fun i => A i.val))
  by_contra! h
  have hh : a*T + R*(Fintype.card U : ℝ) < ∑ i, ∑ j, ‖A i j‖^2 := by
    simpa [U] using h
  obtain ⟨v, hv, he⟩ := escape A hR ha hA U F hh
  apply he.not_ge
  apply hs v (fun i => hv (.inl i))
  · intro j hj
    have hm : j ∈ full x := mem_filter.mpr ⟨mem_univ j, hj⟩
    simpa [F] using hv (.inr (.inl ⟨j,hm⟩))
  · intro j hj
    have hm : j ∈ full (act A x) := mem_filter.mpr ⟨mem_univ j, hj⟩
    exact hv (.inr (.inr ⟨j,hm⟩))

end Shield

theorem shield (b R : ℝ) (hb : 0 < b) (hR : 0 < R) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (T : ℕ) (A : Fin T → Fin T → ℂ),
    (∀ x, en (act A x) ≤ R * en x) → b*T ≤ (∑ i, ∑ j, ‖A i j‖^2) →
    ∀ r : ℕ, (r:ℝ) < c*T → ∀ W : Fin r → Fin T → ℂ,
    ∃ x : Fin T → ℂ, (∀ i, (∑ j, W i j * x j) = 0) ∧
      (∀ j, ‖x j‖ ≤ 1 ∧ ‖act A x j‖ ≤ 1) ∧ ε*T ≤ en (act A x) := by
  let c := b/(4*R)
  let d := min (b/2) 1
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c,d*c/2,hc,by positivity,?_⟩
  intro T A hA htr r hr W
  obtain ⟨x, hx, hAx, hw, he, hs⟩ := saturated A W (b/2)
  refine ⟨x,hw,fun j => ⟨hx j,hAx j⟩,?_⟩
  have hcnt := htr.trans (Shield.trace_le A W hR.le (by positivity) hA x hs)
  have hscale : R * (c*T) = b*T/4 := by unfold c; field_simp
  have hm : c*T ≤ ((Shield.full x).card:ℝ) + (Shield.full (act A x)).card := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hcnt, mul_lt_mul_of_pos_left hr hR, hscale]
  have h₁ : d * ((Shield.full x).card : ℝ) ≤ en (act A x) :=
    (mul_le_mul (min_le_left _ _) (Shield.count x) (by positivity) (by positivity)).trans he
  have h₂ : d * ((Shield.full (act A x)).card : ℝ) ≤ en (act A x) :=
    (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans (Shield.count _)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hm hd.le]

end GammaSketch
end

noncomputable section
namespace GammaSketch.Polar
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

variable {T : ℕ}

def Q (x : Fin T → ℂ) := ∑ i, ∑ j, x i * x j * K ((T:ℝ)^3) (ht i) (ht j)

lemma symm (i j : Fin T) : G T i j = G T j i := by
  rw [G,G,K,K,add_comm (ht i) (ht j),mul_comm (Complex.Gamma (ρ (ht i))), add_right_comm 1 (ρ (ht i)) (ρ (ht j))]

def B (x y : Fin T → ℂ) := ∑ i, ∑ j, y i * (G T i j * x j)

lemma flip (x y : Fin T → ℂ) : B x y = B y x := by
  rw [B,B,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [symm j i]
  ring

lemma polarization (x y : Fin T → ℂ) :
    (T:ℂ) * (Q (fun i => (y i+x i)/2) - Q (fun i => (y i-x i)/2)) = B x y := by
  calc
    _ = (B x y + B y x)/2 := by
      unfold Q B
      rw [← sum_sub_distrib, mul_sum,← sum_add_distrib,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,sum_div]
      refine sum_congr rfl fun j _ => ?_
      unfold G
      ring
    _ = _ := by rw [flip y x]; ring

lemma norm_quad (x : Fin T → ℂ) :
    ‖B x (fun i => conj (act (G T) x i))‖ = en (act (G T) x) := by
  have he : B x (fun i => conj (act (G T) x i)) = (en (act (G T) x):ℂ) := by
    unfold B en
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,mul_comm]
    change act (G T) x i * conj (act (G T) x i) = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma indistinguishable {r : ℕ} (W : Fin r → Fin T → ℂ)
    (x y : Fin T → ℂ) (hw : ∀ i, (∑ j, W i j * x j) = 0) (i : Fin r) :
    (∑ j, W i j * ((y j+x j)/2)) = ∑ j, W i j * ((y j-x j)/2) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib,← hw i]
  exact sum_congr rfl fun j _ => by ring

lemma same {r : ℕ} (hT : 0 < T) (W : Fin r → Fin T → ℂ) (ε : ℝ) (x : Fin T → ℂ)
    (hw : ∀ i, (∑ j, W i j * x j) = 0)
    (hc : ∀ j, ‖x j‖ ≤ 1 ∧ ‖act (G T) x j‖ ≤ 1)
    (he : ε*T ≤ en (act (G T) x)) :
    ∃ a b : Fin T → ℂ, (∀ j, ‖a j‖ ≤ 1 ∧ ‖b j‖ ≤ 1) ∧
      (∀ i, (∑ j, W i j * a j) = ∑ j, W i j * b j) ∧ ε ≤ ‖Q a-Q b‖ := by
  let y := fun i => conj (act (G T) x i)
  refine ⟨fun i => (y i+x i)/2,fun i => (y i-x i)/2,?_,indistinguishable W x y hw,?_⟩
  · intro j
    have hy : ‖y j‖ ≤ 1 := by unfold y; rw [RCLike.norm_conj]; exact (hc j).2
    rw [norm_div,norm_div,Complex.norm_ofNat]
    constructor <;> linarith [norm_add_le (y j) (x j),norm_sub_le (y j) (x j),(hc j).1]
  · rw [← norm_quad,← polarization, norm_mul,Complex.norm_natCast] at he
    exact le_of_mul_le_mul_left (by rw [mul_comm (T:ℝ) ε]; exact he) (show (0:ℝ) < T by positivity)

end GammaSketch.Polar
end

noncomputable section
namespace GammaSketch
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

lemma lower {T : ℕ} (hT : 0 < T) {b : ℝ}
    (h : ∀ i j : Fin T, b ≤ (T:ℝ) * ‖G T i j‖^2) :
    b*T ≤ ∑ i, ∑ j, ‖G T i j‖^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ) by positivity)
  calc
    _ = ∑ _ : Fin T, ∑ _ : Fin T, b := by
      rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      simp_rw [mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem loss :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ t : ℕ, 100 ≤ t ∧ ∀ T : ℕ, t ≤ T →
    ∀ r : ℕ, (r:ℝ) < c*T → ∀ W : Fin r → Fin T → ℂ,
    ∃ a b : Fin T → ℂ, (∀ j, ‖a j‖ ≤ 1 ∧ ‖b j‖ ≤ 1) ∧
    (∀ i, (∑ j, W i j * a j) = ∑ j, W i j * b j) ∧ ε ≤ ‖Polar.Q a-Polar.Q b‖ := by
  obtain ⟨b,hb,h⟩ := size_lower
  have hC := Wave.C_pos
  obtain ⟨c,ε,hc,hε,H⟩ := shield b (4*Wave.C^2) hb (by positivity)
  refine ⟨c,ε,hc,hε,100,le_rfl,?_⟩
  intro T ht r hr W
  have hT : 0 < T := by omega
  obtain ⟨x,hw,hx,he⟩ := H T (G T) Wave.op (lower hT (h T ht)) r hr W
  exact Polar.same hT W ε x hw hx he

end GammaSketch
end

theorem Conjectures.TriangleLogSaving.Mbr07 : (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
 E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ t : ℕ, 100 ≤ t ∧ ∀ T : ℕ, t ≤ T →
let Q := fun a : Fin T → ℂ =>
 ∑ j, ∑ k, a j * a k * K ((T:ℝ)^3) ((T:ℝ)+j.val) ((T:ℝ)+k.val)
∀ r : ℕ, (r:ℝ) < c*T → ∀ W : Fin r → Fin T → ℂ,
∃ a b : Fin T → ℂ, (∀ j, ‖a j‖ ≤ 1 ∧ ‖b j‖ ≤ 1) ∧
 (∀ i, (∑ j, W i j * a j) = ∑ j, W i j * b j) ∧ ε ≤ ‖Q a-Q b‖) := by
  exact GammaSketch.loss
