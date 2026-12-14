import Mathlib

namespace Vaaler
open MeasureTheory
noncomputable section
def r (n : ℕ) : ℝ := n / (n+1:ℝ)
def B (n : ℕ) (t : ℝ) : ℝ :=
  ‖(∑ j ∈ Finset.range n, ((r n:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^j) / ((n:ℂ)+1)‖^2
def mass (n : ℕ) := ∫ u in -Real.pi..Real.pi, (B n u)^2
def A (n : ℕ) (c t : ℝ) := (∫ u in -c..c, (B n (t-u))^2) / mass n
def J (n : ℕ) (c t : ℝ) := B n (t-c) + B n (t+c)
def U (m : ℕ) (t : ℝ) : ℝ :=
  ((Finset.Icc 0 m).sum (fun j =>
    Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re
def mu (a b : ℝ) : ℝ :=
  (2 / Real.pi) * intervalIntegral (fun t : ℝ => (Real.sin t) ^ 2) a b MeasureTheory.volume
end
end Vaaler

namespace Vaaler
open Finset

def CosPoly (M : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∀ t, f t = ∑ j ∈ Finset.Icc 0 M, a j * Real.cos (j*t)

variable {M N : ℕ} {f g : ℝ → ℝ}

theorem CosPoly.add (hf : CosPoly M f) (hg : CosPoly M g) :
    CosPoly M (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun j => a j + b j, fun t => ?_⟩
  simp only [ha,hb,add_mul,Finset.sum_add_distrib]

theorem CosPoly.sub (hf : CosPoly M f) (hg : CosPoly M g) :
    CosPoly M (fun t => f t - g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun j => a j - b j, fun t => ?_⟩
  simp only [ha,hb,sub_mul,Finset.sum_sub_distrib]

theorem CosPoly.smul (hf : CosPoly M f) (c : ℝ) :
    CosPoly M (fun t => c * f t) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun j => c * a j, fun t => ?_⟩
  simp only [ha,Finset.mul_sum,mul_assoc]

theorem CosPoly.mono (hf : CosPoly M f) (h : M ≤ N) : CosPoly N f := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun j => if j ≤ M then a j else 0, fun t => ?_⟩
  rw [ha]
  have e : Icc 0 M = (Icc 0 N).filter (fun j => j ≤ M) := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  rw [e,Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j ≤ M <;> simp [hj]

theorem CosPoly.const (M : ℕ) (c : ℝ) : CosPoly M (fun _ => c) := by
  refine ⟨fun j => if j = 0 then c else 0, fun t => ?_⟩
  simp [ite_mul]

end Vaaler

namespace Vaaler
open Finset MeasureTheory
noncomputable section

variable {M N : ℕ} {f g : ℝ → ℝ}

theorem CosPoly.cos {j : ℕ} (hj : j ≤ M) : CosPoly M (fun t => Real.cos (j*t)) := by
  refine ⟨fun i => if i = j then 1 else 0, fun t => ?_⟩
  simp [ite_mul,hj]

theorem CosPoly.sum {ι : Type} (S : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, CosPoly M (F i)) :
    CosPoly M (fun t => ∑ i ∈ S, F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CosPoly.const M 0
  | @insert a S ha ih =>
    have h1 := h a (mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using h1.add h2

theorem CosPoly.diffCos (j k : ℕ) (hj : j ≤ M) (hk : k ≤ M) :
    CosPoly M (fun t => Real.cos (((j:ℝ)-k)*t)) := by
  rcases le_total k j with e|e
  · simpa only [Nat.cast_sub e] using CosPoly.cos (show j-k ≤ M by omega)
  · have h (t : ℝ) : Real.cos (((j:ℝ)-k)*t) = Real.cos (((k:ℝ)-j)*t) := by
      rw [← Real.cos_neg,← neg_mul,neg_sub]
    simp_rw [h]
    simpa only [Nat.cast_sub e] using CosPoly.cos (show k-j ≤ M by omega)

theorem CosPoly.mul (hf : CosPoly M f) (hg : CosPoly N g) :
    CosPoly (M+N) (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  simp_rw [ha,hb,Finset.sum_mul_sum]
  refine CosPoly.sum _ (fun i t => ∑ j ∈ Icc 0 N, a i * Real.cos (i*t) * (b j * Real.cos (j*t)))
    (fun i hi => ?_)
  refine CosPoly.sum _ (fun j t => a i * Real.cos (i*t) * (b j * Real.cos (j*t))) (fun j hj => ?_)
  rw [mem_Icc] at hi hj
  have hs := CosPoly.cos (show i+j ≤ M+N by omega)
  have hd := CosPoly.diffCos i j (by omega : i ≤ M+N) (by omega)
  convert (hs.add hd).smul (a i*b j/2) using 1
  ext t
  rw [Nat.cast_add,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  ring

private theorem re_pair (x t : ℝ) (j k : ℕ) :
    (((x:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^j *
      (starRingEnd ℂ) (((x:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^k)).re =
      (x^j * x^k) * Real.cos (((j:ℝ)-k)*t) := by
  rw [mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
      map_mul,map_pow,← Complex.exp_conj]
  have e : (starRingEnd ℂ) ((k:ℂ) * (t * Complex.I)) = -(k * (t * Complex.I)) := by simp
  rw [e,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.exp_add,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  have eh : (j:ℂ)*(t*Complex.I) + -(k*(t*Complex.I)) =
      (((j:ℝ)-k)*t:ℝ)*Complex.I := by push_cast; ring
  rw [eh,Complex.exp_ofReal_mul_I_re]

theorem B_cos (n : ℕ) : CosPoly n (B n) := by
  let F := fun t => ∑ j ∈ range n, ∑ k ∈ range n,
    (r n ^ j * r n ^ k) * Real.cos (((j:ℝ)-k)*t)
  have hp : CosPoly n F := by
    refine CosPoly.sum (range n) (fun j t => ∑ k ∈ range n,
      (r n ^ j * r n ^ k) * Real.cos (((j:ℝ)-k)*t)) (fun j hj => ?_)
    refine CosPoly.sum (range n) (fun k t =>
      (r n ^ j * r n ^ k) * Real.cos (((j:ℝ)-k)*t)) (fun k hk => ?_)
    exact (CosPoly.diffCos j k (mem_range.mp hj).le (mem_range.mp hk).le).smul _
  convert hp.smul ((‖(n:ℂ)+1‖ ^ 2)⁻¹) using 1
  ext t
  have h (x : ℂ) : ‖x‖^2 = (x * (starRingEnd ℂ) x).re := by
    rw [Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  unfold B
  rw [norm_div,div_pow,div_eq_inv_mul]
  congr 1
  rw [h,map_sum,sum_mul_sum]
  simp only [Complex.re_sum,re_pair,F]

theorem CosPoly.sym_shift (hf : CosPoly M f) (c : ℝ) :
    CosPoly M (fun t => f (t-c) + f (t+c)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun j => 2 * a j * Real.cos (j*c), fun t => ?_⟩
  dsimp only
  rw [ha,ha,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring

theorem CosPoly.integral_shift (hf : CosPoly M f) (c : ℝ) :
    CosPoly M (fun t => ∫ u in -c..c, f (t-u)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun j => a j * ∫ u in -c..c, Real.cos (j*u), fun t => ?_⟩
  simp_rw [ha]
  rw [intervalIntegral.integral_finsetSum (f := fun j u => a j * Real.cos (j*(t-u)))
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : (∫ u in -c..c, Real.sin (j*u)) = 0 := by
    have e := intervalIntegral.integral_comp_neg (a := -c) (b := c) (fun u => Real.sin (j*u))
    simp only [mul_neg,Real.sin_neg,intervalIntegral.integral_neg,neg_neg] at e
    linarith
  rw [intervalIntegral.integral_const_mul]
  simp_rw [mul_sub,Real.cos_sub]
  rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hs]
  ring

theorem A_cos {n M : ℕ} (h : 2*n ≤ M) (c : ℝ) : CosPoly M (A n c) := by
  have hp := (B_cos n).mul (B_cos n)
  have hh := (hp.integral_shift c).smul ((mass n)⁻¹)
  unfold A
  simpa only [div_eq_inv_mul,sq] using hh.mono (by omega : n+n ≤ M)

theorem J_cos {n M : ℕ} (h : 2*n ≤ M) (c : ℝ) : CosPoly M (J n c) :=
  ((B_cos n).sym_shift c).mono (by omega)

end
end Vaaler

namespace Vaaler
open Finset Real
noncomputable section

private lemma U_cos (m : ℕ) (t : ℝ) :
    U m t = ∑ j ∈ range (m+1), cos ((2*(j:ℝ)-m)*t) := by
  have h : Icc 0 m = range (m+1) := by ext; simp
  simp only [U,h,Complex.re_sum,Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

lemma U_sin (m : ℕ) (t : ℝ) : Real.sin t * U m t = Real.sin (((m+1 : ℕ) : ℝ) * t) := by
  let f (j : ℕ) := sin ((2*(j:ℝ)-m-1)*t)
  have h (j : ℕ) : 2 * sin t * cos ((2*(j:ℝ)-m)*t) = f (j+1) - f j := by
    unfold f
    rw [show (2*((j+1:ℕ):ℝ)-m-1)*t=(2*(j:ℝ)-m)*t+t by push_cast; ring,
        sub_mul (2*(j:ℝ)-m) 1 t,one_mul,Real.sin_add,Real.sin_sub]
    ring
  have h₁ : f (m+1) = sin (((m+1:ℕ):ℝ)*t) := by
    unfold f
    push_cast
    ring_nf
  have h₂ : f 0 = -sin (((m+1:ℕ):ℝ)*t) := by
    unfold f
    rw [← Real.sin_neg]
    push_cast
    ring_nf
  have he : 2 * sin t * U m t = 2 * sin (((m+1:ℕ):ℝ)*t) := by
    rw [U_cos,Finset.mul_sum]
    simp only [h,sum_range_sub,h₁,h₂]
    ring
  linarith

private lemma u_zero (t : ℝ) : U 0 t = 1 := by simp [U_cos]
private lemma u_one (t : ℝ) : U 1 t = 2 * cos t := by
  rw [U_cos]
  norm_num [sum_range_succ]
  ring

private lemma u_shift (m : ℕ) (t : ℝ) :
    U (m+2) t = U m t + 2*cos (((m+2:ℕ):ℝ)*t) := by
  rw [U_cos,U_cos,sum_range_succ,sum_range_succ']
  have h (i : ℕ) : 2*((i+1:ℕ):ℝ)-((m+2:ℕ):ℝ) = 2*(i:ℝ)-m := by
    push_cast
    ring
  have e : 2*((m+2:ℕ):ℝ)-((m+2:ℕ):ℝ) = ((m+2:ℕ):ℝ) := by ring
  rw [e]
  simp only [h,Nat.cast_zero,mul_zero,zero_sub,neg_mul,Real.cos_neg]
  ring

private lemma int_cos (k : ℤ) :
    (∫ t in 0..π, cos ((k:ℝ)*t)) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [ite_eq_right hk,intervalIntegral.integral_comp_mul_left _ hkr, integral_cos,
    mul_zero, Real.sin_zero,Real.sin_int_mul_pi]
  simp

private def wave (m : ℕ) (t : ℝ) := sin (((m+1:ℕ):ℝ)*t)

private lemma orth (m n : ℕ) :
    (2/π) * (∫ t in 0..π, wave m t * wave n t) = if m = n then 1 else 0 := by
  let p := (m:ℤ) - (n:ℤ)
  let q := (m:ℤ) + (n:ℤ) + 2
  have e : (fun t => wave m t * wave n t) =
      (fun t => (cos ((p:ℝ)*t) - cos ((q:ℝ)*t))/2) := by
    funext t
    rw [show (p:ℝ)*t = ((m+1:ℕ):ℝ)*t - ((n+1:ℕ):ℝ)*t by unfold p; push_cast; ring,
      show (q:ℝ)*t = ((m+1:ℕ):ℝ)*t + ((n+1:ℕ):ℝ)*t by unfold q; push_cast; ring,
      cos_sub, cos_add, wave, wave]
    ring
  have hc (r : ℤ) : Continuous (fun t => cos ((r:ℝ)*t)) := by fun_prop
  rw [e,intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hc p).intervalIntegrable _ _) ((hc q).intervalIntegrable _ _), int_cos,int_cos,
      ite_eq_right (show q ≠ 0 by unfold q; omega),sub_zero]
  by_cases h : m = n
  · rw [ite_eq_left h,ite_eq_left (show p = 0 by unfold p;omega)]
    field_simp [pi_ne_zero]
  rw [ite_eq_right h,ite_eq_right (show p ≠ 0 by unfold p;omega)]
  ring

lemma U_int (m : ℕ) : (2 / Real.pi) * intervalIntegral
    (fun t : ℝ => U m t * (Real.sin t)^2) 0 Real.pi MeasureTheory.volume =
    if m = 0 then 1 else 0 := by
  have e : (fun t : ℝ => U m t * (sin t)^2) = fun t => wave m t * wave 0 t := by
    funext t
    simp only [wave,← U_sin,u_zero]
    ring
  rw [e]
  exact orth m 0

private lemma repr_one {M j : ℕ} (hj : j ≤ M) :
    ∃ a : ℕ → ℝ, ∀ t : ℝ,
      ∑ m ∈ Icc 0 M, a m * U m t = cos ((j:ℝ)*t) := by
  let d (i m : ℕ) : ℝ := if m=i then 1 else 0
  have e (i : ℕ) (hi : i ≤ M) (t : ℝ) :
      ∑ m ∈ Icc 0 M, d i m * U m t = U i t := by
    simp [d,ite_mul,hi]
  match j with
  | 0 =>
    exact ⟨d 0,fun t => by rw [e 0 hj t]; simp [u_zero]⟩
  | 1 =>
    refine ⟨fun m => (1/2) * d 1 m,fun t => ?_⟩
    simp only [mul_assoc,← Finset.mul_sum,e 1 hj,u_one,Nat.cast_one,one_mul]
    ring
  | n+2 =>
    refine ⟨fun m => (1/2)*(d (n+2) m - d n m),fun t => ?_⟩
    simp only [mul_assoc,← Finset.mul_sum,sub_mul,sum_sub_distrib,e _ hj,
      e n (by omega),u_shift]
    ring

private lemma repr_all {M : ℕ} {f : ℝ → ℝ} (h : CosPoly M f) :
    ∃ b : ℕ → ℝ, ∀ t, ∑ m ∈ Icc 0 M, b m * U m t = f t := by
  obtain ⟨a,ha⟩ := h
  have he (j : ℕ) : ∃ c : ℕ → ℝ, j ≤ M → ∀ t,
      ∑ m ∈ Icc 0 M, c m * U m t = cos ((j:ℝ)*t) := by
    by_cases hj : j ≤ M
    · obtain ⟨u,hu⟩ := repr_one hj
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun hh => (hj hh).elim⟩
  choose c hc using he
  refine ⟨fun m => ∑ j ∈ Icc 0 M, a j * c j m,fun t => ?_⟩
  rw [ha]
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum,hc j (mem_Icc.mp hj).2 t]

private lemma coeff_eq {M : ℕ} {f : ℝ → ℝ} (b : ℕ → ℝ)
    (hb : ∀ t, ∑ m ∈ Icc 0 M, b m * U m t = f t) (i : ℕ) (hi : i ≤ M) :
    b i = (2/π) * (∫ t in 0..π, f t * sin t * wave i t) := by
  let g (m : ℕ) (t : ℝ) := b m * (wave m t * wave i t)
  have he : (fun t => f t * sin t * wave i t) = fun t => ∑ m ∈ Icc 0 M, g m t := by
    funext t
    rw [← hb]
    simp only [Finset.sum_mul]
    apply sum_congr rfl
    intro m _
    have h : sin t * U m t = wave m t := U_sin m t
    unfold g
    rw [← h]
    ring
  have hc (m : ℕ) : Continuous (g m) := by unfold g wave; fun_prop
  rw [he,intervalIntegral.integral_finsetSum (f:=g) (fun m _ => (hc m).intervalIntegrable _ _),
    Finset.mul_sum]
  have he' (m : ℕ) :
      (2/π) * (∫ t in 0..π, g m t) = if m=i then b m else 0 := by
    unfold g
    rw [intervalIntegral.integral_const_mul,mul_left_comm,orth,mul_ite,mul_one,mul_zero]
  simp only [he',sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨Nat.zero_le _,hi⟩)]

lemma expansion {M : ℕ} {f : ℝ → ℝ} (h : CosPoly M f) {K : ℝ}
    (hk : ∀ t, 0 ≤ t → t ≤ Real.pi → |f t| ≤ K) :
    ∃ b : ℕ → ℝ, (∀ i ≤ M, |b i| ≤ 10*K) ∧ b 0 =
      (2/Real.pi) * intervalIntegral (fun t : ℝ => f t * Real.sin t^2) 0 Real.pi MeasureTheory.volume ∧
      ∀ t : ℝ, (Finset.Icc 0 M).sum (fun m => b m * U m t) = f t := by
  obtain ⟨b,hb⟩ := repr_all h
  refine ⟨b,?_,?_,hb⟩
  · intro i hi
    rw [coeff_eq b hb i hi,abs_mul,abs_of_pos (show 0 < 2/π by positivity)]
    have hh (x : ℝ) (hx : x ∈ Set.uIoc 0 π) : ‖f x * sin x * wave i x‖ ≤ K := by
      rw [Set.uIoc_of_le pi_pos.le] at hx
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      apply (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      apply (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      exact hk x hx.1.le hx.2
    have hv := intervalIntegral.norm_integral_le_of_norm_le_const hh
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos pi_pos] at hv
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2/π)).trans
    have hK : 0 ≤ K := (abs_nonneg _).trans (hk 0 le_rfl pi_pos.le)
    rw [show 2/π * (K*π) = 2*K by field_simp [pi_ne_zero]]
    linarith
  rw [coeff_eq b hb 0 (Nat.zero_le M)]
  simp [wave,pow_two,mul_assoc]

end
end Vaaler

namespace Vaaler
open Complex MeasureTheory
noncomputable section

private def q (n : ℕ) (t : ℝ) : ℂ := (r n:ℂ)*exp ((t:ℂ)*I)
private def D (n : ℕ) (t : ℝ) : ℝ := 1+2*n*((n:ℝ)+1)*(1-Real.cos t)

private lemma rpos (n : ℕ) : 0 ≤ r n := by unfold r; positivity

private lemma rle (n : ℕ) : r n ≤ 1 := by
  unfold r
  exact (div_le_one (by positivity)).mpr (by linarith)

private lemma qnorm (n : ℕ) (t : ℝ) : ‖q n t‖ = r n := by
  rw [q,norm_mul,norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg (rpos n)]

private lemma rp {n : ℕ} (hn : 1 ≤ n) : r n ^ n ≤ 1/2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : 2 ≤ (1+1/(n:ℝ))^n := by
    have hq : -2 ≤ 1/(n:ℝ) := by linarith [show 0 < 1/(n:ℝ) by positivity]
    apply le_trans _ (one_add_mul_le_pow hq n)
    rw [mul_one_div,div_self hn'.ne']
    norm_num
  rw [show r n = (1+1/(n:ℝ))⁻¹ by unfold r; field_simp,inv_pow,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) h1

private lemma Dpos (n : ℕ) (t : ℝ) : 0 < D n t := by
  have : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  unfold D
  positivity

private lemma Dnorm (n : ℕ) (t : ℝ) :
    D n t = ((n:ℝ)+1)^2 * ‖1-q n t‖^2 := by
  have hq : (q n t).re = r n * Real.cos t := by
    rw [q,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_ofReal_mul_I_re]
  rw [←normSq_eq_norm_sq,normSq_sub,normSq_one,normSq_eq_norm_sq,qnorm,one_mul,
    conj_re,hq]
  unfold D r
  field_simp
  ring

private lemma identity (n : ℕ) (t : ℝ) :
    B n t * D n t = ‖1 - (q n t)^n‖^2 := by
  change ‖(∑ j ∈ Finset.range n,(q n t)^j)/((n:ℂ)+1)‖^2 * _ = _
  have he : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    exact_mod_cast (Complex.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity))
  rw [Dnorm,norm_div,he,div_pow,←geom_sum_mul_neg,norm_mul,mul_pow]
  field_simp

private lemma Blo {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : 1/4 ≤ B n t * D n t := by
  rw [identity]
  have hh := norm_sub_norm_le (1:ℂ) ((q n t)^n)
  rw [norm_one,norm_pow,qnorm] at hh
  have : 1/2 ≤ ‖1-(q n t)^n‖ := by linarith [rp hn]
  nlinarith

private lemma Bhi (n : ℕ) (t : ℝ) : B n t * D n t ≤ 4 := by
  rw [identity]
  have hh := norm_sub_le (1:ℂ) ((q n t)^n)
  rw [norm_one,norm_pow,qnorm] at hh
  have : ‖1-(q n t)^n‖ ≤ 2 := by linarith [pow_le_one₀ (rpos n) (rle n) (n:=n)]
  nlinarith [norm_nonneg (1-(q n t)^n)]

private lemma Bnn (n : ℕ) (t : ℝ) : 0 ≤ B n t := sq_nonneg _

private lemma Ble (n : ℕ) (t : ℝ) : B n t ≤ 1 := by
  change ‖(∑ j ∈ Finset.range n,(q n t)^j)/((n:ℂ)+1)‖^2 ≤ _
  apply pow_le_one₀ (norm_nonneg _)
  have he : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    exact_mod_cast (Complex.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity))
  rw [norm_div,he,div_le_one (by positivity)]
  have hh (j : ℕ) (_ : j ∈ Finset.range n) : ‖q n t ^ j‖ ≤ (1:ℝ) := by
    rw [norm_pow,qnorm]
    exact pow_le_one₀ (rpos n) (rle n)
  exact (norm_sum_le_of_le _ hh).trans (by simp)

lemma J_bound (n : ℕ) (c t : ℝ) : 0 ≤ J n c t ∧ J n c t ≤ 2 := by
  unfold J
  exact ⟨add_nonneg (Bnn ..) (Bnn ..),(add_le_add (Ble ..) (Ble ..)).trans (by norm_num)⟩

private lemma comp {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (hab : Real.cos a ≤ Real.cos b) :
    B n a ≤ 16 * B n b := by
  have hh : D n b ≤ D n a := by unfold D; gcongr
  apply le_of_mul_le_mul_right _ (Dpos n b)
  calc
    _ ≤ B n a * D n a := mul_le_mul_of_nonneg_left hh (Bnn ..)
    _ ≤ 4 := Bhi _ _
    _ ≤ _ := by linarith [Blo hn b]

private lemma Bcont (n : ℕ) : Continuous (B n) := by unfold B; fun_prop

private lemma Bper (n : ℕ) : Function.Periodic (B n) (2*Real.pi) := by
  intro t
  unfold B
  rw [ofReal_add,add_mul,exp_add,ofReal_mul,ofReal_ofNat,exp_two_pi_mul_I,mul_one]

end
end Vaaler

namespace Vaaler
open Real MeasureTheory
noncomputable section

private lemma blow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1/((n:ℝ)+1)) :
    1/8 ≤ B n t := by
  have h1 : ((n:ℝ)+1)*|t| ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ht
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,sq_abs,one_pow] at h2
  have hd : D n t ≤ 2 := by
    have he := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t))
      (show (0:ℝ) ≤ 2*n*((n:ℝ)+1) by positivity)
    unfold D
    nlinarith [show 0 ≤ ((n:ℝ)+1)*t^2 by positivity]
  nlinarith [Blo hn t,mul_le_mul_of_nonneg_left hd (Bnn n t)]

private lemma bhigh (n : ℕ) {t : ℝ} (ht : |t| ≤ π) :
    B n t ≤ 4 * (1+((2*n/π)*t)^2)⁻¹ := by
  have he := cos_le_one_sub_mul_cos_sq ht
  have h1 : ((2*n/π)*t)^2 = 2*n*(n:ℝ)*(2/π^2*t^2) := by field_simp
  have hd : 1+((2*n/π)*t)^2 ≤ D n t := by
    rw [h1,D]
    have ht' : 2/π^2*t^2 ≤ 1 - cos t := by linarith
    gcongr
    linarith
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd (Bnn ..)).trans (Bhi ..)

private lemma btot {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in -π..π, B n t) ≤ 32/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := 2*n/π
  have hd : 0 < d := by unfold d; positivity
  have hc : Continuous (fun t : ℝ => 4*(1+(d*t)^2)⁻¹) := by fun_prop (disch := intro x; positivity)
  have hp : -π ≤ π := by linarith [pi_pos]
  apply (intervalIntegral.integral_mono_on hp ((Bcont n).intervalIntegrable ..)
    (hc.intervalIntegrable ..) (fun t ht => bhigh n (abs_le.mpr ht))).trans
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => (1+x^2)⁻¹) hd.ne',
    integral_inv_one_add_sq,smul_eq_mul]
  calc
    _ ≤ 4*(d⁻¹*π) := by
      gcongr
      linarith [arctan_lt_pi_div_two (d*π),neg_pi_div_two_lt_arctan (d*(-π))]
    _ = 2*π^2/n := by unfold d;field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pi_pos, Real.pi_lt_four]) hn'.le

private lemma full_arc {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ t in a..a + 2*π, f t) = (∫ t in -π..π, f t) := by
  have he := h.intervalIntegral_add_eq a (-π)
  rwa [show -π+2*π = π by ring] at he

private lemma part_arc {f : ℝ → ℝ} (h : Function.Periodic f (2*π))
    (hc : Continuous f) (hn : ∀ t, 0 ≤ f t) {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a+2*π) :
    (∫ t in a..b, f t) ≤ (∫ t in -π..π, f t) := by
  rw [←full_arc h a]
  exact intervalIntegral.integral_mono_interval le_rfl ha hb
    (Filter.Eventually.of_forall hn) (hc.intervalIntegrable ..)

private lemma part_b {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a+2*π) :
    (∫ t in a..b, B n t) ≤ 32/(n:ℝ) :=
  (part_arc (Bper n) (Bcont n) (Bnn n) ha hb).trans (btot hn)

lemma J_integral {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : (∫ t in (0:ℝ)..π, J n c t) ≤ 64 / (n:ℝ) := by
  have hc : Continuous (B n) := Bcont n
  unfold J
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right]
  have h := pi_pos
  exact (add_le_add (part_b hn (by linarith) (by linarith))
    (part_b hn (by linarith) (by linarith))).trans (le_of_eq (by ring))

private lemma mass_lb {n : ℕ} (hn : 1 ≤ n) : 1/(64*n:ℝ) ≤ mass n := by
  let w := 1/((n:ℝ)+1)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ π := by
    have h0 : w ≤ 1 := by unfold w;rw [div_le_one (by positivity)];simp
    linarith [pi_gt_three]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ ∫ _ in -w..w, ((1:ℝ)/8)^2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold w
      field_simp
      linarith
    _ ≤ ∫ t in -w..w, (B n t)^2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (((Bcont n).pow 2).intervalIntegrable ..)
        (fun t ht => pow_le_pow_left₀ (by norm_num) (blow hn (abs_le.mpr ht)) _)
    _ ≤ mass n := intervalIntegral.integral_mono_interval (neg_le_neg hw') (by linarith) hw'
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (((Bcont n).pow 2).intervalIntegrable ..)

end
end Vaaler

namespace Vaaler
open Real MeasureTheory
noncomputable section

private lemma full_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mass n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le (by positivity) (mass_lb hn)

private lemma B2per (n : ℕ) : Function.Periodic (fun t => B n t ^ 2) (2*π) :=
  fun t => congrArg (fun y => y^2) (Bper n t)

private lemma arc_form (n : ℕ) (c t : ℝ) :
    A n c t = (∫ u in t-c..t+c, B n u ^ 2) / mass n := by
  unfold A
  rw [intervalIntegral.integral_comp_sub_left (fun x => B n x ^ 2),sub_neg_eq_add]

lemma A_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ π) (t : ℝ) :
    0 ≤ A n c t ∧ A n c t ≤ 1 := by
  rw [arc_form,div_le_one (full_pos hn)]
  exact ⟨div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith)
    (fun _ => sq_nonneg _)) (full_pos hn).le,
    part_arc (B2per n) ((Bcont n).pow 2) (fun _ => sq_nonneg _) (by linarith) (by linarith)⟩

private lemma arc_cos {d u : ℝ} (hl : |d| ≤ u) (hu : u ≤ 2*π-|d|) :
    cos u ≤ cos d := by
  rw [←cos_abs d]
  rcases le_total u π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h hl
  rw [← cos_two_pi_sub u]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)

private lemma err {n : ℕ} (hn : 1 ≤ n) {a b c t : ℝ} (ha : |t-c| ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*π-|t-c|) :
    (∫ u in a..b, B n u ^ 2) / mass n ≤ 65536 * J n c t := by
  have hj := (J_bound n c t).1
  have hs : 32/(n:ℝ) ≤ 4096 * mass n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ 4096 * (1/(64*n:ℝ)) := by field_simp;norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mass_lb hn) (by norm_num)
  rw [div_le_iff₀ (full_pos hn)]
  have h : Continuous (fun u => 16 * J n c t * B n u) := continuous_const.mul (Bcont n)
  calc
    _ ≤ ∫ u in a..b, 16 * J n c t * B n u := by
      refine intervalIntegral.integral_mono_on hab (((Bcont n).pow 2).intervalIntegrable ..)
        (h.intervalIntegrable ..) ?_
      intro u hu
      have hc := comp hn u (t-c) (arc_cos (ha.trans hu.1) (hu.2.trans hb))
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (Bnn ..)
      exact hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Bnn ..)) (by norm_num))
    _ ≤ 16 * J n c t * (4096 * mass n) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((part_b hn hab (by linarith [abs_nonneg (t-c)])).trans hs)
        (by positivity)
    _ = _ := by ring

lemma near_left {n : ℕ} (hn : 1 ≤ n) {c t : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ π)
    (ht : 0 ≤ t) (ht' : t ≤ c) : 1 - A n c t ≤ 65536 * J n c t := by
  have hI (a b : ℝ) : IntervalIntegrable (fun u => B n u ^ 2) volume a b :=
    ((Bcont n).pow 2).intervalIntegrable a b
  have hh : (∫ u in t-c..t+c, B n u ^ 2) + (∫ u in t+c..t-c+2*π, B n u ^ 2) = mass n := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI ..) (hI ..)]
    exact full_arc (B2per n) _
  have hs : mass n - (∫ u in t-c..t+c, B n u ^ 2) = (∫ u in t+c..t-c+2*π, B n u ^ 2) :=
    by linarith
  rw [arc_form,← div_self (full_pos hn).ne',←sub_div,hs]
  refine err hn ?_ ?_ ?_
  · rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    linarith
  · linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    linarith

lemma near_right {n : ℕ} (hn : 1 ≤ n) {c t : ℝ} (hc : 0 ≤ c) (_hc' : c ≤ π)
    (ht : c ≤ t) (ht' : t ≤ π) : A n c t ≤ 65536 * J n c t := by
  rw [arc_form]
  refine err hn ?_ ?_ ?_
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  · linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith

end
end Vaaler

namespace Vaaler
open MeasureTheory Real Finset
noncomputable section
lemma poly_cont {M : ℕ} {f : ℝ → ℝ} (h : CosPoly M f) : Continuous f := by
  obtain ⟨a,ha⟩ := h
  rw [funext ha]
  fun_prop

lemma weighted_compare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π)
    (l u : ℝ → ℝ) (hl : Continuous l) (hu : Continuous u)
    (h1 : ∀ t, 0 ≤ t → t ≤ a → l t ≤ 0 ∧ 0 ≤ u t)
    (h2 : ∀ t, a ≤ t → t ≤ b → l t ≤ 1 ∧ 1 ≤ u t)
    (h3 : ∀ t, b ≤ t → t ≤ π → l t ≤ 0 ∧ 0 ≤ u t) :
    (2/π) * (∫ t in (0:ℝ)..π, l t * sin t ^ 2) ≤ mu a b ∧
    mu a b ≤ (2/π) * (∫ t in (0:ℝ)..π, u t * sin t ^ 2) := by
  let f (t : ℝ) := l t * sin t ^ 2
  let g (t : ℝ) := u t * sin t ^ 2
  have hf (x y : ℝ) : IntervalIntegrable f volume x y :=
    (by unfold f;fun_prop : Continuous f).intervalIntegrable x y
  have hg (x y : ℝ) : IntervalIntegrable g volume x y :=
    (by unfold g;fun_prop : Continuous g).intervalIntegrable x y
  have out (x y : ℝ) (hxy : x ≤ y) (h : ∀ t, x ≤ t → t ≤ y → l t ≤ 0 ∧ 0 ≤ u t) :
      (∫ t in x..y, f t) ≤ 0 ∧ 0 ≤ (∫ t in x..y, g t) := by
    have hz : IntervalIntegrable (fun _ => (0:ℝ)) volume x y := intervalIntegrable_const
    constructor
    · simpa using intervalIntegral.integral_mono_on hxy (hf x y) hz
        (fun t ht => mul_nonpos_of_nonpos_of_nonneg (h t ht.1 ht.2).1 (sq_nonneg _))
    · exact intervalIntegral.integral_nonneg hxy (fun t ht => mul_nonneg (h t ht.1 ht.2).2 (sq_nonneg _))
  have low := out _ _ ha h1
  have high := out _ _ hb h3
  have hs : IntervalIntegrable (fun t => sin t ^ 2) volume a b :=
    (by fun_prop : Continuous (fun t => sin t ^ 2)).intervalIntegrable a b
  have cl : (∫ t in a..b, f t) ≤ ∫ t in a..b, sin t ^ 2 :=
    intervalIntegral.integral_mono_on hab (hf a b) hs
      (fun t ht => mul_le_of_le_one_left (sq_nonneg _) (h2 t ht.1 ht.2).1)
  have cu : (∫ t in a..b, sin t ^ 2) ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_on hab hs (hg a b)
      (fun t ht => le_mul_of_one_le_left (sq_nonneg _) (h2 t ht.1 ht.2).2)
  change 2/π * (∫ t in (0:ℝ)..π, f t) ≤ _ ∧ _ ≤ 2/π * (∫ t in (0:ℝ)..π, g t)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a π),
    ← intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b π),
    ← intervalIntegral.integral_add_adjacent_intervals (hg 0 a) (hg a π),
    ← intervalIntegral.integral_add_adjacent_intervals (hg a b) (hg b π),mu]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2/π) <;> linarith

lemma weighted_delta {l u w : ℝ → ℝ} (hl : Continuous l) (hu : Continuous u)
    (hw : Continuous w) (h0 : ∀ t, 0 ≤ w t)
    (h : ∀ t, u t - l t = 131072 * w t) :
    (2/π) * (∫ t in (0:ℝ)..π, u t * sin t ^ 2) - (2/π) * (∫ t in (0:ℝ)..π, l t * sin t ^ 2) ≤
      131072 * (∫ t in (0:ℝ)..π, w t) := by
  have hu' : Continuous (fun t => u t * sin t ^ 2) := by fun_prop
  have hl' : Continuous (fun t => l t * sin t ^ 2) := by fun_prop
  rw [← mul_sub,← intervalIntegral.integral_sub (hu'.intervalIntegrable _ _) (hl'.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on pi_pos.le
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)
  intro t _
  rw [← sub_mul,h,mul_left_comm]
  have ht : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (cos t)]
  have hc : 2/π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (h0 t)) ((mul_le_of_le_one_left (sq_nonneg _) hc).trans ht)
end
end Vaaler

namespace Vaaler
open Real MeasureTheory Finset
noncomputable section

set_option maxHeartbeats 1500000 in
theorem sandwich
    (expand : ∀ {M : ℕ} {f : ℝ → ℝ}, CosPoly M f → ∀ {K : ℝ},
      (∀ t : ℝ, 0 ≤ t → t ≤ π → |f t| ≤ K) →
      ∃ b : ℕ → ℝ, (∀ i ≤ M, |b i| ≤ 10*K) ∧
        b 0 = (2/π) * (∫ t in (0:ℝ)..π, f t * sin t^2) ∧
        ∀ t : ℝ, (Icc 0 M).sum (fun m => b m * U m t) = f t)
    (polyA : ∀ {n M : ℕ}, 2*n ≤ M → ∀ c, CosPoly M (A n c))
    (polyJ : ∀ {n M : ℕ}, 2*n ≤ M → ∀ c, CosPoly M (J n c))
    (hJ : ∀ (n : ℕ) (c t : ℝ), 0 ≤ J n c t ∧ J n c t ≤ 2)
    (hA : ∀ {n : ℕ}, 1 ≤ n → ∀ {c : ℝ}, 0 ≤ c → c ≤ π → ∀ t, 0 ≤ A n c t ∧ A n c t ≤ 1)
    (hInt : ∀ {n : ℕ}, 1 ≤ n → ∀ c : ℝ, (∫ t in (0:ℝ)..π, J n c t) ≤ 64 / (n:ℝ))
    (left : ∀ {n : ℕ}, 1 ≤ n → ∀ {c t : ℝ}, 0 ≤ c → c ≤ π → 0 ≤ t → t ≤ c →
      1 - A n c t ≤ 65536 * J n c t)
    (right : ∀ {n : ℕ}, 1 ≤ n → ∀ {c t : ℝ}, 0 ≤ c → c ≤ π → c ≤ t → t ≤ π →
      A n c t ≤ 65536 * J n c t) :
    ∃ C_V : ℝ, 0 < C_V ∧
      ∀ (a b : ℝ) (M : ℕ), 0 ≤ a → a ≤ b → b ≤ π → 2 ≤ M →
        ∃ (d e : ℕ → ℝ),
        (∀ m ≤ M, |d m| ≤ C_V ∧ |e m| ≤ C_V) ∧
        |d 0 - mu a b| ≤ C_V / (M : ℝ) ∧
        |e 0 - mu a b| ≤ C_V / (M : ℝ) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ π →
          (Icc 0 M).sum (fun m => d m * U m t) ≤ (if a ≤ t ∧ t ≤ b then (1:ℝ) else 0) ∧
          (if a ≤ t ∧ t ≤ b then (1:ℝ) else 0) ≤ (Icc 0 M).sum (fun m => e m * U m t) := by
  refine ⟨60000000, by norm_num, ?_⟩
  intro a b M ha hab hb hM
  let n := M/2
  have hn : 1 ≤ n := by unfold n; omega
  have hnm : 2*n ≤ M := by unfold n; omega
  let w (t : ℝ) := J n a t + J n b t
  let l (t : ℝ) := A n b t - A n a t - 65536*w t
  let u (t : ℝ) := A n b t - A n a t + 65536*w t
  have hj : CosPoly M w := (polyJ hnm a).add (polyJ hnm b)
  have hbase := (polyA hnm b).sub (polyA hnm a)
  have hl : CosPoly M l := hbase.sub (hj.smul 65536)
  have hu : CosPoly M u := hbase.add (hj.smul 65536)
  have hw (t : ℝ) : 0 ≤ w t := add_nonneg (hJ n a t).1 (hJ n b t).1
  have hAb := hA hn (ha.trans hab) hb
  have hAa := hA hn ha (hab.trans hb)
  have hsize (t : ℝ) : |l t| ≤ 300000 ∧ |u t| ≤ 300000 := by
    unfold l u w
    rw [abs_le,abs_le]
    have := hAb t
    have := hAa t
    constructor <;> constructor <;> linarith [hJ n a t,hJ n b t]
  obtain ⟨d,hd,hd0,deq⟩ := expand hl (fun t _ _ => (hsize t).1)
  obtain ⟨e,he,he0,eeq⟩ := expand hu (fun t _ _ => (hsize t).2)
  have lo (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ a) : l t ≤ 0 ∧ 0 ≤ u t := by
    unfold l u w
    constructor <;> linarith [left hn ha (hab.trans hb) h0 ht,
      left hn (ha.trans hab) hb h0 (ht.trans hab),hAa t,hAb t,hJ n a t,hJ n b t]
  have mid (t : ℝ) (h0 : a ≤ t) (ht : t ≤ b) : l t ≤ 1 ∧ 1 ≤ u t := by
    unfold l u w
    constructor <;> linarith [right hn ha (hab.trans hb) h0 (ht.trans hb),
      left hn (ha.trans hab) hb (ha.trans h0) ht,hAa t,hAb t,hJ n a t,hJ n b t]
  have hi (t : ℝ) (h0 : b ≤ t) (ht : t ≤ π) : l t ≤ 0 ∧ 0 ≤ u t := by
    unfold l u w
    constructor <;> linarith [right hn ha (hab.trans hb) (hab.trans h0) ht,
      right hn (ha.trans hab) hb h0 ht,hAa t,hAb t,hJ n a t,hJ n b t]
  have hp : d 0 ≤ mu a b ∧ mu a b ≤ e 0 := by
    rw [hd0,he0]
    exact weighted_compare ha hab hb l u (poly_cont hl) (poly_cont hu) lo mid hi
  have gap : e 0 - d 0 ≤ 60000000 / (M:ℝ) := by
    rw [he0,hd0]
    refine le_trans (weighted_delta (poly_cont hl) (poly_cont hu) (poly_cont hj) hw
      (fun t => by unfold l u;ring)) ?_
    unfold w
    rw [intervalIntegral.integral_add ((poly_cont (polyJ hnm a)).intervalIntegrable _ _)
      ((poly_cont (polyJ hnm b)).intervalIntegrable _ _)]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (hInt hn a) (hInt hn b)) (by norm_num)) ?_
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hm0 : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hh : (M:ℝ) ≤ 3*n := by exact_mod_cast (by unfold n;omega : M ≤ 3*n)
    field_simp
    linarith
  refine ⟨d,e,?_,?_,?_,?_⟩
  · intro m hm
    constructor <;> linarith [hd m hm,he m hm]
  · rw [abs_le];constructor <;> linarith
  · rw [abs_le];constructor <;> linarith
  · intro t h0 ht
    rw [deq,eeq]
    split
    · next h => exact mid _ h.1 h.2
    · next h =>
        by_cases he : a ≤ t
        · exact hi _ (by by_contra! hh; exact h ⟨he,hh.le⟩) ht
        · exact lo _ h0 (le_of_not_ge he)
end
end Vaaler

open Vaaler

set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich : (letI := Classical.propDecidable;
let U_cheb : ℕ → ℝ → ℝ := fun m t =>
  ((Finset.Icc 0 m).sum (fun j =>
    Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re
let mu_ST : ℝ → ℝ → ℝ := fun a b =>
  (2 / Real.pi) * intervalIntegral (fun t : ℝ => (Real.sin t) ^ 2) a b MeasureTheory.volume
(∀ (m : ℕ) (t : ℝ), Real.sin t * U_cheb m t = Real.sin (((m + 1 : ℕ) : ℝ) * t)) ∧
(∀ m : ℕ,
  (2 / Real.pi) *
    intervalIntegral (fun t : ℝ => U_cheb m t * (Real.sin t) ^ 2) 0 Real.pi MeasureTheory.volume =
    if m = 0 then 1 else 0) ∧
(∃ C_V : ℝ, 0 < C_V ∧
  ∀ (a b : ℝ) (M : ℕ), 0 ≤ a → a ≤ b → b ≤ Real.pi → 2 ≤ M →
    ∃ (b_minus b_plus : ℕ → ℝ),
      (∀ m ≤ M, |b_minus m| ≤ C_V ∧ |b_plus m| ≤ C_V) ∧
      |b_minus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
      |b_plus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
        (Finset.Icc 0 M).sum (fun m => b_minus m * U_cheb m t) ≤
          (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ∧
        (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ≤
          (Finset.Icc 0 M).sum (fun m => b_plus m * U_cheb m t))) := by
  refine ⟨U_sin,?_,?_⟩
  · intro m
    convert! U_int m using 1
    congr!
  · convert! sandwich (@expansion) (@A_cos) (@J_cos) J_bound (@A_bound)
      (@J_integral) (@near_left) (@near_right) using 1
    simp only [mu,U]
    congr!
