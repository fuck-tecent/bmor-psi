import Mathlib
import Conjectures.TriangleLogSaving.R092
import Conjectures.TriangleLogSaving.R093
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleSR2
open Finset
noncomputable section

def e (x : ℝ) := Complex.exp (Complex.I*(x:ℂ))
def g (x : ℝ) := if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
def b (r : ℤ) (d : ℝ) : ℂ :=
  ∫ x : ℝ, ((g (x+d)*g (x-d):ℝ):ℂ) * e (-2*Real.pi*(r:ℝ)*x)
def mom (d u : ℝ) (r : ℤ) := b r d * e (2*Real.pi*(r:ℝ)*u)
def poly (M : ℕ) (d u : ℝ) := ∑ r ∈ Icc (-(M:ℤ)) (M:ℤ), mom d u r
def period (d u : ℝ) : ℝ :=
   ∑ j ∈ Icc (⌊u⌋-3) (⌊u⌋+3), g (u+d-(j:ℝ))*g (u-d-(j:ℝ))

theorem e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem coeff_def (r : ℤ) (d : ℝ) : b r d =
    ∫ t : ℝ, ((g (t+d)*g (t-d):ℝ):ℂ) * Complex.exp (-Complex.I*((2*Real.pi*(r:ℝ)*t:ℝ):ℂ)) := by
  unfold b e
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [neg_mul,neg_mul,neg_mul,Complex.ofReal_neg,mul_neg,neg_mul Complex.I]

private theorem period_bound (d u : ℝ) : ‖(period d u:ℂ)‖ ≤ 7 := by
  have hg (x : ℝ) : |g x| ≤ 1 := by
    unfold g
    split
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    · norm_num
  rw [Complex.norm_real,Real.norm_eq_abs,period]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ ∈ Icc (⌊u⌋-3) (⌊u⌋+3), (1:ℝ))
  · refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact (mul_le_mul (hg _) (hg _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hcard : (Icc (⌊u⌋-3) (⌊u⌋+3)).card = 7 := by rw [Int.card_Icc]; omega
    simp [hcard]

theorem fourier : ∃ D : ℝ, 0 < D ∧ ∀ (M : ℕ) (d u : ℝ), 1 ≤ M → |d| ≤ 1 →
      ‖(period d u:ℂ) - poly M d u‖ ≤ D/(M:ℝ)^2 ∧ ‖poly M d u‖ ≤ D := by
  obtain ⟨C,hC,h,g'⟩ := Conjectures.TriangleLogSaving.R093
  have hdecay (d u : ℝ) (hd : |d| ≤ 1) (r : ℤ) : ‖mom d u r‖ ≤ C := by
    rw [mom,norm_mul,e_norm,mul_one,coeff_def]
    exact (h r d hd).trans (div_le_self hC.le (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg _))))
  have htail (M : ℕ) (d u : ℝ) (hM : 2 ≤ M) (hd : |d| ≤ 1) :
      ‖(period d u:ℂ) - poly M d u‖ ≤ C/(M:ℝ)^2 := by
    have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
    have ht : 10 ≤ Real.exp ((M:ℝ)^2) := by
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h0 : 10 ≤ Real.exp (1:ℝ)^4 := by linarith [pow_le_pow_left₀ (by norm_num) h2 4]
      rw [← Real.exp_nat_mul] at h0
      refine h0.trans (Real.exp_le_exp.mpr ?_)
      norm_num
      nlinarith
    have hm' := g' d u _ hd ht
    dsimp only at hm'
    rw [Real.log_exp,Real.sqrt_sq (by positivity),Nat.ceil_natCast] at hm'
    unfold poly mom
    simp_rw [coeff_def]
    exact hm'
  refine ⟨7+3*C,by positivity,fun M d u hM hd => ?_⟩
  have he : ‖(period d u:ℂ) - poly M d u‖ ≤ 3*C/(M:ℝ)^2 := by
    by_cases hm : 2 ≤ M
    · exact (htail _ _ _ hm hd).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h1 : M=1 := by omega
    subst M
    have h2 := htail 2 d u le_rfl hd
    have hp : poly 2 d u - poly 1 d u = mom d u (-2) + mom d u 2 := by
      unfold poly
      norm_num
      rw [show Icc (-2:ℤ) 2 = insert (-2) (insert 2 (Icc (-1) 1)) by decide,
        sum_insert (by decide),sum_insert (by decide)]
      ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (period d u:ℂ) (poly 2 d u) (poly 1 d u)
    rw [hp] at htri
    have hp' := (norm_add_le _ _).trans (add_le_add (hdecay d u hd (-2)) (hdecay d u hd 2))
    norm_num at h2 ⊢
    linarith
  refine ⟨he.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),?_⟩
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hle := he.trans (div_le_self (by positivity) (one_le_pow₀ hm))
  rw [norm_sub_rev] at hle
  exact (norm_le_norm_sub_add (poly M d u) (period d u:ℂ)).trans
    ((add_le_add hle (period_bound d u)).trans_eq (add_comm _ _))

end
end TriangleSR2

namespace TriangleSR2
open Finset
noncomputable section

def J {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) :=
  univ.filter fun i => T ≤ γ i ∧ γ i ≤ T+(K:ℝ)
def edges {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) :=
  ((J T K γ) ×ˢ (J T K γ)).filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ |γ p.1-γ p.2| ≤ 2
def center (T x y : ℝ) := (x+y)/2-T-1/2
def mass (T : ℝ) (K : ℕ) (x y : ℝ) :=
  ∑ j ∈ Icc (-2:ℤ) ((K:ℤ)+2),
    g (x-(T+(j:ℝ)+1/2))*g (y-(T+(j:ℝ)+1/2))
def Q {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range K, (∑ i : Fin n,
    (g (γ i - T - (j:ℝ) - 1/2):ℂ) * e (t*γ i))^2
def F {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ r ∈ Finset.Icc (-(m:ℤ)) (m:ℤ),
    ∑ i ∈ J T K γ, ∑ j ∈ J T K γ, if i ≠ j ∧ |γ i-γ j| ≤ 2 then
      b r ((γ i-γ j)/2) * e (t*(γ i+γ j) + 2*Real.pi*(r:ℝ)*((γ i+γ j)/2-T-1/2))
    else 0

theorem edge_bounds {n K : ℕ} {T : ℝ} {γ : Fin n → ℝ} {p : Fin n × Fin n}
    (hp : p ∈ edges T K γ) :
    |(γ p.1-γ p.2)/2| ≤ 1 ∧ |γ p.1+γ p.2-2*T| ≤ 2*(K:ℝ) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hx1,hx2⟩ := (mem_filter.mp hx).2
  obtain ⟨hy1,hy2⟩ := (mem_filter.mp hy).2
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [h'.2]
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem support {x y : ℝ} (h : g x * g y ≠ 0) : |x| ≤ 1 ∧ |y| ≤ 1 := by
  by_contra! hn
  unfold g at h
  split_ifs at h <;> simp at h
  grind

theorem period_mass {T x y : ℝ} {K : ℕ} (hx : T ≤ x ∧ x ≤ T+(K:ℝ)) :
    mass T K x y = period ((x-y)/2) (center T x y) := by
  let f (j : ℤ) := g (x-(T+(j:ℝ)+1/2))*g (y-(T+(j:ℝ)+1/2))
  let u := center T x y
  let s := Icc (-2:ℤ) ((K:ℤ)+2)
  let t := Icc (⌊u⌋-3) (⌊u⌋+3)
  have hm (j : ℤ) (h : f j ≠ 0) : j ∈ s ∩ t := by
    obtain ⟨h1,h2⟩ := support h
    obtain ⟨hx1,hx2⟩ := abs_le.mp h1
    obtain ⟨hy1,hy2⟩ := abs_le.mp h2
    have hf := Int.floor_le u
    have hg := Int.lt_floor_add_one u
    unfold u center at hf hg
    rw [mem_inter,mem_Icc,mem_Icc]
    unfold u center
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rify <;> linarith [hx.1,hx.2]
  have hu : (∑ j ∈ s, f j) = ∑ j ∈ t, f j := by
    have hss : (∑ j ∈ s ∩ t, f j) = ∑ j ∈ s, f j :=
      sum_subset inter_subset_left (fun j _ hj => Classical.byContradiction fun h => hj (hm j h))
    have htt : (∑ j ∈ s ∩ t, f j) = ∑ j ∈ t, f j :=
      sum_subset inter_subset_right (fun j _ hj => Classical.byContradiction fun h => hj (hm j h))
    exact hss.symm.trans htt
  refine hu.trans (sum_congr rfl fun j _ => ?_)
  unfold f center
  rw [show x-(T+(j:ℝ)+1/2) = (x+y)/2-T-1/2+(x-y)/2-j by ring,
    show y-(T+(j:ℝ)+1/2) = (x+y)/2-T-1/2-(x-y)/2-j by ring]

theorem far_mass {T x y : ℝ} {K : ℕ} (h : ¬ |x-y| ≤ 2) : mass T K x y = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_contra hh
  obtain ⟨h1,h2⟩ := support hh
  obtain ⟨hx1,hx2⟩ := abs_le.mp h1
  obtain ⟨hy1,hy2⟩ := abs_le.mp h2
  exact h (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem F_expand {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) (M : ℕ) (t : ℝ) :
    F T K γ M t = ∑ p ∈ edges T K γ,
      poly M ((γ p.1-γ p.2)/2) (center T (γ p.1) (γ p.2)) * e (t*(γ p.1+γ p.2)) := by
  unfold poly
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  unfold F
  apply sum_congr rfl
  intro r _
  rw [edges,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mom,center,e_add]
  split <;> ring

end
end TriangleSR2

namespace TriangleSR2
open Finset
noncomputable section

def off {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) (t : ℝ) :=
    ∑ p ∈ edges T K γ, (period ((γ p.1-γ p.2)/2) (center T (γ p.1) (γ p.2)):ℂ) *
      e (t*(γ p.1+γ p.2))

private theorem off_eq {n : ℕ} (T : ℝ) (K : ℕ) (γ : Fin n → ℝ) (t : ℝ) :
    off T K γ t = ∑ p ∈ univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ T ≤ γ p.1 ∧ γ p.1 ≤ T+(K:ℝ) ∧ T ≤ γ p.2 ∧ γ p.2 ≤ T+(K:ℝ)),
      (mass T K (γ p.1) (γ p.2):ℂ) * e (t*(γ p.1+γ p.2)) := by
  let S := univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ T ≤ γ p.1 ∧ γ p.1 ≤ T+(K:ℝ) ∧ T ≤ γ p.2 ∧ γ p.2 ≤ T+(K:ℝ))
  have hm (p : Fin n × Fin n) : p ∈ edges T K γ ↔ p ∈ S ∧ |γ p.1-γ p.2| ≤ 2 := by
    simp [edges,J,S]
    tauto
  apply Eq.trans _ (sum_subset (s₁:=edges T K γ) (s₂:=S)
    (fun p hp => ((hm p).mp hp).1) ?_)
  · apply sum_congr rfl
    intro p hp
    have h := (mem_filter.mp ((hm p).mp hp).1).2
    rw [period_mass (x:=γ p.1) ⟨h.2.1,h.2.2.1⟩]
  · intro p hp hn
    have h : ¬ |γ p.1-γ p.2| ≤ 2 := fun he => hn ((hm p).mpr ⟨hp,he⟩)
    simp [far_mass h]

theorem qoff (C : ℝ) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 10 ≤ T →
      let K := ⌊Real.sqrt T⌋₊
      ∀ (n : ℕ) (γ : Fin n → ℝ),
        (∀ i, T-2 ≤ γ i ∧ γ i ≤ T+(K:ℝ)+2) →
        (∀ s : ℝ, ((univ.filter fun i => s ≤ γ i ∧ γ i < s+1).card:ℝ) ≤ C * Real.log T) →
        ∀ t, ‖Q T K γ t - off T K γ t‖ ≤ D*((Real.log T)^2+(K:ℝ)*Real.log T) := by
  obtain ⟨D,hD,H⟩ := Conjectures.TriangleLogSaving.R092 C hc
  refine ⟨D,hD,?_⟩
  intro T ht K n γ hr hd t
  rw [off_eq,Q,← Fin.sum_univ_eq_sum_range]
  have adj (x y : ℝ) : x-T-y-1/2=x-(T+y+1/2) := by ring
  simp_rw [adj]
  exact H T t n γ ht hr hd

theorem edge_count {n K : ℕ} {T : ℝ} (γ : Fin n → ℝ) (C : ℝ)
    (hp : ((univ.filter (fun p : Fin n × Fin n => |γ p.1 - γ p.2| ≤ 2)).card : ℝ)
        ≤ C * (K:ℝ) * (Real.log T)^2) :
    ((edges T K γ).card:ℝ) ≤ C * (K:ℝ) * (Real.log T)^2 :=
  (Nat.cast_le.mpr (card_le_card (fun _ h => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp h).2.2⟩))).trans hp

theorem trunc {n K M : ℕ} {T C D : ℝ} (γ : Fin n → ℝ) (hd : 0 < D)
    (hp : ((edges T K γ).card:ℝ) ≤ C * (K:ℝ) * (Real.log T)^2)
    (htail : ∀ (d u : ℝ), |d| ≤ 1 →
      ‖(period d u:ℂ) - poly M d u‖ ≤ D/(M:ℝ)^2) (t : ℝ) :
    ‖off T K γ t - F T K γ M t‖ ≤ (C*D)*((K:ℝ)*Real.log T*Real.log T/(M:ℝ)^2) := by
  rw [off,F_expand,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ edges T K γ, D/(M:ℝ)^2)
  · refine sum_le_sum fun p h => ?_
    rw [←sub_mul,norm_mul,e_norm,mul_one]
    exact htail _ _ (edge_bounds h).1
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ D/(M:ℝ)^2)).trans_eq (by ring)

end
end TriangleSR2

namespace TriangleSR2

open Finset

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I*(x:ℂ))

private theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem phase_norm (x : ℝ) : ‖phase x‖=1 :=
  Complex.norm_exp_I_mul_ofReal x

private theorem phase_remainder {x : ℝ} (hx : |x| ≤ 2) :
    ‖phase x-1-Complex.I*(x:ℂ)‖ ≤ x^2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [phase,mul_comm Complex.I (x:ℂ),Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    mul_one,add_zero,sub_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),abs_sub_comm (Real.sin _) _]
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=x)
  have hsin := Real.abs_sub_sin_le x
  have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg |x|)
  rw [sq_abs] at hm
  rw [pow_succ, sq_abs] at hsin
  nlinarith only [hcos,hsin,hm,sq_nonneg x]

theorem phase_interpolate {x y u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hxy : |y-x| ≤ 2) :
    ‖Complex.exp (Complex.I*(((1-u)*x+u*y:ℝ):ℂ)) -
      ((1-(u:ℂ))*Complex.exp (Complex.I*(x:ℂ)) + (u:ℂ)*Complex.exp (Complex.I*(y:ℂ)))‖
      ≤ 2*(y-x)^2 := by
  let d := y-x
  have hd : |d| ≤ 2 := hxy
  have hud : |u*d| ≤ |d| := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_of_le_one_left (abs_nonneg d) hu'
  have hds : (u*d)^2 ≤ d^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (u*d)) hud 2
    simpa only [sq_abs] using h
  have heq : (1-u)*x+u*y=x+u*d := by dsimp [d]; ring
  have hey : y=x+d := by dsimp [d]; ring
  change ‖phase ((1-u)*x+u*y) - ((1-(u:ℂ))*phase x+(u:ℂ)*phase y)‖ ≤ 2*d^2
  have h : phase ((1-u)*x+u*y) - ((1-(u:ℂ))*phase x+(u:ℂ)*phase y) =
      phase x*((phase (u*d)-1-Complex.I*((u*d:ℝ):ℂ)) -
        (u:ℂ)*(phase d-1-Complex.I*(d:ℂ))) := by
    rw [heq,phase_add]
    nth_rw 1 [hey]
    rw [phase_add]
    push_cast
    ring
  rw [h,norm_mul,phase_norm,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  exact (add_le_add ((phase_remainder (hud.trans hd)).trans hds)
    ((mul_le_mul_of_nonneg_left (phase_remainder hd) hu).trans
      (mul_le_of_le_one_left (sq_nonneg d) hu'))).trans_eq (by ring)

/-- Interpolate a finite sum whose summands are pure phases with bounded frequencies. -/
theorem sum_phase_interpolate {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ω : ι → ℝ)
    {x y u B : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hω : ∀ i ∈ S, |ω i| ≤ B) (hsmall : B*|y-x| ≤ 2) :
    let E := fun t : ℝ => ∑ i ∈ S, c i * Complex.exp (Complex.I*((ω i*t:ℝ):ℂ))
    ‖E ((1-u)*x+u*y) - ((1-(u:ℂ))*E x + (u:ℂ)*E y)‖
      ≤ 2*(B*|y-x|)^2 * (∑ i ∈ S, ‖c i‖) := by
  dsimp only
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
  have hf : |ω i*y-ω i*x| ≤ B*|y-x| := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hω i hi) (abs_nonneg _)
  have hg : (ω i*y-ω i*x)^2 ≤ (B*|y-x|)^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hf 2)
  have he : ω i*((1-u)*x+u*y)=(1-u)*(ω i*x)+u*(ω i*y) := by ring
  rw [he,show c i * Complex.exp (Complex.I * (((1-u)*(ω i*x)+u*(ω i*y):ℝ):ℂ)) -
      ((1-(u:ℂ))*(c i*Complex.exp (Complex.I*((ω i*x:ℝ):ℂ)))+(u:ℂ)*(c i*Complex.exp (Complex.I*((ω i*y:ℝ):ℂ)))) =
        c i * (Complex.exp (Complex.I * (((1-u)*(ω i*x)+u*(ω i*y):ℝ):ℂ)) -
          ((1-(u:ℂ))*Complex.exp (Complex.I*((ω i*x:ℝ):ℂ))+(u:ℂ)*Complex.exp (Complex.I*((ω i*y:ℝ):ℂ)))) by ring,
    norm_mul,mul_comm (‖c i‖)]
  exact mul_le_mul_of_nonneg_right
    ((phase_interpolate hu hu' (hf.trans hsmall)).trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    (norm_nonneg _)

theorem chord {ι : Type} {T D : ℝ} (ht : 10 ≤ T) (hd : 0 ≤ D) (P : Finset ι)
    (c : ι → ℂ) (w : ι → ℝ) (hw : ∀ p ∈ P, |w p| ≤ 2*(⌊Real.sqrt T⌋₊:ℝ))
    (hc : (∑ p ∈ P, ‖c p‖) ≤ D*(⌊Real.sqrt T⌋₊:ℝ)*(Real.log T)^2) :
    let l := Real.log T
    let A := (⌊Real.sqrt T⌋₊:ℝ)*l
    let m := ⌈A*Real.sqrt l/3⌉₊
    let x : ℕ → ℝ := fun a => 4*l/3+(a:ℝ)*l/(3*(m:ℝ))
    let h : ℝ → ℂ := fun t => ∑ p ∈ P, c p * Complex.exp (Complex.I*((w p*t:ℝ):ℂ))
    ∀ (a : ℕ) (u : ℝ), a < m → 0 ≤ u → u ≤ 1 →
      let t := (1-u)*x a+u*x (a+1)
      ‖h t - ((1-(u:ℂ))*h (x a) + (u:ℂ)*h (x (a+1)))‖ ≤ 10*D*A := by
  dsimp only
  let l := Real.log T
  let K := (⌊Real.sqrt T⌋₊:ℝ)
  let m := ⌈K*l*Real.sqrt l/3⌉₊
  let x : ℕ → ℝ := fun a => 4*l/3+(a:ℝ)*l/(3*(m:ℝ))
  let h : ℝ → ℂ := fun t => ∑ p ∈ P, c p * Complex.exp (Complex.I*((w p*t:ℝ):ℂ))
  change ∀ (a : ℕ) (u : ℝ), a < m → 0 ≤ u → u ≤ 1 → _
  intro a u _ hu hu'
  change ‖h ((1-u)*x a+u*x (a+1)) -
    ((1-(u:ℂ))*h (x a)+(u:ℂ)*h (x (a+1)))‖ ≤ 10*D*(K*l)
  have hT0 : 0 < T := by linarith
  have hK1 : 1 ≤ K := by
    have hk : 1 ≤ ⌊Real.sqrt T⌋₊ := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
    dsimp only [K]
    exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have hl : 2 ≤ l := by
    apply (Real.le_log_iff_exp_le hT0).mpr
    have he : Real.exp 2 = (Real.exp 1)^2 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    rw [he]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hl0 : 0 < l := by linarith
  have hls : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl0
  have hls1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr (by linarith)
  have hm : K*l*Real.sqrt l/3 ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m:ℝ) := (show 0 < K*l*Real.sqrt l/3 by positivity).trans_le hm
  have hx : x (a+1)-x a=l/(3*(m:ℝ)) := by unfold x; push_cast; ring
  have hstep : (2*K)*|x (a+1)-x a| ≤ 2/Real.sqrt l := by
    rw [hx,abs_of_nonneg (by positivity),← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) hls).mpr
    linarith only [hm]
  have hsmall : (2*K)*|x (a+1)-x a| ≤ 2 := hstep.trans (div_le_self (by norm_num) hls1)
  have hsquare : ((2*K)*|x (a+1)-x a|)^2 ≤ 4/l := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (2*K)*|x (a+1)-x a|) hstep 2
    norm_num [div_pow,Real.sq_sqrt hl0.le] at he ⊢
    exact he
  refine (sum_phase_interpolate P c w hu hu' hw hsmall).trans ?_
  calc
    _ ≤ (2*(4/l))*(D*K*l^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsquare (by norm_num)) hc
        (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = 8*D*(K*l) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TriangleSR2

namespace TriangleSR2

theorem absorb {T : ℝ} (ht : 10 ≤ T) :
    let K := ⌊Real.sqrt T⌋₊
    let l := Real.log T
    let R := ⌈Real.sqrt l⌉₊
    let A := (K:ℝ)*l
    1 ≤ R ∧ A + l^2 + A*l/(R:ℝ)^2 ≤ 10*A := by
  let K := ⌊Real.sqrt T⌋₊
  let l := Real.log T
  let R := ⌈Real.sqrt l⌉₊
  let A := (K:ℝ)*l
  change 1 ≤ R ∧ A+l^2+A*l/(R:ℝ)^2 ≤ 10*A
  have ht0 : 0 ≤ T := by linarith
  have hl : 0 < l := Real.log_pos (by linarith)
  have hR : Real.sqrt l ≤ (R:ℝ) := Nat.le_ceil _
  have hR0 : 0 < (R:ℝ) := (Real.sqrt_pos.mpr hl).trans_le hR
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero (by rintro he; simp [he] at hR0)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
  have hs : Real.sqrt T ≤ 2*(K:ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt T),show (1:ℝ) ≤ K by exact_mod_cast hK1]
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < T))
  rw [Real.log_sqrt ht0] at hlog
  have hlK : l ≤ 4*(K:ℝ) := by linarith
  have hll := mul_le_mul_of_nonneg_right hlK hl.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsq : l ≤ (R:ℝ)^2 := by
    simpa only [Real.sq_sqrt hl.le] using pow_le_pow_left₀ (Real.sqrt_nonneg l) hR 2
  have hquot : A*l/(R:ℝ)^2 ≤ A :=
    (div_le_iff₀ (sq_pos_of_pos hR0)).mpr (mul_le_mul_of_nonneg_left hsq hA)
  refine ⟨hR1,?_⟩
  dsimp [A] at hquot ⊢
  nlinarith only [hll,hquot,hA]

end TriangleSR2

namespace TriangleSR2
open Finset
noncomputable section

private def point (y : ℝ) : ℂ := 1/2 + (y:ℂ) * Complex.I
private def order (z : ℂ) := analyticOrderNatAt riemannZeta z

private theorem near_zeros {v T : ℝ} (ht : 10 ≤ T) (hv : 3 ≤ v) (hu : v + 2 ≤ 3*T) :
    ∃ S : Finset ℂ, (∀ y : ℝ, v < y → y ≤ v+2 → riemannZeta (point y) = 0 → point y ∈ S) ∧
      ((∑ z ∈ S, order z : ℕ):ℝ) ≤ 50 * Real.log T := by
  have ht0 : 0 < T := by linarith
  have hv0 : 0 < v := by linarith
  have hl : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le ht0).mpr (by linarith [Real.exp_one_lt_d9])
  obtain ⟨A,hA,h₁⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit v hv
  obtain ⟨B,hB,h₂⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (v+2) (by linarith)
  have hs : A ⊆ B := by
    intro z hz
    obtain ⟨a,b,c,d,e⟩ := (hA z).mp hz
    exact (hB z).mpr ⟨a,b,c,by linarith,e⟩
  refine ⟨B \ A,?_,?_⟩
  · intro y ha hb hz
    have he : (point y).re = 1/2 := by simp [point]
    have hi : (point y).im = y := by simp [point]
    apply mem_sdiff.mpr
    rw [hB,hA]
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith,hz⟩,
      fun h => by linarith [h.2.2.2.1]⟩
  have hl' : Real.log (v+2) ≤ Real.log T + 2 := by
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by norm_num) ht0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hlog := Real.log_le_log hv0 (show v ≤ v+2 by linarith)
  let D := 2*Real.pi*Real.exp 1
  have hd : 1 ≤ D := by
    unfold D
    nlinarith [Real.add_one_le_exp 1,Real.pi_gt_three]
  have hd0 : 0 < D := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hp0 : 0 < 2*Real.pi := by positivity
  have hmain : (v+2)/(2*Real.pi)*Real.log ((v+2)/D) -
      v/(2*Real.pi)*Real.log (v/D) ≤ 2*(Real.log T+2)+2 := by
    have h1 : 2/(2*Real.pi)*Real.log ((v+2)/D) ≤ 2*(Real.log T+2) := by
      have h := Real.log_le_log (show 0 < (v+2)/D by positivity)
        (div_le_self (by positivity) hd)
      exact (mul_le_mul_of_nonneg_left (h.trans hl') (by positivity : (0:ℝ) ≤ 2/(2*Real.pi))).trans
        (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hp) (by linarith))
    have h2 : v/(2*Real.pi)*(Real.log ((v+2)/D)-Real.log (v/D)) ≤ 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show (v+2)/D/(v/D) = (v+2)/v by field_simp]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by positivity : 0 < (v+2)/v)) (by positivity : 0 ≤ v/(2*Real.pi))) ?_
      rw [show v/(2*Real.pi)*((v+2)/v-1) = 2/(2*Real.pi) by field_simp; ring]
      exact div_le_self (by norm_num) hp
    rw [add_div]
    linarith only [h1,h2]
  have hk := congrArg (Nat.cast : ℕ → ℝ) (sum_sdiff (f := order) hs)
  rw [Nat.cast_add] at hk
  unfold order at hk ⊢
  unfold D at hmain
  linarith only [hk,(abs_le.mp h₁).1,(abs_le.mp h₂).2,hmain,hlog,hl',hl]


private lemma count_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i : ι, if p i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

-- A length-n half-open interval is a union of n unit intervals.
private lemma blocks {M : ℕ} (γ : Fin M → ℝ) (B : ℝ)
    (h : ∀ u : ℝ, ((Finset.univ.filter (fun a => u ≤ γ a ∧ γ a < u+1)).card : ℝ) ≤ B)
    (u : ℝ) (n : ℕ) :
    (∑ a : Fin M, if u ≤ γ a ∧ γ a < u + (n : ℝ) then (1 : ℝ) else 0) ≤ n * B := by
  induction n with
  | zero =>
    have hn (a : Fin M) : ¬ (u ≤ γ a ∧ γ a < u) := fun h => h.2.not_ge h.1
    simp [hn]
  | succ n ih =>
    have hu := h (u + n)
    rw [count_sum] at hu
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih hu)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : u ≤ γ a ∧ γ a < u + ((n : ℝ) + 1)
    · rw [ite_eq_left ha]
      rcases lt_or_ge (γ a) (u + (n : ℝ)) with hlt | hge
      · rw [ite_eq_left ⟨ha.1, hlt⟩, ite_eq_right (fun h' => hlt.not_ge h'.1), add_zero]
      · rw [ite_eq_right (fun h' => hge.not_gt h'.2), ite_eq_left ⟨hge, by linarith [ha.2]⟩, zero_add]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num

theorem counts (_rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 10 ≤ T →
    let K := ⌊Real.sqrt T⌋₊
    ∀ (n : ℕ) (γ : Fin n → ℝ),
    (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
      if T-2 ≤ y ∧ y ≤ T+(K:ℝ)+2 then
        analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I) else 0) →
    (∀ i : Fin n, T - 2 ≤ γ i ∧ γ i ≤ T + (K:ℝ)+2) ∧
    (∀ u : ℝ, ((Finset.univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u+1)).card:ℝ)
      ≤ C * Real.log T) ∧
    (((Finset.univ.filter (fun p : Fin n × Fin n => |γ p.1 - γ p.2| ≤ 2)).card : ℝ)
      ≤ C * (K:ℝ) * (Real.log T)^2) := by
  refine ⟨100000,by norm_num,?_⟩
  intro T ht K n γ hm
  have ht0 : 0 < T := by linarith
  have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hk : 1 ≤ (K:ℝ) := by
    have hh : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr (show 1 ≤ T by linarith))
    exact_mod_cast hh
  have hk' : (K:ℝ) ≤ T := (Nat.floor_le (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩)
  have central (i : Fin n) :
      (T-2 ≤ γ i ∧ γ i ≤ T+(K:ℝ)+2) ∧ riemannZeta (point (γ i)) = 0 := by
    have hpos : 0 < ((univ : Finset (Fin n)).filter (fun j => γ j = γ i)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [hm] at hpos
    split at hpos
    · exact ⟨by assumption,apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne'⟩
    · exact False.elim ((lt_irrefl _) hpos)
  have hu (u : ℝ) :
      ((univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u+1)).card:ℝ) ≤ 50 * Real.log T := by
    let R := univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u+1)
    rcases R.eq_empty_or_nonempty with h|⟨i,hi⟩
    · change (R.card:ℝ) ≤ _
      rw [h,card_empty,Nat.cast_zero]
      positivity
    have hw := (mem_filter.mp hi).2
    have hq := (central i).1
    obtain ⟨S,hs,hB⟩ := near_zeros (v := u-1) ht (by linarith [hw.2,hq.1])
      (by linarith [hw.1,hq.2])
    let f : Fin n → ℂ := fun j => point (γ j)
    have hm' : Set.MapsTo f R S := by
      intro j hj
      obtain ⟨hu1,hu2⟩ := (mem_filter.mp hj).2
      exact hs _ (by linarith) (by linarith) (central j).2
    apply le_trans _ hB
    apply Nat.cast_le.mpr
    change R.card ≤ _
    rw [card_eq_sum_card_fiberwise hm']
    apply sum_le_sum
    intro z hz
    by_cases hn : (R.filter (fun j => f j = z)).Nonempty
    · obtain ⟨j,hj⟩ := hn
      have hz' := (mem_filter.mp hj).2
      have he : ((univ : Finset (Fin n)).filter (fun i => γ i = γ j)).card = order z := by
        rw [hm,ite_eq_left (central j).1,← hz']
        rfl
      rw [← he]
      apply card_le_card
      intro k hk
      have hjk : point (γ k) = point (γ j) := (mem_filter.mp hk).2.trans hz'.symm
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa [point] using congrArg Complex.im hjk
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
  refine ⟨fun i => (central i).1,fun u => (hu u).trans (mul_le_mul_of_nonneg_right
    (by norm_num) hl),?_⟩
  have htotal : (n:ℝ) ≤ ((K:ℝ)+5) * (50*Real.log T) := by
    have h := blocks γ _ hu (T-2) (K+5)
    push_cast at h
    have hi (i : Fin n) : T-2 ≤ γ i ∧ γ i < T-2+((K:ℝ)+5) :=
      ⟨(central i).1.1,by linarith [(central i).1.2]⟩
    simpa only [ite_eq_left (hi _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h
  rw [count_sum,Fintype.sum_prod_type]
  change (∑ i : Fin n, ∑ j : Fin n, if |γ i - γ j| ≤ 2 then (1:ℝ) else 0) ≤ _
  have hb (i : Fin n) :
      (∑ j : Fin n, if |γ i - γ j| ≤ 2 then (1:ℝ) else 0) ≤ 5 * (50*Real.log T) := by
    have hr := blocks γ _ hu (γ i-2) 5
    push_cast at hr
    apply le_trans _ hr
    refine sum_le_sum fun j _ => ?_
    split_ifs with h₁ h₂
    · exact le_rfl
    · obtain ⟨a,b⟩ := abs_le.mp h₁
      exact (h₂ ⟨by linarith,by linarith⟩).elim
    · norm_num
    · exact le_rfl
  apply le_trans (sum_le_sum (fun i _ => hb i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right htotal (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (Real.log T)),
    sq_nonneg (Real.log T)]

end
end TriangleSR2

namespace TriangleSR2
open Finset
noncomputable section

theorem fit {n : ℕ} {T C D : ℝ} (γ : Fin n → ℝ) (ht : 10 ≤ T)
    (hc : 0 < C) (hd : 0 < D)
    (hp : ((edges T ⌊Real.sqrt T⌋₊ γ).card:ℝ) ≤ C * (⌊Real.sqrt T⌋₊:ℝ) * (Real.log T)^2)
    (hpoly : ∀ (d u : ℝ), |d| ≤ 1 → ‖poly ⌈Real.sqrt (Real.log T)⌉₊ d u‖ ≤ D) :
    let K := ⌊Real.sqrt T⌋₊
    let l := Real.log T
    let R := ⌈Real.sqrt l⌉₊
    let A := (K:ℝ)*l
    let H : ℝ → ℂ := fun t => e (-2*T*t)*F T K γ R t
    let m := ⌈A*Real.sqrt l/3⌉₊
    let x : ℕ → ℝ := fun a => 4*l/3+(a:ℝ)*l/(3*(m:ℝ))
    ∀ (a : ℕ) (u : ℝ), a < m → 0 ≤ u → u ≤ 1 →
      let t := (1-u)*x a+u*x (a+1)
      ‖H t - ((1-(u:ℂ))*H (x a) + (u:ℂ)*H (x (a+1)))‖ ≤ 10*(C*D)*A := by
  intro K l R A H m x
  let c (p : Fin n × Fin n) := poly R ((γ p.1-γ p.2)/2) (center T (γ p.1) (γ p.2))
  let w (p : Fin n × Fin n) := γ p.1+γ p.2-2*T
  have he : H = fun t => ∑ p ∈ edges T K γ, c p * e (w p*t) := by
    funext t
    unfold H
    rw [F_expand,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [show w p*t = -2*T*t+t*(γ p.1+γ p.2) by unfold w; ring,e_add]
    unfold c
    ring
  have hb : (∑ p ∈ edges T K γ, ‖c p‖) ≤ C*D*(K:ℝ)*l^2 := by
    refine le_trans (b:=∑ _ ∈ edges T K γ, D)
      (sum_le_sum fun p h => hpoly _ _ (edge_bounds h).1) ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hp hd.le).trans_eq (by unfold K l; ring)
  rw [he]
  exact chord ht (by positivity : 0 ≤ C*D) (edges T K γ) c w
    (fun p h => (edge_bounds h).2) hb

theorem solve (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
    let K := ⌊Real.sqrt T⌋₊
    let l := Real.log T
    let R := ⌈Real.sqrt l⌉₊
    let A := (K:ℝ)*l
    ∀ (n : ℕ) (γ : Fin n → ℝ),
      (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
        if T-2 ≤ y ∧ y ≤ T+(K:ℝ)+2 then
          analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I) else 0) →
    let H : ℝ → ℂ := fun t => e (-2*T*t)*F T K γ R t
    let m := ⌈A*Real.sqrt l/3⌉₊
    let x : ℕ → ℝ := fun a => 4*l/3+(a:ℝ)*l/(3*(m:ℝ))
    (∀ (M : ℕ) (t : ℝ), 1 ≤ M →
      ‖Q T K γ t - F T K γ M t‖ ≤ C*(A + l^2 + A*l/(M:ℝ)^2)) ∧
    ∀ (a : ℕ) (u : ℝ), a < m → 0 ≤ u → u ≤ 1 →
      let t := (1-u)*x a + u*x (a+1)
      ‖e (-2*T*t)*Q T K γ t - ((1-(u:ℂ))*H (x a) + (u:ℂ)*H (x (a+1)))‖ ≤ C*A := by
  obtain ⟨C,hC,hcount⟩ := counts rh
  obtain ⟨D,hD,hfour⟩ := fourier
  obtain ⟨B,hB,hq⟩ := qoff C hC
  refine ⟨20*(B+C*D),by positivity,?_⟩
  intro T ht K l R A n γ hγ H m x
  have hl : 0 < l := Real.log_pos (by linarith)
  have ha0 : 0 ≤ A := by unfold A; positivity
  obtain ⟨hγ₁,hγ₂,hp⟩ := hcount T ht n γ hγ
  have hp' := edge_count (K:=K) (T:=T) γ C hp
  have htail (M : ℕ) (t : ℝ) (hM : 1 ≤ M) :
      ‖Q T K γ t - F T K γ M t‖ ≤ (B+C*D)*(A+l^2+A*l/(M:ℝ)^2) := by
    have h1 := hq T ht n γ hγ₁ hγ₂ t
    have h2 := trunc (M:=M) γ hD hp' (fun d u h => (hfour M d u hM h).1) t
    refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans ?_
    change B*(l^2+A)+C*D*(A*l/(M:ℝ)^2) ≤ _
    nlinarith only [show 0 ≤ (C*D)*(A+l^2) by positivity,
      show 0 ≤ B*(A*l/(M:ℝ)^2) by positivity]
  constructor
  · exact fun M t hM => (htail M t hM).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : B+C*D ≤ 20*(B+C*D)) (by positivity))
  intro a u hma hu hv t
  obtain ⟨hR,hA⟩ := absorb ht
  have hshift := fit γ ht hC hD hp' (fun d u h => (hfour R d u hR h).2) a u hma hu hv
  have herr : ‖e (-2*T*t)*Q T K γ t-H t‖ ≤ (B+C*D)*(10*A) := by
    unfold H
    rw [←mul_sub,norm_mul,e_norm,one_mul]
    exact (htail R t hR).trans (mul_le_mul_of_nonneg_left hA (by positivity))
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (H t) _).trans
    (add_le_add herr hshift)).trans ?_
  change (B+C*D)*(10*A)+10*(C*D)*A ≤ 20*(B+C*D)*A
  nlinarith only [mul_nonneg hB.le ha0]

end
end TriangleSR2

theorem Conjectures.TriangleLogSaving.SR2 : (RiemannHypothesis →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
let K := ⌊Real.sqrt T⌋₊
let l := Real.log T
let R := ⌈Real.sqrt l⌉₊
let A := (K:ℝ)*l
∀ (n : ℕ) (γ : Fin n → ℝ),
  (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
    if T-2 ≤ y ∧ y ≤ T+(K:ℝ)+2 then mult y else 0) →
let I := Finset.univ.filter (fun i => T ≤ γ i ∧ γ i ≤ T+(K:ℝ))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let b : ℤ → ℝ → ℂ := fun r d =>
  ∫ x : ℝ, ((g (x+d)*g (x-d):ℝ):ℂ) * e (-2*Real.pi*(r:ℝ)*x)
let B : ℤ → ℝ → ℂ := fun r t =>
  ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ |γ i-γ j| ≤ 2 then
    b r ((γ i-γ j)/2) * e (t*(γ i+γ j) + 2*Real.pi*(r:ℝ)*((γ i+γ j)/2-T-1/2))
    else 0
let Q : (ℝ → ℝ) → ℝ → ℂ := fun f t =>
  ∑ j ∈ Finset.range K, (∑ i : Fin n,
    (g (f (γ i) - T - (j:ℝ) - 1/2):ℂ) * e (t*f (γ i)))^2
let F : ℕ → ℝ → ℂ := fun m t => ∑ r ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), B r t
let H : ℝ → ℂ := fun t => e (-2*T*t)*F R t
let m := ⌈A*Real.sqrt l/3⌉₊
let x : ℕ → ℝ := fun a => 4*l/3+(a:ℝ)*l/(3*(m:ℝ))
(∀ (M : ℕ) (t : ℝ), 1 ≤ M →
 ‖Q id t - F M t‖ ≤ C*(A + l^2 + A*l/(M:ℝ)^2)) ∧
∀ (a : ℕ) (u : ℝ), a < m → 0 ≤ u → u ≤ 1 →
 let t := (1-u)*x a + u*x (a+1)
 ‖e (-2*T*t)*Q id t - ((1-(u:ℂ))*H (x a) + (u:ℂ)*H (x (a+1)))‖ ≤ C*A) := by
  exact TriangleSR2.solve
