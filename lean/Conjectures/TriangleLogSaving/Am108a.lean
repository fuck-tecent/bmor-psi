import Mathlib

open MeasureTheory
open scoped Real ComplexConjugate
namespace Kadec108

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x:ℂ))


theorem wave_pair (n m : ℤ) (a b : ℂ) :
    (∫ x in Set.Icc (-(π)) (π),
      (a * phase ((n:ℝ)*x)) * star (b * phase ((m:ℝ)*x))) =
    if n = m then ((2*π : ℝ) : ℂ) * (a * star b) else 0 := by
  let T := π
  have ht : 0 ≤ T := by exact Real.pi_pos.le
  let c : ℂ := (((n:ℝ):ℂ) - ((m:ℝ):ℂ)) * Complex.I
  have he (x : ℝ) : (a * phase ((n:ℝ)*x)) * star (b * phase ((m:ℝ)*x)) =
      a * star b * Complex.exp (c * (x:ℂ)) := by
    rw [phase, phase, star_mul, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_comm (Complex.exp (-Complex.I * (((m:ℝ)*x:ℝ):ℂ))) _, mul_mul_mul_comm,
      ← Complex.exp_add]
    unfold c
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ht)]
  by_cases h : n = m
  · subst m
    simp [c, intervalIntegral.integral_const, Complex.real_smul]
    ring

  · have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    have he' : Complex.exp (c * (T:ℂ)) = Complex.exp (c * ((-T:ℝ):ℂ)) := by
      have hi := Complex.exp_int_mul_two_pi_mul_I (n-m)
      have hw : c * (T:ℂ) = c * ((-T:ℝ):ℂ) + (↑(n-m):ℂ)*(2*π*Complex.I) := by
        unfold c T
        push_cast
        ring
      rw [hw, Complex.exp_add, hi,mul_one]
    rw [ite_eq_right h, integral_exp_mul_complex hc, he', sub_self, zero_div, mul_zero]

theorem periodic_parseval (N : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x in Set.Icc (-(π)) (π), ‖∑ n ∈ N, b n * phase ((n:ℝ)*x)‖^2) =
      2*π * ∑ n ∈ N, ‖b n‖^2 := by
  let T := π
  let V := fun n : ℤ => fun x : ℝ => b n * phase ((n:ℝ)*x)
  let R := fun n m : ℤ => fun x : ℝ => V n x * star (V m x)
  have hcont (n m : ℤ) : Continuous (R n m) := by
    unfold R V phase
    fun_prop
  have hcell (n : ℤ) :
      (∫ x in Set.Icc (-T) T, ∑ m ∈ N, R n m x) =
      ∑ m ∈ N, if n = m then ((2*T:ℝ):ℂ) * (b n * star (b m)) else 0 := by
    rw [integral_finsetSum N (fun m _ => (hcont n m).integrableOn_Icc)]
    exact Finset.sum_congr rfl fun m _ => wave_pair n m (b n) (b m)
  have he (x : ℝ) : ((‖∑ n ∈ N, b n * phase ((n:ℝ)*x)‖^2:ℝ):ℂ) =
       ∑ n ∈ N, ∑ m ∈ N, R n m x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  have hc (n : ℤ) : Continuous (fun x => ∑ m ∈ N, R n m x) :=
    continuous_finsetSum _ fun m _ => hcont n m
  rw [integral_finsetSum N (fun n _ => (hc n).integrableOn_Icc)]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hcell]
  simp [hn, Complex.mul_conj', Complex.ofReal_pow, T]

end Kadec108
open MeasureTheory Real Set
noncomputable section
namespace Kadec108

def amp (f : ℝ → ℂ) := Real.sqrt (∫ t in Icc (-π) π, ‖f t‖^2)

lemma amp_eq (f : ℝ → ℂ) (_hf : Continuous f)
    (h : MemLp f 2 (volume.restrict (Icc (-π) π))) :
    amp f = ‖h.toLp f‖ := by
  rw [norm_eq_sqrt_real_inner,L2.inner_def]
  unfold amp
  congr 1
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

lemma amp_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    amp (fun t => f t+g t) ≤ amp f+amp g := by
  have hf' : MemLp f 2 (volume.restrict (Icc (-π) π)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr (hf.norm.pow 2).integrableOn_Icc
  have hg' : MemLp g 2 (volume.restrict (Icc (-π) π)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr (hg.norm.pow 2).integrableOn_Icc
  change amp (f+g) ≤ _
  rw [amp_eq (f+g) (hf.add hg) (hf'.add hg'),amp_eq _ hf hf',amp_eq _ hg hg',MemLp.toLp_add]
  exact norm_add_le _ _

lemma amp_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ t ∈ Icc (-π) π, ‖g t‖ ≤ C) :
    amp (fun t => f t * g t) ≤ amp f * C := by
  unfold amp
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [← integral_mul_const]
  refine setIntegral_mono_on ((hf.mul hg).norm.pow 2).integrableOn_Icc
    (((hf.norm.pow 2).mul continuous_const).integrableOn_Icc) measurableSet_Icc ?_
  intro t ht
  rw [norm_mul,mul_pow]
  gcongr
  exact h t ht

end Kadec108
end
open Real Set
namespace Kadec108

lemma hinge (a b t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ π) :
    a*cos (a*t) ≤ b*cos (b*t) ∧ a*sin (a*t) ≤ b*sin (b*t) := by
  have hm : MonotoneOn (fun x => x*cos (x*t)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x =>
      1*cos (x*t)+x*(-sin (x*t)*(1*t))) (convex_Icc _ _) (by fun_prop) ?_ ?_
    · intro x _
      exact ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul_const t).cos).hasDerivWithinAt
    intro x hx
    have hy := interior_subset hx
    have hx0 : 0 ≤ x := ha.trans hy.1
    have hxe : x*t ≤ π/4 := by nlinarith [hy.2, mul_le_mul_of_nonneg_right (hy.2.trans hb) ht]
    have hxp := mul_nonneg hx0 ht
    have hsin : sin (x*t) ≤ sin (π/4) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hxe
    have hcos := cos_le_cos_of_nonneg_of_le_pi hxp (by linarith [pi_pos]) hxe
    rw [sin_pi_div_four] at hsin
    rw [cos_pi_div_four] at hcos
    have hsn := sin_nonneg_of_nonneg_of_le_pi hxp (by linarith [pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right (show x*t ≤ 1 by linarith [pi_lt_four]) hsn]
  refine ⟨hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab,?_⟩
  have hae : a*t ≤ b*t := by gcongr
  have hbe : b*t ≤ π/2 := by nlinarith [mul_le_mul_of_nonneg_right hb ht, pi_pos]
  have hap := mul_nonneg ha ht
  exact mul_le_mul hab (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hbe hae)
    (sin_nonneg_of_nonneg_of_le_pi hap (by linarith [pi_pos])) (ha.trans hab)

lemma trig (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/4)
    (t : ℝ) (ht : t ∈ Icc (-π) π) :
    |cos (b*t) - cos (a*t)| ≤ -cos (b*π) - -cos (a*π) ∧
    |sin (b*t) - sin (a*t)| ≤ sin (b*π) - sin (a*π) := by
  have hm₁ : MonotoneOn (fun x => cos (a*x)-cos (b*x)) (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x =>
      -sin (a*x)*(a*1) - -sin (b*x)*(b*1)) (convex_Icc _ _) (by fun_prop) ?_ ?_
    · intro x _
      exact ((((hasDerivAt_id' x).const_mul a).cos).sub
        (((hasDerivAt_id' x).const_mul b).cos)).hasDerivWithinAt
    intro x hx
    linarith [(hinge a b x ha hab hb (interior_subset hx).1 (interior_subset hx).2).2]
  have hm₂ : MonotoneOn (fun x => sin (b*x)-sin (a*x)) (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x =>
      cos (b*x)*(b*1) - cos (a*x)*(a*1)) (convex_Icc _ _) (by fun_prop) ?_ ?_
    · intro x _
      exact ((((hasDerivAt_id' x).const_mul b).sin).sub
        (((hasDerivAt_id' x).const_mul a).sin)).hasDerivWithinAt
    intro x hx
    linarith [(hinge a b x ha hab hb (interior_subset hx).1 (interior_subset hx).2).1]
  have hu : |t| ∈ Icc 0 π := ⟨abs_nonneg _,abs_le.mpr ht⟩
  have h₀ := hm₁ (left_mem_Icc.mpr pi_pos.le) hu hu.1
  have h₁ := hm₁ hu (right_mem_Icc.mpr pi_pos.le) hu.2
  have h₂ := hm₂ (left_mem_Icc.mpr pi_pos.le) hu hu.1
  have h₃ := hm₂ hu (right_mem_Icc.mpr pi_pos.le) hu.2
  simp only [mul_zero,sub_self] at h₀ h₂
  rcases le_total 0 t with ht'|ht'
  · rw [abs_of_nonneg ht'] at h₀ h₁ h₂ h₃
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp only [abs_of_nonpos ht', mul_neg,Real.cos_neg, Real.sin_neg] at h₀ h₁ h₂ h₃
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end Kadec108
open Real Set
noncomputable section
namespace Kadec108

def shell (S : Finset ℤ) (a : ℤ → ℂ) := Real.sqrt (2*π*∑ j ∈ S, ‖a j‖^2)
def wave (S : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :=
  ∑ j ∈ S, a j * phase ((j:ℝ)*t)
def remK (S : Finset ℤ) (a : ℤ → ℂ) (u : ℤ → ℝ) (K : ℝ → ℝ → ℝ) (b t : ℝ) :=
  ∑ j ∈ S, a j * phase ((j:ℝ)*t) * ((K (u j) t - K b t:ℝ):ℂ)

lemma wave_norm (S : Finset ℤ) (a : ℤ → ℂ) : amp (wave S a) = shell S a := by
  unfold amp wave shell
  rw [periodic_parseval]

lemma rem_cont (S : Finset ℤ) (a : ℤ → ℂ) (u : ℤ → ℝ)
    (K : ℝ → ℝ → ℝ) (b : ℝ) (hk : ∀ r, Continuous (K r)) :
    Continuous (remK S a u K b) := by
  unfold remK phase
  exact continuous_finsetSum _ (fun i _ => (by fun_prop : Continuous (fun t : ℝ =>
    a i * Complex.exp (Complex.I*↑((i:ℝ)*t)) * ((K (u i) t-K b t:ℝ):ℂ))))

lemma layer (a : ℤ → ℂ) (u : ℤ → ℝ) (K : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (D : ℝ) (hk : ∀ r, Continuous (K r))
    (hdiff : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ D → ∀ t ∈ Icc (-π) π,
      |K y t-K x t| ≤ g y-g x)
    (S : Finset ℤ) (b : ℝ) (hb : 0 ≤ b) (hd : b ≤ D)
    (hu : ∀ j ∈ S, b ≤ u j ∧ u j ≤ D) :
    amp (remK S a u K b) ≤ shell S a * (g D-g b) := by
  have hmono (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (h : y ≤ D) :
      0 ≤ g y-g x := (abs_nonneg _).trans (hdiff x y hx hy h 0 ⟨by linarith [pi_pos],pi_pos.le⟩)
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S u hn
      have hiu := hu i hi
      have hmin' : 0 ≤ u i := hb.trans hiu.1
      have hsm := ih (S.erase i) (Finset.erase_ssubset hi) (u i) hmin' hiu.2 (fun j hj =>
        ⟨hmin _ (Finset.mem_of_mem_erase hj),(hu j (Finset.mem_of_mem_erase hj)).2⟩)
      let H := fun t : ℝ => ((K (u i) t-K b t:ℝ):ℂ)
      have he : remK S a u K b = fun t =>
          wave S a t * H t + remK (S.erase i) a u K (u i) t := by
        funext t
        have hs : remK (S.erase i) a u K (u i) t = remK S a u K (u i) t := by
          unfold remK
          rw [← Finset.add_sum_erase S _ hi]
          simp
        rw [hs]
        unfold remK wave H
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      have hwc : Continuous (wave S a) := by unfold wave phase; fun_prop
      have hhc : Continuous H := by unfold H; fun_prop
      have hv := amp_mul hwc hhc (g (u i)-g b) (hmono b _ hb hiu.1 hiu.2) (by
        intro t ht
        unfold H
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact hdiff b (u i) hb hiu.1 hiu.2 t ht)
      rw [wave_norm] at hv
      have hsub : shell (S.erase i) a ≤ shell S a := by
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
      rw [he]
      refine (amp_add (hwc.mul hhc) (rem_cont _ _ _ _ _ hk)).trans ?_
      refine (add_le_add hv (hsm.trans (mul_le_mul_of_nonneg_right hsub
        (hmono (u i) D hmin' hiu.2 le_rfl)))).trans_eq ?_
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [remK,shell,amp]

end Kadec108
end
open Real Set MeasureTheory
noncomputable section
namespace Kadec108

def twist (x : ℝ) : ℂ := if 0 ≤ x then Complex.I else -Complex.I

lemma vary (j x t : ℝ) (z : ℂ) :
    z * phase ((j+x)*t) =
    z*phase (j*t) +
      (z*phase (j*t)*((cos (|x| * t)-cos (0*t):ℝ):ℂ) +
        z*twist x*phase (j*t)*((sin (|x| * t)-sin (0*t):ℝ):ℂ)) := by
  have hv : phase ((j+x)*t) = phase (j*t) * phase (x*t) := by
    unfold phase
    rw [add_mul, Complex.ofReal_add,mul_add,Complex.exp_add]
  have hj : phase (x*t) = ↑(cos (x*t)) + ↑(sin (x*t))*Complex.I := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I]
  rw [hv,hj,zero_mul,cos_zero,sin_zero]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,twist,ite_eq_left hx]
    push_cast
    ring
  · rw [abs_of_neg (lt_of_not_ge hx),twist,ite_eq_right hx,neg_mul,cos_neg,sin_neg]
    push_cast
    ring

lemma lower (S : Finset ℤ) (a : ℤ → ℂ) (D : ℝ) (hD : 0 ≤ D) (hu : D ≤ 1/4)
    (w : ℤ → ℝ) (hw : ∀ j : ℤ, |w j - (j:ℝ)| ≤ D) :
    (cos (D*π)-sin (D*π))*shell S a ≤
    amp (fun t => ∑ j ∈ S, a j*phase (w j*t)) := by
  let δ := fun j : ℤ => w j - (j:ℝ)
  let u := fun j : ℤ => |δ j|
  let b := fun j : ℤ => a j*twist (δ j)
  let K := fun x t : ℝ => cos (x*t)
  let M := fun x t : ℝ => sin (x*t)
  let C := remK S a u K 0
  let U := remK S b u M 0
  let F := fun t : ℝ => ∑ j ∈ S, a j*phase (w j*t)
  have hc : Continuous C := rem_cont _ _ _ _ _ (by intro r; unfold K; fun_prop)
  have hs : Continuous U := rem_cont _ _ _ _ _ (by intro r; unfold M; fun_prop)
  have hf : Continuous F := by unfold F phase; fun_prop
  have hu' : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ D := fun j _ => ⟨abs_nonneg _,hw j⟩
  have h₁ : amp C ≤ shell S a * (-cos (D*π) - -1) := by
    simpa only [zero_mul,cos_zero] using layer a u K (fun x => -cos (x*π)) D
      (by intro r; unfold K; fun_prop)
      (fun x y hx hy h t ht => (trig x y hx hy (h.trans hu) t ht).1) S 0 le_rfl hD hu'
  have h₂ : amp U ≤ shell S b * sin (D*π) := by
    simpa only [zero_mul,sin_zero,sub_zero] using layer b u M (fun x => sin (x*π)) D
      (by intro r; unfold M; fun_prop)
      (fun x y hx hy h t ht => (trig x y hx hy (h.trans hu) t ht).2) S 0 le_rfl hD hu'
  have hb : shell S b = shell S a := by
    have htw (x : ℝ) : ‖twist x‖ = 1 := by unfold twist; split <;> simp
    simp [shell,b,htw]
  rw [hb] at h₂
  have he : wave S a = fun t => F t + -(C t+U t) := by
    funext t
    unfold wave F C U remK K M b u
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hp := vary (j:ℝ) (δ j) t (a j)
    rw [show (j:ℝ)+δ j=w j by unfold δ; ring] at hp
    rw [hp]
    abel
  have htriangle := amp_add (g:=fun t => -(C t+U t)) hf (hc.add hs).neg
  rw [← he,wave_norm] at htriangle
  have hneg : amp (fun t => -(C t + U t)) = amp (fun t => C t + U t) := by
    simp only [amp,norm_neg]
  rw [hneg] at htriangle
  change _ ≤ amp F
  linarith [amp_add hc hs]

end Kadec108
end

open Kadec108

theorem Conjectures.TriangleLogSaving.Am108a : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ d : ℝ, 0 < d → d < 1/2 →
 ∃ A : ℝ, 0 < A ∧ ∀ c : ℝ,
 let w := fun j : ℤ => d*((⌊(j:ℝ)/d-c+1/2⌋:ℝ)+c)
 ∀ (I : Finset ℤ) (a : ℤ → ℂ),
 let F := fun t : ℝ => ∑ j ∈ I, a j * e (w j*t)
 let V := (∫ t in Set.Icc (-Real.pi) Real.pi, ‖F t‖^2)/(2*Real.pi)
 A*(∑ j ∈ I, ‖a j‖^2) ≤ V := by
  intro e d hd hd'
  let D := d/2
  have hp : 0 < D := by unfold D; positivity
  have hq : D < 1/4 := by unfold D; linarith
  have hx : D*π < π/4 := by nlinarith [pi_pos]
  have hy : 0 ≤ D*π := by positivity
  have hpos : 0 < cos (D*π)-sin (D*π) := by
    rw [sub_pos,← sin_pi_div_two_sub]
    exact strictMonoOn_sin (by constructor <;> linarith [pi_pos])
      (by constructor <;> linarith [pi_pos]) (by linarith)
  refine ⟨(cos (D*π)-sin (D*π))^2, by positivity, ?_⟩
  intro c w I a F V
  have hround (j : ℤ) : |w j - (j:ℝ)| ≤ D := by
    have ha := Int.floor_le ((j:ℝ)/d-c+1/2)
    have hb := Int.lt_floor_add_one ((j:ℝ)/d-c+1/2)
    have he : d*((j:ℝ)/d) = j := mul_div_cancel₀ _ hd.ne'
    unfold w D
    apply abs_le.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha hd.le, mul_lt_mul_of_pos_left hb hd]
  have hl : (cos (D*π)-sin (D*π))*shell I a ≤ amp F :=
    lower I a D hp.le hq.le w hround
  have hs : 0 ≤ shell I a := Real.sqrt_nonneg _
  have ht := pow_le_pow_left₀ (mul_nonneg hpos.le hs) hl 2
  unfold amp shell at ht
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at ht
  unfold V
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) ht
