import Mathlib
open Filter Set
open scoped Classical Topology
namespace ThreeRoots95
noncomputable section

def f (x t : ℝ) := x*t-Real.arctan t
def u (x : ℝ) := Real.sqrt ((1-x)/x)
def h (x : ℝ) := Real.arctan (u x)-Real.sqrt (x*(1-x))
variable {x : ℝ}

lemma up (hx : x ∈ Ioo (0:ℝ) 1) : 0 < u x :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hx.2) hx.1)
lemma usq (hx : x ∈ Ioo (0:ℝ) 1) : u x ^ 2 = (1-x)/x :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.2.le) hx.1.le)
lemma eqn (hx : x ∈ Ioo (0:ℝ) 1) : x*(1+(u x)^2) = 1 := by
  rw [usq hx,mul_add,mul_div_cancel₀ _ hx.1.ne']; ring
lemma h_eq (hx : x ∈ Ioo (0:ℝ) 1) : h x = Real.arctan (u x)-x*u x := by
  have hu : 0 ≤ x*u x := (mul_pos hx.1 (up hx)).le
  have he : (x*u x)^2=x*(1-x) := by
    rw [mul_pow,usq hx,sq,mul_assoc,mul_div_cancel₀ _ hx.1.ne']
  rw [h,←he,Real.sqrt_sq hu]

lemma odd (x t : ℝ) : f x (-t) = -f x t := by unfold f; rw [Real.arctan_neg]; ring
lemma neg (hx : x ∈ Ioo (0:ℝ) 1) : f x (u x) = -h x := by rw [f,h_eq hx]; ring
lemma pos (hx : x ∈ Ioo (0:ℝ) 1) : f x (-u x) = h x := by rw [odd,neg hx,neg_neg]
lemma der (x t : ℝ) : deriv (f x) t = x-1/(1+t^2) := by
  exact (show HasDerivAt (f x) (x-1/(1+t^2)) t by
    convert (((hasDerivAt_id' t).const_mul x).sub (Real.hasDerivAt_arctan t)) using 1
    · rfl
    · rw [mul_one]).deriv

lemma mid (hx : x ∈ Ioo (0:ℝ) 1) : StrictAntiOn (f x) (Icc (-u x) (u x)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold f; fun_prop)
  rw [interior_Icc]
  intro t ht
  rw [der,sub_neg,lt_div_iff₀ (by positivity)]
  have hs : t^2 < u x^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  exact (mul_lt_mul_of_pos_left (add_lt_add_right hs 1) hx.1).trans_eq (eqn hx)
lemma right (hx : x ∈ Ioo (0:ℝ) 1) : StrictMonoOn (f x) (Ici (u x)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
  rw [interior_Ici]
  intro t ht
  rw [der,sub_pos,div_lt_iff₀ (by positivity)]
  have hs := pow_lt_pow_left₀ (show u x < t from ht) (up hx).le (by decide : 2 ≠ 0)
  exact (eqn hx).symm.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right hs 1) hx.1)
lemma left (hx : x ∈ Ioo (0:ℝ) 1) : StrictMonoOn (f x) (Iic (-u x)) := by
  intro a ha b hb hab
  have he := right hx (show -b ∈ Ici (u x) by rw [mem_Ici]; linarith [show b ≤ -u x from hb])
    (show -a ∈ Ici (u x) by rw [mem_Ici]; linarith [show a ≤ -u x from ha]) (neg_lt_neg hab)
  rwa [odd,odd,neg_lt_neg_iff] at he

lemma exists_right (hx : x ∈ Ioo (0:ℝ) 1) {y : ℝ} (hy : -h x < y) :
    ∃ t : ℝ, u x < t ∧ f x t = y := by
  let b := max (u x) ((y+Real.pi)/x)
  have hb : u x ≤ b := le_max_left _ _
  have hb' : y+Real.pi ≤ x*b := by
    rw [mul_comm,←div_le_iff₀ hx.1]
    exact le_max_right _ _
  have hby : y < f x b := by
    unfold f
    linarith [Real.arctan_lt_pi_div_two b, Real.pi_pos]
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hb
    (show ContinuousOn (f x) (Icc (u x) b) by unfold f; fun_prop)
    (show y ∈ Ioo (f x (u x)) (f x b) from ⟨by rwa [neg hx],hby⟩)
  exact ⟨t,ht.1,he⟩

lemma three (hx : x ∈ Ioo (0:ℝ) 1) : 0 < h x ∧ ∀ y : ℝ,
    ((∃ a b c : ℝ, a < b ∧ b < c ∧ f x a = y ∧ f x b = y ∧ f x c = y) ↔ |y| < h x) := by
  have ha : -u x < u x := neg_lt_self (up hx)
  have ha₁ : -u x ∈ Icc (-u x) (u x) := left_mem_Icc.mpr ha.le
  have ha₂ : u x ∈ Icc (-u x) (u x) := right_mem_Icc.mpr ha.le
  refine ⟨?_,fun y => ?_⟩
  · have hh := mid hx ha₁ ha₂ ha
    rw [pos hx,neg hx] at hh
    linarith
  rw [abs_lt]
  constructor
  · rintro ⟨a,b,c,hab,hbc,hfa,hfb,hfc⟩
    have h₁ : -u x < b := by
      by_contra! h
      exact (left hx (hab.le.trans h) h hab).ne (hfa.trans hfb.symm)
    have h₂ : b < u x := by
      by_contra! h
      exact (right hx h (h.trans hbc.le) hbc).ne (hfb.trans hfc.symm)
    have hb : b ∈ Icc (-u x) (u x) := ⟨h₁.le,h₂.le⟩
    rw [←hfb,←neg hx,←pos hx]
    exact ⟨mid hx hb ha₂ h₂,mid hx ha₁ hb h₁⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨a,ha',hfa⟩ := exists_right hx (neg_lt_neg hr)
    obtain ⟨c,hc,hfc⟩ := exists_right hx hl
    obtain ⟨b,hb,hfb⟩ := intermediate_value_Ioo' ha.le
      (show ContinuousOn (f x) (Icc (-u x) (u x)) by unfold f; fun_prop)
      (show y ∈ Ioo (f x (u x)) (f x (-u x)) by rw [pos hx,neg hx]; exact ⟨hl,hr⟩)
    exact ⟨-a,b,c,(neg_lt_neg ha').trans hb.1,hb.2.trans hc,by rw [odd,hfa,neg_neg],hfb,hfc⟩

private lemma ratio : Tendsto (fun x => 2*h x/((1-x)*Real.sqrt (1-x)))
    (𝓝[<] 1) (𝓝 (4/3:ℝ)) := by
  have he : Tendsto (fun x => 2*(Real.arctan (u x)-x*u x)/((1-x)*Real.sqrt (1-x)))
      (𝓝[<] 1) (𝓝 (4/3:ℝ)) := by
    apply HasDerivAt.lhopital_zero_left_on_Ioo
      (f':=fun x => -2*u x) (g':=fun x => -3*Real.sqrt (1-x)/2) zero_lt_one
    · intro x hx
      have hu : DifferentiableAt ℝ u x := by
        unfold u
        have h₀ : DifferentiableAt ℝ (fun x : ℝ => (1-x)/x) x := by fun_prop (disch := exact hx.1.ne')
        exact h₀.sqrt (div_pos (sub_pos.mpr hx.2) hx.1).ne'
      convert (hu.hasDerivAt.arctan.sub
        ((hasDerivAt_id' x).mul hu.hasDerivAt)).const_mul 2 using 1
      rw [show 1/(1+u x^2)=x from (div_eq_iff (by positivity : 1+u x^2≠0)).mpr (eqn hx).symm]
      ring
    · intro x hx
      have hp : 0 < 1-x := sub_pos.mpr hx.2
      have hd := (hasDerivAt_id' x).const_sub 1
      convert hd.mul (hd.sqrt hp.ne') using 1
      field_simp
      nlinarith [Real.sq_sqrt hp.le]
    · intro x hx
      have hp : 0 < 1-x := sub_pos.mpr hx.2
      exact div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos_of_pos hp).ne') (by norm_num)
    · have hu : ContinuousAt u 1 := by unfold u; fun_prop (disch:=norm_num)
      have hc : ContinuousAt (fun x => 2*(Real.arctan (u x)-x*u x)) 1 := by fun_prop
      simpa [u] using hc.continuousWithinAt (s:=Iio 1) |>.tendsto
    · simpa using (show Continuous (fun x : ℝ => (1-x)*Real.sqrt (1-x)) by fun_prop).continuousAt
        (x:=1) |>.continuousWithinAt (s:=Iio 1) |>.tendsto
    · have hc : ContinuousAt (fun x : ℝ => 4/(3*Real.sqrt x)) 1 := by fun_prop (disch:=norm_num)
      have hh : Tendsto (fun x : ℝ => 4/(3*Real.sqrt x)) (𝓝[<] 1) (𝓝 (4/3)) := by
        simpa using hc.continuousWithinAt (s:=Iio 1) |>.tendsto
      apply hh.congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have hp : 0 < 1-x := sub_pos.mpr hx.2
      have hq := hx.1
      rw [u,Real.sqrt_div hp.le]
      field_simp
      norm_num
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [h_eq hx]
end
 
end ThreeRoots95

theorem Conjectures.TriangleLogSaving.Am95b : (open MeasureTheory in
open scoped Classical in
let f := fun x t : ℝ => x*t-Real.arctan t
let h := fun x : ℝ => Real.arctan (Real.sqrt ((1-x)/x))-Real.sqrt (x*(1-x))
(∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < h x ∧ ∀ y : ℝ,
 ((∃ a b c : ℝ, a < b ∧ b < c ∧ f x a = y ∧ f x b = y ∧ f x c = y) ↔ |y| < h x)) ∧
Filter.Tendsto (fun x => 2*h x/((1-x)*Real.sqrt (1-x)))
 (nhdsWithin 1 (Set.Iio 1)) (nhds (4/3:ℝ))) := by
  exact ⟨fun _ hx => ThreeRoots95.three hx,ThreeRoots95.ratio⟩
