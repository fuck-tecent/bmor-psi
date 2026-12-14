import Conjectures.Goldbach.Anon05Sign.AsTwist

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05

def medRound (q : G) (x : ℝ) : ℤ := (gnorm q : ℤ) * ⌊x / N q⌋

theorem medRound_le (q : G) (hq : q ≠ 0) (x : ℝ) :
    |(medRound q x:ℝ) - x| ≤ N q := by
  have h := N_pos hq
  have hlo := (le_div_iff₀ h).mp (Int.floor_le (x/N q))
  have hhi := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x/N q))
  rw [medRound,Int.cast_mul,Int.cast_natCast,←N_nat]
  apply abs_le.mpr
  constructor <;> linarith

theorem medRound_mono (q : G) : Monotone (medRound q) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (Int.floor_mono (div_le_div_of_nonneg_right h (N_nn q)))
    (by positivity)

def medAdd (q z : G) (x y : ℝ) : G :=
  ⟨z.re + medRound q x, z.im + medRound q y⟩

theorem medAdd_dvd (q z : G) (x y : ℝ) : q ∣ medAdd q z x y - z := by
  have hdvd : q ∣ (gnorm q : G) := ⟨star q, (mul_star_eq_gnorm q).symm⟩
  apply hdvd.trans
  refine ⟨⟨⌊x / N q⌋, ⌊y / N q⌋⟩,?_⟩
  ext <;> simp [medAdd, medRound]

def medX (q : G) (a : ℝ) (z : G) : G := medAdd q z (a*z.im) 0
def medY (q : G) (b : ℝ) (z : G) : G := medAdd q z 0 (b*z.re)

@[simp] theorem medRound_zero (q : G) : medRound q 0 = 0 := by simp [medRound]
@[simp] theorem medX_im (q : G) (a : ℝ) (z : G) : (medX q a z).im = z.im := by simp [medX,medAdd]
@[simp] theorem medY_re (q : G) (b : ℝ) (z : G) : (medY q b z).re = z.re := by simp [medY,medAdd]

theorem medX_inj (q : G) (a : ℝ) : Function.Injective (medX q a) := by
  intro z w h
  have him : z.im = w.im := by simpa using congrArg (fun z : G => z.im) h
  have hre : z.re = w.re := by
    simpa [medX,medAdd,him] using congrArg (fun z : G => z.re) h
  exact Zsqrtd.ext hre him

theorem medY_inj (q : G) (b : ℝ) : Function.Injective (medY q b) := by
  intro z w h
  have hre : z.re = w.re := by simpa using congrArg (fun z : G => z.re) h
  have him : z.im = w.im := by
    simpa [medY,medAdd,hre] using congrArg (fun z : G => z.im) h
  exact Zsqrtd.ext hre him

def medShear (q : G) (a b : ℝ) := medX q a ∘ medY q b ∘ medX q a

theorem medShear_inj (q : G) (a b : ℝ) : Function.Injective (medShear q a b) :=
  (medX_inj q a).comp ((medY_inj q b).comp (medX_inj q a))

theorem medShear_dvd (q : G) (a b : ℝ) (z : G) : q ∣ medShear q a b z - z := by
  let z₁ := medX q a z
  let z₂ := medY q b z₁
  have h1 : q ∣ z₁ - z := medAdd_dvd _ _ _ _
  have h2 : q ∣ z₂ - z₁ := medAdd_dvd _ _ _ _
  have h3 : q ∣ medShear q a b z - z₂ := medAdd_dvd _ _ _ _
  simpa only [sub_add_sub_cancel] using dvd_add h3 (dvd_add h2 h1)

def medDil (q : G) (e : ℝ) (z : G) := medAdd q z (e*z.re) (e*z.im)

theorem medDil_inj (q : G) (e : ℝ) (he : 0≤e) : Function.Injective (medDil q e) := by
  have hi : StrictMono (fun x : ℤ => x + medRound q (e*x)) := by
    intro x y h
    exact add_lt_add_of_lt_of_le h
      (medRound_mono q (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) he))
  intro z w h
  exact Zsqrtd.ext (hi.injective (congrArg (fun z : G => z.re) h))
    (hi.injective (congrArg (fun z : G => z.im) h))

theorem medDil_err (q : G) (hq : q ≠ 0) (e : ℝ) (z : G) :
    ‖ι (medDil q e z) - (↑(1+e:ℝ):ℂ) * ι z‖ ≤ 2*N q := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have h1 := medRound_le q hq (e*z.re)
  have h2 := medRound_le q hq (e*z.im)
  have hr (u : G) : (ι u).re = (u.re:ℝ) := (GaussianInt.intCast_re u).symm
  have hi (u : G) : (ι u).im = (u.im:ℝ) := (GaussianInt.intCast_im u).symm
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,hr,hi,medDil,medAdd,Int.cast_add]
  convert add_le_add h1 h2 using 1 <;> ring_nf

theorem medι_re (z : G) : (ι z).re = (z.re:ℝ) := (GaussianInt.intCast_re z).symm
theorem medι_im (z : G) : (ι z).im = (z.im:ℝ) := (GaussianInt.intCast_im z).symm

theorem medShear_err_real {x y u v w a b c D : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (he : 1 + a*b = c) (he' : a + c*a = -b)
    (h₁ : |u - x - a*y| ≤ D) (h₂ : |v - y - b*u| ≤ D) (h₃ : |w - u - a*v| ≤ D) :
    |w - (c*x - b*y)| + |v - (c*y + b*x)| ≤ 5*D := by
  have h₄ : w - (c*x - b*y) = c*(u-x-a*y) + a*(v-y-b*u) + (w-u-a*v) := by
    linear_combination u * he + y * he'
  have h₅ : v - (c*y + b*x) = b*(u-x-a*y) + (v-y-b*u) := by
    linear_combination y * he
  have hmul {a x : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ D) : |a*x| ≤ D := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ha hx (abs_nonneg _) zero_le_one
  rw [h₄,h₅]
  apply (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (hmul hc h₁) (hmul ha h₂))) h₃))
    ((abs_add_le ..).trans (add_le_add (hmul hb h₁) h₂))).trans
  linarith

theorem medShear_err (q : G) (hq : q ≠ 0) (ω : ℂ) (hω : ‖ω‖=1) (hre : 0≤ω.re) (z : G) :
    ‖ι (medShear q (-ω.im/(1+ω.re)) ω.im z) - ω * ι z‖ ≤ 5*N q := by
  let a := -ω.im/(1+ω.re)
  have hb := (Complex.abs_im_le_norm ω).trans hω.le
  have hc := (Complex.abs_re_le_norm ω).trans hω.le
  have hp : 0 < 1+ω.re := by linarith
  have ha : |a| ≤ 1 := by
    unfold a
    rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  have hs : ω.re * ω.re + ω.im * ω.im = 1 := by
    change Complex.normSq ω = 1
    rw [Complex.normSq_eq_norm_sq,hω,one_pow]
  have he : 1 + a * ω.im = ω.re := by unfold a; field_simp; nlinarith
  have he' : a + ω.re * a = -ω.im := by unfold a; field_simp; ring
  let u := medX q a z
  let v := medY q ω.im u
  let w := medX q a v
  have h₁ : |(u.re:ℝ) - z.re - a*z.im| ≤ N q := by
    simpa [u,medX,medAdd] using medRound_le q hq (a*z.im)
  have h₂ : |(v.im:ℝ) - z.im - ω.im*u.re| ≤ N q := by
    simpa [v,medY,medAdd,show u.im = z.im from medX_im _ _ _] using medRound_le q hq (ω.im*u.re)
  have h₃ : |(w.re:ℝ) - u.re - a*v.im| ≤ N q := by
    simpa [w,medX,medAdd,show v.re = u.re from medY_re _ _ _] using medRound_le q hq (a*v.im)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,medShear,
    Function.comp_apply,medι_re,medι_im,a,w,v,u,medX_im]
    using medShear_err_real ha hb hc he he' h₁ h₂ h₃

theorem med_angle {m : ℤ} (hm : m ≠ 0) (t : ℝ) :
    ∃ ω : ℂ, ‖ω‖=1 ∧ 0 ≤ ω.re ∧ rot (freq m t) (ω*ω) = -1 := by
  let θ := Real.pi/(2*(m:ℝ))
  let ω := Complex.exp ((θ:ℂ)*Complex.I)
  have hm1 : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| from abs_pos.mpr hm)
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast hm
  have hb : |θ| ≤ Real.pi/2 := by
    unfold θ
    rw [abs_div,abs_of_pos Real.pi_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith
  have hw : ‖ω‖=1 := by simp [ω,Complex.norm_exp]
  refine ⟨ω,hw,?_,?_⟩
  · have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hb)
    simpa [ω,Complex.exp_re] using hc
  · have hw' : ‖ω*ω‖=1 := by rw [norm_mul,hw,one_mul]
    rw [rot_form m t (norm_pos_iff.mp (by rw [hw']; norm_num)), hw']
    simp only [Complex.ofReal_one,div_one,Real.log_one,mul_zero,Complex.ofReal_zero,
      Complex.exp_zero,mul_one]
    unfold ω
    rw [← Complex.exp_add,← Complex.exp_int_mul,←Complex.exp_pi_mul_I]
    congr 1
    unfold θ
    push_cast
    field_simp
    ring

theorem med_radial {L t : ℝ} (hL : 10≤L) (ht : L^8≤|t|) :
    ∃ e : ℝ, 0≤e ∧ e≤4/L^8 ∧ rot (freq 0 t) ((1+e:ℝ):ℂ) = -1 := by
  have h8 : 10≤L^8 := hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) (by norm_num))
  have ht' : 0 < |t| := by linarith
  let x := Real.pi/(2*|t|)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    rw [show x = Real.pi/(2*|t|) from rfl,div_le_iff₀ (by positivity)]
    linarith only [Real.pi_lt_four,h8,ht]
  refine ⟨Real.exp x - 1, sub_nonneg.mpr (Real.one_le_exp hx.le), ?_, ?_⟩
  · have he := Real.abs_exp_sub_one_le (show |x| ≤ 1 by rw [abs_of_pos hx]; exact hx')
    rw [abs_of_pos hx] at he
    apply ((le_abs_self _).trans he).trans
    rw [show 2*x = Real.pi/|t| by unfold x; ring]
    exact div_le_div₀ (by norm_num) Real.pi_lt_four.le (by linarith) ht
  rw [show 1+(Real.exp x-1)=Real.exp x by ring,rot_eq,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  simp only [Int.cast_zero,zero_mul,zero_add]
  rcases lt_or_gt_of_ne (abs_pos.mp ht') with h|h
  · have h₁ : 2*t*x = -Real.pi := by unfold x; rw [abs_of_neg h]; field_simp; rw [div_self h.ne]
    rw [h₁,Complex.ofReal_neg,mul_neg,mul_comm,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  · have h₁ : 2*t*x = Real.pi := by unfold x; rw [abs_of_pos h]; field_simp
    rw [h₁,mul_comm,Complex.exp_pi_mul_I]

theorem med_move {q : G} (hq : q ≠ 0) {L : ℝ} (hL : 10≤L) {m : ℤ} {t : ℝ}
    (h : m ≠ 0 ∨ L^8 ≤ |t|) :
    ∃ (f : G → G) (u : ℂ), Function.Injective f ∧ (∀ z, q ∣ f z - z) ∧
      1 ≤ ‖u‖ ∧ ‖u‖ ≤ 1+4/L^8 ∧ rot (freq m t) u = -1 ∧
      ∀ z, ‖ι (f z) - u * ι z‖ ≤ 10 * N q := by
  have hL' : 0 < L := by linarith
  by_cases hm : m = 0
  · subst m
    obtain ⟨e,he,he',hr⟩ := med_radial hL (h.resolve_left (by simp))
    refine ⟨medDil q e, ↑(1+e:ℝ), medDil_inj q e he, fun z => medAdd_dvd _ _ _ _, ?_, ?_, hr, ?_⟩
    · rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤1+e)]
      linarith
    · rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤1+e)]
      linarith
    · intro z
      linarith only [N_nn q, medDil_err q hq e z]
  obtain ⟨ω,hω,hre,hr⟩ := med_angle hm t
  let f := medShear q (-ω.im/(1+ω.re)) ω.im
  have hi : Function.Injective f := medShear_inj _ _ _
  have hd (z : G) : q ∣ f z - z := medShear_dvd _ _ _ _
  have hω' : ‖ω*ω‖=1 := by rw [norm_mul,hω,one_mul]
  refine ⟨f ∘ f, ω*ω, hi.comp hi, ?_, hω'.ge, ?_, hr, ?_⟩
  · intro z
    simpa only [sub_add_sub_cancel,Function.comp_apply] using dvd_add (hd (f z)) (hd z)
  · rw [hω']
    exact le_add_of_nonneg_right (by positivity)
  intro z
  rw [Function.comp_apply,mul_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ω * ι (f z)) _).trans
  rw [←mul_sub,norm_mul,hω,one_mul]
  have hf (x : G) : ‖ι (f x) - ω * ι x‖ ≤ 5*N q := medShear_err q hq ω hω hre x
  linarith only [hf z, hf (f z)]

theorem med_log_error (ξ : ℂ) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖rot ξ (1+v) - 1‖ ≤ 2*‖ξ‖*‖v‖ := by
  unfold rot
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (Complex.norm_log_one_add_half_le_self hv) (norm_nonneg _)).trans
  nlinarith only [mul_nonneg (norm_nonneg ξ) (norm_nonneg v)]

theorem med_wave_error {q : G} {χ : Fn} {m : ℤ} {t A E : ℝ}
    (h : Twist q χ m) {u : ℂ} {z y : G} (hzu : q ∣ y-z)
    (hu : 1 ≤ ‖u‖) (hr : rot (freq m t) u = -1) (hz : 0<‖ι z‖)
    (hA : 1 ≤ A) (hE : 0 ≤ E) (hE' : E ≤ 1) (hξ : ‖freq m t‖ ≤ A)
    (happrox : 2*A*‖ι y - u*ι z‖ ≤ E * ‖ι z‖) :
    ‖wave χ m t y + wave χ m t z‖ ≤ E := by
  have hu' : 0 < ‖u‖ := by linarith
  have hmul : u * ι z ≠ 0 := mul_ne_zero (norm_pos_iff.mp hu') (norm_pos_iff.mp hz)
  let v := (ι y - u * ι z)/(u * ι z)
  have hv : 2*A*‖v‖ ≤ E := by
    unfold v
    rw [norm_div,←mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hmul)]
    apply happrox.trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz.le hu) hE
  have hsmall : ‖v‖ ≤ 1/2 := by
    linarith only [hv,hE',mul_le_mul_of_nonneg_right hA (norm_nonneg v)]
  have hv' : 1+v ≠ 0 := by
    intro he
    rw [show v = -1 from eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hsmall
    norm_num at hsmall
  have he : ι y = (1+v)*(u*ι z) := by
    unfold v
    rw [add_mul,one_mul,div_mul_cancel₀ _ hmul]
    ring
  have hy : y ≠ 0 := by
    intro hy
    have hj : ι y ≠ 0 := he.symm ▸ mul_ne_zero hv' hmul
    exact hj (by simp [hy])
  have hz' : z ≠ 0 := fun he => (norm_pos_iff.mp hz) (by simp [he])
  rw [wave,ite_eq_right hy,wave,ite_eq_right hz',h.periodic y z hzu,he,
    rot_mul _ _ hv' hmul,rot_mul _ _ (norm_pos_iff.mp hu') (norm_pos_iff.mp hz),hr]
  have hi (a b c : ℂ) : a*(b*(-1*c)) + a*c = -(a*c*(b-1)) := by ring
  rw [hi,norm_neg,norm_mul,norm_mul,norm_rot,mul_one]
  apply (mul_le_of_le_one_left (norm_nonneg _) (h.bound z)).trans
  apply (med_log_error _ hsmall).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by norm_num : (0:ℝ)≤2))
    (norm_nonneg _)).trans hv

theorem med_subsum {a b : Finset G} (h : a ⊆ b) {g : G → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) :
    ‖(∑ z ∈ b, g z) - ∑ z ∈ a, g z‖ ≤ (b.card:ℝ) - a.card := by
  rw [←sum_sdiff_eq_sub h,←Nat.cast_sub (card_le_card h),←card_sdiff_of_subset h]
  apply (norm_sum_le ..).trans
  simpa using sum_le_sum (s:=b \ a) (fun z _ => hg z)

theorem med_anti_total {a b c : Finset G} (ha : a ⊆ c) {g : G → ℂ}
    (hg : ∀ z, ‖g z‖ ≤ 1) {f : G → G} (hf : Function.Injective f)
    (hf' : ∀ z ∈ a, f z ∈ c) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ z ∈ a, z ∉ b → ‖g (f z) + g z‖ ≤ E) :
    2 * ‖∑ z ∈ a, g z‖ ≤ a.card * E + 2 * b.card + 2 * ((c.card:ℝ)-a.card) := by
  have hi : a.image f ⊆ c := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hf' z hz
  have hd := med_subsum ha hg
  have hd' := med_subsum hi hg
  rw [sum_image hf.injOn,card_image_of_injective _ hf] at hd'
  have hpoint (z : G) (hz : z ∈ a) : ‖g (f z) + g z‖ ≤ E + (if z ∈ b then (2:ℝ) else 0) := by
    by_cases hb : z ∈ b
    · rw [ite_eq_left hb]
      linarith only [hE,hg z, hg (f z), norm_add_le (g (f z)) (g z)]
    · simpa [hb] using h z hz hb
  have ht := (norm_sum_le a (fun z => g (f z)+g z)).trans (sum_le_sum hpoint)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_mem,sum_const,
    nsmul_eq_mul] at ht
  have hcard : ((a ∩ b).card:ℝ) ≤ b.card := by exact_mod_cast card_le_card (inter_subset_right : a ∩ b ⊆ b)
  have hlin (x y z : ℂ) : 2 * ‖x‖ ≤ ‖y+x‖ + ‖z-y‖ + ‖z-x‖ := by
    rw [←Complex.norm_two,←norm_mul,show (2:ℂ)*x = (y+x)+(z-y)-(z-x) by ring]
    exact (norm_sub_le ..).trans (add_le_add_left (norm_add_le ..) _)
  linarith only [hlin (∑ z ∈ a, g z) (∑ z ∈ a, g (f z)) (∑ z ∈ c, g z), ht,hcard,hd,hd']

theorem med_anti_disk {Y E : ℝ} (hY : 1≤Y) (hE : 0≤E) (hE1 : E≤1)
    (hbig : √Y ≤ Y*E) {g : G → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1)
    {f : G → G} (hf : Function.Injective f)
    (hf' : ∀ z ∈ disk Y, f z ∈ disk (Y+35*(Y*E)))
    (h : ∀ z ∈ disk Y, z ∉ disk (Y*E) → ‖g (f z) + g z‖ ≤ E) :
    ‖∑ z ∈ disk Y, g z‖ ≤ 400*(Y*E) := by
  have hY0 : 0 ≤ Y := by linarith
  have hB : 1 ≤ Y*E := (Real.one_le_sqrt.mpr hY).trans hbig
  have hu : Y ≤ Y+35*(Y*E) := by linarith
  have hs : disk Y ⊆ disk (Y+35*(Y*E)) := fun _ hz => mem_disk.mpr ((mem_disk.mp hz).trans hu)
  have hsqrt : √(Y+35*(Y*E)) ≤ 6*√Y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hY0]
    nlinarith
  have hc := disk_diff hY0 hu
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hc
  have htot := med_anti_total hs hg hf hf' hE h
  linarith only [htot,hc,hB,hbig,hsqrt,disk_le hB,mul_le_mul_of_nonneg_right (disk_le hY) hE]

theorem med_params {L A : ℝ} (hL : 100≤L) (hA : 20*L^11≤A) :
    1 ≤ A ∧ 1 ≤ A^4 ∧ √(A^4) ≤ A^4 * (1/L^6) ∧
    0 ≤ 1/L^6 ∧ 1/L^6 ≤ 1 ∧ 400*(A^4*(1/L^6)) < A^4/L^4 := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have ha : 1≤A := by linarith only [one_le_pow₀ hL1 (n:=11),hA]
  have ha0 : 0 < A := by linarith
  refine ⟨ha, one_le_pow₀ ha, ?_,by positivity, one_div_le_one_div_of_le
    (by norm_num) (one_le_pow₀ hL1) |>.trans (by norm_num),?_⟩
  · rw [show A^4 = (A^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    have h6 : L^6 ≤ A^2 := by
      linarith only [pow_le_pow_right₀ hL1 (by norm_num : 6≤11),hA,
        le_self_pow₀ ha (by norm_num : 2≠0),one_le_pow₀ hL1 (n:=11)]
    field_simp
    exact h6
  · field_simp
    nlinarith

theorem med_disk_image {A L : ℝ} (hL : 100≤L) (hA : 20*L^11≤A) {u : ℂ}
    (hu : ‖u‖≤1+4/L^8) {z y : G} (hz : z ∈ disk (A^4))
    (hy : ‖ι y-u*ι z‖ ≤ 10*L^2) :
    y ∈ disk (A^4+35*(A^4*(1/L^6))) := by
  obtain ⟨ha,_,_,hE,hE',_⟩ := med_params hL hA
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < A := by linarith
  have h8 : 10*L^2 ≤ A^2*(1/L^6) := by
    field_simp
    nlinarith only [pow_le_pow_right₀ hL1 (by norm_num : 8≤11),hA,
      le_self_pow₀ ha (by norm_num : 2≠0),one_le_pow₀ hL1 (n:=11)]
  have hz' : ‖ι z‖ ≤ A^2 := by
    rw [mem_disk,N_sq] at hz
    nlinarith only [hz,sq_nonneg A,norm_nonneg (ι z)]
  have hu' : ‖u‖ ≤ 1+4*(1/L^6) := by
    have hu' := one_div_le_one_div_of_le (by positivity : 0<L^6)
      (pow_le_pow_right₀ hL1 (by norm_num : 6≤8))
    rw [show 4/L^8 = 4*(1/L^8) by ring] at hu
    linarith only [hu,hu']
  have he := norm_le_norm_sub_add (ι y) (u*ι z)
  rw [norm_mul] at he
  have he' : ‖ι y‖ ≤ A^2*(1+5*(1/L^6)) := by
    linarith only [hy,h8,he,mul_le_mul hu' hz' (norm_nonneg _) (by positivity)]
  rw [mem_disk,N_sq]
  apply (pow_le_pow_left₀ (norm_nonneg _) he' 2).trans
  have hpow : (1+5*(1/L^6))^2 ≤ 1+35*(1/L^6) := by
    nlinarith only [mul_le_mul_of_nonneg_right hE' hE]
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hpow (sq_nonneg (A^2))).trans_eq
  ring

theorem med_far {A L : ℝ} (hL : 100≤L) (hA : 20*L^11≤A) {z : G}
    (hz : z ∉ disk (A^4*(1/L^6))) :
    0 < ‖ι z‖ ∧ 2*A*(10*L^2) ≤ (1/L^6)*‖ι z‖ := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < A := (by positivity : 0 < 20*L^11).trans_le hA
  have hz' : A^2/L^3 < ‖ι z‖ := by
    rw [mem_disk,N_sq,not_le] at hz
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    apply lt_of_eq_of_lt _ hz
    ring
  refine ⟨(by positivity : 0 < A^2/L^3).trans hz',?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hz'.le (by positivity : 0≤1/L^6))
  field_simp
  linarith only [hA]

theorem med_statement {A L : ℝ} (hL : 100 ≤ L) (hA : 20*L^11 ≤ A)
    {q : G} {χ : Fn} {m : ℤ} {t : ℝ}
    (h : Twist q χ m) (hq : N q ≤ L^2) (hf : ‖freq m t‖ ≤ A)
    (hmode : m ≠ 0 ∨ L^8 ≤ |t|) :
    ‖∑ z ∈ (disk (A^4)).erase 0, wave χ m t z‖ < A^4/L^4 := by
  obtain ⟨ha,hY,hbig,hE,hE1,hnum⟩ := med_params hL hA
  have h0 : (0 : G) ∈ disk (A^4) := by simp [mem_disk,show 0 ≤ A^4 by positivity]
  have he := sum_erase_add _ (wave χ m t) h0
  rw [wave_zero,add_zero] at he
  rw [he]
  obtain ⟨f,u,hi,hd,hu,hu',hr,herr⟩ := med_move h.nz (by linarith : 10 ≤ L) hmode
  apply lt_of_le_of_lt _ hnum
  have hh (z : G) : ‖ι (f z)-u*ι z‖ ≤ 10*L^2 := by linarith only [herr z,hq]
  apply med_anti_disk hY hE hE1 hbig (wave_bound h t) hi
  · exact fun z hz => med_disk_image hL hA hu' hz (hh z)
  intro z _ hz
  obtain ⟨hz',hz''⟩ := med_far hL hA hz
  exact med_wave_error h (hd z) hu hr hz' ha hE hE1 hf
    ((mul_le_mul_of_nonneg_left (hh z) (by linarith : 0≤2*A)).trans hz'')

theorem medium : ∀ᶠ Y : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t : ℝ),
    Twist q χ m → N q ≤ Real.log Y ^ 2 → ‖freq m t‖ ≤ Y^(1/4:ℝ) →
    (m ≠ 0 ∨ Real.log Y ^ 8 ≤ |t|) →
    ‖∑ z ∈ (disk Y).erase 0, wave χ m t z‖ < Y / Real.log Y ^ 4 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (isLittleO_log_rpow_rpow_atTop 11 (by norm_num : (0:ℝ)<1/4)).bound
      (by norm_num : (0:ℝ)<1/20)] with Y hY hL ha q χ m t h hq hf hmode
  have hE : (log Y)^(11:ℝ) = (log Y)^11 := by norm_cast
  rw [hE,Real.norm_of_nonneg (by positivity : 0≤Y^(1/4:ℝ))] at ha
  have hA : 20*(log Y)^11 ≤ Y^(1/4:ℝ) := by linarith only [ha,le_norm_self ((log Y)^11)]
  have hs := med_statement hL hA h hq hf hmode
  rw [←Real.rpow_mul_natCast hY.le, show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one] at hs
  exact hs

end As05
