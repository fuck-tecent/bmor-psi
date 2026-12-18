import Mathlib

/- Local slope estimates from one-sided curvature.
Compare the derivative with the primitive of the positive curvature.
On half a short interval one endpoint contribution dominates. Its reciprocal
is monotone, so the second mean value theorem controls the oscillatory integral. -/
open Real MeasureTheory Set Filter intervalIntegral

namespace LocalSlope
noncomputable section

def e (x : ℝ) := Complex.exp (Complex.I * x)
def loss (x : ℝ) := 1 - cos x

lemma loss_nonneg (x : ℝ) : 0 ≤ loss x := sub_nonneg.mpr (cos_le_one x)

lemma loss_eq (x : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    2 * loss (x - z.arg) = ‖e x - z‖^2 := by
  have hz' : e z.arg = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
    exact h
  have h : e x - z = (e (x-z.arg) - 1) * e z.arg := by
    rw [sub_mul, one_mul, show e (x-z.arg) * e z.arg = e x by
      unfold e; rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, sub_add_cancel], hz']
  rw [h,norm_mul,hz',hz,mul_one]
  let y := x-z.arg
  have hre : (e y).re = cos y := by rw [e,mul_comm,Complex.exp_ofReal_mul_I_re]
  have him : (e y).im = sin y := by rw [e,mul_comm,Complex.exp_ofReal_mul_I_im]
  have hs := Complex.sq_norm_sub_sq_re (e y - 1)
  rw [Complex.sub_re, Complex.sub_im,Complex.one_re,Complex.one_im,hre,him] at hs
  change 2 * (1-cos y) = ‖e y - 1‖^2
  nlinarith [sin_sq_add_cos_sq y]

lemma bounded_integral {g W : ℝ → ℝ} {l r h : ℝ}
    (hlr : l ≤ r) (hh : 0 < h)
    (hg : Continuous g) (hprim : ∀ c d : ℝ, (∫ t in c..d, g t) ≤ 2)
    (hp : ∀ t ∈ Icc l r, 100/h ≤ W t)
    (hmon : MonotoneOn W (Icc l r) ∨ AntitoneOn W (Icc l r)) :
    (∫ t in l..r, (W t)⁻¹ * g t) ≤ h/50 := by
  have wp (t) (ht : t ∈ Icc l r) : 0 < W t := lt_of_lt_of_le (by positivity) (hp t ht)
  have bound (x) (hx : x ∈ Icc l r) (c d : ℝ) :
      (W x)⁻¹ * (∫ t in c..d, g t) ≤ h/50 := by
    have pos := wp _ hx
    refine (mul_le_mul_of_nonneg_left (hprim c d) (by positivity : 0 ≤ (W x)⁻¹)).trans ?_
    have aux := (div_le_iff₀ hh).mp (hp x hx)
    field_simp
    linarith
  have hL := wp l (left_mem_Icc.mpr hlr)
  have hR := wp r (right_mem_Icc.mpr hlr)
  rcases hmon with hm|hm
  · have hf : AntitoneOn (fun t => (W t)⁻¹) (Icc l r) :=
      fun _ hx _ hy hxy => (inv_le_inv₀ (wp _ hy) (wp _ hx)).mpr (hm hx hy hxy)
    obtain ⟨c,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
      hlr (show 0 ≤ (W r)⁻¹ by positivity) hf (hg.intervalIntegrable _ _)
    rw [he]; exact bound _ (left_mem_Icc.mpr hlr) _ _
  · have hf : MonotoneOn (fun t => (W t)⁻¹) (Icc l r) :=
      fun _ hx _ hy hxy => (inv_le_inv₀ (wp _ hx) (wp _ hy)).mpr (hm hx hy hxy)
    obtain ⟨c,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hlr (show 0 ≤ (W l)⁻¹ by positivity) hf (hg.intervalIntegrable _ _)
    rw [he]; exact bound _ (right_mem_Icc.mpr hlr) _ _

lemma obstruction {d q W : ℝ → ℝ} {a h l r s : ℝ}
    (hh : 0 < h) (hs : |s| = 1)
    (hd : Continuous d) (hq : Continuous q)
    (hdq : ∀ t, HasDerivAt d (q t) t)
    (he : (∫ t in a..a+7*h, loss (d t)) ≤ h/1000)
    (hl : a ≤ l) (hr : r ≤ a+7*h) (hw : h/4 ≤ r-l)
    (hc : Continuous W) (hmon : MonotoneOn W (Icc l r) ∨ AntitoneOn W (Icc l r))
    (hcmp : ∀ t ∈ Icc l r, 100/h ≤ W t ∧ W t/2 ≤ s*q t ∧ s*q t ≤ 2*W t) :
    False := by
  have hlr : l ≤ r := by linarith
  let g := fun t => s * (cos (d t) * q t)
  have hg : Continuous g := continuous_const.mul ((Real.continuous_cos.comp hd).mul hq)
  have hp (c b : ℝ) : (∫ t in c..b, g t) ≤ 2 := by
    have hderiv (t : ℝ) : HasDerivAt (fun x => s * sin (d x)) (g t) t :=
      (hdq t).sin.const_mul s
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hg.intervalIntegrable _ _)]
    have hb (t : ℝ) : |s * sin (d t)| ≤ 1 := by
      rw [abs_mul,hs,one_mul]; exact abs_sin_le_one _
    linarith [(abs_le.mp (hb b)).2,(abs_le.mp (hb c)).1]
  have bound := bounded_integral hlr hh hg hp (fun t ht => (hcmp t ht).1) hmon
  have cl : Continuous (fun t => loss (d t)) := continuous_const.sub (Real.continuous_cos.comp hd)
  have ll : (∫ t in l..r, loss (d t)) ≤ h/1000 := by
    exact (integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall (fun t => loss_nonneg (d t)))
      (cl.intervalIntegrable _ _)).trans he
  have wp (t) (ht : t ∈ Icc l r) : 0 < W t :=
    lt_of_lt_of_le (by positivity) (hcmp t ht).1
  have ic : ContinuousOn (fun t => (W t)⁻¹ * g t) (Icc l r) :=
    (hc.continuousOn.inv₀ (fun t ht => (wp t ht).ne')).mul hg.continuousOn
  have cc : Continuous (fun t => 2 * loss (d t)) := continuous_const.mul cl
  have hlow : (∫ t in l..r, (1/2:ℝ) - 2 * loss (d t)) ≤ ∫ t in l..r, (W t)⁻¹ * g t := by
    apply integral_mono_on hlr
      ((show Continuous (fun t => 1/2 - 2 * loss (d t)) from continuous_const.sub cc).intervalIntegrable _ _)
      (ic.intervalIntegrable_of_Icc hlr)
    intro t ht
    rw [le_inv_mul_iff₀ (wp t ht)]
    obtain ⟨_,h1,h2⟩ := hcmp t ht
    have hm := mul_le_mul_of_nonneg_right h2 (loss_nonneg (d t))
    unfold g loss at *
    linarith
  rw [integral_sub intervalIntegrable_const (cc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hlow
  linarith

lemma local_bound {d q f G : ℝ → ℝ} {a h s V x y : ℝ}
    (hh : 0 < h) (hs : |s| = 1)
    (hd : Continuous d) (hq : Continuous q)
    (hdq : ∀ t, HasDerivAt d (q t) t)
    (he : (∫ t in a..a+7*h, loss (d t)) ≤ h/1000)
    (eq : ∀ t, f (t+h) - f t = s*q t)
    (hG : Continuous G) (hm : Monotone G)
    (hb : ∀ u v, a ≤ u → u ≤ v → v ≤ a+8*h →
      G v-G u-V ≤ f v-f u ∧ f v-f u ≤ G v-G u)
    (hv : 0 ≤ V) (hx : a+2*h ≤ x) (hxy : x ≤ y) (hy : y ≤ a+6*h)
    (hyx : y-x ≤ h/2) :
    |f y - f x| ≤ 2*V + 100/h := by
  have hg := hb x y (by linarith) hxy (by linarith)
  have h100 : 0 < 100/h := by positivity
  rw [abs_le]
  refine ⟨by linarith [hm hxy], ?_⟩
  by_contra! hbig
  let m := x - h/4
  have dm : y - h + h/4 ≤ m := by unfold m; linarith
  have md : m+h/4 = x := by unfold m; ring
  by_cases cmp : G x-G m ≤ G (m+h)-G y
  · let W := fun t => G (t+h) - G x
    have hw : Continuous W := (hG.comp (continuous_id.add continuous_const)).sub continuous_const
    have hw' : Monotone W := fun _ _ htt => sub_le_sub_right (hm (by linarith)) _
    apply obstruction (l := m) (r := x) hh hs hd hq hdq he (by linarith) (by linarith)
      (by linarith) hw (Or.inl (hw'.monotoneOn _))
    intro t ht
    obtain ⟨ht1,ht2⟩ := ht
    have hb' := hb t (t+h) (by linarith) (by linarith) (by linarith)
    rw [eq] at hb'
    have h1 := hm ht1
    have h2 := hm ht2
    have h3 := hm (show m+h ≤ t+h by linarith)
    have h4 := hm (show y ≤ m+h by linarith)
    unfold W
    constructor
    · linarith
    constructor <;> linarith
  · let W := fun t => G y - G t
    have hw : Continuous W := continuous_const.sub hG
    have hw' : Antitone W := fun _ _ htt => sub_le_sub_left (hm htt) _
    apply obstruction (l := y-h) (r := m) hh hs hd hq hdq he (by linarith) (by linarith)
      (by linarith) hw (Or.inr (hw'.antitoneOn _))
    intro t ht
    obtain ⟨ht1,ht2⟩ := ht
    have hb' := hb t (t+h) (by linarith) (by linarith) (by linarith)
    rw [eq] at hb'
    have h1 := hm ht2
    have h2 := hm (show m ≤ x by linarith)
    have h3 := hm (show t+h ≤ m+h by linarith)
    have h4 := hm (show y ≤ t+h by linarith)
    unfold W
    constructor
    · linarith
    constructor <;> linarith

lemma chain {f : ℝ → ℝ} {a h Z : ℝ} (hh : 0 < h)
    (hyp : ∀ x y : ℝ, a+2*h ≤ x → x ≤ y → y ≤ a+6*h → y-x ≤ h/2 → |f y-f x| ≤ Z)
    {x y : ℝ} (hx : x ∈ Icc (a+2*h) (a+6*h)) (hy : y ∈ Icc (a+2*h) (a+6*h)) :
    |f x-f y| ≤ 8*Z := by
  have aux (n : ℕ) (u v : ℝ) (hu : a+2*h ≤ u) (huv : u ≤ v) (hv : v ≤ a+6*h)
      (hl : v-u ≤ n*(h/2)) : |f v-f u| ≤ n*Z := by
    induction n generalizing u v with
    | zero =>
      norm_num at hl
      rw [show v = u by linarith]
      simp
    | succ n ih =>
      let m := min (u+h/2) v
      have um : u ≤ m := le_min (by linarith) huv
      have mv : m ≤ v := min_le_right _ _
      push_cast at hl ⊢
      have mh : v-m ≤ n*(h/2) := by
        unfold m
        rcases le_total (u+h/2) v with h'|h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h', sub_self]; positivity
      have h1 := ih m v (hu.trans um) mv hv mh
      have h2 := hyp u m hu um (mv.trans hv) (by
        have := show m ≤ u+h/2 from min_le_left _ _
        linarith)
      linarith [abs_sub_le (f v) (f m) (f u)]
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm]
    simpa using aux 8 x y hx1 hxy hy2 (by norm_num; linarith)
  · simpa using aux 8 y x hy1 hxy hx2 (by norm_num; linarith)

def pos (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, max 0 (f t)

lemma pos_cont {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : Continuous (pos a f) :=
  continuous_primitive ((continuous_const.max hf).intervalIntegrable) a

lemma pos_mono {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : Monotone (pos a f) := by
  intro x y hxy
  have hc : Continuous (fun t => max 0 (f t)) := continuous_const.max hf
  rw [← sub_nonneg, pos, pos,
    integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg hxy (fun _ _ => le_max_left _ _)

lemma decomp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (a x : ℝ) :
    deriv φ x - deriv φ a =
    pos a (iteratedDeriv 2 φ) x - pos a (fun t => -iteratedDeriv 2 φ t) x := by
  have hd : ContDiff ℝ 1 (deriv φ) := hφ.deriv' (n := 1)
  have hd' : Differentiable ℝ (deriv φ) := hd.differentiable (by norm_num)
  have hc : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 (by norm_num)
  have eq : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have ht : Continuous (fun t => max 0 (iteratedDeriv 2 φ t)) := continuous_const.max hc
  have hu : Continuous (fun t => max 0 (-iteratedDeriv 2 φ t)) := continuous_const.max hc.neg
  unfold pos
  rw [← integral_sub (ht.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
  have hh : (fun t => max 0 (iteratedDeriv 2 φ t) - max 0 (-iteratedDeriv 2 φ t))
      = deriv (deriv φ) := by
    funext t
    rw [eq]
    rcases le_total (deriv (deriv φ) t) 0 with h|h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hh,integral_deriv_eq_sub (fun t _ => hd' t) ((eq ▸ hc : Continuous (deriv (deriv φ))).intervalIntegrable _ _)]

lemma global_bound {φ : ℝ → ℝ} {a h : ℝ} {z : ℂ}
    (hh : 0 < h) (hφ : ContDiff ℝ 2 φ) (hz : ‖z‖ = 1)
    (he : (∫ t in Icc a (a+7*h), ‖e (φ (t+h)-φ t)-z‖^2) ≤ h/1000)
    {x y : ℝ} (hx : x ∈ Icc (a+2*h) (a+6*h)) (hy : y ∈ Icc (a+2*h) (a+6*h)) :
    |deriv φ x - deriv φ y| ≤ 800 * (1/h +
      min (pos a (iteratedDeriv 2 φ) (a+8*h)) (pos a (fun t => -iteratedDeriv 2 φ t) (a+8*h))) := by
  let d := fun t => φ (t+h)-φ t-z.arg
  let q := fun t => deriv φ (t+h) - deriv φ t
  have hd : Continuous d := by unfold d; have := hφ.continuous; fun_prop
  have hcont := hφ.continuous_deriv (by norm_num)
  have hq : Continuous q := by unfold q; fun_prop
  have hdq (t : ℝ) : HasDerivAt d (q t) t := by
    have ha := hφ.differentiable (by norm_num)
    have ht : HasDerivAt (fun x => φ (x+h)) (deriv φ (t+h)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (ha (t+h)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const h)
    exact (ht.sub (ha t).hasDerivAt).sub_const _
  have he' : (∫ t in a..a+7*h, loss (d t)) ≤ h/1000 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a+7*h)] at he
    simp_rw [← loss_eq _ z hz] at he
    rw [intervalIntegral.integral_const_mul] at he
    unfold d
    linarith
  let P := pos a (iteratedDeriv 2 φ)
  let N := pos a (fun t => -iteratedDeriv 2 φ t)
  have hf := hφ.continuous_iteratedDeriv 2 (by norm_num)
  have cp : Continuous P := pos_cont hf a
  have cn : Continuous N := pos_cont hf.neg a
  have mp : Monotone P := pos_mono hf a
  have mn : Monotone N := pos_mono hf.neg a
  have hp : P a = 0 := by simp [P,pos]
  have hn : N a = 0 := by simp [N,pos]
  have de (u : ℝ) : deriv φ u - deriv φ a = P u - N u := decomp hφ a u
  have aux (s : ℝ) (hs : |s| = 1) (G T : ℝ → ℝ) (hc : Continuous G)
      (hm : Monotone G) (ht : Monotone T) (h0 : T a = 0)
      (hde : ∀ u, s * deriv φ u - s * deriv φ a = G u - T u) :
      |deriv φ x - deriv φ y| ≤ 800 * (1/h + T (a+8*h)) := by
    let f := fun u => s * deriv φ u
    have hb (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ a+8*h) :
        G v-G u-T (a+8*h) ≤ f v-f u ∧ f v-f u ≤ G v-G u := by
      unfold f
      constructor <;> linarith [ht hu,ht huv,ht hv,hde u,hde v]
    have heq (t : ℝ) : f (t+h)-f t = s*q t := by unfold f q; ring
    have hv : 0 ≤ T (a+8*h) := h0 ▸ ht (by linarith : a ≤ a+8*h)
    have hlocal (u v : ℝ) (hu : a+2*h ≤ u) (huv : u ≤ v) (hv' : v ≤ a+6*h)
        (hvu : v-u ≤ h/2) : |f v - f u| ≤ 2*T (a+8*h) + 100/h :=
      local_bound hh hs hd hq hdq he' heq hc hm hb hv hu huv hv' hvu
    have hchain := chain hh hlocal hx hy
    unfold f at hchain
    rw [← mul_sub,abs_mul,hs,one_mul,show (100:ℝ)/h = 100*(1/h) by ring] at hchain
    linarith only [hchain,hv]
  change _ ≤ 800 * (1/h + min (P (a+8*h)) (N (a+8*h)))
  rcases le_total (P (a+8*h)) (N (a+8*h)) with h|h
  · rw [min_eq_left h]
    exact aux (-1) (by norm_num) N P cn mn mp hp (fun u => by linarith [de u])
  · rw [min_eq_right h]
    exact aux 1 (by norm_num) P N cp mp mn hn (fun u => by simpa using de u)

end
end LocalSlope

theorem Conjectures.TriangleLogSaving.Cy1 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let V := fun (φ : ℝ → ℝ) (a b : ℝ) =>
 let f := iteratedDeriv 2 φ
 min (∫ t in Set.Icc a b, max 0 (f t)) (∫ t in Set.Icc a b, max 0 (-f t))
∃ C : ℝ, 0 < C ∧ ∀ (a h : ℝ) (φ : ℝ → ℝ), 0 < h → ContDiff ℝ 2 φ →
 (∃ z : ℂ, ‖z‖ = 1 ∧
  (∫ t in Set.Icc a (a+7*h), ‖e (φ (t+h)-φ t)-z‖^2) ≤ h/1000) →
 ∀ x ∈ Set.Icc (a+2*h) (a+6*h), ∀ y ∈ Set.Icc (a+2*h) (a+6*h),
 |deriv φ x-deriv φ y| ≤ C*(1/h + V φ a (a+8*h)) := by
  refine ⟨800, by norm_num, ?_⟩
  intro a h φ hh hφ hz x hx y hy
  obtain ⟨z,hz,he⟩ := hz
  have aux := LocalSlope.global_bound hh hφ hz he hx hy
  unfold LocalSlope.pos at aux
  simp only [intervalIntegral.integral_of_le (by linarith : a ≤ a+8*h)] at aux
  dsimp only
  simp only [integral_Icc_eq_integral_Ioc]
  exact aux
