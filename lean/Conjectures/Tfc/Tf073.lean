import Mathlib
import Conjectures.Tfc.Tf072

-- The polar formulas and trial function come from TF072 by kamyururi.
-- We use the finite exponent identities of TF024 by team109.
-- We work at one physical scale for both profiles. The difference of
-- the potentials times the radius satisfies a positive kernel equation.
-- Equal masses force a change of sign. The normalized positive and
-- negative parts would violate an integral bound for the logarithmic kernel.
-- The explicit core threshold suffices. No limiting onset is used.

noncomputable section
open Real Set MeasureTheory
namespace N73
abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
def L (t s : ℝ) := log ((s+t)/|s-t|)
def v (t : ℝ) := min t (1/t)
def K (t s : ℝ) := s/t*L t s
def B (b : ℝ → ℝ) := ∫ t, t^2*b t^2 ∂μ
structure Coef (b : ℝ → ℝ) : Prop where
  meas : Measurable b
  nn : ∀ t, 0 ≤ b t
  small : ∀ t, 0 < t → t < 1 → b t ≤ 1/10^8
  int : Integrable b μ
  mass : (∫ t, b t ∂μ) ≤ 2
  sq : Integrable (fun t => t^2*b t^2) μ
  bd : B b ≤ 813/1000
structure Wave (b D : ℝ → ℝ) : Prop where
  meas : Measurable D
  int : Integrable (fun t => b t*D t) μ
  sq : Integrable (fun t => b t*D t^2) μ
  row : ∀ t, 0 < t → Integrable (fun s => L t s*(b s*D s)) μ
  eq : ∀ t, 0 < t → D t = ∫ s, L t s*(b s*D s) ∂μ
  pos : ∃ t, 0 < t ∧ 0 < D t
  neg : ∃ t, 0 < t ∧ D t < 0
def V (m : ℝ) (z : ℝ → ℝ) (t : ℝ) := z t + z t^m
structure Ray (m : ℝ) (z : ℝ → ℝ) : Prop where
  ct : Continuous z
  pos : ∀ t, 0 < z t
  anti : AntitoneOn z (Ici 0)
  row : ∀ t, 0 < t → Integrable (fun s => K t s*z s^3) μ
  eq : ∀ t, 0 < t → V m z t = 23/40 * ∫ s, K t s*z s^3 ∂μ
  i4 : Integrable (fun t => t^2*z t^4) μ
  iq : Integrable (fun t => t^2*z t^(m+3)) μ
  ratio : (∫ t, t^2*z t^4 ∂μ) ≤ 8*(∫ t, t^2*z t^(m+3) ∂μ)
  mass : 0 < ∫ t, t^2*z t^4 ∂μ
  bound : (∫ t, t^2*z t^4 ∂μ) ≤ 6061/10000
def Aim (q : ℝ) : Prop := by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    target 3 1 (3/2) q

-- Control a single sign by truncating the logarithm in reciprocal coordinates.
namespace Self
def l (x : ℝ) := max 0 (-log x)
def H (a t s : ℝ) := l (|t⁻¹-s⁻¹|/a)
def Q (b : ℝ → ℝ) (a : ℝ) (z : ℝ×ℝ) :=
  (z.1^2*b z.1^2)*(H a z.1 z.2 ^2 / z.2^2)

lemma lsq : (∫ x, l x ^2 ∂μ) = 2 := by
  have G := Gamma_nat_eq_factorial 2
  rw [Gamma_eq_integral (by norm_num)] at G
  norm_num [Nat.factorial,Real.rpow_two] at G
  unfold μ
  rw [← integral_comp_exp, ← integral_neg_eq_self, ← G,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x
  · simp [l, hx, max_eq_right hx.le]
  · simp [l,hx,max_eq_left (le_of_not_gt hx)]

lemma row {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (fun s => H a t s ^2 / s^2) μ ∧
    (∫ s, H a t s ^2 / s^2 ∂μ) ≤ 4*a := by
  let q (s : ℝ) := l (|t⁻¹-s|/a)^2
  have hq : (∫ s, q s) = 4*a := by
    have h := Measure.integral_comp_div (fun x => l |x| ^2) a
    simp only [abs_div, abs_of_pos ha, smul_eq_mul,
      integral_comp_abs (f := fun x => l x ^2)] at h
    rw [show (∫ s, q s) = ∫ s : ℝ, l (|s|/a)^2 from
      integral_sub_left_eq_self (fun s => l (|s|/a)^2) volume t⁻¹,
      h, show (∫ x in Ioi 0, l x ^2) = 2 from lsq]
    ring
  have hqi : Integrable q := by
    by_contra hn
    rw [integral_undef hn] at hq
    linarith
  have hd := fun (x : ℝ) (hx : x ∈ Ioi 0) =>
    (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt (s := Ioi 0)
  have i := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn q).mp hqi.integrableOn
  have u := (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn q).symm.le.trans (setIntegral_le_integral hqi
      (Filter.Eventually.of_forall fun s => sq_nonneg _))
  rw [hq] at u
  simpa only [IntegrableOn, μ, H, q, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg (_ : ℝ)),
    smul_eq_mul, div_eq_inv_mul] using And.intro i u

lemma qbd {a : ℝ} {b : ℝ → ℝ} (ha : 0 < a) (hb : Coef b) :
    Integrable (Q b a) (μ.prod μ) ∧
    (∫ z, Q b a z ∂μ.prod μ) ≤ B b*(4*a) := by
  have hQ : Measurable (Q b a) := by
    have := hb.meas
    unfold Q H l
    fun_prop
  have hn (z) : 0 ≤ Q b a z := by unfold Q; positivity
  have hs (t : ℝ) : (∫ s, Q b a (t,s) ∂μ) ≤ (t^2*b t^2)*(4*a) := by
    simp only [Q]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (row ha t).2 (by positivity)
  have hi : Integrable (Q b a) (μ.prod μ) := by
    refine (integrable_prod_iff hQ.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun t => (row ha t).1.const_mul (t^2*b t^2), ?_⟩
    refine (hb.sq.mul_const (4*a)).mono'
      (hQ.norm.aestronglyMeasurable.integral_prod_right') ?_
    filter_upwards with t
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    rw [abs_of_nonneg (integral_nonneg fun _ => hn _)]
    exact hs t
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, B, ← integral_mul_const]
  exact integral_mono hi.integral_prod_left (hb.sq.mul_const _) hs

lemma vp {t : ℝ} (ht : 0 < t) : 0 < v t := by unfold v; positivity

lemma vinv {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    t⁻¹ ≤ v t * exp (2*l t+d) := by
  have hn : 0 ≤ l t := le_max_left _ _
  have hl : -log t ≤ l t := le_max_right _ _
  rw [v, min_mul_of_nonneg _ _ (exp_pos _).le, one_div]
  refine le_min ?_ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by linarith)))
  calc
    _ = t * exp (-log t + -log t) := by
      rw [exp_add,exp_neg,exp_log ht]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ht.le

lemma logbd {t s m a : ℝ} (ht : 0 < t) (hs : 0 < s) (hne : s ≠ t)
    (hm : 0 < m) (ha : 0 < a) :
    L t s ≤ H a t s + log (2*m/a)-1 + v t/(2*m)+v s/(2*m)+2*l t+2*l s := by
  have hv := add_pos (vp ht) (vp hs)
  have hx : 0 < |t⁻¹-s⁻¹| := abs_pos.mpr (sub_ne_zero.mpr (inv_injective.ne hne.symm))
  have h : t⁻¹+s⁻¹ ≤ (v t+v s)*exp (2*l t+2*l s) := by
    rw [add_mul]
    refine add_le_add (vinv ht (mul_nonneg (by norm_num) (le_max_left _ _))) ?_
    rw [add_comm (2*l t)]
    exact vinv hs (mul_nonneg (by norm_num) (le_max_left _ _))
  have hq : (s+t)/|s-t| = (t⁻¹+s⁻¹)/|t⁻¹-s⁻¹| := by
    rw [show t⁻¹-s⁻¹=(s-t)/(t*s) by field_simp, abs_div, abs_of_pos (mul_pos ht hs)]
    field_simp
  have hlog := log_le_log (by positivity) h
  rw [log_mul hv.ne' (exp_pos _).ne',log_exp] at hlog
  have htang := log_le_sub_one_of_pos (show 0 < (v t+v s)/(2*m) by positivity)
  rw [log_div hv.ne' (by positivity),add_div] at htang
  have hH : -log (|t⁻¹-s⁻¹|/a) ≤ H a t s := le_max_right _ _
  rw [log_div hx.ne' ha.ne'] at hH
  rw [L,hq,log_div (by positivity) hx.ne',log_div (by positivity) ha.ne']
  linarith only [hlog,htang,hH]

def P (b f : ℝ → ℝ) (u m t : ℝ) :=
  u*(b t*f t) + v t*(b t*f t)/(2*m) + b t*f t^2/4000 + l t^2/25000
def U (b f : ℝ → ℝ) (u m E a : ℝ) (z : ℝ×ℝ) :=
  P b f u m z.1*(b z.2*f z.2) +
    ((b z.1*f z.1^2)*(b z.2*f z.2^2))/(4*E) + E/4*Q b a z

lemma pb {b : ℝ → ℝ} (hb : Coef b) (f : ℝ → ℝ) (u m : ℝ) {t : ℝ} (ht : 0 < t) :
    (u+v t/(2*m)+2*l t)*(b t*f t) ≤ P b f u m t := by
  have h : b t*l t^2 ≤ (1/10^8)*l t^2 := by
    by_cases h : t < 1
    · exact mul_le_mul_of_nonneg_right (hb.small t ht h) (sq_nonneg _)
    simp [l, max_eq_left (neg_nonpos.mpr (log_nonneg (le_of_not_gt h)))]
  unfold P
  linear_combination 4000*h + (mul_nonneg (hb.nn t) (sq_nonneg (f t-4000*l t)))/4000

lemma hyoung {b : ℝ → ℝ} (hb : Coef b) (f : ℝ → ℝ) (a : ℝ)
    {E t s : ℝ} (hE : 0 < E) (ht : 0 < t) (hs : 0 < s) :
    H a t s*(b t*f t)*(b s*f s) ≤
      ((b t*f t^2)*(b s*f s^2))/(2*E) + E/4*(Q b a (t,s)+Q b a (s,t)) := by
  have h := hb.nn t
  have k := hb.nn s
  simp only [Q, show H a s t=H a t s by unfold H; rw [abs_sub_comm]]
  field_simp
  linear_combination
    (4*t^2*s^2*b t*b s)*sq_nonneg (f t*f s-E*H a t s) +
    (2*E^2*H a t s^2)*sq_nonneg (t^2*b t-s^2*b s)

lemma major {b f : ℝ → ℝ} (hb : Coef b) (hn : ∀ t, 0 ≤ f t)
    {a m E t s : ℝ} (ha : 0 < a) (hm : 0 < m) (hE : 0 < E)
    (ht : 0 < t) (hs : 0 < s) (hne : s ≠ t) :
    b t*f t*(L t s*(b s*f s)) ≤
      U b f ((log (2*m/a)-1)/2) m E a (t,s) +
      U b f ((log (2*m/a)-1)/2) m E a (s,t) := by
  let u := (log (2*m/a)-1)/2
  have nt := mul_nonneg (hb.nn t) (hn t)
  have ns := mul_nonneg (hb.nn s) (hn s)
  have h := mul_le_mul_of_nonneg_right (logbd ht hs hne hm ha) (mul_nonneg nt ns)
  have k := mul_le_mul_of_nonneg_right (pb hb f u m ht) ns
  have j := mul_le_mul_of_nonneg_right (pb hb f u m hs) nt
  simp only [U]
  unfold u at k j
  linear_combination h + k + j + hyoung hb f a hE ht hs

lemma twice {A g : ℝ → ℝ} {W : ℝ×ℝ → ℝ} (hi : Integrable W (μ.prod μ))
    (hr : ∀ t, 0 < t → Integrable (fun s => L t s*g s) μ)
    (ha : Integrable A μ)
    (hh : ∀ t, 0 < t → A t ≤ g t*(∫ s, L t s*g s ∂μ))
    (hp : ∀ t s, 0 < t → 0 < s → s ≠ t → g t*(L t s*g s) ≤ W (t,s)+W (s,t)) :
    (∫ t, A t ∂μ) ≤ 2 * ∫ z, W z ∂μ.prod μ := by
  have hw := hi.add hi.swap
  have pos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  calc
    _ ≤ ∫ t, ∫ s, (W (t,s)+W (s,t)) ∂μ ∂μ := by
      refine integral_mono_ae ha hw.integral_prod_left ?_
      filter_upwards [pos,hw.prod_right_ae] with t ht it
      apply (hh t ht).trans
      rw [← integral_const_mul]
      refine integral_mono_ae ((hr t ht).const_mul _) it ?_
      have hx : ∀ᵐ s ∂μ, s ≠ t := by
        rw [ae_iff]
        simp
      filter_upwards [pos,hx] with s hs he using hp t s ht hs he
    _ = _ := by
      change (∫ t, ∫ s, (W + W ∘ Prod.swap) (t,s) ∂μ ∂μ) = _
      rw [← integral_prod _ hw, integral_add' hi hi.swap, Function.comp_def, integral_prod_swap,
        two_mul]

lemma mean {g : ℝ → ℝ} (mg : Measurable g) (ng : ∀ t, 0 ≤ g t)
    (ig : Integrable g μ) (h1 : (∫ t, g t ∂μ) = 1) :
    Integrable (fun t => v t*g t) μ ∧ 0 < ∫ t, v t*g t ∂μ := by
  have pos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable (fun t => v t*g t) μ := by
    refine ig.mono' (by unfold v; fun_prop) ?_
    filter_upwards [pos] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (vp ht).le (ng t))]
    apply mul_le_of_le_one_left (ng t)
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans ((div_le_iff₀ ht).mpr (by simpa))
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ᵐ[μ] fun t => v t*g t := by
    filter_upwards [pos] with t ht using mul_nonneg (vp ht).le (ng t)
  by_contra! h
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm h (integral_nonneg_of_ae hn))
  have hz : g =ᵐ[μ] 0 := by
    filter_upwards [pos,h0] with t ht h using (mul_eq_zero.mp h).resolve_left (vp ht).ne'
  rw [integral_congr_ae hz] at h1
  norm_num at h1

lemma Elow {b f : ℝ → ℝ} (hb : Coef b)
    (hi : Integrable (fun t => b t*f t) μ)
    (h1 : (∫ t, b t*f t ∂μ) = 1)
    (he : Integrable (fun t => b t*f t^2) μ) :
    1/2 ≤ ∫ t, b t*f t^2 ∂μ := by
  have h := integral_mono hi (he.add (hb.int.div_const 4)) (by
    intro t
    simp only [Pi.add_apply]
    nlinarith only [mul_nonneg (hb.nn t) (sq_nonneg (f t - 1/2))])
  rw [h1,integral_add' he (hb.int.div_const 4),integral_div] at h
  linarith only [h,hb.mass]

lemma cost {b f : ℝ → ℝ} {a m E : ℝ}
    (hi : Integrable (fun t => b t*f t) μ)
    (h1 : (∫ t, b t*f t ∂μ) = 1)
    (he : Integrable (fun t => b t*f t^2) μ)
    (hv : Integrable (fun t => v t*(b t*f t)) μ)
    (hm : 0 < m) (hm' : (∫ t, v t*(b t*f t) ∂μ) = m)
    (hE : 1/2 ≤ E) (hE' : (∫ t, b t*f t^2 ∂μ) = E)
    (iq : Integrable (Q b a) (μ.prod μ))
    (hq : (∫ z, Q b a z ∂μ.prod μ) ≤ 996/1000) :
    Integrable (U b f ((log (2*m/a)-1)/2) m E a) (μ.prod μ) ∧
      2*(∫ z, U b f ((log (2*m/a)-1)/2) m E a z ∂μ.prod μ) ≤
        999/1000*E + log (2*m/a) := by
  let u := (log (2*m/a)-1)/2
  have il : Integrable (fun t => l t ^2) μ :=
    .of_integral_ne_zero (lsq ▸ (by norm_num : (2 : ℝ) ≠ 0))
  have i := hi.const_mul u
  have j := hv.div_const (2*m)
  have k := he.div_const 4000
  have d := il.div_const 25000
  have ip : Integrable (P b f u m) μ := ((i.add j).add k).add d
  have w : (∫ t, P b f u m t ∂μ) = u*1 + 1/2 + E/4000 + 2/25000 := by
    have r := integral_add' ((i.add j).add k) d
    rw [integral_add' (i.add j) k, integral_add' i j, integral_const_mul,
      integral_div,integral_div,integral_div,h1,hm',hE',lsq,
      show m/(2*m)=1/2 by field_simp] at r
    exact r
  have x := ip.mul_prod hi
  have y := (he.mul_prod he).div_const (4*E)
  have z := iq.const_mul (E/4)
  have hp : 0 < E := by linarith
  refine ⟨(x.add y).add z, (congrArg (2*·) (integral_add' (x.add y) z)).trans_le ?_⟩
  rw [integral_add' x y, integral_prod_mul (P b f u m) (fun t => b t*f t), integral_div,
    integral_prod_mul (fun t => b t*f t^2) (fun t => b t*f t^2),
    integral_const_mul,h1,hE',w,show E*E/(4*E)=E/4 by field_simp]
  unfold u
  nlinarith only [hE,mul_le_mul_of_nonneg_left hq hp.le]

end Self

theorem self_bound {b f A : ℝ → ℝ} (hb : Coef b)
    (hf : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (hi : Integrable (fun t => b t*f t) μ)
    (h1 : (∫ t, b t*f t ∂μ) = 1)
    (he : Integrable (fun t => b t*f t^2) μ)
    (hr : ∀ t, 0 < t → Integrable (fun s => L t s*(b s*f s)) μ)
    (ha : Integrable A μ)
    (hh : ∀ t, 0 < t → A t ≤ b t*f t*(∫ s, L t s*(b s*f s) ∂μ)) :
    (∫ t, A t ∂μ) ≤ (999/1000)*(∫ t, b t*f t^2 ∂μ) +
      log (2*(∫ t, v t*(b t*f t) ∂μ)/(249/1000/(B b+1/1000))) := by
  let a := 249/1000/(B b+1/1000)
  have nb : 0 ≤ B b := integral_nonneg fun t => by positivity
  have hpos : 0 < a := by unfold a; positivity
  obtain ⟨iq,hq⟩ := Self.qbd hpos hb
  have hu : B b*(4*a) ≤ 996/1000 := by
    unfold a
    field_simp
    linarith
  obtain ⟨hv,hm⟩ := Self.mean (hb.meas.mul hf) (fun t => mul_nonneg (hb.nn t) (hn t)) hi h1
  have hE := Self.Elow hb hi h1 he
  obtain ⟨i,h⟩ := Self.cost hi h1 he hv hm rfl hE rfl iq (hq.trans hu)
  apply le_trans _ h
  apply Self.twice i hr ha hh
  exact fun t s ht hs hne => Self.major hb hn hpos hm (by linarith only [hE]) ht hs hne

-- Normalize the two signs separately and retain the cross terms.
def sc (b D : ℝ → ℝ) (t : ℝ) := if 0 < D t then b t else 0
def sm (b D : ℝ → ℝ) := ∫ t, sc b D t*D t ∂μ
def sf (b D : ℝ → ℝ) (t : ℝ) := max (D t) 0/sm b D
def sg (b D : ℝ → ℝ) (t : ℝ) := sc b D t*sf b D t
def su (b D : ℝ → ℝ) := ∫ t, v t*sg b D t ∂μ
lemma sneg {b D : ℝ → ℝ} (h : Wave b D) : Wave b (-D) :=
  ⟨h.meas.neg,by simpa using h.int.neg,by simpa using h.sq,
    fun t ht => by simpa using (h.row t ht).neg,
    fun t ht => by simp only [Pi.neg_apply,mul_neg,integral_neg,h.eq t ht],
    by simpa using h.neg, by simpa using h.pos⟩
lemma sprod (b D : ℝ → ℝ) (t : ℝ) : sg b D t = sc b D t*D t/sm b D := by
  by_cases h : 0 < D t
  · simp [sg,sf,sc,h,max_eq_left h.le,mul_div_assoc]
  · simp [sg,sf,sc,h]
lemma svp {t : ℝ} (ht : 0 < t) : 0 < v t := lt_min ht (by positivity)
lemma slow {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : s ≠ t) :
    2*v t*v s ≤ L t s := by
  have aux {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
      2*v y*v x ≤ log ((x+y)/(x-y)) := by
    have hx := hy.trans hxy
    have hl := sum_range_le_log_div (div_nonneg hy.le hx.le) ((div_lt_one hx).mpr hxy) 1
    norm_num at hl
    rw [show (1+y/x)/(1-y/x)=(x+y)/(x-y) by field_simp] at hl
    refine le_trans (b:=2*y/x) ?_ (by rw [mul_div_assoc]; linarith only [hl])
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      (min_le_right _ _) (svp hx).le (by positivity)
  unfold L
  rcases h.lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub,add_comm s t,mul_right_comm]
    exact aux hs h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact aux ht h

structure SPart (b D : ℝ → ℝ) : Prop where
  c : Coef (sc b D)
  m : 0 < sm b D
  i : Integrable (sg b D) μ
  j : (∫ t, sg b D t ∂μ) = 1
  e : Integrable (fun t => sc b D t*sf b D t^2) μ
  r : ∀ t, 0 < t → Integrable (fun s => L t s*sg b D s) μ
  a : Integrable (fun t => v t*sg b D t) μ
  u : 0 < su b D
lemma sfn {b D : ℝ → ℝ} (h : 0 < sm b D) (t : ℝ) : 0 ≤ sf b D t :=
  div_nonneg (le_max_right _ _) h.le
lemma spart {b D : ℝ → ℝ} (hb : Coef b) (h : Wave b D) : SPart b D := by
  have hm : MeasurableSet {t | 0 < D t} := measurableSet_lt measurable_const h.meas
  have hc (t : ℝ) : 0 ≤ sc b D t := by unfold sc; split <;> simp [hb.nn]
  have hm' : Measurable (sc b D) := Measurable.ite hm hb.meas measurable_const
  have hi : Integrable (sc b D) μ := by
    exact (hb.int.indicator hm).congr (Filter.Eventually.of_forall fun t => by simp [sc,indicator])
  have hs : Integrable (fun t => t^2*sc b D t^2) μ := by
    refine (hb.sq.indicator hm).congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases hp : 0 < D t <;> simp [sc,indicator,hp]
  have h' : Coef (sc b D) := by
    have hl (t : ℝ) : sc b D t ≤ b t := by unfold sc; split <;> simp [hb.nn]
    refine ⟨hm',hc,fun t ht h1 => (hl t).trans (hb.small t ht h1),hi,
      (integral_mono hi hb.int hl).trans hb.mass,hs,(integral_mono hs hb.sq ?_).trans hb.bd⟩
    exact fun t => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc t) (hl t) _) (sq_nonneg t)
  have hi' : Integrable (fun t => sc b D t*D t) μ := by
    exact (h.int.indicator hm).congr (Filter.Eventually.of_forall fun t => by simp [indicator,sc,ite_mul])
  have h0 (t : ℝ) : 0 ≤ sc b D t*D t := by
    unfold sc; split <;> simp [*,hb.nn]
  have hp : 0 < sm b D := by
    refine lt_of_le_of_ne (integral_nonneg h0) fun he => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall h0) hi').mp he.symm
    obtain ⟨t,ht,hd⟩ := h.pos
    rw [h.eq t ht] at hd
    apply hd.not_ge
    apply integral_nonpos_of_ae
    filter_upwards [hz,ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (μ := volume) (s := Ioi (0:ℝ)) (Measure.ae_ne volume t)] with s he hs hn
    have hL := (mul_nonneg (mul_nonneg (by norm_num) (svp ht).le) (svp hs).le).trans (slow ht hs hn)
    apply mul_nonpos_of_nonneg_of_nonpos hL
    by_cases hds : 0 < D s
    · simpa [sc,hds] using he.le
    · exact mul_nonpos_of_nonneg_of_nonpos (hb.nn s) (not_lt.mp hds)
  have hg : Integrable (sg b D) μ := by
    simpa only [show sg b D = _ from funext (sprod b D)] using hi'.div_const (sm b D)
  have hj : (∫ t, sg b D t ∂μ) = 1 := by
    simp_rw [sprod,integral_div]
    exact div_self hp.ne'
  have hn (t : ℝ) : 0 ≤ sg b D t := mul_nonneg (hc t) (sfn hp t)
  have ha : Integrable (fun t => v t*sg b D t) μ := by
    refine hg.mono' ?_ ?_
    · have := h.meas
      unfold v sg sf
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (svp ht).le (hn t))]
      apply mul_le_of_le_one_left (hn t)
      rcases le_total t 1 with h1|h1
      · exact min_le_of_left_le h1
      · exact min_le_of_right_le (one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by norm_num))
  refine ⟨h',hp,hg,hj,?_,?_,ha,?_⟩
  · refine ((h.sq.indicator hm).div_const ((sm b D)^2)).congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases hdt : 0 < D t
    · simp [indicator,sc,sf,hdt,max_eq_left hdt.le,div_pow,mul_div_assoc]
    · simp [indicator,sc,hdt]
  · intro t ht
    refine (((h.row t ht).indicator hm).div_const (sm b D)).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [sprod]
    by_cases hs : 0 < D s <;> simp [indicator,sc,hs,mul_div_assoc]
  · have hx : 0 ≤ᵐ[μ] fun t => v t*sg b D t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using mul_nonneg (svp ht).le (hn t)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hx) fun he => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hx ha).mp he.symm
    have hz' : sg b D =ᵐ[μ] 0 := by
      filter_upwards [hz,ae_restrict_mem measurableSet_Ioi] with t h0 ht using
        (mul_eq_zero.mp h0).resolve_left (svp ht).ne'
    simp [integral_congr_ae hz'] at hj
lemma scross {b D : ℝ → ℝ} (h : SPart b D) {t : ℝ} (ht : 0 < t) :
    2*v t*su b D ≤ ∫ s, L t s*sg b D s ∂μ := by
  rw [su,← integral_const_mul]
  refine integral_mono_ae (h.a.const_mul _) (h.r t ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (μ := volume) (s := Ioi (0:ℝ)) (Measure.ae_ne volume t)] with s hs hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (slow ht hs hn) (mul_nonneg (h.c.nn s) (sfn h.m s))

lemma sdif {b D : ℝ → ℝ} (h : SPart b D) (k : SPart b (-D)) (t s : ℝ) :
    L t s*(b s*D s) = sm b D*(L t s*sg b D s) - sm b (-D)*(L t s*sg b (-D) s) := by
  have aux {F : ℝ → ℝ} (p : SPart b F) :
      sm b F*(L t s*sg b F s) = L t s*(sc b F s*F s) := by
    rw [sprod,mul_left_comm,mul_div_cancel₀ _ p.m.ne']
  rw [aux h,aux k]
  rcases lt_trichotomy (D s) 0 with hd|hd|hd <;> simp [sc,hd,not_lt.mpr hd.le]

lemma sside {b D : ℝ → ℝ} (hw : Wave b D) (h : SPart b D) (k : SPart b (-D)) :
    2*sm b (-D)/sm b D*su b (-D)*su b D ≤
      log (2*su b D/(249/1000/(B (sc b D)+1/1000))) := by
  let r := 2*sm b (-D)/sm b D*su b (-D)
  have ha := h.e.add (h.a.const_mul r)
  have hf : Measurable (sf b D) := by
    have := hw.meas
    unfold sf; fun_prop
  have hs := self_bound h.c hf (sfn h.m) h.i h.j h.e h.r ha
  have hp : 0 ≤ ∫ t, sc b D t*sf b D t^2 ∂μ :=
    integral_nonneg fun t => mul_nonneg (h.c.nn t) (sq_nonneg _)
  suffices hi : ∀ t, 0 < t →
      sc b D t*sf b D t^2+r*(v t*sg b D t) ≤ sg b D t*(∫ s, L t s*sg b D s ∂μ) by
    specialize hs hi
    simp only [Pi.add_apply] at hs
    rw [integral_add h.e (h.a.const_mul r),integral_const_mul] at hs
    change r*(∫ t, v t*sg b D t ∂μ) ≤ log (2*(∫ t, v t*(sc b D t*sf b D t) ∂μ)/(249/1000/(B (sc b D)+1/1000)))
    linarith only [hs,hp]
  intro t ht
  by_cases hd : 0 < D t
  · have hq := hw.eq t ht
    simp_rw [sdif h k] at hq
    rw [integral_sub ((h.r t ht).const_mul _) ((k.r t ht).const_mul _),
      integral_const_mul,integral_const_mul] at hq
    have hz : sf b D t + r*v t ≤ ∫ s, L t s*sg b D s ∂μ := by
      apply le_of_mul_le_mul_left _ h.m
      unfold sf r
      rw [max_eq_left hd.le,mul_add,mul_div_cancel₀ _ h.m.ne']
      have hr : sm b D*(2*sm b (-D)/sm b D*su b (-D)*v t) =
          sm b (-D)*(2*v t*su b (-D)) := by
        have := h.m
        field_simp
      rw [hr]
      linarith only [hq,mul_le_mul_of_nonneg_left (scross k ht) k.m.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (show 0 ≤ sg b D t from
      mul_nonneg (h.c.nn t) (sfn h.m t)))
    unfold sg; exact le_of_eq (by ring)
  · simp [sg,sc,hd]
lemma sfail {C F p q x y : ℝ} (hc : 0 ≤ C) (hf : 0 ≤ F) (hb : C+F ≤ 813/1000)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (h : 2*q/p*y*x ≤ log (2*x/(249/1000/(C+1/1000))))
    (k : 2*p/q*x*y ≤ log (2*y/(249/1000/(F+1/1000)))) : False := by
  let c := 249/1000/(C+1/1000)
  let d := 249/1000/(F+1/1000)
  have h1 : 0 < c := by unfold c; positivity
  have h2 : 0 < d := by unfold d; positivity
  have h3 : 1 < c*d*exp 1 := by
    unfold c d
    rw [div_mul_div_comm,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    have hs : C+F+2/1000 ≤ 815/1000 := by linarith
    nlinarith only [Real.exp_one_gt_d9,sq_nonneg (C-F),
      pow_le_pow_left₀ (by positivity) hs 2]
  have h4 : 4*x*y ≤ 2*q/p*y*x+2*p/q*x*y := by
    field_simp
    nlinarith [sq_nonneg (p-q)]
  have h5 : 4*x*y ≤ log (2*x/c)+log (2*y/d) := h4.trans (add_le_add h k)
  rw [← log_mul (by positivity) (by positivity),div_mul_div_comm,
    show 2*x*(2*y)=4*x*y by ring] at h5
  have h6 : 4*x*y/(c*d) < 4*x*y*exp 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h3 (show 0 < 4*x*y by positivity)]
  have h7 := h5.trans_lt (log_lt_log (by positivity) h6)
  rw [log_mul (by positivity) (by positivity),log_exp] at h7
  linarith only [h7,log_le_sub_one_of_pos (show 0 < 4*x*y by positivity)]

theorem spectral {b D : ℝ → ℝ} (hb : Coef b) (hw : Wave b D) : False := by
  have h := spart hb hw
  have k := spart hb (sneg hw)
  have hs := sside (sneg hw) k (by simpa using h)
  rw [neg_neg] at hs
  have hn (c : ℝ → ℝ) : 0 ≤ B c :=
    integral_nonneg fun t => mul_nonneg (sq_nonneg t) (sq_nonneg _)
  refine sfail (hn _) (hn _) ?_ h.m k.m h.u k.u (sside hw h k) hs
  unfold B
  rw [← integral_add h.c.sq k.c.sq]
  refine (integral_mono (h.c.sq.add k.c.sq) hb.sq ?_).trans hb.bd
  intro t
  have hp := mul_nonneg (sq_nonneg t) (sq_nonneg (b t))
  rcases lt_trichotomy (D t) 0 with hd|hd|hd <;> simp [sc,hd,not_lt.mpr hd.le,hp]

-- The pressure identities force each contact radius to be at least 23 pi / 40.
lemma radius_pow {m x : ℝ} (hm : 10^15 ≤ m) (hx : 0 < x)
    (hd : 1/1000000 ≤ x^m) : 999999/1000000 ≤ x := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  have hi := log_le_log he hd
  rw [log_rpow hx] at hi
  have hl := one_sub_inv_le_log_of_pos he
  norm_num at hl
  by_contra! h
  have h' : log x ≤ -1/1000000 := by linarith [log_le_sub_one_of_pos hx]
  linarith only [hi,hl,hm,mul_le_mul_of_nonneg_left h' (show 0 ≤ m by linarith)]

lemma radius_scalar {m x : ℝ} (hm : 10^50 ≤ m) (hx : 0 < x)
    (hc : 1 ≤ x+x^m) : 999999/1000000 ≤ x := by
  by_contra! h
  exact (not_le_of_gt h) (radius_pow (m:=m) (by linarith) hx (by linarith))

theorem radius_lower {m : ℝ} {z : ℝ → ℝ} (hm : 10^50 ≤ m) (hz : Ray m z)
    (hc : 1 ≤ V m z 1) : 999999/1000000 ≤ z 1 :=
  radius_scalar hm (hz.pos 1) hc

namespace Radius
open Filter Scout072
open scoped Topology

def P (m : ℝ) (z : ℝ → ℝ) (t : ℝ) := 8*(t^2*z t^(m+3))-t^2*z t^4

variable {m a t : ℝ} {z : ℝ → ℝ}

lemma outer (hm : 10^50 ≤ m) (hx : 0 < z t) (hv : V m z t ≤ 1) :
    P m z t ≤ -(99992/100000)*(t^2*z t^4) := by
  have hb : z t^(m-1) ≤ 1/100000 := by
    by_contra! hh
    have h := radius_pow (m:=m-1) (by linarith) hx (by linarith)
    rw [rpow_sub_one hx.ne',lt_div_iff₀ hx] at hh
    unfold V at hv
    linarith
  rw [P,show z t^(m+3) = z t^(m-1)*z t^4 by
    convert rpow_add_natCast hx.ne' (m-1) 4 using 2; push_cast; ring]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ t^2*z t^4 by positivity)]

lemma mono (hm : 10^50 ≤ m) (hx : ∀ t, 0 < z t) (h : AntitoneOn z (Ici 0)) :
    AntitoneOn (V m z) (Ici 0) := by
  intro t ht s hs hts
  have hb := h ht hs hts
  exact add_le_add hb (Real.rpow_le_rpow (hx s).le hb (by linarith))

structure Data (m a : ℝ) (z : ℝ → ℝ) : Prop where
  hm : 10^50 ≤ m
  ha : 0 < a
  bd : a ≤ 23/40
  ct : Continuous z
  pos : ∀ t, 0 < z t
  anti : AntitoneOn z (Ici 0)
  one : V m z 1 = 1
  row : ∀ t, 0 < t → IntegrableOn (fun s => Scout072.K t s*z s^3) (Ioi 0)
  eq : ∀ t, 0 < t → V m z t = a * ∫ s in Ioi (0:ℝ), Scout072.K t s*z s^3
  ip : IntegrableOn (P m z) (Ioi 0)
  mp : 0 ≤ ∫ t in Ioi (0:ℝ), P m z t

lemma reduce (hm : 10^50 ≤ m) (hz : Ray m z) (hh : V m z 1 < 1) :
    ∃ a w, Data m a w := by
  have hi : Integrable (P m z) μ := (hz.iq.const_mul (8:ℝ)).sub hz.i4
  have hp : 0 ≤ ∫ t, P m z t ∂μ := by
    unfold P
    rw [integral_sub (hz.iq.const_mul _) hz.i4,integral_const_mul]
    linarith only [hz.ratio]
  have hv : 1 < V m z 0 := by
    by_contra! h
    have hq := hz.i4.const_mul (-(99992/100000):ℝ)
    have hl := integral_mono_ae hi hq (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact outer hm (hz.pos t) ((mono hm hz.pos hz.anti (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (mem_Ioi.mp ht).le) (mem_Ioi.mp ht).le).trans h))
    rw [integral_const_mul] at hl
    linarith only [hp,hl,hz.mass]
  have hc : Continuous (V m z) := hz.ct.add (hz.ct.rpow_const (fun t => Or.inl (hz.pos t).ne'))
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (1:ℝ) ∈ Icc _ _ from ⟨hh.le,hv.le⟩)
  have hc0 : 0 < c := lt_of_le_of_ne hc'.1 (by rintro rfl; linarith)
  have hj := (integrableOn_Ioi_comp_mul_left_iff (P m z) 0 hc0).mpr
    (by rw [mul_zero]; exact hi)
  have hk := integral_comp_mul_left_Ioi (P m z) 0 hc0
  have hr (t : ℝ) : P m z (c*t) = c^2*P m (fun s => z (c*s)) t := by unfold P; ring
  simp only [hr,mul_zero,smul_eq_mul] at hj hk
  rw [integral_const_mul] at hk
  refine ⟨23/40*c,fun t => z (c*t),hm,by positivity,by linarith [hc'.2],
    hz.ct.comp (continuous_const.mul continuous_id),fun t => hz.pos _,?_,by simpa [V] using he,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hz.anti (mul_nonneg hc0.le hx) (mul_nonneg hc0.le hy) (by gcongr)
  · intro t ht
    have hl := (integrableOn_Ioi_comp_mul_left_iff
      (fun s => Scout072.K (c*t) s*z s^3) 0 hc0).mpr
      (by rw [mul_zero]; exact hz.row _ (mul_pos hc0 ht))
    simpa only [K_scale hc0] using hl
  · intro t ht
    have hl := integral_comp_mul_left_Ioi (fun s => Scout072.K (c*t) s*z s^3) 0 hc0
    simp only [K_scale hc0,mul_zero,smul_eq_mul] at hl
    change V m z (c*t) = _
    rw [hz.eq _ (mul_pos hc0 ht),hl]
    field_simp
    rfl
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : c^2 ≠ 0)) _).mp hj
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hc0 2)
    rw [hk]
    exact mul_nonneg (by positivity) hp

namespace Data
variable (h : Data m a z)
include h

lemma split (ht : 0 < t) :
    IntegrableOn (fun s => Scout072.K t s*z s^3) (Ioc 0 1) ∧
    IntegrableOn (fun s => Scout072.K t s*z s^3) (Ioi 1) ∧
    V m z t = a*((∫ s in Ioc (0:ℝ) 1, Scout072.K t s*z s^3)+exterior z t) := by
  have hi := h.row t ht
  have hc := hi.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have he := hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))
  refine ⟨hc,he,?_⟩
  rw [h.eq t ht,← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc he]
  rfl

lemma lower (ht : t ∈ Ioc (0:ℝ) 1) : 999999/1000000 ≤ z t :=
  radius_scalar h.hm (h.pos t) (h.one.symm.le.trans
    (mono h.hm h.pos h.anti ht.1.le (mem_Ici.mpr zero_le_one) ht.2))

lemma contact : a*exterior z 1 ≤ 1-a*(99999/100000) := by
  obtain ⟨hi,_,he⟩ := h.split zero_lt_one
  have hl := setIntegral_mono_on
    ((K_Ioc_int zero_lt_one le_rfl zero_le_one).mul_const (99999/100000:ℝ))
    hi measurableSet_Ioc (fun s hs => mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (h.lower hs) 3))
      (K_nonneg072 zero_lt_one hs.1.le))
  rw [integral_mul_const,K_ball_set zero_lt_one le_rfl zero_le_one,
    ballK_zero,ballK_diag] at hl
  linarith only [h.one,he,mul_le_mul_of_nonneg_left hl h.ha.le]

lemma cap (ht : 0 < t) {u : ℝ} (hu : ∀ s ∈ Ioc (0:ℝ) 1, z s^3 ≤ u) :
    V m z t ≤ a*(ballK t 1*u+exterior z t) := by
  obtain ⟨hi,_,he⟩ := h.split ht
  have hl := setIntegral_mono_on hi ((K_Ioc_int ht le_rfl zero_le_one).mul_const u)
    measurableSet_Ioc (fun s hs => mul_le_mul_of_nonneg_left (hu s hs) (K_nonneg072 ht hs.1.le))
  rw [integral_mul_const,K_ball_set ht le_rfl zero_le_one,ballK_zero,sub_zero] at hl
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hl _) h.ha.le

lemma peak : V m z 0 ≤ 3*a*z 0^3+1 := by
  have hc : Continuous (V m z) := h.ct.add (h.ct.rpow_const (fun t => Or.inl (h.pos t).ne'))
  apply le_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t (ht : 0 < t) (ht' : t < 1)
  have he : exterior z t ≤ exterior z 1 :=
    setIntegral_mono_on (h.split ht).2.1 (h.split zero_lt_one).2.1 measurableSet_Ioi
      (fun s hs => mul_le_mul_of_nonneg_right (interior_K ht ht'.le hs)
        (pow_nonneg (h.pos s).le _))
  have hb : ballK t 1 ≤ 3 := by
    rw [ballK_log ht zero_le_one,abs_of_pos (sub_pos.mpr ht')]
    have hm := sub_pos.mpr ht'
    have hn : 0 ≤ (1^2-t^2)/(2*t) := div_nonneg (by nlinarith) (by positivity)
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (1+t)/(1-t) by positivity)) hn) 1)
    field_simp
    nlinarith [sq_nonneg (1-t)]
  have hl := h.cap ht (u:=z 0^3) (fun s hs =>
    pow_le_pow_left₀ (h.pos s).le (h.anti (mem_Ici.mpr le_rfl) hs.1.le hs.1.le) _)
  have ha := h.ha.le
  linarith only [hl,h.contact,mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (pow_nonneg (h.pos 0).le 3)) ha,ha]

lemma upper (t : ℝ) (ht : 0 ≤ t) : z t^3 ≤ 100001/100000 := by
  apply le_trans (pow_le_pow_left₀ (h.pos t).le (h.anti (mem_Ici.mpr le_rfl) ht ht) 3)
  by_cases hz : z 0 ≤ 1
  · exact (pow_le_pow_left₀ (h.pos 0).le hz 3).trans (by norm_num)
  have hx := h.pos 0
  have hp := h.peak
  unfold V at hp
  have hm : z 0^m ≤ 3*z 0^3 := by
    linarith only [hp,hz,mul_le_mul_of_nonneg_right h.bd (pow_nonneg hx.le 3),
      pow_nonneg hx.le 3]
  have hn : 1/1000000 ≤ (z 0)⁻¹^(m-3) := by
    rw [inv_rpow hx.le,le_inv_comm₀ (by norm_num) (by positivity),rpow_sub hx,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast,div_le_iff₀ (by positivity)]
    norm_num
    linarith only [hm,pow_nonneg hx.le 3]
  have hh := radius_pow (by linarith [h.hm]) (inv_pos.mpr hx) hn
  rw [le_inv_comm₀ (by norm_num) hx] at hh
  exact (pow_le_pow_left₀ hx.le hh 3).trans (by norm_num)

lemma cross :
    IntegrableOn (fun t => t^2*exterior z t) (Ioc (0:ℝ) 1) ∧
    IntegrableOn (fun s => pressureG s*z s^3) (Ioi (1:ℝ)) ∧
    (∫ t in Ioc (0:ℝ) 1, t^2*exterior z t) =
      ∫ s in Ioi (1:ℝ), pressureG s*z s^3 := by
  have hm := h.ct.measurable
  let F := fun t s : ℝ => t^2*(Scout072.K t s*z s^3)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (1:ℝ)))) := by
    apply (pressureT_int.mul_prod (h.split zero_lt_one).2.1).mono'
    · apply Measurable.aestronglyMeasurable
      unfold F Function.uncurry Scout072.K
      fun_prop
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    obtain ⟨ht,hs⟩ := hp
    have hh := pow_nonneg (h.pos p.2).le 3
    have hk := K_nonneg072 ht.1 (zero_le_one.trans hs.le)
    dsimp only [Function.uncurry,F]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hk hh))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (interior_K ht.1 ht.2 hs) hh) (sq_nonneg _)
  have hl (t : ℝ) : (∫ s in Ioi (1:ℝ), F t s) = t^2*exterior z t := integral_const_mul _ _
  have hr : (fun s => ∫ t in Ioc (0:ℝ) 1, F t s) =ᵐ[volume.restrict (Ioi (1:ℝ))]
      (fun s => pressureG s*z s^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact pressureK_inner z hs
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall hl),
    hi.integral_prod_right.congr hr,?_⟩
  exact (integral_congr_ae (Eventually.of_forall hl)).symm.trans
    ((integral_integral_swap hi).trans (integral_congr_ae hr))

def M : ℝ := 8*100001/100000
def Y : ℝ := (99992/100000)*(8*(669/1000)/5)^4/3

lemma inner (ht : t ∈ Ioc (0:ℝ) 1) :
    P m z t ≤ M*a*(100001/100000)*(t^2*(ballK t 1-1))+
      (M*a*(100001/100000)-9*(99999/100000))*t^2 + M*a*(t^2*exterior z t) := by
  have hx := h.pos t
  have hb := h.cap ht.1 (u:=100001/100000) (fun s hs => h.upper s hs.1.le)
  have hn : 0 ≤ V m z t := by unfold V; positivity
  have hd := mul_le_mul_of_nonneg_right (h.upper t ht.1.le) hn
  have hl : 99999/100000 ≤ z t^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (h.lower ht) 4)
  unfold V at hb hd
  rw [P,show z t^(m+3) = z t^m*z t^3 by simpa using rpow_add_natCast hx.ne' m 3]
  unfold M
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg t),
    mul_le_mul_of_nonneg_left hd (sq_nonneg t),mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

lemma outside (ht : 1 < t) :
    P m z t+M*a*(pressureG t*z t^3) ≤
      M*a*(9/50)*(Scout072.K 1 t*z t^3)+Y*t^(-6:ℝ) := by
  have hp := zero_lt_one.trans ht
  have hv := (mono h.hm h.pos h.anti (mem_Ici.mpr zero_le_one) hp.le ht.le).trans h.one.le
  have ho := outer h.hm (h.pos t) hv
  have hz := pow_nonneg (h.pos t).le 3
  have hg := mul_nonneg (pGap_nonneg ht) (mul_nonneg h.ha.le hz)
  unfold pGap at hg
  unfold M Y
  linarith only [ho,hg,hz,mul_le_mul_of_nonneg_right h.bd hz,
    young_pressure_point (669/1000) (z t) hp]

lemma impossible : False := by
  obtain ⟨hc,he,hj⟩ := h.cross
  have hi := h.ip.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have ho := h.ip.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))
  have hp := h.mp
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ho] at hp
  have i₁ := pressure_kernel_int.const_mul (M*a*(100001/100000))
  have i₂ := pressureT_int.const_mul (M*a*(100001/100000)-9*(99999/100000))
  have i₃ := hc.const_mul (M*a)
  have hb := setIntegral_mono_on hi ((i₁.add i₂).add i₃) measurableSet_Ioc
    (fun t ht => h.inner ht)
  rw [integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂,integral_const_mul,integral_const_mul,
    integral_const_mul,pressure_kernel_mass,square_mass zero_le_one,hj] at hb
  have j₁ := he.const_mul (M*a)
  have j₂ := (h.split zero_lt_one).2.1.const_mul (M*a*(9/50))
  have j₃ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1)
    zero_lt_one).const_mul Y
  have hd := setIntegral_mono_on (ho.add j₁) (j₂.add j₃) measurableSet_Ioi
    (fun t ht => h.outside ht)
  rw [integral_add' ho j₁,integral_add' j₂ j₃,integral_const_mul,integral_const_mul,
    integral_const_mul,tail_neg6] at hd
  have hl := h.contact
  unfold exterior at hl
  unfold M Y at *
  linarith only [hp,hb,hd,hl,h.bd]

end Data
end Radius

theorem radius {m : ℝ} {z : ℝ → ℝ} (hm : 10^50 ≤ m) (hz : Ray m z) :
    1 ≤ V m z 1 := by
  by_contra! hh
  obtain ⟨a,w,h⟩ := Radius.reduce hm hz hh
  exact h.impossible

-- A small secant in the common core makes the global square integral affordable.
lemma log_sqrt_bound {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (half_pos hs)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma mul_power_lower {m x : ℝ} (hm : 21 ≤ m) (hx : 0 ≤ x) (hc : 1 ≤ x + x^m) :
    0 < x ∧ Real.log m / 4 ≤ m * x^(m-3) := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 < m := by linarith only [hm]
  have hl := log_pos hm1
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with e|e
    · rw [← e, Real.zero_rpow hm0.ne'] at hc
      norm_num at hc
    · exact e
  refine ⟨hx0,?_⟩
  by_cases hx1 : 1 ≤ x
  · have h1 := Real.one_le_rpow hx1 (by linarith only [hm] : 0 ≤ m-3)
    nlinarith only [Real.log_le_sub_one_of_pos hm0, h1, hm0]
  have hx1' := le_of_not_ge hx1
  have hxm := Real.rpow_le_rpow_of_exponent_ge hx0 hx1' (by linarith only [hm] : 1 ≤ m)
  rw [Real.rpow_one] at hxm
  have half : 1/2 ≤ x := by linarith only [hc,hxm]
  refine le_trans (b:=m*x^m) ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx0 hx1' (by linarith)) hm0.le)
  by_contra! ht
  have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at hr
  have hlog : -Real.log x ≤ 2*(1-x) := by
    apply hr.trans
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hx0]
    nlinarith only [half,hx1']
  have hls : Real.log (√m) ≤ Real.log (m*x^m) := by
    rw [Real.log_sqrt hm0.le,Real.log_mul hm0.ne' (Real.rpow_pos_of_pos hx0 _).ne',
      Real.log_rpow hx0]
    linarith only [mul_le_mul_of_nonneg_left hlog hm0.le,
      mul_le_mul_of_nonneg_left hc hm0.le,ht]
  have hs : √m ≤ m*x^m := (Real.log_le_log_iff (by positivity) (by positivity)).mp hls
  linarith only [hs,log_sqrt_bound hm0,ht,hl]

lemma power_secant {m x y : ℝ} (hm : 21 ≤ m) (hx : 0 < x) (hy : x ≤ y) :
    m*x^(m-3)*(y^3-x^3) ≤ 3*(y^m-x^m) := by
  have hy0 : 0 < y := hx.trans_le hy
  have hc := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y^3/x^3-1 by linarith only [show (0:ℝ) ≤ y^3/x^3 by positivity])
    (show (1:ℝ) ≤ m/3 by linarith only [hm])
  rw [add_sub_cancel, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hy0.le, ← Real.rpow_natCast_mul hx.le,
    show (↑(3:ℕ):ℝ)*(m/3) = m by push_cast;ring] at hc
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hx m)).mp hc
  rw [Real.rpow_sub hx,Real.rpow_ofNat]
  field_simp at hh ⊢
  linarith only [hh]

lemma secant_ordered {m x y : ℝ} (hm : 21 ≤ m) (hx : 0 ≤ x) (hc : 1 ≤ x + x^m)
    (hxy : x ≤ y) :
    |y^3-x^3| ≤ (12 / Real.log m)*|y + y^m - (x+x^m)| := by
  obtain ⟨hx0, h⟩ := mul_power_lower hm hx hc
  have hl := log_pos (show 1 < m by linarith only [hm])
  have hd : 0 ≤ y^3-x^3 := sub_nonneg.mpr (by gcongr)
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hd' : 0 ≤ y+y^m-(x+x^m) := sub_nonneg.mpr (by gcongr)
  rw [abs_of_nonneg hd,abs_of_nonneg hd',div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [hxy,mul_le_mul_of_nonneg_right h hd,power_secant hm hx0 hxy]

theorem core_secant {m x y : ℝ} (hm : 21 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ x + x^m) (hd : 1 ≤ y + y^m) :
    |y^3-x^3| ≤ (12 / Real.log m)*|y + y^m - (x+x^m)| := by
  rcases le_total x y with h|h
  · exact secant_ordered hm hx hc h
  rw [abs_sub_comm, abs_sub_comm (y+y^m)]
  exact secant_ordered hm hy hd h

def c (m x y : ℝ) := 23/40*((x^3-y^3)/(x+x^m-(y+y^m)))

lemma c_mono {m x y : ℝ} (hm : 0 ≤ m) (_hx : 0 < x) (hy : 0 < y) (h : y < x) :
    y+y^m < x+x^m := add_lt_add_of_lt_of_le h (rpow_le_rpow hy.le h.le hm)

lemma c_bound {m x y : ℝ} (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ c m x y ∧ c m x y ≤ 23/40*(x^2+x*y+y^2) := by
  have H (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (h : s < r) :
      0 ≤ c m r s ∧ c m r s ≤ 23/40*(r^2+r*s+s^2) := by
    have hp := sub_pos.mpr (c_mono hm hr hs h)
    have hn : 0 ≤ r^3-s^3 := sub_nonneg.mpr (by gcongr)
    unfold c
    refine ⟨by positivity,mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr ?_) (by norm_num)⟩
    rw [show r^3-s^3 = (r^2+r*s+s^2)*(r-s) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [rpow_le_rpow hs.le h.le hm]) (by positivity)
  rcases lt_trichotomy y x with h|h|h
  · exact H x y hx hy h
  · subst y
    simp only [c,sub_self,zero_div,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  · rw [show c m x y = c m y x by
          unfold c
          rw [← neg_div_neg_eq (x^3-y^3),neg_sub,neg_sub],
        show x^2+x*y+y^2 = y^2+y*x+x^2 by ring]
    exact H y x hy hx h

lemma c_eq {m x y : ℝ} (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    c m x y*(x+x^m-(y+y^m)) = 23/40*(x^3-y^3) := by
  by_cases h : x = y
  · simp [h]
  have hn : x+x^m-(y+y^m) ≠ 0 := sub_ne_zero.mpr (by
    rcases lt_or_gt_of_ne h with e|e
    · exact (c_mono hm hy hx e).ne
    · exact (c_mono hm hx hy e).ne')
  rw [c,mul_assoc,div_mul_cancel₀ _ hn]

lemma c_sq {m x y : ℝ} (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    c m x y^2 ≤ (9/2*(23/40)^2)*(x^4+y^4) := by
  have h := c_bound hm hx hy
  have e : c m x y ≤ 23/40*(3/2*(x^2+y^2)) := by linarith only [h.2,sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ h.1 e 2,sq_nonneg (x^2-y^2)]

lemma c_small {m x y : ℝ} (hm : 21 ≤ m) (hl : 10^9 ≤ log m)
    (hx : 0 < x) (hy : 0 < y) (hc : 1 ≤ x+x^m) (hd : 1 ≤ y+y^m) :
    c m x y ≤ 1/10^8 := by
  have h := core_secant hm hy.le hx.le hd hc
  have hk : 12/log m ≤ 12/10^9 := by gcongr
  apply le_trans (le_abs_self _)
  rw [c,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<23/40),abs_div]
  by_cases h0 : x+x^m-(y+y^m) = 0
  · rw [h0]; norm_num
  have hh := (div_le_iff₀ (abs_pos.mpr h0)).mpr h
  linarith only [hh,hk]

lemma outer4 {m : ℝ} {z : ℝ → ℝ} (hm : 10^50 ≤ m) (hz : Ray m z) (hc : 1 ≤ V m z 1) :
    (∫ t in Ioi (1:ℝ), t^2*z t^4) ≤ 273/1000 := by
  have hi : IntegrableOn (fun t => t^2*z t^4) (Ioi 0) := hz.i4
  have hj := hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hu := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hk := hz.bound
  change (∫ t in Ioi (0:ℝ), t^2*z t^4) ≤ _ at hk
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ ht he => not_lt.mpr ht.2 he
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hd measurableSet_Ioi hj hu] at hk
  have he : (∫ t in Ioc (0:ℝ) 1, t^2*(999999/1000000:ℝ)^4) ≤
      ∫ t in Ioc (0:ℝ) 1, t^2*z t^4 := by
    apply setIntegral_mono_on _ hj measurableSet_Ioc
    · intro x hx
      have hl := (radius_lower hm hz hc).trans (hz.anti hx.1.le (zero_le_one : (0:ℝ) ≤ 1) hx.2)
      gcongr
    · exact (show Continuous (fun t : ℝ => t^2*(999999/1000000:ℝ)^4) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_mul_const,← intervalIntegral.integral_of_le zero_le_one, integral_pow] at he
  norm_num at he
  linarith only [hk,he]

lemma massB {b : ℝ → ℝ} (hb : Measurable b) (hn : ∀ t, 0 ≤ b t)
    (hc : ∀ t, 0 < t → t < 1 → b t ≤ 1/10^8)
    (hi : Integrable (fun t => t^2*b t^2) μ) (ht : B b ≤ 813/1000) :
    Coef b := by
  have hu : Integrable (fun t => (1+t^2)⁻¹) μ := integrable_inv_one_add_sq.restrict
  have hh : ∀ᵐ t ∂μ, b t ≤ t^2*b t^2 + (1+t^2)⁻¹*(1/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    have hd : 0 < 1+t^2 := by positivity
    rw [← sub_le_iff_le_add',← div_eq_inv_mul,le_div_iff₀ hd]
    by_cases h : t < 1
    · have he : b t - t^2*b t^2 ≤ 1/10^8 := (sub_le_self _ (by positivity)).trans (hc t hp h)
      apply (mul_le_mul_of_nonneg_right he hd.le).trans
      nlinarith only [hp,h]
    · have hl : 1 ≤ t^2 := one_le_pow₀ (le_of_not_gt h)
      have hq : (b t-t^2*b t^2)*(2*t^2) ≤ 1/2 := by nlinarith only [sq_nonneg (2*t^2*b t-1)]
      rcases le_total (b t-t^2*b t^2) 0 with hx|hx
      · exact (mul_nonpos_of_nonpos_of_nonneg hx hd.le).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_left (by linarith only [hl] : 1+t^2 ≤ 2*t^2) hx).trans hq
  have hd := hi.add (hu.mul_const (1/2))
  have ih : Integrable b μ := hd.mono' hb.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),Pi.add_apply] using hh)
  refine ⟨hb,hn,hc,ih,(integral_mono_ae ih hd hh).trans ?_,hi,ht⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (hu.mul_const _),integral_mul_const]
  unfold B at ht
  unfold μ at ht ⊢
  rw [integral_Ioi_inv_one_add_sq,arctan_zero]
  linarith only [ht,pi_lt_four]

lemma combineB {m : ℝ} {z w : ℝ → ℝ} (hm : 10^50 ≤ m)
    (hl : 10^9 ≤ log m) (hz : Ray m z) (hw : Ray m w) (hc : 1 ≤ V m z 1) (hd : 1 ≤ V m w 1) :
    Coef (fun t => c m (z t) (w t)) := by
  let b := fun t => c m (z t) (w t)
  have hm0 : 0 ≤ m := by linarith only [hm]
  have zm := hz.ct.measurable
  have wm := hw.ct.measurable
  have hb : Measurable b := by unfold b c; fun_prop
  have hn (t) : 0 ≤ b t := (c_bound hm0 (hz.pos t) (hw.pos t)).1
  have hs (t) (ht : 0 < t) (hu : t < 1) : b t ≤ 1/10^8 := by
    have j {f : ℝ → ℝ} (hf : Ray m f) : V m f 1 ≤ f t+f t^m := by
      have e := hf.anti ht.le (zero_le_one : (0:ℝ) ≤ 1) hu.le
      exact add_le_add e (Real.rpow_le_rpow (hf.pos 1).le e hm0)
    exact c_small (by linarith only [hm]) hl (hz.pos t) (hw.pos t)
      (hc.trans (j hz)) (hd.trans (j hw))
  let g := fun t => t^2*b t^2
  let F := fun t => 9/2*(23/40:ℝ)^2*(t^2*z t^4 + t^2*w t^4)
  have hle t : g t ≤ F t := by
    unfold F g b
    exact (mul_le_mul_of_nonneg_left (c_sq hm0 (hz.pos t) (hw.pos t))
      (sq_nonneg t)).trans_eq (by ring)
  have hF : Integrable F μ := (hz.i4.add hw.i4).const_mul _
  have hi : Integrable g μ := hF.mono' (by unfold g; fun_prop) (by
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g;positivity : 0 ≤ g t)]
    exact hle t)
  refine massB hb hn hs hi ?_
  change (∫ t in Ioi (0:ℝ), g t) ≤ 813/1000
  have hj : IntegrableOn g (Ioi 0) := hi
  have hi₁ := hj.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hi₂ := hj.mono_set (Ioi_subset_Ioi zero_le_one)
  have h₁ : (∫ t in Ioc (0:ℝ) 1, g t) ≤ 1/10^8 := by
    have ha : IntegrableOn (fun _ => (1:ℝ)/10^8) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by simp)
    have hh : (∫ t in Ioc (0:ℝ) 1, g t) ≤ ∫ _ in Ioc (0:ℝ) 1, (1:ℝ)/10^8 := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (hi₁.mono_set Ioo_subset_Ioc_self)
        (ha.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo ?_
      intro x hx
      apply le_trans (b:=1^2*((1:ℝ)/10^8)^2) _ (by norm_num)
      unfold g
      exact mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2.le _) (pow_le_pow_left₀ (hn x)
        (hs x hx.1 hx.2) _) (sq_nonneg _) (sq_nonneg _)
    simpa only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,
      smul_eq_mul,one_mul] using hh
  have h₂ : (∫ t in Ioi (1:ℝ), g t) ≤ 9/2*(23/40:ℝ)^2*(273/1000+273/1000) := by
    have hiF : IntegrableOn F (Ioi 0) := hF
    apply (setIntegral_mono_on hi₂ (hiF.mono_set (Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi (fun t _ => hle t)).trans
    unfold F
    rw [integral_const_mul,integral_add (hz.i4.mono_measure (Measure.restrict_mono
      (Ioi_subset_Ioi zero_le_one) le_rfl)) (hw.i4.mono_measure (Measure.restrict_mono
        (Ioi_subset_Ioi zero_le_one) le_rfl))]
    exact mul_le_mul_of_nonneg_left (add_le_add (outer4 hm hz hc) (outer4 hm hw hd)) (by positivity)
  have dis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ ht he => not_lt.mpr ht.2 he
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union dis measurableSet_Ioi hi₁ hi₂]
  linarith only [h₁,h₂]

def en (m : ℝ) (z : ℝ → ℝ) (t : ℝ) := t^2*z t^4+t^2*z t^(m+3)

lemma energy_dom {m : ℝ} {z w : ℝ → ℝ} (hm : 0 ≤ m) (hz : Ray m z) (hw : Ray m w)
    (t : ℝ) :
    c m (z t) (w t) * (t*(V m z t - V m w t))^2 ≤
    23/40*(en m z t + en m w t) := by
  have h (f : ℝ → ℝ) (hf : Ray m f) :
      en m f t = t^2*(f t^3 * V m f t) := by
    rw [en,V,Real.rpow_add (hf.pos t),Real.rpow_ofNat]; ring
  have hv (f : ℝ → ℝ) (hf : Ray m f) : 0 ≤ V m f t := by
    exact add_nonneg (hf.pos t).le (Real.rpow_nonneg (hf.pos t).le _)
  have he : c m (z t) (w t)*(V m z t-V m w t)=23/40*((z t)^3-(w t)^3) :=
    c_eq hm (hz.pos t) (hw.pos t)
  rw [h z hz,h w hw,mul_pow,sq (V m z t - V m w t),mul_left_comm (c m _ _),← mul_assoc (c m _ _),he]
  linarith only [mul_nonneg (sq_nonneg t) (mul_nonneg (pow_nonneg (hz.pos t).le 3) (hv w hw)),
    mul_nonneg (sq_nonneg t) (mul_nonneg (pow_nonneg (hw.pos t).le 3) (hv z hz))]

theorem waves {m : ℝ} {z w : ℝ → ℝ} (hm : 10^50 ≤ m) (hl : 10^9 ≤ log m)
    (hz : Ray m z) (hw : Ray m w) (hc : 1 ≤ V m z 1) (hd : 1 ≤ V m w 1)
    (hp : ∃ t, 0 < t ∧ w t < z t) (hn : ∃ t, 0 < t ∧ z t < w t) :
    ∃ b D, Coef b ∧ Wave b D := by
  let b := fun t => c m (z t) (w t)
  let D := fun t => t*(V m z t - V m w t)
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hb : Coef b := combineB hm hl hz hw hc hd
  have zm := hz.ct.measurable
  have wm := hw.ct.measurable
  have dm : Measurable D := by unfold D V; fun_prop
  have bm := hb.meas
  have hi : Integrable (fun t => b t*D t^2) μ := by
    have h (f) (hf : Ray m f) : Integrable (en m f) μ := hf.i4.add hf.iq
    apply (((h z hz).add (h w hw)).const_mul (23/40:ℝ)).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb.nn t) (sq_nonneg _))]
    exact energy_dom hm0 hz hw t
  have hj : Integrable (fun t => b t*D t) μ := by
    apply (hb.int.add hi).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb.nn _), Pi.add_apply]
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (|D t|-1/2),sq_abs (D t)]) (hb.nn t)
  have row (t : ℝ) (ht : 0 < t) :
      Integrable (fun s => L t s*(b s*D s)) μ ∧ D t = ∫ s, L t s*(b s*D s) ∂μ := by
    have f : (fun s => L t s*(b s*D s)) =
        (fun s => t*(23/40)*(K t s*z s^3-K t s*w s^3)) := by
      funext s
      have e : b s*(V m z s - V m w s) = 23/40*(z s^3-w s^3) :=
        c_eq hm0 (hz.pos s) (hw.pos s)
      unfold D K
      rw [mul_left_comm (b s) s,e]
      field_simp
    rw [f]
    refine ⟨((hz.row t ht).sub (hw.row t ht)).const_mul _,?_⟩
    rw [integral_const_mul,integral_sub (hz.row t ht) (hw.row t ht)]
    unfold D
    rw [hz.eq t ht,hw.eq t ht]
    ring
  refine ⟨b,D,hb,dm,hj,hi,fun t ht => (row t ht).1,fun t ht => (row t ht).2,?_,?_⟩
  · obtain ⟨t,ht,he⟩ := hp
    exact ⟨t,ht,mul_pos ht (sub_pos.mpr (c_mono hm0 (hz.pos t) (hw.pos t) he))⟩
  · obtain ⟨t,ht,he⟩ := hn
    exact ⟨t,ht,mul_neg_of_pos_of_neg ht (sub_neg.mpr (c_mono hm0 (hw.pos t) (hz.pos t) he))⟩

-- Restore the capped trial to the finite exponent constraint, then pass to rays.
theorem hump {q : ℝ} {u : Scout072.X → ℝ} (hq : 10^8 ≤ q)
    (h : TfcTf000.IsGroundState (Scout072.cfg q) u) :
    Scout072.A u ≤ Scout072.shellFactor (23/40*Real.pi) * (6061/10000) := by
  let w := Scout072.humpTrial Scout072.humpR
  let S := Scout072.shellFactor Scout072.humpR
  let C := TfcTf000.localEnergy (Scout072.cfg q) w
  have hs : 0 < S := Scout072.shellFactor_pos Scout072.humpR_pos
  have hq' : 0 < q := by linarith
  have hA : TfcTf000.massL2 w = S*(8/15) := Scout072.humpTrial_mass Scout072.humpR_pos
  have hD : TfcTf000.interaction (Scout072.cfg q) w = S*(3/5) := by
    change Scout072.D w = _
    rw [Scout072.humpTrial_energy Scout072.humpR_pos,Scout072.humpR_ratio]
  have hw := Scout072.humpTrial_feasible
  have hp := HardCap.capped_power (w:=w) hw.1 hw.2.1 (by linarith : 2 ≤ q)
  have hc : 0 < C := by
    change 0 < TfcTf000.massL2 w/2 + TfcTf000.localLq q w/q
    rw [hA]
    exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (TfcTf000.localLq_nonneg _ _) hq'.le)
  have hc' : C ≤ S*(266669/1000000) := by
    change TfcTf000.massL2 w/2 + TfcTf000.localLq q w/q ≤ _
    rw [hA]
    linarith only [div_le_div₀ (by rw [hA]; positivity) hp.2 (by norm_num) hq,hA,hs]
  have he := TfcTf000.ground_le_restored_energy h w ⟨hw.1,hp.1⟩ hw.2.2.1 hc (by rw [hD]; positivity)
  rw [h.isPohozaevCompetitor.energy_eq_local h.isAdmissible,hD] at he
  change 1/(3+1)*(Scout072.A u/2 + TfcTf000.localLq q u/q) ≤
    1/(3+1)*C*(2*(3/2)*3*C/((3+1)*(S*(3/5))))^((3:ℝ)/1) at he
  rw [div_one,Real.rpow_ofNat] at he
  have hr : 2*(3/2)*3*C/((3+1)*(S*(3/5))) ≤ 100001/100000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hc',hs])
  have ht := he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num))
    (pow_le_pow_left₀ (by positivity) hr 3) (by positivity) (by positivity))
  rw [show Scout072.shellFactor (23/40*Real.pi) = S*(23/24)^3 by
    unfold S Scout072.shellFactor Scout072.humpR; ring]
  linarith only [ht,div_nonneg (TfcTf000.localLq_nonneg q u) hq'.le,hs]
open Scout072 TfcTf000 HardCap

def r₀ : ℝ := 23/40*π
lemma r₀pos : 0 < r₀ := by unfold r₀; positivity
def rootZ (u : X → ℝ) (t : ℝ) := √(u ((r₀*t) • pole))

lemma root_sq {q : ℝ} {u : X → ℝ} (h : FProfile q u) (x : X) :
    rootZ u (‖x‖/r₀)^2 = u x := by
  rw [rootZ, mul_div_cancel₀ _ r₀pos.ne', Real.sq_sqrt (h.pos _).le]
  apply centered_radial h.center h.cont
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),pole_norm,mul_one]

lemma root_order {q : ℝ} {u w : X → ℝ} (hu : FProfile q u) (hw : FProfile q w) (hne : u ≠ w) :
    ∃ t, 0 < t ∧ rootZ w t < rootZ u t := by
  by_contra! h
  have H : ∀ᵐ x ∂(volume : Measure X), |u x|^2 ≤ |w x|^2 := by
    filter_upwards [(volume : Measure X).ae_ne 0] with x hx
    have e := h (‖x‖/r₀) (div_pos (norm_pos_iff.mpr hx) r₀pos)
    have hh := pow_le_pow_left₀ (show 0 ≤ rootZ u (‖x‖/r₀) from Real.sqrt_nonneg _) e 2
    rw [root_sq hu,root_sq hw] at hh
    rw [abs_of_pos (hu.pos x),abs_of_pos (hw.pos x)]
    exact pow_le_pow_left₀ (hu.pos x).le hh 2
  have iw : Integrable (fun x => |w x|^2) volume := hw.ground.isSolution.1.massL2_integrable
  have iu : Integrable (fun x => |u x|^2) volume := hu.ground.isSolution.1.massL2_integrable
  have he : ∫ x, (|w x|^2 - |u x|^2) = 0 := by
    rw [integral_sub iw iu]
    exact sub_eq_zero.mpr (hw.ground.common_massL2 hu.ground)
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (f:=fun x => |w x|^2 - |u x|^2)
    (H.mono fun x hx => sub_nonneg.mpr hx) (iw.sub iu)).mp he
  apply hne
  apply (Continuous.ae_eq_iff_eq volume hu.cont hw.cont).mp
  filter_upwards [hh] with x hx
  change |w x|^2 - |u x|^2 = 0 at hx
  rw [sq_abs,sq_abs] at hx
  nlinarith only [hx,hu.pos x,hw.pos x]

lemma root_rows {q : ℝ} {u : X → ℝ} (hu : FProfile q u) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => N73.K t s*rootZ u s^3) μ ∧
    V (2*q-3) (rootZ u) t = 23/40 * ∫ s, N73.K t s*rootZ u s^3 ∂μ := by
  let g := fun r : ℝ => (√(u (r • pole)))^3
  have hi : Continuous g := by have := hu.cont; unfold g; fun_prop
  let x := (r₀*t) • pole
  have he : (fun y => k (x-y) * |u y|^((3:ℝ)/2)) =ᵐ[volume]
      fun y => k (x-y) * g ‖y‖ := by
    filter_upwards with y
    have h := centered_radial hu.center hu.cont (‖y‖ • pole) y
      (by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),pole_norm,mul_one])
    dsimp only [g]
    rw [h,abs_of_pos (hu.pos _),Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (hu.pos y).le]
    norm_num
  obtain ⟨ha,hb⟩ := normalized_polar hi.measurable r₀pos ht ((hu.pot_int x).congr he)
  refine ⟨ha,?_⟩
  have h : pot u x = r₀/π * ∫ s, N73.K t s*rootZ u s^3 ∂μ :=
    (integral_congr_ae he).trans hb
  rw [hu.law x,show r₀/π = 23/40 by unfold r₀;field_simp] at h
  exact h

lemma root_anti {q : ℝ} {u : X → ℝ} (hu : FProfile q u) (hq : 10^8 ≤ q) :
    AntitoneOn (rootZ u) (Ici 0) := by
  obtain ⟨w⟩ := hu.witness
  have h := P2Mass.ground_potential_strictAntiOn_general hu.ground w pole_norm
  intro a ha b hb hab
  have hp := h.antitoneOn (show r₀*a ∈ Ici 0 from mul_nonneg r₀pos.le ha)
    (show r₀*b ∈ Ici 0 from mul_nonneg r₀pos.le hb) (mul_le_mul_of_nonneg_left hab r₀pos.le)
  change pot u ((r₀*b) • pole) ≤ pot u ((r₀*a) • pole) at hp
  rw [hu.law,hu.law] at hp
  change V (2*q-3) (rootZ u) b ≤ V (2*q-3) (rootZ u) a at hp
  by_contra! H
  have hr := Real.rpow_le_rpow (show 0 ≤ rootZ u a from Real.sqrt_nonneg _) H.le
    (show 0 ≤ 2*q-3 by linarith only [hq])
  exact hp.not_gt (add_lt_add_of_lt_of_le H hr)

lemma root_ray {q : ℝ} {u : X → ℝ} (hq : 10^8 ≤ q) (h : FProfile q u) :
    Ray (2*q-3) (rootZ u) := by
  have hq0 : 0 < q := by linarith only [hq]
  have ha := h.ground.isSolution.1
  have hsq := scale_radial_int r₀pos (f:=fun x => |u x|^2) (F:=fun t => rootZ u t^4)
    ha.massL2_integrable (fun x => by
      rw [sq_abs,show (4:ℕ) = 2*2 by decide,pow_mul]
      have hi := root_sq h (r₀ • x)
      rw [norm_smul,Real.norm_of_nonneg r₀pos.le,mul_div_cancel_left₀ _ r₀pos.ne'] at hi
      rw [hi])
  have hbig := scale_radial_int r₀pos (f:=fun x => |u x|^q)
    (F:=fun t => rootZ u t^(2*q-3+3)) (ha.localLq_integrable hq0)
    (fun x => by
      have hi := root_sq h (r₀ • x)
      rw [norm_smul,Real.norm_of_nonneg r₀pos.le,mul_div_cancel_left₀ _ r₀pos.ne'] at hi
      rw [sub_add_cancel,Real.rpow_mul (show 0 ≤ rootZ u ‖x‖ from Real.sqrt_nonneg _),Real.rpow_two,
        abs_of_pos (h.pos _),hi])
  have hs := shellFactor_pos r₀pos
  have hp : 0 < A u := ha.massL2_pos h.ground.isSolution.2.2.1
  have hs₁ : A u = shellFactor r₀ * (∫ t, t^2 * rootZ u t^4 ∂μ) := hsq.2
  have hj : A u ≤ 8*localLq q u := by
    have hr := h.ground.isPohozaevCompetitor.cost_balance
    rw [h.ground.isSolution.nehari h.ground.isAdmissible] at hr
    change 3*(A u/2+localLq q u/q)=(3+1)*(A u+localLq q u)/(2*(3/2)) at hr
    linarith only [hr,div_nonneg (localLq_nonneg q u) hq0.le]
  refine ⟨?_,fun t => Real.sqrt_pos.mpr (h.pos _),root_anti h hq,
    fun t ht => (root_rows h ht).1,fun t ht => (root_rows h ht).2,
    hsq.1,hbig.1,?_,?_,?_⟩
  · have := h.cont
    unfold rootZ
    fun_prop
  · apply le_of_mul_le_mul_left _ hs
    rw [← hs₁,mul_left_comm,← hbig.2]
    exact hj
  · apply pos_of_mul_pos_right _ hs.le
    rwa [← hs₁]
  · apply le_of_mul_le_mul_left _ hs
    rw [← hs₁]
    exact hump hq h.ground

theorem realize {q : ℝ} (hq : 10^8 ≤ q) (hn : ¬ Aim q) :
    ∃ z w, Ray (2*q-3) z ∧ Ray (2*q-3) w ∧
      (∃ t, 0 < t ∧ w t < z t) ∧ (∃ t, 0 < t ∧ z t < w t) := by
  have cen {g : X → ℝ} (hg : frozenGround 3 1 (3/2) q g) :
      ∃ x : X, ∃ u : X → ℝ, (∀ᵐ t ∂volume, u t = g (t+x)) ∧ FProfile q u := by
    have hs := from_frozen (by norm_num : 2 ≤ (3:ℕ)) zero_lt_one (by norm_num)
      (by norm_num : 1+1/((3:ℕ):ℝ) < 3/2) (by norm_num; linarith only [hq]) hg
    obtain ⟨x,u,he,hc,hz,hu,hp,_⟩ := centered_ground hs (by norm_num)
    exact ⟨x,u,he,hu,hc,hp,hz⟩
  by_contra hex
  apply hn
  intro g h hg hh
  obtain ⟨x,u,he,hu⟩ := cen hg
  obtain ⟨y,w,hf,hw⟩ := cen hh
  apply recenter_eq he hf
  by_contra hne
  exact hex ⟨_,_,root_ray hq hu,root_ray hq hw,root_order hu hw hne,root_order hw hu (Ne.symm hne)⟩

lemma reach {q A B : ℝ} (ha : 320 ≤ A) (hb : 3 ≤ B) (hq : 12 ≤ q)
    (hh : (3+exp (24*(A+B*A^2/(1-1589/1600))))/2 ≤ q) : Aim q := by
  have hk : (10:ℝ)^9 ≤ 24*(A+B*A^2/(1-1589/1600)) := by
    have hb' : 3*(320:ℝ)^2 ≤ B*A^2 := by gcongr
    have hd : (0:ℝ) < 1-1589/1600 := by norm_num
    exact le_trans (by norm_num : (10:ℝ)^9 ≤ 24*(320+3*320^2/(1-1589/1600)))
      (mul_le_mul_of_nonneg_left (add_le_add ha (div_le_div_of_nonneg_right hb' hd.le)) (by norm_num))
  have hm : 0 < 2*q-3 := by linarith only [hq]
  have hl : 10^9 ≤ log (2*q-3) := hk.trans (by
    rw [← Real.exp_le_exp, Real.exp_log hm]
    linarith only [hh])
  have hL : (10:ℝ)^50 ≤ 2*q-3 := by
    rw [← Real.log_le_log_iff (by positivity) hm, Real.log_pow]
    push_cast
    linarith only [hl,Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  by_contra hn
  obtain ⟨z,w,hz,hw,hp,hn⟩ := realize (show 10^8 ≤ q by linarith only [hL]) hn
  obtain ⟨b,D,hb,hd⟩ := waves hL hl hz hw (radius hL hz) (radius hL hw) hp hn
  exact spectral hb hd

end N73
end
open N73

theorem Conjectures.Tfc.Tf073 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    let ceilR := fun z : ℝ => ((⌈z⌉ : ℤ) : ℝ);
    let pi : ℝ := Real.pi;
    let cstar : ℝ := 2/(4*pi/3)^((4:ℝ)/3);
    let Dhi : ℝ := (cstar*(13/15:ℝ)^((4:ℝ)/3)*(1/9:ℝ)^((1:ℝ)/30))^(-(3:ℝ));
    let Vhi : ℝ := ((12*pi)^((3:ℝ)/4)*Dhi^((1:ℝ)/4)+(4*pi/5)^((1:ℝ)/4)*Dhi^((3:ℝ)/4))/(2*pi^2);
    let M : ℝ := max 1 Vhi;
    let rhoHi : ℝ := (M^((2:ℝ)/21))^((3:ℝ)/2);
    let P : ℝ := (3*Dhi/(4*pi))^((3:ℝ)/4);
    let C0 : ℝ := 8/pi*(rhoHi/3+(4*P/3)*(2:ℝ)^(-(3:ℝ)/4))+6/pi*(2:ℝ)^((9:ℝ)/4)*P+32/(5*pi)*(2:ℝ)^(-(5:ℝ)/4)*P;
    let S : ℝ := 4*pi*(8*rhoHi/3+4/3*C0^3*(2:ℝ)^(-(3:ℝ)/4));
    let C2 : ℝ := 2/pi^2*S+6/pi*(2:ℝ)^((15:ℝ)/4)*C0^3+32/(11*pi)*(2:ℝ)^(-(11:ℝ)/4)*C0^3;
    let T2 : ℝ := max (25*Vhi) (25/16*C2);
    let Rhi : ℝ := max 4 (Real.sqrt C2);
    let Rlo : ℝ := min (1/16) (((9/8*(8:ℝ)^(-(1:ℝ)/20)-1)/(26/pi*rhoHi+8/pi^2*S))^2);
    let X : ℝ := Rhi/pi;
    let T : ℝ := T2/Rlo^2;
    let K0 : ℝ := 42*rhoHi/pi+3*S/pi^2;
    let Hv : ℝ := 2*K0+4*Vhi;
    let G : ℝ := 8*(3*Vhi^2*Hv)/pi+S/pi^2;
    let H : ℝ := Rhi*G;
    let BD : ℝ := max 2 (M^3);
    let ND : ℝ := 4*pi*(2/3+7*M^3/3+T^3/24);
    let UD : ℝ := 2*BD+ND/(2*pi);
    let BS : ℝ := max 1 (M^3);
    let NS : ℝ := 4*pi*(1/3+7*M^3/3+T^3/24);
    let US : ℝ := 2*BS+NS/(2*pi);
    let GD : ℝ := 4*(6*M^2*H)+8*BD*max 1 (Real.log 4)+ND/pi;
    let GS : ℝ := 4*(3*M^2*H)+NS/pi;
    let Cloc : ℝ := X*(GD+GS*UD);
    let CD : ℝ := 16*UD+2*ND/pi+385*T^3;
    let CS : ℝ := 16*US+2*NS/pi+385*T^3;
    let Cres : ℝ := max (8*Cloc) (2*X*(CD+UD*CS));
    let g9 : ℝ := 7070329/347490000;
    let g7 : ℝ := 36413468338684151886313907598635854997015418528817/16337323515234661100895622342052196051646348406250000;
    let LG : ℝ := 4+8/5*(23/15:ℝ)^3;
    let sigmaL : ℝ := min (1/48) (g7/(2*LG));
    let sigmaU : ℝ := 1781/37500000;
    let dL : ℝ := 12/7-1/(7/12+sigmaL);
    let dU : ℝ := 1/(5/8-sigmaU)-8/5;
    let c : ℝ := 12167/19200;
    let d : ℝ := 1587/2000;
    let Bell : ℝ := c^3*((2/3:ℝ)^6+d*(2/3:ℝ)^8);
    let Nell : ℝ := 4*pi*c^3*((2/3:ℝ)^3/3+d*(2/3:ℝ)^5/5);
    let Tell3 : ℝ := c^3*(1+4*d/9);
    let Uell : ℝ := 2*Bell+Nell/(2*pi);
    let Cell : ℝ := 16*Uell+2*Nell/pi+385*Tell3;
    let deltaStar : ℝ := min (817/58564) (min (c/2) (min ((14149613069/4870492913664)/2) ((2467/3276800)/(2*(1+7*Cell/(4*c))))));
    let M3 : ℝ := T2^3/(3*Rlo^6);
    let KR : ℝ := 16/3+16/39+8/3*Vhi+10*M3+4*X;
    let KT : ℝ := KR+8/3*X;
    let K9 : ℝ := KR+2/3;
    let K7 : ℝ := KR+11/15;
    let estar : ℝ := min (1/10^6) (min (1/(100*KT)) (min (g9/(2*K9)) (min (g7/(4*K7)) (min (dL/(4*(12/7+UD))) (min (dU/(4*(12/7+UD))) ((deltaStar/(4*Cres))^2))))));
    let mstar : ℝ := max (16/estar^2) (4*Real.log M/Real.log (1+estar));
    let m0 : ℝ := max 16000000 (ceilR (3*Real.log M/Real.log (1001/1000)));
    let Qrad : ℝ := ceilR ((m0+3)/2);
    let Qcmp : ℝ := max 12 (max Qrad (ceilR ((mstar+3)/2)));
    let LP : ℝ := 25*(256:ℝ)^5/6;
    let KL : ℝ := (65*LP+25*2)/64;
    let aa : ℝ := 1/65536;
    let dmin : ℝ := 1/16781312;
    let dmax : ℝ := 1/256;
    let EF : ℝ := (dmax^2/(4*aa)+2*dmax*(1+Real.log 2))/aa+(1+Real.log (4/dmin))*dmax^2/(2*aa^2);
    let CF : ℝ := 5/8*(10/3+EF);
    let eta := fun u : ℝ => 3*(3+u)^2*u;
    let omega := fun (u v : ℝ) => 2*eta u+6*((6*u+u^2)+(3+u)^2*(85/12*eta u+2*v));
    let lam := fun (u v : ℝ) => 4/3*KL*eta u+25/24*omega u v;
    let next := fun (u v : ℝ) => (256:ℝ)^2*(u+lam u v+85/12*eta u+3*v);
    let P4 := fun t : ℝ => next (next (next (next t t) t) t) t;
    let budget := fun t : ℝ => P4 t+lam (P4 t) t+CF*eta (P4 t)+3*t;
    let theta : ℝ := min 1 (min (1/(2000*P4 1)) (1/(2*10^7*budget 1)));
    let ech := min 1 (min theta ((theta/(2*Cres))^2));
    let mch := max (16/ech^2) (4*Real.log M/Real.log (1+ech));
    let Qchain := max 12 (ceilR ((mch+3)/2));
    let U : ℝ := 61/12;
    let B0 := max (32*U*(1+M)) (max (2*(1033/12+H*U)) (2*(1436/3+T*U)));
    let A0 := X*B0; let Be := 3*max (M^2) (T^2);
    let Kcore := A0+Be*A0^2/(1-1589/1600);
    let Qcore := max 12 (ceilR ((3+Real.exp (24*Kcore))/2));
    let Qeff := max Qcmp (max Qchain Qcore);
    0 < Qeff ∧ ∀ q : ℝ, Qeff ≤ q → target 3 1 (3/2) q) := by
  classical
  intro target ceilR pi cstar Dhi Vhi M rhoHi P C0 S C2 T2 Rhi Rlo X T K0 Hv G H BD ND UD BS NS US GD GS Cloc CD CS Cres g9 g7 LG sigmaL sigmaU dL dU c d Bell Nell Tell3 Uell Cell deltaStar M3 KR KT K9 K7 estar mstar m0 Qrad Qcmp LP KL aa dmin dmax EF CF eta omega lam next P4 budget theta ech mch Qchain U B0 A0 Be Kcore Qcore Qeff
  have hM : 1 ≤ M := le_max_left _ _
  have hX : 1 ≤ X := (one_le_div Real.pi_pos).mpr
    (Real.pi_lt_four.le.trans (show 4 ≤ Rhi from le_max_left _ _))
  have hB : 320 ≤ B0 := by
    apply le_trans _ (show 32*U*(1+M) ≤ B0 from le_max_left _ _)
    change 320 ≤ 32*(61/12)*(1+M)
    linarith only [hM]
  have hA : 320 ≤ A0 := hB.trans (le_mul_of_one_le_left
    ((by norm_num : (0:ℝ) ≤ 320).trans hB) hX)
  have hbe : 3 ≤ Be := by
    have hm : 1 ≤ M^2 := one_le_pow₀ hM
    change 3 ≤ 3*max (M^2) (T^2)
    linarith only [hm,le_max_left (M^2) (T^2)]
  have hcore : Qcore ≤ Qeff := (le_max_right _ _).trans (le_max_right _ _)
  have h12 : 12 ≤ Qeff := (le_max_left _ _).trans hcore
  refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<12) h12, fun q hq =>
    N73.reach hA hbe (h12.trans hq) ?_⟩
  exact (Int.le_ceil ((3+Real.exp (24*Kcore))/2)).trans
    (le_trans (le_max_right _ _) (hcore.trans hq))
