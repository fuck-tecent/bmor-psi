import Conjectures.TriangleLogSaving.Cx2
import Conjectures.TriangleLogSaving.Cy1

/- CX6. Use the verified CY1 of little-cabbage-bag (7cdf85bfbfd75724d673991363f342673aee4bc5)
and my CX2 (315db804c31ad73400be0c5344d36fe2f6d8ada1). The elementary circle and
sampling estimates below are adapted from my CX1 (47634b104f404e0185d89ef54f26019b37ab540f).
Take one fixed logarithmic step. CY1 supplies a local Lipschitz bound for the
increment, so the small integral from CX2 gives uniform control on a shorter
window. Lift the arc by continuity and sandwich the slope by two secants. -/
open Real Finset MeasureTheory
namespace ConvexRecovery
noncomputable section

private def w (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))

private lemma chord (x y : ℝ) : ‖w x - w y‖ = ‖w (x-y)-1‖ := by
  have h : w x - w y = (w (x-y)-1)*w y := by
    rw [sub_mul,one_mul]
    unfold w
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,sub_add_cancel]
  rw [h,norm_mul,show ‖w y‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one]

private lemma arc (x y : ℝ) (h : |x-y| ≤ π) : |x-y| ≤ 2*‖w x-w y‖ := by
  rw [chord,w,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),Real.abs_sin_eq_sin_abs_of_abs_le_pi
      (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [Real.pi_pos]),
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have a := Real.mul_le_sin (show 0 ≤ |x-y|/2 by positivity) (by linarith)
  have b : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith only [a,mul_le_mul_of_nonneg_right b (show 0 ≤ |x-y|/2 by positivity)]

private lemma near {a b : ℂ} {x y : ℝ} (ha : ‖a‖ = 1) :
    ‖w (y-x)-b/a‖ ≤ ‖a-w x‖ + ‖b-w y‖ := by
  have hm : w (y-x)*w x = w y := by
    unfold w
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,sub_add_cancel]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have he : (w (y-x)-b/a)*a = w (y-x)*(a-w x) + (w y-b) := by
    rw [sub_mul,div_mul_cancel₀ _ hn,mul_sub,hm]
    ring
  have ht := norm_add_le (w (y-x)*(a-w x)) (w y-b)
  rw [← he,norm_mul,ha,mul_one,norm_mul,show ‖w (y-x)‖ = 1 from
    Complex.norm_exp_I_mul_ofReal _,one_mul,norm_sub_rev (w y)] at ht
  exact ht

private lemma norm_error {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    {j m : ℕ} (hj : 1 ≤ j) (hm' : 1 ≤ m) (x y : ℝ) :
    ‖w (y-x) - a (j+1)/a j‖ ≤ ‖a (j*m)-w x‖ + ‖a ((j+1)*m)-w y‖ := by
  have ne : a m ≠ 0 := norm_ne_zero_iff.mp (by rw [ha m hm']; norm_num)
  have he := near (ha (j*m) (Nat.mul_pos hj hm')) (b := a ((j+1)*m)) (x := x) (y := y)
  rw [show a ((j+1)*m)/a (j*m) = a (j+1)/a j by
    rw [hm (j+1) m (by omega) hm',hm j m hj hm',mul_div_mul_right _ _ ne]] at he
  exact he

private lemma sum_dilate {I R : Finset ℕ} (f : ℕ → ℝ) {j : ℕ}
    (hj : 0 < j) (h : ∀ m ∈ I, j*m ∈ R) :
    ∑ m ∈ I, (f (j*m))^2 ≤ ∑ k ∈ R, (f k)^2 := by
  refine sum_le_sum_of_injOn (fun m => j*m) (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hj eq)
    ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro k hk
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
  exact h m hm

private lemma triangle (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

private lemma estimate {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y C : ℝ}
    (hxy : x ≤ y) (hb : ∀ t ∈ Set.Icc x y, |deriv f t| ≤ C) :
    |f y - f x| ≤ C*(y-x) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (hb c (Set.Ioo_subset_Icc_self hc)) (by linarith)

private lemma lift_arc {D : ℝ → ℝ} {a b δ : ℝ} {z : ℂ}
    (hc : Continuous D) (hd : 8*δ < π)
    (he : ∀ t ∈ Set.Icc a b, ‖w (D t)-z‖ ≤ 2*δ)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |D y-D x| ≤ 8*δ := by
  have aux (t : ℝ) (ht : t ∈ Set.Icc a b) (h : |D t-D x| ≤ π) : |D t-D x| ≤ 8*δ := by
    have hh := triangle (w (D t)) z (w (D x))
    rw [norm_sub_rev z] at hh
    linarith only [arc _ _ h,hh,he t ht,he x hx]
  apply aux y hy
  by_contra! hg
  have h0 : Continuous (fun t => |D t-D x|) := (hc.sub continuous_const).abs
  obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value hx hy h0.continuousOn
    (show π ∈ Set.Icc |D x-D x| |D y-D x| from ⟨by simpa using pi_pos.le,hg.le⟩)
  change |D t-D x| = π at ht'
  linarith only [hd,ht',aux t ht ht'.le]

private lemma portion {F : ℝ → ℝ} (hc : Continuous F) (hn : ∀ t, 0 ≤ F t)
    {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    (∫ t in Set.Icc a b, F t) ≤ ∫ t in Set.Icc c d, F t :=
  setIntegral_mono_set hc.integrableOn_Icc (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc ha hb))

private lemma recover_step {h ε L : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
    (∀ t ∈ Set.Icc 0 L, 0 ≤ iteratedDeriv 2 φ t) →
    ∀ z : ℂ, ‖z‖ = 1 →
    (∫ t in Set.Icc 0 (L-h), ‖w (φ (t+h)-φ t)-z‖^2) ≤ θ →
    ∀ x ∈ Set.Icc (2*h) (L-6*h), ∀ y ∈ Set.Icc (2*h) (L-6*h),
      |(φ (y+h)-φ y)-(φ (x+h)-φ x)| ≤ ε*h := by
  obtain ⟨C,hC,cy⟩ := Conjectures.TriangleLogSaving.Cy1
  let δ := min (1/10 : ℝ) (ε*h/8)
  let B := C*(1/h)
  let r := min h (δ/B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hB : 0 < B := by unfold B; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrh : r ≤ h := min_le_left _ _
  have hBr : B*r ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hB).mp (min_le_right _ _)
  refine ⟨min (h/1000) (r*δ^2/2),by positivity,?_⟩
  intro φ hc hp z hz hi
  let D := fun t => φ (t+h)-φ t
  let F := fun t => ‖w (D t)-z‖^2
  have hf := hc.differentiable (by norm_num)
  have hg : Differentiable ℝ (fun t => φ (t+h)) := hf.comp (differentiable_id.add_const h)
  have hd : Differentiable ℝ D := hg.sub hf
  have cf : Continuous F := by
    have hcd := hd.continuous
    unfold F w
    fun_prop
  have nf (t) : 0 ≤ F t := sq_nonneg _
  change (∫ t in Set.Icc 0 (L-h), F t) ≤ _ at hi
  have he1 := hi.trans (min_le_left _ _)
  have he2 : (∫ t in Set.Icc 0 (L-h), F t) < r*δ^2 :=
    lt_of_le_of_lt (hi.trans (min_le_right _ _)) (half_lt_self (by positivity))
  have uniform (t : ℝ) (ht : t ∈ Set.Icc (2*h) (L-6*h)) : ‖w (D t)-z‖ ≤ 2*δ := by
    obtain ⟨ht0,ht1⟩ := ht
    let a := t-2*h
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : a+8*h ≤ L := by unfold a; linarith
    have hsmall : (∫ u in Set.Icc a (a+7*h), F u) ≤ h/1000 :=
      (portion cf nf ha (by linarith : a+7*h ≤ L-h)).trans he1
    have hloc := cy a h φ hh hc ⟨z,hz,hsmall⟩
    have hz0 : (∫ u in Set.Icc a (a+8*h), max 0 (-iteratedDeriv 2 φ u)) = 0 := by
      calc
        _ = ∫ _u in Set.Icc a (a+8*h), (0:ℝ) := by
          refine setIntegral_congr_fun measurableSet_Icc ?_
          intro u hu
          exact max_eq_left (neg_nonpos.mpr (hp u (Set.Icc_subset_Icc ha hb hu)))
        _ = 0 := by simp
    have slope (s : ℝ) (hs : s ∈ Set.Icc t (t+r)) : |deriv D s| ≤ B := by
      obtain ⟨h1,h2⟩ := hs
      have u := hloc (s+h) (by unfold a; constructor <;> linarith) s
        (by unfold a; constructor <;> linarith)
      dsimp only at u
      rw [hz0] at u
      unfold D
      rw [deriv_fun_sub (hg s) (hf s),deriv_comp_add_const]
      exact u.trans (mul_le_mul_of_nonneg_left
        (add_le_of_nonpos_right (min_le_right _ _)) hC.le)
    by_contra! bad
    have low (u : ℝ) (hu : u ∈ Set.Icc t (t+r)) : δ^2 ≤ F u := by
      have h := estimate hd hu.1 (fun s hs => slope s (Set.Icc_subset_Icc le_rfl hu.2 hs))
      have hdiff : ‖w (D t)-w (D u)‖ ≤ δ := by
        rw [norm_sub_rev]
        refine le_trans ?_ (h.trans ((mul_le_mul_of_nonneg_left
          (show u-t ≤ r by linarith [hu.2]) hB.le).trans hBr))
        rw [chord,w,← Real.norm_eq_abs]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      exact pow_le_pow_left₀ hδ.le
        (show δ ≤ ‖w (D u)-z‖ by linarith only [bad,hdiff,triangle (w (D t)) (w (D u)) z]) 2
    have lower : (∫ _u in Set.Icc t (t+r), δ^2) ≤ ∫ u in Set.Icc t (t+r), F u :=
      setIntegral_mono_on (continuous_const.integrableOn_Icc) cf.integrableOn_Icc measurableSet_Icc low
    rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hr.le,
      smul_eq_mul] at lower
    exact he2.not_ge (lower.trans (portion cf nf (by linarith) (by linarith)))
  intro x hx y hy
  have hπ : 8*δ < π := by
    linarith only [show δ ≤ 1/10 from min_le_left _ _, Real.pi_gt_three]
  exact (lift_arc hd.continuous hπ uniform hx hy).trans
    (by linarith only [show δ ≤ ε*h/8 from min_le_right _ _])

private lemma affine {φ : ℝ → ℝ} {X h L ε : ℝ}
    (hc : ContDiff ℝ 2 φ) (hh : 0 < h) (hx : 0 < X)
    (hl : 10*h ≤ L) (hl' : L ≤ 1) (he : 0 < ε) (hh' : 6*h ≤ ε*L)
    (hb : ∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π*X)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 ≤ iteratedDeriv 2 φ t)
    (ha : ∀ x ∈ Set.Icc (2*h) (L-6*h), ∀ y ∈ Set.Icc (2*h) (L-6*h),
      |(φ (y+h)-φ y)-(φ (x+h)-φ x)| ≤ ε*h) :
    ∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
      ∀ u ∈ Set.Icc (ε*L) ((1-ε)*L), |φ u-(b+σ*u)| ≤ ε := by
  have hd := hc.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv φ) :=
    (ContDiff.deriv' (n := 1) (hc.of_le (by norm_num)) : ContDiff ℝ 1 (deriv φ)).differentiable
      (by norm_num)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hp hb
  have mon : MonotoneOn (deriv φ) (Set.Icc 0 L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd'.continuous.continuousOn hd'.differentiableOn
      (fun t ht => hp t (interior_subset ht))
  let p := 3*h
  have h0 : 0 ≤ p := by unfold p; positivity
  have h1 : p ≤ L-6*h := by unfold p; linarith
  refine ⟨deriv φ p,φ p - deriv φ p*p,?_,?_⟩
  · have h := estimate hd' h0 (fun t ht => hb t (Set.Icc_subset_Icc le_rfl (by linarith) ht))
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (show p-0 ≤ 1 by linarith) (by positivity : 0 ≤ π*X)).trans
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right pi_lt_four.le hx.le
  have secant (x : ℝ) (hxl : 0 ≤ x) (hxr : x+h ≤ L) :
      deriv φ x*h ≤ φ (x+h)-φ x ∧ φ (x+h)-φ x ≤ deriv φ (x+h)*h := by
    obtain ⟨c,hc',heq⟩ := exists_deriv_eq_slope φ (show x < x+h by linarith)
      hd.continuous.continuousOn hd.differentiableOn
    rw [add_sub_cancel_left] at heq
    have hcm : c ∈ Set.Icc 0 L := ⟨by linarith [hc'.1],by linarith [hc'.2]⟩
    rw [← (eq_div_iff hh.ne').mp heq]
    exact ⟨mul_le_mul_of_nonneg_right (mon ⟨hxl,by linarith⟩ hcm hc'.1.le) hh.le,
      mul_le_mul_of_nonneg_right (mon hcm ⟨by linarith,hxr⟩ hc'.2.le) hh.le⟩
  have hs := (secant (p-h) (by unfold p; linarith) (by linarith)).2
  rw [sub_add_cancel] at hs
  intro u hu
  obtain ⟨hu0,hu1⟩ := hu
  have hpu : p ≤ u := by unfold p; linarith
  have hul : u ≤ L-6*h := by linarith
  have bd (s : ℝ) (hst : s ∈ Set.Icc p u) : |deriv φ s-deriv φ p| ≤ ε := by
    obtain ⟨hsp,hsu⟩ := hst
    rw [abs_of_nonneg (sub_nonneg.mpr (mon ⟨h0,by linarith⟩
      ⟨by linarith,by linarith⟩ hsp))]
    apply le_of_mul_le_mul_right _ hh
    have step := (abs_le.mp (ha (p-h) ⟨by unfold p; linarith,by linarith⟩ s
      ⟨by unfold p at hsp; linarith,by linarith⟩)).2
    rw [sub_add_cancel] at step
    linarith only [hs,step,(secant s (by linarith) (by linarith)).1]
  let g := fun t => φ t - t * deriv φ p
  have hg : Differentiable ℝ g := hd.sub (differentiable_id.mul_const _)
  have aux (s : ℝ) (hs' : s ∈ Set.Icc p u) : |deriv g s| ≤ ε := by
    have heq : HasDerivAt g (deriv φ s - deriv φ p) s := by
      simpa only [one_mul] using! (hd s).hasDerivAt.sub ((hasDerivAt_id' s).mul_const (deriv φ p))
    rw [heq.deriv]
    exact bd s hs'
  have ht := estimate hg hpu aux
  rw [show φ u - (φ p - deriv φ p*p + deriv φ p*u) = g u-g p by unfold g; ring]
  exact ht.trans (mul_le_of_le_one_right he.le (by linarith))

private lemma sample {X j : ℕ} (hx : 0 < X) (hj : 0 < j)
    {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) (φ : ℝ → ℝ) :
    let t := fun k : ℕ => Real.log ((k:ℝ)/X)
    let h := Real.log (1+1/(j:ℝ))
    let R := Finset.Icc X (5*X/4)
    let I := (Finset.range (X+1)).filter (fun m => j*m ∈ R ∧ (j+1)*m ∈ R)
    (∑ m ∈ I, ‖w (φ (t (j*m)+h)-φ (t (j*m)))-a (j+1)/a j‖^2) ≤
      4 * ∑ k ∈ R, ‖a k-w (φ (t k))‖^2 := by
  intro t h R I
  let f := fun k => ‖a k-w (φ (t k))‖
  have hi (m : ℕ) (h' : m ∈ I) : j*m ∈ R ∧ (j+1)*m ∈ R := (mem_filter.mp h').2
  have h1 := sum_dilate (I := I) f hj (fun m h' => (hi m h').1)
  have h2 := sum_dilate (I := I) f (Nat.succ_pos j) (fun m h' => (hi m h').2)
  refine le_trans (b := ∑ m ∈ I, 2 * (f (j*m)^2 + f ((j+1)*m)^2)) (sum_le_sum ?_) ?_
  · intro m h'
    have hp := (mem_Icc.mp (hi m h').1).1
    have hm' : 1 ≤ m := Nat.pos_of_mul_pos_left (hx.trans_le hp)
    have ht : t ((j+1)*m) = t (j*m)+h := by
      unfold t h
      rw [← Real.log_mul (by positivity) (by positivity)]
      push_cast
      congr 1
      field_simp
    have hq := norm_error ha hm hj hm' (φ (t (j*m))) (φ (t ((j+1)*m)))
    rw [← ht]
    refine (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans ?_
    change (f (j*m)+f ((j+1)*m))^2 ≤ _
    linarith only [sq_nonneg (f (j*m)-f ((j+1)*m))]
  · rw [← Finset.mul_sum,Finset.sum_add_distrib]
    change _ ≤ 4 * ∑ k ∈ R, f k^2
    linarith only [h1,h2]

private lemma budget {C x θ j A : ℝ} (hc : 0 < C) (hx : 1 ≤ x) (hj : 0 < j)
    (ht : 0 < θ) (hx' : 2*C*j^4/θ ≤ x) (hA : A ≤ 4*(θ/(8*C*j)*x)) :
    C*(j*A/x + j^4/x^2) ≤ θ := by
  have xp : 0 < x := by linarith
  have h1 : C*(j*A/x) ≤ θ/2 := by
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hj.le) xp.le) hc.le).trans
    right
    field_simp
    norm_num
  have h2 : C*(j^4/x^2) ≤ θ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < x^2)]
    have hh := (div_le_iff₀ ht).mp hx'
    linarith only [hh,mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) ht.le]
  rw [mul_add]
  linarith only [h1,h2]

end
end ConvexRecovery

open ConvexRecovery

set_option maxHeartbeats 800000 in

theorem Conjectures.TriangleLogSaving.Cx6 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
(∀ t ∈ Set.Icc 0 L, 0 ≤ iteratedDeriv 2 φ t) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let t := fun k : ℕ => Real.log ((k:ℝ)/X)
(∑ k ∈ R X, ‖a k - e (φ (t k))‖^2) ≤ η*X →
∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
 ∀ u ∈ Set.Icc (ε*L) ((1-ε)*L), |φ u-(b+σ*u)| ≤ ε) := by
  intro e R L ε he
  have ll : 1/5 ≤ L := by
    unfold L
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have lu : L ≤ 1 := by
    unfold L
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  have lp : 0 < L := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (max (10/L) (6/(ε*L)))
  have hj₁ := (div_lt_iff₀ lp).mp ((le_max_left _ _).trans_lt hj)
  have hj₂ := (div_lt_iff₀ (by positivity : 0 < ε*L)).mp ((le_max_right _ _).trans_lt hj)
  have hj₈ : 8 ≤ j := by
    have h : 8 ≤ (j:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast h
  have jp : 0 < j := by omega
  have jr : 0 < (j:ℝ) := by positivity
  let h := Real.log (1+1/(j:ℝ))
  have hh : 0 < h := log_pos (lt_add_of_pos_right _ (by positivity))
  have hu : h ≤ 1/(j:ℝ) := by
    unfold h
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(j:ℝ) by positivity)]
  have hl : 10*h ≤ L := by
    apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 10)).trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ jr]
    linarith only [hj₁]
  have hl' : 6*h ≤ ε*L := by
    apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6)).trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ jr]
    linarith only [hj₂]
  obtain ⟨θ,hθ,step⟩ := recover_step (L := L) hh he
  obtain ⟨C,hC,N,hN,cx⟩ := Conjectures.TriangleLogSaving.Cx2
  let M := max N (max (j^2) ⌈2*C*(j:ℝ)^4/θ⌉₊)
  refine ⟨θ/(8*C*j),by positivity,M,hN.trans (le_max_left _ _),?_⟩
  intro X hX φ hc hb hp a ha hm t hs
  have hNX : N ≤ X := (le_max_left _ _).trans hX
  have hX' := (le_max_right _ _).trans hX
  have xp : 0 < X := by omega
  have xr : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hjx : (j:ℝ)^2 ≤ X := by exact_mod_cast ((le_max_left _ _).trans hX')
  have hxθ : 2*C*(j:ℝ)^4/θ ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX'))
  have hz : ‖a (j+1)/a j‖ = 1 := by
    rw [norm_div,ha (j+1) (by omega),ha j jp,div_one]
  apply affine hc hh (by positivity : 0 < (X:ℝ)) hl lu he hl' hb hp
  apply step φ hc hp _ hz
  apply (cx X hNX φ hc hb j hj₈ hjx _ hz).trans
  apply budget hC xr jr hθ hxθ
  exact (sample xp jp ha hm φ).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
