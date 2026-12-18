import Mathlib
import Conjectures.TriangleLogSaving.Cx4
import Conjectures.TriangleLogSaving.Cx1
import Conjectures.TriangleLogSaving.Cx2
import Conjectures.TriangleLogSaving.Cy3
import Conjectures.TriangleLogSaving.Cy1
import Conjectures.TriangleLogSaving.Cy2

/- CY4. Reuse sampling, frequency and slope estimates from my local CX4 proof
(284118b35f2b1169bf2f323619d70f5f0550100c), based on my IX4, CX6, CX1, CX2, CY3.
Use CY1 by little-cabbage-bag (7cdf85bfbfd75724d673991363f342673aee4bc5)
and CX4 (37303e774b22408516842fb2827b7ffd9240757b) by the same author,
and CY2 by sunyufeilaw (f015509576e0cc11997e5779e7495651f604b30f) to propagate a local Lipschitz bound to all tiny shifts. -/

open Real MeasureTheory Finset
namespace LocalRecovery
noncomputable section

private def L := log (5/4:ℝ)
private def w (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

private lemma llo : 1/5 ≤ L := by
  unfold L
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

private lemma lhi : L ≤ 1/4 := by
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]

private lemma exp_mem {x : ℝ} (hx : x ∈ Set.Icc 0 L) : exp x ∈ Set.Icc (1:ℝ) (5/4) :=
  ⟨Real.one_le_exp_iff.mpr hx.1,(Real.le_log_iff_exp_le (by norm_num)).mp hx.2⟩

private lemma exp_diff {x y : ℝ} (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L) :
    |exp x-exp y| ≤ 2*|x-y| := by
  have aux {x y : ℝ} (hx : x ∈ Set.Icc 0 L) (h : y < x) :
      |exp x-exp y| ≤ 2*|x-y| := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope exp h continuous_exp.continuousOn
      differentiable_exp.differentiableOn
    rw [Real.deriv_exp] at he
    rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he,abs_mul,abs_of_pos (exp_pos t)]
    exact mul_le_mul_of_nonneg_right (by linarith [(exp_mem hx).2,exp_le_exp.mpr ht.2.le])
      (abs_nonneg _)
  rcases lt_trichotomy y x with h|rfl|h
  · exact aux hx h
  · simp
  · rw [abs_sub_comm,abs_sub_comm x]
    exact aux hy h

private def R (X : ℕ) := Finset.Icc X (5*X/4)
private def t (X k : ℕ) := log ((k:ℝ)/X)

private lemma t_mem {X k : ℕ} (hx : 0 < X) (hk : k ∈ R X) : t X k ∈ Set.Icc 0 L := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hp := hx.trans_le hl
  have xp : 0 < (X:ℝ) := by positivity
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ xp,one_mul]
    exact_mod_cast hl
  · apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ xp (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp hu

private lemma t_exp {X k : ℕ} (hx : 0 < X) (hk : k ∈ R X) : exp (t X k) = (k:ℝ)/X := by
  have := hx.trans_le (mem_Icc.mp hk).1
  exact Real.exp_log (by positivity)

private lemma tsep {X : ℕ} (hx : 0 < X) {i j : ℕ} (hi : i ∈ R X) (hj : j ∈ R X)
    (hne : i ≠ j) : 1/(2*(X:ℝ)) ≤ |t X i-t X j| := by
  have h := exp_diff (t_mem hx hi) (t_mem hx hj)
  rw [t_exp hx hi,t_exp hx hj,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (X:ℝ))] at h
  have hb : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne hne with h'|h'
    · have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h')
      linarith only [h1,neg_le_abs ((i:ℝ)-j)]
    · have h1 : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h')
      linarith only [h1,le_abs_self ((i:ℝ)-j)]
  rw [div_le_iff₀ (by positivity : 0 < 2*(X:ℝ))]
  linarith only [hb,(div_le_iff₀ (by positivity : 0 < (X:ℝ))).mp h]

private lemma sample_total {X : ℕ} (hx : 16 ≤ X) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Icc 0 L)) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, |F x-F y| ≤ D*|x-y|) :
    (∑ k ∈ R X, F (t X k)^2)/(X:ℝ) ≤
      16*((∫ x in Set.Icc 0 L, F x^2) + (D/(X:ℝ))^2) := by
  have hp : 0 < X := by omega
  have xp : 0 < (X:ℝ) := by positivity
  let s := 1/(8*(X:ℝ))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/(X:ℝ) := by
    unfold s
    exact one_div_le_one_div_of_le xp (by linarith)
  have hL : 2*s ≤ L := by
    have h1 : 1/(X:ℝ) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hx)
    linarith [llo]
  let J := Set.Icc (0:ℝ) L
  let U (i : ℕ) := Set.Icc (max 0 (t X i-s)) (min L (t X i+s))
  let g (i : ℕ) := (U i).indicator (fun _ => F (t X i)^2)
  let W := fun y => 2*(F y^2+(D/(X:ℝ))^2)
  have hg (i : ℕ) (_ : i ∈ R X) : Integrable (g i) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hw : IntegrableOn W J := by
    exact (continuousOn_const.mul ((hc.pow 2).add continuousOn_const)).integrableOn_Icc
  have hsub (i : ℕ) : U i ⊆ J :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hm (y : ℝ) : (∑ i ∈ R X, g i y) ≤ J.indicator W y := by
    by_cases hex : ∃ i ∈ R X, y ∈ U i
    · obtain ⟨i,hi,hy⟩ := hex
      have dist (j : ℕ) (h : y ∈ U j) : |t X j-y| ≤ s := by
        rw [abs_le]
        constructor <;> linarith [(max_le_iff.mp h.1).2,(le_min_iff.mp h.2).2]
      have eq (j : ℕ) (hj : j ∈ R X) (hne : j ≠ i) : g j y = 0 := by
        apply Set.indicator_of_notMem
        intro hm'
        have hu := tsep hp hj hi hne
        rw [show 1/(2*(X:ℝ)) = 4*s by unfold s; field_simp; ring] at hu
        have low := abs_le.mp (dist j hm')
        have high := abs_le.mp (dist i hy)
        rcases le_total (t X i) (t X j) with h|h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hu
          linarith
      rw [sum_eq_single_of_mem i hi eq,Set.indicator_of_mem (hsub i hy)]
      unfold g W
      rw [Set.indicator_of_mem hy]
      have h := (hl _ (t_mem hp hi) _ (hsub i hy)).trans
        (mul_le_mul_of_nonneg_left ((dist i hy).trans hs') hd)
      rw [mul_one_div] at h
      have u := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at u
      linarith only [u,sq_nonneg (F (t X i)-2*F y)]
    · have hzero (i : ℕ) (hi : i ∈ R X) : g i y = 0 :=
        Set.indicator_of_notMem (fun h => hex ⟨i,hi,h⟩) _
      rw [sum_eq_zero hzero]
      exact Set.indicator_nonneg (fun x _ => by unfold W; positivity) _
  have hsum := integral_mono (integrable_finsetSum _ hg)
    ((integrable_indicator_iff measurableSet_Icc).mpr hw) hm
  rw [integral_finsetSum _ hg,integral_indicator measurableSet_Icc] at hsum
  have hlow : s*(∑ k ∈ R X, F (t X k)^2) ≤ ∫ x in J, W x := by
    apply le_trans _ hsum
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold g U
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply le_max_of_le_left
    obtain ⟨h1,h2⟩ := t_mem hp hi
    rw [le_sub_iff_add_le,le_min_iff]
    constructor <;> rw [add_max] <;> apply max_le <;> linarith
  have cf : IntegrableOn (fun x => F x^2) J := (hc.pow 2).integrableOn_Icc
  unfold W J at hlow
  rw [integral_const_mul,integral_add cf continuous_const.integrableOn_Icc,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (by linarith [llo]),
    smul_eq_mul] at hlow
  rw [show (∑ k ∈ R X, F (t X k)^2)/(X:ℝ) =
    8*(s*∑ k ∈ R X, F (t X k)^2) by unfold s; ring]
  linarith only [hlow,mul_le_mul_of_nonneg_right (show L ≤ 1 by linarith [lhi])
    (sq_nonneg (D/(X:ℝ)))]

private lemma chord (x y : ℝ) : ‖w x - w y‖ = ‖w (x-y)-1‖ := by
  have h : w x - w y = (w (x-y)-1)*w y := by
    rw [sub_mul,one_mul]
    unfold w
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,sub_add_cancel]
  rw [h,norm_mul,show ‖w y‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one]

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

private lemma unit_w (x : ℝ) : ‖w x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private lemma w_add (x y : ℝ) : w (x+y) = w x * w y := by
  unfold w
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

private lemma w_close (x y : ℝ) : ‖w x-w y‖ ≤ |x-y| := by
  rw [chord,w,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma w_pi : w π = -1 := by
  rw [w,mul_comm,Complex.exp_pi_mul_I]

private lemma half {b σ : ℝ} (hs : 0 < |σ|) (x : ℝ) :
    ‖w (b+σ*(x+π/|σ|))-w (b+σ*x)‖ = 2 := by
  rw [chord,show b+σ*(x+π/|σ|)-(b+σ*x) = σ*(π/|σ|) by ring]
  have hn : σ ≠ 0 := abs_pos.mp hs
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h,mul_div_cancel₀ _ hn,w_pi]
    norm_num
  · rw [abs_of_nonpos h,div_neg,mul_neg,mul_div_cancel₀ _ hn]
    have hw : w (-π) = -1 := by
      unfold w
      rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg,show Complex.exp (Complex.I * (π:ℂ)) = -1 from w_pi]
      simp
    rw [hw]
    norm_num

private lemma frequency {G : ℝ → ℂ} {b σ D : ℝ} (hc : Continuous G) (hd : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    (he : (∫ x in Set.Icc 0 L, ‖G x-w (b+σ*x)‖^2) ≤ 1/100) :
    |σ| ≤ 40+4*D := by
  by_contra! hb
  have hs : 0 < |σ| := by linarith
  let h := π/|σ|
  have hp : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/10 := (div_le_iff₀ hs).mpr (by linarith [Real.pi_lt_four])
  have hd' : D*h ≤ 1 := by
    unfold h
    rw [← mul_div_assoc,div_le_iff₀ hs]
    linarith only [hb,mul_le_mul_of_nonneg_left pi_lt_four.le hd]
  let E := fun x => ‖G x-w (b+σ*x)‖^2
  have ce : Continuous E := by unfold E w; fun_prop
  have part (a c : ℝ) (ha : 0 ≤ a) (hb : c ≤ L) : (∫ x in Set.Icc a c, E x) ≤ 1/100 :=
    (setIntegral_mono_set ce.integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Icc_subset_Icc ha hb))).trans he
  have low (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/10)) : 1/2 ≤ E x + E (x+h) := by
    let u := w (b+σ*x)
    let v := w (b+σ*(x+h))
    have hv : ‖v-u‖ = 2 := half hs x
    have h1 := hl (x+h) ⟨by linarith [hx.1],by linarith [hx.2,llo]⟩ x
      ⟨hx.1,by linarith [hx.2,llo]⟩
    rw [add_sub_cancel_left,abs_of_pos hp] at h1
    have h2 := triangle v (G (x+h)) u
    rw [norm_sub_rev v (G _)] at h2
    have h3 : 1 ≤ ‖G x-u‖ + ‖G (x+h)-v‖ := by
      linarith only [h2,hv,h1,hd',triangle (G (x+h)) (G x) u]
    change 1/2 ≤ ‖G x-u‖^2 + ‖G (x+h)-v‖^2
    linarith only [pow_le_pow_left₀ (by norm_num) h3 2,sq_nonneg (‖G x-u‖-‖G (x+h)-v‖)]
  have hh := ix3_setIntegral_mono_add (s := Set.Icc (0:ℝ) (1/10)) measurableSet_Icc
    continuous_const.integrableOn_Icc ce.integrableOn_Icc
    (ce.comp (continuous_id'.add continuous_const)).integrableOn_Icc low
  rw [ix3_setIntegral_Icc_const _ _ _ (by norm_num)] at hh
  change _ ≤ _ + (∫ x in Set.Icc (0:ℝ) (1/10), E (x+h)) at hh
  rw [ix3_setIntegral_comp_add_right _ _ _ (by norm_num)] at hh
  linarith only [hh,part 0 (1/10) le_rfl (by linarith [llo]),
    part (0+h) (1/10+h) (by linarith) (by linarith [llo])]

private lemma asymptotic {ε C B : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      C*exp (-(n:ℝ)) ≤ 1/100 ∧ B*exp (-(n:ℝ)) ≤ 4 ∧
      16*(C*exp (-(n:ℝ))+(B*exp (-(n:ℝ)))^2) ≤ ε := by
  have h : Filter.Tendsto (fun n : ℕ => exp (-(n:ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => C*exp (-(n:ℝ))) Filter.atTop (nhds 0) := by
    simpa using h.const_mul C
  have h2 : Filter.Tendsto (fun n : ℕ => B*exp (-(n:ℝ))) Filter.atTop (nhds 0) := by
    simpa using h.const_mul B
  have h3 : Filter.Tendsto (fun n : ℕ =>
      16*(C*exp (-(n:ℝ))+(B*exp (-(n:ℝ)))^2)) Filter.atTop (nhds 0) := by
    simpa using (h1.add (h2.pow 2)).const_mul 16
  exact Filter.eventually_atTop.mp ((h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100))).and
    ((h2.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<4))).and (h3.eventually (ge_mem_nhds he))))

private lemma jrange {n j x : ℝ} (hn : 25 ≤ n)
    (hx : exp (20*n) ≤ x) (hlo : exp (4*n) ≤ j) (hhi : j ≤ exp (4*n)+1+n) :
    8 ≤ j ∧ j ≤ exp (5*n) ∧ j^2 ≤ x := by
  have ha := Real.add_one_le_exp (4*n)
  have hb := Real.add_one_le_exp n
  have he : j ≤ exp (5*n) := by
    rw [show 5*n = 4*n+n by ring,Real.exp_add]
    nlinarith only [hlo,hhi,ha,hb,hn,
      mul_nonneg (show 0 ≤ exp (4*n)-2 by linarith) (show 0 ≤ exp n-1 by linarith)]
  refine ⟨by linarith,he,(pow_le_pow_left₀ (by linarith) he 2).trans ?_⟩
  rw [sq,← exp_add]
  exact (Real.exp_le_exp.mpr (by linarith : 5*n+5*n ≤ 20*n)).trans hx

private lemma power_exp (x : ℝ) (k : ℕ) : exp x ^ k = exp (x*(k:ℝ)) := by
  rw [mul_comm,exp_nat_mul]

private lemma space {x n : ℝ} (hn : 25 ≤ n) (hx : exp (20*n) ≤ x) :
    1 ≤ x*exp (-n) ∧ x^(-(1/3:ℝ)) ≤ exp (-n) := by
  have xp := (exp_pos _).trans_le hx
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hx (exp_pos (-n)).le)
    rw [← exp_add]
    apply Real.one_le_exp_iff.mpr
    linarith
  · rw [← Real.exp_log xp,← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    linarith only [(Real.le_log_iff_exp_le xp).mpr hx,hn]

private lemma numerical {n x j Z : ℝ} (hn : 25 ≤ n) (hx : exp (20*n) ≤ x)
    (hj : 0 < j) (hj' : j ≤ exp (5*n))
    (hz : Z ≤ exp (-18*n)) :
    4*j*Z+j^4/x^2 ≤ 5*exp (-13*n) := by
  have xp := (exp_pos _).trans_le hx
  have h1 : 4*j*Z ≤ 4*exp (-13*n) := by
    rw [show -13*n = 5*n+ -18*n by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_left hz hj.le,mul_le_mul_of_nonneg_right hj' (exp_pos (-18*n)).le]
  have h2 : j^4/x^2 ≤ exp (-13*n) := by
    rw [div_le_iff₀ (sq_pos_of_pos xp)]
    apply (pow_le_pow_left₀ hj.le hj' 4).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hx 2)
      (exp_pos _).le)
    rw [power_exp,power_exp,← exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  linarith only [h1,h2]

private lemma back {G : ℝ → ℂ} {X : ℕ} {D b σ E : ℝ}
    (hx : 16 ≤ X) (hc : Continuous G) (hd : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    (hs : |σ| ≤ 40+4*D)
    (hi : (∫ x in Set.Icc 0 L, ‖G x-w (b+σ*x)‖^2) ≤ E) :
    (∑ k ∈ R X, ‖G (t X k)-w (b+σ*t X k)‖^2)/(X:ℝ) ≤
      16*(E+((40+5*D)/X)^2) := by
  let F := fun x => ‖G x-w (b+σ*x)‖
  have cf : Continuous F := by unfold F w; fun_prop
  have lip (x : ℝ) (hx' : x ∈ Set.Icc 0 L) (y : ℝ) (hy : y ∈ Set.Icc 0 L) :
      |F x-F y| ≤ (40+5*D)*|x-y| := by
    have h := w_close (b+σ*x) (b+σ*y)
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul] at h
    unfold F
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    linarith only [hl x hx' y hy,h,mul_le_mul_of_nonneg_right hs (abs_nonneg (x-y))]
  exact (sample_total hx cf.continuousOn (by positivity) lip).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (by norm_num))

private lemma limit_slope {x n E : ℝ} (hn : 25 ≤ n) (hx : exp (20*n) ≤ x)
    (he : 0 ≤ E) (he' : E ≤ exp (-18*n)) :
    E^(1/5:ℝ)+x^(-(1/3:ℝ)) ≤ 2*exp (-n) := by
  have h : E^(1/5:ℝ) ≤ exp (-n) := by
    apply (Real.rpow_le_rpow he he' (by norm_num : (0:ℝ) ≤ 1/5)).trans
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    linarith
  linarith only [h,(space hn hx).2]

private lemma diff_eq (φ : ℝ → ℝ) (h u d : ℝ) (z : ℂ) :
    ‖w (φ (u+h)-d*(u+h)) - (z*w (-d*h))*w (φ u-d*u)‖ =
    ‖w (φ (u+h)-φ u)-z‖ := by
  have eq : (w (φ (u+h)-φ u)-z)*w (φ u-d*(u+h)) =
      w (φ (u+h)-d*(u+h)) - (z*w (-d*h))*w (φ u-d*u) := by
    rw [sub_mul,← w_add,mul_assoc z,← w_add,
      show φ (u+h)-φ u+(φ u-d*(u+h)) = φ (u+h)-d*(u+h) by ring,
      show -d*h+(φ u-d*u) = φ u-d*(u+h) by ring]
  rw [← eq,norm_mul,unit_w,mul_one]

private lemma restore (φ : ℝ → ℝ) (u d b σ : ℝ) :
    ‖w (φ u)-w (b+(d+σ)*u)‖ = ‖w (φ u-d*u)-w (b+σ*u)‖ := by
  rw [chord,chord,show φ u-(b+(d+σ)*u) = φ u-d*u-(b+σ*u) by ring]

private def variation (φ : ℝ → ℝ) (a b : ℝ) :=
  min (∫ t in Set.Icc a b, max 0 (iteratedDeriv 2 φ t))
    (∫ t in Set.Icc a b, max 0 (-iteratedDeriv 2 φ t))

private lemma vpos (φ : ℝ → ℝ) (a b : ℝ) : 0 ≤ variation φ a b :=
  le_min (integral_nonneg fun _ => le_max_left _ _) (integral_nonneg fun _ => le_max_left _ _)

private lemma vmono (φ : ℝ → ℝ) (hc : ContDiff ℝ 2 φ) {a b c : ℝ} (hbc : b ≤ c) :
    variation φ a b ≤ variation φ a c := by
  have h : Continuous (iteratedDeriv 2 φ) := hc.continuous_iteratedDeriv 2 (by norm_num)
  have sub : Set.Icc a b ⊆ Set.Icc a c := Set.Icc_subset_Icc le_rfl hbc
  apply min_le_min
  · exact setIntegral_mono_set (continuous_const.max h).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => le_max_left _ _) (Filter.Eventually.of_forall sub)
  · exact setIntegral_mono_set (continuous_const.max h.neg).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => le_max_left _ _) (Filter.Eventually.of_forall sub)

private lemma bounds {M x y N H w n : ℝ} (hx : 1 ≤ x) (hy : y = √(log x))
    (hN : 25 ≤ N) (hy' : 100 ≤ y)
    (hw : 0 < w) (hH : 1 ≤ H)
    (hm : exp (-20*y) < M) (hb : M ≤ exp (-18*(N+1))*min (w^3) (exp (-18*√(log H))))
    (hn : N+√(log H) ≤ n) (hn' : n ≤ N+√(log H)+1) :
    M ≤ exp (-18*n) ∧ exp (20*n) ≤ x ∧ exp (-7*y) ≤ w ∧
    exp (100*y) ≤ x ∧ H ≤ exp (n^2) ∧ exp (-18*(N+1)) ≤ exp (-N) := by
  have hlx : log x = y^2 := by rw [hy,Real.sq_sqrt (Real.log_nonneg hx)]
  have hx' := (Real.le_log_iff_exp_le (by linarith : 0 < x)).mp
    (show 100*y ≤ log x by nlinarith)
  have h1 : M ≤ exp (-18*n) := by
    apply (hb.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le)).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.exp_lt_exp.mp (hm.trans_le h1)
  have h3 : exp (-18*(N+1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : exp (-7*y) ≤ w := by
    by_contra! h
    have h5 := (hb.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le)).trans
      (mul_le_of_le_one_left (by positivity) h3)
    have h6 := h5.trans (pow_le_pow_left₀ hw.le h.le 3)
    rw [power_exp] at h6
    push_cast at h6
    linarith only [Real.exp_lt_exp.mp (hm.trans_le h6),hy']
  refine ⟨h1,(Real.exp_le_exp.mpr (by linarith : 20*n ≤ 100*y)).trans hx',h4,hx',?_,
    Real.exp_le_exp.mpr (by linarith)⟩
  apply (Real.log_le_iff_le_exp (by linarith : 0 < H)).mp
  have h := pow_le_pow_left₀ (sqrt_nonneg (log H)) (by linarith : √(log H) ≤ n) 2
  rwa [Real.sq_sqrt (Real.log_nonneg hH)] at h

private lemma mesh {x y w : ℝ} (hy : 100 ≤ y) (hx : exp (100*y) ≤ x)
    (hw : 0 < w) (hu : w ≤ 1/4) (hw' : exp (-7*y) ≤ w) :
    ∃ j : ℕ, 8 ≤ j ∧ (j:ℝ)^2 ≤ x ∧ (j:ℝ) ≤ 10/w ∧ (j:ℝ) ≤ exp (8*y) ∧
      w/10 ≤ log (1+1/(j:ℝ)) ∧ 8*log (1+1/(j:ℝ)) ≤ w := by
  let j := ⌈8/w⌉₊
  have h1 : 8/w ≤ (j:ℝ) := Nat.le_ceil _
  have h2 : (j:ℝ) < 8/w+1 := Nat.ceil_lt_add_one (by positivity)
  have h3 := (div_le_iff₀ hw).mp h1
  have h4 : ((j:ℝ)+1)*w ≤ 10 := by
    linarith only [mul_lt_mul_of_pos_right h2 hw,div_mul_cancel₀ (8:ℝ) hw.ne',hu]
  have h8 : 8 ≤ (j:ℝ) := by
    nlinarith only [h3,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) j)]
  have jp : 0 < (j:ℝ) := by linarith
  have h5 : (j:ℝ) ≤ 10/w := (le_div_iff₀ hw).mpr (by linarith)
  have h6 : (j:ℝ) ≤ exp (8*y) := by
    apply h5.trans
    rw [div_le_iff₀ hw]
    apply le_trans _ (mul_le_mul_of_nonneg_left hw' (exp_pos _).le)
    rw [← exp_add]
    linarith only [Real.add_one_le_exp (8*y+ -7*y),hy]
  refine ⟨j,by exact_mod_cast h8,?_,h5,h6,?_,?_⟩
  · apply (pow_le_pow_left₀ jp.le h6 2).trans
    rw [sq,← exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : 8*y+8*y ≤ 100*y)).trans hx
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1-(1+1/(j:ℝ))⁻¹ = 1/((j:ℝ)+1) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith only [h4]
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/(j:ℝ) by positivity)
    have h' : 8/(j:ℝ) ≤ w := (div_le_iff₀ jp).mpr (by linarith only [h3])
    rw [div_eq_mul_one_div] at h'
    linarith

private lemma local_cost {x y j w M N h : ℝ}
    (hy : 100 ≤ y) (hx : exp (100*y) ≤ x) (hn : N+1 ≤ y)
    (hw : 0 < w) (hw' : exp (-7*y) ≤ w) (hh : w/10 ≤ h)
    (hj : 0 < j) (hj' : j ≤ 10/w) (hj'' : j ≤ exp (8*y))
    (hm : M ≤ exp (-18*(N+1))*w^3) :
    4*j*M+j^4/x^2 ≤ 4100*exp (-18*(N+1))*h^2 := by
  have hp := (exp_pos _).trans_le hx
  have h1 : 4*j*M ≤ 40*exp (-18*(N+1))*w^2 := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*j)).trans
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hw).mp hj')
      (show 0 ≤ exp (-18*(N+1))*w^2 by positivity)]
  have h2 : j^4/x^2 ≤ exp (-18*(N+1))*w^2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    apply (pow_le_pow_left₀ hj.le hj'' 4).trans
    apply le_trans _ (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hw' 2) (exp_pos _).le)
      (pow_le_pow_left₀ (exp_pos _).le hx 2) (by positivity) (by positivity))
    rw [power_exp,power_exp,power_exp,← exp_add,← exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h3 := pow_le_pow_left₀ (show 0 ≤ w/10 by positivity) hh 2
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (exp_pos (-18*(N+1))).le]

private lemma local_scale {H w h n N v : ℝ}
    (hh : w/10 ≤ h) (hw : 0 < w) (hH : 1/w ≤ H) (hu : H ≤ exp (n^2))
    (hn : 25 ≤ N) (hn' : N ≤ n) (hv : 0 ≤ v) (hv' : v ≤ exp (-2*n^2)) :
    v ≤ h ∧ H^2*v^2 ≤ exp (-N) := by
  have hp := (show 0 < 1/w by positivity).trans_le hH
  have h1 := mul_le_mul hu hv' hv (exp_pos _).le
  rw [← exp_add,show n^2 + -2*n^2 = -(n^2) by ring] at h1
  have h2 : H*v ≤ 1/10 := by
    apply h1.trans
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Real.add_one_le_exp (n^2)]
  constructor
  · have h3 := (mul_le_mul_of_nonneg_right hH hv).trans h2
    rw [one_div,inv_mul_le_iff₀ hw] at h3
    linarith
  · rw [← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [sq,← exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith

private lemma local_lip {a b : ℝ} {φ : ℝ → ℝ} {d D : ℝ} (hc : ContDiff ℝ 2 φ)
    (hd : ∀ u ∈ Set.Icc a b, |deriv φ u-d| ≤ D) :
    let G := fun u => w (φ u-d*u)
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖G x-G y‖ ≤ D*|x-y| := by
  intro G
  let g := fun u => φ u-d*u
  have hf := hc.differentiable (by norm_num)
  have hg : Differentiable ℝ g := hf.sub (differentiable_id.const_mul d)
  have aux (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
      (h : x ≤ y) : ‖G y-G x‖ ≤ D*|y-x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply (w_close (g y) (g x)).trans
    apply estimate hg h
    intro u hu
    have heb : HasDerivAt g (deriv φ u-d) u := by
      simpa only [mul_one] using! (hf u).hasDerivAt.sub ((hasDerivAt_id' u).const_mul d)
    rw [heb.deriv]
    exact hd u (Set.Icc_subset_Icc hx.1 hy.2 hu)
  intro x hx y hy
  rcases le_total y x with h|h
  · exact aux y x hy hx h
  · rw [norm_sub_rev,abs_sub_comm]
    exact aux x y hx hy h

private def inc (φ : ℝ → ℝ) (h : ℝ) (z : ℂ) (t : ℝ) :=
  ‖w (φ (t+h)-φ t)-z‖^2

private def energy (φ : ℝ → ℝ) (h : ℝ) (z : ℂ) :=
  ∫ t in Set.Icc 0 (L-h), inc φ h z t

private lemma dephase (φ : ℝ → ℝ) (h d : ℝ) (z : ℂ) :
    let G := fun y => w (φ y-d*y)
    (∫ u in Set.Icc 0 (L-h), ‖G (u+h)-(z*w (-d*h))*G u‖^2) = energy φ h z := by
  intro G
  unfold G energy inc
  simp only [diff_eq]

private lemma one_step :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
    (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π*X) →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
    ∀ M : ℝ, (∑ k ∈ R X, ‖a k-w (φ (t X k))‖^2) ≤ X*M →
    ∀ j : ℕ, 8 ≤ j → (j:ℝ)^2 ≤ X →
    ∃ z : ℂ, ‖z‖ = 1 ∧ energy φ (log (1+1/(j:ℝ))) z ≤
      A*(4*j*M+(j:ℝ)^4/(X:ℝ)^2) := by
  obtain ⟨A,hA,N,hN,cx⟩ := Conjectures.TriangleLogSaving.Cx2
  refine ⟨A,hA,N,hN,?_⟩
  intro X hX φ hc hb a ha hm M hs j hj hj'
  have hx : 0 < X := by omega
  have xp : 0 < (X:ℝ) := by positivity
  let z := a (j+1)/a j
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_div,ha j (by omega),ha (j+1) (by omega),div_one]
  refine ⟨z,hz,(cx X hX φ hc hb j hj hj' z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply add_le_add_left
  rw [div_le_iff₀ xp]
  have h := (sample hx (show 0 < j by omega) ha hm φ).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)).trans_eq (by ring)


private lemma propagate (A : ℝ) (hA : 0 < A) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ →
    ∀ u width h H N n : ℝ, 0 ≤ u → 0 < width → u+width ≤ L →
    width/10 ≤ h → 8*h ≤ width → H = 1/width+variation φ u (u+width) →
    H ≤ exp (n^2) → 25 ≤ N → N ≤ n → (4100*A)*exp (-N) ≤ 1/1000 →
    ∀ z : ℂ, ‖z‖ = 1 → energy φ h z ≤ A*(4100*exp (-N)*h^2) →
    let d := deriv φ (u+2*h)
    let G := fun y => w (φ y-d*y)
    ∀ v ∈ Set.Icc 0 (exp (-2*n^2)),
      (∫ y in Set.Icc 0 (L-v), ‖G (y+v)-1*G y‖^2) ≤ Q*exp (-N) := by
  obtain ⟨P,hP,cy1⟩ := Conjectures.TriangleLogSaving.Cy1
  obtain ⟨Z,hZ,cy2⟩ := Conjectures.TriangleLogSaving.Cy2
  refine ⟨Z*(4100*A+(10*P)^2),by positivity,?_⟩
  intro φ hc u width h H N n hu hw he hh hh' hH hH' hn hn' hs z hz hez d G v hv
  have hp : 0 < h := by linarith
  have hh1 : h ≤ 1 := by linarith [lhi]
  have hvp := vpos φ u (u+width)
  have hH1 : 1/width ≤ H := by linarith
  have hHp := (show 0 < 1/width by positivity).trans_le hH1
  have eh : energy φ h z ≤ (4100*A*exp (-N))*h^2 := by linarith only [hez]
  have ct := hc.continuous
  have en : (∫ t in Set.Icc u (u+7*h), inc φ h z t) ≤ h/1000 := by
    have sub : Set.Icc u (u+7*h) ⊆ Set.Icc 0 (L-h) := Set.Icc_subset_Icc hu (by linarith)
    have ci : Continuous (inc φ h z) := by unfold inc w; fun_prop
    apply le_trans _ (eh.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg h)).trans ?_))
    · exact setIntegral_mono_set ci.integrableOn_Icc
        (Filter.Eventually.of_forall fun t => sq_nonneg _) (Filter.Eventually.of_forall sub)
    · nlinarith
  have hd (x : ℝ) (hx : x ∈ Set.Icc (u+2*h) (u+2*h+4*h)) : |deriv φ x-d| ≤ 10*P*H := by
    apply (cy1 u h φ hp hc ⟨z,hz,en⟩ x ⟨hx.1,by linarith [hx.2]⟩ (u+2*h)
      ⟨le_rfl,by linarith⟩).trans
    have hi : 1/h ≤ 10/width := (div_le_div_iff₀ hp hw).mpr (by linarith)
    rw [show 10/width = 10*(1/width) by ring] at hi
    have hvv := vmono φ hc (a := u) (show u+8*h ≤ u+width by linarith)
    change P*(1/h+variation φ u (u+8*h)) ≤ _
    rw [show 10*P*H = P*(10*H) by ring]
    apply mul_le_mul_of_nonneg_left _ hP.le
    linarith only [hi,hvv,hvp,hH]
  let F := fun x => w (φ x)
  have cf : Continuous F := by unfold F w; fun_prop
  have eq : (fun y => F y*w (-d*y)) = G := by
    funext y
    unfold G F
    rw [sub_eq_add_neg,neg_mul,w_add]
  have ec : (∫ y in Set.Icc 0 (L-h), ‖F (y+h)-z*F y‖^2) = energy φ h z := by
    simpa only [zero_mul,neg_zero,sub_zero,show w 0 = 1 by simp [w],mul_one] using dephase φ h 0 z
  obtain ⟨hv1,hv2⟩ := local_scale hh hw hH1 hH' hn hn' hv.1 hv.2
  have main := cy2 F cf (fun _ _ => unit_w _) (u+2*h) h (10*P*H) d (by linarith)
    hp (by unfold L at he; linarith only [hh',he,hp]) (by positivity)
  let E := fun (f : ℝ → ℂ) (s : ℝ) (r : ℂ) =>
    ∫ t in Set.Icc 0 (L-s), ‖f (t+s)-r*f t‖^2
  change (∀ x ∈ Set.Icc (u+2*h) (u+2*h+4*h), ∀ y ∈ Set.Icc (u+2*h) (u+2*h+4*h),
    ‖(fun t => F t*w (-d*t)) x-(fun t => F t*w (-d*t)) y‖ ≤ 10*P*H*|x-y|) →
    ∀ r : ℂ, ‖r‖ = 1 → ∀ s ∈ Set.Icc (0:ℝ) h, E (fun t => F t*w (-d*t)) s 1 ≤
      Z*(E F h r/h^2+(10*P*H)^2*s^2) at main
  rw [eq] at main
  apply (main (local_lip hc hd) z hz v ⟨hv.1,hv1⟩).trans
  change E F h z = _ at ec
  rw [ec,mul_assoc Z]
  apply mul_le_mul_of_nonneg_left _ hZ.le
  linarith only [(div_le_iff₀ (sq_pos_of_pos hp)).mpr eh,
    mul_le_mul_of_nonneg_left hv2 (sq_nonneg (10*P))]

private lemma grow {X : ℕ} {N : ℕ} (hx : 0 < X) (hn : ⌈exp ((N:ℝ)^2)⌉₊ ≤ X) :
    (N:ℝ) ≤ √(log (X:ℝ)) := by
  have h := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have t := (Real.le_log_iff_exp_le (by positivity : 0 < (X:ℝ))).mpr h
  exact (Real.le_sqrt (by positivity) (show 0 ≤ log (X:ℝ) by linarith [sq_nonneg (N:ℝ)])).mpr t


private lemma summed {C A Q n N : ℝ} (hc : 0 < C) (ha : 0 < A)
    (hn : 25 ≤ N) (hn' : N ≤ n) :
    C*(exp (12*n)*(A*(5*exp (-13*n)))+Q*exp (-N)+exp (-4*n)) ≤
      C*(5*A+Q+1)*exp (-N) := by
  have eq : exp (12*n)*(A*(5*exp (-13*n))) = 5*A*exp (-n) := by
    rw [show -n = 12*n+ -13*n by ring,exp_add]
    ring
  rw [eq,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [Real.exp_le_exp.mpr (by linarith : -4*n ≤ -N),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hn')) ha.le]

end
end LocalRecovery

open LocalRecovery

set_option maxHeartbeats 2100000 in

theorem Conjectures.TriangleLogSaving.Cy4 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
let V := fun (φ : ℝ → ℝ) (a b : ℝ) =>
 let f := iteratedDeriv 2 φ
 min (∫ t in Set.Icc a b, max 0 (f t)) (∫ t in Set.Icc a b, max 0 (-f t))
∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let t := fun k : ℕ => Real.log ((k:ℝ)/X)
∀ u w : ℝ, 0 ≤ u → 0 < w → u+w ≤ L →
 let H := 1/w + V φ u (u+w)
 let M := (∑ k ∈ R X, ‖a k - e (φ (t k))‖^2) / (X:ℝ)
 M ≤ η * min (w^3) (Real.exp (-18*Real.sqrt (Real.log H))) →
∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
 (∑ k ∈ R X, ‖e (φ (t k))-e (b+σ*t k)‖^2) ≤ ε*X) := by
  intro e R' L' V ε he
  obtain ⟨M₀,_,cx4⟩ := Conjectures.TriangleLogSaving.Cx4 ε he
  obtain ⟨C,hC,N₁,hN₁,cx1⟩ := Conjectures.TriangleLogSaving.Cx1
  obtain ⟨A,hA,N₂,_,steps⟩ := one_step
  obtain ⟨B,hB,n₀,_,cy3⟩ := Conjectures.TriangleLogSaving.Cy3
  obtain ⟨Q,hQ,prop⟩ := propagate A hA
  let D := 4*C
  let K := B*(5*A+Q+1)
  let W := 40+5*D
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨n₁,asymp⟩ := asymptotic (C := K) (B := W) he
  obtain ⟨n₂,tiny⟩ := asymptotic (C := 41000*A) (B := 1) he
  let N := max 25 (max n₀ (max n₁ n₂))
  let T := max 100 (N+1)
  let η := exp (-18*((N:ℝ)+1))
  refine ⟨η,exp_pos _,max N₁ (max N₂ (max M₀ ⌈exp ((T:ℝ)^2)⌉₊)),hN₁.trans (le_max_left _ _),?_⟩
  intro X hX φ hc hφ a ha hm t' u width hu hw hew H M hbound
  have h₁ := (le_max_left _ _).trans hX
  have h₂ := (le_max_right _ _).trans hX
  have h₃ := (le_max_right _ _).trans h₂
  have h16 := hN₁.trans h₁
  have hx : 0 < X := by omega
  have xp : 0 < (X:ℝ) := by positivity
  let y := √(log (X:ℝ))
  have hs : (∑ k ∈ R X, ‖a k-w (φ (t X k))‖^2) ≤ X*M := by
    unfold M
    rw [mul_div_cancel₀ _ xp.ne']
    exact le_rfl
  by_cases hmx : M ≤ exp (-20*y)
  · exact cx4 X ((le_max_left _ _).trans h₃) φ hc hφ a ha hm
      (hs.trans (mul_le_mul_of_nonneg_left hmx xp.le))
  have hT : (T:ℝ) ≤ y := grow hx ((le_max_right _ _).trans h₃)
  have hy : 100 ≤ y := le_trans (by exact_mod_cast (show 100 ≤ T from le_max_left _ _)) hT
  have hy' : (N:ℝ)+1 ≤ y := le_trans (by exact_mod_cast (show N+1 ≤ T from le_max_right _ _)) hT
  change u+width ≤ L at hew
  have hw' : width ≤ 1/4 := by linarith [lhi]
  have hH : 1/width ≤ H := le_add_of_nonneg_right (vpos φ u (u+width))
  have hH1 : 1 ≤ H := le_trans ((le_div_iff₀ hw).mpr (by linarith)) hH
  let n := N+⌈√(log H)⌉₊
  have hn : N ≤ n := Nat.le_add_right _ _
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 25 ≤ (N:ℝ) := by exact_mod_cast (show 25 ≤ N from le_max_left _ _)
  have hn25 := hN.trans hnn
  obtain ⟨hsmall,hW,hend⟩ := asymp N (by unfold N; omega)
  have hA' : (4100*A)*exp (-(N:ℝ)) ≤ 1/1000 := by
    linarith only [(tiny N (by unfold N; omega)).1]
  obtain ⟨hM,hx1,hwlo,hx2,hH2,heta⟩ := bounds (M := M) (n := n)
    (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X from hx)) (show y = √(log (X:ℝ)) from rfl)
    hN hy hw hH1 (lt_of_not_ge hmx) hbound
    (by unfold n; rw [Nat.cast_add]; exact add_le_add_right (Nat.le_ceil _) _)
    (by unfold n; rw [Nat.cast_add]; linarith only [Nat.ceil_lt_add_one (sqrt_nonneg (log H))])
  obtain ⟨k,hk,hkx,hk10,hk8,hlo,hhi⟩ := mesh hy hx2 hw hw' hwlo
  let r := log (1+1/(k:ℝ))
  have hr : width/10 ≤ r := hlo
  have hr' : 8*r ≤ width := hhi
  obtain ⟨z,hz,hstep⟩ := steps X ((le_max_left _ _).trans h₂) φ hc hφ a ha hm M hs k hk hkx
  have kp : 0 < k := by omega
  have hcost := local_cost hy hx2 hy' hw hwlo hr (show 0 < (k:ℝ) by positivity) hk10 hk8
    (hbound.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le))
  have hez : energy φ r z ≤ A*(4100*exp (-(N:ℝ))*r^2) :=
    hstep.trans (mul_le_mul_of_nonneg_left (hcost.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heta (by norm_num)) (sq_nonneg r))) hA.le)
  have short := prop φ hc u width r H N n hu hw hew hr hr' rfl hH2 hN hnn hA' z hz hez
  let d := deriv φ (u+2*r)
  let G := fun y => w (φ y-d*y)
  have decay := Real.exp_le_exp.mpr (neg_le_neg hnn)
  have dev (s : ℝ) (hs' : s ∈ Set.Icc 0 L) :
      |deriv φ s-deriv φ 0| ≤ 2*C*X*exp (-(N:ℝ)) := by
    apply (cx1 X h₁ φ hc hφ a ha hm s hs').trans
    have h := limit_slope hn25 hx1 (show 0 ≤ M by unfold M; positivity) hM
    apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left decay (by norm_num)))
      (show 0 ≤ C*X by positivity)).trans
    exact le_of_eq (by ring)
  have hd : |d-deriv φ 0| ≤ 2*C*X*exp (-(N:ℝ)) := dev (u+2*r) ⟨by linarith,by linarith⟩
  have hder (s : ℝ) (hs' : s ∈ Set.Icc 0 L) : |deriv φ s-d| ≤ D*X*exp (-(N:ℝ)) := by
    apply (abs_sub_le (deriv φ s) (deriv φ 0) d).trans
    rw [abs_sub_comm _ d]
    unfold D
    linarith only [dev s hs',hd]
  have gl := local_lip hc hder
  have cg : Continuous G := by
    have h := hc.continuous
    unfold G w
    fun_prop
  have gu (u : ℝ) (_ : u ∈ Set.Icc 0 L) : ‖G u‖ = 1 := unit_w _
  let J := ⌈exp (4*(n:ℝ))⌉₊
  have shifts (j : ℕ) (hj : j ∈ Finset.Icc J (J+n)) :
      let h := log (1+1/(j:ℝ))
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ u in Set.Icc 0 (L-h), ‖G (u+h)-z*G u‖^2) ≤
        A*(5*exp (-13*(n:ℝ))) := by
    intro h
    have hlo : exp (4*(n:ℝ)) ≤ j :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Icc.mp hj).1)
    have hhi : (j:ℝ) ≤ exp (4*(n:ℝ))+1+n := by
      have h1 : (j:ℝ) ≤ (J:ℝ)+n := by exact_mod_cast (mem_Icc.mp hj).2
      exact h1.trans (add_le_add_left (Nat.ceil_lt_add_one (exp_pos _).le).le _)
    obtain ⟨hj₈,hj₁,hj₂⟩ := jrange hn25 hx1 hlo hhi
    have h8 : 8 ≤ j := by exact_mod_cast hj₈
    have jp : 0 < j := by omega
    obtain ⟨ζ,hζ,heζ⟩ := steps X ((le_max_left _ _).trans h₂) φ hc hφ a ha hm M hs j h8 hj₂
    refine ⟨ζ*w (-d*h),by rw [norm_mul,hζ,unit_w,one_mul],?_⟩
    rw [show (∫ u in Set.Icc 0 (L-h), ‖G (u+h)-ζ*w (-d*h)*G u‖^2) = energy φ h ζ
      from dephase φ h d ζ]
    exact heζ.trans (mul_le_mul_of_nonneg_left
      (numerical hn25 hx1 (by positivity : 0 < (j:ℝ)) hj₁ hM) hA.le)
  obtain ⟨σ,b,herr⟩ := cy3 n (by unfold N at hn; omega) G cg gu
    (A*(5*exp (-13*(n:ℝ)))) (Q*exp (-(N:ℝ))) (by positivity) (by positivity)
    shifts short
  have hE : (∫ x in Set.Icc 0 L, ‖G x-w (b+σ*x)‖^2) ≤ K*exp (-(N:ℝ)) :=
    herr.trans (summed hB hA hN hnn)
  have hσ := frequency cg (by positivity) gl (hE.trans hsmall)
  have hspace := (space hn25 hx1).1.trans (mul_le_mul_of_nonneg_left decay xp.le)
  have hwlim : 40+5*(D*X*exp (-(N:ℝ))) ≤ W*exp (-(N:ℝ))*X := by
    unfold W
    linarith only [hspace]
  refine ⟨d+σ,b,?_,?_⟩
  · apply (abs_sub_le (d+σ) d (deriv φ 0)).trans
    rw [add_sub_cancel_left]
    have hd' : |d-deriv φ 0| ≤ D*X*exp (-(N:ℝ)) := by
      unfold D
      linarith only [hd,abs_nonneg (d-deriv φ 0)]
    linarith only [hσ,hd',hwlim,mul_le_mul_of_nonneg_right hW xp.le]
  · change (∑ k ∈ R X, ‖w (φ (t X k))-w (b+(d+σ)*t X k)‖^2) ≤ ε*X
    simp only [restore]
    apply (div_le_iff₀ xp).mp
    apply (back h16 cg (by positivity) gl hσ hE).trans
    refine le_trans ?_ hend
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ xp).mpr hwlim) 2) _) (by norm_num)
