import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open Real Finset MeasureTheory
namespace PhaseInterp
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

private lemma mvt {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y H : ℝ}
    (hx : x ∈ Set.Icc 0 H) (hy : y ∈ Set.Icc 0 H) :
    ∃ c ∈ Set.Icc 0 H, |c-x| ≤ |y-x| ∧ |f y-f x| = |deriv f c| * |y-x| := by
  have aux {x y : ℝ} (ha : x < y) :
      ∃ c ∈ Set.Ioo x y, |f y-f x| = |deriv f c| * |y-x| := by
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f ha hf.continuous.continuousOn
      hf.differentiableOn
    exact ⟨c,hc,by rw [← abs_mul, (eq_div_iff (sub_ne_zero.mpr ha.ne')).mp he]⟩
  rcases lt_trichotomy x y with hl|rfl|hg
  · obtain ⟨c,⟨h1,h2⟩,he⟩ := aux hl
    exact ⟨c,⟨hx.1.trans h1.le,h2.le.trans hy.2⟩,by
      rw [abs_of_pos (sub_pos.mpr h1),abs_of_pos (sub_pos.mpr hl)]; linarith,he⟩
  · exact ⟨x,hx,by simp⟩
  · obtain ⟨c,⟨h1,h2⟩,he⟩ := aux hg
    rw [abs_sub_comm (f x),abs_sub_comm x] at he
    exact ⟨c,⟨hy.1.trans h1.le,h2.le.trans hx.2⟩,by
      rw [abs_of_neg (sub_neg.mpr h2),abs_of_neg (sub_neg.mpr hg)]; linarith,he⟩

private lemma control {φ : ℝ → ℝ} {L h X : ℝ} (hc : ContDiff ℝ 2 φ)
    (hφ : ∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π * X)
    (hh : 0 ≤ h) (hX : 0 ≤ X) :
    let D := fun t => φ (t+h)-φ t
    Differentiable ℝ D ∧
    (∀ x ∈ Set.Icc 0 (L-h), |deriv D x| ≤ π*X*h) ∧
    (∀ x ∈ Set.Icc 0 (L-h), ∀ y ∈ Set.Icc 0 (L-h),
      |deriv D y - deriv D x| ≤ 8*X*|y-x|) := by
  intro D
  have hd := hc.differentiable (by norm_num)
  have hu : Differentiable ℝ (fun t => φ (t+h)) :=
    hd.comp (differentiable_id.add_const h)
  have de (x : ℝ) : deriv D x = deriv φ (x+h)-deriv φ x := by
    unfold D
    rw [deriv_fun_sub (hu x) (hd x),deriv_comp_add_const]
  have aux {x y : ℝ} (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L) :
      |deriv φ y - deriv φ x| ≤ π*X*|y-x| := by
    have hd' : Differentiable ℝ (deriv φ) :=
      (ContDiff.deriv' (n := 1) (hc.of_le (by norm_num)) : ContDiff ℝ 1 (deriv φ)).differentiable (by norm_num)
    obtain ⟨c,hc',_,he⟩ := mvt hd' hx hy
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hφ c hc'
  have lo (x : ℝ) (hx : x ∈ Set.Icc 0 (L-h)) : x ∈ Set.Icc 0 L :=
    ⟨hx.1,by linarith [hx.2]⟩
  have hi (x : ℝ) (hx : x ∈ Set.Icc 0 (L-h)) : x+h ∈ Set.Icc 0 L :=
    ⟨add_nonneg hx.1 hh,by linarith [hx.2]⟩
  refine ⟨hu.sub hd,?_,?_⟩
  · intro x hx
    rw [de]
    simpa only [add_sub_cancel_left,abs_of_nonneg hh] using aux (lo x hx) (hi x hx)
  · intro x hx y hy
    rw [de,de,sub_sub_sub_comm]
    have hb := aux (hi x hx) (hi y hy)
    rw [add_sub_add_right_eq_sub] at hb
    have hp := mul_le_mul_of_nonneg_right pi_lt_four.le (show 0 ≤ X*|y-x| by positivity)
    exact (abs_sub _ _).trans (by linarith only [hb,aux (lo x hx) (lo y hy),hp])

private lemma interpolate {D : ℝ → ℝ} {H X s : ℝ} (hs : 0 < s) (hX : 0 < X)
    (hd : Differentiable ℝ D)
    (hd₁ : ∀ x ∈ Set.Icc 0 H, |deriv D x| * s ≤ π)
    (hd₂ : ∀ x ∈ Set.Icc 0 H, ∀ y ∈ Set.Icc 0 H, |deriv D y - deriv D x| ≤ 8*X*|y-x|)
    {a b t : ℝ} (ha : a ∈ Set.Icc 0 H) (hb : b ∈ Set.Icc 0 H) (ht : t ∈ Set.Icc 0 H)
    (hab : s/2 ≤ b-a) (hab' : b-a ≤ s) (hta : |t-a| ≤ 2*s) (z : ℂ) :
    ‖w (D t)-z‖^2 ≤ 10000*(‖w (D a)-z‖^2+‖w (D b)-z‖^2+(X*s^2)^2) := by
  obtain ⟨c,hc,hca,hc'⟩ := mvt hd ha hb
  obtain ⟨d,hh,hda,hh'⟩ := mvt hd ha ht
  rw [abs_of_pos (show 0 < b-a by linarith)] at hca hc'
  have hbd : |D b-D a| ≤ π := hc'.le.trans
    ((mul_le_mul_of_nonneg_left hab' (abs_nonneg _)).trans (hd₁ c hc))
  have harc := (arc _ _ hbd).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (w (D b)) z (w (D a)))
      (by norm_num : (0:ℝ) ≤ 2))
  rw [norm_sub_rev z] at harc
  have hdc : |d-c| ≤ 3*s := by
    have h := abs_sub_le d a c
    rw [abs_sub_comm a] at h
    linarith
  have slope := (hd₂ c hc d hh).trans (mul_le_mul_of_nonneg_left hdc
    (show 0 ≤ 8*X by positivity))
  have hdt : |D t-D a| ≤ 8*(‖w (D b)-z‖+‖w (D a)-z‖)+48*(X*s^2) := by
    have h1 : |deriv D d| ≤ |deriv D d - deriv D c| + |deriv D c| :=
      (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))
    rw [hh']
    apply (mul_le_mul_of_nonneg_left hta (abs_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right (h1.trans (add_le_add_left slope _)) hs.le,
      mul_le_mul_of_nonneg_left hab (abs_nonneg (deriv D c)), hc',harc]
  have he : ‖w (D t)-w (D a)‖ ≤ |D t-D a| := by
    rw [chord,w,← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hfinal := (norm_sub_le_norm_sub_add_norm_sub (w (D t)) (w (D a)) z).trans
    (add_le_add_left (he.trans hdt) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hfinal 2).trans
  generalize ‖w (D a)-z‖ = u
  generalize ‖w (D b)-z‖ = v
  generalize X*s^2 = r
  nlinarith only [sq_nonneg (9*u-8*v),sq_nonneg (9*u-48*r),sq_nonneg (8*v-48*r),
    sq_nonneg u,sq_nonneg v,sq_nonneg r]

private lemma cover {F : ℝ → ℝ} (hF : Continuous F) (H s : ℝ) (hs : 0 < s)
    (G : Finset ℕ) (u W : ℕ → ℝ) (hw : ∀ i, 0 ≤ W i)
    (h : ∀ t ∈ Set.Icc 0 H, ∃ i ∈ G, |t-u i| ≤ 2*s ∧ F t ≤ W i) :
    (∫ t in Set.Icc 0 H, F t) ≤ 4*s * ∑ i ∈ G, W i := by
  let J := Set.Icc 0 H
  let U (i : ℕ) := Set.Icc (u i-2*s) (u i+2*s)
  let f (i : ℕ) := (U i).indicator (fun _ => W i)
  have hi (i : ℕ) (_ : i ∈ G) : Integrable (f i) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr continuous_const.integrableOn_Icc
  have hn (t : ℝ) (i : ℕ) (_ : i ∈ G) : 0 ≤ f i t :=
    Set.indicator_nonneg (fun _ _ => hw i) _
  rw [← integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ t, ∑ i ∈ G, f i t := by
      apply integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr hF.integrableOn_Icc)
        (integrable_finsetSum _ hi)
      intro t
      by_cases ht : t ∈ J
      · obtain ⟨i,hg,hu,hb⟩ := h t ht
        have hm : t ∈ U i := by
          obtain ⟨a,b⟩ := abs_le.mp hu
          exact ⟨by linarith,by linarith⟩
        rw [Set.indicator_of_mem ht]
        exact hb.trans ((show W i ≤ f i t by simp only [f, Set.indicator_of_mem hm, le_refl]).trans (single_le_sum (hn t) hg))
      · rw [Set.indicator_of_notMem ht]
        exact sum_nonneg (hn t)
    _ = _ := by
      rw [integral_finsetSum _ hi,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      unfold f U
      rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
        smul_eq_mul,max_eq_left (by linarith)]
      ring

private lemma log_error {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |log (x/a)-log (y/a)| ≤ |x-y| / a := by
  have aux {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
      log (x/a)-log (y/a) ≤ |x-y| / a := by
    have xp := ha.trans_le hx
    have yp := ha.trans_le hy
    rw [log_div xp.ne' ha.ne', log_div yp.ne' ha.ne', sub_sub_sub_cancel_right,
      ← log_div xp.ne' yp.ne']
    refine (log_le_sub_one_of_pos (div_pos xp yp)).trans ?_
    rw [div_sub_one yp.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) ha hy
  exact abs_sub_le_iff.mpr ⟨aux hx hy, by rw [abs_sub_comm x y]; exact aux hy hx⟩

private lemma neighbor {A B y : ℝ} (ha : 1 ≤ A) (hb : A+3 ≤ B)
    (hy : A ≤ y) (hy' : y ≤ B) :
    ∃ m : ℕ, A ≤ (m:ℝ) ∧ (m:ℝ)+1 ≤ B ∧ |y-m| ≤ 2 := by
  let m := max (⌊A⌋₊+1) (min ⌊y⌋₊ (⌊B⌋₊-1))
  have h : (1:ℕ) ≤ ⌊B⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine ⟨m,?_⟩
  unfold m
  rw [Nat.cast_max,Nat.cast_min,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
  have h1 := Nat.floor_le (show 0 ≤ A by linarith)
  have h2 := Nat.floor_le (show 0 ≤ y by linarith)
  have h3 := Nat.floor_le (show 0 ≤ B by linarith)
  have h4 := Nat.lt_floor_add_one A
  have h5 := Nat.lt_floor_add_one y
  have h6 := Nat.lt_floor_add_one B
  rw [abs_le]
  rcases le_total (⌊y⌋₊:ℝ) ((⌊B⌋₊:ℝ)-1) with h|h
  · rw [min_eq_left h]
    rcases le_total ((⌊A⌋₊:ℝ)+1) (⌊y⌋₊:ℝ) with h'|h'
    · rw [max_eq_right h']; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rw [max_eq_left h']; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [min_eq_right h,max_eq_right (by linarith)]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private lemma geometry {A B H : ℝ} (ha : 1 ≤ A) (hb : A+3 ≤ B)
    (hb' : B ≤ 2*A) (he : B = exp H * A)
    (I : Finset ℕ) (hI : ∀ m, m ∈ I ↔ A ≤ (m:ℝ) ∧ (m:ℝ) ≤ B) :
    let u := fun m : ℕ => log ((m:ℝ)/A)
    (∀ m ∈ I, u m ∈ Set.Icc 0 H) ∧
    (∀ m ∈ I, m+1 ∈ I → 1/A/2 ≤ u (m+1) - u m ∧ u (m+1) - u m ≤ 1/A) ∧
    ∀ t ∈ Set.Icc 0 H, ∃ m ∈ I, m+1 ∈ I ∧ |t-u m| ≤ 2*(1/A) := by
  intro u
  have ap : 0 < A := by linarith
  refine ⟨?_,?_,?_⟩
  · intro m hm
    obtain ⟨hm1,hm2⟩ := (hI _).mp hm
    exact ⟨Real.log_nonneg ((one_le_div ap).mpr hm1),
      (Real.log_le_iff_le_exp (div_pos (ap.trans_le hm1) ap)).mpr
        ((div_le_iff₀ ap).mpr (hm2.trans he.le))⟩
  · intro m hm hn
    obtain ⟨hm1,_⟩ := (hI _).mp hm
    obtain ⟨hn1,hn2⟩ := (hI _).mp hn
    have mp := ap.trans_le hm1
    have np := ap.trans_le hn1
    constructor
    · unfold u
      rw [log_div np.ne' ap.ne', log_div mp.ne' ap.ne',sub_sub_sub_cancel_right,
        ← log_div np.ne' mp.ne']
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos np mp))
      rw [inv_div]
      push_cast at hn2 np ⊢
      field_simp
      linarith
    · exact (le_abs_self _).trans ((log_error ap hn1 hm1).trans (by
        simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one,le_refl]))
  · intro t ht
    have hl : A ≤ exp t * A := le_mul_of_one_le_left ap.le (Real.one_le_exp_iff.mpr ht.1)
    have hh : exp t * A ≤ B := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.2) ap.le).trans he.ge
    obtain ⟨m,h1,h2,h3⟩ := neighbor ha hb hl hh
    refine ⟨m,(hI _).mpr ⟨h1,by linarith⟩,(hI _).mpr ?_,?_⟩
    · push_cast
      constructor <;> linarith
    · have h4 := log_error ap hl h1
      rw [mul_div_cancel_right₀ _ ap.ne',Real.log_exp] at h4
      exact h4.trans ((div_le_div_of_nonneg_right h3 ap.le).trans (by right; ring))

private lemma estimate {D : ℝ → ℝ} {H X A B : ℝ} (hX : 0 < X)
    (ha : 1 ≤ A) (hb : A+3 ≤ B) (hb' : B ≤ 2*A) (he : B = exp H * A)
    (I : Finset ℕ) (hI : ∀ m, m ∈ I ↔ A ≤ (m:ℝ) ∧ (m:ℝ) ≤ B)
    (hd : Differentiable ℝ D)
    (hd₁ : ∀ x ∈ Set.Icc 0 H, |deriv D x| * (1/A) ≤ π)
    (hd₂ : ∀ x ∈ Set.Icc 0 H, ∀ y ∈ Set.Icc 0 H, |deriv D y - deriv D x| ≤ 8*X*|y-x|)
    (z : ℂ) :
    (∫ t in Set.Icc 0 H, ‖w (D t)-z‖^2) ≤
    120000*((1/A)*(∑ m ∈ I, ‖w (D (log ((m:ℝ)/A)))-z‖^2) + (X*(1/A)^2)^2) := by
  let s := 1/A
  let u := fun m : ℕ => log ((m:ℝ)/A)
  let E := fun m : ℕ => ‖w (D (u m))-z‖^2
  let G := I.filter (fun m => m+1 ∈ I)
  let R := (X*s^2)^2
  let W := fun m => 10000*(E m+E (m+1)+R)
  have ap : 0 < A := by linarith
  have hs : 0 < s := by unfold s; positivity
  have er (m : ℕ) : 0 ≤ E m := sq_nonneg _
  have rr : 0 ≤ R := sq_nonneg _
  have ew (m : ℕ) : 0 ≤ W m := by unfold W; have := er m; have := er (m+1); positivity
  have hf : Continuous fun t => ‖w (D t)-z‖^2 := by
    have := hd.continuous
    unfold w
    fun_prop
  obtain ⟨dom,dif,all⟩ := geometry ha hb hb' he I hI
  apply (cover hf H s hs G u W ew ?_).trans
  · have h1 : ∑ m ∈ G, E m ≤ ∑ m ∈ I, E m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => er i)
    have h2 : ∑ m ∈ G, E (m+1) ≤ ∑ m ∈ I, E m := by
      refine sum_le_sum_of_injOn (fun m => m+1) (by intro a _ b _ he; exact Nat.succ.inj he) ?_
        (fun _ _ => le_rfl) (fun i _ _ => er i)
      intro b h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hm).2
    have cg : (G.card:ℝ) ≤ 3*A := by
      have hs' : G ⊆ range (⌊B⌋₊+1) := by
        intro m hm
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
          ((hI _).mp (mem_filter.mp hm).1).2))
      have h := card_le_card hs'
      rw [card_range] at h
      have h' : (G.card:ℝ) ≤ (⌊B⌋₊:ℝ)+1 := by exact_mod_cast h
      linarith [Nat.floor_le (show 0 ≤ B by linarith)]
    have cg' : s * G.card ≤ 3 := by
      unfold s
      rw [one_div, inv_mul_le_iff₀ ap]
      linarith
    change 4*s*(∑ m ∈ G, 10000*(E m+E (m+1)+R)) ≤ 120000*(s*(∑ m ∈ I,E m)+R)
    rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    have sn : 0 ≤ ∑ m ∈ I,E m := sum_nonneg fun i _ => er i
    linarith only [mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le,
      mul_le_mul_of_nonneg_right cg' rr, mul_nonneg hs.le sn]
  · intro t ht
    obtain ⟨m,hm,hn,htm⟩ := all t ht
    obtain ⟨h1,h2⟩ := dif m hm hn
    exact ⟨m,mem_filter.mpr ⟨hm,hn⟩,htm,
      interpolate hs hX hd hd₁ hd₂ (dom m hm) (dom _ hn) ht h1 h2 htm z⟩

end
end PhaseInterp
open PhaseInterp
set_option maxHeartbeats 800000 in

theorem Conjectures.TriangleLogSaving.Cx2 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∃ C : ℝ, 0 < C ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
∀ j : ℕ, 8 ≤ j → (j:ℝ)^2 ≤ X →
let h := Real.log (1+1/(j:ℝ))
let D := fun t : ℝ => φ (t+h) - φ t
let I := (Finset.range (X+1)).filter (fun m => j*m ∈ R X ∧ (j+1)*m ∈ R X)
∀ z : ℂ, ‖z‖ = 1 →
let A := (∑ m ∈ I, ‖e (D (Real.log (((j*m:ℕ):ℝ)/X))) - z‖^2)
(∫ t in Set.Icc 0 (L-h), ‖e (D t)-z‖^2) ≤
 C*((j:ℝ)*A/X + (j:ℝ)^4/(X:ℝ)^2)) := by
  intro e R L
  refine ⟨120000, by norm_num,10000, by decide,?_⟩
  intro X hX φ hc hφ j hj hj₂ h D I z _ A
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have jp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have je : 8 ≤ (j:ℝ) := by exact_mod_cast hj
  let a : ℝ := X/(j:ℝ)
  let b : ℝ := (5*(X:ℝ)/4)/(j+1)
  have hbig : 100 ≤ a := by
    apply (le_div_iff₀ jp).mpr
    have xbig : 10000 ≤ (X:ℝ) := by exact_mod_cast hX
    rcases le_total (j:ℝ) 100 with h1 | h1
    · linarith
    · nlinarith
  have ha : 1 ≤ a := by linarith
  have hmul : a*j = (X:ℝ) := div_mul_cancel₀ _ jp.ne'
  have hb : a+3 ≤ b := by
    apply (le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
    nlinarith only [hbig,je,hmul,mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr je)]
  have hu : b ≤ 2*a := by
    apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
    linarith
  have he : b = Real.exp (L-h)*a := by
    unfold L h a b
    rw [Real.exp_sub,Real.exp_log (by norm_num),Real.exp_log (by positivity)]
    field_simp
  have hi : ∀ m : ℕ, m ∈ I ↔ a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b := by
    intro m
    have h1 : a ≤ (m:ℝ) ↔ X ≤ j*m := by
      unfold a
      rw [div_le_iff₀ jp,mul_comm]
      norm_cast
    have h2 : (m:ℝ) ≤ b ↔ 4*((j+1)*m) ≤ 5*X := by
      unfold b
      rw [le_div_iff₀ (by positivity),le_div_iff₀ (by norm_num),
        mul_comm (m:ℝ),mul_comm _ (4:ℝ)]
      norm_cast
    rw [h1,h2]
    simp only [I,R,mem_filter,mem_range,mem_Icc]
    have h3 : m ≤ j*m := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Nat.add_mul,one_mul]
    omega
  have hh : 0 ≤ h := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  obtain ⟨hd,hd₁,hd₂⟩ := control hc hφ hh xp.le
  have s : 1/a = (j:ℝ)/X := by unfold a; rw [one_div,inv_div]
  have hder : ∀ t ∈ Set.Icc 0 (L-h), |deriv D t| * (1/a) ≤ Real.pi := by
    intro t ht
    have h' : h ≤ 1/(j:ℝ) := by
      unfold h
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(j:ℝ) by positivity)]
    rw [s]
    apply (mul_le_mul_of_nonneg_right (hd₁ t ht) (by positivity : 0 ≤ (j:ℝ)/X)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'
      (show 0 ≤ Real.pi * X by positivity)) (show 0 ≤ (j:ℝ)/X by positivity)).trans
    right
    field_simp
  have hE := estimate xp ha hb hu he I hi hd hder hd₂ z
  apply hE.trans
  have hA : (∑ m ∈ I, ‖w (D (log ((m:ℝ)/a)))-z‖^2) = A := by
    apply sum_congr rfl
    intro m _
    rw [show (m:ℝ)/a = ((j*m:ℕ):ℝ)/X by unfold a; push_cast; field_simp]
    rfl
  rw [hA,s]
  right
  field_simp
