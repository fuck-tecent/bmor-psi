import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Real Finset
namespace SlopeRecovery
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


private lemma geometry {A B H : ℝ} (ha : 1 ≤ A)
    (hb' : B ≤ 2*A) (he : B = exp H * A)
    (I : Finset ℕ) (hI : ∀ m, m ∈ I ↔ A ≤ (m:ℝ) ∧ (m:ℝ) ≤ B) :
    let u := fun m : ℕ => log ((m:ℝ)/A)
    (∀ m ∈ I, u m ∈ Set.Icc 0 H) ∧
    (∀ m ∈ I, m+1 ∈ I → 1/A/2 ≤ u (m+1) - u m ∧ u (m+1) - u m ≤ 1/A) := by
  intro u
  have ap : 0 < A := by linarith
  refine ⟨?_,?_⟩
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

private lemma block {A B y r : ℝ} (ha : 0 < A) (hb : A+8*r ≤ B)
    (hr : 1 ≤ r) (hy : A ≤ y) (hy' : y ≤ B) :
    ∃ S : Finset ℕ, r ≤ S.card ∧
      ∀ m ∈ S, A ≤ (m:ℝ) ∧ (m:ℝ)+1 ≤ B ∧ |y-m| ≤ 4*r := by
  let a := min y (B-4*r)
  have al : A ≤ a := le_min hy (by linarith)
  have au : a+4*r ≤ B := by linarith [min_le_right y (B-4*r)]
  have yl : a ≤ y := min_le_left _ _
  have yu : y ≤ a+4*r := by
    unfold a
    rcases le_total y (B-4*r) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let b := a+4*r-1
  have ab : a ≤ b := by unfold b; linarith
  have ap := ha.trans_le al
  refine ⟨Ioc ⌊a⌋₊ ⌊b⌋₊,?_,?_⟩
  · rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono ab)]
    have h1 := Nat.lt_floor_add_one b
    unfold b at *
    linarith [Nat.floor_le ap.le]
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    have h3 := (Nat.floor_lt ap.le).mp h1
    have h4 := (Nat.le_floor_iff (ap.le.trans ab)).mp h2
    unfold b at h4
    exact ⟨al.trans h3.le,by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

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

private lemma choose_small {S I : Finset ℕ} {E F : ℕ → ℝ} (M d X : ℝ)
    (hd : 0 < d) (hx : 0 < X) (hc : X*d^3 ≤ S.card) (hm : M ≤ d^5)
    (sumE : ∑ i ∈ I,E i^2 ≤ X*M) (sumF : ∑ i ∈ I,F i^2 ≤ X*M)
    (sub : ∀ m ∈ S, m ∈ I ∧ m+1 ∈ I) :
    ∃ m ∈ S, E m + F m + (E (m+1)+F (m+1)) ≤ 4*d := by
  have aux (g : ℕ → ℝ) (hg : ∑ i ∈ I,g i^2 ≤ X*M) :
      ∑ i ∈ S, (g i^2 + g (i+1)^2) ≤ 2*(X*M) := by
    have h₁ : ∑ i ∈ S, g i^2 ≤ ∑ i ∈ I,g i^2 :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => (sub i hi).1) (fun i _ _ => sq_nonneg _)
    have h₂ : ∑ i ∈ S, g (i+1)^2 ≤ ∑ i ∈ I,g i^2 := by
      refine sum_le_sum_of_injOn (fun m => m+1) (fun _ _ _ _ h => Nat.succ.inj h)
        ?_ (fun _ _ => le_rfl) (fun i _ _ => sq_nonneg _)
      intro j hj
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
      exact (sub m hm).2
    rw [sum_add_distrib]
    linarith only [h₁,h₂,hg]
  by_contra! h
  have ne : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < S.card from lt_of_lt_of_le (by positivity) hc))
  have ht : ∑ _i ∈ S, 4*d^2 < ∑ i ∈ S, ((E i^2 + E (i+1)^2) + (F i^2 + F (i+1)^2)) := by
    apply sum_lt_sum_of_nonempty ne
    intro i hi
    have h' := h i hi
    nlinarith only [pow_lt_pow_left₀ h' (by positivity) (by decide : (2:ℕ) ≠ 0),
      sq_nonneg (E i-F i),sq_nonneg (E (i+1)-F (i+1)),
      sq_nonneg (E i+F i-(E (i+1)+F (i+1)))]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at ht
  linarith only [ht,aux E sumE,aux F sumF,mul_le_mul_of_nonneg_right hc (sq_nonneg d),
    mul_le_mul_of_nonneg_left hm hx.le]

private lemma single {D : ℝ → ℝ} {H X A d : ℝ} (hx : 0 < X) (ha : 0 < A)
    (hd : 0 < d) (hab : A ≤ 2*X*d) (ha' : 1/A ≤ d^2)
    (diff : Differentiable ℝ D)
    (hd₁ : ∀ x ∈ Set.Icc 0 H, |deriv D x| * (1/A) ≤ π)
    (hd₂ : ∀ x ∈ Set.Icc 0 H, ∀ y ∈ Set.Icc 0 H, |deriv D y - deriv D x| ≤ 8*X*|y-x|)
    {a b t : ℝ} (ha₀ : a ∈ Set.Icc 0 H) (hb₀ : b ∈ Set.Icc 0 H)
    (ht : t ∈ Set.Icc 0 H) (hs : 1/A/2 ≤ b-a) (hs' : b-a ≤ 1/A)
    (htm : |t-a| ≤ 4*d^2) (hw : ‖w (D b)-w (D a)‖ ≤ 4*d) :
    |deriv D t| ≤ 72*X*d^2 := by
  obtain ⟨c,hc,hca,hc'⟩ := mvt diff ha₀ hb₀
  have hp : 0 < 1/A/2 := by positivity
  rw [abs_of_pos (hp.trans_le hs)] at hca hc'
  have h₁ := hc'.le.trans ((mul_le_mul_of_nonneg_left hs' (abs_nonneg _)).trans (hd₁ c hc))
  have h₂ := arc _ _ h₁
  have hu : |deriv D c| * (1/A/2) ≤ 8*d := by
    linarith only [h₂,hw,hc',mul_le_mul_of_nonneg_left hs (abs_nonneg (deriv D c))]
  have hv : |deriv D c| ≤ 16*A*d := by
    field_simp at hu
    linarith
  have hd' : |t-c| ≤ 5*d^2 := by
    have h := abs_sub_le t a c
    rw [abs_sub_comm a] at h
    linarith
  have hp' := (hd₂ c hc t ht).trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  linarith only [abs_sub_abs_le_abs_sub (deriv D t) (deriv D c),hv,hp',
    mul_le_mul_of_nonneg_right hab hd.le]


private lemma sample {D : ℝ → ℝ} {H X A B d M : ℝ} (hx : 0 < X) (ha : 1 ≤ A)
    (hd : 0 < d) (hm : M ≤ d^5) (hab : A ≤ 2*X*d) (ha' : 1/A ≤ d^2)
    (hl : X*d ≤ A) (hb : A+8*(A*d^2) ≤ B) (hb' : B ≤ 2*A) (he : B = exp H*A)
    (I : Finset ℕ) (hI : ∀ m, m ∈ I ↔ A ≤ (m:ℝ) ∧ (m:ℝ) ≤ B)
    (diff : Differentiable ℝ D)
    (hd₁ : ∀ x ∈ Set.Icc 0 H, |deriv D x| * (1/A) ≤ π)
    (hd₂ : ∀ x ∈ Set.Icc 0 H, ∀ y ∈ Set.Icc 0 H, |deriv D y - deriv D x| ≤ 8*X*|y-x|)
    (E F : ℕ → ℝ) (z : ℂ) (sumE : ∑ i ∈ I,E i^2 ≤ X*M) (sumF : ∑ i ∈ I,F i^2 ≤ X*M)
    (err : ∀ m ∈ I, ‖w (D (log ((m:ℝ)/A))) - z‖ ≤ E m + F m) :
    ∀ t ∈ Set.Icc 0 H, |deriv D t| ≤ 72*X*d^2 := by
  intro t ht
  have ap : 0 < A := by linarith
  have h1 : 1 ≤ A*d^2 := by rw [mul_comm]; exact (div_le_iff₀ ap).mp ha'
  have az : A ≤ exp t*A := le_mul_of_one_le_left ap.le (Real.one_le_exp_iff.mpr ht.1)
  have bz : exp t*A ≤ B := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.2) ap.le).trans he.ge
  obtain ⟨S,hc,hs⟩ := block ap hb h1 az bz
  have sub (m : ℕ) (h : m ∈ S) : m ∈ I ∧ m+1 ∈ I := by
    obtain ⟨ha,hb,_⟩ := hs m h
    rw [hI,hI]
    push_cast
    exact ⟨⟨ha,by linarith⟩,by linarith,hb⟩
  have hl' : X*d^3 ≤ (S.card:ℝ) := by
    linarith only [hc,mul_le_mul_of_nonneg_right hl (sq_nonneg d)]
  obtain ⟨m,hm',hcost⟩ := choose_small M d X hd hx hl' hm sumE sumF sub
  obtain ⟨h0,h1⟩ := sub m hm'
  obtain ⟨hu,hv⟩ := geometry ha hb' he I hI
  obtain ⟨h2,h3⟩ := hv _ h0 h1
  refine single hx ap hd hab ha' diff hd₁ hd₂ (hu m h0) (hu _ h1) ht h2 h3 ?_ ?_
  · have hi := log_error ap az (hs m hm').1
    rw [mul_div_cancel_right₀ _ ap.ne',log_exp] at hi
    apply hi.trans
    rw [div_le_iff₀ ap]
    linarith only [(hs m hm').2.2]
  · let f (n : ℕ) := w (D (log ((n:ℝ)/A)))
    have h := norm_sub_le_norm_sub_add_norm_sub (f (m+1)) z (f m)
    rw [norm_sub_rev z] at h
    exact h.trans (by unfold f; linarith only [err m h0, err _ h1,hcost])

private lemma phase_mvt {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) {L X h x t : ℝ}
    (hφ : ∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π * X)
    (hx : 0 ≤ X) (hh : 0 < h) (ht : t ∈ Set.Icc 0 (L-h))
    (hu : t ≤ x) (hu' : x ≤ t+h) :
    |h*deriv φ x - (φ (t+h) - φ t)| ≤ 4*X*h^2 := by
  have hdiff := hc.differentiable (by norm_num)
  obtain ⟨c,⟨h1,h2⟩,he⟩ := exists_deriv_eq_slope φ (show t < t+h by linarith)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [add_sub_cancel_left,eq_div_iff hh.ne',mul_comm] at he
  have hd' : Differentiable ℝ (deriv φ) :=
    (ContDiff.deriv' (n := 1) (hc.of_le (by norm_num)) : ContDiff ℝ 1 (deriv φ)).differentiable (by norm_num)
  have hh1 : c ∈ Set.Icc 0 L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hh2 : x ∈ Set.Icc 0 L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨v,hv,_,h3⟩ := mvt hd' hh1 hh2
  have hv' : |deriv (deriv φ) v| ≤ π*X := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hφ v hv
  rw [← he,← mul_sub,abs_mul,abs_of_pos hh,h3]
  have hh3 : |x-c| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
  have ht' := mul_le_mul (hv'.trans (mul_le_mul_of_nonneg_right pi_lt_four.le hx)) hh3
    (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ht' hh.le).trans (by right; ring)

private lemma finish {φ : ℝ → ℝ} {L h d X : ℝ} (hc : ContDiff ℝ 2 φ)
    (hφ : ∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ π * X)
    (hx : 0 < X) (hd : 0 < d) (hh : d/2 ≤ h) (hh' : h ≤ 2*d)
    (hl : h ≤ L) (hl' : L ≤ 1)
    (diff : Differentiable ℝ (fun t => φ (t+h)-φ t))
    (hb : ∀ t ∈ Set.Icc 0 (L-h), |deriv (fun t => φ (t+h)-φ t) t| ≤ 72*X*d^2)
    (x : ℝ) (hx' : x ∈ Set.Icc 0 L) : |deriv φ x-deriv φ 0| ≤ 400*X*d := by
  let t := min x (L-h)
  have ht : t ∈ Set.Icc 0 (L-h) := ⟨le_min hx'.1 (by linarith),min_le_right _ _⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 (L-h) := ⟨le_rfl,by linarith⟩
  have hn : 0 < h := by linarith
  have hu : x ≤ t+h := by
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith [hx'.2])
  have hm := phase_mvt hc hφ hx.le hn ht (min_le_left _ _) hu
  have hm' := phase_mvt hc hφ hx.le hn h0 le_rfl (by linarith)
  obtain ⟨c,hc',_,he⟩ := mvt diff h0 ht
  have h₁ := (he.le.trans (mul_le_mul (hb c hc') (show |t-0| ≤ 1 by
    rw [sub_zero,abs_of_nonneg ht.1]; linarith [ht.2]) (abs_nonneg _) (by positivity)))
  have h₂ : |h*deriv φ x-h*deriv φ 0| ≤ 4*X*h^2+4*X*h^2+72*X*d^2 := by
    rw [abs_le] at hm hm' h₁ ⊢
    constructor <;> linarith only [hm.1,hm.2,hm'.1,hm'.2,h₁.1,h₁.2]
  rw [← mul_sub,abs_mul,abs_of_pos hn] at h₂
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [h₂,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hh' 2) hx.le,
    mul_le_mul_of_nonneg_right hh (abs_nonneg (deriv φ x-deriv φ 0)),mul_nonneg hx.le (sq_nonneg d)]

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

end
end SlopeRecovery
open SlopeRecovery

set_option maxHeartbeats 800000 in

theorem Conjectures.TriangleLogSaving.Cx1 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∃ C : ℝ, 0 < C ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let t := fun k : ℕ => Real.log ((k:ℝ)/X)
let M := (∑ k ∈ R X, ‖a k - e (φ (t k))‖^2) / (X:ℝ)
∀ u ∈ Set.Icc 0 L, |deriv φ u - deriv φ 0| ≤
 C*X*(M^(1/5:ℝ) + (X:ℝ)^(-(1/3:ℝ)))) := by
  intro e R L
  refine ⟨400,by norm_num,16,le_rfl,?_⟩
  intro X hX φ hc hφ α hα hm t M u hu
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  let f := fun k => ‖α k - e (φ (t k))‖
  have mp : 0 ≤ M := by unfold M; positivity
  let d : ℝ := M^(1/5:ℝ) + (X:ℝ)^(-(1/3:ℝ))
  have dp : 0 < d := by unfold d; positivity
  have dm : M ≤ d^5 := by
    have he : (M^(1/5:ℝ))^5 = M := by
      rw [← Real.rpow_mul_natCast mp]; norm_num
    exact he.ge.trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 5)
  have dx : 1/(X:ℝ) ≤ d^3 := by
    have he : ((X:ℝ)^(-(1/3:ℝ)))^3 = 1/(X:ℝ) := by
      rw [← Real.rpow_mul_natCast xp.le]; norm_num [Real.rpow_neg_one]
    exact he.ge.trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 3)
  have ll : 1/5 ≤ L := by
    unfold L
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have lu : L ≤ 1 := by
    unfold L
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  change |deriv φ u - deriv φ 0| ≤ 400*X*d
  by_cases big : 1/16 ≤ d
  · have hd' : Differentiable ℝ (deriv φ) :=
      (ContDiff.deriv' (n := 1) (hc.of_le (by norm_num)) : ContDiff ℝ 1 (deriv φ)).differentiable (by norm_num)
    obtain ⟨c,hc',_,he⟩ := mvt hd' (show (0:ℝ) ∈ Set.Icc 0 L from ⟨le_rfl,by linarith⟩) hu
    have hb : |deriv (deriv φ) c| ≤ π * X := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hφ c hc'
    rw [he,sub_zero,abs_of_nonneg hu.1]
    apply (mul_le_mul hb (hu.2.trans lu) hu.1 (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right big xp.le,
      mul_le_mul_of_nonneg_right pi_lt_four.le xp.le,xp]
  let j := ⌊1/d⌋₊
  have jh : (j:ℝ)*d ≤ 1 := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have jl : 1 < ((j:ℝ)+1)*d := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (1/d))
  have je : 8 ≤ (j:ℝ) := by
    by_contra! h
    nlinarith only [jl,not_le.mp big, mul_le_mul_of_nonneg_right h.le dp.le]
  have jp : 0 < (j:ℝ) := by linarith
  have hj : 8 ≤ j := by exact_mod_cast je
  let h := Real.log (1+1/(j:ℝ))
  let D := fun t => φ (t+h)-φ t
  let I := (Finset.range (X+1)).filter (fun m => j*m ∈ R X ∧ (j+1)*m ∈ R X)
  let a : ℝ := X/(j:ℝ)
  let b : ℝ := (5*(X:ℝ)/4)/(j+1)
  have ap : 0 < a := by unfold a; positivity
  have hmul : a*j = (X:ℝ) := div_mul_cancel₀ _ jp.ne'
  have hlow : (X:ℝ)*d ≤ a := by
    apply (le_div_iff₀ jp).mpr
    linarith only [mul_le_mul_of_nonneg_left jh xp.le]
  have hhigh : a ≤ 2*X*d := by
    apply (div_le_iff₀ jp).mpr
    have h1 : 1 ≤ 2*(j:ℝ)*d := by linarith [not_le.mp big]
    linarith only [mul_le_mul_of_nonneg_left h1 xp.le]
  have hsa : 1/a ≤ d^2 := by
    rw [div_le_iff₀ ap]
    linarith only [(div_le_iff₀ xp).mp dx, mul_le_mul_of_nonneg_right hlow (sq_nonneg d)]
  have ds : d^2 ≤ 1/256 := by nlinarith [not_le.mp big]
  have ha : 1 ≤ a := by nlinarith [(div_le_iff₀ ap).mp hsa]
  have hb : a+8*(a*d^2) ≤ b := by
    have hl : 10/9*a ≤ b := by
      apply (le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
      linarith only [hmul,mul_le_mul_of_nonneg_left je ap.le]
    linarith only [mul_le_mul_of_nonneg_left ds ap.le,hl,ap]
  have hb' : b ≤ 2*a := by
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
  have hlo : d/2 ≤ h := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1-(1+1/(j:ℝ))⁻¹ = 1/((j:ℝ)+1) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith [not_le.mp big]
  have hhi : h ≤ 2*d := by
    have h' : h ≤ 1/(j:ℝ) := by
      unfold h
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(j:ℝ) by positivity)]
    exact h'.trans ((div_le_iff₀ jp).mpr (by linarith [not_le.mp big]))
  have ht : h ≤ L := by linarith [not_le.mp big]
  apply finish hc hφ xp dp hlo hhi ht lu hd _ u hu
  have hsum : ∑ k ∈ R X, f k^2 ≤ X*M := by
    change (∑ k ∈ R X, f k^2) ≤ (X:ℝ)*((∑ k ∈ R X, f k^2)/(X:ℝ))
    rw [mul_div_cancel₀ _ xp.ne']
  refine sample xp ha dp dm hhigh hsa hlow hb hb' he I hi hd hder hd₂
    (fun m => f (j*m)) (fun m => f ((j+1)*m)) (α (j+1)/α j) ?_ ?_ ?_
  · exact (sum_dilate f (by omega) (fun _ h => (mem_filter.mp h).2.1)).trans hsum
  · exact (sum_dilate f (by omega) (fun _ h => (mem_filter.mp h).2.2)).trans hsum
  · intro m hm'
    have mp' : 0 < (m:ℝ) := ap.trans_le ((hi m).mp hm').1
    have mm : 1 ≤ m := by exact_mod_cast (show 0 < (m:ℝ) from mp')
    have ht₁ : t (j*m) = log ((m:ℝ)/a) := by
      unfold t a
      push_cast
      congr 1
      field_simp
    have ht₂ : t ((j+1)*m) = log ((m:ℝ)/a)+h := by
      unfold t h
      rw [← Real.log_mul (by positivity) (by positivity)]
      push_cast
      unfold a
      congr 1
      field_simp
    have hq := norm_error hα hm (by omega : 1 ≤ j) mm (φ (t (j*m))) (φ (t ((j+1)*m)))
    unfold f
    rw [ht₁,ht₂] at hq ⊢
    exact hq
