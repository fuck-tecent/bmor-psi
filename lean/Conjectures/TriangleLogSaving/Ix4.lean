import Mathlib
import Conjectures.TriangleLogSaving.Ix1
import Conjectures.TriangleLogSaving.Ix3

/- Combine the verified IX1 of sputnikl957 (26dc0bbe2c86981cb2dc9faafe82c42a5f7bcfc5)
and IX3 of serp1936 (19fbe3fe2984b5b86f114c9368d4ab6f9eb8dfbc).
The covering argument and chord identity adapt my CX2 (315db804c31ad73400be0c5344d36fe2f6d8ada1).
Contract the parameter interval a little before rounding down to a multiple of p.
This keeps both samples in the window and the covering multiplicity bounded. -/

open Real MeasureTheory Finset
namespace LogSample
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

private lemma cover {F : ℝ → ℝ} (H s : ℝ) (hF : ContinuousOn F (Set.Icc 0 H)) (hs : 0 < s)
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

private lemma chord (x y : ℝ) : ‖w x - w y‖ = ‖w (x-y)-1‖ := by
  have h : w x - w y = (w (x-y)-1)*w y := by
    rw [sub_mul,one_mul]
    unfold w
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,sub_add_cancel]
  rw [h,norm_mul,show ‖w y‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one]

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

private lemma sample_cell {X p q : ℕ} {h r y : ℝ}
    (hx : 0 < X) (hp : 0 < p) (hpq : p ≤ q)
    (hh : h ∈ Set.Icc (1/100:ℝ) (1/50)) (hr : 0 < r) (hu : r ≤ 1/100)
    (he : |h-log ((q:ℝ)/p)| ≤ r)
    (hd : (p:ℝ)/X ≤ r) (hy : y ∈ Set.Icc 0 (L-h)) :
    ∃ m : ℕ, p*m ∈ R X ∧ q*m ∈ R X ∧
      |y-(t X (p*m)-r)/(1-20*r)| ≤ 2*((p:ℝ)/X) ∧
      |y-t X (p*m)| ≤ 8*r ∧ |y+h-t X (q*m)| ≤ 9*r := by
  let A := 1-20*r
  have ha : 1/2 ≤ A := by unfold A; linarith
  have ap : 0 < A := by linarith
  let s := r+A*y
  have hlo : r ≤ s := le_add_of_nonneg_right (mul_nonneg ap.le hy.1)
  have hhi : s ≤ L-h-r := by
    have h1 : 1/10 ≤ L-h := by linarith [llo,hh.2]
    have h2 := mul_le_mul_of_nonneg_left hy.2 ap.le
    unfold s
    unfold A at h2 ⊢
    linarith only [h2,mul_le_mul_of_nonneg_left h1 hr.le]
  let m := ⌊(X:ℝ)*exp s/p⌋₊
  have xp : 0 < (X:ℝ) := by positivity
  have pp : 0 < (p:ℝ) := by positivity
  have h1 : (p:ℝ)*m ≤ X*exp s := by
    rw [mul_comm]
    exact (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have h2 : (X:ℝ)*exp s < (p:ℝ)*m+(p:ℝ) := by
    linarith only [(div_lt_iff₀ pp).mp (Nat.lt_floor_add_one ((X:ℝ)*exp s/p))]
  have hl : (X:ℝ) ≤ (p:ℝ)*m := by
    linarith only [h2,(div_le_iff₀ xp).mp hd,
      mul_le_mul_of_nonneg_left (hlo.trans (show s ≤ exp s-1 by linarith [Real.add_one_le_exp s])) xp.le]
  have hl' : X ≤ p*m := by exact_mod_cast hl
  have hm : 0 < m := Nat.pos_of_mul_pos_left (hx.trans_le hl')
  have hq := hp.trans_le hpq
  have hc : |t X (p*m)-s| ≤ (p:ℝ)/X := by
    have h := log_error xp hl (hl.trans h1)
    rw [mul_div_cancel_left₀ _ xp.ne',log_exp,abs_of_nonpos (sub_nonpos.mpr h1)] at h
    unfold t
    push_cast
    exact h.trans (div_le_div_of_nonneg_right (by linarith) xp.le)
  have ht : t X (p*m) ≤ s := by
    unfold t
    push_cast
    exact (Real.log_le_iff_le_exp (by positivity)).mpr
      ((div_le_iff₀ xp).mpr (by linarith only [h1]))
  have hqlog : t X (q*m) = t X (p*m) + log ((q:ℝ)/p) := by
    unfold t
    rw [← Real.log_mul (by positivity) (by positivity)]
    push_cast
    congr 1
    field_simp
  have hqhi : t X (q*m) ≤ L := by linarith [abs_le.mp he]
  have hu' : q*m ≤ 5*X/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hd' : ((q*m:ℕ):ℝ)/X ≤ 5/4 :=
      (Real.log_le_log_iff (by positivity) (by norm_num)).mp hqhi
    exact_mod_cast (div_le_div_iff₀ xp (by norm_num : (0:ℝ) < 4)).mp hd'
  have hm' := Nat.mul_le_mul_right m hpq
  refine ⟨m,mem_Icc.mpr ⟨hl',hm'.trans hu'⟩,mem_Icc.mpr ⟨hl'.trans hm',hu'⟩,?_,?_⟩
  · change |y-(t X (p*m)-r)/A| ≤ _
    rw [sub_div' ap.ne',abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have hca := abs_le.mp hc
    have hd' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (p:ℝ)/X by positivity)
    unfold s at hca
    rw [abs_le]
    constructor <;> linarith
  · have h3 : r*y ≤ r*(1/4) := mul_le_mul_of_nonneg_left (by linarith [hy.2,hh.1,lhi]) hr.le
    have h4 := mul_nonneg hr.le hy.1
    have hc' := abs_le.mp hc
    unfold s A at hc'
    rw [abs_le,abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [abs_le.mp he]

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

private lemma cost {X p : ℕ} {I : Finset ℕ} (hp : 0 < p)
    (hR : ∀ k ∈ I, p*k ∈ R X) (f : ℕ → ℝ) :
    (∑ k ∈ I, f (p*k)^2) ≤ ∑ n ∈ R X, if p ∣ n then f n^2 else 0 := by
  refine sum_le_sum_of_injOn (fun k => p*k)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h) ?_ ?_ ?_
  · intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact hR k hk
  · intro k _
    simp
  · intro n _ _
    split <;> positivity

private lemma tri (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

private lemma cont {G : ℝ → ℂ} {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|) :
    ContinuousOn G (Set.Icc 0 L) := by
  have h : LipschitzOnWith ⟨D,hd⟩ G (Set.Icc 0 L) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact hl x hx y hy
  exact h.continuousOn

private lemma point {G : ℝ → ℂ} {D r : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    {z u v : ℂ} (hz : ‖z‖ = 1) (he : v = z*u)
    {x y s t : ℝ} (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L)
    (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L)
    (hxs : |x-s| ≤ 8*r) (hyt : |y-t| ≤ 9*r) :
    ‖G y-z*G x‖^2-600*(D*r)^2 ≤ 4*(‖G s-u‖^2+‖G t-v‖^2) := by
  have h1 := tri (G y) (G t) v
  have h2 := tri (G x) (G s) u
  have h3 := tri (G y) v (z*G x)
  rw [he,← mul_sub,norm_mul,hz,one_mul,norm_sub_rev u] at h3
  rw [he] at h1 ⊢
  have h4 : ‖G y-z*G x‖ ≤ 17*(D*r)+(‖G s-u‖+‖G t-z*u‖) := by
    linarith only [h1,h2,h3,hl y hy t ht,hl x hx s hs,mul_le_mul_of_nonneg_left hxs hd,
      mul_le_mul_of_nonneg_left hyt hd]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h4 2,
    sq_nonneg (17*(D*r)-(‖G s-u‖+‖G t-z*u‖)),sq_nonneg (‖G s-u‖-‖G t-z*u‖),sq_nonneg (D*r)]

set_option maxHeartbeats 800000 in
private lemma shift {X p q : ℕ} {h r D C M : ℝ}
    (hx : 0 < X) (hp : 0 < p) (hq : 0 < q)
    (hh : h ∈ Set.Icc (1/100:ℝ) (1/50)) (hr : 0 < r) (hu : r ≤ 1/200)
    (he : |h-log ((q:ℝ)/p)| ≤ r) (hd : (p:ℝ)/X ≤ r)
    {G : ℝ → ℂ} (hD : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) :
    let f := fun n => ‖G (t X n)-a n‖
    (p:ℝ)*(∑ n ∈ R X, if p ∣ n then f n^2 else 0) ≤ C*X*M →
    (q:ℝ)*(∑ n ∈ R X, if q ∣ n then f n^2 else 0) ≤ C*X*M →
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ y in Set.Icc 0 (L-h), ‖G (y+h)-z*G y‖^2) ≤
      32*C*M+600*(D*r)^2 := by
  intro f h1 h2
  have xp : 0 < (X:ℝ) := by positivity
  have hpq : p ≤ q := by
    have hg : 1 ≤ (q:ℝ)/p :=
      (Real.log_nonneg_iff (by positivity)).mp (by linarith [hh.1,abs_le.mp he])
    rw [le_div_iff₀ (by positivity),one_mul] at hg
    exact_mod_cast hg
  let I := (range (X+1)).filter fun m => p*m ∈ R X ∧ q*m ∈ R X
  let W := fun m => 4*(f (p*m)^2+f (q*m)^2)
  let z := a q/a p
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_div,ha p hp,ha q hq,div_one]
  refine ⟨z,hz,?_⟩
  let H := fun y => ‖G (y+h)-z*G y‖^2
  have cG := cont hD hl
  have hc : ContinuousOn H (Set.Icc 0 (L-h)) := by
    have c1 : ContinuousOn (fun y => G (y+h)) (Set.Icc 0 (L-h)) := by
      apply cG.comp (continuous_id'.add continuous_const).continuousOn
      intro x hx'
      change x+h ∈ Set.Icc 0 L
      constructor <;> linarith [hx'.1,hx'.2,hh.1]
    have c2 := cG.mono (Set.Icc_subset_Icc le_rfl (show L-h ≤ L by linarith [hh.1]))
    exact (c1.sub (continuousOn_const.mul c2)).norm.pow 2
  have cov : (∫ y in Set.Icc 0 (L-h), H y-600*(D*r)^2) ≤
      4*((p:ℝ)/X)*∑ m ∈ I, W m := by
    refine cover _ _ (hc.sub continuousOn_const) (by positivity) I
      (fun m => (t X (p*m)-r)/(1-20*r)) W (fun m => by unfold W; positivity) ?_
    intro y hy
    obtain ⟨m,hp',hq',hi,hx1,hx2⟩ := sample_cell hx hp hpq hh hr (by linarith) he hd hy
    have hmin := (mem_Icc.mp hp').1
    have hmp : 0 < m := Nat.pos_of_mul_pos_left (hx.trans_le hmin)
    have hmle : m ≤ X := by
      have hm2 := (mem_Icc.mp hq').2
      have hq2 : 2 ≤ q := by
        by_contra! hnq
        have hpp : p = 1 := by omega
        have hqq : q = 1 := by omega
        rw [hpp,hqq,Nat.cast_one,div_one,log_one,sub_zero] at he
        linarith [hh.1,le_abs_self h]
      have := Nat.mul_le_mul_right m hq2
      omega
    refine ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hp',hq'⟩,hi,?_⟩
    have eq : a (q*m) = z*a (p*m) := by
      have hn : a p ≠ 0 := norm_ne_zero_iff.mp (by rw [ha _ hp]; norm_num)
      unfold z
      rw [hm p m hp hmp,hm q m hq hmp,← mul_assoc,div_mul_cancel₀ _ hn]
    exact point hD hl hz eq ⟨hy.1,by linarith [hy.2,hh.1]⟩
      ⟨by linarith [hy.1,hh.1],by linarith [hy.2]⟩ (t_mem hx hp') (t_mem hx hq') hx1 hx2
  have hc₁ := (mul_le_mul_of_nonneg_left (cost (I := I) hp
    (fun _ hi => (mem_filter.mp hi).2.1) f) (Nat.cast_nonneg p)).trans h1
  have hc₂ := (mul_le_mul (show (p:ℝ) ≤ q by exact_mod_cast hpq)
    (cost (I := I) hq (fun _ hi => (mem_filter.mp hi).2.2) f) (by positivity)
    (Nat.cast_nonneg q)).trans h2
  have hsum : 4*((p:ℝ)/X)*(∑ m ∈ I, W m) ≤ 32*C*M := by
    unfold W
    rw [← Finset.mul_sum,sum_add_distrib]
    field_simp
    linarith only [hc₁,hc₂]
  rw [integral_sub hc.integrableOn_Icc continuous_const.integrableOn_Icc,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (by linarith [llo,hh.2]),
    smul_eq_mul] at cov
  change (∫ y in Set.Icc 0 (L-h), H y) ≤ _
  linarith only [cov,hsum,mul_le_mul_of_nonneg_right (show L-h ≤ 1 by linarith [lhi,hh.1])
    (show 0 ≤ 600*(D*r)^2 by positivity)]

private lemma back {X : ℕ} {B A σ b E r : ℝ} (hx : 16 ≤ X) (hB : 0 < B)
    (hA : 0 < A) (hr : 1/(X:ℝ) ≤ r)
    {G : ℝ → ℂ} (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ 2*B*|x-y|)
    (hs : |σ| ≤ A*(2*B))
    (he : (∫ y in Set.Icc 0 L, ‖G y-w (b+σ*y)‖^2) ≤ E) :
    (∑ k ∈ R X, ‖G (t X k)-w (b+σ*t X k)‖^2)/(X:ℝ) ≤
      16*(E+(2+2*A)^2*(B^2*r^2)) := by
  let F := fun y => ‖G y-w (b+σ*y)‖
  let D := (2+2*A)*B
  have hd : 0 ≤ D := by unfold D; positivity
  have lip (x : ℝ) (hx' : x ∈ Set.Icc 0 L) (y : ℝ) (hy : y ∈ Set.Icc 0 L) :
      |F x-F y| ≤ D*|x-y| := by
    have hc : ‖w (b+σ*x)-w (b+σ*y)‖ ≤ |σ| * |x-y| := by
      rw [chord,add_sub_add_left_eq_sub,← mul_sub,← abs_mul,← Real.norm_eq_abs,w]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    unfold F
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    unfold D
    linarith only [hl x hx' y hy,hc,mul_le_mul_of_nonneg_right hs (abs_nonneg (x-y))]
  have cf : ContinuousOn F (Set.Icc 0 L) := by
    have h : LipschitzOnWith ⟨D,hd⟩ F (Set.Icc 0 L) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x h1 y h2
      rw [Real.dist_eq,Real.dist_eq]
      exact lip x h1 y h2
    exact h.continuousOn
  apply (sample_total hx cf hd lip).trans
  have hsq : (D/(X:ℝ))^2 ≤ (2+2*A)^2*(B^2*r^2) := by
    rw [show (2+2*A)^2*(B^2*r^2) = (D*r)^2 by unfold D; ring]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hr hd
  exact mul_le_mul_of_nonneg_left (add_le_add he hsq) (by norm_num)

private def K (A C : ℝ) := 2*A+16*(A*(32*C+2400)+(2+2*A)^2)

private lemma collect {A C B r M : ℝ} (hA : 0 < A) (hC : 0 < C) (hM : 0 ≤ M) :
    16*(A*(32*C*M+600*(2*B*r)^2)+(2+2*A)^2*(B^2*r^2)) ≤
      K A C*(M+B^2*r^2) := by
  unfold K
  have h1 : 0 ≤ (2*A+16*(A*2400+(2+2*A)^2))*M := by positivity
  have h2 : 0 ≤ (2*A+16*(A*(32*C)))*(B^2*r^2) := by positivity
  linarith only [h1,h2]


end
end LogSample

open LogSample

set_option maxHeartbeats 1000000 in

theorem Conjectures.TriangleLogSaving.Ix4 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
∀ δ : ℝ, 0 < δ → δ < 1/4 →
∃ C : ℝ, 0 < C ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ B : ℝ, 1 ≤ B → B ≤ (X:ℝ)^(1/2-δ) →
∀ F : ℝ → ℂ, (∀ x ∈ Set.Icc (1:ℝ) (5/4), ‖F x‖ = 1) →
(∀ x ∈ Set.Icc (1:ℝ) (5/4), ∀ y ∈ Set.Icc (1:ℝ) (5/4),
 ‖F x-F y‖ ≤ B*|x-y|) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let M := (∑ k ∈ R X, ‖F ((k:ℝ)/X) - a k‖^2)/(X:ℝ)
∃ σ b : ℝ, |σ| ≤ C*B ∧
 (∑ k ∈ R X, ‖F ((k:ℝ)/X) - e (b+σ*Real.log ((k:ℝ)/X))‖^2)/(X:ℝ)
 ≤ C*(M+B^2*(X:ℝ)^(-1+δ))) := by
  intro e R' δ hδ hδ'
  obtain ⟨C,c,hC,hc,N,hN,ix⟩ := Conjectures.TriangleLogSaving.Ix1 (δ/2)
    (by linarith) (by linarith)
  obtain ⟨A,hA,rigid⟩ := Conjectures.TriangleLogSaving.Ix3 c hc
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1/2-δ/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/200 by norm_num)))
  refine ⟨K A C,by unfold K; positivity,max N N',hN.trans (le_max_left _ _),?_⟩
  intro X hX B hB _ F hu hl a ha hm M
  have xn := (le_max_left _ _).trans hX
  have x16 := hN.trans xn
  have xp : 0 < X := by omega
  have xr : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from xp)
  have bp : 0 < B := by linarith
  let r := (X:ℝ)^(-(1/2:ℝ)+δ/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/200 := by
    unfold r
    rw [show -(1/2:ℝ)+δ/2 = -(1/2-δ/2) by ring]
    exact (hN' X ((le_max_right _ _).trans hX)).le
  have hr₁ : 1/(X:ℝ) ≤ r := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le xr (by linarith)
  have hr₂ : r^2 = (X:ℝ)^(-1+δ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    push_cast
    ring_nf
  let G := fun x => F (exp x)
  have hgu (x : ℝ) (h : x ∈ Set.Icc 0 L) : ‖G x‖ = 1 := hu _ (exp_mem h)
  have hgl (x : ℝ) (h : x ∈ Set.Icc 0 L) (y : ℝ) (h' : y ∈ Set.Icc 0 L) :
      ‖G x-G y‖ ≤ 2*B*|x-y| := by
    exact (hl _ (exp_mem h) _ (exp_mem h')).trans
      ((mul_le_mul_of_nonneg_left (exp_diff h h') bp.le).trans_eq (by ring))
  let f := fun k => ‖G (t X k)-a k‖^2
  have hM : (∑ k ∈ R X, f k)/(X:ℝ) = M := by
    unfold M
    congr 1
    refine sum_congr rfl ?_
    intro k hk
    unfold f G
    rw [t_exp xp hk]
  have m0 : 0 ≤ M := by unfold M; positivity
  obtain ⟨p,hp,S,hmeas,hsub,hvol,hshift⟩ := ix X xn f (fun k => sq_nonneg _)
  obtain ⟨hp₁,_,hp₂,hp₃⟩ := hp
  have hd : (p:ℝ)/X ≤ r := by
    rw [div_le_iff₀ (by positivity : 0 < (X:ℝ))]
    apply hp₂.trans
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one (by positivity : (X:ℝ) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le xr (by linarith)
  let E := 32*C*M+600*(2*B*r)^2
  have tr (h : ℝ) (hh : h ∈ S) :
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ y in Set.Icc 0 (L-h), ‖G (y+h)-z*G y‖^2) ≤ E := by
    obtain ⟨q,⟨hq,_,_,hqc⟩,he⟩ := hshift h hh
    apply shift (C := C) (M := M) xp hp₁.pos hq.pos (hsub hh) hr hr' he hd
      (by positivity) hgl ha hm
    · rw [← hM]
      exact hp₃
    · rw [← hM]
      exact hqc
  obtain ⟨σ,b,hs,herr⟩ := rigid S hmeas hsub hvol (2*B) E (by linarith)
    (by unfold E; positivity) G hgu hgl tr
  refine ⟨σ,b,?_,?_⟩
  · apply hs.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ bp.le
    unfold K
    rw [mul_comm A]
    exact le_add_of_nonneg_right (by positivity)
  have h := back x16 bp hA hr₁ hgl hs herr
  have u := h.trans (collect hA hC m0)
  rw [hr₂] at u
  apply le_trans _ u
  apply le_of_eq
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  unfold G
  rw [t_exp xp hk]
  rfl
