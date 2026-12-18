import Mathlib
import Conjectures.TriangleLogSaving.Cx3
import Conjectures.TriangleLogSaving.Ix3

/- Use CX3 by thechendev-tech (8bbc0e5486c289e54471c4f558f17e5ca1edaf13)
and IX3 by serp1936 (19fbe3fe2984b5b86f114c9368d4ab6f9eb8dfbc), including
the integration lemmas from IX3.Helpers. Work on a trimmed interval along the
whole signed path, and approximate by a smooth circle-valued map only after
combining the steps, to avoid magnifying the approximation error. -/
open Real MeasureTheory Finset
namespace FiniteSteps
noncomputable section

private def L := log (5/4:ℝ)

private lemma llo : 1/5 ≤ L := by
  unfold L
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

private lemma lhi : L ≤ 1/4 := by
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]

private def err (F : ℝ → ℂ) (a b : ℝ) (z : ℂ) (t : ℝ) :=
  ‖F (t+b)-z*F (t+a)‖^2

private def jump (F : ℝ → ℂ) (l r a b E : ℝ) :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ t in Set.Icc l r, err F a b z t) ≤ E

private def good (F : ℝ → ℂ) (h E : ℝ) := jump F 0 (L-h) 0 h E

private lemma cerr {F : ℝ → ℂ} (hf : Continuous F) (a b : ℝ) (z : ℂ) :
    Continuous (err F a b z) := by unfold err; fun_prop

private lemma tri (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

private lemma jump.mono {F : ℝ → ℂ} {l r a b E D : ℝ}
    (h : jump F l r a b E) (hle : E ≤ D) : jump F l r a b D := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,he.trans hle⟩

private lemma jump.rev {F : ℝ → ℂ} {l r a b E : ℝ}
    (h : jump F l r a b E) : jump F l r b a E := by
  obtain ⟨z,hz,he⟩ := h
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hfun : err F b a z⁻¹ = err F a b z := by
    funext t
    unfold err
    rw [← one_mul ‖F (t+a)-_‖,← hz,← norm_mul,mul_sub,mul_inv_cancel_left₀ hn,norm_sub_rev]
  exact ⟨z⁻¹,by rw [norm_inv,hz,inv_one],by rwa [hfun]⟩

private lemma place {F : ℝ → ℂ} {l r a b h E : ℝ}
    (hf : Continuous F) (he : good F h E)
    (hlr : l ≤ r) (hl : 0 ≤ l+a) (hr : r+b ≤ L) (hab : b-a = h) :
    jump F l r a b E := by
  subst h
  obtain ⟨z,hz,hi⟩ := he
  refine ⟨z,hz,?_⟩
  have eq : err F a b z = fun t => err F 0 (b-a) z (t+a) := by
    funext t
    unfold err
    rw [add_zero,show t+a+(b-a) = t+b by ring]
  rw [eq,ix3_setIntegral_comp_add_right l r a hlr]
  apply le_trans _ hi
  exact setIntegral_mono_set (cerr hf _ _ _).integrableOn_Icc
    (Filter.Eventually.of_forall fun t => sq_nonneg _)
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc hl (by linarith)))

private lemma combine {F : ℝ → ℂ} {l r a b c E D k W : ℝ}
    (hf : Continuous F) (h1 : jump F l r a b E) (h2 : jump F l r b c D)
    (hk : 0 < k) (hw : (k+1)*E+k*(k+1)*D ≤ k*W) :
    jump F l r a c W := by
  obtain ⟨z,hz,hi⟩ := h1
  obtain ⟨u,hu,hj⟩ := h2
  refine ⟨u*z,by rw [norm_mul,hz,hu,mul_one],?_⟩
  have pt (t : ℝ) : k*err F a c (u*z) t ≤
      (k+1)*err F a b z t + k*(k+1)*err F b c u t := by
    have h := tri (F (t+c)) (u*F (t+b)) ((u*z)*F (t+a))
    rw [mul_assoc,← mul_sub,norm_mul,hu,one_mul] at h
    unfold err
    rw [mul_assoc u]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hk.le).trans
    linarith only [sq_nonneg (‖F (t+b)-z*F (t+a)‖-k*‖F (t+c)-u*F (t+b)‖)]
  have h := ix3_setIntegral_mono_add (s := Set.Icc l r) measurableSet_Icc
    ((cerr hf a c (u*z)).integrableOn_Icc.const_mul k)
    ((cerr hf a b z).integrableOn_Icc.const_mul (k+1))
    ((cerr hf b c u).integrableOn_Icc.const_mul (k*(k+1))) (fun t _ => pt t)
  simp only [integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hk
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
    (mul_le_mul_of_nonneg_left hj (by positivity))).trans hw)

private lemma path {F : ℝ → ℂ} {l r A : ℝ} {P : ℕ → ℝ} (hf : Continuous F)
    (ha : 0 ≤ A) (h0 : P 0 = 0) (m : ℕ)
    (h : ∀ i < m, jump F l r (P i) (P (i+1)) A) :
    jump F l r 0 (P m) (((m:ℝ)+1)^2*A) := by
  induction m with
  | zero =>
    refine ⟨1,norm_one,?_⟩
    simpa [err,h0] using ha
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    apply combine hf hp (h n (by omega)) (show 0 < (n:ℝ)+1 by positivity)
    push_cast
    exact le_of_eq (by ring)

private lemma ends {F : ℝ → ℂ} {t r E : ℝ} (hf : Continuous F)
    (hu : ∀ u ∈ Set.Icc 0 L, ‖F u‖ = 1)
    (ht : t ∈ Set.Icc (0:ℝ) (1/100)) (hr : 0 ≤ r) (hr' : r ≤ 1/20)
    (h : jump F r (L-t-r) 0 t E) : good F t (E+8*r) := by
  have hab : r ≤ L-t-r := by linarith [llo,ht.2]
  obtain ⟨z,hz,hi⟩ := h
  refine ⟨z,hz,?_⟩
  have bound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L-t) :
      (∫ x in Set.Icc a b, err F 0 t z x) ≤ (b-a)*4 := by
    rw [← ix3_setIntegral_Icc_const a b 4 hab]
    refine setIntegral_mono_on (cerr hf _ _ _).integrableOn_Icc
      continuous_const.integrableOn_Icc measurableSet_Icc ?_
    intro x hx
    obtain ⟨hx,hy⟩ := hx
    unfold err
    have h1 := norm_sub_le (F (x+t)) (z*F (x+0))
    rw [norm_mul,hz,hu (x+t) ⟨by linarith [ht.1],by linarith⟩,
      hu (x+0) ⟨by linarith,by linarith [ht.1]⟩] at h1
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by norm_num)
  rw [ix3_setIntegral_Icc_split 0 r (L-t) hr (by linarith) (cerr hf _ _ _).continuousOn,
    ix3_setIntegral_Icc_split r (L-t-r) (L-t) hab (by linarith) (cerr hf _ _ _).continuousOn]
  linarith only [hi,bound 0 r le_rfl hr (by linarith),
    bound (L-t-r) (L-t) (by linarith) (by linarith) le_rfl]

private lemma short {F : ℝ → ℂ} {n n₀ : ℕ} {A U : ℝ}
    (hf : Continuous F) (hu : ∀ u ∈ Set.Icc 0 L, ‖F u‖ = 1)
    (ha : 0 ≤ A) (hn : n₀ ≤ n)
    (cx : ∀ n : ℕ, n₀ ≤ n →
      let J := ⌈exp (4*(n:ℝ))⌉₊
      let h := fun j : ℕ => log (1+1/(j:ℝ))
      ∀ t ∈ Set.Icc (0:ℝ) (1/100),
      ∃ (m : ℕ) (j : ℕ → ℕ) (s : ℕ → ℤ),
      (m:ℝ) ≤ exp (6*(n:ℝ)) ∧
      (∀ i < m, J ≤ j i ∧ j i ≤ J+n ∧ |s i| = 1) ∧
      let P := fun r : ℕ => ∑ i ∈ range r, (s i:ℝ)*h (j i)
      |P m-t| ≤ exp (-2*(n:ℝ)^2) ∧
      ∀ r ≤ m, -h J ≤ P r ∧ P r ≤ t+h J)
    (hr : exp (-4*(n:ℝ)) ≤ 1/20)
    (hs : ∀ j ∈ Finset.Icc ⌈exp (4*(n:ℝ))⌉₊ (⌈exp (4*(n:ℝ))⌉₊+n), good F (log (1+1/(j:ℝ))) A)
    (hv : ∀ v ∈ Set.Icc (0:ℝ) (exp (-2*(n:ℝ)^2)), good F v U)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/100)) :
    good F t (8*exp (12*(n:ℝ))*A+2*U+8*exp (-4*(n:ℝ))) := by
  let J := ⌈exp (4*(n:ℝ))⌉₊
  let r := exp (-4*(n:ℝ))
  have rp : 0 < r := exp_pos _
  have hJ : log (1+1/(J:ℝ)) ≤ r := by
    have hmin : exp (4*(n:ℝ)) ≤ J := Nat.le_ceil _
    have jp := (exp_pos _).trans_le hmin
    have h := one_div_le_one_div_of_le (exp_pos _) hmin
    rw [one_div,one_div,← exp_neg,← neg_mul,← one_div] at h
    unfold r
    linarith only [h,Real.log_le_sub_one_of_pos (show 0 < 1+1/(J:ℝ) by positivity)]
  have hrl : r ≤ L-t-r := by linarith [llo,ht.2]
  obtain ⟨m,j,s,hm,hj,hres,hsum⟩ := cx n hn t ht
  let P := fun k : ℕ => ∑ i ∈ range k, (s i:ℝ)*log (1+1/(j i:ℝ))
  have inside (k : ℕ) (hk : k ≤ m) : 0 ≤ r+P k ∧ (L-t-r)+P k ≤ L := by
    have hb : -log (1+1/(J:ℝ)) ≤ P k ∧ P k ≤ t+log (1+1/(J:ℝ)) := hsum k hk
    constructor <;> linarith
  have step (i : ℕ) (hi : i < m) : jump F r (L-t-r) (P i) (P (i+1)) A := by
    obtain ⟨h1,h2,h3⟩ := hj i hi
    have h := hs (j i) (mem_Icc.mpr ⟨h1,h2⟩)
    have h4 : P (i+1) = P i+(s i:ℝ)*log (1+1/(j i:ℝ)) := sum_range_succ _ _
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h3 with h5|h5
    · apply place hf h hrl (inside i hi.le).1 (inside (i+1) hi).2
      rw [h4,h5]
      simp
    · apply jump.rev
      apply place hf h hrl (inside (i+1) hi).1 (inside i hi.le).2
      rw [h4,h5]
      push_cast
      ring
  have hp := path hf ha (by simp [P]) m step
  have last : jump F r (L-t-r) (P m) t U := by
    have h := hv |P m-t| ⟨abs_nonneg _,hres⟩
    rcases le_total (P m) t with hle|hle
    · apply place hf h hrl (inside m le_rfl).1 (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · apply jump.rev
      apply place hf h hrl (by linarith [ht.1]) (inside m le_rfl).2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hm' : ((m:ℝ)+1)^2 ≤ 4*exp (12*(n:ℝ)) := by
    have h1 := Real.one_le_exp_iff.mpr (show 0 ≤ 6*(n:ℝ) by positivity)
    have h2 := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)+1 by positivity)
      (show (m:ℝ)+1 ≤ 2*exp (6*(n:ℝ)) by linarith) 2
    rw [mul_pow,sq (exp _),← exp_add,show 6*(n:ℝ)+6*n = 12*n by ring] at h2
    norm_num at h2
    exact h2
  apply ends hf hu ht rp.le hr
  apply combine hf hp last (show (0:ℝ)<1 by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hm' ha]

private lemma smooth {F : ℝ → ℂ} (hf : Continuous F)
    (hu : ∀ u ∈ Set.Icc 0 L, ‖F u‖ = 1) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1/20) :
    ∃ (G : ℝ → ℂ) (B : ℝ), 1 ≤ B ∧ ContinuousOn G (Set.Icc 0 L) ∧
      (∀ t ∈ Set.Icc 0 L, ‖G t‖ = 1) ∧
      (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ B*|x-y|) ∧
      ∀ t ∈ Set.Icc 0 L, ‖G t-F t‖ ≤ r := by
  obtain ⟨g,hg,he,_⟩ := hf.exists_contDiff_approx 1
    (continuous_const (y := r/2)) (fun _ => by positivity)
  let G := fun t => g t / (‖g t‖:ℂ)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc 0 L) : 0 < ‖g t‖ := by
    have hh := abs_norm_sub_norm_le (g t) (F t)
    rw [hu t ht] at hh
    have h := he t
    rw [dist_eq_norm] at h
    linarith only [hr',h,hh,neg_le_abs (‖g t‖-1)]
  have hgu (t : ℝ) (ht : t ∈ Set.Icc 0 L) : ‖G t‖ = 1 := by
    unfold G
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (hpos t ht).ne']
  have hne (t : ℝ) (ht : t ∈ Set.Icc 0 L) : (‖g t‖:ℂ) ≠ 0 := by
    exact_mod_cast (hpos t ht).ne'
  have cg : ContDiffOn ℝ 1 G (Set.Icc 0 L) := by
    unfold G
    simp only [div_eq_mul_inv]
    exact hg.contDiffOn.mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hg.contDiffOn.norm ℝ (fun t ht => norm_ne_zero_iff.mp (hpos t ht).ne'))).inv hne)
  obtain ⟨B,hB⟩ := cg.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨G,max 1 (B:ℝ),le_max_left _ _,cg.continuousOn,hgu,?_,?_⟩
  · intro x hx y hy
    have h := lipschitzOnWith_iff_dist_le_mul.mp hB x hx y hy
    rw [dist_eq_norm,Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro t ht
    have h := he t
    rw [dist_eq_norm] at h
    have heq : ‖G t-g t‖ = |‖g t‖-1| := by
      have aux : G t-g t = (1-(‖g t‖:ℂ))*G t := by
        rw [sub_mul,one_mul]
        unfold G
        rw [mul_div_cancel₀ _ (hne t ht)]
      rw [aux,norm_mul,hgu t ht,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    have hb := abs_norm_sub_norm_le (g t) (F t)
    rw [hu t ht] at hb
    linarith only [tri (G t) (g t) (F t),h,heq,hb]

private lemma twice {F : ℝ → ℂ} {E : ℝ} (hf : Continuous F)
    (hs : ∀ h ∈ Set.Icc (0:ℝ) (1/100), good F h E)
    (u : ℝ) (hu : u ∈ Set.Icc (1/100:ℝ) (1/50)) : good F u (4*E) := by
  have h := hs (u/2) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hr : 0 ≤ L-u := by linarith [llo,hu.2]
  exact combine hf
    (place (a := 0) (b := u/2) hf h hr (by linarith) (by linarith [hu.1]) (by ring))
    (place (b := u) hf h hr (by linarith [hu.1]) (by linarith) (by ring))
    (show (0:ℝ)<1 by norm_num) (by linarith)

private lemma transfer {g f : ℝ → ℂ} {x r T E : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1/20) (ht : r ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 x)) (hf : ContinuousOn f (Set.Icc 0 x))
    (h : ∀ t ∈ Set.Icc 0 x, ‖g t‖ ≤ ‖f t‖ + 2*r)
    (hi : (∫ t in Set.Icc 0 x, ‖f t‖^2) ≤ E) :
    (∫ t in Set.Icc 0 x, ‖g t‖^2) ≤ 2*E+8*T := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 x) : ‖g t‖^2 ≤ 2*‖f t‖^2+8*r^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2,sq_nonneg (‖f t‖-2*r)]
  have hsum := ix3_setIntegral_mono_add measurableSet_Icc
    (hg.norm.pow 2).integrableOn_Icc ((hf.norm.pow 2).integrableOn_Icc.const_mul 2)
    continuous_const.integrableOn_Icc hh
  rw [integral_const_mul,ix3_setIntegral_Icc_const _ _ _ hx,sub_zero] at hsum
  simp only [Pi.pow_apply] at hsum
  linarith only [hsum,hi,ht,mul_le_mul_of_nonneg_right hx' (sq_nonneg r),
    mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) hr.le]

private lemma move {F G : ℝ → ℂ} {r T : ℝ} (hf : Continuous F)
    (hg : ContinuousOn G (Set.Icc 0 L)) (hr : 0 < r) (hr' : r ≤ 1/20) (ht : r ≤ T)
    (hnear : ∀ t ∈ Set.Icc 0 L, ‖G t-F t‖ ≤ r)
    (u : ℝ) (hu : u ∈ Set.Icc (1/100:ℝ) (1/50)) (hs : good F u (4*(8*T))) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ t in Set.Icc 0 (L-u), ‖G (t+u)-z*G t‖^2) ≤ 72*T := by
  obtain ⟨z,hz,hi⟩ := hs
  simp only [err,add_zero] at hi
  refine ⟨z,hz,?_⟩
  have sub : Set.Icc 0 (L-u) ⊆ Set.Icc 0 L := Set.Icc_subset_Icc le_rfl (by linarith [hu.1])
  have add (t : ℝ) (ht : t ∈ Set.Icc 0 (L-u)) : t+u ∈ Set.Icc 0 L :=
    ⟨by linarith [ht.1,hu.1],by linarith [ht.2]⟩
  have h1 : ContinuousOn (fun t => G (t+u)) (Set.Icc 0 (L-u)) :=
    hg.comp (continuous_id'.add continuous_const).continuousOn (fun _ h => add _ h)
  have h2 : ContinuousOn (fun t => G (t+u)-z*G t) (Set.Icc 0 (L-u)) :=
    h1.sub (continuousOn_const.mul (hg.mono sub))
  have h3 (t : ℝ) (h : t ∈ Set.Icc 0 (L-u)) :
      ‖G (t+u)-z*G t‖ ≤ ‖F (t+u)-z*F t‖+2*r := by
    have a := tri (G (t+u)) (F (t+u)) (z*G t)
    have b := tri (F (t+u)) (z*F t) (z*G t)
    rw [← mul_sub,norm_mul,hz,one_mul,norm_sub_rev (F t)] at b
    linarith only [a,b,hnear _ (sub h),hnear _ (add t h)]
  apply le_trans (transfer (by linarith [llo,hu.2]) (by linarith [lhi,hu.1])
    hr hr' ht h2 (f := fun t => F (t+u)-z*F t) (by fun_prop) h3 hi)
  exact le_of_eq (by ring)


end
end FiniteSteps

open FiniteSteps

set_option maxHeartbeats 900000 in

theorem Conjectures.TriangleLogSaving.Cy3 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let L := Real.log (5/4:ℝ)
let E := fun (F : ℝ → ℂ) (h : ℝ) (z : ℂ) =>
 ∫ t in Set.Icc 0 (L-h), ‖F (t+h)-z*F t‖^2
∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
 let J := ⌈Real.exp (4*(n:ℝ))⌉₊
∀ F : ℝ → ℂ, Continuous F → (∀ t ∈ Set.Icc 0 L, ‖F t‖ = 1) →
∀ A U : ℝ, 0 ≤ A → 0 ≤ U →
 (∀ j ∈ Finset.Icc J (J+n), ∃ z : ℂ, ‖z‖ = 1 ∧
    E F (Real.log (1+1/(j:ℝ))) z ≤ A) →
 (∀ v ∈ Set.Icc (0:ℝ) (Real.exp (-2*(n:ℝ)^2)), E F v 1 ≤ U) →
 ∃ σ b : ℝ, (∫ t in Set.Icc 0 L, ‖F t-e (b+σ*t)‖^2) ≤
    C*(Real.exp (12*(n:ℝ))*A + U + Real.exp (-4*(n:ℝ)))) := by
  intro e L' E
  obtain ⟨N,hN,cx⟩ := Conjectures.TriangleLogSaving.Cx3
  obtain ⟨C,hC,ix⟩ := Conjectures.TriangleLogSaving.Ix3 (1/100) (by norm_num)
  refine ⟨144*C+8,by positivity,max 5 N,by omega,?_⟩
  intro n hn J F hf hu A U ha hU hj hv
  let r := exp (-4*(n:ℝ))
  let T := exp (12*(n:ℝ))*A+U+r
  have rp : 0 < r := exp_pos _
  have hr : r ≤ 1/20 := by
    have h1 : 5 ≤ (n:ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    unfold r
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [h1,Real.add_one_le_exp (4*(n:ℝ))])
  have hT : r ≤ T := le_add_of_nonneg_left (by positivity)
  have tp := rp.trans_le hT
  obtain ⟨G,B,hB,cG,gu,gl,ge⟩ := smooth hf hu rp hr
  have hs (j : ℕ) (h : j ∈ Finset.Icc J (J+n)) : good F (log (1+1/(j:ℝ))) A := by
    obtain ⟨z,hz,he⟩ := hj j h
    refine ⟨z,hz,?_⟩
    simp only [err,add_zero]
    exact he
  have ht (v : ℝ) (h : v ∈ Set.Icc (0:ℝ) (exp (-2*(n:ℝ)^2))) : good F v U := by
    refine ⟨1,norm_one,?_⟩
    simp only [err,add_zero]
    exact hv v h
  have hb (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1/100)) : good F t (8*T) := by
    apply (short hf hu ha (le_of_max_le_right hn) cx hr hs ht t h).mono
    unfold T r
    linarith only [hU]
  let S := Set.Icc (1/100:ℝ) (1/50)
  have hvol : 1/100 ≤ (volume S).toReal := by
    change 1/100 ≤ volume.real S
    unfold S
    rw [Real.volume_real_Icc]
    norm_num
  obtain ⟨σ,b,_,he⟩ := ix S measurableSet_Icc (Set.Subset.refl _) hvol B (72*T)
    hB (by positivity) G gu gl (fun u h => move hf cG rp hr hT ge u h (twice hf hb u h))
  let p := fun t => e (b+σ*t)
  have cp : Continuous p := by unfold p e; fun_prop
  have aux (t : ℝ) (h : t ∈ Set.Icc 0 L) : ‖F t-p t‖ ≤ ‖G t-p t‖ + 2*r := by
    have h1 := tri (F t) (G t) (p t)
    rw [norm_sub_rev (F t) (G t)] at h1
    linarith only [h1,ge t h,rp]
  refine ⟨σ,b,?_⟩
  change (∫ t in Set.Icc 0 L, ‖F t-p t‖^2) ≤ (144*C+8)*T
  refine le_trans (transfer (by linarith [llo]) (by linarith [lhi]) rp hr hT
    (g := fun t => F t-p t) (f := fun t => G t-p t)
    (hf.sub cp).continuousOn (cG.sub cp.continuousOn) aux he) ?_
  exact le_of_eq (by ring)
