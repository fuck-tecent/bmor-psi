import Conjectures.Tfc.Tf015.FarRows

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma law_rank {x y : ℝ} (hp : p < 2) (hq : 2 < q) (hx : 0 < x) (hy : 0 < y) :
    Real.log (law p q x) < Real.log (law p q y) ↔ x < y := by
  rw [Real.log_lt_log_iff (law_pos p q hx) (law_pos p q hy)]
  refine ⟨fun h => ?_,law_mono hp hq hx⟩
  by_contra! hle
  rcases hle.eq_or_lt with he|hlt
  · rw [he] at h
    exact lt_irrefl _ h
  · exact lt_asymm h (law_mono hp hq hy hlt)

lemma Full.posU (h : Full a U V) (x : ℝ) : 0 < U (Real.exp x) := h.pos _ (Real.exp_pos _).le

lemma Full.trace_law (h : Full a U V) (x : ℝ) :
    traceV V x = Real.log (Slide015.law a.p a.q (U (Real.exp x))) := by
  rw [traceV,portal,h.law _ (Real.exp_pos _).le,Slide015.law]

lemma Full.falls (h : Full a U V) {x y : ℝ} (hxy : x < y) :
    U (Real.exp y) < U (Real.exp x) :=
  h.anti (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_lt_exp.mpr hxy)

lemma diff_B (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V) (g : Full a G W)
    {d : ℝ} (hd : 0 < d) (τ x : ℝ) :
    (diff V W τ x < B a.p a.q d (U (Real.exp x)) ↔ G (Real.exp (x+τ)) < d*U (Real.exp x)) ∧
    (B a.p a.q d (U (Real.exp x)) < diff V W τ x ↔ d*U (Real.exp x) < G (Real.exp (x+τ))) := by
  rw [diff,B,h.trace_law,g.trace_law,sub_lt_sub_iff_right,sub_lt_sub_iff_right]
  exact ⟨law_rank hp ha.q_gt_two (g.posU _) (mul_pos hd (h.posU _)),
    law_rank hp ha.q_gt_two (mul_pos hd (h.posU _)) (g.posU _)⟩

lemma B_negative (hp : p < 2) (hq : 2 < q) {d u : ℝ} (hd : 0 < d)
    (hd' : d < 1) (hu : 0 < u) : B p q d u < 0 :=
  (pressure_base hp hq hd' hu hd le_rfl).trans_lt
    (mul_neg_of_pos_of_neg (sub_pos.mpr hp) (Real.log_neg hd hd'))

lemma B_strict (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V)
    {d x y : ℝ} (hd : 0 < d) (hd' : d < 1) (hxy : x < y) :
    B a.p a.q d (U (Real.exp x)) < B a.p a.q d (U (Real.exp y)) := by
  obtain ⟨k,hk,hg⟩ := pressure_gain hp ha.q_gt_two (h.posU y) (h.posU x) hd hd'
  have hh := (law_rank hp ha.q_gt_two (h.posU y) (h.posU x)).mpr (h.falls hxy)
  exact sub_pos.mp ((mul_pos hk (sub_pos.mpr hh)).trans_le
    (hg hd le_rfl (h.posU y) le_rfl le_rfl (h.falls hxy).le le_rfl))

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def Barrier (a : Parameters) (U V W : ℝ → ℝ) (τ l D : ℝ) : Prop :=
  ∃ d x y : ℝ, 0 < d ∧ d ≤ D ∧ l ≤ x+τ ∧ x < y ∧
    diff V W τ x < B a.p a.q d (U (Real.exp x)) ∧
    B a.p a.q d (U (Real.exp y)) < diff V W τ y

lemma barriers (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (g : Full a G W) (h₀ : V 0 ≤ W 0) {L : ℝ} (hL : 0 < L) :
    ∃ l D : ℝ, 0 < D ∧ D < 1 ∧ ∀ τ ≥ L, ¬ Steady V W τ → Barrier a U V W τ l D := by
  let D := Real.exp (-(a.alpha*L)/a.p)
  have hD : 0 < D := Real.exp_pos _
  have hD' : D < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha.alpha_pos hL)) ha.p_pos)
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hp) (Real.log_neg hD hD')
  have htop := Real.log_le_log (h.vpos 0 (mem_Ici.mpr le_rfl)) h₀
  obtain ⟨l,hl⟩ := eventually_atBot.mp (g.trace_bot.eventually (eventually_gt_nhds
    (show (2-a.p)*Real.log D + Real.log (V 0) < Real.log (W 0) by linarith)))
  refine ⟨l,D,hD,hD',?_⟩
  intro τ hτ hs
  obtain ⟨d,x,y,hd,hd',hxy,hx,hy⟩ := bad_input ha hα h g hs
  have hdD : d ≤ D := hd'.le.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_left hτ ha.alpha_pos.le)) ha.p_pos.le))
  have hx' := (diff_B ha hp h g hd τ x).1.mpr hx
  refine ⟨d,x,y,hd,hdD,?_,hxy,hx',(diff_B ha hp h g hd τ y).2.mpr hy⟩
  by_contra! he
  have hh := hx'.trans_le (pressure_base hp ha.q_gt_two hD' (h.posU x) hd hdD)
  unfold diff at hh
  linarith only [hh,h.trace_top x,hl _ he.le]

lemma barrier_gap (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V)
    {τ l D : ℝ} (hD' : D < 1) (hb : Barrier a U V W τ l D) :
    ∃ x y : ℝ, l ≤ x+τ ∧ x < y ∧ diff V W τ x < 0 ∧ diff V W τ x < diff V W τ y := by
  obtain ⟨d,x,y,hd,hdD,hx,hxy,hx',hy'⟩ := hb
  have hd' := hdD.trans_lt hD'
  exact ⟨x,y,hx,hxy,hx'.trans (B_negative hp ha.q_gt_two hd hd' (h.posU _)),
    hx'.trans ((B_strict ha hp h hd hd' hxy).trans hy')⟩

lemma barrier_compact (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V)
    (W : ℝ → ℝ) {D : ℝ} (hD : 0 < D) (hD' : D < 1) (A l R : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ τ ≤ A, Barrier a U V W τ l D →
      (∀ x y : ℝ, R ≤ x → x < y → diff V W τ y ≤ diff V W τ x) →
      Obstruction V W τ l (R+A) k := by
  obtain ⟨k,hk,hgain⟩ := pressure_gain hp ha.q_gt_two (h.posU R)
    (h.pos 0 (mem_Ici.mpr le_rfl)) hD hD'
  refine ⟨k,hk,?_⟩
  intro τ hτ hb ht
  obtain ⟨d,x,y,hd,hdD,hx,hxy,hx',hy'⟩ := hb
  have hd' := hdD.trans_lt hD'
  have hxR : x < R := by
    by_contra! he
    exact (not_lt.mpr (ht x y he hxy)) (hx'.trans ((B_strict ha hp h hd hd' hxy).trans hy'))
  let z := min y R
  have hxz : x < z := lt_min hxy hxR
  have hzR : z ≤ R := min_le_right _ _
  have hz : diff V W τ y ≤ diff V W τ z := by
    unfold z
    rcases le_or_gt y R with hle|hlt
    · rw [min_eq_left hle]
    · rw [min_eq_right hlt.le]
      exact ht _ _ le_rfl hlt
  refine ⟨x,z,hx,hxz,add_le_add hzR hτ,
    hx'.trans (B_negative hp ha.q_gt_two hd hd' (h.posU _)),?_⟩
  have hu : U (Real.exp x) ≤ U 0 := h.anti.antitoneOn (mem_Ici.mpr le_rfl)
    (Real.exp_pos _).le (Real.exp_pos _).le
  have hv : U (Real.exp y) ≤ U (Real.exp z) :=
    h.anti.antitoneOn (Real.exp_pos _).le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (min_le_left _ _))
  have hw : U (Real.exp R) ≤ U (Real.exp z) :=
    h.anti.antitoneOn (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_le_exp.mpr hzR)
  rw [h.trace_law,h.trace_law]
  exact (hgain hd hdD (h.posU y) hv hw (h.falls hxz).le hu).trans
    (sub_le_sub (hy'.le.trans hz) hx'.le)

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma feed_lt (ha : a.IsAdmissible) (h : Full a U V) (g : Full a G W) {A d D : ℝ}
    (hd : 0 < d) (he : d^a.p = D) (r : Ray) :
    (feed a G A r ≤ D*feed a U 0 r ↔ G (Real.exp (axis r+A)) ≤ d*U (Real.exp (axis r))) ∧
    (feed a G A r < D*feed a U 0 r ↔ G (Real.exp (axis r+A)) < d*U (Real.exp (axis r))) := by
  have hr := r.2.out
  have hp := rieszConstant_pos ha.alpha_pos ha.alpha_lt_N
  have hh := (g.pos _ (mul_pos (Real.exp_pos A) hr).le).le
  have hj := (mul_pos hd (h.pos _ hr.le)).le
  unfold feed srcU axis
  rw [add_comm (Real.log r.1),Real.exp_add,Real.exp_log hr,Real.exp_zero,one_mul,
    ← he,mul_left_comm (d^a.p),← Real.mul_rpow hd.le (h.nn _ hr.le),
    mul_le_mul_iff_right₀ hp,mul_lt_mul_iff_right₀ hp,
    Real.rpow_le_rpow_iff hh hj ha.p_pos,Real.rpow_lt_rpow_iff hh hj ha.p_pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

lemma feed_cross (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V) (g : Full a G W)
    {A D : ℝ} (hs : Steady V W A) (hD : 0 < D) (hD' : D < 1) (r s : Ray)
    (hrs : r < s) (hr : feed a G A r ≤ D * feed a U 0 r) :
    feed a G A s < D * feed a U 0 s := by
  let d := D^(a.p⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hD _
  have hd' : d < 1 := Real.rpow_lt_one hD.le hD' (inv_pos.mpr ha.p_pos)
  have he : d^a.p = D := Real.rpow_inv_rpow hD.le ha.p_pos.ne'
  have hm := (feed_lt ha h g hd he r).1.mp hr
  have hx : diff V W A (axis r) ≤ B a.p a.q d (U (Real.exp (axis r))) :=
    le_of_not_gt fun ht => (not_lt.mpr hm) ((diff_B ha hp h g hd A (axis r)).2.mp ht)
  have hx' := hx.trans_lt (B_negative hp ha.q_gt_two hd hd' (h.posU _))
  have hxy : axis r < axis s := Real.log_lt_log r.2.out hrs
  exact (feed_lt ha h g hd he s).2.mpr ((diff_B ha hp h g hd A (axis s)).1.mp
    (((hs _ _ hxy hx').trans hx).trans_lt (B_strict ha hp h hd hd' hxy)))

lemma speed_drop (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (g : Full a G W) {A : ℝ} (hs : Steady V W A)
    (hm : mass a.N (feed a G A) < mass a.N (feed a U 0)) :
    speed a G 0 < (Real.exp A)^2 * speed a U 0 := by
  let D := mass a.N (feed a G A) / mass a.N (feed a U 0)
  have h₁ := h.mass_gt ha hα hp 0
  have h₂ := g.mass_gt ha hα hp A
  have hD : 0 < D := div_pos h₂ h₁
  have hD' : D < 1 := (div_lt_one h₁).mpr hm
  have he : mass a.N (feed a G A) = D*mass a.N (feed a U 0) := (div_mul_cancel₀ _ h₁.ne').symm
  have hc := feed_cross ha hp h g hs hD hD'
  have hn : ¬ (feed a G A =ᵐ[μ a.N] fun r => D*feed a U 0 r) := by
    intro heq
    let : (ae (μ a.N)).NeBot := h.ray_ne ha hα hp
    obtain ⟨r,hr⟩ := heq.exists
    obtain ⟨s,hs',hne⟩ := (heq.and (ray_ae a.N (axis r))).exists
    rcases lt_trichotomy r s with hlt|he'|hlt
    · exact (hc r s hlt hr.le).ne hs'
    · subst s
      exact hne rfl
    · exact (hc s r hlt hs'.le).ne hr
  obtain ⟨hf,hf'⟩ := h.feeds ha hα hp 0
  obtain ⟨hg,hg'⟩ := g.feeds ha hα hp A
  have hq : quad a.N (feed a G A) < D*quad a.N (feed a U 0) :=
    moment_order hf hg hf' hg' he (fun r s hrs hr => hc r s hrs hr.le) hn
  rw [g.speed_eq ha hα hp A]
  apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (Real.exp_pos _))
  unfold speed
  rw [div_lt_div_iff₀ h₂ h₁,he]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq (coeff_pos ha hα)) h₁).trans_eq
    (by ring)

end Slide015
end
end

section
noncomputable section
open MeasureTheory Set Filter Topology
open TfcTf000 TF016Angular Slide016
namespace Slide015
variable {a : Parameters} {U V G W : ℝ → ℝ}

theorem mass_drop (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (g : Full a G W) {A : ℝ} (hA : 0 < A)
    (hs : Steady V W A) (hx : ∃ x, diff V W A x < 0) :
    mass a.N (feed a G A) < mass a.N (feed a U 0) := by
  obtain ⟨x,hx⟩ := hx
  have le : ∀ᶠ y in atTop, liftV a W A y ≤ Real.exp (-(a.alpha*A)) * liftV a V 0 y := by
    filter_upwards [eventually_gt_atTop x] with y hy
    have hlog : Real.log (portal W (y+A)) < Real.log (portal V y) :=
      sub_neg.mp ((hs x y hy hx).trans_lt hx)
    have he := (Real.log_lt_log_iff (g.portal_pos _) (h.portal_pos _)).mp hlog
    rw [liftV,liftV,mul_zero,neg_zero,Real.exp_zero,mul_one,add_zero,← mul_assoc,
      mul_comm (Real.exp (-(a.alpha*A)))]
    exact mul_le_mul_of_nonneg_left he.le (by positivity)
  have hsph := sphere_mass ha.1
  have hlim := le_of_tendsto_of_tendsto (g.lift_lim ha hα hp A)
    ((h.lift_lim ha hα hp 0).const_mul (Real.exp (-(a.alpha*A)))) le
  have hscale : Real.exp (-(a.alpha*A)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha.alpha_pos hA))
  apply (mul_lt_mul_iff_right₀ hsph).mp
  exact hlim.trans_lt (mul_lt_of_lt_one_left (mul_pos hsph (h.mass_gt ha hα hp 0)) hscale)

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma steady_right (hg : SmoothDown (traceV W)) {A : ℝ}
    (hs : ∀ τ > A, Steady V W τ) : Steady V W A := by
  intro x y hxy hneg
  have hc (z : ℝ) : Continuous (fun τ => diff V W τ z) :=
    (hg.cts.comp (continuous_const.add continuous_id)).sub continuous_const
  apply le_of_tendsto_of_tendsto (f:=fun τ => diff V W τ y) (g:=fun τ => diff V W τ x)
    (b:=𝓝[>] A) ((hc y).continuousWithinAt) ((hc x).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,((hc x).continuousWithinAt (x:=A)
    (s:=Ioi A)).eventually (eventually_lt_nhds hneg)] with τ hτ hτ'
  exact hs τ hτ x y hxy hτ'

lemma obstruction_jump (hf : SmoothDown (traceV V)) (hg : SmoothDown (traceV W))
    {L A l u k : ℝ} (hk : 0 < k) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc L A,
      Obstruction V W τ l u k → ¬ Steady V W (τ+δ) := by
  obtain ⟨n,hn,h₃⟩ := hf.steep (l-A) (u-L)
  obtain ⟨δ,hδ,h₄⟩ := hg.step l u (mul_pos hk hn)
  refine ⟨δ,hδ,?_⟩
  intro τ hτ ho hs
  obtain ⟨x,y,hx,hxy,hy,hd,hh⟩ := ho
  have hh' := h₃ x y (by linarith [hτ.2]) hxy (by linarith [hτ.1])
  have hv := h₄ (x+τ) (y+τ) hx (by linarith) hy
  have hw := hg.anti (show x+τ<x+τ+δ by linarith)
  have hd' : diff V W (τ+δ) x < 0 := by
    rw [diff] at hd ⊢
    rw [← add_assoc]
    linarith only [hd,hw]
  have hineq := hs x y hxy hd'
  unfold diff at hineq hh
  rw [← add_assoc,← add_assoc] at hineq
  linarith only [hineq,hh,hv,mul_le_mul_of_nonneg_left hh' hk.le]

lemma moving (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (g : Full a G W) (h₀ : V 0 ≤ W 0) {L : ℝ} (hL : 0 < L) :
    Steady V W L := by
  have hf := h.trace_reg ha hα
  have hg := g.trace_reg ha hα
  have hu := h.rate_lim ha hα hp 0
  have hv := g.rate_lim ha hα hp 0
  simp only [add_zero] at hu hv
  have hm := h.speed_pos ha hα hp 0
  have hn := g.speed_pos ha hα hp 0
  obtain ⟨l,D,hD,hD',hb⟩ := barriers ha hα hp h g h₀ hL
  obtain ⟨T,hT⟩ := start_slide hf hg (base_pos ha) hm hn (h.trace_bottom ha hα hp) hu hv l
  let Bad := {τ | L ≤ τ ∧ ¬ Steady V W τ}
  have hbb : BddAbove Bad := by
    refine ⟨T,?_⟩
    intro τ hτ
    by_contra! hbad
    obtain ⟨x,y,hx,hxy,_,hd⟩ := barrier_gap ha hp h hD' (hb τ hτ.1 hτ.2)
    exact (not_le.mpr hd) (hT τ hbad.le x y hx hxy)
  by_contra hbad
  let A := sSup Bad
  have hne : Bad.Nonempty := ⟨L,le_rfl,hbad⟩
  have hLA : L ≤ A := le_csSup hbb (show L ∈ Bad from ⟨le_rfl,hbad⟩)
  have hr : ∀ τ > A, Steady V W τ := by
    intro τ hτ
    by_contra ht
    exact (not_le.mpr hτ) (le_csSup hbb (show τ ∈ Bad from ⟨hLA.trans hτ.le,ht⟩))
  have hs : Steady V W A := steady_right hg hr
  have hx : ∃ x, diff V W A x < 0 := by
    obtain ⟨x,_,_,_,hx,_⟩ := barrier_gap ha hp h hD' (hb L le_rfl hbad)
    exact ⟨x,lt_of_le_of_lt (sub_le_sub (hg.anti.antitone (show x+L ≤ x+A by linarith)) le_rfl) hx⟩
  have hc := speed_drop ha hα hp h g hs (mass_drop ha hα hp h g (hL.trans_le hLA) hs hx)
  obtain ⟨b,R,hb',ht⟩ := tail_slide hf hg (base_pos ha) hm hn hu hv hc
  obtain ⟨k,hk,ho⟩ := barrier_compact ha hp h W hD hD' A l R
  obtain ⟨δ,hδ,hj⟩ := obstruction_jump (L:=L) (A:=A) (l:=l) (u:=R+A) hf hg hk
  obtain ⟨τ,hτ,hτ'⟩ := exists_lt_of_lt_csSup hne (max_lt hb' (sub_lt_self A hδ))
  obtain ⟨hbt,hδ'⟩ := max_lt_iff.mp hτ'
  have hle : τ ≤ A := le_csSup hbb hτ
  have hh := ho τ hle (hb τ hτ.1 hτ.2) (ht τ hbt.le)
  exact hj τ ⟨hτ.1,hle⟩ hh (hr (τ+δ) (by linarith))

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma crossing (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (g : Full a G W) (h₀ : V 0 ≤ W 0) : SingleOrder U G := by
  have hs : Steady V W 0 := steady_right (g.trace_reg ha hα)
    (fun _ hτ => moving ha hα hp h g h₀ hτ)
  intro x y hx hxy hx'
  have hy := hx.trans hxy
  have hn : diff V W 0 (Real.log x) < 0 := by
    rw [diff,add_zero,h.trace_law,g.trace_law,Real.exp_log hx,sub_neg]
    exact (law_rank hp ha.q_gt_two (g.pos _ hx.le) (h.pos _ hx.le)).mpr hx'
  have hm := (hs _ _ (Real.log_lt_log hx hxy) hn).trans_lt hn
  rw [diff,add_zero,h.trace_law,g.trace_law,Real.exp_log hy,sub_neg] at hm
  exact ((law_rank hp ha.q_gt_two (g.pos _ hy.le) (h.pos _ hy.le)).mp hm).le

theorem orderLaw : OrderLaw := by
  intro a U G V W ha _ hα hp h g
  rcases le_total (V 0) (W 0) with hc|hc
  · exact Or.inl (crossing ha hα hp h g hc)
  · exact Or.inr (crossing ha hα hp g h hc)

end Slide015
end
end
