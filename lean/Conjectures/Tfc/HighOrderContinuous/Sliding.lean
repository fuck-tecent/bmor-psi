import Conjectures.Tfc.HighOrderContinuous.ScaledRows

/- Follows the verified high-order sliding argument from Conjectures.Tfc.Tf016
   (Goldbach Proofs, Apache-2.0, commit 70b2cdab1), packaged for HighOrderContinuous. -/

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

namespace SmoothDown

variable (H : SmoothDown V)

include H

lemma anti : StrictAnti V := by
  intro x y hxy
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
    (fun z _ => H.d z)
  have hn := H.neg t
  rw [he,div_neg_iff] at hn
  exact sub_neg.mp (hn.resolve_left (by intro hh; linarith [hh.2])).1

lemma steep (l u : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ x y : ℝ,
    l ≤ x → x < y → y ≤ u → m*(y-x) ≤ V x-V y := by
  by_cases h : l ≤ u
  · obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) H.dc.continuousOn
    refine ⟨-deriv V t,neg_pos.mpr (H.neg t),?_⟩
    intro x y hx hxy hy
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
      (fun z _ => H.d z)
    have hd : deriv V z ≤ deriv V t := ht ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩
    rw [he,div_le_iff₀ (sub_pos.mpr hxy)] at hd
    linarith
  · exact ⟨1,zero_lt_one,fun x y hx hxy hy => (h (hx.trans (hxy.le.trans hy))).elim⟩

lemma flat {m : ℝ} (hm : 0 < m) : ∃ t : ℝ, ∀ x y : ℝ,
    x < y → y ≤ t → V x-V y ≤ m*(y-x) := by
  obtain ⟨t,ht⟩ := eventually_atBot.mp (H.bot.eventually (eventually_gt_nhds (neg_neg_of_pos hm)))
  refine ⟨t,?_⟩
  intro x y hxy hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope V (deriv V) hxy H.cts.continuousOn
    (fun z _ => H.d z)
  have hd := ht z (hz.2.le.trans hy)
  rw [he,lt_div_iff₀ (sub_pos.mpr hxy)] at hd
  linarith

lemma step (l u : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, l ≤ x → x < y → y ≤ u →
      -m * (y-x) < (V (y+δ)-V y) - (V (x+δ)-V x) := by
  obtain ⟨ε,hε,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=l) (b:=u+1)).uniformContinuousOn_of_continuous H.dc.continuousOn) m hm
  obtain ⟨δ,hδ₀,hδ'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ'
  refine ⟨δ,hδ₀,?_⟩
  intro x y hx hxy hy
  let g := fun z : ℝ => V (z+δ)-V z
  have hD (z : ℝ) : HasDerivAt g (deriv V (z+δ)-deriv V z) z := by
    have h₁ := (H.d (z+δ)).comp_of_eq z ((hasDerivAt_id' z).add_const δ) rfl
    rw [mul_one] at h₁
    exact h₁.sub (H.d z)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g (fun z => deriv V (z+δ)-deriv V z)
    hxy (fun z _ => (hD z).continuousAt.continuousWithinAt) (fun z _ => hD z)
  have h₁ := hx.trans hz.1.le
  have h₂ := hz.2.le.trans hy
  have h₃ := hδ (z+δ) ⟨by linarith,by linarith⟩ z ⟨h₁,by linarith⟩ (by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ₀]
    exact hδ₁)
  rw [Real.dist_eq,he,abs_lt] at h₃
  exact (lt_div_iff₀ (sub_pos.mpr hxy)).mp h₃.1

end SmoothDown

def Obstruction (V W : ℝ → ℝ) (τ l u k : ℝ) : Prop :=
  ∃ x y : ℝ, l ≤ x+τ ∧ x < y ∧ y+τ ≤ u ∧ diff V W τ x < 0 ∧
    k*(traceV V x-traceV V y) ≤ diff V W τ y - diff V W τ x

theorem sliding (hf : SmoothDown (traceV V)) (hg : SmoothDown (traceV W))
    {A l u k : ℝ} (hk : 0 < k)
    (ho : ∀ τ, A ≤ τ → ¬ Steady V W τ → Obstruction V W τ l u k) :
    Steady V W A := by
  obtain ⟨m,hm,h₁⟩ := hg.steep l u
  obtain ⟨t,h₂⟩ := hf.flat hm
  let Bad := {τ | A ≤ τ ∧ ¬ Steady V W τ}
  have hb : u-t ∈ upperBounds Bad := by
    intro τ hτ
    by_contra! hbad
    obtain ⟨x,y,hx,hxy,hy,_,hd⟩ := ho τ hτ.1 hτ.2
    have hh := h₁ (x+τ) (y+τ) hx (by linarith) hy
    have hi := h₂ x y hxy (by linarith)
    unfold diff at hd
    linarith only [hh,hi,hd,mul_pos hk (sub_pos.mpr (hf.anti hxy))]
  have hbb : BddAbove Bad := ⟨u-t,hb⟩
  obtain ⟨n,hn,h₃⟩ := hf.steep (l-(u-t)) (u-A)
  obtain ⟨δ,hδ,h₄⟩ := hg.step l u (mul_pos hk hn)
  by_contra h
  have hne : Bad.Nonempty := ⟨A,le_rfl,h⟩
  obtain ⟨τ,hτ,hτ'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup Bad) hδ)
  have hle := hb hτ
  obtain ⟨x,y,hx,hxy,hy,hd,hh⟩ := ho τ hτ.1 hτ.2
  have hh' := h₃ x y (by linarith) hxy (by linarith [hτ.1])
  have hv := h₄ (x+τ) (y+τ) hx (by linarith) hy
  have hw := hg.anti (show x+τ<x+τ+δ by linarith)
  have hnew : τ+δ ∈ Bad := by
    refine ⟨by linarith [hτ.1],fun hs => ?_⟩
    have hd' : diff V W (τ+δ) x < 0 := by
      rw [diff] at hd ⊢
      rw [← add_assoc]
      linarith only [hd,hw]
    have hineq := hs x y hxy hd'
    unfold diff at hineq hh
    rw [← add_assoc,← add_assoc] at hineq
    linarith only [hineq,hh,hv,mul_le_mul_of_nonneg_left hh' hk.le]
  exact (not_le.mpr (by linarith : sSup Bad < τ+δ)) (le_csSup hbb hnew)

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma law_le {x y : ℝ} (hp : 2 ≤ p) (hq : p < q) (hx : 0 < x)
    (hf : floorU p q ≤ x) (h : x ≤ y) : law p q x ≤ law p q y := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (law_mono hp hq hx hf h).le

lemma trace_law (h : Occupied a R U V) {x : ℝ} (hx : Real.exp x < R) :
    traceV V x = Real.log (law a.p a.q (U (Real.exp x))) := by
  rw [traceV,portal,h.law _ ⟨(Real.exp_pos _).le,hx⟩,law]

def margin (p q b D : ℝ) := Real.log (law p q (D*b)) - Real.log (law p q b)
def reward (q c D : ℝ) := (1-D^(q-2))/(1+c^(q-2))^2

lemma margin_neg (hp : 2 ≤ p) (hq : p < q) {b D : ℝ}
    (hb : 0 < b) (hD : 0 < D) (hD' : D < 1) (hf : floorU p q ≤ D*b) :
    margin p q b D < 0 :=
  sub_neg.mpr (Real.log_lt_log (law_pos _ _ (mul_pos hD hb))
    (law_mono hp hq (mul_pos hD hb) hf (mul_lt_of_lt_one_left hb hD')))

lemma reward_pos {c D : ℝ} (hq : 2 < q) (hc : 0 < c) (hD : 0 < D) (hD' : D < 1) :
    0 < reward q c D :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one hD.le hD' (sub_pos.mpr hq))) (by positivity)

lemma bad_pressure (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ x y b D d : ℝ} (hb : 0 < b)
    (hD : 0 < D) (hD' : D < 1) (hf : floorU a.p a.q ≤ D*b) (hd : 0 < d)
    (hd' : d ≤ D) (hxy : x < y) (hy : Real.exp y < R)
    (hy' : Real.exp (y+τ) < S) (hu : b ≤ U (Real.exp y))
    (hxG : G (Real.exp (x+τ)) < d*U (Real.exp x))
    (hyG : d*U (Real.exp y) < G (Real.exp (y+τ))) :
    diff V W τ x < margin a.p a.q b D ∧
      reward a.q (U 0) D * (traceV V x-traceV V y) ≤ diff V W τ y - diff V W τ x := by
  let u := U (Real.exp x)
  let v := U (Real.exp y)
  let t := max d (floorU a.p a.q / v)
  have hv : 0 < v := hb.trans_le hu
  have hx : Real.exp x < R := (Real.exp_lt_exp.mpr hxy).trans hy
  have hx' : Real.exp (x+τ) < S :=
    (Real.exp_lt_exp.mpr (show x+τ < y+τ by linarith)).trans hy'
  have hvu : v < u := h.anti ⟨(Real.exp_pos _).le,hx⟩
    ⟨(Real.exp_pos _).le,hy⟩ (Real.exp_lt_exp.mpr hxy)
  have huc : u ≤ U 0 := h.top _ (Real.exp_pos _).le
  have htv : t*v = max (d*v) (floorU a.p a.q) := by
    unfold t
    rw [max_mul_of_nonneg _ _ hv.le,div_mul_cancel₀ _ hv.ne']
  have h₀ : 0 < t := hd.trans_le (le_max_left _ _)
  have htD : t ≤ D := max_le hd' ((div_le_iff₀ hv).mpr
    (hf.trans (mul_le_mul_of_nonneg_left hu hD.le)))
  have hfl : floorU a.p a.q ≤ t*v := by rw [htv]; exact le_max_right _ _
  have hxt : G (Real.exp (x+τ)) < t*u :=
    hxG.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (hv.trans hvu).le)
  have hyt : t*v ≤ G (Real.exp (y+τ)) := by
    rw [htv]
    exact max_le hyG.le (g.floor _ ⟨(Real.exp_pos _).le,hy'⟩)
  have h₁ : Real.log (law a.p a.q (G (Real.exp (x+τ)))) < Real.log (law a.p a.q (t*u)) :=
    Real.log_lt_log (law_pos _ _ (g.pos _ ⟨(Real.exp_pos _).le,hx'⟩))
      (law_mono hp ha.q_gt_p (g.pos _ ⟨(Real.exp_pos _).le,hx'⟩)
        (g.floor _ ⟨(Real.exp_pos _).le,hx'⟩) hxt)
  have h₂ := Real.log_le_log (law_pos _ _ (mul_pos h₀ hv))
    (law_le hp ha.q_gt_p (mul_pos h₀ hv) hfl hyt)
  obtain ⟨h₃,h₄⟩ := pressure_gap hp ha.q_gt_p hb ((hu.trans hvu.le).trans huc)
    hD hD' hf h₀ htD hu hvu huc hfl
  unfold diff margin reward
  rw [trace_law h hx,trace_law h hy,trace_law g hx',trace_law g hy']
  simp only [u,v] at h₁ h₂ h₃ h₄
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma subfloor (h : Occupied a R U V) {r : ℝ} (hr : 0 ≤ r) (hr' : r < R) :
    floorU a.p a.q < U r := by
  obtain ⟨s,h₁,h₂⟩ := exists_between hr'
  have hs : s ∈ Ico (0:ℝ) R := ⟨hr.trans h₁.le,h₂⟩
  exact (h.floor _ hs).trans_lt (h.anti ⟨hr,hr'⟩ hs h₁)

lemma steady_above (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0)
    {A : ℝ} (hA : 0 < A) (hsep : Real.log S-A < Real.log R) :
    Steady V W A := by
  let r := Real.exp (Real.log S-A)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < R := (Real.exp_lt_exp.mpr hsep).trans_eq (Real.exp_log h.rad)
  let b := U r
  have hb : 0 < b := h.pos _ ⟨hr.le,hr'⟩
  let d₀ := Real.exp (-(a.alpha*A)/a.p)
  have hd₀ : 0 < d₀ := Real.exp_pos _
  have hd₁ : d₀ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha.alpha_pos hA)) ha.p_pos)
  let D := max d₀ (floorU a.p a.q / b)
  have hD : 0 < D := hd₀.trans_le (le_max_left _ _)
  have hD' : D < 1 := max_lt hd₁ ((div_lt_one hb).mpr (subfloor h hr.le hr'))
  have hf : floorU a.p a.q ≤ D*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have hm := margin_neg hp ha.q_gt_p hb hD hD' hf
  have hx := Real.log_le_log (h.vpos 0 (mem_Ici.mpr le_rfl)) h₀
  obtain ⟨l,hl⟩ := eventually_atBot.mp (g.trace_bot.eventually (eventually_gt_nhds
    (show margin a.p a.q b D + Real.log (V 0) < Real.log (W 0) by linarith)))
  have hk := reward_pos (hp.trans_lt ha.q_gt_p) (h.pos 0 ⟨le_rfl,h.rad⟩) hD hD'
  refine sliding (h.trace_reg ha hα) (g.trace_reg ha hα) (l:=l) (u:=Real.log S) hk ?_
  intro τ hτ hs
  obtain ⟨d,x,y,hd,hd',hxy,hxG,hyG⟩ := bad_input ha hα h g hs
  have hdy : d ≤ D := by
    refine hd'.le.trans (le_trans (b:=d₀) ?_ (le_max_left _ _))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hτ ha.alpha_pos.le)) ha.p_pos.le)
  have hy' : Real.exp (y+τ) < S := by
    by_contra! hS
    rw [g.zero _ hS] at hyG
    exact (not_lt.mpr (mul_nonneg hd.le (h.nn _ (Real.exp_pos _).le))) hyG
  have hyS : y+τ < Real.log S := (Real.lt_log_iff_exp_lt g.rad).mpr hy'
  have hyr : Real.exp y < r := Real.exp_lt_exp.mpr (by linarith)
  have hy := hyr.trans hr'
  have hu : b ≤ U (Real.exp y) :=
    h.anti.antitoneOn ⟨(Real.exp_pos _).le,hy⟩ ⟨hr.le,hr'⟩ hyr.le
  obtain ⟨h₁,h₂⟩ := bad_pressure ha hp h g hb hD hD' hf hd hdy hxy hy hy' hu hxG hyG
  refine ⟨x,y,?_,hxy,hyS.le,h₁.trans hm,h₂⟩
  by_contra! hlt
  unfold diff at h₁
  linarith only [h₁,h.trace_top x,hl _ hlt.le]

lemma steady_limit (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0)
    {A : ℝ} (hA : 0 ≤ A) (hsep : Real.log S-A ≤ Real.log R) :
    Steady V W A := by
  intro x y hxy hneg
  have hc (z : ℝ) : Continuous (fun τ => diff V W τ z) :=
    ((g.trace_reg ha hα).cts.comp (continuous_const.add continuous_id)).sub continuous_const
  apply le_of_tendsto_of_tendsto (f:=fun τ => diff V W τ y) (g:=fun τ => diff V W τ x)
    (b:=𝓝[>] A) ((hc y).continuousWithinAt) ((hc x).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,((hc x).continuousWithinAt (x:=A)
    (s:=Ioi A)).eventually (eventually_lt_nhds hneg)] with τ hτ hτ'
  have hlt : A < τ := hτ
  exact steady_above ha hp hα h g h₀ (hA.trans_lt hlt) (by linarith) x y hxy hτ'

end HOContSlide
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 HOContAngular
open scoped ENNReal RealInnerProductSpace
namespace HOContSlide
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma diff_lt (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ x : ℝ}
    (hx : Real.exp x < R) (hx' : Real.exp (x+τ) < S)
    (hu : G (Real.exp (x+τ)) < U (Real.exp x)) : diff V W τ x < 0 := by
  have hm : Real.exp (x+τ) ∈ Ico (0:ℝ) S := ⟨(Real.exp_pos _).le,hx'⟩
  rw [diff,trace_law h hx,trace_law g hx',sub_neg]
  exact Real.log_lt_log (law_pos _ _ (g.pos _ hm))
    (law_mono hp ha.q_gt_p (g.pos _ hm) (g.floor _ hm) hu)

lemma source_order (ha : a.IsAdmissible) (h : Occupied a R U V)
    (g : Occupied a S G W) {τ : ℝ}
    (hsrc : ∀ r : ℝ, 0 < r → U r ≤ G (Real.exp τ*r)) (x : ℝ) :
    portal V x ≤ Real.exp (-(a.alpha*τ))*portal W (x+τ) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨hi,h₁⟩ := h.integral_repr ha he 0 x
  obtain ⟨hj,h₂⟩ := g.integral_repr ha he τ x
  simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero] at h₁
  rw [← h₁,← h₂]
  apply integral_mono hi hj
  intro r
  apply mul_le_mul_of_nonneg_left _ (wing_pos _ _ _).le
  unfold loadR srcU
  rw [Real.exp_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.nn _ r.2.out.le)
    (hsrc _ r.2.out) ha.p_pos.le) (mul_nonneg (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
      (Real.rpow_nonneg r.2.out.le _))

lemma edge_order (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0) : S ≤ R := by
  by_contra! hs
  let τ := Real.log S-Real.log R
  have ht : 0 < τ := sub_pos.mpr (Real.log_lt_log h.rad hs)
  have hz : Real.log R+τ = Real.log S := by unfold τ; ring
  have hh := steady_limit ha hp hα h g h₀ ht.le (by linarith)
  have hdiff : diff V W τ (Real.log R) = 0 := by
    rw [diff,hz,traceV,traceV,portal,portal,Real.exp_log h.rad,Real.exp_log g.rad,
      h.edge,g.edge,sub_self]
  have hsrc (r : ℝ) (hr : 0 < r) : U r ≤ G (Real.exp τ*r) := by
    rcases lt_or_ge r R with hr'|hr'
    · have hv := Real.log_lt_log hr hr'
      have he : Real.exp (Real.log r+τ) = Real.exp τ*r := by
        rw [add_comm,Real.exp_add,Real.exp_log hr]
      have hm : Real.exp (Real.log r+τ) < S := (Real.exp_lt_exp.mpr
        (show Real.log r+τ < Real.log S by linarith)).trans_eq (Real.exp_log g.rad)
      by_contra! hlt
      have hl := diff_lt ha hp h g ((Real.exp_log hr).trans_lt hr') hm
        (by rw [he,Real.exp_log hr];exact hlt)
      linarith only [hh _ _ hv hl,hl,hdiff]
    · rw [h.zero _ hr']
      exact g.nn _ (mul_pos (Real.exp_pos _) hr).le
  have ht' := source_order ha h g hsrc (Real.log R)
  have hh' : W S = V R := g.edge.trans h.edge.symm
  rw [hz,portal,portal,Real.exp_log g.rad,Real.exp_log h.rad,hh'] at ht'
  exact (not_le.mpr (mul_lt_of_lt_one_left (h.vpos R h.rad.le)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha.alpha_pos ht))))) ht'

lemma sorted (ha : a.IsAdmissible) (hp : 2 ≤ a.p) (hα : 2 < a.alpha)
    (h : Occupied a R U V) (g : Occupied a S G W) (h₀ : V 0 ≤ W 0) :
    SingleOrder U G := by
  have hs := edge_order ha hp hα h g h₀
  have hh := steady_limit ha hp hα h g h₀ (A:=0) le_rfl
    (by rw [sub_zero];exact Real.log_le_log g.rad hs)
  intro x y hx hxy hlt
  by_contra! hgt
  have hy := hx.trans hxy
  have hyS : y < S := by
    by_contra! hS
    rw [g.zero _ hS] at hgt
    exact hgt.not_ge (h.nn _ hy.le)
  have h₁ : diff V W 0 (Real.log x) < 0 := diff_lt ha hp h g
    (by rw [Real.exp_log hx];exact (hxy.trans hyS).trans_le hs)
    (by rw [add_zero,Real.exp_log hx];exact hxy.trans hyS)
    (by rw [add_zero,Real.exp_log hx];exact hlt)
  have h₂ : diff W V 0 (Real.log y) < 0 := diff_lt ha hp g h
    (by rw [Real.exp_log hy];exact hyS)
    (by rw [add_zero,Real.exp_log hy];exact hyS.trans_le hs)
    (by rw [add_zero,Real.exp_log hy];exact hgt)
  have h₃ := (hh _ _ (Real.log_lt_log hx hxy) h₁).trans_lt h₁
  rw [diff,add_zero] at h₂ h₃
  linarith only [h₂,h₃]

theorem orderLaw : OrderLaw := by
  intro a R S U G V W ha _ hα hp h g
  rcases le_total (V 0) (W 0) with hc|hc
  · exact Or.inl (sorted ha hp hα h g hc)
  · exact Or.inr (sorted ha hp hα g h hc)

end HOContSlide
end
end
