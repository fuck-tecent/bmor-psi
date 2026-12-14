import Conjectures.Tfc.Tf052.Prior45Radial
import Mathlib

section PartIndexBase
namespace TF45Base
noncomputable section
open Filter Topology N11
open Spectral079.Gal hiding H
variable {N : ℕ} {T : Op N} {U : ℕ → Op N}


lemma indexSym {A : Op N} (hs : A.toLinearMap.IsSymmetric) :
    (IdH N-A).toLinearMap.IsSymmetric := by
  have h : (IdH N).toLinearMap.IsSymmetric := fun _ _ => rfl
  exact h.sub hs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma projected (T : (E →L[ℝ] E)) (hs : T.toLinearMap.IsSymmetric)
    (x g : E) (b : ℝ) :
    quad T (x-b • g) = quad T x-2*b*inner ℝ g (T x)+b^2*quad T g := by
  unfold quad
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,symmetric hs x g]
  ring

lemma negHyper {L : (E →L[ℝ] E)} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    {f : E →ₗ[ℝ] ℝ} (hf : ∀ x, f x=0 → 0≤quad L x) :
    ∀ x, inner ℝ g (L x)=0 → 0≤quad L x := by
  have hfg : f g ≠ 0 := fun h => hg.not_ge (hf g h)
  intro x hx
  let b := f x/f g
  have h := hf (x-b • g) (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hfg,sub_self])
  rw [projected L hs,hx,mul_zero,sub_zero] at h
  exact le_trans h (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hg.le))

lemma indexAdjust {L : (E →L[ℝ] E)} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    (hr : ∀ x, inner ℝ g (L x)=0 → 0≤quad L x) (x : E) :
    0 ≤ quad L x - (inner ℝ g (L x))^2 / quad L g := by
  let b := inner ℝ g (L x)/quad L g
  have h := hr (x-b • g) (by
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right]
    change inner ℝ g (L x) - b*quad L g=0
    unfold b;rw [div_mul_cancel₀ _ hg.ne,sub_self])
  rw [projected L hs] at h
  apply h.trans
  apply le_of_eq
  unfold b
  have hn := hg.ne
  field_simp
  ring

lemma indexForm (g : E) (L : (E →L[ℝ] E)) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ x, f x=inner ℝ g (L x) :=
  ⟨{ toFun := fun x => inner ℝ g (L x)
     map_add' := fun x y => by rw [map_add,inner_add_right]
     map_smul' := fun b x => by simp only [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul] },
   fun _ => rfl⟩

theorem negClosedAux {T : E →L[ℝ] E} {U : ℕ → E →L[ℝ] E} (hs : ∀ᶠ j in atTop, (U j).toLinearMap.IsSymmetric)
    (h : Tendsto U atTop (𝓝 T)) (hn : ∀ᶠ j in atTop, Negative (ContinuousLinearMap.id ℝ E-U j))
    (he : ∃ g, quad (ContinuousLinearMap.id ℝ E-T) g < 0) : Negative (ContinuousLinearMap.id ℝ E-T) := by
  obtain ⟨g,hg⟩ := he
  refine ⟨g,hg,?_⟩
  intro x hx
  have hsym (j) (hj : (U j).toLinearMap.IsSymmetric) :
      (ContinuousLinearMap.id ℝ E-U j).toLinearMap.IsSymmetric := by
    have h0 : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ => rfl
    exact h0.sub hj
  have hl := h.const_sub (ContinuousLinearMap.id ℝ E)
  have happ (z : E) : Continuous (fun A : E →L[ℝ] E => A z) :=
    continuous_id.clm_apply continuous_const
  have hq (z : E) : Tendsto (fun j => quad (ContinuousLinearMap.id ℝ E-U j) z) atTop
      (𝓝 (quad (ContinuousLinearMap.id ℝ E-T) z)) := tendsto_const_nhds.inner (𝕜:=ℝ) (((happ z).tendsto _).comp hl)
  have hb : Tendsto (fun j => inner ℝ g ((ContinuousLinearMap.id ℝ E-U j) x)) atTop
      (𝓝 (inner ℝ g ((ContinuousLinearMap.id ℝ E-T) x))) :=
    tendsto_const_nhds.inner (𝕜:=ℝ) (((happ x).tendsto _).comp hl)
  have hh := (hq x).sub ((hb.pow 2).div (hq g) hg.ne)
  change inner ℝ g ((ContinuousLinearMap.id ℝ E-T) x) = 0 at hx
  rw [hx,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [hs,hn,(hq g).eventually (gt_mem_nhds hg)] with j hj hnj hgj
  obtain ⟨y,_,hy⟩ := hnj
  obtain ⟨f,hf⟩ := indexForm y (ContinuousLinearMap.id ℝ E-U j)
  exact indexAdjust (hsym j hj) hgj (negHyper (hsym j hj) hgj (f:=f)
    (fun z hz => hy z ((hf z).symm.trans hz))) x

theorem negClosed (hs : ∀ᶠ j in atTop, (U j).toLinearMap.IsSymmetric)
    (h : Tendsto U atTop (𝓝 T)) (hn : ∀ᶠ j in atTop, N11.Neg (U j))
    (he : ∃ g, quad (IdH N-T) g < 0) : N11.Neg T := by
  exact negClosedAux hs h hn he

end
end TF45Base
end PartIndexBase

section PartIndex
namespace TF45Base
noncomputable section
open Filter Topology N11
open Spectral079.Gal hiding H
variable {N : ℕ} {T : Op N} {U : ℕ → Op N}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma indexGap {A : E →L[ℝ] E} (hc : IsCompactOperator A)
    (he : ¬∃x:E,A x=x ∧ x≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ x:E,c*‖x‖ ≤ ‖(ContinuousLinearMap.id ℝ E - A) x‖ := by
  have hn : ¬ Module.End.HasEigenvalue A.toLinearMap (1:ℝ) := by
    intro h
    obtain ⟨x,hx,hne⟩ := h.exists_hasEigenvector
    exact he ⟨x,by simpa using Module.End.mem_eigenspace_iff.mp hx,hne⟩
  have h := IsCompactOperator.antilipschitz_of_not_hasEigenvalue (T:=A) hc one_ne_zero hn
  rw [antilipschitzWith_iff_exists_mul_le_norm] at h
  obtain ⟨c,hc',hh⟩ := h
  refine ⟨c,hc',fun x => ?_⟩
  rw [sub_apply,norm_sub_rev]
  simpa only [one_smul,sub_apply,one_apply_eq_self,ContinuousLinearMap.id_apply] using hh x

lemma indexUpper {L : E →L[ℝ] E} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0) (x : E) :
    quad L x - (inner ℝ g (L x))^2 / quad L g ≤
      (‖L‖+‖L g‖^2/(-quad L g))*‖x‖^2 := by
  have hu : |inner ℝ g (L x)| ≤ ‖L g‖*‖x‖ := by
    rw [←hs.apply_clm,←Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow] at hb
  rw [add_mul,div_mul_eq_mul_div,div_neg,←sub_eq_add_neg]
  exact sub_le_sub (upper L x) (div_le_div_of_nonpos_of_le hg.le hb)

set_option maxHeartbeats 500000 in
lemma indexCoercive {L : E →L[ℝ] E} (hs : L.toLinearMap.IsSymmetric)
    {g : E} (hg : quad L g<0)
    (hr : ∀ x, inner ℝ g (L x)=0 → 0≤quad L x)
    {c : ℝ} (hc : 0<c) (hL : ∀ x:E,c*‖x‖ ≤ ‖L x‖) :
    ∃ η : ℝ, 0<η ∧ ∀ x,inner ℝ g (L x)=0 → η*‖x‖^2 ≤ quad L x := by
  let d := ‖L‖+‖L g‖^2/(-quad L g)
  have hd : 0<d+1 := by have := neg_pos.mpr hg; unfold d;positivity
  let b := (d+1)⁻¹
  have hb : 0<b := inv_pos.mpr hd
  refine ⟨b*c^2,by positivity,fun x hx => ?_⟩
  have h := indexAdjust hs hg hr (x-b • L x)
  rw [projected L hs,map_sub,map_smul,inner_sub_right,real_inner_smul_right,hx,zero_sub,neg_sq,
    real_inner_self_eq_norm_sq,mul_pow] at h
  have h1 : b*‖L x‖^2 ≤ quad L x := by
    have hu := mul_le_mul_of_nonneg_left (indexUpper hs hg (L x)) (sq_nonneg b)
    change b^2*_ ≤ b^2*(d*‖L x‖^2) at hu
    have hh : b*(d+1)=1 := inv_mul_cancel₀ hd.ne'
    linear_combination h + hu + b*‖L x‖^2 * hh + mul_nonneg (sq_nonneg b) (sq_nonneg ‖L x‖)
  rw [mul_assoc,←mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hL x) 2) hb.le).trans h1

lemma indexOpenAux {A : E →L[ℝ] E} (hs : A.toLinearMap.IsSymmetric)
    (hc : IsCompactOperator A) (hn : Negative (ContinuousLinearMap.id ℝ E-A))
    (he : ¬∃x:E,A x=x ∧ x≠0) :
    ∀ᶠ B in 𝓝 A, B.toLinearMap.IsSymmetric → Negative (ContinuousLinearMap.id ℝ E-B) := by
  let I := ContinuousLinearMap.id ℝ E
  obtain ⟨g,hg,hr⟩ := hn
  obtain ⟨c,hc0,hc1⟩ := indexGap hc he
  have hi : I.toLinearMap.IsSymmetric := fun _ _ => rfl
  obtain ⟨η,hη,hη1⟩ := indexCoercive (L:=I-A) (hi.sub hs) hg hr hc0 hc1
  obtain ⟨f,hf⟩ := indexForm g (I-A)
  have hq : Continuous (fun B : E →L[ℝ] E => quad (I-B) g) :=
    continuous_const.inner ((continuous_const.sub continuous_id).clm_apply continuous_const)
  filter_upwards [(hq.tendsto A).eventually (gt_mem_nhds hg), Metric.ball_mem_nhds A hη] with B hB hlt
  intro hsym
  refine ⟨g,hB,negHyper (L:=I-B) (hi.sub hsym) hB (f:=f) ?_⟩
  intro x hx
  have h1 := hη1 x ((hf x).symm.trans hx)
  have h2 := upper (B-A) x
  have hb : ‖B-A‖ < η := by rwa [Metric.mem_ball,dist_eq_norm] at hlt
  have h3 := h2.trans ((mul_le_mul_of_nonneg_right hb.le (sq_nonneg _)).trans h1)
  change 0≤quad (I-B) x
  simp only [quad,sub_apply,inner_sub_right] at h3 ⊢
  linarith

theorem negOpen (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (hn : N11.Neg T) (he : ¬∃f:H N,T f=f ∧ f≠0) :
    ∀ᶠ A in 𝓝 T, A.toLinearMap.IsSymmetric → N11.Neg A :=
  indexOpenAux hs hc hn he

end
end TF45Base
end PartIndex

section PartNormCompact
open Filter Topology ContinuousLinearMap
namespace TF45Base

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem leftNorm {L : E →L[ℝ] E} (hc : IsCompactOperator L)
    (F : ℕ → E →L[ℝ] E) (C : ℝ) (hb : ∀ n, ‖F n‖ ≤ C)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(F n).comp L‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (norm_nonneg _),?_⟩
  intro ε he
  by_contra h
  rw [not_eventually] at h
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop h
  have hex (n) : ∃ x : E, ‖x‖ = 1 ∧ ε/2 < ‖F (k n) (L x)‖ := by
    by_contra! hx
    exact hbad n ((opNorm_le_of_unit_norm (f:=(F (k n)).comp L)
      (show 0≤ε/2 by positivity) hx).trans_lt (by linarith))
  choose x hx hx' using hex
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=L.toLinearMap) hc 1
  obtain ⟨z,_,j,hj,ht⟩ := hS.tendsto_subseq (x:=fun i => L (x i))
    (fun i => hsub ⟨x i,by simp [hx],rfl⟩)
  have hf := ((hl z).comp (hk.tendsto_atTop.comp hj.tendsto_atTop)).norm
  have hg := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul C
  have hle := ge_of_tendsto' (hg.add hf) (b:=ε/2) (fun n =>
    (hx' (j n)).le.trans ((norm_le_norm_sub_add _ (F (k (j n)) z)).trans
      (add_le_add_left (by
        rw [← map_sub]
        exact ((F _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) _)))
  simp only [mul_zero,norm_zero,zero_add] at hle
  linarith

theorem sandwich {L : E →L[ℝ] E} (hc : IsCompactOperator L) (hs : adjoint L = L)
    (F : ℕ → E →L[ℝ] E) (G : E →L[ℝ] E) (C : ℝ)
    (hb : ∀ n, ‖F n‖ ≤ C) (hf : ∀ n, adjoint (F n) = F n) (hg : adjoint G = G)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => (F n).comp (L.comp (F n))) atTop (𝓝 (G.comp (L.comp G))) := by
  have ht := leftNorm hc (fun n => F n-G) (C+‖G‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add_left (hb n) _))
    (fun x => by simpa using (hl x).sub_const (G x))
  have hm : Tendsto (fun n => ‖(F n-G).comp L‖ * C + ‖G‖ * ‖(F n-G).comp L‖) atTop (𝓝 0) :=
    by simpa only [mul_zero,zero_mul,add_zero] using (ht.mul_const C).add (ht.const_mul ‖G‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hm
  apply (norm_sub_le_norm_sub_add_norm_sub _ (G.comp (L.comp (F n))) _).trans
  rw [← sub_comp,← comp_sub,← comp_sub]
  have e : ‖L.comp (F n-G)‖ = ‖(F n-G).comp L‖ := by
    rw [← adjoint.norm_map,adjoint_comp,map_sub,hf,hg,hs]
  apply add_le_add
  · rw [← comp_assoc]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · exact (opNorm_comp_le _ _).trans_eq (by rw [e])
end TF45Base
end PartNormCompact

section PartNormWeight
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

theorem powerWt (hn : 1≤N) (ha : 0<α) (ham : α < min 2 (N:ℝ)) (hg : α<γ) :
    Wt N α (fun r => (1+r)^(-γ)) := by
  have han := (lt_min_iff.mp ham).2
  have hg' := ha.trans hg
  refine ⟨hn,ha,ham,?_,?_,?_,?_⟩
  · intro r hr
    exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos hr) _
  · intro x hx y _ hxy
    exact Real.rpow_lt_rpow_of_neg (add_pos_of_pos_of_nonneg one_pos hx)
      (by linarith) (neg_neg_of_pos hg')
  · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos hx).ne'
  have hp : (0:ℝ) < N := ha.trans han
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 1 ((N:ℝ)/γ) < N/α from
    max_lt (by rw [lt_div_iff₀ ha]; linarith) (div_lt_div_of_pos_left hp ha hg))
  obtain ⟨ht1,ht2⟩ := max_lt_iff.mp ht
  have htp : 0<t := by linarith
  refine ⟨t,ht1,ht',?_⟩
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr htp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal htp.le]
  have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
    rw [finrank_euclideanSpace_fin,mul_comm]
    exact (div_lt_iff₀ hg').mp ht2
  refine (integrable_one_add_norm hh).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
    neg_mul]

end TF45Base
end
end PartNormWeight

section PartNormFactor
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

open ContinuousLinearMap

def ratio (γ : ℝ) (w : ℝ → ℝ) (x : Space N) :=
  Real.sqrt (w ‖x‖) / Real.sqrt ((1+‖x‖)^(-γ))

set_option maxHeartbeats 600000 in
lemma factor {L : Op N} (hL : Acts α (fun r => (1+r)^(-γ)) L)
    (hc : 0<C) (w : ℝ→ℝ) (hm : Measurable (fun x:Space N => w ‖x‖))
    (hb : ∀ᵐ x:Space N ∂volume,0≤w ‖x‖ ∧ w ‖x‖≤C*(1+‖x‖)^(-γ)) :
    ∃ M : Op N, adjoint M = M ∧ ‖M‖ ≤ Real.sqrt C ∧
      (∀ f : H N,∀ᵐ x ∂volume, (M f).val x=ratio γ w x*f.val x) ∧
      (∀ᵐ x : Space N ∂volume, ‖ratio γ w x‖ ≤ Real.sqrt C) ∧
      Acts α w (M.comp (L.comp M)) := by
  have hp (x : Space N) : 0 < (1+‖x‖)^(-γ) := by positivity
  have hr : Measurable (ratio (N:=N) γ w) :=
    hm.sqrt.div (((measurable_const.add measurable_norm).pow_const _).sqrt)
  have hr' : ∀ᵐ x : Space N ∂volume, ‖ratio γ w x‖ ≤ Real.sqrt C := by
    filter_upwards [hb] with x hx
    unfold ratio
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (Real.sqrt_pos.mpr (hp x)),
      ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hx.2
  obtain ⟨M,hs,hM⟩ := Spectral079.mul_radial hr.aestronglyMeasurable hr'
    ⟨fun r => Real.sqrt (w r) / Real.sqrt ((1+r)^(-γ)),.of_forall fun _ => rfl⟩
  have had : adjoint M = M := isSelfAdjoint_iff_isSymmetric.mpr hs
  refine ⟨M,had,?_,hM,hr',?_,(hL.cp.comp_clm M).clm_comp M,?_⟩
  · apply M.opNorm_le_bound (Real.sqrt_nonneg C)
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul (f:=(M f).val) (g:=f.val)
    filter_upwards [hM f,hr'] with x hx hu
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · apply isSelfAdjoint_iff_isSymmetric.mp
    have hl : adjoint L = L := isSelfAdjoint_iff_isSymmetric.mpr hL.sym
    change adjoint (M.comp (L.comp M)) = M.comp (L.comp M)
    rw [adjoint_comp,adjoint_comp,had,hl,comp_assoc]
  · intro f
    have e (x : Space N) :
        ratio γ w x * Real.sqrt ((1+‖x‖)^(-γ)) = Real.sqrt (w ‖x‖) :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp x)).ne'
    filter_upwards [hM (L (M f)),hL.act (M f)] with x hx hy
    rw [comp_apply,comp_apply,hx,hy,← mul_assoc,e]
    congr 1
    apply integral_congr_ae
    filter_upwards [hM f] with y hy
    rw [hy,← e y]
    ring

lemma acts_unique {w : ℝ→ℝ} {T U : Op N} (ht : Acts α w T) (hu : Acts α w U) :
    T = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ht.act f,hu.act f] with x hx hy using hx.trans hy.symm
end TF45Base
end
end PartNormFactor

section PartNormStrong
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

theorem multStrong (M : ℕ→Op N) (P : Op N)
    (a : ℕ→Space N→ℝ) (b : Space N→ℝ)
    (hm : ∀ n,∀ f : H N,∀ᵐ x ∂volume,(M n f).val x=a n x*f.val x)
    (hp : ∀ f : H N,∀ᵐ x ∂volume,(P f).val x=b x*f.val x)
    (hb : ∀ n,∀ᵐ x ∂volume, ‖a n x‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 (b x))) (f : H N) :
    Tendsto (fun n => M n f) atTop (𝓝 (P f)) := by
  let F := fun n => (M n f).val - (P f).val
  have hF (n) : ∀ᵐ x ∂volume, F n x = (a n x - b x)*f.val x := by
    filter_upwards [Lp.coeFn_sub (M n f).val (P f).val, hm n f, hp f] with x hx hy hz
    simpa only [F,Pi.sub_apply,sub_mul,hy,hz] using hx
  have hbb : ∀ᵐ x ∂volume, ‖b x‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hb,hl] with x hx hy
    exact le_of_tendsto' hy.norm hx
  have h : Tendsto (fun n => ∫ x, (F n x)^2) atTop (𝓝 (∫ _x : Space N, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (C+C)^2 * (f.val x)^2)
    · exact fun n => (Lp.aestronglyMeasurable (F n)).pow 2
    · exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f.val)).mp
        (Lp.memLp f.val)).const_mul _
    · intro n
      filter_upwards [hF n,hb n,hbb] with x hx hy hz
      rw [hx,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_sub_le _ _).trans (add_le_add hy hz)) _
    · filter_upwards [ae_all_iff.mpr hF,hl] with x hx hy
      simp only [hx]
      simpa using (((hy.sub_const (b x)).mul_const (f.val x)).pow 2)
  simp only [integral_zero,← Spectral079.norm_sq_integral] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n => ‖F n‖) atTop (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt
end TF45Base
end
end PartNormStrong

section PartNorm
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

set_option maxHeartbeats 600000 in
theorem normLimit (hn : 1≤N) (ha : 0<α) (ham : α < min 2 (N:ℝ))
    (hg : α<γ) (hc : 0<C) (w : ℕ→ℝ→ℝ) (v : ℝ→ℝ) (T : ℕ→Op N)
    (ht : ∀ n, Acts α (w n) (T n)) (hm : ∀ n,Measurable (fun x:Space N => w n ‖x‖))
    (hm' : Measurable (fun x:Space N => v ‖x‖))
    (hb : ∀ n,∀ᵐ x:Space N ∂volume,0≤w n ‖x‖ ∧ w n ‖x‖≤C*(1+‖x‖)^(-γ))
    (hl : ∀ᵐ x:Space N ∂volume,Tendsto (fun n=> w n ‖x‖) atTop (𝓝 (v ‖x‖))) :
    ∃ U : Op N, Acts α v U ∧ Tendsto T atTop (𝓝 U) := by
  obtain ⟨L,hL,_⟩ := C11.construct (powerWt hn ha ham hg)
  have hb' : ∀ᵐ x:Space N ∂volume,0≤v ‖x‖ ∧ v ‖x‖≤C*(1+‖x‖)^(-γ) := by
    filter_upwards [hl,ae_all_iff.mpr hb] with x hx hy
    exact ⟨ge_of_tendsto' hx (fun n => (hy n).1),le_of_tendsto' hx (fun n => (hy n).2)⟩
  obtain ⟨P,hP,_,hp,_,hu⟩ := factor hL hc v hm' hb'
  choose M hs hM he hbound ht' using fun n => factor hL hc (w n) (hm n) (hb n)
  refine ⟨_,hu,?_⟩
  have hlim : ∀ᵐ x : Space N ∂volume,
      Tendsto (fun n => ratio γ (w n) x) atTop (𝓝 (ratio γ v x)) := by
    filter_upwards [hl] with x hx
    exact hx.sqrt.div_const _
  have H := sandwich hL.cp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hL.sym)
    M P _ hM hs hP (multStrong _ _ _ _ he hp hbound hlim)
  exact H.congr' (.of_forall fun n => acts_unique (ht' n) (ht n))

end TF45Base
end
end PartNorm
