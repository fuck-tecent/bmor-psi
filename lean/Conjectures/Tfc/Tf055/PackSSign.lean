import Conjectures.Tfc.Tf055.PackSEigen
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

-- Conjectures.Tfc.Tf055.Grid
section UnitConjecturesTfcTf055Grid
-- Restriction and the compactness argument adapted from Tf011SmoothTests (Apache-2.0).
-- Here the diagonal multiplier need not be decreasing. Use the free planar model
-- from Tf079Part01.Galerkin after conjugation by the square root of the weight.
noncomputable section
open MeasureTheory TfcTf000 Filter Set Topology Metric
open TF079Planar Spectral079
open Spectral079.Gal hiding H
open scoped Matrix
namespace N55

abbrev IdH (N : ℕ) := ContinuousLinearMap.id ℝ (H N)
def Grid {N : ℕ} (T : Op N) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (D : Projection (IdH N) m) (K : Vals m →ₗ[ℝ] Vals m),
    (∀ x y, K x ⬝ᵥ y = K y ⬝ᵥ x) ∧ Close (IdH N-T) D K δ ∧
    ∀ t : ℝ, 0 < t → IndexOne (dualForm K t) →
      (∃ v, Null (dualForm K t) v ∧ v ≠ 0) →
      ∃ v, K v=t • v ∧ v ≠ 0 ∧ One (D.J v)

section
open ContinuousLinearMap
variable {N : ℕ} {a r : ℝ} {w : ℝ → ℝ}
    (hw : Wt N a w) {E : H N →L[ℝ] Gal.H N r}
    (hE : ∀ f : H N, ∀ᵐ x ∂coreMeasure N r, (E f).val x=√(w ‖x‖)*f.val x)

set_option maxHeartbeats 1000000 in
include hw hE in
private lemma adjValue (u : Gal.H N r) : ∀ᵐ x ∂volume, (adjoint E u).val x =
    (ball 0 r).indicator (fun z => √(w ‖z‖)*u.val z) x := by
  let g := fun z => √(w ‖z‖)*u.val z
  obtain ⟨D,hD⟩ := hw.bound
  have M : MemLp ((ball 0 r).indicator g) 2 volume := by
    rw [memLp_indicator_iff_restrict mbll.nullMeasurableSet]
    apply (lpm u.val).of_le_mul (c:=√D)
      ((C11.measurable hw).sqrt.aestronglyMeasurable.restrict.mul (Lp.aestronglyMeasurable _))
    filter_upwards with x
    rw [Pi.mul_apply]
    rw [norm_mul,n0 (Real.sqrt_nonneg _)]
    exact mR (Real.sqrt_le_sqrt (hD _ (nN x))) (nN _)
  have hr : M.toLp _ ∈ H N := by
    obtain ⟨v,hv⟩ : ∃ v : ℝ → ℝ, ∀ᵐ x ∂coreMeasure N r, u.val x = v ‖x‖ := u.property
    refine ⟨fun t=> if t<r then √(w t)*v t else 0,?_⟩
    filter_upwards [M.coeFn_toLp,(ae_restrict_iff' mbll).mp hv] with x hx hu
    rw [hx]
    by_cases h : x ∈ ball (0:X N) r
    · rw [indicator_of_mem h, ite_eq_left (mbz h)]
      unfold g
      rw [hu h]
    rw [indicator_of_notMem h, ite_eq_right (mt mem_ball_zero_iff.mpr h)]
  suffices adjoint E u=⟨_,hr⟩ by rw [this];exact M.coeFn_toLp
  apply ext_inner_left ℝ
  intro f
  rw [adjoint_inner_right]
  change inner ℝ (E f).val u.val=inner ℝ f.val (M.toLp _)
  simp only [iL2,Real.inner_apply]
  have h : (fun x=>f.val x*(M.toLp _) x)=ᵐ[volume]
      (ball 0 r).indicator (fun x=>f.val x*g x) := by
    filter_upwards [M.coeFn_toLp] with x hx
    rw [hx,←indicator_mul_right]
  rw [ic h,integral_indicator mbll]
  apply ic
  filter_upwards [hE f] with x hx
  unfold g
  rw [hx]; ring

variable {W : Gal.H N r →L[ℝ] Gal.H N r}
    (hW : ∀ u, ∀ᵐ x ∂coreMeasure N r, (W u).val x=(w ‖x‖)⁻¹*u.val x)
include hw hE hW in
private lemma retractE (u : Gal.H N r) : E (adjoint E (W u)) = u := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hE (adjoint E (W u)),rae (adjValue hw hE (W u)),hW u,ram mbll]
    with x hx hy hz h
  rw [hx,hy,indicator_of_mem h,hz,←mul_assoc,Real.mul_self_sqrt (hw.pos _ (nN x)).le,
    mul_inv_cancel_left₀ (hw.pos _ (nN x)).ne']

include hw hE hW in
private lemma oneE (u : Gal.H N r) (h : Osc.OneSide r u.val) :
    One (adjoint E (W u)) := by
  obtain ⟨S,hS,hno⟩ := h
  let p := fun x : X N => √(w ‖x‖)*(w ‖x‖)⁻¹
  have hp (x) : 0 < p x := mul_pos (Real.sqrt_pos.mpr (hw.pos _ (nN x))) (inv_pos.mpr (hw.pos _ (nN x)))
  let A := {x | (adjoint E (W u)).val x ≠ 0 → x ∈ S ∧
    (adjoint E (W u)).val x = p x * u.val x}
  have hA : ∀ᵐ x ∂volume, x ∈ A := by
    filter_upwards [adjValue hw hE (W u),(ae_restrict_iff' mbll).mp (hS.and (hW u))]
      with x hx hy
    intro hn
    by_cases he : x ∈ ball (0:X N) r
    · refine ⟨(hy he).1,?_⟩
      rw [hx, indicator_of_mem he,(hy he).2,←mul_assoc]
    exact False.elim (hn (hx.trans (indicator_of_notMem he _)))
  refine ⟨A,hA,?_⟩
  intro x hx y hy z hz hxy hyz X Y Z
  obtain ⟨xs,xe⟩ := hx X.ne'
  obtain ⟨ys,ye⟩ := hy Y.ne
  obtain ⟨zs,ze⟩ := hz Z.ne'
  rw [xe] at X
  rw [ye] at Y
  rw [ze] at Z
  exact hno x xs y ys z zs hxy hyz ((mul_pos_iff_of_pos_left (hp _)).mp X)
    (lt_of_mul_lt_mul_left (by rwa [mul_zero]) (hp _).le) ((mul_pos_iff_of_pos_left (hp _)).mp Z)

include hw hE hW in
private def pullBack {m : ℕ} (D : Projection W m) : Projection (IdH N) m where
  P := D.P.comp E.toLinearMap
  J := (adjoint E).toLinearMap.comp (W.toLinearMap.comp D.J)
  retract v := by
    change D.P (E (adjoint E (W (D.J v)))) = v
    rw [retractE hw hE hW,D.retract]
  adj f v := by
    change inner ℝ f (adjoint E (W (D.J v))) = D.P (E f) ⬝ᵥ v
    rw [adjoint_inner_right,D.adj]

end

private lemma meshAux {N : ℕ} {a : ℝ} {w : ℝ → ℝ} (hw : Wt N a w)
    {T : Op N} (ht : Acts a w T) : C11.Approx a w T := by
  obtain ⟨S,hs,h⟩ := C11.construct hw
  have e : S = T := by
    apply ContinuousLinearMap.ext
    intro f
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hs.act f,ht.act f] with x X Y using X.trans Y.symm
  exact e ▸ h

theorem mesh {N : ℕ} {a : ℝ} {w : ℝ → ℝ} (hw : Wt N a w)
    {T : Op N} (ht : Acts a w T) : Grid T := by
  intro δ hδ
  obtain ⟨r,U,hr,_,⟨E,hE,h⟩,hu⟩ := meshAux hw ht _ (half_pos hδ)
  let z : C(ℝ,ℝ) := ⟨fun x=>(w |x|)⁻¹,
    (hw.cont.comp_continuous continuous_abs fun x => abs_nonneg x).inv₀
      (fun x => (hw.pos _ (abs_nonneg x)).ne')⟩
  have hz : ∀ x, 0 < z x := fun x => inv_pos.mpr (hw.pos _ (abs_nonneg x))
  obtain ⟨W,_,_,hwz⟩ := multiplier N hr z hz
  have hW : ∀ u, ∀ᵐ x ∂coreMeasure N r, (W u).val x=(w ‖x‖)⁻¹*u.val x := by
    intro u
    filter_upwards [hwz u] with x hx
    simpa only [z,ContinuousMap.coe_mk,abs_of_nonneg (norm_nonneg x)] using hx
  obtain ⟨A,_,_,ha⟩ := actual_riesz hw.dim hw.ap (hw.alt.trans_le (min_le_right _ _)) r
  have act : Act z a (W-A) := by
    intro f
    filter_upwards [hwz f,ha f,Lp.coeFn_sub (W f).val (A f).val] with x hx hy he
    change ((W f).val-(A f).val) x=_
    rw [he,Pi.sub_apply,hx,hy]
    rfl
  have grid := grid_of_shell (shell_of_weak (weak_of_expand TF079Angular.angular_expansion))
  let B := ‖E‖+1
  have bp : 0 < B := by unfold B; positivity
  have hl (x) : ‖E x‖ ≤ B*‖x‖ := (E.le_opNorm x).trans (mR (aR zero_le_one) (nN _))
  obtain ⟨m,n,D,q,u,b,hq,hq',hq'',hv,hv',hb,hd,lift⟩ :=
    grid N a r hw.dim hw.ap hw.alt hr z hz W (W-A) hwz act _
      (div_pos (half_pos hδ) (sq_pos_of_pos bp))
  let K := mix (fun j=>free (q j)) u b
  refine ⟨m,pullBack hw hE hW D,K,free_mix_symm q u b,?_,?_⟩
  · intro x y
    have hp : inner ℝ x (U y) = inner ℝ (E x) (A (E y)) := by
      rw [h]
      change _ = inner ℝ (E x).val (A (E y)).val
      rw [iL2,pairing]
      apply integral_congr_ae
      filter_upwards [ha (E y)] with t ht
      rw [Real.inner_apply,ht,mul_comm]
      rfl
    have he : |inner ℝ x (U y) - K (D.P (E y)) ⬝ᵥ D.P (E x)| ≤ δ/2*‖x‖*‖y‖ := by
      have g := hd (E x) (E y)
      rw [sub_apply,inner_sub_right,sub_sub_sub_cancel_left,abs_sub_comm,←hp] at g
      apply g.trans
      apply le_trans (mul_le_mul (mL (hl x) (by positivity)) (hl y) (nN _) (by positivity))
      exact le_of_eq (by field_simp)
    have err : |inner ℝ x (T y) - inner ℝ x (U y)| ≤ δ/2*‖x‖*‖y‖ := by
      rw [←inner_sub_right]
      exact (bound_inner (W:=T-U) x y).trans (mR (mR hu.le (nN _)) (nN _))
    rw [sub_apply,inner_sub_right,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (abs_sub_le _ _ _).trans ((add_le_add err he).trans_eq (by ring))
  · intro t ht hi hn
    obtain ⟨v,eq,ne,row,sg⟩ := free_select q u b t hq hq' hq'' hv hv' hb ht hi hn
    exact ⟨v,eq,ne,oneE hw hE hW _ (lift v row sg).2⟩

lemma closedOne {N:ℕ} {v:ℕ→H N} {f:H N}
    (V:∀i,One (v i)) (T:Tendsto v atTop (𝓝 f)):One f:=by
  choose S hS hp using V
  have hu : Tendsto (fun n => (v n).val) atTop (𝓝 f.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp T
  obtain ⟨φ,-,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let D := {x | (∀ i, x ∈ S i) ∧ Tendsto (fun n => (v (φ n)).val x) atTop (𝓝 (f.val x))}
  refine ⟨D,(ae_all_iff.mpr hS).and hφ,?_⟩
  intro x hx y hy z hz hxy hyz hfx hfy hfz
  obtain ⟨n,hnx,hny,hnz⟩ := ((hx.2.eventually (lt_mem_nhds hfx)).and
    ((hy.2.eventually (gt_mem_nhds hfy)).and (hz.2.eventually (lt_mem_nhds hfz)))).exists
  exact hp (φ n) x (hx.1 _) y (hy.1 _) z (hz.1 _) hxy hyz hnx hny hnz

lemma scaleOne {N:ℕ} {v:H N} {b:R} (B:0<b) (h:One v):One (b•v):=by
  obtain ⟨S,hs,O⟩:=h
  have E : ∀ᵐ x ∂volume,(b•v).val x=b*v.val x:=lps _ _
  refine ⟨{x | x∈S∧(b•v).val x=b*v.val x},hs.and E,?_⟩
  intro x X y Y z Z hxy hyz F G K
  rw [X.2] at F
  rw [Y.2] at G
  rw [Z.2] at K
  exact O x X.1 y Y.1 z Z.1 hxy hyz ((mPL B).mp F)
    (tML (by rwa [mul_zero]) B.le) ((mPL B).mp K)

lemma smallMode {N:ℕ} {T:Op N} (S:T.toLinearMap.IsSymmetric)
  (hn:Neg T) (hk:∃k,T k=k∧k≠0) (hM:Grid T) {ε:R} (E:0<ε):
  ∃f:H N,‖f‖=1∧‖(IdH N-T) f‖≤ε∧One f:=by
 have hp:Positive (IdH N) 1:=
  ⟨fun _ _=>rfl,one_pos,fun x=>by simp[quad,IdH]⟩
 have hL:(IdH N-T).toLinearMap.IsSymmetric:=hp.1.sub S
 obtain ⟨g,G,htan⟩:=hn
 obtain ⟨k,hk,hk'⟩:=hk
 have hk0:(IdH N-T) k=0:=sub_eq_zero.mpr hk.symm
 obtain ⟨s,δ,S,hs',hδ,hδ',ht,hneg⟩:=choose_tol hp G E
 obtain ⟨m,D,K,M,hd,hk⟩:=hM δ hδ
 obtain ⟨t,ht',hi,hh⟩:=threshold hp hL G htan hk0 hk' S hs' hδ' hneg M hd
 obtain ⟨v,V,hv',O⟩:=hk t ((sp hs').trans_le ht'.1) hi hh
 have Z:=norm_pos_iff.mpr (proj_ne D v hv')
 refine ⟨‖D.J v‖⁻¹•D.J v,?_,?_,scaleOne (ip Z) O⟩
 ·rw[norm_smul,nabs,absP (ip Z),im Z.ne']
 ·rw[ms,norm_smul,nabs,absP (ip Z),inv_mul_eq_div]
  exact (div_le_iff₀ Z).mpr ((mode_estimate V ht' hd hδ).trans
   (mR ht Z.le))
lemma gridMode {N:ℕ} {T:Op N} (hs:T.toLinearMap.IsSymmetric) (C:IsCompactOperator T)
  (hn:Neg T) (E:∃f:H N,T f=f∧f≠0) (h:Grid T):
  ∃f:H N,T f=f∧f≠0∧One f:=by
 choose v V he' O using fun n:ℕ=>
  smallMode hs hn E h (show 0<(1:R)/((n:R)+1) by positivity)
 have Z:Tendsto (fun i=>v i-T (v i)) atTop (𝓝 0):=
  squeeze_zero_norm he' tInv
 obtain ⟨S,hS,hsub⟩:=IsCompactOperator.image_closedBall_subset_compact
  (f:=T.toLinearMap) C 1
 obtain ⟨y,-,φ,hφ,hlim⟩:=hS.tendsto_subseq (x:=fun i=>T (v i))
  (fun i=>hsub ⟨v i,by simp[V],rfl⟩)
 have ht:Tendsto (fun i=>v (φ i)) atTop (𝓝 y):=by
  simpa only[Function.comp_def,sub_add_cancel,zero_add] using
   (Z.comp hφ.tendsto_atTop).add hlim
 have h1:‖y‖=1:=tU ht.norm (by simpa only[V] using
  (tc (x:=(1:R)) (f:=atTop (α:=ℕ))))
 refine ⟨y,tU (T.continuous.continuousAt.tendsto.comp ht) hlim,?_,
  closedOne (fun i=>O (φ i)) ht⟩
 exact nnz (by rw[h1];norm_num)

theorem sign {N:ℕ} {a:R} {w:R→R} (hw:Wt N a w)
    {T:Op N} (ht:Acts a w T) (hn:Neg T)
    (E:∃f:H N,T f=f∧f≠0) :
    ∃f:H N,T f=f∧f≠0∧One f :=
  gridMode ht.sym ht.cp hn E (mesh hw ht)

end N55
end
end UnitConjecturesTfcTf055Grid

-- Conjectures.Tfc.Tf055.SSignTop
section UnitConjecturesTfcTf055SSignTop
noncomputable section
open Set Filter Topology
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open Spectral079.Gal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

theorem maximize (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (u : E) (hi : ∀ x, inner ℝ u x = 0 → inner ℝ u (T x) = 0)
    (hp : ∃ x, inner ℝ u x = 0 ∧ 0 < inner ℝ x (T x)) :
    ∃ (s : ℝ) (v : E), 0<s ∧ ‖v‖=1 ∧ inner ℝ u v=0 ∧ T v = s • v ∧
      ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ s*‖x‖^2 := by
  let A := {z : ℝ | ∃ x, inner ℝ u x = 0 ∧ ‖x‖ = 1 ∧ z = inner ℝ x (T x)}
  have ba : BddAbove A := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨x,-,hx,rfl⟩
    simpa only [quad,hx,one_pow,mul_one] using upper T x
  let s := sSup A
  have bound (x : E) (h : inner ℝ u x=0) : inner ℝ x (T x) ≤ s*‖x‖^2 := by
    by_cases e : x=0
    · simp [e]
    have n := norm_pos_iff.mpr e
    have hh : inner ℝ (‖x‖⁻¹ • x) (T (‖x‖⁻¹ • x)) ≤ s := by
      refine le_csSup ba ⟨_,?_,?_,rfl⟩
      · rw [real_inner_smul_right,h,mul_zero]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hh
    field_simp at hh
    linarith
  obtain ⟨x,hx,hxp⟩ := hp
  have nx : x ≠ 0 := by rintro rfl; simp at hxp
  have sp : 0 < s := pos_of_mul_pos_left (hxp.trans_le (bound x hx)) (sq_nonneg _)
  have ne : A.Nonempty := by
    refine ⟨_,‖x‖⁻¹ • x, ?_, ?_, rfl⟩
    · rw [real_inner_smul_right,hx,mul_zero]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]
  have near (n : ℕ) : ∃ y : E, inner ℝ u y=0 ∧ ‖y‖=1 ∧ s-1/((n:ℝ)+1) < inner ℝ y (T y) := by
    obtain ⟨z,⟨y,hu,hy,eq⟩,hz⟩ := exists_lt_of_lt_csSup ne (show s-1/((n:ℝ)+1)<s by
      exact sub_lt_self _ (by positivity))
    exact ⟨y,hu,hy,eq ▸ hz⟩
  choose y hy hn hey using near
  let D : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E - T
  have d (x : E) : D x=s • x-T x := rfl
  have sym (x y : E) : inner ℝ y (D x) = inner ℝ x (D y) := by
    rw [d,d,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm y x,symmetric hs y x]
  have en (x : E) : inner ℝ x (D x) = s*‖x‖^2-inner ℝ x (T x) := by
    rw [d,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  let M := ‖D‖+1
  have mp : 0<M := by unfold M; positivity
  have est (n : ℕ) : ‖D (y n)‖^2 ≤ M * (1/((n:ℝ)+1)) := by
    have z : inner ℝ u (M • y n - D (y n))=0 := by
      rw [inner_sub_right,real_inner_smul_right,d,inner_sub_right,real_inner_smul_right,
        hi _ (hy n),hy n]; ring
    have q := sub_nonneg.mpr (bound _ z)
    rw [←en,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,sym (D (y n)) (y n),
      real_inner_self_eq_norm_sq,en, hn n,one_pow,mul_one] at q
    have up : inner ℝ (D (y n)) (D (D (y n))) ≤ M*‖D (y n)‖^2 :=
      (upper D _).trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ mp
    nlinarith only [q,up,mul_le_mul_of_nonneg_left (show s-inner ℝ (y n) (T (y n)) ≤ 1/((n:ℝ)+1)
      by linarith [hey n]) (sq_nonneg M)]
  have lim : Tendsto (fun n => D (y n)) atTop (𝓝 0) := by
    have lim' := squeeze_zero (fun n => sq_nonneg _) est
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using lim'.sqrt)
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hc 1
  obtain ⟨v,-,φ,hφ,hlim⟩ := hS.tendsto_subseq (x := fun i => T (y i))
    (fun i => hsub ⟨y i,by simp [hn],rfl⟩)
  have yl : Tendsto (fun n => y (φ n)) atTop (𝓝 (s⁻¹ • v)) := by
    have l := ((lim.comp hφ.tendsto_atTop).add hlim).const_smul s⁻¹
    simpa only [Function.comp_def,d,sub_add_cancel,zero_add,inv_smul_smul₀ sp.ne'] using l
  refine ⟨s,s⁻¹ • v,sp,tendsto_nhds_unique yl.norm ?_,?_,?_,bound⟩
  · simp only [hn]; exact tendsto_const_nhds
  · exact tendsto_nhds_unique (tendsto_const_nhds.inner yl) (by simp only [hy]; exact tendsto_const_nhds)
  rw [smul_inv_smul₀ sp.ne']
  exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp yl) hlim
end TF55.S
end
end UnitConjecturesTfcTf055SSignTop

-- Conjectures.Tfc.Tf055.SSignPair
section UnitConjecturesTfcTf055SSignPair
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open Spectral079.Gal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {b c : ℝ}

lemma test_two (x y : E) (h : ∀ a b:ℝ, a≠0 ∨ b≠0 →
    (a • x + b • y)≠0 ∧ c*‖a • x + b • y‖^2 ≤ inner ℝ (a • x + b • y) (T (a • x + b • y))) :
    ∀ u:E, ∃ z:E, z≠0 ∧ inner ℝ u z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  intro u
  by_cases e : inner ℝ u x=0
  · have hx := h 1 0 (Or.inl one_ne_zero)
    simp only [one_smul,zero_smul,add_zero] at hx
    exact ⟨x,hx.1,e,hx.2⟩
  have hx := h (-inner ℝ u y) (inner ℝ u x) (Or.inr e)
  refine ⟨_,hx.1,?_,hx.2⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem sandwich (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (cp : 0<c) (test : ∀ u:E, ∃ x:E, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:E, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ Negative (ContinuousLinearMap.id ℝ E-l⁻¹ • T) ∧
      ∃ x:E, T x=l • x ∧ x≠0 := by
  have pos (u:E) : ∃ x:E, inner ℝ u x=0 ∧ 0 < inner ℝ x (T x) := by
    obtain ⟨x,hx,e,h⟩ := test u
    exact ⟨x,e,(mul_pos cp (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le h⟩
  obtain ⟨s,v,_,vn,_,vt,vm⟩ := maximize hs hc 0 (by simp) (pos 0)
  obtain ⟨z,hz⟩ := top
  have sb : b<s := lt_of_mul_lt_mul_right (hz.trans_le (vm z (inner_zero_left _))) (sq_nonneg _)
  have vd (x:E) : inner ℝ v (T x)=s*inner ℝ v x := by
    rw [←hs.apply_clm,vt,real_inner_smul_left]
  obtain ⟨l,w,lp,wn,vw,wt,wm⟩ := maximize hs hc v
    (fun x h => by rw [vd,h,mul_zero]) (pos v)
  obtain ⟨x,hx,ex,h⟩ := test v
  have cl := le_of_mul_le_mul_right (h.trans (wm _ ex)) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have lb : l≤b := by
    by_contra! bl
    obtain ⟨u,hu⟩ := low
    have m := lt_min sb bl
    have t (a b : ℝ) (ne : a≠0 ∨ b≠0) :
        a • v + b • w ≠ 0 ∧ min s l * ‖a • v + b • w‖^2 ≤
          inner ℝ (a • v + b • w) (T (a • v + b • w)) := by
      have n : ‖a • v + b • w‖^2=a^2+b^2 := by
        rw [norm_add_sq_real,norm_smul,norm_smul,vn,wn,mul_one,mul_one,real_inner_smul_left,
          real_inner_smul_right,vw,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]; ring
      constructor
      · intro eq
        rw [eq,norm_zero] at n
        rcases ne with e|e
        · nlinarith [sq_pos_of_ne_zero e]
        nlinarith [sq_pos_of_ne_zero e]
      rw [n,map_add,map_smul,map_smul,vt,wt,inner_add_left,inner_add_right,inner_add_right]
      simp only [real_inner_smul_left,real_inner_smul_right,vw,show inner ℝ w v = 0 by rw [real_inner_comm,vw],
        real_inner_self_eq_norm_sq,vn,wn]
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_left s l) (sq_nonneg a),
        mul_le_mul_of_nonneg_right (min_le_right s l) (sq_nonneg b)]
    obtain ⟨y,hy,ey,hh⟩ := test_two v w t u
    exact m.not_ge (le_of_mul_le_mul_right (hh.trans (hu y ey)) (sq_pos_of_pos (norm_pos_iff.mpr hy)))
  have ls := lb.trans_lt sb
  refine ⟨l,cl,lb,⟨v,?_,?_⟩,w,wt,norm_ne_zero_iff.mp (by rw [wn];norm_num)⟩
  · change inner ℝ v (v - l⁻¹ • T v) < 0
    rw [inner_sub_right,real_inner_smul_right,vd,real_inner_self_eq_norm_sq,vn,one_pow,
      mul_one,inv_mul_eq_div,sub_neg]
    exact (one_lt_div lp).mpr ls
  intro y hy
  change inner ℝ v (y - l⁻¹ • T y)=0 at hy
  rw [inner_sub_right,real_inner_smul_right,vd,inv_mul_eq_div] at hy
  have hyy : inner ℝ v y=0 := by
    field_simp at hy
    exact (mul_eq_zero.mp (show (l-s)*inner ℝ v y=0 by linarith)).resolve_left (sub_ne_zero.mpr ls.ne)
  change 0 ≤ inner ℝ y (y-l⁻¹ • T y)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_eq_div,sub_nonneg]
  exact (div_le_iff₀ lp).mpr ((wm y hyy).trans_eq (mul_comm _ _))
end TF55.S
end
end UnitConjecturesTfcTf055SSignPair

-- Conjectures.Tfc.Tf055.SSign
section UnitConjecturesTfcTf055SSign
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open N55 Spectral079.Gal MeasureTheory TfcTf000
variable {N : ℕ} {T : N55.Op N} {a b c : ℝ} {w : ℝ → ℝ}

private theorem scaleActs (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c) :
    Wt N a (fun r => c*w r) ∧ Acts a (fun r => c*w r) (c • T) := by
  obtain ⟨D,hD⟩ := hw.bound
  obtain ⟨p,hp,hpa,hpw⟩ := hw.lp
  refine ⟨⟨hw.dim,hw.ap,hw.alt,fun r hr => mul_pos hc (hw.pos r hr),
    ⟨c*D,fun r hr => mul_le_mul_of_nonneg_left (hD r hr) hc.le⟩,
    continuousOn_const.mul hw.cont,p,hp,hpa,hpw.const_mul c⟩,?_,ht.cp.smul c,?_⟩
  · intro x y
    change inner ℝ (c • T x) y = inner ℝ x (c • T y)
    exact (real_inner_smul_left _ _ _).trans ((congrArg (c* ·) (ht.sym x y)).trans (real_inner_smul_right _ _ _).symm)
  intro f
  filter_upwards [ht.act f,N55.lps c (T f).val] with x hx he
  change ((c • (T f).val : Lp ℝ 2 (volume : Measure (X N))) x) = _
  rw [he,Pi.smul_apply,smul_eq_mul,hx]
  simp_rw [Real.sqrt_mul hc.le]
  simp_rw [show ∀ k v u:ℝ, k*(Real.sqrt c*v)*u=Real.sqrt c*(k*v*u) from fun k v u => by ring]
  rw [integral_const_mul]
  linear_combination - (Real.sqrt (w ‖x‖) * (∫ y : X N, rieszKernel N a (x-y) *
    Real.sqrt (w ‖y‖)*f.val y)) * Real.sq_sqrt hc.le

theorem second (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c)
    (test : ∀ u:N55.H N, ∃ x:N55.H N, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:N55.H N, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ N55.Neg (l⁻¹ • T) ∧ ∃ x, ‖x‖=1 ∧ T x=l • x ∧ N55.One x := by
  obtain ⟨l,cl,lb,hn,y,hy,hy'⟩ := sandwich ht.sym ht.cp hc test low top
  have lp := hc.trans_le cl
  obtain ⟨ww,wt⟩ := scaleActs hw ht (inv_pos.mpr lp)
  have yy : (l⁻¹ • T) y=y := by
    change l⁻¹ • T y=y
    rw [hy,inv_smul_smul₀ lp.ne']
  obtain ⟨x,hx,hx',ho⟩ := N55.sign ww wt hn ⟨y, yy, hy'⟩
  have xe : T x=l • x := by
    change l⁻¹ • T x = x at hx
    exact (smul_inv_smul₀ lp.ne' (T x)).symm.trans (congrArg (l • ·) hx)
  have xp := norm_pos_iff.mpr hx'
  refine ⟨l,cl,lb,hn,‖x‖⁻¹ • x,?_,?_,scaleMode (inv_pos.mpr xp) ho⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),inv_mul_cancel₀ xp.ne']
  rw [map_smul,xe,smul_comm]
end TF55.S
end
end UnitConjecturesTfcTf055SSign
