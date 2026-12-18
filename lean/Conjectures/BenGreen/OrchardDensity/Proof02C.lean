import Conjectures.BenGreen.OrchardDensity.Proof02B

noncomputable section
section
namespace OMA.P_Erdos101_erdos_101_R1_H2
namespace H3Campaign.T03
noncomputable section
open MvPolynomial Set Filter Metric H3ElekesSzabo
open scoped Topology NNReal

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p349 {F : Tripoly} {p : Base}
    (hlead : eval2 (inZ F).leadingCoeff p ≠ 0) {W : Set ℂ} (hW : IsOpen W)
    (hroots : ∀ z, value F (p, z) = 0 → z ∈ W) :
    ∀ᶠ q in 𝓝 p, ∀ z, value F (q, z) = 0 → z ∈ W := by
  obtain ⟨R, hR⟩ := p485 hlead
  let S := closedBall (0 : ℂ) R \ W
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right hW.isClosed_compl
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let Z : Set (Base × S) := {q | value F (q.1, q.2.1) = 0}
  have hZ : IsClosed Z :=
    isClosed_eq ((p99 F).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hbad : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have hp : p ∉ Prod.fst '' Z := by
    rintro ⟨⟨q, z⟩, hq, rfl⟩
    exact z.2.2 (hroots z hq)
  filter_upwards [hR, hbad.isOpen_compl.mem_nhds hp] with q hq hqbad z hz
  by_contra hzW
  exact hqbad ⟨(q, ⟨z, hq z hz, hzW⟩), hz, rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure RootFamily (F : Tripoly) (guard : PlanePoly) where
  center : Base
  roots : Finset ℂ
  chart : ∀ i : roots, RootChart F center i
  U : Set Base
  openU : IsOpen U
  center_mem : center ∈ U
  good : ∀ q ∈ U, eval2 guard q ≠ 0 ∧ eval2 (inZ F).leadingCoeff q ≠ 0
  sub : ∀ i : roots, U ⊆ (chart i).U
  exhaustive : ∀ q ∈ U, ∀ z, value F (q, z) = 0 → ∃ i : roots, (chart i).g q = z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p377 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (hF : p3 F) (rect : p30 F J K) :
    Nonempty (RootFamily F rect.guard) := by
  classical
  obtain ⟨p, hp, hl⟩ := p362 hF rect
  have hne : specialize F p ≠ 0 := by
    intro he
    apply hl
    rw [← Polynomial.coeff_natDegree, ← p162, he, Polynomial.coeff_zero]
  let roots := (specialize F p).roots.toFinset
  have hroots (z : ℂ) : z ∈ roots ↔ value F (p, z) = 0 := by
    rw [show roots = (specialize F p).roots.toFinset from rfl,
      Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact p252 F p z ▸ Iff.rfl
  let c (i : roots) : RootChart F p i :=
    Classical.choice (p376 (rect.regular p.1 p.2 i hp ((hroots i).mp i.2)))
  let W := ⋃ i : roots, (c i).W
  have hW : IsOpen W := isOpen_iUnion (fun i => (c i).openW)
  have he := p349 hl hW (fun z hz =>
    mem_iUnion.mpr ⟨⟨z, (hroots z).mpr hz⟩, (c ⟨z, (hroots z).mpr hz⟩).root_mem⟩)
  have hc : ∀ᶠ q in 𝓝 p, ∀ i : roots, q ∈ (c i).U :=
    Filter.eventually_all.mpr fun i => (c i).openU.mem_nhds (c i).center_mem
  have hg := (p144 hp).and (p144 hl)
  obtain ⟨U, hU, ho, hcent⟩ := (mem_nhds_iff (X := Base)).mp (hg.and (hc.and he))
  refine ⟨⟨p, roots, c, U, ho, hcent, fun q hq => (hU hq).1,
    fun i q hq => (hU hq).2.1 i, ?_⟩⟩
  intro q hq z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((hU hq).2.2 z hz)
  exact ⟨i, ((c i).equation q ((hU hq).2.1 i) z hi).mp hz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootFamily.regular {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard) (i : family.roots)
    {q : Base} (hq : q ∈ family.U) : p5 F q.1 q.2 ((family.chart i).g q) :=
  rect.regular q.1 q.2 _ (family.good q hq).1 ((family.chart i).zero (family.sub i hq))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootFamily.differentiableOn {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard) (i : family.roots) :
    DifferentiableOn ℂ (family.chart i).g family.U := by
  intro q hq
  exact ((family.chart i).hasStrictFDerivAt (family.sub i hq)
    ((family.regular rect i hq).2 2)).hasFDerivAt.differentiableAt.differentiableWithinAt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev RectSpace := Base × Base
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def corner (i : Fin 4) (q : RectSpace) : Base :=
  ![(q.1.1, q.2.1), (q.1.1, q.2.2), (q.1.2, q.2.1), (q.1.2, q.2.2)] i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p184 (i : Fin 4) : Continuous (corner i) := by
  fin_cases i
  · exact continuous_fst.fst.prodMk continuous_snd.fst
  · exact continuous_fst.fst.prodMk continuous_snd.snd
  · exact continuous_fst.snd.prodMk continuous_snd.fst
  · exact continuous_fst.snd.prodMk continuous_snd.snd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p52 {F : Tripoly} {G : PlanePoly} (family : RootFamily F G)
    (select : Fin 4 → family.roots) (q : RectSpace) : Fin 4 → ℂ :=
  fun i => (family.chart (select i)).g (corner i q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p383 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (hJ : J = 0) (family : RootFamily F rect.guard) :
    ∃ (select : Fin 4 → family.roots) (V : Set RectSpace), IsOpen V ∧ V.Nonempty ∧
      ∀ q ∈ V, (∀ i, corner i q ∈ family.U) ∧
        p45 F q.1 q.2 (p52 family select q) := by
  classical
  let U : Set RectSpace := ⋂ i : Fin 4, corner i ⁻¹' family.U
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    family.openU.preimage (p184 i))
  have hu (q : U) (i : Fin 4) : corner i q.1 ∈ family.U :=
    mem_iInter.mp q.2 i
  let q₀ : U := ⟨((family.center.1, family.center.1), (family.center.2, family.center.2)),
    mem_iInter.mpr (fun i => by
      fin_cases i <;> exact family.center_mem)⟩
  let locus (select : Fin 4 → family.roots) : Set U := {q |
    p45 F q.1.1 q.1.2 (p52 family select q.1)}
  have hclosed (select : Fin 4 → family.roots) : IsClosed (locus select) := by
    let a (i : Fin 3) (j : Fin 4) (q : U) : ℂ :=
      p2 F i (corner j q.1, p52 family select q.1 j)
    have ha (i : Fin 3) (j : Fin 4) : Continuous (a i j) := by
      have hj : Continuous (fun q : U => corner j q.1) :=
        (p184 j).comp continuous_subtype_val
      have hg : Continuous (fun q : U => p52 family select q.1 j) :=
        (family.differentiableOn rect (select j)).continuousOn.comp_continuous hj
          (fun q => hu q j)
      exact (p99 (pderiv i F)).continuous.comp (hj.prodMk hg)
    change IsClosed {q | a 1 0 q * a 0 1 q * a 0 2 q * a 1 3 q =
      a 0 0 q * a 1 1 q * a 1 2 q * a 0 3 q}
    exact isClosed_eq (((ha 1 0).mul (ha 0 1)).mul (ha 0 2) |>.mul (ha 1 3))
      (((ha 0 0).mul (ha 1 1)).mul (ha 1 2) |>.mul (ha 0 3))
  have hcover (q : U) : ∃ select : Fin 4 → family.roots, q ∈ locus select := by
    have hguard (i : Fin 4) := (family.good _ (hu q i)).1
    obtain ⟨w, hw, hs⟩ := rect.reverse q.1.1 q.1.2
      (hguard 0) (hguard 1) (hguard 2) (hguard 3) (by simp [hJ, eval4])
    have hz (i : Fin 4) : value F (corner i q.1, w i) = 0 := by
      fin_cases i
      · exact hw.1.1
      · exact hw.2.1.1
      · exact hw.2.2.1.1
      · exact hw.2.2.2.1
    choose select hselect using fun i => family.exhaustive _ (hu q i) _ (hz i)
    have eqw : p52 family select q.1 = w := funext hselect
    exact ⟨select, show p45 F q.1.1 q.1.2 _ by rw [eqw]; exact hs⟩
  obtain ⟨select, _, V, ho, hn, hsub⟩ := p146
    Finset.univ locus (fun select _ => hclosed select) isOpen_univ
    ⟨q₀, mem_univ q₀⟩ (fun q _ => by
      obtain ⟨select, h⟩ := hcover q
      exact ⟨select, Finset.mem_univ _, h⟩)
  refine ⟨select, Subtype.val '' V, hU.isOpenMap_subtype_val V ho, hn.image _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hu q, (hsub hq).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p34 {F : Tripoly} {G : PlanePoly} (family : RootFamily F G)
    (i : family.roots) (q : Base) : ℂ :=
  p2 F 0 (q, (family.chart i).g q) / p2 F 1 (q, (family.chart i).g q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootFamily.ratio_ne {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard) (i : family.roots)
    {q : Base} (hq : q ∈ family.U) : p34 family i q ≠ 0 :=
  div_ne_zero ((family.regular rect i hq).2 0) ((family.regular rect i hq).2 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RootFamily.ratio_differentiableOn {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard) (i : family.roots) :
    DifferentiableOn ℂ (p34 family i) family.U := by
  intro q hq
  have hg := ((family.differentiableOn rect i) q hq).differentiableAt (family.openU.mem_nhds hq)
  have hp := differentiableAt_id.prodMk hg
  have hpart (j : Fin 3) :
      DifferentiableAt ℂ (fun q => p2 F j (q, (family.chart i).g q)) q :=
    ((p99 (pderiv j F)) _).comp q hp
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun t : Base =>
    p2 F 0 (t, (family.chart i).g t) / p2 F 1 (t, (family.chart i).g t)) q
  simp only [div_eq_mul_inv]
  exact (hpart 0).mul ((hpart 1).inv (by exact (family.regular rect i hq).2 1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p453 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard)
    (select : Fin 4 → family.roots) (q : RectSpace) (hq : ∀ i, corner i q ∈ family.U)
    (hs : p45 F q.1 q.2 (p52 family select q)) :
    p34 family (select 0) (corner 0 q) =
      p34 family (select 1) (corner 1 q) * p34 family (select 2) (corner 2 q) /
        p34 family (select 3) (corner 3 q) := by
  let a (i : Fin 3) (j : Fin 4) :=
    p2 F i (corner j q, p52 family select q j)
  have hne (i : Fin 3) (j : Fin 4) : a i j ≠ 0 :=
    (family.regular rect (select j) (hq j)).2 i
  exact p452 (hne 1 0) (hne 1 1) (hne 1 2) (hne 0 3) (by
    rw [p113, sub_eq_zero]
    exact hs)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p168 (F : Tripoly) where
  a : ℂ
  b : ℂ
  r : ℝ
  r_pos : 0 < r
  g : Base → ℂ
  W : Set ℂ
  openW : IsOpen W
  memW : ∀ q ∈ ball a r ×ˢ ball b r, g q ∈ W
  equation : ∀ q ∈ ball a r ×ˢ ball b r, ∀ z ∈ W, value F (q, z) = 0 ↔ g q = z
  dx : Base → ℂ
  dy : Base → ℂ
  derivative : ∀ q ∈ ball a r ×ˢ ball b r, HasStrictFDerivAt g (linear₂ (dx q) (dy q)) q
  dy_ne : ∀ q ∈ ball a r ×ˢ ball b r, dy q ≠ 0
  P : ℂ → ℂ
  Q : ℂ → ℂ
  P_diff : DifferentiableOn ℂ P (ball a r)
  Q_diff : DifferentiableOn ℂ Q (ball b r)
  P_ne : ∀ x ∈ ball a r, P x ≠ 0
  Q_ne : ∀ y ∈ ball b r, Q y ≠ 0
  separate : ∀ q ∈ ball a r ×ˢ ball b r, dx q / dy q = P q.1 * Q q.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p399 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p30 F J K) (family : RootFamily F rect.guard)
    (select : Fin 4 → family.roots) {V : Set RectSpace} (hV : IsOpen V) (hne : V.Nonempty)
    (hvs : ∀ q ∈ V, (∀ i, corner i q ∈ family.U) ∧
      p45 F q.1 q.2 (p52 family select q)) :
    Nonempty (p168 F) := by
  obtain ⟨v, hv⟩ := hne
  let a := v.1.1
  let b := v.2.1
  let embed (q : Base) : RectSpace := ((q.1, v.1.2), (q.2, v.2.2))
  have he : Continuous embed := by fun_prop
  have hab : (a, b) ∈ embed ⁻¹' V := by simpa [a, b, embed] using hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hV.preimage he).mem_nhds hab)
  let D := ball a r ×ˢ ball b r
  have hD : D ⊆ embed ⁻¹' V := by rwa [show D = ball (a, b) r from ball_prod_same ..]
  have hcorners (q : Base) (hq : q ∈ D) (i : Fin 4) := (hvs _ (hD hq)).1 i
  have hfirst (q : Base) (hq : q ∈ D) : q ∈ family.U := hcorners q hq 0
  have hleft (x : ℂ) (hx : x ∈ ball a r) : (x, v.2.2) ∈ family.U :=
    hcorners (x, b) ⟨hx, mem_ball_self hr⟩ 1
  have hright (y : ℂ) (hy : y ∈ ball b r) : (v.1.2, y) ∈ family.U :=
    hcorners (a, y) ⟨mem_ball_self hr, hy⟩ 2
  let c := family.chart (select 0)
  let d := p34 family (select 3) (corner 3 v)
  have hd : d ≠ 0 := family.ratio_ne rect (select 3) ((hvs v hv).1 3)
  let P (x : ℂ) := p34 family (select 1) (x, v.2.2)
  let Q (y : ℂ) := p34 family (select 2) (v.1.2, y) / d
  have hP : DifferentiableOn ℂ P (ball a r) :=
    (family.ratio_differentiableOn rect (select 1)).comp
      (differentiable_id.prodMk (differentiable_const v.2.2)).differentiableOn hleft
  have hQ : DifferentiableOn ℂ Q (ball b r) :=
    ((family.ratio_differentiableOn rect (select 2)).comp
      ((differentiable_const v.1.2).prodMk differentiable_id).differentiableOn hright).div_const d
  have hs (q : Base) (hq : q ∈ D) := family.regular rect (select 0) (hfirst q hq)
  have hc (q : Base) (hq : q ∈ D) : q ∈ c.U := family.sub (select 0) (hfirst q hq)
  refine ⟨⟨a, b, r, hr, c.g, c.W, c.openW, fun q hq => c.memW q (hc q hq),
    fun q hq => c.equation q (hc q hq),
    fun q => graphX F (q, c.g q), fun q => graphY F (q, c.g q),
    fun q hq => c.hasStrictFDerivAt (hc q hq) ((hs q hq).2 2), ?_,
    P, Q, hP, hQ, fun x hx => family.ratio_ne rect (select 1) (hleft x hx),
    fun y hy => div_ne_zero (family.ratio_ne rect (select 2) (hright y hy)) hd, ?_⟩⟩
  · intro q hq
    have hn : p2 F 1 (q, c.g q) ≠ 0 := (hs q hq).2 1
    exact div_ne_zero (neg_ne_zero.mpr hn) ((hs q hq).2 2)
  · intro q hq
    have hz : p2 F 2 (q, c.g q) ≠ 0 := (hs q hq).2 2
    have hy : p2 F 1 (q, c.g q) ≠ 0 := (hs q hq).2 1
    have hratio : graphX F (q, c.g q) / graphY F (q, c.g q) =
        p34 family (select 0) q := by
      change (-p2 F 0 (q, c.g q) / p2 F 2 (q, c.g q)) /
        (-p2 F 1 (q, c.g q) / p2 F 2 (q, c.g q)) =
          p2 F 0 (q, c.g q) / p2 F 1 (q, c.g q)
      field_simp
    rw [hratio]
    have h := p453 rect family select (embed q)
      (hcorners q hq) (hvs _ (hD hq)).2
    change p34 family (select 0) q = P q.1 * (p34 family (select 2) (v.1.2, q.2)) / d at h
    simpa only [Q, div_eq_mul_inv, mul_assoc] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p119 (f : ℂ → ℂ) (a : ℂ) (r : ℝ) where
  inv : ℂ → ℂ
  radius : ℝ
  positive : 0 < radius
  mapsTo : MapsTo inv (ball 0 radius) (ball a r)
  injective : InjOn inv (ball 0 radius)
  derivative : ∀ u ∈ ball 0 radius, HasStrictDerivAt inv (f (inv u))⁻¹ u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p119.continuousOn {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (c : p119 f a r) : ContinuousOn c.inv (ball 0 c.radius) :=
  fun t ht => (c.derivative t ht).hasStrictFDerivAt.continuousAt.continuousWithinAt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p230 {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hn : ∀ t ∈ ball a r, f t ≠ 0) :
    Nonempty (p119 f a r) := by
  obtain ⟨primitive, hzero, hder⟩ := hf.isExactOn_ball.with_val_at a 0
  have hdiff : DifferentiableOn ℂ primitive (ball a r) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have hstrict (t : ℂ) (ht : t ∈ ball a r) : HasStrictDerivAt primitive (f t) t := by
    have h := (hdiff.analyticAt (isOpen_ball.mem_nhds ht)).hasStrictDerivAt
    rwa [(hder t ht).deriv] at h
  have ha : a ∈ ball a r := mem_ball_self hr
  let hs := (hstrict a ha).hasStrictFDerivAt_equiv (hn a ha)
  let e := hs.toOpenPartialHomeomorph primitive
  have he₀ : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have ht₀ : (0 : ℂ) ∈ e.target := hzero ▸ hs.image_mem_toOpenPartialHomeomorph_target
  have hsym : e.symm 0 = a := by
    rw [← hzero]
    exact e.left_inv he₀
  have htarget : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ e.target := e.open_target.mem_nhds ht₀
  have hmap : ∀ᶠ u in 𝓝 (0 : ℂ), e.symm u ∈ ball a r :=
    (e.continuousAt_symm ht₀) (hsym ▸ ball_mem_nhds a hr)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (htarget.and hmap)
  refine ⟨⟨e.symm, s, hs, fun _ hu => (hsub hu).2,
    e.symm.injOn.mono (fun _ hu => (hsub hu).1), ?_⟩⟩
  intro u hu
  have ht : u ∈ e.target := (hsub hu).1
  have hsource : e.symm u ∈ e.source := e.map_target ht
  have hmem : e.symm u ∈ ball a r := (hsub hu).2
  have hl : ∀ᶠ t in 𝓝 (e.symm u), e.symm (primitive t) = t :=
    e.eventually_left_inverse hsource
  have heq : primitive (e.symm u) = u := e.right_inv ht
  simpa only [heq] using (hstrict _ hmem).to_local_left_inverse (hn _ hmem) hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p478 {g : Base → ℂ} {X Y : ℂ → ℂ}
    {p : Base} {a b dx dy : ℂ}
    (hg : HasStrictFDerivAt g (linear₂ a b) (X p.1, Y p.2))
    (hx : HasStrictDerivAt X dx p.1) (hy : HasStrictDerivAt Y dy p.2) :
    HasStrictFDerivAt (fun q : Base => g (X q.1, Y q.2)) (linear₂ (a * dx) (b * dy)) p := by
  let A := (ContinuousLinearMap.toSpanSingleton ℂ dx).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let B := (ContinuousLinearMap.toSpanSingleton ℂ dy).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hx' : HasStrictFDerivAt (fun q : Base => X q.1) A p :=
    hx.hasStrictFDerivAt.comp p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt
  have hy' : HasStrictFDerivAt (fun q : Base => Y q.2) B p :=
    hy.hasStrictFDerivAt.comp p (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  have heq : (linear₂ a b).comp (A.prod B) = linear₂ (a * dx) (b * dy) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [A, B, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [← heq]
  exact hg.comp p (hx'.prodMk hy')
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p299 {F : Tripoly} {r : ℝ} (hr : 0 < r)
    {X Y sectionMap : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hX : ContinuousOn X (ball 0 (r / 2))) (hY : ContinuousOn Y (ball 0 (r / 2)))
    (hiX : InjOn X (ball 0 (r / 2))) (hiY : InjOn Y (ball 0 (r / 2)))
    (hcenter : sectionMap 0 ∈ W) {d : ℂ} (hsection : HasStrictDerivAt sectionMap d 0) (hd : d ≠ 0)
    (hzero : ∀ u ∈ ball (0 : ℂ) (r / 2), ∀ v ∈ ball (0 : ℂ) (r / 2), ∀ z ∈ W,
      eval3 F (X u) (Y v) z = 0 ↔ sectionMap (u + v) = z) :
    Nonempty (p14 F) := by
  let hs := hsection.hasStrictFDerivAt_equiv hd
  let e := hs.toOpenPartialHomeomorph sectionMap
  have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ e.source := e.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source
  have hval : ∀ᶠ t in 𝓝 (0 : ℂ), sectionMap t ∈ W :=
    hsection.hasStrictFDerivAt.continuousAt (hW.mem_nhds hcenter)
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp (hmem.and hval)
  let ρ := min (r / 2) (s / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hs_pos)
  have hρr : ball (0 : ℂ) ρ ⊆ ball 0 (r / 2) := ball_subset_ball (min_le_left ..)
  have hρs : ρ ≤ s / 2 := min_le_right ..
  have hneg : MapsTo (fun w : ℂ => -w) (ball 0 ρ) (ball 0 s) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_neg]
    linarith
  have hsum {u v : ℂ} (hu : u ∈ ball (0 : ℂ) ρ) (hv : v ∈ ball (0 : ℂ) ρ) :
      u + v ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff] at hu hv ⊢
    exact (norm_add_le u v).trans_lt (by linarith)
  have hi : InjOn sectionMap (ball 0 s) := e.injOn.mono (fun _ ht => (hs_sub ht).1)
  have hc : ContinuousOn sectionMap (ball 0 s) :=
    e.continuousOn.mono (fun _ ht => (hs_sub ht).1)
  let Z (w : ℂ) := sectionMap (-w)
  let coord : Fin 3 → ℂ → ℂ := ![X, Y, Z]
  refine ⟨⟨ρ, hρ, coord, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact hX.mono hρr
    · exact hY.mono hρr
    · exact hc.comp continuous_neg.continuousOn hneg
  · intro i
    fin_cases i
    · exact hiX.mono hρr
    · exact hiY.mono hρr
    · exact hi.comp (fun _ _ _ _ h => neg_injective h) hneg
  · intro u hu v hv w hw
    change eval3 F (X u) (Y v) (sectionMap (-w)) = 0 ↔ u + v + w = 0
    rw [hzero u (hρr hu) v (hρr hv) _ (hs_sub (hneg hw)).2]
    constructor
    · intro h
      rw [hi (hsum hu hv) (hneg hw) h, neg_add_cancel]
    · intro h
      rw [eq_neg_of_add_eq_zero_left h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p298 {F : Tripoly} {r : ℝ} (hr : 0 < r)
    {X Y : ℂ → ℂ} {k : Base → ℂ} {dk : Base → (Base →L[ℂ] ℂ)} {W : Set ℂ}
    (hW : IsOpen W) (hX : ContinuousOn X (ball 0 r)) (hY : ContinuousOn Y (ball 0 r))
    (hiX : InjOn X (ball 0 r)) (hiY : InjOn Y (ball 0 r)) (hcenter : k (0, 0) ∈ W)
    (hvertical : dk (0, 0) (0, 1) ≠ 0)
    (hder : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, HasStrictFDerivAt k (dk p) p)
    (hdiff : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, dk p (1, -1) = 0)
    (hzero : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, ∀ z ∈ W,
      eval3 F (X p.1) (Y p.2) z = 0 ↔ k p = z) :
    Nonempty (p14 F) := by
  let sectionMap (t : ℂ) := k (0, t)
  have h0 : (0, 0) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hv : HasStrictDerivAt (fun t : ℂ => ((0 : ℂ), t)) (0, 1) 0 :=
    (hasStrictDerivAt_const 0 0).prodMk (hasStrictDerivAt_id 0)
  have hd : HasStrictDerivAt sectionMap (dk (0, 0) (0, 1)) 0 :=
    (hder (0, 0) h0).comp_hasStrictDerivAt 0 hv
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  refine p299 hr hW (hX.mono hsub) (hY.mono hsub) (hiX.mono hsub)
    (hiY.mono hsub) hcenter hd hvertical ?_
  intro u hu v hv' z hz
  have hsection := p333 (a := (0 : ℂ)) (b := (0 : ℂ)) hr dk
    (fun p hp => (hder p hp).hasFDerivAt) hdiff hu hv'
  have hsum : k (u, v) = sectionMap (u + v) := by
    simpa only [sub_zero, sectionMap] using hsection
  rw [← hsum]
  exact hzero (u, v) ⟨hsub hu, hsub hv'⟩ z hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem straighten {F : Tripoly} (s : p168 F) : Nonempty (p14 F) := by
  obtain ⟨cx⟩ := p230 s.r_pos s.P_diff s.P_ne
  obtain ⟨cy⟩ := p230 (f := fun t => (s.Q t)⁻¹) s.r_pos
    (s.Q_diff.inv s.Q_ne) (fun t ht => inv_ne_zero (s.Q_ne t ht))
  let X := cx.inv
  let Y := cy.inv
  let r := min cx.radius cy.radius
  have hr : 0 < r := lt_min cx.positive cy.positive
  have hbx : ball (0 : ℂ) r ⊆ ball 0 cx.radius := ball_subset_ball (min_le_left ..)
  have hby : ball (0 : ℂ) r ⊆ ball 0 cy.radius := ball_subset_ball (min_le_right ..)
  let old (p : Base) : Base := (X p.1, Y p.2)
  have hold {p : Base} (hp : p ∈ ball 0 r ×ˢ ball 0 r) :
      old p ∈ ball s.a s.r ×ˢ ball s.b s.r :=
    ⟨cx.mapsTo (hbx hp.1), cy.mapsTo (hby hp.2)⟩
  let k := s.g ∘ old
  let dk (p : Base) := linear₂ (s.dx (old p) * (s.P (X p.1))⁻¹)
    (s.dy (old p) * s.Q (Y p.2))
  have hk (p : Base) (hp : p ∈ ball 0 r ×ˢ ball 0 r) : HasStrictFDerivAt k (dk p) p :=
    p478 (s.derivative _ (hold hp)) (cx.derivative _ (hbx hp.1))
      (by simpa only [inv_inv] using cy.derivative _ (hby hp.2))
  have hs (p : Base) (hp : p ∈ ball 0 r ×ˢ ball 0 r) : dk p (1, -1) = 0 := by
    have hsep := (div_eq_iff (s.dy_ne _ (hold hp))).mp (s.separate _ (hold hp))
    have hpne : s.P (X p.1) ≠ 0 := s.P_ne _ (hold hp).1
    change s.dx (old p) = s.P (X p.1) * s.Q (Y p.2) * s.dy (old p) at hsep
    simp only [dk, p232, mul_one, mul_neg, add_neg_eq_zero]
    rw [hsep]
    field_simp [hpne]
  have h0 : (0, 0) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hver : dk (0, 0) (0, 1) ≠ 0 := by
    simp only [dk, p232, mul_zero, mul_one, zero_add]
    exact mul_ne_zero (s.dy_ne _ (hold h0)) (s.Q_ne _ (hold h0).2)
  refine p298 (F := F) (X := X) (Y := Y) (k := k) (dk := dk) hr s.openW
    (cx.continuousOn.mono hbx) (cy.continuousOn.mono hby) (cx.injective.mono hbx)
    (cy.injective.mono hby) (s.memW (old (0, 0)) (hold h0)) hver hk hs ?_
  intro p hp z hz
  exact s.equation _ (hold hp) z hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : p68 := by
  unfold p68
  intro F J K hF rect hJ
  obtain ⟨family⟩ := p377 hF rect
  obtain ⟨select, V, hV, hne, hsingular⟩ := p383 rect hJ family
  obtain ⟨patch⟩ := p399 rect family select hV hne hsingular
  exact straighten patch
end
end H3Campaign.T03
namespace H3Campaign.T04
open H3ElekesSzabo Filter Set MvPolynomial
open scoped Polynomial.Bivariate Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p477 {F P : Tripoly} (hF : Irreducible F) (hP : P ≠ 0)
    (hdiv : F ∣ P) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Tripoly, ¬ F ∣ Q ∧ P = F ^ k * Q := by
  obtain ⟨k, Q, hQ, h⟩ := WfDvdMonoid.max_power_factor hP hF
  have hk : k ≠ 0 := by
    rintro rfl
    apply hQ
    simpa [h] using hdiv
  exact ⟨k, Nat.pos_of_ne_zero hk, Q, hQ, h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p196 {F P Q : Tripoly} {k : ℕ}
    (hk : 0 < k) (h : P = F ^ k * Q) {x y z : ℂ} (hQ : eval3 Q x y z ≠ 0) :
    eval3 P x y z = 0 ↔ eval3 F x y z = 0 := by
  simp only [eval3] at *
  rw [h, map_mul, map_pow, mul_eq_zero, or_iff_left hQ]
  exact ⟨eq_zero_of_pow_eq_zero, fun hz => by rw [hz, zero_pow hk.ne']⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p64 {s : Set ℂ} (hs : s.Infinite)
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ x ∈ s, p.eval x ≠ 0 := by
  by_contra! h
  exact hp (p.eq_zero_of_infinite_isRoot (hs.mono h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p358 {s t : Set ℂ} (hs : s.Infinite) (ht : t.Infinite)
    {B : PlanePoly} (hB : B ≠ 0) :
    ∃ x ∈ s, ∃ y ∈ t, eval2 B (x, y) ≠ 0 := by
  let b := bivariate ℂ B
  have hb : b ≠ 0 := by simpa only [map_zero] using (bivariate ℂ).injective.ne hB
  obtain ⟨y, hy, hl⟩ := p64 ht (Polynomial.leadingCoeff_ne_zero.mpr hb)
  let g := b.map (Polynomial.evalRingHom y)
  have hg : g ≠ 0 := by
    intro hg
    apply hl
    simpa [g, Polynomial.coeff_map, Polynomial.coeff_natDegree] using
      congrArg (fun p : Polynomial ℂ => p.coeff b.natDegree) hg
  obtain ⟨x, hx, hxg⟩ := p64 hs hg
  refine ⟨x, hx, y, hy, ?_⟩
  rwa [eval2, ← p38, ← Polynomial.map_evalRingHom_eval]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p352 {F B : Tripoly} (hF : p3 F)
    (hB : ¬ F ∣ B) :
    ∃ E : PlanePoly, E ≠ 0 ∧ ∀ x y z,
      eval3 F x y z = 0 → eval3 B x y z = 0 → eval2 E (x, y) = 0 := by
  let perm : Equiv.Perm (Fin 3) := Equiv.addRight 1
  let e := (MvPolynomial.renameEquiv ℂ perm).trans (MvPolynomial.finSuccEquiv ℂ 2)
  let f := e F
  let b := e B
  have hf : Irreducible f := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF.1
  have hdf : f.natDegree ≠ 0 := by
    have he := MvPolynomial.degreeOf_rename_of_injective (p := F) perm.injective 2
    change (MvPolynomial.rename perm F).degreeOf 0 = F.degreeOf 2 at he
    change ((MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.rename perm F)).natDegree ≠ 0
    rw [MvPolynomial.natDegree_finSuccEquiv, he]
    exact (hF.2 2).ne'
  have hnd : ¬ f ∣ b := by
    intro h
    exact hB (by simpa [f, b] using map_dvd e.symm h)
  refine ⟨f.resultant b, p115 hf hdf hnd, ?_⟩
  intro x y z hx hb
  obtain ⟨a, c, _, _, hac⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f b le_rfl le_rfl (Or.inl hdf)
  let ev := Polynomial.evalRingHom z |>.comp (Polynomial.mapRingHom (MvPolynomial.eval ![x, y]))
  have hev (P : Tripoly) : ev (e P) = eval3 P x y z := by
    change (((MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.rename perm P)).map
      (MvPolynomial.eval ![x, y])).eval z = _
    rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
    have hp : Fin.cons z ![x, y] ∘ perm = ![x, y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [hp, eval3]
  have h := congrArg ev hac
  simpa [map_mul, map_add, f, b, hev, hx, hb, ev, eval2] using h.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p274 {F B : Tripoly} (hF : p3 F)
    (hB : ¬ F ∣ B) (c : p14 F) :
    ∃ t : Fin 3 → ℂ, (∀ i, t i ∈ Metric.ball 0 c.radius) ∧
      t 0 + t 1 + t 2 = 0 ∧
      eval3 B (c.coord 0 (t 0)) (c.coord 1 (t 1)) (c.coord 2 (t 2)) ≠ 0 := by
  obtain ⟨E, hE, heval⟩ := p352 hF hB
  let T := Metric.ball (0 : ℂ) (c.radius / 2)
  have hr : 0 < c.radius / 2 := half_pos c.positive
  have ht : T.Infinite := infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  have hsub : T ⊆ Metric.ball 0 c.radius := Metric.ball_subset_ball (by linarith [c.positive])
  have hinf (i : Fin 3) : (c.coord i '' T).Infinite :=
    ht.image (c.injective i |>.mono hsub)
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hz⟩ :=
    p358 (hinf 0) (hinf 1) hE
  let w := -(u + v)
  have hw : w ∈ Metric.ball 0 c.radius := by
    have hu' : ‖u‖ < c.radius / 2 := by simpa [T, Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < c.radius / 2 := by simpa [T, Metric.mem_ball, dist_zero_right] using hv
    rw [Metric.mem_ball, dist_zero_right, show w = -(u + v) by rfl, norm_neg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hs : u + v + w = 0 := add_neg_cancel _
  have hzF := (c.equation u (hsub hu) v (hsub hv) w hw).mpr hs
  refine ⟨![u, v, w], ?_, hs, fun hb => hz (heval _ _ _ hzF hb)⟩
  intro i
  fin_cases i
  · exact hsub hu
  · exact hsub hv
  · exact hw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p33 : PlanePoly ≃+* ℂ[X][Y] :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans (bivariate ℂ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p240 {G : PlanePoly} (h : Irreducible G) :
    Irreducible (p33 G) :=
  (MulEquiv.irreducible_iff p33.toMulEquiv).mpr h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p339 (G : PlanePoly) (x y : ℂ) :
    (p33 G).evalEval x y = MvPolynomial.eval ![x, y] G := by
  change (bivariate ℂ (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G)).evalEval x y = _
  have h : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [p38, MvPolynomial.eval_rename, h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p418 {g : Polynomial ℂ} (h : Irreducible (Polynomial.C g)) :
    Irreducible g := by
  refine ⟨fun hu => h.not_isUnit (hu.map Polynomial.C), ?_⟩
  intro a b hab
  have he : Polynomial.C g = Polynomial.C a * Polynomial.C b := by rw [hab, map_mul]
  exact (h.isUnit_or_isUnit he).imp Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p241 (G : PlanePoly) (hG : Irreducible G)
    (hd : 2 ≤ G.totalDegree) : (p33 G).natDegree ≠ 0 := by
  intro hz
  let g := (p33 G).coeff 0
  have he : p33 G = Polynomial.C g := Polynomial.eq_C_of_natDegree_eq_zero hz
  have hg : Irreducible g := p418 (he ▸ p240 hG)
  have hdeg : g.natDegree = 1 := (IsAlgClosed.splits g).natDegree_eq_one_of_irreducible hg
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg.le
  have he' : p33 (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) =
      Polynomial.C g := by
    rw [hab]
    have hX : (MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.X (1 : Fin 2)) =
        Polynomial.C (MvPolynomial.X (0 : Fin 1)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    have hC (z : ℂ) : MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.C z) =
        Polynomial.C (MvPolynomial.C z) := by simp [MvPolynomial.finSuccEquiv_apply]
    simp [p33, bivariate, hX, hC, MvPolynomial.uniqueAlgEquiv]
  have hGe := p33.injective (he.trans he'.symm)
  have hbound : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp))
  rw [hGe] at hd
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fibre (g : ℂ[X][Y]) (x : ℂ) : Polynomial ℂ :=
  g.map (Polynomial.evalRingHom x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_fibre (g : ℂ[X][Y]) (x y : ℂ) :
    (fibre g x).eval y = g.evalEval x y :=
  Polynomial.map_evalRingHom_eval x y g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fibreGuard (g : ℂ[X][Y]) : Polynomial ℂ :=
  g.leadingCoeff * g.resultant g.derivative
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p389 {G : PlanePoly} (hG : Irreducible G) (hd : 2 ≤ G.totalDegree) :
    fibreGuard (p33 G) ≠ 0 := by
  let g := p33 G
  have hg : Irreducible g := p240 hG
  have hdeg : g.natDegree ≠ 0 := p241 G hG hd
  have hnd : ¬ g ∣ g.derivative := by
    intro h
    have hl := Polynomial.natDegree_le_of_dvd h (Polynomial.derivative_ne_zero.mpr hdeg)
    exact (Polynomial.natDegree_derivative_lt hdeg).not_ge hl
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero)
    (p115 hg hdeg hnd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem good_fibre {g : ℂ[X][Y]} {x : ℂ} (h : (fibreGuard g).eval x ≠ 0)
    (hdeg : g.natDegree ≠ 0) :
    (fibre g x).natDegree = g.natDegree ∧
      ∀ y, (fibre g x).IsRoot y → ¬ (fibre g x).derivative.IsRoot y := by
  rw [fibreGuard, Polynomial.eval_mul, mul_ne_zero_iff] at h
  have hdeg' : (fibre g x).natDegree = g.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
    simpa [fibre, Polynomial.coeff_map, Polynomial.coeff_natDegree] using h.1
  refine ⟨hdeg', fun y hy hy' => h.2 ?_⟩
  exact (p108 (Polynomial.evalRingHom x) hdeg' hdeg le_rfl).mpr
    ⟨y, hy, by simpa only [Polynomial.IsRoot, fibre, Polynomial.derivative_map] using hy'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p197 (P : Tripoly) (a : Fin 3 → ℂ) :
    eval3 P (a 0) (a 1) (a 2) = MvPolynomial.eval a P := by
  have he : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  simp only [eval3, he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coordGuard (i : Fin 3) (g : Polynomial ℂ) : Tripoly :=
  MvPolynomial.rename (fun _ : Fin 1 => i) ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm g)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p336 (a : Fin 3 → ℂ) (i : Fin 3) (g : Polynomial ℂ) :
    MvPolynomial.eval a (coordGuard i g) = g.eval (a i) := by
  rw [coordGuard, MvPolynomial.eval_rename, Function.comp_def]
  simpa only [MvPolynomial.eval₂_id, Polynomial.eval₂_id] using
    (MvPolynomial.eval₂_const_uniqueAlgEquiv_symm (φ := RingHom.id ℂ) (f := g) (a := a i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p234 {F H : Tripoly} (hF : p3 F) (hH : H ≠ 0)
    {i : Fin 3} (hi : i ∉ H.vars) : ¬ F ∣ H := by
  classical
  rintro ⟨R, rfl⟩
  have hz : (F * R).degreeOf i = 0 := by
    by_contra hn
    exact hi (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
  rw [MvPolynomial.degreeOf_mul_eq hF.1.ne_zero (right_ne_zero_of_mul hH)] at hz
  have hpos := hF.2 i
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p311 {F : Tripoly} (hF : p3 F)
    (i : Fin 3) {g : Polynomial ℂ} (hg : g ≠ 0) : ¬ F ∣ coordGuard i g := by
  classical
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp [j]
    split_ifs with h
    · simp [h]
    · exact Ne.symm h
  have hne : coordGuard i g ≠ 0 := by
    let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    have hinj : Function.Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
    have h := (MvPolynomial.rename_injective _ hinj).comp e.injective
    simpa only [coordGuard, Function.comp_apply, e, map_zero] using h.ne hg
  apply p234 hF hne (i := j)
  intro h
  obtain ⟨_, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
  exact hji hi.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def xcoord (i : Fin 3) : Tripoly := MvPolynomial.X i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p136 {F : Tripoly} (hF : p3 F) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : ¬ F ∣ xcoord i - xcoord j := by
  classical
  have hne : xcoord i - xcoord j ≠ 0 := sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)
  apply p234 hF hne (i := k)
  intro hk
  have hm := MvPolynomial.vars_sub_subset (xcoord i) hk
  simp [xcoord, hki, hkj] at hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p300 {F Q : Tripoly} (hF : p3 F)
    (hQ : ¬ F ∣ Q) (c : p14 F) (g : Fin 3 → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    ∃ t : Fin 3 → ℂ, (∀ i, t i ∈ Metric.ball 0 c.radius) ∧
      t 0 + t 1 + t 2 = 0 ∧
      let a := fun i => c.coord i (t i)
      Function.Injective a ∧ MvPolynomial.eval a Q ≠ 0 ∧ ∀ i, (g i).eval (a i) ≠ 0 := by
  classical
  let D₀₁ := xcoord 0 - xcoord 1
  let D₀₂ := xcoord 0 - xcoord 2
  let D₁₂ := xcoord 1 - xcoord 2
  let Q' := if Q.totalDegree = 0 then 1 else Q
  have hQ' : ¬ F ∣ Q' := by
    dsimp [Q']
    split_ifs
    · exact fun h => hF.1.not_isUnit (isUnit_of_dvd_one h)
    · exact hQ
  let B := Q' * (D₀₁ * (D₀₂ * D₁₂)) * ∏ i, coordGuard i (g i)
  have h₀₁ : ¬ F ∣ D₀₁ := p136 hF (k := 2) (by decide) (by decide) (by decide)
  have h₀₂ : ¬ F ∣ D₀₂ := p136 hF (k := 1) (by decide) (by decide) (by decide)
  have h₁₂ : ¬ F ∣ D₁₂ := p136 hF (k := 0) (by decide) (by decide) (by decide)
  have hp := hF.1.prime
  have hB : ¬ F ∣ B := by
    simp only [B, hp.dvd_mul, hp.dvd_finsetProd_iff, hQ', h₀₁, h₀₂, h₁₂, false_or]
    exact fun ⟨i, _, hi⟩ => p311 hF i (hg i) hi
  obtain ⟨t, ht, hs, htB⟩ := p274 hF hB c
  let a := fun i => c.coord i (t i)
  have ht' : MvPolynomial.eval a B ≠ 0 :=
    (p197 B a) ▸ htB
  simp only [B, D₀₁, D₀₂, D₁₂, map_mul, map_sub, xcoord, MvPolynomial.eval_X,
    mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff, p336, Finset.mem_univ,
    true_implies, sub_ne_zero] at ht'
  obtain ⟨⟨hQval, h01, h02, h12⟩, hg'⟩ := ht'
  have hQne : eval a Q ≠ 0 := by
    by_cases h : Q.totalDegree = 0
    · have hc := totalDegree_eq_zero_iff_eq_C.mp h
      have hcoef : Q.coeff 0 ≠ 0 := by
        intro hz
        apply hQ
        rw [hc, hz, map_zero]
        exact dvd_zero _
      rwa [hc, eval_C]
    · simpa only [Q', if_neg h] using hQval
  have ha : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
      exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim
  exact ⟨t, ht, hs, ha, hQne, hg'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p130 (g : Polynomial ℂ) (n : ℕ∞ω) :
    ContDiff ℂ n g.eval := by
  simp only [Polynomial.eval_eq_sum_range]
  exact ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_id.pow i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p131 (g : ℂ[X][Y]) (n : ℕ∞ω) :
    ContDiff ℂ n (fun p : ℂ × ℂ => g.evalEval p.1 p.2) := by
  have he (p : ℂ × ℂ) : g.evalEval p.1 p.2 =
      ∑ i ∈ Finset.range (g.natDegree + 1), (g.coeff i).eval p.1 * p.2 ^ i := by
    simp only [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := g), Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  simp only [he]
  refine ContDiff.sum (fun i _ => ?_)
  exact ((p130 (g.coeff i) n).comp contDiff_fst).mul (contDiff_snd.pow i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p392 (g : ℂ[X][Y]) (x y : ℂ) :
    fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) (0, 1) =
      (fibre g x).derivative.eval y := by
  let f := fun p : ℂ × ℂ => g.evalEval p.1 p.2
  have hdf : DifferentiableAt ℂ f (x, y) :=
    (p131 g 1).differentiable (by decide) _
  have hdy : HasDerivAt (fun t : ℂ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hdf.hasFDerivAt.comp_hasDerivAt y hdy
  have he : f ∘ (fun t : ℂ => (x, t)) = (fibre g x).eval := by
    funext t
    exact (Polynomial.map_evalRingHom_eval x t g).symm
  rw [he] at h
  exact h.unique ((fibre g x).hasDerivAt y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p393 {g : ℂ[X][Y]} {x y : ℂ}
    (h : ¬ (fibre g x).derivative.IsRoot y) :
    (fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  let l := fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) ∘L
    ContinuousLinearMap.inr ℂ ℂ ℂ
  have hl : l 1 = (fibre g x).derivative.eval y := p392 g x y
  have hn : l 1 ≠ 0 := hl.trans_ne h
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (l 1) hn), ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change t * l 1 = l t
  simpa using (l.map_smul t (1 : ℂ)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p469 {g : ℂ[X][Y]} {x y : ℂ}
    (hy : (fibre g x).IsRoot y) (hs : ¬ (fibre g x).derivative.IsRoot y) :
    ∃ b : ℂ → ℂ,
      (∀ᶠ t in 𝓝 x, ContinuousAt b t ∧ (fibre g t).IsRoot (b t)) ∧
      (∀ᶠ z : ℂ × ℂ in 𝓝 (x, y), (fibre g z.1).IsRoot z.2 ↔ b z.1 = z.2) := by
  let h := (p131 g (1 : ℕ∞ω)).contDiffAt (x := (x, y))
  let hi := p393 hs
  have h0 : (1 : ℕ∞ω) ≠ 0 := by decide
  let b := h.implicitFunction h0 hi
  have hval : g.evalEval x y = 0 := (Polynomial.map_evalRingHom_eval x y g).symm.trans hy
  have hcont := (h.contDiffAt_implicitFunction h0 hi).eventually (by decide)
  have hb := h.eventually_apply_implicitFunction h0 hi
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [hcont, hb] with t ht ht'
    refine ⟨ht.continuousAt, ?_⟩
    exact (Polynomial.map_evalRingHom_eval t (b t) g).trans (ht'.trans hval)
  · filter_upwards [h.eventually_apply_eq_iff_implicitFunction h0 hi] with z hz
    simpa only [hval, b, Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p391 (g : ℂ[X][Y]) (x : ℂ)
    (hdeg : g.natDegree ≠ 0)
    (hstable : ∀ᶠ t in 𝓝 x, (fibre g t).natDegree = g.natDegree) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 x, ∀ y, (fibre g t).IsRoot y → y ∈ Metric.closedBall 0 R := by
  let n := g.natDegree
  let B := fun t : ℂ =>
    (Finset.range n).sup (fun i => ‖(g.coeff i).eval t‖₊) / ‖g.leadingCoeff.eval t‖₊ + 1
  have hnonzero : fibre g x ≠ 0 := by
    intro he
    exact hdeg (hstable.self_of_nhds.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have hlead : g.leadingCoeff.eval x ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr hnonzero
    rwa [← Polynomial.coeff_natDegree, hstable.self_of_nhds, fibre, Polynomial.coeff_map,
      Polynomial.coeff_natDegree] at h
  have hn (p : Polynomial ℂ) : Continuous (fun t : ℂ => ‖p.eval t‖₊) :=
    (p130 p 1).continuous.nnnorm
  have hc : ContinuousAt B x :=
    ((Continuous.finset_sup_apply (fun i _ => hn (g.coeff i))).continuousAt.div
      (hn g.leadingCoeff).continuousAt (nnnorm_ne_zero_iff.mpr hlead)).add continuousAt_const
  have hlt : ∀ᶠ t in 𝓝 x, B t < B x + 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  refine ⟨((B x + 1 : NNReal) : ℝ), ?_⟩
  filter_upwards [hstable, hlt] with t ht hlt
  intro y hy
  have hne : fibre g t ≠ 0 := by
    intro he
    exact hdeg (ht.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have he : (fibre g t).cauchyBound = B t := by
    rw [Polynomial.cauchyBound, ← Polynomial.coeff_natDegree, ht]
    simp only [fibre, Polynomial.coeff_map, Polynomial.coeff_natDegree, B, n]
    rfl
  have hy' := (hy.norm_lt_cauchyBound hne).trans (show (fibre g t).cauchyBound < B x + 1 by rwa [he])
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast hy'.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p390 (g : ℂ[X][Y]) (x : ℂ) (hdeg : g.natDegree ≠ 0)
    (hstable : ∀ᶠ t in 𝓝 x, (fibre g t).natDegree = g.natDegree)
    (hsimple : ∀ y, (fibre g x).IsRoot y → ¬ (fibre g x).derivative.IsRoot y) :
    ∃ (I : Finset ℂ) (b : I → ℂ → ℂ) (r : ℝ), 0 < r ∧
      (∀ i, ContinuousOn (b i) (Metric.ball x r)) ∧
      ∀ t ∈ Metric.ball x r, ∀ y : ℂ, (fibre g t).IsRoot y ↔ ∃ i, b i t = y := by
  classical
  let I := (fibre g x).roots.toFinset
  have hne : fibre g x ≠ 0 := by
    intro he
    exact hdeg (hstable.self_of_nhds.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have hmem (y : ℂ) : y ∈ I ↔ (fibre g x).IsRoot y := by
    simp [I, Polynomial.mem_roots hne]
  have hbranches (a : I) := p469 ((hmem a).mp a.2) (hsimple a ((hmem a).mp a.2))
  choose b hcont heq using hbranches
  have hbox (a : I) : ∃ r > 0, ∀ z ∈ Metric.ball (x, (a : ℂ)) r,
      (fibre g z.1).IsRoot z.2 ↔ b a z.1 = z.2 :=
    Metric.eventually_nhds_iff_ball.mp (heq a)
  choose r hr hball using hbox
  let V := ⋃ a : I, Metric.ball (a : ℂ) (r a)
  have hV : IsOpen V := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  obtain ⟨R, hR⟩ := p391 g x hdeg hstable
  let K := Metric.closedBall (0 : ℂ) R \ V
  have hK : IsCompact K := (isCompact_closedBall _ _).diff hV
  have hnonroot (y : ℂ) (hy : y ∈ K) : ¬ (fibre g x).IsRoot y := by
    intro h
    let a : I := ⟨y, (hmem y).mpr h⟩
    exact hy.2 (Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr a)⟩)
  have hnear : ∀ᶠ t in 𝓝 x, ∀ y ∈ K, ¬ (fibre g t).IsRoot y := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hc := (p131 g 1).continuous.continuousAt (x := (x, y))
    have hn' : g.evalEval x y ≠ 0 := by
      simpa only [Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hnonroot y hy
    simpa only [Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hc.eventually_ne hn'
  have hlocal := Filter.eventually_all.mpr hcont
  have hsmall : ∀ᶠ t in 𝓝 x, ∀ a : I, t ∈ Metric.ball x (r a) :=
    Filter.eventually_all.mpr (fun a => Metric.ball_mem_nhds x (hr a))
  obtain ⟨s, hs, hall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlocal.and (hsmall.and (hR.and hnear)))
  refine ⟨I, b, s, hs, fun a t ht => ((hall t ht).1 a).1.continuousWithinAt, ?_⟩
  intro t ht y
  obtain ⟨hc, hm, hbound, hout⟩ := hall t ht
  constructor
  · intro hy
    have hV' : y ∈ V := by
      by_contra hn'
      exact hout y ⟨hbound y hy, hn'⟩ hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hV'
    have ha' : (t, y) ∈ Metric.ball (x, (a : ℂ)) (r a) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hm a, ha⟩
    exact ⟨a, (hball a (t, y) ha').mp hy⟩
  · rintro ⟨a, rfl⟩
    exact (hc a).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p31 (a b c : Fin 2 → ℂ) : ℂ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p402 {a b c : (Fin 2 → ℂ)} (hab : a 0 ≠ b 0) :
    (∃ l, p15 l a ∧ p15 l b ∧ p15 l c) ↔
      p31 a b c = 0 := by
  constructor
  · rintro ⟨⟨s, t⟩, ha, hb, hc⟩
    unfold p15 p4 at ha hb hc
    unfold p31
    rw [← ha, ← hb, ← hc]
    ring
  · intro hh
    let s := (b 1 - a 1) / (b 0 - a 0)
    have h₁ : s * (b 0 - a 0) = b 1 - a 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
    have h₂ : s * (c 0 - a 0) = c 1 - a 1 := by
      dsimp [s]
      field_simp [sub_ne_zero.mpr hab.symm]
      unfold p31 at hh
      linear_combination -hh
    refine ⟨(s, a 1 - s * a 0), ?_, ?_, ?_⟩ <;> unfold p15 p4 <;> dsimp
    · ring
    · linear_combination h₁
    · linear_combination h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p223 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p480 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact (hij hab).elim | exact (hij hab.symm).elim |
    exact (hik hab).elim | exact (hik hab.symm).elim |
    exact (hjk hab).elim | exact (hjk hab.symm).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p271 {q : (Fin 3 × ℤ) → (Fin 2 → ℂ)}
    {L : Set (Fin 3 × ℤ)}
    (h : ∀ x y z : ℤ, ((0, x) : Fin 3 × ℤ) ∈ L → ((1, y) : Fin 3 × ℤ) ∈ L →
      ((2, z) : Fin 3 × ℤ) ∈ L →
      ((∃ l, p15 l (q (0, x)) ∧ p15 l (q (1, y)) ∧
        p15 l (q (2, z))) ↔ x + y + z = 0)) :
    p49 q L := by
  intro a ha b hb c hc hab hac hbc
  let f : Fin 3 → Fin 3 × ℤ := ![a, b, c]
  have hm : ∀ i, f i ∈ L := p223.mpr ⟨ha, hb, hc⟩
  have hcol : (fun i => (f i).1) = ![a.1, b.1, c.1] := by
    funext i
    fin_cases i <;> rfl
  have hi : Function.Injective (fun i => (f i).1) := hcol ▸ p480 hab hac hbc
  let e := Equiv.ofBijective (fun i => (f i).1) ⟨hi, Finite.surjective_of_injective hi⟩
  let j : Fin 3 → ℤ := fun i => (f (e.symm i)).2
  have hj (i : Fin 3) : (i, j i) = f (e.symm i) :=
    Prod.ext (e.apply_symm_apply i).symm rfl
  have hjm (i : Fin 3) : (i, j i) ∈ L := hj i ▸ hm (e.symm i)
  have hlines : (∃ l, ∀ i, p15 l (q (f i))) ↔
      ∃ l, ∀ i, p15 l (q (i, j i)) := by
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨l, fun i => hj i ▸ hl (e.symm i)⟩
    · rintro ⟨l, hl⟩
      refine ⟨l, fun i => ?_⟩
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      exact hj k ▸ hl k
  have hs : j 0 + j 1 + j 2 = a.2 + b.2 + c.2 := by
    have he := e.symm.sum_comp (fun i => (f i).2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
    exact he
  have hl := h (j 0) (j 1) (j 2) (hjm 0) (hjm 1) (hjm 2)
  simp only [p223] at hlines
  exact hlines.trans (hs ▸ hl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p433 (m : ℕ) {a : Fin 3 × ℤ} (ha : a ∈ p11 m) :
    ‖(a.2 : ℂ)‖ ≤ (m : ℝ) + 5 := by
  change -(m : ℤ) - 5 ≤ a.2 ∧ a.2 ≤ (m : ℤ) + 5 at ha
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have h : -((m : ℝ) + 5) ≤ (a.2 : ℝ) := by exact_mod_cast (show -((m : ℤ) + 5) ≤ a.2 by omega)
    exact h
  · exact_mod_cast ha.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p417 (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℂ, δ ≠ 0 ∧ ∀ a ∈ p11 m, (a.2 : ℂ) * δ ∈ Metric.ball 0 r := by
  let t : ℝ := r / ((m : ℝ) + 6)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(t : ℂ), by exact_mod_cast ht.ne', fun a ha => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  calc
    ‖(a.2 : ℂ)‖ * t ≤ ((m : ℝ) + 5) * t := mul_le_mul_of_nonneg_right (p433 m ha) ht.le
    _ < ((m : ℝ) + 6) * t := mul_lt_mul_of_pos_right (by linarith) ht
    _ = r := by dsimp [t]; field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p489 (G : Fin 3 → MvPolynomial (Fin 2) ℂ)
    {r : ℝ} (hr : 0 < r) (p : Fin 3 → ℂ → (Fin 2 → ℂ))
    (hsep : Set.InjOn (fun a : Fin 3 × ℂ => p a.1 a.2 0) {a | a.2 ∈ Metric.ball 0 r})
    (hcurve : ∀ i u, u ∈ Metric.ball 0 r → eval (p i u) (G i) = 0)
    (hdet : ∀ u ∈ Metric.ball 0 r, ∀ v ∈ Metric.ball 0 r, ∀ w ∈ Metric.ball 0 r,
      p31 (p 0 u) (p 1 v) (p 2 w) = 0 ↔ u + v + w = 0) (m : ℕ) :
    ∃ q : (Fin 3 × ℤ) → (Fin 2 → ℂ), p49 q (p11 m) ∧
      Set.InjOn (fun a => q a 0) (p11 m) ∧
      ∀ a ∈ p11 m, eval (q a) (G a.1) = 0 := by
  obtain ⟨δ, hδ, hstep⟩ := p417 m hr
  let label (a : Fin 3 × ℤ) : Fin 3 × ℂ := (a.1, (a.2 : ℂ) * δ)
  let q (a : Fin 3 × ℤ) : (Fin 2 → ℂ) := p (label a).1 (label a).2
  have hq : Set.InjOn (fun a => q a 0) (p11 m) := by
    intro a ha b hb heq
    have he : label a = label b := hsep (hstep a ha) (hstep b hb) heq
    refine Prod.ext (congrArg (fun a : Fin 3 × ℂ => a.1) he) ?_
    have hh := mul_right_cancel₀ hδ (congrArg (fun a : Fin 3 × ℂ => a.2) he)
    exact_mod_cast hh
  refine ⟨q, p271 ?_, hq, fun a ha => hcurve a.1 _ (hstep a ha)⟩
  intro x y z hx hy hz
  have hxy : q (0, x) 0 ≠ q (1, y) 0 := by
    intro he
    have hh : (0 : Fin 3) = 1 := congrArg Prod.fst (hq hx hy he)
    exact (by decide : (0 : Fin 3) ≠ 1) hh
  rw [p402 hxy]
  change p31 (p 0 ((x : ℂ) * δ)) (p 1 ((y : ℂ) * δ)) (p 2 ((z : ℂ) * δ)) = 0 ↔ _
  rw [hdet _ (hstep (0, x) hx) _ (hstep (1, y) hy) _ (hstep (2, z) hz),
    ← add_mul, ← add_mul, mul_eq_zero, or_iff_left hδ]
  norm_cast
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p18 (z : ℂ × ℂ) : Fin 3 → ℂ := ![z.1, z.2, -(z.1 + z.2)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p186 (i : Fin 3) :
    Continuous (fun z : ℂ × ℂ => p18 z i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact (continuous_fst.add continuous_snd).neg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p243 (z : ℂ × ℂ) :
    p18 z 0 + p18 z 1 + p18 z 2 = 0 := by
  change z.1 + z.2 + -(z.1 + z.2) = 0
  exact add_neg_cancel _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p438 {a : Fin 3 → ℂ} (ha : a 0 + a 1 + a 2 = 0) :
    p18 (a 0, a 1) = a := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(a 0 + a 1) = a 2
    linear_combination -ha
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p355 {I : Fin 3 → Type} [∀ i, Fintype (I i)]
    {t : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (ht : t 0 + t 1 + t 2 = 0)
    (p : ∀ i, I i → ℂ → (Fin 2 → ℂ))
    (hcont : ∀ i j, ContinuousOn (p i j) (Metric.ball (t i) r))
    (hcover : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (t i) r) →
      a 0 + a 1 + a 2 = 0 → ∃ j : ∀ i, I i,
        p31 (p 0 (j 0) (a 0)) (p 1 (j 1) (a 1)) (p 2 (j 2) (a 2)) = 0) :
    ∃ (j : ∀ i, I i) (U : Set (ℂ × ℂ)), IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
      (∀ i, p18 z i ∈ Metric.ball (t i) r) ∧
      p31 (p 0 (j 0) z.1) (p 1 (j 1) z.2) (p 2 (j 2) (-(z.1 + z.2))) = 0 := by
  classical
  let D : Set (ℂ × ℂ) := {z | ∀ i, p18 z i ∈ Metric.ball (t i) r}
  have hD : IsOpen D := by
    suffices D = ⋂ i, (fun z => p18 z i) ⁻¹' Metric.ball (t i) r by
      rw [this]
      exact isOpen_iInter_of_finite
        (fun i => Metric.isOpen_ball.preimage (p186 i))
    ext z
    simp [D]
  have hbase : (t 0, t 1) ∈ D := by
    change ∀ i, p18 (t 0, t 1) i ∈ Metric.ball (t i) r
    rw [p438 ht]
    exact fun i => Metric.mem_ball_self hr
  let v (j : ∀ i, I i) (i : Fin 3) (z : D) := p i (j i) (p18 z.1 i)
  have hv (j : ∀ i, I i) (i : Fin 3) (k : Fin 2) : Continuous (fun z => v j i z k) := by
    apply (continuous_apply k).comp
    exact (hcont i (j i)).comp_continuous
      ((p186 i).comp continuous_subtype_val) (fun z => z.2 i)
  let branch (j : ∀ i, I i) : Set D := {z | p31 (v j 0 z) (v j 1 z) (v j 2 z) = 0}
  have hclosed (j : ∀ i, I i) : IsClosed (branch j) := by
    apply isClosed_eq _ continuous_const
    unfold p31
    exact (((hv j 1 0).sub (hv j 0 0)).mul ((hv j 2 1).sub (hv j 0 1))).sub
      (((hv j 1 1).sub (hv j 0 1)).mul ((hv j 2 0).sub (hv j 0 0)))
  have hc : ∀ z ∈ (univ : Set D), ∃ j ∈ (Finset.univ : Finset (∀ i, I i)), z ∈ branch j := by
    intro z _
    obtain ⟨j, hj⟩ := hcover (p18 z.1) z.2 (p243 z.1)
    exact ⟨j, Finset.mem_univ j, hj⟩
  obtain ⟨j, _, W, hW, hWne, hsub⟩ :=
    p146 Finset.univ branch (fun j _ => hclosed j)
      isOpen_univ ⟨⟨(t 0, t 1), hbase⟩, trivial⟩ hc
  refine ⟨j, Subtype.val '' W, hD.isOpenMap_subtype_val _ hW, hWne.image _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.2, (hsub hz).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p25 {d n : ℕ} (p : p12 d n)
    {F : Tripoly} (c : p14 F) (Q : Tripoly) where
  center : Fin 3 → ℂ
  sum_center : center 0 + center 1 + center 2 = 0
  radius : ℝ
  positive : 0 < radius
  labels : Fin 3 → Finset ℂ
  ordinate : ∀ i, labels i → ℂ → ℂ
  continuous : ∀ i j, ContinuousOn (ordinate i j) (Metric.ball (center i) radius)
  chart : ∀ i, Metric.ball (center i) radius ⊆ Metric.ball 0 c.radius
  cofactor : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    eval3 Q (c.coord 0 (a 0)) (c.coord 1 (a 1)) (c.coord 2 (a 2)) ≠ 0
  separates : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    Function.Injective (fun i => c.coord i (a i))
  roots : ∀ i u, u ∈ Metric.ball (center i) radius → ∀ y : ℂ,
    eval ![c.coord i u, y] (p.curves i) = 0 ↔ ∃ j, ordinate i j u = y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chart_box {F Q : Tripoly} (c : p14 F)
    {t : Fin 3 → ℂ} (ht : ∀ i, t i ∈ Metric.ball 0 c.radius)
    (hsep : Function.Injective (fun i => c.coord i (t i)))
    (hQ : eval (fun i => c.coord i (t i)) Q ≠ 0)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ r > 0, (∀ i, Metric.ball (t i) r ⊆ Metric.ball 0 c.radius) ∧
      (∀ i u, u ∈ Metric.ball (t i) r → c.coord i u ∈ Metric.ball (c.coord i (t i)) (s i)) ∧
      ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (t i) r) →
        eval (fun i => c.coord i (a i)) Q ≠ 0 ∧ Function.Injective (fun i => c.coord i (a i)) := by
  let ab (a : Fin 3 → ℂ) (i : Fin 3) := c.coord i (a i)
  have hc (i : Fin 3) : ContinuousAt (c.coord i) (t i) :=
    (c.continuous i (t i) (ht i)).continuousAt (Metric.isOpen_ball.mem_nhds (ht i))
  have hv (i : Fin 3) : ContinuousAt (fun a => ab a i) t :=
    (hc i).comp' (f := fun a : Fin 3 → ℂ => a i) (continuous_apply i).continuousAt
  have hab : ContinuousAt ab t := continuousAt_pi.mpr hv
  have hq := ((MvPolynomial.continuous_eval Q).continuousAt.comp hab).eventually_ne hQ
  have hn : ∀ᶠ a in 𝓝 t, ∀ i j, i ≠ j → ab a i ≠ ab a j := by
    refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hne := ((hv i).sub (hv j)).eventually_ne (sub_ne_zero.mpr (hsep.ne h))
      filter_upwards [hne] with a ha _
      exact sub_ne_zero.mp ha
  have he₁ : ∀ᶠ a in 𝓝 t, ∀ i, a i ∈ Metric.ball 0 c.radius :=
    Filter.eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds (ht i)))
  have he₂ : ∀ᶠ a in 𝓝 t, ∀ i, ab a i ∈ Metric.ball (ab t i) (s i) :=
    Filter.eventually_all.mpr (fun i => (hv i).eventually_mem (Metric.ball_mem_nhds _ (hs i)))
  obtain ⟨r, hr, hm⟩ := Metric.eventually_nhds_iff_ball.mp (he₁.and (he₂.and (hq.and hn)))
  have hbox (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (t i) r) : a ∈ Metric.ball t r :=
    (dist_pi_lt_iff hr).mpr ha
  have hu (i : Fin 3) {u : ℂ} (hu : u ∈ Metric.ball (t i) r) :
      Function.update t i u ∈ Metric.ball t r := by
    apply hbox
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hu
    · rw [Function.update_of_ne h]
      exact Metric.mem_ball_self hr
  refine ⟨r, hr, ?_, ?_, fun a ha => ?_⟩
  · intro i u huh
    simpa only [Function.update_self] using (hm _ (hu i huh)).1 i
  · intro i u huh
    simpa only [ab, Function.update_self] using (hm _ (hu i huh)).2.1 i
  · obtain ⟨_, _, hq', hn'⟩ := hm a (hbox a ha)
    exact ⟨hq', fun i j he => not_ne_iff.mp (fun h => hn' i j h he)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p385 {d n : ℕ} (p : p12 d n)
    {F Q : Tripoly} (c : p14 F) (hF : p3 F) (hQ : ¬ F ∣ Q) :
    Nonempty (p25 p c Q) := by
  let g := fun i => p33 (p.curves i)
  let guard := fun i => fibreGuard (g i)
  have hg (i : Fin 3) : (g i).natDegree ≠ 0 :=
    p241 _ (p.irreducible i) (p.minDegree i)
  have hguard (i : Fin 3) : guard i ≠ 0 := p389 (p.irreducible i) (p.minDegree i)
  obtain ⟨t, ht, hsum, hsep, hq, hx⟩ := p300 hF hQ c guard hguard
  let x := fun i => c.coord i (t i)
  have hbranch (i : Fin 3) :
      ∃ (I : Finset ℂ) (b : I → ℂ → ℂ) (s : ℝ), 0 < s ∧
        (∀ j, ContinuousOn (b j) (Metric.ball (x i) s)) ∧
        ∀ u ∈ Metric.ball (x i) s, ∀ y : ℂ, (fibre (g i) u).IsRoot y ↔ ∃ j, b j u = y := by
    have hstable : ∀ᶠ u in 𝓝 (x i), (fibre (g i) u).natDegree = (g i).natDegree := by
      filter_upwards [(p130 (guard i) 1).continuous.continuousAt.eventually_ne (hx i)]
        with u hu
      exact (good_fibre hu (hg i)).1
    exact p390 (g i) (x i) (hg i) hstable (good_fibre (hx i) (hg i)).2
  choose I b s hs hb hroots using hbranch
  obtain ⟨r, hr, hchart, hbox, hgood⟩ := chart_box c ht hsep hq s hs
  refine ⟨⟨t, hsum, r, hr, I, fun i j u => b i j (c.coord i u), ?_, hchart, ?_, ?_, ?_⟩⟩
  · intro i j
    exact (hb i j).comp ((c.continuous i).mono (hchart i)) (hbox i)
  · intro a ha
    exact (p197 Q (fun i => c.coord i (a i))) ▸ (hgood a ha).1
  · exact fun a ha => (hgood a ha).2
  · intro i u hu y
    rw [← p339, ← eval_fibre]
    exact hroots i _ (hbox i u hu) y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p25.point {d n : ℕ} {p : p12 d n} {F Q : Tripoly}
  {c : p14 F} (b : p25 p c Q) (i : Fin 3) (j : b.labels i)
  (u : ℂ) : Fin 2 → ℂ := ![c.coord i u, b.ordinate i j u]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25.point_continuous {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {c : p14 F} (b : p25 p c Q)
    (i : Fin 3) (j : b.labels i) : ContinuousOn (b.point i j) (Metric.ball (b.center i) b.radius) := by
  apply continuousOn_pi.mpr
  intro k
  fin_cases k
  · exact (c.continuous i).mono (b.chart i)
  · exact b.continuous i j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25.point_on_curve {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {c : p14 F} (b : p25 p c Q)
    (i : Fin 3) (j : b.labels i) {u : ℂ} (hu : u ∈ Metric.ball (b.center i) b.radius) :
    eval (b.point i j u) (p.curves i) = 0 :=
  (b.roots i u hu (b.ordinate i j u)).mpr ⟨j, rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25.distinct_abscissae {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {c : p14 F} (b : p25 p c Q)
    {i j : Fin 3} (hij : i ≠ j) {u v : ℂ} (hu : u ∈ Metric.ball (b.center i) b.radius)
    (hv : v ∈ Metric.ball (b.center j) b.radius) : c.coord i u ≠ c.coord j v := by
  classical
  let a (k : Fin 3) := if k = i then u else if k = j then v else b.center k
  have hmem (k : Fin 3) : a k ∈ Metric.ball (b.center k) b.radius := by
    dsimp [a]
    split_ifs with hi hj
    · exact hi.symm ▸ hu
    · exact hj.symm ▸ hv
    · exact Metric.mem_ball_self b.positive
  simpa only [a, if_pos rfl, if_neg hij.symm, if_true] using (b.separates a hmem).ne hij
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25.determinant_cover {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {k : ℕ} {c : p14 F} (b : p25 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (b.center i) b.radius)
    (hs : a 0 + a 1 + a 2 = 0) : ∃ j : ∀ i, b.labels i,
      p31 (b.point 0 (j 0) (a 0)) (b.point 1 (j 1) (a 1)) (b.point 2 (j 2) (a 2)) = 0 := by
  let x (i : Fin 3) := c.coord i (a i)
  have hF := (c.equation _ (b.chart 0 (ha 0)) _ (b.chart 1 (ha 1)) _
    (b.chart 2 (ha 2))).mpr hs
  have hP : eval3 p.projection (x 0) (x 1) (x 2) = 0 :=
    (p196 hk hfactor (b.cofactor a ha)).mpr hF
  obtain ⟨y₀, y₁, y₂, h₀, h₁, h₂, hdet⟩ := (p.exactProjection _ _ _).mp hP
  let y : Fin 3 → ℂ := ![y₀, y₁, y₂]
  have hy (i : Fin 3) : eval ![x i, y i] (p.curves i) = 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  choose j hj using fun i => (b.roots i _ (ha i) _).mp (hy i)
  refine ⟨j, ?_⟩
  change (x 1 - x 0) * (b.ordinate 2 (j 2) (a 2) - b.ordinate 0 (j 0) (a 0)) -
    (b.ordinate 1 (j 1) (a 1) - b.ordinate 0 (j 0) (a 0)) * (x 2 - x 0) = 0
  rw [hj 0, hj 1, hj 2]
  exact hdet
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25.sum_of_determinant {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {k : ℕ} {c : p14 F} (b : p25 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q) (j : ∀ i, b.labels i)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (b.center i) b.radius)
    (hdet : p31 (b.point 0 (j 0) (a 0)) (b.point 1 (j 1) (a 1))
      (b.point 2 (j 2) (a 2)) = 0) : a 0 + a 1 + a 2 = 0 := by
  have hP := (p.exactProjection (c.coord 0 (a 0)) (c.coord 1 (a 1)) (c.coord 2 (a 2))).mpr
    ⟨_, _, _, b.point_on_curve 0 (j 0) (ha 0), b.point_on_curve 1 (j 1) (ha 1),
      b.point_on_curve 2 (j 2) (ha 2), hdet⟩
  have hF := (p196 hk hfactor (b.cofactor a ha)).mp hP
  exact (c.equation _ (b.chart 0 (ha 0)) _ (b.chart 1 (ha 1)) _ (b.chart 2 (ha 2))).mp hF
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem patch_box {t : Fin 3 → ℂ} {r : ℝ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {z : ℂ × ℂ} (hz : z ∈ U) (hb : ∀ i, p18 z i ∈ Metric.ball (t i) r) :
    ∃ s > 0, ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (p18 z i) s) →
      (∀ i, a i ∈ Metric.ball (t i) r) ∧ (a 0, a 1) ∈ U := by
  have he₁ : ∀ᶠ a : Fin 3 → ℂ in 𝓝 (p18 z), ∀ i, a i ∈ Metric.ball (t i) r :=
    Filter.eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds (hb i)))
  have hp : Continuous (fun a : Fin 3 → ℂ => (a 0, a 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have he₂ : ∀ᶠ a : Fin 3 → ℂ in 𝓝 (p18 z), (a 0, a 1) ∈ U :=
    hp.continuousAt.eventually_mem (hU.mem_nhds (show (z.1, z.2) ∈ U from hz))
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff_ball.mp (he₁.and he₂)
  exact ⟨s, hs, fun a ha => he a ((dist_pi_lt_iff hs).mpr ha)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p262 {a u : ℂ} {s : ℝ} (h : u ∈ Metric.ball 0 s) :
    a + u ∈ Metric.ball a s := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  simpa only [Metric.mem_ball, dist_zero_right] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p490 {d n : ℕ} {p : p12 d n}
    {F Q : Tripoly} {k : ℕ} {c : p14 F} (b : p25 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q)
    (j : ∀ i, b.labels i) {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hpatch : ∀ z ∈ U, (∀ i, p18 z i ∈ Metric.ball (b.center i) b.radius) ∧
      p31 (b.point 0 (j 0) z.1) (b.point 1 (j 1) z.2)
        (b.point 2 (j 2) (-(z.1 + z.2))) = 0) (m : ℕ) :
    ∃ q : (Fin 3 × ℤ) → (Fin 2 → ℂ), p49 q (p11 m) ∧
      Set.InjOn (fun a => q a 0) (p11 m) ∧
      ∀ a ∈ p11 m, eval (q a) (p.curves a.1) = 0 := by
  obtain ⟨z, hz⟩ := hne
  let t := p18 z
  obtain ⟨s, hs, hsmall⟩ := patch_box hU hz (hpatch z hz).1
  let P (i : Fin 3) (u : ℂ) := b.point i (j i) (t i + u)
  have hmem (i : Fin 3) {u : ℂ} (hu : u ∈ Metric.ball 0 s) :
      t i + u ∈ Metric.ball (b.center i) b.radius := by
    let a := Function.update t i (t i + u)
    have ha (k : Fin 3) : a k ∈ Metric.ball (t k) s := by
      by_cases h : k = i
      · subst k
        simpa only [a, Function.update_self] using p262 (a := t i) hu
      · simpa only [a, Function.update_of_ne h] using Metric.mem_ball_self (x := t k) hs
    simpa only [a, Function.update_self] using (hsmall a ha).1 i
  refine p489 p.curves hs P ?_ (fun i _ hu => b.point_on_curve i (j i) (hmem i hu)) ?_ m
  · intro a ha a' ha' he
    have h := hmem a.1 ha
    have h' := hmem a'.1 ha'
    have hi : a.1 = a'.1 := by
      by_contra hn
      exact b.distinct_abscissae hn h h' he
    refine Prod.ext hi ?_
    change c.coord a.1 (t a.1 + a.2) = c.coord a'.1 (t a'.1 + a'.2) at he
    have hh : c.coord a.1 (t a.1 + a.2) = c.coord a.1 (t a.1 + a'.2) := by
      simpa only [hi] using he
    have h'' : t a.1 + a'.2 ∈ Metric.ball (b.center a.1) b.radius := by
      simpa only [hi] using h'
    exact add_left_cancel (c.injective a.1 (b.chart _ h) (b.chart _ h'') hh)
  · intro u hu v hv w hw
    let a : Fin 3 → ℂ := fun i => t i + ![u, v, w] i
    have ha (i : Fin 3) : a i ∈ Metric.ball (t i) s := by
      apply p262
      fin_cases i
      · exact hu
      · exact hv
      · exact hw
    have hsum : a 0 + a 1 + a 2 = u + v + w := by
      change (t 0 + u) + (t 1 + v) + (t 2 + w) = u + v + w
      linear_combination p243 z
    obtain ⟨hbox, hpair⟩ := hsmall a ha
    constructor
    · intro hd
      exact hsum ▸ b.sum_of_determinant hk hfactor j a hbox hd
    · intro hadd
      have he : a 0 + a 1 + a 2 = 0 := hsum.trans hadd
      have h := (hpatch (a 0, a 1) hpair).2
      have hthird : -(a 0 + a 1) = a 2 := by linear_combination -he
      rw [hthird] at h
      exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : H3Campaign.p70 := by
  unfold H3Campaign.p70
  intro d n p F hF hdiv c m
  obtain ⟨k, hk, Q, hQ, hfactor⟩ := p477 hF.1 p.projection_ne hdiv
  obtain ⟨b⟩ := p385 p c hF hQ
  obtain ⟨j, U, hU, hne, hpatch⟩ := p355 b.positive b.sum_center b.point
    b.point_continuous (b.determinant_cover hk hfactor)
  exact p490 b hk hfactor j hU hne hpatch m
end
end H3Campaign.T04
namespace H3Campaign.T05
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p21 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℂ n P).map (eval a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p63 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) (t : ℂ) :
    (p21 P a).eval t = eval (Fin.cons t a) P :=
  (eval_eq_eval_mv_eval' a t P).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p150 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    (finSuccEquiv ℂ n P).coeff (P.degreeOf 0) ≠ 0 := by
  rw [← natDegree_finSuccEquiv, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr ((finSuccEquiv ℂ n).injective.ne (by simpa using hP))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p251 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ}
    (ha : eval a ((finSuccEquiv ℂ n P).coeff (P.degreeOf 0)) ≠ 0) :
    (p21 P a).natDegree = P.degreeOf 0 := by
  apply le_antisymm (Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv P))
  apply Polynomial.le_natDegree_of_ne_zero
  simpa only [p21, Polynomial.coeff_map] using ha
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pderiv_ne {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    pderiv i F ≠ 0 := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp
    (mem_vars_iff_degreeOf_ne_zero.mpr hi.ne')
  have hmi' := Finsupp.mem_support_iff.mp hmi
  intro he
  have h := congrArg (coeffLegacy (m - Finsupp.single i 1)) he
  rw [coeffLegacy, coeff_pderiv, Finsupp.sub_add_single_one_cancel hmi', coeffLegacy, MvPolynomial.coeff_zero] at h
  let m' : Fin 3 →₀ ℕ := m - Finsupp.single i 1
  have hfactor : (m' i : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m' i))
  exact (mul_ne_zero (mem_support_iff.mp hm) hfactor) h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p258 {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hF : 0 < F.totalDegree := hi.trans_le (degreeOf_le_totalDegree F i)
  apply (Nat.lt_of_le_pred hF)
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ F.support := by
    apply mem_support_iff.mpr
    intro h
    exact (mem_support_iff.mp hm) (by rw [coeff_pderiv, h, zero_mul])
  have h := le_totalDegree hm'
  change (m + Finsupp.single i 1).degree ≤ F.totalDegree at h
  rw [map_add, Finsupp.degree_single] at h
  change m.degree ≤ F.totalDegree - 1
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def xLeading (F : Tripoly) : PlanePoly :=
  (finSuccEquiv ℂ 2 F).coeff (F.degreeOf 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p157 (F : Tripoly) (i : Fin 3) : PlanePoly :=
  p27 F (pderiv i F) (F.degreeOf 0) ((pderiv i F).degreeOf 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p8 (F : Tripoly) : PlanePoly :=
  xLeading F * ∏ i : Fin 3, p157 F i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p114 (D : ℕ) : ℕ := (D + D) * D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def guardBound (D : ℕ) : ℕ := D + 3 * p114 D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p127 {F : Tripoly} (hF : p3 F) :
    p8 F ≠ 0 := by
  refine mul_ne_zero (p150 hF.1.ne_zero) (prod_ne_zero_iff.mpr ?_)
  intro i _
  exact p138 hF.1 (hF.2 0).ne'
    (pderiv_ne (hF.2 i)) (p258 (hF.2 i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p441 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) (i : Fin 3) :
    (p157 F i).totalDegree ≤ p114 D := by
  have hi : (pderiv i F).totalDegree ≤ D := (p258 (hF.2 i)).le.trans hD
  refine (p256 _ _ _ _).trans ?_
  exact Nat.mul_le_mul
    (Nat.add_le_add ((degreeOf_le_totalDegree F 0).trans hD)
      ((degreeOf_le_totalDegree (pderiv i F) 0).trans hi)) (max_le hD hi)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p126 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) :
    (p8 F).totalDegree ≤ guardBound D := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((p43 F _).trans hD) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa [guardBound] using (Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => p441 hF hD i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p142 {F : Tripoly} {y z : ℂ}
    (hg : eval2 (p8 F) (y, z) ≠ 0) :
    eval ![y, z] (xLeading F) ≠ 0 := by
  intro h
  exact hg (by simp [eval2, p8, h])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p128 {F : Tripoly} (hF : p3 F) {x y z : ℂ}
    (hg : eval2 (p8 F) (y, z) ≠ 0) (hx : eval3 F x y z = 0) :
    p5 F x y z := by
  refine ⟨hx, fun i hi => hg ?_⟩
  have hz : eval ![y, z] (p157 F i) = 0 :=
    (p140 le_rfl le_rfl (hF.2 0).ne' ![y, z]
      (p142 hg)).mpr ⟨x, hx, hi⟩
  unfold eval2 p8
  rw [map_mul, map_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liftPair (f : Fin 2 → Fin 4) (F : Tripoly) : Polynomial FourPoly :=
  (finSuccEquiv ℂ 2 F).map (rename f).toRingHom
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p19 (F : Tripoly) : FourPoly :=
  (liftPair ![0, 2] F).resultant (liftPair ![1, 3] F) (F.degreeOf 0) (F.degreeOf 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p306 {F : Tripoly} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (p19 F).totalDegree ≤ p114 D := by
  have hc (f : Fin 2 → Fin 4) (i : ℕ) : ((liftPair f F).coeff i).totalDegree ≤ D := by
    rw [liftPair, Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans ((p43 F i).trans hD)
  refine (p117 _ _ _ _ D (hc _) (hc _)).trans ?_
  exact Nat.mul_le_mul_right D (Nat.add_le_add
    ((degreeOf_le_totalDegree F 0).trans hD) ((degreeOf_le_totalDegree F 0).trans hD))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p152 (F : Tripoly) (f : Fin 2 → Fin 4) (p : Fin 4 → ℂ) :
    (liftPair f F).map (eval p) = p21 F (p ∘ f) := by
  simp only [liftPair, p21, Polynomial.map_map]
  congr 1
  exact RingHom.ext (fun q => eval_rename _ _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p125 {F : Tripoly} (hF : p3 F) (b c : ℂ × ℂ)
    (h₁ : eval2 (p8 F) (b.1, c.1) ≠ 0)
    (h₂ : eval2 (p8 F) (b.2, c.2) ≠ 0) :
    eval4 (p19 F) b c = 0 ↔
      ∃ x, p5 F x b.1 c.1 ∧ p5 F x b.2 c.2 := by
  let p : Fin 4 → ℂ := ![b.1, b.2, c.1, c.2]
  have hp₁ : p ∘ ![0, 2] = ![b.1, c.1] := by funext i; fin_cases i <;> rfl
  have hp₂ : p ∘ ![1, 3] = ![b.2, c.2] := by funext i; fin_cases i <;> rfl
  have hm : ((liftPair ![0, 2] F).map (eval p)).natDegree = F.degreeOf 0 := by
    rw [p152, hp₁]
    exact p251 (p142 h₁)
  have hn : (liftPair ![1, 3] F).natDegree ≤ F.degreeOf 0 :=
    Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv F)
  have he := p108 (eval p) hm (hF.2 0).ne' hn
  rw [p152, p152, hp₁, hp₂] at he
  simp only [p63] at he
  change eval4 (p19 F) b c = 0 ↔
    ∃ x, p5 F x b.1 c.1 ∧ p5 F x b.2 c.2
  change eval4 (p19 F) b c = 0 ↔
    (∃ x, eval3 F x b.1 c.1 = 0 ∧ eval3 F x b.2 c.2 = 0) at he
  exact he.trans ⟨fun ⟨x, hx, hy⟩ => ⟨x, p128 hF h₁ hx,
    p128 hF h₂ hy⟩, fun ⟨x, hx, hy⟩ => ⟨x, hx.1, hy.1⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p64 {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ t, P.eval t ≠ 0 := by
  by_contra! h
  exact hP (Polynomial.funext (fun t => by simpa using h t))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p97 (D : ℕ) : ℕ := D * (2 * D ^ 3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p191 {P : Tripoly} {D : ℕ} (hP : Irreducible P)
    (hpos : 0 < P.degreeOf 0) (hD : P.totalDegree ≤ D)
    (S : Finset (Fin 2 → ℂ)) (hS : ∀ a ∈ S, p21 P a = 0) :
    S.card ≤ p97 D := by
  let Q := finSuccEquiv ℂ 2 P
  let family := Q.support.image Q.coeff
  have hQ : Irreducible Q := hP.map (finSuccEquiv ℂ 2).toMulEquiv
  have hprim : Q.IsPrimitive := hQ.isPrimitive (by simpa [Q, natDegree_finSuccEquiv] using hpos.ne')
  have hcoeff (a : Fin 2 → ℂ) (ha : a ∈ S) (i : ℕ) : eval a (Q.coeff i) = 0 := by
    simpa only [p21, Polynomial.coeff_map, Polynomial.coeff_zero, Q] using
      congrArg (fun p : Polynomial ℂ => p.coeff i) (hS a ha)
  have hbound := p122 (xLeading P) D
    (p150 hP.ne_zero) ((p43 P _).trans hD)
    family ?_ S (fun a ha => hcoeff a ha _) ?_ ?_
  · exact hbound.trans (Nat.mul_le_mul_right _ ((p43 P _).trans hD))
  · intro g hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact (p43 P _).trans hD
  · intro g hg a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact hcoeff a ha i
  · intro q hq _ hall
    exfalso
    apply hq.not_isUnit
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim q
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ∈ Q.support
    · exact hall _ (mem_image_of_mem Q.coeff hi)
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact dvd_zero q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p209 {P : Tripoly} {D : ℕ} (hP : Irreducible P)
    (hpos : 0 < P.degreeOf 0) (hD : P.totalDegree ≤ D) (i : Fin 2) :
    ∃ E : Finset ℂ, E.card ≤ p97 D ∧
      ∀ a : Fin 2 → ℂ, a i ∉ E → ∃ t, eval (Fin.cons t a) P ≠ 0 := by
  let W : Set (Fin 2 → ℂ) := {a | p21 P a = 0}
  have hW : W.Finite := by
    by_contra! hinf
    obtain ⟨U, hU, hc⟩ := hinf.exists_subset_card_eq (p97 D + 1)
    have hh := p191 hP hpos hD U (fun a ha => hU ha)
    omega
  refine ⟨hW.toFinset.image (fun a => a i), card_image_le.trans
    (p191 hP hpos hD _ (fun a ha => hW.mem_toFinset.mp ha)), ?_⟩
  intro a ha
  have hnonzero : p21 P a ≠ 0 := fun hz =>
    ha (mem_image_of_mem _ (hW.mem_toFinset.mpr hz))
  obtain ⟨t, ht⟩ := p64 hnonzero
  exact ⟨t, by simpa only [p63] using ht⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p318 (P : MvPolynomial (Fin 1) ℂ) :
    (p21 P Fin.elim0).natDegree ≤ P.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv P).le.trans
    (degreeOf_le_totalDegree P 0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p203 (P : MvPolynomial (Fin 1) ℂ) (t : ℂ) :
    (p21 P Fin.elim0).eval t = eval ![t] P :=
  p63 P Fin.elim0 t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p213 {G : PlanePoly} (hG : G ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ G.totalDegree ∧
      ∀ z ∉ E, ∃ y, eval2 G (y, z) ≠ 0 := by
  let Q := (finSuccEquiv ℂ 1 G).coeff (G.degreeOf 0)
  let R := p21 Q Fin.elim0
  have hR : R ≠ 0 := by
    intro hz
    apply p150 hG
    apply MvPolynomial.funext
    intro a
    have ha : ![a 0] = a := by funext i; fin_cases i; rfl
    have he := p203 Q (a 0)
    rw [ha, show p21 Q Fin.elim0 = 0 from hz, Polynomial.eval_zero] at he
    simpa only [map_zero] using he.symm
  refine ⟨R.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' R).trans ((p318 Q).trans
      (p43 G _))), ?_⟩
  intro z hz
  have hQz : eval ![z] Q ≠ 0 := by
    intro he
    apply hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr
      ((p203 Q z).trans he))
  have hnonzero : p21 G ![z] ≠ 0 := by
    intro hzero
    have h := congrArg (fun p : Polynomial ℂ => p.coeff (G.degreeOf 0)) hzero
    exact hQz (by simpa only [p21, Polynomial.coeff_map, Polynomial.coeff_zero] using h)
  obtain ⟨y, hy⟩ := p64 hnonzero
  refine ⟨y, ?_⟩
  rw [eval2, ← show Fin.cons y ![z] = ![y, z] by funext i; fin_cases i <;> rfl,
    ← p63]
  exact hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p55 (D : ℕ) : ℕ := p97 D + guardBound D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p360 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) :
    ∃ B : Finset ℂ, B.card ≤ p55 D ∧ ∀ y ∉ B,
      (∃ z, eval2 (p8 F) (y, z) ≠ 0) ∧ ∀ x, ∃ z, eval3 F x y z ≠ 0 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let P := renameEquiv ℂ σ F
  let G := renameEquiv ℂ τ (p8 F)
  have hP : Irreducible P := hF.1.map (renameEquiv ℂ σ).toMulEquiv
  have hd : 0 < P.degreeOf 0 := by
    have he := degreeOf_rename_of_injective (p := F) σ.injective 2
    rw [show σ 2 = 0 from rfl] at he
    exact he.symm ▸ hF.2 2
  obtain ⟨E, hE, hgood⟩ := p209 hP hd
    ((totalDegree_renameEquiv σ F).le.trans hD) 0
  have hG : G ≠ 0 := (renameEquiv ℂ τ).injective.ne (by simpa using p127 hF)
  obtain ⟨U, hU, hguard⟩ := p213 hG
  refine ⟨E ∪ U, (card_union_le _ _).trans (Nat.add_le_add hE
    (hU.trans ((totalDegree_renameEquiv τ (p8 F)).le.trans (p126 hF hD)))),
    ?_⟩
  intro y hy
  have hEy : y ∉ E := fun h => hy (mem_union_left _ h)
  have hUy : y ∉ U := fun h => hy (mem_union_right _ h)
  constructor
  · obtain ⟨z, hz⟩ := hguard y hUy
    refine ⟨z, ?_⟩
    change eval ![z, y] (rename τ (p8 F)) ≠ 0 at hz
    rwa [eval_rename, show ![z, y] ∘ τ = ![y, z] by funext i; fin_cases i <;> rfl] at hz
  · intro x
    obtain ⟨z, hz⟩ := hgood ![y, x] hEy
    refine ⟨z, ?_⟩
    change eval ![z, y, x] (rename σ F) ≠ 0 at hz
    rwa [eval_rename, show ![z, y, x] ∘ σ = ![x, y, z] by funext i; fin_cases i <;> rfl] at hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p361 {F : Tripoly} {D : ℕ} (hF : p3 F)
    (hD : F.totalDegree ≤ D) :
    ∃ B : Finset ℂ, B.card ≤ p55 D ∧ ∀ z ∉ B,
      (∃ y, eval2 (p8 F) (y, z) ≠ 0) ∧ ∀ x, ∃ y, eval3 F x y z ≠ 0 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let P := renameEquiv ℂ σ F
  have hP : Irreducible P := hF.1.map (renameEquiv ℂ σ).toMulEquiv
  have hd : 0 < P.degreeOf 0 := by
    have he := degreeOf_rename_of_injective (p := F) σ.injective 1
    rw [show σ 1 = 0 from rfl] at he
    exact he.symm ▸ hF.2 1
  obtain ⟨E, hE, hgood⟩ := p209 hP hd
    ((totalDegree_renameEquiv σ F).le.trans hD) 1
  obtain ⟨U, hU, hguard⟩ := p213 (p127 hF)
  refine ⟨E ∪ U, (card_union_le _ _).trans (Nat.add_le_add hE
    (hU.trans (p126 hF hD))), ?_⟩
  intro z hz
  refine ⟨hguard z (fun h => hz (mem_union_right _ h)), fun x => ?_⟩
  have hEz : z ∉ E := fun h => hz (mem_union_left _ h)
  obtain ⟨y, hy⟩ := hgood ![x, z] hEz
  refine ⟨y, ?_⟩
  change eval ![y, x, z] (rename σ F) ≠ 0 at hy
  rwa [eval_rename, show ![y, x, z] ∘ σ = ![x, y, z] by funext i; fin_cases i <;> rfl] at hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p261 {σ τ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → MvPolynomial τ ℂ) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v P).totalDegree ≤ P.totalDegree := by
  nth_rewrite 1 [P.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le_iff.mpr
  intro m hm
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  change (∏ i ∈ m.support, v i ^ m i).totalDegree ≤ P.totalDegree
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (le_totalDegree hm)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p158 (b : ℂ × ℂ) : Fin 4 → PlanePoly :=
  ![C b.1, C b.2, X 0, X 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p137 (c : ℂ × ℂ) : Fin 4 → PlanePoly :=
  ![X 0, X 1, C c.1, C c.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p84 (F : Tripoly) (b : ℂ × ℂ) : PlanePoly :=
  aeval (p158 b) (p19 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dualSlice (F : Tripoly) (c : ℂ × ℂ) : PlanePoly :=
  aeval (p137 c) (p19 F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p204 {σ τ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → MvPolynomial τ ℂ) (a : τ → ℂ) :
    eval a (aeval v P) = eval (fun i => eval a (v i)) P := by
  exact MvPolynomial.comp_aeval_apply (aeval a : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (f := v) P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p249 (F : Tripoly) (b c : ℂ × ℂ) :
    eval2 (p84 F b) c = eval4 (p19 F) b c := by
  rw [eval2, eval4, p84, p204]
  apply congrArg (fun a => eval a (p19 F))
  funext i
  fin_cases i <;> simp [p158]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p195 (F : Tripoly) (b c : ℂ × ℂ) :
    eval2 (dualSlice F c) b = eval4 (p19 F) b c := by
  rw [eval2, eval4, dualSlice, p204]
  apply congrArg (fun a => eval a (p19 F))
  funext i
  fin_cases i <;> simp [p137]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p447 (F : Tripoly) (b : ℂ × ℂ) :
    (p84 F b).totalDegree ≤ (p19 F).totalDegree :=
  p261 _ _ (by intro i; fin_cases i <;> simp [p158])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p321 (F : Tripoly) (c : ℂ × ℂ) :
    (dualSlice F c).totalDegree ≤ (p19 F).totalDegree :=
  p261 _ _ (by intro i; fin_cases i <;> simp [p137])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p207 {P G : Polynomial ℂ} (Q : ℂ → Polynomial ℂ)
    (hP : P ≠ 0) (hG : G ≠ 0) (hQ : ∀ x, Q x ≠ 0) :
    ∃ t, G.eval t ≠ 0 ∧ ∀ x, P.eval x = 0 → (Q x).eval t ≠ 0 := by
  let S := P.roots.toFinset
  have hprod : ∏ x ∈ S, Q x ≠ 0 := prod_ne_zero_iff.mpr (fun x _ => hQ x)
  obtain ⟨t, ht⟩ := p64 (mul_ne_zero hG hprod)
  change (G * ∏ x ∈ S, Q x).eval t ≠ 0 at ht
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  refine ⟨t, ht.1, fun x hx hqx => ht.2 ?_⟩
  have hxS : x ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hx)
  change Polynomial.evalRingHom t (∏ x ∈ S, Q x) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hxS hqx
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p101 {σ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → Polynomial ℂ) (t : ℂ) :
    (aeval v P).eval t = eval (fun i => (v i).eval t) P := by
  simpa only [Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] using
    (comp_aeval_apply (Polynomial.aeval t) (f := v) P)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p263 {F : Tripoly} (hF : p3 F) {y z : ℂ}
    (hg : eval2 (p8 F) (y, z) ≠ 0) :
    p21 F ![y, z] ≠ 0 := by
  intro h
  have he := p251 (p142 hg)
  rw [h, Polynomial.natDegree_zero] at he
  exact (hF.2 0).ne' he.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p448 {F : Tripoly} (hF : p3 F) (b : ℂ × ℂ)
    (h₁ : ∃ z, eval2 (p8 F) (b.1, z) ≠ 0)
    (h₂ : ∃ z, eval2 (p8 F) (b.2, z) ≠ 0)
    (hfree : ∀ x, ∃ z, eval3 F x b.2 z ≠ 0) :
    p84 F b ≠ 0 := by
  let G : Polynomial ℂ := aeval ![Polynomial.C b.2, Polynomial.X] (p8 F)
  let Q (x : ℂ) : Polynomial ℂ := aeval ![Polynomial.C x, Polynomial.C b.2, Polynomial.X] F
  have hG (t : ℂ) : G.eval t = eval2 (p8 F) (b.2, t) := by
    dsimp only [G]
    rw [p101, eval2]
    apply congrArg (fun a => eval a (p8 F))
    funext i
    fin_cases i <;> simp
  have hQ (x t : ℂ) : (Q x).eval t = eval3 F x b.2 t := by
    dsimp only [Q]
    rw [p101, eval3]
    apply congrArg (fun a => eval a (F))
    funext i
    fin_cases i <;> simp
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have hG₀ : G ≠ 0 := fun h => ht (by simpa [h] using (hG t).symm)
  have hQ₀ (x : ℂ) : Q x ≠ 0 := by
    obtain ⟨u, hu⟩ := hfree x
    exact fun h => hu (by simpa [h] using (hQ x u).symm)
  obtain ⟨u, hu, havoid⟩ := p207 Q (p263 hF hz) hG₀ hQ₀
  intro hs
  have he : eval4 (p19 F) b (z, u) = 0 := by
    rw [← p249, hs, eval2, map_zero]
  obtain ⟨x, hx, hx'⟩ := (p125 hF b (z, u) hz ((hG u) ▸ hu)).mp he
  exact havoid x ((p63 F _ x).trans hx.1) ((hQ x u).trans hx'.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p322 {F : Tripoly} (hF : p3 F) (c : ℂ × ℂ)
    (h₁ : ∃ y, eval2 (p8 F) (y, c.1) ≠ 0)
    (h₂ : ∃ y, eval2 (p8 F) (y, c.2) ≠ 0)
    (hfree : ∀ x, ∃ y, eval3 F x y c.2 ≠ 0) :
    dualSlice F c ≠ 0 := by
  let G : Polynomial ℂ := aeval ![Polynomial.X, Polynomial.C c.2] (p8 F)
  let Q (x : ℂ) : Polynomial ℂ := aeval ![Polynomial.C x, Polynomial.X, Polynomial.C c.2] F
  have hG (t : ℂ) : G.eval t = eval2 (p8 F) (t, c.2) := by
    dsimp only [G]
    rw [p101, eval2]
    apply congrArg (fun a => eval a (p8 F))
    funext i
    fin_cases i <;> simp
  have hQ (x t : ℂ) : (Q x).eval t = eval3 F x t c.2 := by
    dsimp only [Q]
    rw [p101, eval3]
    apply congrArg (fun a => eval a (F))
    funext i
    fin_cases i <;> simp
  obtain ⟨y, hy⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have hG₀ : G ≠ 0 := fun h => ht (by simpa [h] using (hG t).symm)
  have hQ₀ (x : ℂ) : Q x ≠ 0 := by
    obtain ⟨u, hu⟩ := hfree x
    exact fun h => hu (by simpa [h] using (hQ x u).symm)
  obtain ⟨u, hu, havoid⟩ := p207 Q (p263 hF hy) hG₀ hQ₀
  intro hs
  have he : eval4 (p19 F) (y, u) c = 0 := by
    rw [← p195, hs, eval2, map_zero]
  obtain ⟨x, hx, hx'⟩ := (p125 hF (y, u) c hy ((hG u) ▸ hu)).mp he
  exact havoid x ((p63 F _ x).trans hx.1) ((hQ x u).trans hx'.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p98 (D : ℕ) : ℕ :=
  p55 D + p55 D + (guardBound D + guardBound D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairKey (t : Triple) : ℂ × ℂ :=
  (t.2.1, t.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p287 {T U : Finset Triple} {d : ℕ}
    (hUT : U ⊆ T) (hfib : p22 T d) (p : ℂ × ℂ) :
    (U.filter fun t => pairKey t = p).card ≤ d := by
  by_cases h : ∃ t ∈ U, pairKey t = p
  · obtain ⟨t, _, ht⟩ := h
    refine (card_le_card ?_).trans (hfib.2.2 t.2.1 t.2.2)
    intro s hs
    obtain ⟨hsU, hsp⟩ := mem_filter.mp hs
    have e := hsp.trans ht.symm
    exact mem_filter.mpr ⟨hUT hsU, Complex.ofReal_injective (congrArg Prod.fst e),
      Complex.ofReal_injective (congrArg Prod.snd e)⟩
  · have he : (U.filter fun t => pairKey t = p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
    simp [he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p394 {F : Tripoly} {K D : ℕ} (w : p6 F K)
    (hY : w.badY.card ≤ p55 D) (hZ : w.badZ.card ≤ p55 D)
    (hG : w.guard.totalDegree ≤ guardBound D) (hK : p98 D ≤ K)
    (d n : ℕ) (A B C : Finset ℝ) (T : Finset Triple)
    (hB : B.card ≤ n) (hC : C.card ≤ n) (hprod : T ⊆ A ×ˢ (B ×ˢ C))
    (hfib : p22 T d) (hF : ∀ t ∈ T, p44 F t) :
    ∃ S ⊆ T, T.card ≤ K * d * n + S.card ∧ Admissible w S := by
  let good (t : Triple) : Prop := (t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
    eval2 w.guard (pairKey t) ≠ 0
  let S := T.filter good
  let U := T.filter fun t => ¬ good t
  let Bc := B.image ((↑) : ℝ → ℂ)
  let Cc := C.image ((↑) : ℝ → ℂ)
  let Z := (Bc ×ˢ Cc).filter fun p => eval2 w.guard p = 0
  let V := ((w.badY ×ˢ Cc) ∪ (Bc ×ˢ w.badZ)) ∪ Z
  have hBc : Bc.card ≤ n := card_image_le.trans hB
  have hCc : Cc.card ≤ n := card_image_le.trans hC
  have hZc : Z.card ≤ (guardBound D + guardBound D) * n := by
    refine (H3Polynomial.p167 w.guard_ne Bc Cc).trans ?_
    calc
      _ ≤ guardBound D * (n + n) :=
        Nat.mul_le_mul hG (Nat.add_le_add hBc hCc)
      _ = _ := by ring
  have hV : V.card ≤ p98 D * n := by
    refine (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans ?_
    rw [card_product, card_product, p98, Nat.add_mul, Nat.add_mul (p55 D)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hY hCc) (by
      rw [Nat.mul_comm Bc.card]
      exact Nat.mul_le_mul hZ hBc)) hZc
  have hmap (t : Triple) (ht : t ∈ U) : pairKey t ∈ V := by
    obtain ⟨htT, hbad⟩ := mem_filter.mp ht
    obtain ⟨hy, hz⟩ := mem_product.mp (mem_product.mp (hprod htT)).2
    have hyc : (t.2.1 : ℂ) ∈ Bc := mem_image_of_mem _ hy
    have hzc : (t.2.2 : ℂ) ∈ Cc := mem_image_of_mem _ hz
    change ¬ ((t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
      eval2 w.guard (pairKey t) ≠ 0) at hbad
    by_cases hybad : (t.2.1 : ℂ) ∈ w.badY
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hybad, hzc⟩))
    by_cases hzbad : (t.2.2 : ℂ) ∈ w.badZ
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hyc, hzbad⟩))
    have hguard : eval2 w.guard (pairKey t) = 0 := by
      by_contra hn
      exact hbad ⟨hybad, hzbad, hn⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hyc, hzc⟩, hguard⟩)
  have hU : U.card ≤ K * d * n := by
    refine (card_le_mul_card_image_of_maps_to hmap d (fun p _ =>
      p287 (filter_subset _ _) hfib p)).trans ?_
    calc
      _ ≤ d * (K * n) := Nat.mul_le_mul_left _ (hV.trans (Nat.mul_le_mul_right _ hK))
      _ = _ := by ring
  refine ⟨S, filter_subset _ _, ?_, fun t ht => ?_⟩
  · have hc : S.card + U.card = T.card := card_filter_add_card_filter_not good
    omega
  · obtain ⟨htT, htgood⟩ := mem_filter.mp ht
    exact ⟨hF t htT, htgood⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : p87 := by
  unfold p87
  intro D
  let K := p114 D + p98 D
  refine ⟨K, fun F hF hD => ?_⟩
  obtain ⟨badY, hY, goodY⟩ := p360 hF hD
  obtain ⟨badZ, hZ, goodZ⟩ := p361 hF hD
  have hdeg : (p19 F).totalDegree ≤ K :=
    (p306 hD).trans (Nat.le_add_right _ _)
  let w : p6 F K := {
    equation := p19 F
    degree := hdeg
    guard := p8 F
    guard_ne := p127 hF
    badY := badY
    badZ := badZ
    regular := fun _ _ _ => p128 hF
    exact := p125 hF
    goodY := goodY
    goodZ := goodZ
    primal := p84 F
    primal_eval := p249 F
    primal_degree := fun b => (p447 F b).trans hdeg
    primal_ne := fun b h₁ h₂ =>
      p448 hF b (goodY b.1 h₁).1 (goodY b.2 h₂).1 (goodY b.2 h₂).2
    dual := dualSlice F
    dual_eval := p195 F
    dual_degree := fun c => (p321 F c).trans hdeg
    dual_ne := fun c h₁ h₂ =>
      p322 hF c (goodZ c.1 h₁).1 (goodZ c.2 h₂).1 (goodZ c.2 h₂).2
  }
  exact ⟨w, fun d n A B C T _ =>
    p394 w hY hZ (p126 hF hD) (Nat.le_add_left _ _) d n A B C T⟩
end
end H3Campaign.T05
namespace H3Campaign.T06
open Set Filter MvPolynomial
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p112 {σ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ∞ω} (P : MvPolynomial σ ℂ) (v : σ → E → ℂ)
    (hv : ∀ i, ContDiff ℂ n (v i)) :
    ContDiff ℂ n (fun t => eval (fun i => v i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := a) : ContDiff ℂ n (fun _ : E => a))
  | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, eval_X, Pi.mul_def] using hP.mul (hv i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p248 {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    {v : σ → ℂ → ℂ} {v' : σ → ℂ} {t : ℂ}
    (hv : ∀ i, HasDerivAt (v i) (v' i) t) :
    HasDerivAt (fun s => eval (fun i => v i s) P)
      (∑ i, eval (fun j => v j t) (pderiv i P) * v' i) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const t a)
  | add P Q hP hQ =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib, Pi.add_def] using hP.add hQ
  | mul_X P i hP =>
    have h (j : σ) :
        eval (fun k => v k t) (pderiv j (P * X i)) * v' j =
          v i t * (eval (fun k => v k t) (pderiv j P) * v' j) +
            (if j = i then eval (fun k => v k t) P * v' i else 0) := by
      by_cases e : j = i
      · subst j
        simp
        ring
      · simp [e]
        ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa [Pi.mul_def, mul_comm, add_comm] using hP.mul (hv i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p214 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E × ℂ → ℂ} {u : E} {v b : ℂ}
    (hf : ContDiff ℂ 1 f) (hb : b ≠ 0)
    (hd : HasDerivAt (fun t => f (u, t)) b v) :
    ∃ (g : E → ℂ) (U : Set E), IsOpen U ∧ u ∈ U ∧ g u = v ∧
      ∀ p ∈ U, ContDiffAt ℂ 1 g p ∧ f (p, g p) = f (u, v) := by
  let u' : E × ℂ := (u, v)
  have hc : ContDiffAt ℂ 1 f u' := hf.contDiffAt
  have hcomp : fderiv ℂ f u' ∘L ContinuousLinearMap.inr ℂ E ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ b := by
    have hparam : HasFDerivAt (fun t : ℂ => (u, t)) (ContinuousLinearMap.inr ℂ E ℂ) v := by
      simpa [ContinuousLinearMap.inr] using
        (hasFDerivAt_const (𝕜 := ℂ) u v).prodMk (hasFDerivAt_id (𝕜 := ℂ) v)
    exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp v hparam).unique hd.hasFDerivAt
  have hi : (fderiv ℂ f u' ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [hcomp]
    refine ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 b hb), ?_⟩
    ext
    simp [mul_comm]
  let g := hc.implicitFunction one_ne_zero hi
  have hs : g u = v := hc.implicitFunction_apply_self one_ne_zero hi
  have he := hc.eventually_apply_implicitFunction one_ne_zero hi
  have hg := (hc.contDiffAt_implicitFunction one_ne_zero hi).eventually (by simp)
  obtain ⟨U, hU, hUopen, hu⟩ := mem_nhds_iff.mp (he.and hg)
  refine ⟨g, U, hUopen, hu, hs, fun p hp => ?_⟩
  exact ⟨(hU hp).2, (hU hp).1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p65 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℂ n P).map (eval a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p220 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) (t : ℂ) :
    (p65 P a).eval t = eval (Fin.cons t a) P :=
  (eval_eq_eval_mv_eval' a t P).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p39 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  (finSuccEquiv ℂ n P).leadingCoeff
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p219 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) : p39 P ≠ 0 := by
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro hz
  exact hP ((finSuccEquiv ℂ n).injective (hz.trans (map_zero _).symm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p221 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ} (h : eval a (p39 P) ≠ 0) :
    (p65 P a).natDegree = P.degreeOf 0 := by
  rw [p65, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h,
    natDegree_finSuccEquiv]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p442 {σ : Type*} {P : MvPolynomial σ ℂ} {i : σ}
    (h : 0 < P.degreeOf i) : pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ : ∃ m ∈ P.support, 0 < m i := by
    by_contra! hn
    exact h.not_ge (degreeOf_le_iff.mpr (by simpa using hn))
  have hle : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa using Nat.succ_le_of_lt hmi
    · simp [hji]
  let a := m - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
  have hn : coeffLegacy a (pderiv i P) ≠ 0 := by
    rw [coeffLegacy, coeff_pderiv, ha]
    exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (a i))
  exact fun hp => hn (by simp [hp, coeffLegacy])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p443 {σ : Type*} {P : MvPolynomial σ ℂ} {i : σ}
    (h : 0 < P.degreeOf i) : (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hpos := h.trans_le (degreeOf_le_totalDegree P i)
  rw [totalDegree_eq]
  apply lt_of_le_of_lt (Finset.sup_le (f := fun m => Multiset.card (Finsupp.toMultiset m)) ?_)
    (Nat.sub_lt hpos Nat.one_pos)
  intro m hm
  have hc : coeffLegacy (m + Finsupp.single i 1) P ≠ 0 := by
    intro hc
    exact (mem_support_iff.mp hm) (by simp [coeff_pderiv, hc])
  have hd : (Finsupp.toMultiset (m + Finsupp.single i 1)).card ≤ P.totalDegree :=
    (Finsupp.card_toMultiset _).trans_le (le_totalDegree (mem_support_iff.mpr hc))
  rw [Finsupp.toMultiset_add, Multiset.card_add,
    Finsupp.toMultiset_single] at hd
  simpa using (Nat.le_sub_of_add_le (by simpa using hd) :
    Multiset.card (Finsupp.toMultiset m) ≤ P.totalDegree - 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p149 {f : ℂ → ℂ} {x d : ℂ} {U : Set ℂ}
    (h : HasDerivAt f d x) (hd : d ≠ 0) (hU : U ∈ 𝓝 x) : (f '' U).Infinite := by
  intro hf
  have hn : ∀ᶠ t in 𝓝[≠] x, f t ∉ f '' U :=
    h.eventually_notMem hd _ (fun ha => Set.Infinite.of_accPt ha hf)
  have hu : ∀ᶠ t in 𝓝[≠] x, t ∈ U := nhdsWithin_le_nhds hU
  obtain ⟨t, ht, hn⟩ := (hu.and hn).exists
  exact hn ⟨t, ht, rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p75 (P : PlanePoly) : Continuous (eval2 P) := by
  apply (p112 (n := 1) P (fun i (p : ℂ × ℂ) => ![p.1, p.2] i) ?_).continuous
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p310 (F : Tripoly) :
    Continuous (fun p : ℂ × ℂ × ℂ => eval3 F p.1 p.2.1 p.2.2) := by
  apply (p112 (n := 1) F
    (fun i (p : ℂ × ℂ × ℂ) => ![p.1, p.2.1, p.2.2] i) ?_).continuous
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p227 (P : PlanePoly) {a b : ℂ → ℂ} {x da db : ℂ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) :
    HasDerivAt (fun t => eval2 P (a t, b t))
      (eval2 (pderiv 0 P) (a x, b x) * da + eval2 (pderiv 1 P) (a x, b x) * db) x := by
  have h (i : Fin 2) : HasDerivAt (fun t => ![a t, b t] i) (![da, db] i) x := by
    fin_cases i
    · exact ha
    · exact hb
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval2] using
    p248 P h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p107 (F : Tripoly) {a b c : ℂ → ℂ} {x da db dc : ℂ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x) :
    HasDerivAt (fun t => eval3 F (a t) (b t) (c t))
      (eval3 (pderiv 0 F) (a x) (b x) (c x) * da +
        eval3 (pderiv 1 F) (a x) (b x) (c x) * db +
        eval3 (pderiv 2 F) (a x) (b x) (c x) * dc) x := by
  have h (i : Fin 3) : HasDerivAt (fun t => ![a t, b t, c t] i) (![da, db, dc] i) x := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have htwo : ![da, db, dc] (2 : Fin 3) = dc := rfl
  simpa only [Fin.sum_univ_three, htwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, add_assoc, eval3] using p248 F h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p239 {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ V ×ˢ W ⊆ U := by
  obtain ⟨⟨x, y⟩, hp⟩ := hne
  obtain ⟨V, W, hVo, hx, hWo, hy, hsub⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hp)
  exact ⟨V, W, hVo, hWo, ⟨x, hx⟩, ⟨y, hy⟩, hsub⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p156 {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hn
  exact infinite_of_mem_nhds x (ho.mem_nhds hx)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p155 {P : PlanePoly} (hP : P ≠ 0) {U V : Set ℂ}
    (hU : U.Infinite) (hV : V.Infinite) :
    ∃ x ∈ U, ∃ y ∈ V, eval2 P (x, y) ≠ 0 := by
  classical
  by_contra! h
  apply hP
  let S : Fin 2 → Set ℂ := ![U, V]
  have hs (i : Fin 2) : (S i).Infinite := by
    fin_cases i
    · exact hU
    · exact hV
  apply MvPolynomial.funext_set S hs
  intro p hp
  have he : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, ← he]
  exact h (p 0) (hp 0 (mem_univ _)) (p 1) (hp 1 (mem_univ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p397 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ} (h : eval a (p39 P) ≠ 0) (hd : 0 < P.degreeOf 0) :
    ∃ x, eval (Fin.cons x a) P = 0 := by
  have hpos : 0 < (p65 P a).natDegree := (p221 h).symm ▸ hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p65 P a)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hpos).ne'
  exact ⟨x, (p220 P a x).symm.trans hx⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p384 {P : PlanePoly} (hP : NonAxis P) :
    ∃ a : ℂ × ℂ, eval2 P a = 0 ∧ ∀ i : Fin 2, eval2 (pderiv i P) a ≠ 0 := by
  let R (i : Fin 2) := H3ElekesSzabo.p27 P (pderiv i P)
    (P.degreeOf 0) ((pderiv i P).degreeOf 0)
  have hp (i : Fin 2) : 0 < P.degreeOf i := by
    fin_cases i
    · exact hP.2.1
    · exact hP.2.2
  have hR (i : Fin 2) : R i ≠ 0 :=
    H3ElekesSzabo.p138 hP.1 (hp 0).ne'
      (p442 (hp i)) (p443 (hp i))
  have hQ : p39 P * R 0 * R 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (p219 hP.1.ne_zero) (hR 0)) (hR 1)
  obtain ⟨a, ha⟩ : ∃ a : Fin 1 → ℂ, eval a (p39 P * R 0 * R 1) ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext (by simpa using h))
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ha
  obtain ⟨x, hx⟩ := p397 ha.1.1 (hp 0)
  have he : Fin.cons x a = ![x, a 0] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨(x, a 0), by simpa [eval2, he] using hx, fun i hi => ?_⟩
  have hlead : eval a ((finSuccEquiv ℂ 1 P).coeff (P.degreeOf 0)) ≠ 0 := by
    simpa [p39, Polynomial.leadingCoeff, natDegree_finSuccEquiv] using ha.1.1
  have hz : eval a (R i) = 0 :=
    (H3ElekesSzabo.p140 le_rfl le_rfl (hp 0).ne' a hlead).mpr
      ⟨x, hx, by simpa [eval2, he] using hi⟩
  fin_cases i
  · exact ha.1.2 hz
  · exact ha.2 hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p215 {P : PlanePoly} (hP : NonAxis P) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, eval2 P (y, g y) = 0 ∧ ∃ d ≠ 0, HasDerivAt g d y := by
  obtain ⟨⟨a, b⟩, hroot, hregular⟩ := p384 hP
  have hd : HasDerivAt (fun t => eval2 P (a, t)) (eval2 (pderiv 1 P) (a, b)) b := by
    simpa using p227 P (hasDerivAt_const b a) (hasDerivAt_id b)
  obtain ⟨g, U, hU, ha, hg, hchart⟩ :=
    p214 ((p112 (n := 1) P
      (fun i (p : ℂ × ℂ) => ![p.1, p.2] i) (fun i => by
        fin_cases i
        · exact contDiff_fst
        · exact contDiff_snd))) (hregular 1) hd
  have hc : ContinuousAt (fun y => (y, g y)) a :=
    continuousAt_id.prodMk (hchart a ha).1.continuousAt
  have hn (i : Fin 2) : ∀ᶠ y in 𝓝 a, eval2 (pderiv i P) (y, g y) ≠ 0 :=
    ((p75 (pderiv i P)).continuousAt.comp hc).eventually_ne
      (by simpa [hg] using hregular i)
  have hu : ∀ᶠ y in 𝓝 a, y ∈ U := hU.mem_nhds ha
  obtain ⟨V, hsub, hV, haV⟩ := mem_nhds_iff.mp (hu.and ((hn 0).and (hn 1)))
  refine ⟨V, g, hV, ⟨a, haV⟩, fun y hy => ?_⟩
  have hyU : y ∈ U := (hsub hy).1
  have hgy : HasDerivAt g (deriv g y) y :=
    ((hchart y hyU).1.differentiableAt one_ne_zero).hasDerivAt
  have hgzero (t : ℂ) (ht : t ∈ U) : eval2 P (t, g t) = 0 :=
    (hchart t ht).2.trans hroot
  have hderiv := p227 P (hasDerivAt_id y) hgy
  have heq : (fun t => eval2 P (t, g t)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hyU] with t ht
    exact hgzero t ht
  have he := hderiv.unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq heq)
  refine ⟨hgzero y hyU, deriv g y, ?_, hgy⟩
  intro hz
  exact (hsub hy).2.1 (by simpa [hz] using he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p470 (p : Polynomial ℂ) (hp : p ≠ 0)
    (hs : ∀ x, p.IsRoot x → p.derivative.eval x ≠ 0) :
    p.roots.toFinset.card = p.natDegree := by
  classical
  have hn : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [Polynomial.count_roots]
    by_contra! h
    obtain ⟨h₀, h₁⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mp h
    exact hs x h₀ h₁
  rw [Multiset.toFinset_card_of_nodup hn, IsAlgClosed.card_roots_eq_natDegree]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p378 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (P : E → Polynomial ℂ) {u : E} {n : ℕ}
    (hdegree : ∀ᶠ p in 𝓝 u, (P p).natDegree = n) (hn : 0 < n)
    (hf : ContDiff ℂ 1 (fun q : E × ℂ => (P q.1).eval q.2))
    (hs : ∀ x, (P u).IsRoot x → (P u).derivative.eval x ≠ 0) :
    ∃ (R : Finset ℂ) (g : R → E → ℂ) (U : Set E), IsOpen U ∧ u ∈ U ∧
      ∀ p ∈ U, (∀ i, ContDiffAt ℂ 1 (g i) p ∧ (P p).IsRoot (g i p)) ∧
        ∀ x, (P p).IsRoot x → ∃ i, g i p = x := by
  classical
  let R := (P u).roots.toFinset
  have hne {q : E} (hq : (P q).natDegree = n) : P q ≠ 0 := by
    intro hz
    exact hn.ne' (by simpa [hz] using hq.symm)
  have hcard : R.card = n :=
    (p470 _ (hne hdegree.self_of_nhds) hs).trans hdegree.self_of_nhds
  have hR (i : R) : (P u).IsRoot i :=
    Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp i.property)
  choose g V hVo hVu hgu hV using fun i : R =>
    p214 hf (hs i (hR i)) ((P u).hasDerivAt i)
  have hnear : ∀ᶠ p in 𝓝 u, ∀ i, ContDiffAt ℂ 1 (g i) p ∧ (P p).IsRoot (g i p) :=
    eventually_all.mpr fun i => by
      filter_upwards [(hVo i).mem_nhds (hVu i)] with p hp
      exact ⟨(hV i p hp).1, (hV i p hp).2.trans (hR i)⟩
  have hinj : ∀ᶠ p in 𝓝 u, Function.Injective (fun i : R => g i p) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    · have hcont (k : R) := (hV k u (hVu k)).1.continuousAt
      have hd : g i u ≠ g j u := by
        rw [hgu, hgu]
        exact fun h => e (Subtype.ext h)
      filter_upwards [((hcont i).ne_iff_eventually_ne (hcont j)).mp hd] with p hp he
      exact (hp he).elim
  obtain ⟨U, hsub, hUo, hUu⟩ := mem_nhds_iff.mp (hdegree.and (hnear.and hinj))
  refine ⟨R, g, U, hUo, hUu, fun p hp => ⟨(hsub hp).2.1, fun x hx => ?_⟩⟩
  let T := Finset.univ.image fun i : R => g i p
  have hcT : T.card = n := by
    rw [Finset.card_image_of_injective _ (hsub hp).2.2, Finset.card_univ,
      Fintype.card_coe, hcard]
  have hT : T ⊆ (P p).roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hne (hsub hp).1)).mpr ((hsub hp).2.1 i).2)
  have he : T = (P p).roots.toFinset := Finset.eq_of_subset_of_card_le hT (by
    simpa only [hcT, ← (hsub hp).1, IsAlgClosed.card_roots_eq_natDegree] using
      (Multiset.toFinset_card_le (P p).roots))
  have hm : x ∈ T := he.symm ▸ Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (hne (hsub hp).1)).mpr hx)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, hi⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def xSection (F : Tripoly) (p : ℂ × ℂ) : Polynomial ℂ :=
  p65 F ![p.1, p.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p86 (F : Tripoly) (p : ℂ × ℂ) (x : ℂ) :
    (xSection F p).eval x = eval3 F x p.1 p.2 := by
  rw [xSection, p220]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p491 (F : Tripoly) :
    ContDiff ℂ 1 (fun q : (ℂ × ℂ) × ℂ => (xSection F q.1).eval q.2) := by
  simp only [p86]
  apply p112 F
  intro i
  fin_cases i
  · exact contDiff_snd
  · exact contDiff_fst.comp contDiff_fst
  · exact contDiff_snd.comp contDiff_fst
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p492 (F : Tripoly) (p : ℂ × ℂ) (x : ℂ) :
    (xSection F p).derivative.eval x = eval3 (pderiv 0 F) x p.1 p.2 := by
  have h₁ : HasDerivAt (fun s => eval3 F s p.1 p.2) ((xSection F p).derivative.eval x) x :=
    by simpa only [p86] using (xSection F p).hasDerivAt x
  have h₂ : HasDerivAt (fun s => eval3 F s p.1 p.2) (eval3 (pderiv 0 F) x p.1 p.2) x :=
    by
      simpa using p107 F (hasDerivAt_id x) (hasDerivAt_const x p.1)
        (hasDerivAt_const x p.2)
  exact h₁.unique h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p364 {F : Tripoly} {K : ℕ} (w : p6 F K)
    (hF : F ≠ 0) {U V : Set ℂ} {ρ h : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hh : ∀ z ∈ V, ∃ d ≠ 0, HasDerivAt h d z) :
    ∃ p ∈ U ×ˢ V, eval2 (p39 F) p ≠ 0 ∧
      eval2 w.guard p ≠ 0 ∧ eval2 w.guard (ρ p.1, h p.2) ≠ 0 := by
  let G := p39 F * w.guard
  obtain ⟨y, hy, z, hz, hG⟩ := p155
    (mul_ne_zero (p219 hF) w.guard_ne) (p156 hU hUn) (p156 hV hVn)
  let S := (U ×ˢ V) ∩ {p | eval2 G p ≠ 0}
  have hSo : IsOpen S := (hU.prod hV).inter
    ((p75 G).isOpen_preimage _ isOpen_compl_singleton)
  obtain ⟨A, B, hA, hB, hAn, hBn, hAB⟩ := p239 hSo ⟨(y, z), ⟨hy, hz⟩, hG⟩
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  have hab := hAB (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)
  obtain ⟨d, hd, had⟩ := hρ a hab.1.1
  obtain ⟨e, he, hbe⟩ := hh b hab.1.2
  obtain ⟨_, ⟨y', hy', rfl⟩, _, ⟨z', hz', rfl⟩, hg₂⟩ :=
    p155 w.guard_ne (p149 had hd (hA.mem_nhds ha))
      (p149 hbe he (hB.mem_nhds hb))
  have hp := hAB (show (y', z') ∈ A ×ˢ B from ⟨hy', hz'⟩)
  have hgood : eval2 (p39 F) (y', z') ≠ 0 ∧ eval2 w.guard (y', z') ≠ 0 := by
    have hne : eval2 G (y', z') ≠ 0 := hp.2
    simpa only [G, eval2, map_mul, mul_ne_zero_iff] using hne
  exact ⟨(y', z'), hp.1, hgood.1, hgood.2, hg₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p386 {X I : Type*} [TopologicalSpace X] [Fintype I]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (f : I → X → ℂ)
    (hc : ∀ i, ContinuousOn (f i) U) (hcover : ∀ p ∈ U, ∃ i, f i p = 0) :
    ∃ (i : I) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ p ∈ V, f i p = 0 := by
  classical
  let zeroSet (i : I) : Set U := {p | f i p = 0}
  have hclosed (i : I) : IsClosed (zeroSet i) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hc i)) continuous_const
  have hcov (p : U) (_ : p ∈ (univ : Set U)) :
      ∃ i ∈ (Finset.univ : Finset I), p ∈ zeroSet i := by
    obtain ⟨i, hi⟩ := hcover p p.property
    exact ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, _, W, hWo, hWn, hsub⟩ :=
    H3ElekesSzabo.p146 Finset.univ zeroSet
      (fun i _ => hclosed i) isOpen_univ ⟨⟨p, hp⟩, mem_univ _⟩ hcov
  refine ⟨i, Subtype.val '' W, hU.isOpenMap_subtype_val _ hWo, hWn.image _, ?_, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact q.property
  · rintro _ ⟨q, hq, rfl⟩
    exact (hsub hq).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p309 {F : Tripoly} {U : Set (ℂ × ℂ)}
    {g : ℂ × ℂ → ℂ} {ρ h : ℂ → ℂ} (hg : ContinuousOn g U)
    (hp : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) U) :
    ContinuousOn (fun q : ℂ × ℂ => eval3 F (g q) (ρ q.1) (h q.2)) U := by
  let combine (q : ℂ × ℂ) : ℂ × ℂ × ℂ := (g q, (ρ q.1, h q.2))
  change ContinuousOn ((fun p : ℂ × ℂ × ℂ => eval3 F p.1 p.2.1 p.2.2) ∘ combine) U
  exact (p310 F).comp_continuousOn (hg.prodMk hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p356 {F : Tripoly} {K : ℕ} (w : p6 F K)
    (hF : p3 F) {U V : Set ℂ} {ρ h : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hh : ∀ z ∈ V, ∃ d ≠ 0, HasDerivAt h d z)
    (hcollision : ∀ q ∈ U ×ˢ V, eval4 w.equation (q.1, ρ q.1) (q.2, h q.2) = 0) :
    ∃ (S : Set (ℂ × ℂ)) (g : ℂ × ℂ → ℂ), IsOpen S ∧ S.Nonempty ∧ S ⊆ U ×ˢ V ∧
      ∀ q ∈ S, ContDiffAt ℂ 1 g q ∧ p5 F (g q) q.1 q.2 ∧
        p5 F (g q) (ρ q.1) (h q.2) := by
  obtain ⟨p, hp, hleading, hguard, hguard'⟩ :=
    p364 w hF.1.ne_zero hU hV hUn hVn hρ hh
  have hdegree : ∀ᶠ q in 𝓝 p, (xSection F q).natDegree = F.degreeOf 0 := by
    filter_upwards [(p75 (p39 F)).continuousAt.eventually_ne hleading]
      with q hq
    exact p221 hq
  have hsimple (x : ℂ) (hx : (xSection F p).IsRoot x) :
      (xSection F p).derivative.eval x ≠ 0 := by
    have hz : eval3 F x p.1 p.2 = 0 := (p86 F p x).symm.trans hx
    rw [p492]
    exact (w.regular _ _ _ hguard hz).2 0
  obtain ⟨R, g, W, hW, hpW, hlist⟩ :=
    p378 (xSection F) hdegree (hF.2 0) (p491 F) hsimple
  have hcρ : ContinuousOn ρ U := fun y hy => by
    obtain ⟨d, _, hd⟩ := hρ y hy
    exact hd.continuousAt.continuousWithinAt
  have hch : ContinuousOn h V := fun z hz => by
    obtain ⟨d, _, hd⟩ := hh z hz
    exact hd.continuousAt.continuousWithinAt
  let B := ((U ×ˢ V) ∩ W) ∩ {q | eval2 w.guard q ≠ 0}
  have hB : IsOpen B := ((hU.prod hV).inter hW).inter
    ((p75 w.guard).isOpen_preimage _ isOpen_compl_singleton)
  let A := B ∩ {q | eval2 w.guard (ρ q.1, h q.2) ≠ 0}
  have hpair : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) (U ×ˢ V) :=
    hcρ.prodMap hch
  have hAc : ContinuousOn (fun q => eval2 w.guard (ρ q.1, h q.2)) B :=
    ((p75 w.guard).comp_continuousOn hpair).mono fun _ hq => hq.1.1
  have hAo : IsOpen A := hAc.isOpen_inter_preimage hB isOpen_compl_singleton
  have hpA : p ∈ A := ⟨⟨⟨hp, hpW⟩, hguard⟩, hguard'⟩
  let test (i : R) (q : ℂ × ℂ) := eval3 F (g i q) (ρ q.1) (h q.2)
  have hc (i : R) : ContinuousOn (test i) A := by
    have hcg : ContinuousOn (g i) A :=
      fun p hp => ((hlist p hp.1.1.2).1 i).1.continuousAt.continuousWithinAt
    have hpairA : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) A :=
      hpair.mono fun _ hq => hq.1.1.1
    exact p309 (F := F) hcg hpairA
  have hcover (q : ℂ × ℂ) (hq : q ∈ A) : ∃ i, test i q = 0 := by
    obtain ⟨x, hx, hx'⟩ := (w.exact (q.1, ρ q.1) (q.2, h q.2) hq.1.2 hq.2).mp
      (hcollision q hq.1.1.1)
    have hx0 : (xSection F q).IsRoot x := (p86 F q x).trans hx.1
    obtain ⟨i, hi⟩ := (hlist q hq.1.1.2).2 x hx0
    exact ⟨i, by simpa [test, hi] using hx'.1⟩
  obtain ⟨i, S, hS, hSn, hSA, htest⟩ := p386 hAo ⟨p, hpA⟩ test hc hcover
  refine ⟨S, g i, hS, hSn, fun q hq => (hSA hq).1.1.1, fun q hq => ?_⟩
  have hqA := hSA hq
  obtain ⟨hcont, hz⟩ := (hlist q hqA.1.1.2).1 i
  refine ⟨hcont, w.regular _ _ _ hqA.1.2 ?_, w.regular _ _ _ hqA.2 (htest q hq)⟩
  exact (p86 F q (g i q)).symm.trans hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p135 {f : ℂ → ℂ} {d x : ℂ}
    (hf : HasDerivAt f d x) (hz : f =ᶠ[𝓝 x] fun _ => 0) : d = 0 :=
  hf.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p437 {F : Tripoly} {g ρ : ℂ → ℂ} {y z z' d : ℂ}
    (hg : DifferentiableAt ℂ g y) (hρ : HasDerivAt ρ d y)
    (hr : ∀ᶠ t in 𝓝 y, p5 F (g t) t z ∧ p5 F (g t) (ρ t) z') :
    eval3 (pderiv 1 F) (g y) (ρ y) z' / eval3 (pderiv 0 F) (g y) (ρ y) z' * d =
      eval3 (pderiv 1 F) (g y) y z / eval3 (pderiv 0 F) (g y) y z := by
  have h₁ := p135
    (p107 F hg.hasDerivAt (hasDerivAt_id y) (hasDerivAt_const y z))
    (hr.mono fun _ h => h.1.1)
  have h₂ := p135
    (p107 F hg.hasDerivAt hρ (hasDerivAt_const y z'))
    (hr.mono fun _ h => h.2.1)
  simp only [id_eq, mul_one, mul_zero, add_zero] at h₁ h₂
  have hReg := hr.self_of_nhds
  field_simp [hReg.1.2 0, hReg.2.2 0]
  linear_combination eval3 (pderiv 0 F) (g y) y z * h₂ -
    eval3 (pderiv 0 F) (g y) (ρ y) z' * h₁
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p465 {F : Tripoly} {g : ℂ → ℂ} {V : Set ℂ} {y z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hV : V ∈ 𝓝 z)
    (hr : ∀ t ∈ V, p5 F (g t) y t) :
    (g '' V).Infinite := by
  have hz : (fun t => eval3 F (g t) y t) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hV] with t ht
    exact (hr t ht).1
  have hd := p135
    (p107 F hg.hasDerivAt (hasDerivAt_const z y) (hasDerivAt_id z))
    hz
  apply p149 hg.hasDerivAt _ hV
  intro hzero
  exact (hr z (mem_of_mem_nhds hV)).2 2 (by simpa [hzero] using hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p301 {ax ay bx by_ cx cy dx dy d : ℂ}
    (hd : d ≠ 0) (hax : ax ≠ 0) (hbx : bx ≠ 0) (hcx : cx ≠ 0) (hdx : dx ≠ 0)
    (hb : by_ / bx * d = ay / ax) (he : dy / dx * d = cy / cx) :
    ay * bx * cx * dy = ax * by_ * cy * dx := by
  have hdet := H3ElekesSzabo.p455
    (ax := 1) (bx := 1) (cx := 1) (dx := 1) (h₁ := 1) (h₂ := 1)
    hd (by simp) (by simpa using hb) (by simp) (by simpa using he)
  rw [H3ElekesSzabo.p113, sub_eq_zero] at hdet
  simp only [one_mul, mul_one] at hdet
  field_simp [hax, hbx, hcx, hdx] at hdet
  linear_combination hdet
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p457 {F : Tripoly} {J : FourPoly}
    (hforward : p71 F J) {x x' y y' z z' t t' d : ℂ} (hd : d ≠ 0)
    (ha : p5 F x y z) (hb : p5 F x y' z')
    (hc : p5 F x' y t) (he : p5 F x' y' t')
    (hs : eval3 (pderiv 1 F) x y' z' / eval3 (pderiv 0 F) x y' z' * d =
      eval3 (pderiv 1 F) x y z / eval3 (pderiv 0 F) x y z)
    (hs' : eval3 (pderiv 1 F) x' y' t' / eval3 (pderiv 0 F) x' y' t' * d =
      eval3 (pderiv 1 F) x' y t / eval3 (pderiv 0 F) x' y t) :
    eval4 J (x, x') (y, y') = 0 := by
  apply hforward (x, x') (y, y') (![z, z', t, t'])
  · exact ⟨ha, hb, hc, he⟩
  · exact p301 hd (ha.2 0) (hb.2 0) (hc.2 0) (he.2 0) hs hs'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p264 (J : FourPoly) (p b : ℂ × ℂ) :
    eval2 (eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J) p = eval4 J p b := by
  unfold eval2 eval4
  rw [eval_eval₂]
  have hc : (eval ![p.1, p.2]).comp (C : ℂ →+* PlanePoly) = RingHom.id ℂ := by ext; simp
  rw [hc, eval₂_id]
  have he : (fun i : Fin 4 => eval ![p.1, p.2] (![X 0, X 1, C b.1, C b.2] i)) =
      ![p.1, p.2, b.1, b.2] := by
    funext i
    fin_cases i
    · exact eval_X _
    · exact eval_X _
    · exact eval_C _
    · exact eval_C _
  rw [he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p459 {J : FourPoly} {T : Set ℂ} (hT : T.Infinite) {b : ℂ × ℂ}
    (hz : ∀ x ∈ T, ∀ x' ∈ T, eval4 J (x, x') b = 0) :
    ∀ a, eval4 J a b = 0 := by
  let P : PlanePoly := eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J
  have hP : P = 0 := by
    by_contra hn
    obtain ⟨x, hx, x', hx', hne⟩ := p155 hn hT hT
    exact hne ((p264 J (x, x') b).trans (hz x hx x' hx'))
  intro a
  rw [← p264, show eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J = P from rfl,
    hP, eval2, map_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem arc_dvd {P E : PlanePoly} {U : Set ℂ} {ρ : ℂ → ℂ}
    (hP : Irreducible P) (hU : U.Infinite)
    (hz : ∀ y ∈ U, eval2 P (y, ρ y) = 0 ∧ eval2 E (y, ρ y) = 0) : P ∣ E := by
  classical
  by_contra hn
  let m := (P.totalDegree + E.totalDegree) * max P.totalDegree E.totalDegree * P.totalDegree
  let point (y : ℂ) : Fin 2 → ℂ := ![y, ρ y]
  have hi : Function.Injective point := fun x y h => congrFun h 0
  obtain ⟨S, hS, hcard⟩ := (hU.image hi.injOn).exists_subset_card_eq (m + 1)
  have hb := H3ElekesSzabo.p121 hP hn S (by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hS hp
    exact hz y hy)
  change S.card ≤ m at hb
  omega

end
end H3Campaign.T06
end OMA.P_Erdos101_erdos_101_R1_H2
end
end
