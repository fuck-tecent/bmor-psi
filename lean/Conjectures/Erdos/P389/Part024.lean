import Conjectures.Erdos.P389.Part023


                  
section
open Topology Set

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {π : X → B}
    {act : AddCircle (1:ℝ) → X → X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.proj_act (h : E396CircleBundle π act) (x : X) (a : AddCircle (1:ℝ)) :
    π (act a x) = π x := ((h.fibre _ _).mpr ⟨a,rfl⟩).symm

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.extend [CompactSpace X] [T2Space X] (h : E396CircleBundle π act) :
    ∃ F : X × X → ℂ, Continuous F ∧ ∀ x a, F (x,act a x) = e396_character a := by
  let e (z : AddCircle (1:ℝ) × X) := (z.2,act z.1 z.2)
  have hc : Continuous e := continuous_snd.prodMk h.action
  have he : Function.Injective e := by
    rintro ⟨a,x⟩ ⟨b,y⟩ heq
    have hh : x = y := congrArg Prod.fst heq
    subst y
    exact Prod.ext (h.free x (congrArg Prod.snd heq)) rfl
  let f : C(AddCircle (1:ℝ) × X,ℂ) := ⟨fun z => e396_character z.1,
    e396_character_cont.comp continuous_fst⟩
  obtain ⟨g,hg⟩ := f.exists_extension' (hc.isClosedEmbedding he)
  exact ⟨g,g.continuous,fun x a => congrFun hg (a,x)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_fibreIntegrand (act : AddCircle (1:ℝ) → X → X) (F : X × X → ℂ)
    (z : X × X) (t : ℝ) : ℂ :=
  e396_character (-(t : AddCircle (1:ℝ))) * F (z.1,act t z.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fibreIntegrand_cont (h : E396CircleBundle π act) {F : X × X → ℂ}
    (hF : Continuous F) :
    Continuous (Function.uncurry (e396_fibreIntegrand act F)) := by
  have ht : Continuous (fun z : (X × X) × ℝ => (z.2 : AddCircle (1:ℝ))) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd
  exact (e396_character_cont.comp ht.neg).mul (hF.comp ((continuous_fst.comp continuous_fst).prodMk
    (h.action.comp (ht.prodMk (continuous_snd.comp continuous_fst)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fibreIntegrand_periodic (act : AddCircle (1:ℝ) → X → X) (F : X × X → ℂ)
    (z : X × X) : Function.Periodic (e396_fibreIntegrand act F z) 1 := by
  intro t
  unfold e396_fibreIntegrand
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fibreIntegrand_shift (h : E396CircleBundle π act) (F : X × X → ℂ)
    (x y : X) (s t : ℝ) :
    e396_fibreIntegrand act F (x,act s y) t =
      e396_character s * e396_fibreIntegrand act F (x,y) (t+s) := by
  simp only [e396_fibreIntegrand,AddCircle.coe_add,h.add]
  rw [← mul_assoc,← e396_character_add]
  congr 2
  abel

                                                                            
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.kernel [CompactSpace X] [T2Space X] (h : E396CircleBundle π act) :
    ∃ P : X × X → ℂ, Continuous P ∧ (∀ x, P (x,x) = 1) ∧
      ∀ x y a, P (x,act a y) = e396_character a * P (x,y) := by
  obtain ⟨F,hF,he⟩ := h.extend
  let P (z : X × X) := ∫ t : ℝ in 0..1, e396_fibreIntegrand act F z t
  refine ⟨P,intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (e396_fibreIntegrand_cont h hF) 0 1, ?_, ?_⟩
  · intro x
    have hu (t : ℝ) : e396_fibreIntegrand act F (x,x) t = 1 := by
      simp only [e396_fibreIntegrand,he,← e396_character_add,neg_add_cancel,e396_character_zero]
    simp [P,hu]
  · intro x y a
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective a
    unfold P
    simp_rw [e396_fibreIntegrand_shift h F x y s]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,
      zero_add,add_comm 1 s,(e396_fibreIntegrand_periodic act F (x,y)).intervalIntegral_add_eq s 0,
      zero_add]
end

                   
section
open Filter Topology Set

                                                                       
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Transport {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (π : X → B) where
  move : X × B → X
  U : Set (X × B)
  open_U : IsOpen U
  graph : ∀ x, (x,π x) ∈ U
  cont : ∀ p ∈ U, ContinuousAt move p
  lift : ∀ p ∈ U, π (move p) = p.2
  fixed : ∀ x, move (x,π x) = x

variable {X B ι : Type} [TopologicalSpace X] [TopologicalSpace B] {π : X → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_clip (r : ℝ) (x : ι → ℝ) (j : ι) := max (-r) (min r (x j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_cont : Continuous (Function.uncurry (e396_clip (ι:=ι))) := by
  unfold Function.uncurry e396_clip
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_clip (s r : ℝ) (hs : 0 ≤ s) (hr : s ≤ r) (x : ι → ℝ) :
    e396_clip s (e396_clip r x) = e396_clip s x := by
  funext j
  unfold e396_clip
  grind

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_eq {r : ℝ} {x : ι → ℝ} (hx : ‖x‖ ≤ r) :
    e396_clip r x = x := by
  funext j
  have hj := (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx)).mp hx j
  rw [Real.norm_eq_abs,abs_le] at hj
  exact (congrArg (max (-r)) (min_eq_right hj.2)).trans (max_eq_right hj.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_mem {r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) :
    e396_clip r x ∈ Metric.closedBall (0 : ι → ℝ) r := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
  intro j
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

variable [CompactSpace X] [T2Space B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Transport.uniform (T : E396Transport π) (hπ : Continuous π)
    (b : (ι → ℝ) → B) (hb : Continuous b) (R : ℝ) (hR : 0 ≤ R) :
    ∃ δ > (0:ℝ), ∀ r d : ℝ, 0 ≤ r → 0 ≤ d → r+d ≤ R → d < δ →
      ∀ (x : ι → ℝ) (y : X), π y = b (e396_clip r x) →
        (y,b (e396_clip (r+d) x)) ∈ T.U := by
  let Z := X × ↥(Icc (0:ℝ) R) × ↥(Metric.closedBall (0 : ι → ℝ) R)
  have : CompactSpace ↥(Metric.closedBall (0 : ι → ℝ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (z : ℝ × Z) := b (e396_clip z.2.2.1.val z.2.2.2.val)
  let g (z : ℝ × Z) := (z.2.1,b (e396_clip (z.2.2.1.val+z.1) z.2.2.2.val))
  have hr : Continuous (fun z : ℝ × Z => z.2.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hx : Continuous (fun z : ℝ × Z => z.2.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hf : Continuous f := hb.comp (e396_clip_cont.comp (hr.prodMk hx))
  have hg : Continuous g := (continuous_fst.comp continuous_snd).prodMk
    (hb.comp (e396_clip_cont.comp ((hr.add continuous_fst).prodMk hx)))
  let S := {z : ℝ × Z | π z.2.1 = f z} ∩ g ⁻¹' T.Uᶜ
  have hs : IsClosed S :=
    (isClosed_eq (hπ.comp (continuous_fst.comp continuous_snd)) hf).inter
      (T.open_U.isClosed_compl.preimage hg)
  have hz : (0:ℝ) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨d,z⟩,⟨h,h'⟩,hd⟩
    change d = 0 at hd
    subst d
    change π z.1 = b (e396_clip z.2.1.val z.2.2.val) at h
    change (z.1, b (e396_clip (z.2.1.val+0) z.2.2.val)) ∉ T.U at h'
    rw [add_zero,← h] at h'
    exact h' (T.graph _)
  obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace _ hs).isOpen_compl _ hz
  refine ⟨δ,hδ,?_⟩
  intro r d hr hd hr' hd' x y he
  have hrR : r ≤ R := by linarith
  have hd0 : d ∈ Metric.ball (0:ℝ) δ := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hd] using hd'
  by_contra hbad
  apply hh hd0
  refine ⟨(d,y,⟨r,hr,hrR⟩,⟨e396_clip R x,e396_clip_mem hR x⟩),⟨?_,?_⟩,rfl⟩
  · change π y = b (e396_clip r (e396_clip R x))
    rw [e396_clip_clip r R hr hrR,he]
  · change (y,b (e396_clip (r+d) (e396_clip R x))) ∉ T.U
    rw [e396_clip_clip (r+d) R (add_nonneg hr hd) hr']
    exact hbad
end

                     
section
open Filter Topology Set

                                                                     
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_continuousAt_quotient {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q : X → Y} {f : Y → Z} (hq : IsClosedMap q) (hs : Function.Surjective q) (y : Y)
    (hc : ∀ x, q x = y → ContinuousAt (f ∘ q) x) : ContinuousAt f y := by
  rw [ContinuousAt,tendsto_def]
  intro s h
  have he : ∀ᶠ u in 𝓝 y, ∀ x ∈ q ⁻¹' {u}, f (q x) ∈ s := by
    refine hq.eventually_nhds_fiber (p := fun x => f (q x) ∈ s) y ?_
    intro x hx
    change q x = y at hx
    exact (hc x hx).eventually (show ∀ᶠ z in 𝓝 ((f ∘ q) x), z ∈ s by
      rw [Function.comp_apply,hx]; exact h)
  filter_upwards [he] with u hu
  obtain ⟨x,rfl⟩ := hs u
  exact hu x rfl

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {π : X → B}
    {act : AddCircle (1:ℝ) → X → X} [CompactSpace X] [T2Space X] [T2Space B]

                                                                        
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.transport (h : E396CircleBundle π act) :
    Nonempty (E396Transport π) := by
  obtain ⟨P,hP,hdiag,heq⟩ := h.kernel
  obtain ⟨s,hs⟩ := h.surj.hasRightInverse
  let q (z : X × X) := (z.1,π z.2)
  have hc : Continuous q := continuous_fst.prodMk (h.cont.comp continuous_snd)
  have hq : Function.Surjective q := fun z => ⟨(z.1,s z.2),Prod.ext rfl (hs _)⟩
  let U := (q '' {z | P z = 0})ᶜ
  have ho : IsOpen U := (hc.isClosedMap _ (isClosed_eq hP continuous_const)).isOpen_compl
  have hg (x : X) : (x,π x) ∈ U := by
    rintro ⟨⟨y,z⟩,hp,hq'⟩
    obtain ⟨rfl,hz⟩ := Prod.mk.inj (show (y,π z) = (x,π x) from hq')
    obtain ⟨a,rfl⟩ := (h.fibre _ _).mp hz.symm
    change P (y,act a y) = 0 at hp
    rw [heq,hdiag,mul_one] at hp
    exact e396_character_ne a hp
  let f (z : X × X) := act (-e396_argument (P z)) z.2
  let T (u : X × B) := f (u.1,s u.2)
  have he (z : X × X) (hz : P z ≠ 0) : f z = T (q z) := by
    obtain ⟨x,y⟩ := z
    obtain ⟨a,ha⟩ := (h.fibre _ _).mp (hs (π y)).symm
    change act (-e396_argument (P (x,y))) y =
      act (-e396_argument (P (x,s (π y)))) (s (π y))
    rw [← ha,heq,e396_argument_mul _ hz,← h.add]
    congr 1
    abel
  refine ⟨⟨T,U,ho,hg,?_,?_,?_⟩⟩
  · intro u hu
    apply e396_continuousAt_quotient hc.isClosedMap hq
    intro z hz
    have hn : P z ≠ 0 := fun hzero => hu ⟨z,hzero,hz⟩
    have hf : ContinuousAt f z :=
      h.action.continuousAt.comp
        (((e396_argument_cont hn).comp hP.continuousAt).neg.prodMk_nhds
          continuousAt_snd)
    apply hf.congr
    filter_upwards [hP.continuousAt.eventually (eventually_ne_nhds hn)] with w hw
    exact he w hw
  · intro u _
    unfold T f
    rw [h.proj_act,hs]
  · intro x
    have hn : P (x,x) ≠ 0 := by rw [hdiag]; exact one_ne_zero
    change T (q (x,x)) = x
    rw [← he _ hn]
    unfold f
    rw [hdiag,← e396_character_zero,e396_argument_character,neg_zero,h.zero]
end

                      
section
open Filter Topology Set

variable {X B ι : Type} [TopologicalSpace X] [TopologicalSpace B] {π : X → B}
    [Fintype ι] [CompactSpace X] [T2Space B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Transport.extend (T : E396Transport π) (hπ : Continuous π)
    (b : (ι → ℝ) → B) (hb : Continuous b) (R : ℕ)
    (σ : (ι → ℝ) → X) (hσ : Continuous σ) (hs : ∀ x, π (σ x) = b (e396_clip R x)) :
    ∃ τ : (ι → ℝ) → X, Continuous τ ∧
      (∀ x, π (τ x) = b (e396_clip (R+1:ℕ) x)) ∧ ∀ x, ‖x‖ ≤ R → τ x = σ x := by
  obtain ⟨δ,hδ,hu⟩ := T.uniform hπ b hb ((R:ℝ)+1) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let d : ℝ := 1 / ((n:ℝ)+1)
  have hd : 0 ≤ d := by unfold d; positivity
  let t (i : ℕ) := (R:ℝ) + (i:ℝ)*d
  have ht : t (n+1) = ((R:ℝ)+1) := by
    unfold t d
    push_cast
    rw [mul_one_div_cancel (by positivity)]
  have he (i : ℕ) (hi : i ≤ n+1) :
      ∃ τ : (ι → ℝ) → X, Continuous τ ∧
        (∀ x, π (τ x) = b (e396_clip (t i) x)) ∧ ∀ x, ‖x‖ ≤ R → τ x = σ x := by
    induction i with
    | zero =>
      have hz : t 0 = (R:ℝ) := by simp [t]
      rw [hz]
      exact ⟨σ,hσ,hs,fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨τ,hτ,hl,heq⟩ := ih (by omega)
      have hstep : t (i+1) = t i + d := by unfold t; push_cast; ring
      have hle : t i + d ≤ (R:ℝ)+1 := by
        rw [← hstep,← ht]
        unfold t
        gcongr
      let g (x : ι → ℝ) := (τ x,b (e396_clip (t (i+1)) x))
      have hmem (x) : g x ∈ T.U := by
        unfold g
        rw [hstep]
        exact hu (t i) d (by unfold t; positivity) hd hle hn x (τ x) (hl x)
      have hg : Continuous g := hτ.prodMk (hb.comp (e396_clip_cont.comp
        (continuous_const.prodMk continuous_id)))
      refine ⟨T.move ∘ g,continuous_iff_continuousAt.mpr (fun x =>
        (T.cont _ (hmem x)).comp hg.continuousAt), fun x => T.lift _ (hmem x), ?_⟩
      intro x hx
      have hc (j) : e396_clip (t j) x = x :=
        e396_clip_eq (hx.trans (le_add_of_nonneg_right (by positivity)))
      have hx' : π (τ x) = b x := by rw [hl,hc]
      change T.move (τ x,b (e396_clip (t (i+1)) x)) = σ x
      rw [hc,← hx',T.fixed,heq x hx]
  simpa only [ht,Nat.cast_add,Nat.cast_one] using he (n+1) le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Transport.exists_section (T : E396Transport π) (hπ : Continuous π)
    (hs : Function.Surjective π) (b : (ι → ℝ) → B) (hb : Continuous b) :
    ∃ σ : (ι → ℝ) → X, Continuous σ ∧ ∀ x, π (σ x) = b x := by
  let F (n : ℕ) := {σ : (ι → ℝ) → X // Continuous σ ∧ ∀ x, π (σ x) = b (e396_clip n x)}
  obtain ⟨y,hy⟩ := hs (b 0)
  have hz (x : ι → ℝ) : e396_clip 0 x = 0 := by
    funext j
    simp [e396_clip]
  let init : F 0 := ⟨fun _ => y,continuous_const,fun x => by rw [Nat.cast_zero,hz,hy]⟩
  have he (n : ℕ) (s : F n) :
      ∃ t : F (n+1), ∀ x, ‖x‖ ≤ n → t.val x = s.val x := by
    obtain ⟨τ,hτ,hl,heq⟩ := T.extend hπ b hb n s.val s.property.1 s.property.2
    exact ⟨⟨τ,hτ,hl⟩,heq⟩
  choose step hstep using he
  let S : ∀ n, F n := Nat.rec init step
  have agree (x : ι → ℝ) (n m : ℕ) (hn : ‖x‖ ≤ n) (hm : n ≤ m) :
      (S m).val x = (S n).val x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hx : ‖x‖ ≤ m := hn.trans (by exact_mod_cast hm)
      exact (hstep m (S m) x hx).trans ih
  let σ (x : ι → ℝ) := (S ⌈‖x‖⌉₊).val x
  refine ⟨σ,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
    apply (S m).property.1.continuousAt.congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hm)] with z hz
    exact agree z _ m (Nat.le_ceil _) (Nat.ceil_le.mpr hz.le)
  · intro x
    unfold σ
    rw [(S _).property.2,e396_clip_eq (Nat.le_ceil _)]
end

                
section
section

                                                                       
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_circle_lift_on {V : Type} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousSMul ℝ V] {S : Set V} (h0 : (0 : V) ∈ S)
    (hs : ∀ t : ℝ, ∀ x ∈ S, t • x ∈ S)
    (f : V → AddCircle (1:ℝ)) (hf : ContinuousOn f S)
    (r : ℝ) (hr : (r : AddCircle (1:ℝ)) = f 0) :
    ∃ g : V → ℝ, ContinuousOn g S ∧ g 0 = r ∧ ∀ x ∈ S, (g x : AddCircle (1:ℝ)) = f x := by
  classical
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let H : C(unitInterval × S, AddCircle (1:ℝ)) :=
    ⟨fun z => f ((z.1 : ℝ) • (z.2 : V)),
      hf.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
        (fun z => hs _ _ z.2.property)⟩
  let G : C(S,ℝ) := ContinuousMap.const _ r
  have he (x : S) : H (0,x) = (G x : AddCircle (1:ℝ)) := by
    change f ((0:ℝ) • (x:V)) = (r : AddCircle (1:ℝ))
    rw [zero_smul,hr]
  let L := cov.liftHomotopy H G he
  have hl (t : unitInterval) (x : S) :
      (L (t,x) : AddCircle (1:ℝ)) = f ((t:ℝ) • (x:V)) :=
    congr_fun (cov.liftHomotopy_lifts H G he) (t,x)
  let g := fun x => if hx : x ∈ S then L (1,⟨x,hx⟩) else r
  have hg (x : V) (hx : x ∈ S) : g x = L (1,⟨x,hx⟩) := dite_eq_left hx
  refine ⟨g,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun x : S => L (1,x)) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    exact hcont.congr (fun x => (hg x x.property).symm)
  · rw [hg _ h0]
    let z : S := ⟨0,h0⟩
    have hc : Continuous (fun t => L (t,z)) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have hconst := cov.const_of_comp hc (by
      intro t t'
      rw [hl,hl]
      change f ((t:ℝ) • (0:V)) = f ((t':ℝ) • (0:V))
      rw [smul_zero,smul_zero]) 1 0
    exact hconst.trans (cov.liftHomotopy_zero H G he z)
  · intro x hx
    rw [hg _ hx,hl]
    exact congrArg f (one_smul ℝ x)

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_circle_lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → AddCircle (1:ℝ)) (hf : Continuous f) :
    ∃ g : V → ℝ, Continuous g ∧ ∀ x, (g x : AddCircle (1:ℝ)) = f x := by
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨g,hg,_,he⟩ := e396_circle_lift_on (Set.mem_univ _)
    (fun _ _ _ => Set.mem_univ _) f hf.continuousOn r hr
  exact ⟨g,continuousOn_univ.mp hg,fun x => he _ (Set.mem_univ _)⟩

end
end

                   
section
variable {X B Y ι : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] {π : X → B} {act : AddCircle (1:ℝ) → X → X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.relative (H : E396CircleBundle π act)
    {s t : Y → X} (hs : Continuous s) (ht : Continuous t)
    (h : ∀ x, π (s x) = π (t x)) :
    ∃! a : Y → AddCircle (1:ℝ), Continuous a ∧ ∀ x, act (a x) (s x) = t x := by
  obtain ⟨F,hF,he⟩ := H.extend
  let a := fun x => e396_argument (F (s x,t x))
  have hr (x : Y) : F (s x,t x) ≠ 0 ∧ act (a x) (s x) = t x := by
    obtain ⟨u,hu⟩ := (H.fibre _ _).mp (h x)
    unfold a
    rw [← hu,he,e396_argument_character]
    exact ⟨e396_character_ne u,rfl⟩
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun x =>
    (e396_argument_cont (hr x).1).comp (f := F ∘ (fun y => (s y,t y))) (hF.comp (hs.prodMk ht)).continuousAt
  refine ⟨a,⟨ha,fun x => (hr x).2⟩,?_⟩
  intro b hb
  exact funext fun x => H.free _ ((hb.2 x).trans (hr x).2.symm)

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.exists_section [T2Space B] (H : E396CircleBundle π act)
    (b : (ι → ℝ) → B) (hb : Continuous b) :
    ∃ σ : (ι → ℝ) → X, Continuous σ ∧ ∀ x, π (σ x) = b x := by
  obtain ⟨T⟩ := H.transport
  exact T.exists_section H.cont H.surj b hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.exists_difference (H : E396CircleBundle π act)
    {s t : (ι → ℝ) → X} (hs : Continuous s) (ht : Continuous t)
    (h : ∀ x, π (s x) = π (t x)) :
    ∃ g : (ι → ℝ) → ℝ, Continuous g ∧ ∀ x, act (g x) (s x) = t x := by
  obtain ⟨a,⟨ha,he⟩,_⟩ := H.relative hs ht h
  obtain ⟨g,hg,hg'⟩ := e396_circle_lift a ha
  exact ⟨g,hg,fun x => by rw [hg',he]⟩

omit [Fintype ι] in
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.unique_difference (H : E396CircleBundle π act)
    {s t : (ι → ℝ) → X} (hs : Continuous s) (ht : Continuous t)
    (h : ∀ x, π (s x) = π (t x)) (r : ℝ) (hr : act r (s 0) = t 0) :
    ∃! g : (ι → ℝ) → ℝ, Continuous g ∧ g 0 = r ∧ ∀ x, act (g x) (s x) = t x := by
  obtain ⟨a,⟨ha,he⟩,_⟩ := H.relative hs ht h
  obtain ⟨g,hg,h0,hg'⟩ := e396_circle_lift_on (Set.mem_univ _)
    (fun _ _ _ => Set.mem_univ _) a ha.continuousOn r (H.free (s 0) (hr.trans (he 0).symm))
  have hg1 := continuousOn_univ.mp hg
  have hg2 (x) : act (g x) (s x) = t x := by rw [hg' x (Set.mem_univ _),he]
  refine ⟨g,⟨hg1,h0,hg2⟩,?_⟩
  rintro f ⟨hf,hf0,hf'⟩
  exact (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hf hg1
    (funext fun x => H.free (s x) ((hf' x).trans (hg2 x).symm)) 0 (hf0.trans h0.symm)

omit [CompactSpace X] [T2Space X] in
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.difference_integer (H : E396CircleBundle π act)
    [PreconnectedSpace Y] [Nonempty Y] {s : Y → X} {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, act (f x) (s x) = act (g x) (s x)) :
    ∃ n : ℤ, ∀ x, f x - g x = n := by
  let d := fun x => f x - g x
  have hd : Continuous d := hf.sub hg
  have he (x : Y) : ((d x) : AddCircle (1:ℝ)) = 0 := by
    unfold d
    rw [AddCircle.coe_sub,sub_eq_zero]
    exact H.free (s x) (h x)
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (he y)
  refine ⟨n,fun x => ?_⟩
  have hc := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp hd
    (fun x z => (he x).trans (he z).symm) x y
  exact hc.trans (by simpa using hn.symm)
end

                    
section
open Finset

section

variable {ι : Type} {k : ℕ} {w : ι → ℕ}
    {c d e : Finset (Fin k) → ι → ℝ} {a : Fin k}

                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396WCircleCocycle (w : ι → ℕ)
    (D : (Finset (Fin k) → ι → ℝ) → AddCircle (1:ℝ)) : Prop where
  continuous : ContinuousOn D {c | E396WCube w c}
  symm : ∀ c, E396WCube w c → ∀ σ : Equiv.Perm (Fin k),
    D (fun S => c (S.map σ.toEmbedding)) = D c
  glue : ∀ a c d e, E396WCube w c → E396WCube w d → E396WCube w e →
    E396WGlue a c d e → D e = D c + D d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.zero (w : ι → ℕ) : E396WCube (k := k) w 0 :=
  ⟨0,fun _ _ _ => rfl,fun _ => by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.smul (hc : E396WCube w c) (t : ℝ) : E396WCube w (t • c) := by
  obtain ⟨h,hh,he⟩ := hc
  refine ⟨t • h,fun U i hi => ?_,fun S => ?_⟩
  · simp only [Pi.smul_apply,hh U i hi,smul_zero]
  · simp only [Pi.smul_apply,he,Finset.smul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.perm (hc : E396WCube w c) (σ : Equiv.Perm (Fin k)) :
    E396WCube w (fun S => c (S.map σ.toEmbedding)) := by
  obtain ⟨h,hh,he⟩ := hc
  refine ⟨fun U => h (U.map σ.toEmbedding),fun U i hi => hh _ _ (by simpa using hi),?_⟩
  intro S
  dsimp only
  rw [he]
  symm
  refine sum_bij (fun U _ => U.map σ.toEmbedding) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hU
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hU))
  · exact fun _ _ _ _ e => map_injective _ e
  · intro U hu
    have hu' : U.map σ.symm.toEmbedding ⊆ S := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
      exact mem_map_equiv.mp (mem_powerset.mp hu ha)
    refine ⟨U.map σ.symm.toEmbedding,mem_powerset.mpr hu',?_⟩
    ext i
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WGlue.smul (hg : E396WGlue a c d e) (t : ℝ) :
    E396WGlue a (t • c) (t • d) (t • e) := by
  intro S hs
  obtain ⟨h1,h2,h3⟩ := hg S hs
  simp only [Pi.smul_apply,h1,h2,h3,and_self]

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.eq_zero_value {G : (Finset (Fin k) → ι → ℝ) → ℝ}
    (hc : E396WCube w c) (hG : ContinuousOn G {c | E396WCube w c})
    (hz : ∀ y, E396WCube w y → (G y : AddCircle (1:ℝ)) = 0) : G c = G 0 := by
  have ht : Continuous (fun t : ℝ => G (t • c)) :=
    hG.comp_continuous (continuous_id.smul continuous_const) (fun t => hc.smul t)
  have he := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp ht
    (fun s t => (hz _ (hc.smul s)).trans (hz _ (hc.smul t)).symm) 1 0
  simpa only [one_smul,zero_smul] using he

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.eq_zero_of_mod [NeZero k]
    {D : (Finset (Fin k) → ι → ℝ) → ℝ} (hD : E396WCocycle w D)
    (hz : ∀ c, E396WCube w c → (D c : AddCircle (1:ℝ)) = 0) :
    ∀ c, E396WCube w c → D c = 0 := by
  intro c hc
  rw [hc.eq_zero_value hD.continuous hz]
  exact hD.missing (.zero w) 0 (fun _ _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.eq_of_mod [NeZero k]
    {D E : (Finset (Fin k) → ι → ℝ) → ℝ} (hD : E396WCocycle w D) (hE : E396WCocycle w E)
    (hz : ∀ c, E396WCube w c → (D c : AddCircle (1:ℝ)) = (E c : AddCircle (1:ℝ))) :
    ∀ c, E396WCube w c → D c = E c := by
  intro c hc
  apply sub_eq_zero.mp
  apply (hD.sub hE).eq_zero_of_mod _ c hc
  intro y hy
  rw [AddCircle.coe_sub,hz y hy,sub_self]

variable {D : (Finset (Fin k) → ι → ℝ) → AddCircle (1:ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCircleCocycle.zero (hD : E396WCircleCocycle w D) (a : Fin k) : D 0 = 0 := by
  have he := hD.glue a 0 0 0 (.zero w) (.zero w) (.zero w) (fun _ _ => ⟨rfl,rfl,rfl⟩)
  exact add_left_cancel ((add_zero (D 0)).trans he).symm

                                                                      
                                                                            
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCircleCocycle.lift (hD : E396WCircleCocycle w D) :
    ∃ G, E396WCocycle w G ∧ ∀ c, E396WCube w c → (G c : AddCircle (1:ℝ)) = D c := by
  obtain ⟨r,hr,h0⟩ : ∃ r : ℝ, (r : AddCircle (1:ℝ)) = D 0 ∧ (D 0 = 0 → r = 0) := by
    by_cases hz : D 0 = 0
    · exact ⟨0,hz.symm,fun _ => rfl⟩
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (D 0)
    exact ⟨r,hr,fun h => (hz h).elim⟩
  obtain ⟨G,hG,hG0,hl⟩ := e396_circle_lift_on (S := {c | E396WCube w c})
    (.zero w) (fun t _ hc => E396WCube.smul hc t) D hD.continuous r hr
  have hline (c) (hc : E396WCube w c) : Continuous (fun t : ℝ => G (t • c)) :=
    hG.comp_continuous (continuous_id.smul continuous_const) (fun t => hc.smul t)
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  refine ⟨G,⟨hG,?_,?_⟩,hl⟩
  · intro c hc σ
    have hu := cov.eq_of_comp_eq (hline _ (hc.perm σ)) (hline _ hc) (by
      funext t
      simp only [Function.comp_apply]
      rw [hl _ ((hc.perm σ).smul t),hl _ (hc.smul t)]
      exact hD.symm _ (hc.smul t) σ) 0 (by simp)
    simpa only [one_smul] using congr_fun hu 1
  · intro a c d e hc hd he hg
    have hz : G 0 = 0 := hG0.trans (h0 (hD.zero a))
    have hu := cov.eq_of_comp_eq (hline _ he) ((hline _ hc).add (hline _ hd)) (by
      funext t
      simp only [Function.comp_apply,Pi.add_apply,AddCircle.coe_add]
      rw [hl _ (he.smul t),hl _ (hc.smul t),hl _ (hd.smul t)]
      exact hD.glue a _ _ _ (hc.smul t) (hd.smul t) (he.smul t) (hg.smul t))
      0 (by simp [hz])
    simpa only [Pi.add_apply,one_smul] using congr_fun hu 1

end

                                                                     
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weighted_discrete_zero {ι A : Type} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] {k : ℕ} [NeZero k] {w : ι → ℕ}
    (D : (Finset (Fin k) → ι → ℝ) → A) (hD : ContinuousOn D {c | E396WCube w c})
    (hg : ∀ a c d e, E396WCube w c → E396WCube w d → E396WCube w e →
      E396WGlue a c d e → D e = D c + D d) :
    ∀ c, E396WCube w c → D c = 0 := by
  intro c hc
  have he := hg 0 0 0 0 (.zero w) (.zero w) (.zero w) (fun _ _ => ⟨rfl,rfl,rfl⟩)
  have hz : D 0 = 0 := add_left_cancel ((add_zero (D 0)).trans he).symm
  have ht : Continuous (fun t : ℝ => D (t • c)) :=
    hD.comp_continuous (continuous_id.smul continuous_const) (fun t => hc.smul t)
  simpa only [one_smul,zero_smul,hz] using ((IsLocallyConstant.iff_continuous _).mpr ht).apply_eq_of_preconnectedSpace (1:ℝ) 0
end

                  
section
open Finset
variable {ι : Type} {k : ℕ} {w : ι → ℕ} {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {f : Finset (Fin k) → ι → ℝ} {a : Fin k} {I J : Finset (Fin k)} {x y : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wfree (f : Finset (Fin k) → ι → ℝ) (I : Finset (Fin k)) : Prop :=
  ∀ a ∈ I, ∀ S, f (insert a S) = f S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.shear (hD : E396WCocycle w D)
    (hf : E396WCube w f) (hI : e396_wdir w I x) (hJ : e396_wdir w J y)
    (ha : a ∈ J) (hfa : ∀ S, f (insert a S) = f S) :
    D (fun S => f S + e396_wterm I x S + e396_wterm J y S) =
      D (fun S => f S + e396_wterm I x S) +
      D (fun S => f S + e396_wterm (I.erase a) x S + e396_wterm J y S) := by
  refine hD.glue a _ _ _ (hf.add (.term hI))
    ((hf.add (.term (hI.mono (erase_subset _ _)))).add (.term hJ))
    ((hf.add (.term hI)).add (.term hJ)) ?_
  intro S hs
  simp only [hfa,e396_wterm_zero _ ha hs,e396_wterm_erase,insert_idem,add_zero,and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.erase (hD : E396WCocycle w D)
    (hf : E396WCube w f) (hI : e396_wdir w I x) (hJ : e396_wdir w J y)
    (hIJ : I ⊆ J) (ha : a ∈ J) (hn : a ∉ I) (hfree : e396_wfree f J) :
    D (fun S => f S + e396_wterm I x S + e396_wterm J y S) =
      D (fun S => f S + x + e396_wterm J y S) := by
  induction I using Finset.induction_on with
  | empty => simp only [e396_wterm_empty]
  | @insert b I hb ih =>
    have hsub : I ⊆ insert b I := subset_insert _ _
    have hz : D (fun S => f S + e396_wterm (insert b I) x S) = 0 := by
      refine hD.missing (hf.add (.term hI)) a ?_
      intro S _
      rw [hfree a ha,e396_wterm_avoid _ _ hn]
    rw [hD.shear hf hI hJ (hIJ (mem_insert_self _ _))
      (hfree b (hIJ (mem_insert_self _ _))),hz,zero_add,erase_insert hb]
    exact ih (hI.mono hsub) (hsub.trans hIJ) (fun h => hn (hsub h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.increment (hD : E396WCocycle w D)
    (hf : E396WCube w f) (hI : e396_wdir w I x) (hJ : e396_wdir w I y)
    (hne : I.Nonempty) (hfree : e396_wfree f I) :
    D (fun S => f S + e396_wterm I (x+y) S) =
      D (fun S => f S + e396_wterm I x S) + D (fun S => f S + x + e396_wterm I y S) := by
  obtain ⟨a,ha⟩ := hne
  have he (S) : f S + e396_wterm I (x+y) S =
      f S + e396_wterm I x S + e396_wterm I y S := by
    unfold e396_wterm
    split <;> simp [add_assoc]
  simp_rw [he]
  rw [hD.shear hf hI hJ ha (hfree a ha),hD.erase hf (hI.mono (erase_subset _ _)) hJ
    (erase_subset _ _) ha (notMem_erase _ _) hfree]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.variation (hD : E396WCocycle w D)
    (hf : E396WCube w f) (hI : e396_wdir w I x) (hy : e396_wdir w {a} y)
    (ha : a ∈ I) (hb : ∃ b ∈ I, b ≠ a) (hfree : e396_wfree f I) :
    D (fun S => f S + y + e396_wterm I x S) =
      D (fun S => f S + e396_wterm I x S) +
      D (fun S => f S + e396_wterm (I.erase a) x S + e396_wterm {a} y S) := by
  obtain ⟨b,hb,hne⟩ := hb
  have hz : D (fun S => f S + e396_wterm {a} y S) = 0 := by
    refine hD.missing (hf.add (.term hy)) b ?_
    intro S _
    rw [hfree b hb,e396_wterm_avoid _ _ (by simpa using hne : b ∉ ({a}:Finset (Fin k)))]
  have he := hD.shear hf hy hI ha (hfree _ ha)
  simp only [hz,zero_add,erase_singleton,e396_wterm_empty] at he
  rw [←he,← hD.shear hf hI hy (mem_singleton_self _) (hfree _ ha)]
  exact congrArg D (funext fun S => add_right_comm _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.transfer (hD : E396WCocycle w D)
    (hf : E396WCube w f) (hI : e396_wdir w I x) (hJ : e396_wdir w (insert a J) y)
    (ha : a ∈ I) (hb : ∃ b ∈ I, b ≠ a) (hc : J.Nonempty) (hdis : Disjoint I J)
    (hfree : e396_wfree f (I ∪ J)) :
    D (fun S => f S + e396_wterm I x S + e396_wterm J y S) =
      D (fun S => f S + e396_wterm (I.erase a) x S + e396_wterm (insert a J) y S) := by
  obtain ⟨b,hb,hne⟩ := hb
  obtain ⟨c,hc⟩ := hc
  have hn : a ∉ J := disjoint_left.mp hdis ha
  have hz : D (fun S => f S + e396_wterm (insert a J) y S) = 0 := by
    refine hD.missing (hf.add (.term hJ)) b ?_
    intro S _
    have hb' : b ∉ insert a J := by simp [hne,disjoint_left.mp hdis hb]
    rw [hfree b (mem_union_left _ hb),e396_wterm_avoid _ _ hb']
  have hz' : D (fun S => f S + e396_wterm I x S) = 0 := by
    refine hD.missing (hf.add (.term hI)) c ?_
    intro S _
    rw [hfree c (mem_union_right _ hc),e396_wterm_avoid _ _ (disjoint_right.mp hdis hc)]
  have he := hD.shear hf hJ hI ha (hfree _ (mem_union_left _ ha))
  rw [hz,zero_add,erase_insert hn] at he
  have he' := hD.shear hf hI hJ (mem_insert_self _ _) (hfree _ (mem_union_left _ ha))
  rw [hz',zero_add] at he'
  rw [←he']
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact congrArg D (funext fun S => add_right_comm _ _ _)
  exact congrArg D (funext fun S => add_right_comm _ _ _)
end

                  
section
open Finset
variable {ι : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {I : Fin l → Finset (Fin k)} {p : Fin l → ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.disjoint (hI : E396WPartition I) {i j : Fin l} (hne : i ≠ j) :
    Disjoint (I i) (I j) :=
  disjoint_left.mpr fun a ha hb => hne ((hI.cover a).unique ha hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.large (hI : E396WPartition I) (hl : l < k) :
    ∃ j, ∃ a ∈ I j, ∃ b ∈ I j, b ≠ a := by
  choose f hf using hI.pos
  by_contra! h
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨j,hj,_⟩ := hI.cover b
    exact ⟨j,(h j _ (hf j) b hj).symm⟩
  exact hl.not_ge (by simpa using Fintype.card_le_of_surjective f hs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wrest (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (T : Finset (Fin l)) (S : Finset (Fin k)) :=
  x + e396_wsum T I (e396_wunit p h) S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.rest (x : ι → ℝ) (h : Fin l → ℝ) (T : Finset (Fin l))
    (hw : ∀ j, (I j).card ≤ w (p j)) : E396WCube w (e396_wrest x I p h T) :=
  (E396WCube.const x).add (E396WCube.wsum (fun j _ => e396_wdir_unit (h j) (hw j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.free (hI : E396WPartition I) (x : ι → ℝ) (p : Fin l → ι)
    (h : Fin l → ℝ) {T : Finset (Fin l)} {j : Fin l} (hj : j ∉ T) :
    e396_wfree (e396_wrest x I p h T) (I j) := by
  intro a ha S
  unfold e396_wrest e396_wsum
  refine congrArg (x + ·) (sum_congr rfl fun i hi => e396_wterm_avoid _ _ ?_ _)
  exact fun hi' => hj (((hI.cover a).unique hi' ha) ▸ hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrest_erase (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) {T : Finset (Fin l)} {j : Fin l} (hj : j ∈ T) (S : Finset (Fin k)) :
    e396_wrest x I p h T S = e396_wrest x I p h (T.erase j) S +
      e396_wterm (I j) (e396_wunit p h j) S := by
  unfold e396_wrest e396_wsum
  rw [←sum_erase_add T (fun i => e396_wterm (I i) (e396_wunit p h i) S) hj,add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wblock_erase (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (j : Fin l) (S : Finset (Fin k)) :
    e396_wblock x I p h S = e396_wrest x I p h (univ.erase j) S +
      e396_wterm (I j) (e396_wunit p h j) S :=
  e396_wrest_erase x I p h (mem_univ _) _
end

                    
section
open Finset
variable {ι : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {I : Fin l → Finset (Fin k)} {p : Fin l → ι}
    {j : Fin l} {a : Fin k}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wrefine (I : Fin l → Finset (Fin k)) (j : Fin l) (a : Fin k) :
    Fin (l+1) → Finset (Fin k) := Fin.cons {a} (Function.update I j ((I j).erase a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.refine_mem (hI : E396WPartition I) (ha : a ∈ I j)
    (i : Fin l) (b : Fin k) :
    b ∈ e396_wrefine I j a i.succ ↔ b ∈ I i ∧ b ≠ a := by
  by_cases hij : i = j
  · subst i
    simp [e396_wrefine,and_comm]
  have hn := disjoint_left.mp (hI.disjoint (Ne.symm hij)) ha
  by_cases hb : b = a
  · subst b
    simp [e396_wrefine,hij,hn]
  simp [e396_wrefine,hij,hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.refine (hI : E396WPartition I) (ha : a ∈ I j)
    (hb : ∃ b ∈ I j, b ≠ a) : E396WPartition (e396_wrefine I j a) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [e396_wrefine]
    by_cases h : i = j
    · subst i
      obtain ⟨b,hb,hne⟩ := hb
      exact ⟨b,(hI.refine_mem ha _ _).mpr ⟨hb,hne⟩⟩
    simpa [e396_wrefine,h] using hI.pos i
  intro b
  by_cases h : b = a
  · subst b
    refine ⟨0,by simp [e396_wrefine],?_⟩
    intro i
    refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
    exact (((hI.refine_mem ha i a).mp hi).2 rfl).elim
  obtain ⟨q,hq,hu⟩ := hI.cover b
  refine ⟨q.succ,(hI.refine_mem ha q b).mpr ⟨hq,h⟩,?_⟩
  intro i
  refine Fin.cases ?_ (fun i hi => ?_) i
  · simp [e396_wrefine,h]
  exact congrArg Fin.succ (hu i ((hI.refine_mem ha i b).mp hi).1)

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrefine_bound (hw : ∀ i, (I i).card ≤ w (p i))
    (hw' : ∀ i, 0 < w i) (j : Fin l) (a : Fin k) (r : ι) :
    ∀ q, (e396_wrefine I j a q).card ≤ w ((Fin.cons r p : Fin (l+1) → ι) q) := by
  intro q
  refine Fin.cases ?_ (fun i => ?_) q
  · simp only [e396_wrefine,Fin.cons_zero,card_singleton]
    exact hw' _
  by_cases h : i = j
  · subst i
    simpa [e396_wrefine] using (card_le_card (erase_subset a (I j))).trans (hw j)
  simpa [e396_wrefine,h] using hw i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wblock_refine (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) (j : Fin l) (a : Fin k) (r : ι) (v : ℝ) (S) :
    e396_wblock x (e396_wrefine I j a) (Fin.cons r p) (Fin.cons v h) S =
      e396_wrest x I p h (univ.erase j) S +
      e396_wterm ((I j).erase a) (e396_wunit p h j) S +
      e396_wterm {a} (Pi.single r v) S := by
  let J := Function.update I j ((I j).erase a)
  have he : e396_wrest x J p h (univ.erase j) S = e396_wrest x I p h (univ.erase j) S := by
    refine congrArg (x + ·) (sum_congr rfl fun i hi => ?_)
    rw [show J i = I i from Function.update_of_ne (mem_erase.mp hi).1 _ _]
  have hg : e396_wblock x (e396_wrefine I j a) (Fin.cons r p) (Fin.cons v h) S =
      e396_wblock x J p h S + e396_wterm {a} (Pi.single r v) S := by
    simp only [e396_wblock,e396_wsum,e396_wunit,e396_wrefine,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,J]
    abel
  rw [hg,e396_wblock_erase x J p h j S,he,show J j = (I j).erase a from Function.update_self _ _ _]
end

                  
section
open Finset
variable {ι : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {I : Fin l → Finset (Fin k)} {p : Fin l → ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.block_shift_one (hD : E396WCocycle w D) (hw : ∀ i, 0 < w i)
    (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i))
    (hl : l < k) (hmore : e396_wpure w D (l+1)) (h : Fin l → ℝ)
    (x : ι → ℝ) (r : ι) (v : ℝ) :
    D (e396_wblock (x + Pi.single r v) I p h) = D (e396_wblock x I p h) := by
  obtain ⟨j,a,ha,hb⟩ := hI.large hl
  have he := hD.variation (E396WCube.rest x h (univ.erase j) hp)
    (e396_wdir_unit (h j) (hp j))
    (e396_wdir_unit (I:={a}) v (show ({a}:Finset (Fin k)).card ≤ w r by
      rw [card_singleton]; exact hw r)) ha hb (hI.free x p h (notMem_erase _ _))
  have hz := hmore x _ (Fin.cons r p) (Fin.cons v h)
    (hI.refine ha hb) (e396_wrefine_bound hp hw j a r)
  have he' : e396_wblock x I p h = fun S => e396_wrest x I p h (univ.erase j) S +
      e396_wterm (I j) (Pi.single (p j) (h j)) S := funext (e396_wblock_erase _ _ _ _ j)
  have he'' : e396_wblock (x + Pi.single r v) I p h = fun S =>
      e396_wrest x I p h (univ.erase j) S + Pi.single r v +
        e396_wterm (I j) (Pi.single (p j) (h j)) S := by
    funext S
    rw [e396_wblock_erase _ _ _ _ j]
    unfold e396_wrest e396_wunit
    rw [add_right_comm x]
  rw [show e396_wblock x (e396_wrefine I j a) (Fin.cons r p) (Fin.cons v h) =
    _ from funext (e396_wblock_refine x I p h j a r v)] at hz
  rw [he'',he',he]
  exact (congrArg (_ + ·) hz).trans (add_zero _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.block_shift [Fintype ι] (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i))
    (hl : l < k) (hmore : e396_wpure w D (l+1)) (h : Fin l → ℝ) (x : ι → ℝ) :
    D (e396_wblock x I p h) = D (e396_wblock 0 I p h) := by
  have he : x = ∑ r : ι, Pi.single r (x r) := by
    ext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp
    · exact fun j _ hj => (Pi.single_eq_of_ne hj.symm _)
    simp
  rw [he]
  generalize (univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]
  | @insert r T hr ih =>
    rw [sum_insert hr,add_comm,hD.block_shift_one hw hI hp hl hmore]
    exact ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wblock_update (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (j : Fin l) (y : ℝ) :
    e396_wblock x I p (Function.update h j y) = fun S =>
      e396_wrest x I p h (univ.erase j) S + e396_wterm (I j) (Pi.single (p j) y) S := by
  funext S
  rw [e396_wblock_erase _ _ _ _ j]
  unfold e396_wrest e396_wsum e396_wunit
  simp only [Function.update_self]
  congr 2
  exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.block_add [Fintype ι] (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i))
    (hl : l < k) (hmore : e396_wpure w D (l+1)) (h : Fin l → ℝ) (j : Fin l) (a b : ℝ) :
    D (e396_wblock 0 I p (Function.update h j (a+b))) =
      D (e396_wblock 0 I p (Function.update h j a)) +
      D (e396_wblock 0 I p (Function.update h j b)) := by
  have he := hD.increment (E396WCube.rest 0 h (univ.erase j) hp)
    (e396_wdir_unit a (hp j)) (e396_wdir_unit b (hp j)) (hI.pos j)
    (hI.free 0 p h (notMem_erase _ _))
  rw [← hD.block_shift hw hI hp hl hmore (Function.update h j b) (Pi.single (p j) a)]
  simp_rw [e396_wblock_update]
  rw [Pi.single_add,he]
  congr 2
  funext S
  simp only [e396_wrest,zero_add]
  rw [add_comm (Pi.single _ _)]
end

                    
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmultilinear {l : ℕ} (F : (Fin l → ℝ) → ℝ) (hc : Continuous F)
    (ha : ∀ h j a b, F (Function.update h j (a+b)) =
      F (Function.update h j a) + F (Function.update h j b)) (h : Fin l → ℝ) :
    F h = F 1 * ∏ j, h j := by
  have he (v : Fin l → ℝ) (j : Fin l) (t : ℝ) :
      F (Function.update v j t) = F (Function.update v j 1) * t := by
    let g : ℝ →+ ℝ := {
      toFun := fun a => F (Function.update v j a)
      map_zero' := by
        have h₀ := ha v j 0 0
        rw [zero_add] at h₀
        linarith
      map_add' := ha v j }
    have hg : Continuous g := by
      change Continuous (fun a => F (Function.update v j a))
      refine hc.comp (continuous_pi fun i => ?_)
      by_cases hi : i=j
      · subst i
        simp
        exact continuous_id
      simp only [Function.update_of_ne hi]
      exact continuous_const
    have hu := (g.toRealLinearMap hg).map_smul t (1:ℝ)
    rw [smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at hu
    exact hu
  let v (T : Finset (Fin l)) := fun i => if i ∈ T then h i else (1:ℝ)
  have he' (T) : F (v T) = F 1 * ∏ j ∈ T, h j := by
    induction T using Finset.induction_on with
    | empty => simp [v,Pi.one_def]
    | @insert j T hj ih =>
      have hv : v (insert j T) = Function.update (v T) j (h j) := by
        funext i
        by_cases hi : i = j <;> simp [v,hi]
      have hv' : Function.update (v T) j 1 = v T := by
        funext i
        by_cases hi : i = j <;> simp [v,hi,hj]
      rw [hv,he,hv',ih,prod_insert hj]
      ring
  simpa only [v,mem_univ,ite_true] using he' univ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {I : Fin l → Finset (Fin k)} {p : Fin l → ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.block_linear (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i))
    (hl : l < k) (hmore : e396_wpure w D (l+1)) (h : Fin l → ℝ) (x : ι → ℝ) :
    D (e396_wblock x I p h) = D (e396_wblock 0 I p 1) * ∏ i, h i := by
  rw [hD.block_shift hw hI hp hl hmore]
  refine e396_wmultilinear (fun h => D (e396_wblock 0 I p h)) ?_
    (hD.block_add hw hI hp hl hmore) h
  refine hD.continuous.comp_continuous (f:=e396_wblock 0 I p) ?_
    (fun h => E396WCube.block _ h hp)
  refine continuous_pi fun S => ?_
  unfold e396_wblock e396_wsum
  have hsum : Continuous (fun h : Fin l → ℝ =>
      ∑ i, e396_wterm (I i) (e396_wunit p h i) S) := by
    refine continuous_finsetSum _ fun i _ => ?_
    unfold e396_wterm
    by_cases hi : I i ⊆ S
    · simp only [ite_eq_left hi,e396_wunit]
      exact continuous_pi fun j => by
        by_cases hj : j=p i
        · subst j
          simp
          exact continuous_apply _
        simp [Pi.single_eq_of_ne hj]
        exact continuous_const
    simpa only [ite_eq_right hi] using (continuous_const (y := (0:ι→ℝ))
      (X := Fin l → ℝ))
  exact continuous_const.add hsum
end

                   
section
open Finset

section

variable {k l : ℕ} {I J : Fin l → Finset (Fin k)}

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_part_bad (I J : Fin l → Finset (Fin k)) : Finset (Fin k) :=
  univ.filter fun a => ¬ ∃ j, a ∈ I j ∧ a ∈ J j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_part_bad_iff (a : Fin k) :
    a ∈ e396_part_bad I J ↔ ¬ ∃ j, a ∈ I j ∧ a ∈ J j := by
  rw [e396_part_bad,mem_filter,and_iff_right (mem_univ _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_part_bad_empty (hi : E396WPartition I) (hj : E396WPartition J)
    (he : e396_part_bad I J = ∅) : I = J := by
  funext j
  ext a
  have ha : a ∉ e396_part_bad I J := by simp [he]
  rw [e396_part_bad_iff,not_not] at ha
  obtain ⟨i,h1,h2⟩ := ha
  constructor
  · intro hm
    rw [(hi.cover a).unique hm h1]
    exact h2
  · intro hm
    rw [(hj.cover a).unique hm h2]
    exact h1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.relabel (hi : E396WPartition I) (σ : Equiv.Perm (Fin k)) :
    E396WPartition (fun j => (I j).map σ.toEmbedding) := by
  constructor
  · intro j
    exact (hi.pos j).map
  · intro a
    have hm (j : Fin l) : a ∈ (I j).map σ.toEmbedding ↔ σ.symm a ∈ I j := by
      exact mem_map_equiv
    simp only [hm]
    exact hi.cover _

                                                                   
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_part_swap {a b : Fin k} (ha : a ∈ e396_part_bad I J)
    (hb : b ∈ e396_part_bad I J) {j : Fin l} (hbj : b ∈ I j) (haj : a ∈ J j) :
    e396_part_bad (fun i => (I i).map (Equiv.swap a b).toEmbedding) J ⊂
      e396_part_bad I J := by
  constructor
  · intro c hc
    by_cases hca : c = a
    · exact hca.symm ▸ ha
    by_cases hcb : c = b
    · exact hcb.symm ▸ hb
    rw [e396_part_bad_iff] at hc ⊢
    rintro ⟨i,hci,hcj⟩
    exact hc ⟨i,mem_map.mpr ⟨c,hci,Equiv.swap_apply_of_ne_of_ne hca hcb⟩,hcj⟩
  · intro h
    exact (e396_part_bad_iff _).mp (h ha)
      ⟨j,mem_map.mpr ⟨b,hbj,Equiv.swap_apply_right _ _⟩,haj⟩

                                                                       
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_part_move {W : Fin l → ℕ} (hi : E396WPartition I) (hiw : ∀ i, (I i).card ≤ W i)
    (hj : E396WPartition J) (hjw : ∀ j, (J j).card ≤ W j)
    {a : Fin k} (ha : a ∈ e396_part_bad I J) {i j : Fin l} (hai : a ∈ I i) (haj : a ∈ J j)
    (h1 : J i ⊆ I i) (h2 : I j ⊆ J j) :
    ∃ K : Fin l → Finset (Fin k), E396WPartition K ∧ (∀ q, (K q).card ≤ W q) ∧
      K i = (I i).erase a ∧ K j = insert a (I j) ∧
      (∀ q, q ≠ i → q ≠ j → K q = I q) ∧ e396_part_bad K J ⊂ e396_part_bad I J := by
  have hn := (e396_part_bad_iff _).mp ha
  have hij : i ≠ j := fun h => hn ⟨j,h ▸ hai,haj⟩
  let K := fun q => if q = i then (I i).erase a else if q = j then insert a (I j) else I q
  have ki : K i = (I i).erase a := by simp [K]
  have kj : K j = insert a (I j) := by simp [K,hij.symm]
  have ko (q : Fin l) (hqi : q ≠ i) (hqj : q ≠ j) : K q = I q := by simp [K,hqi,hqj]
  have stay (b : Fin k) (hb : b ≠ a) (q : Fin l) : b ∈ K q ↔ b ∈ I q := by
    by_cases hqi : q = i
    · subst q; simp [ki,hb]
    by_cases hqj : q = j
    · subst q; simp [kj,hb]
    rw [ko _ hqi hqj]
  have hj' : a ∈ K j := by simp [kj]
  refine ⟨K,⟨?_,?_⟩,?_,ki,kj,ko,?_,?_⟩
  · intro q
    by_cases hqi : q = i
    · subst q
      obtain ⟨b,hb⟩ := hj.pos i
      have hba : b ≠ a := fun h => hn ⟨i,hai,h ▸ hb⟩
      exact ⟨b,(stay b hba i).mpr (h1 hb)⟩
    by_cases hqj : q = j
    · subst q; exact ⟨a,hj'⟩
    rw [ko _ hqi hqj]
    exact hi.pos q
  · intro b
    by_cases hb : b = a
    · subst b
      refine ⟨j,hj',?_⟩
      intro q hq
      by_contra hqj
      by_cases hqi : q = i
      · subst q; simp [ki] at hq
      rw [ko _ hqi hqj] at hq
      exact hqi ((hi.cover a).unique hq hai)
    simp only [stay b hb]
    exact hi.cover _
  · intro q
    by_cases hqi : q = i
    · subst q
      rw [ki]
      exact (card_le_card (erase_subset _ _)).trans (hiw i)
    by_cases hqj : q = j
    · subst q
      rw [kj]
      exact (card_le_card (insert_subset haj h2)).trans (hjw j)
    rw [ko _ hqi hqj]
    exact hiw q
  · intro b hb
    have hba : b ≠ a := fun h =>
      (e396_part_bad_iff _).mp hb ⟨j,h.symm ▸ hj',h.symm ▸ haj⟩
    rw [e396_part_bad_iff] at hb ⊢
    simpa only [stay b hba] using hb
  · intro h
    exact (e396_part_bad_iff _).mp (h ha) ⟨j,hj',haj⟩

end
                                                                       
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_partition_moves {k l : ℕ} (W : Fin l → ℕ)
    (f : (Fin l → Finset (Fin k)) → ℝ)
    (hs : ∀ I, E396WPartition I → (∀ j, (I j).card ≤ W j) →
      ∀ σ : Equiv.Perm (Fin k), f (fun j => (I j).map σ.toEmbedding) = f I)
    (hm : ∀ I J, E396WPartition I → (∀ j, (I j).card ≤ W j) →
      E396WPartition J → (∀ j, (J j).card ≤ W j) →
      ∀ i j a, i ≠ j → a ∈ I i → J i = (I i).erase a → J j = insert a (I j) →
        (∀ q, q ≠ i → q ≠ j → J q = I q) → f I = f J) :
    ∀ I J, E396WPartition I → (∀ j, (I j).card ≤ W j) →
      E396WPartition J → (∀ j, (J j).card ≤ W j) → f I = f J := by
  intro I J hi hiw hj hjw
  suffices hh : ∀ n : ℕ, ∀ I, E396WPartition I → (∀ i, (I i).card ≤ W i) →
      (e396_part_bad I J).card = n → f I = f J from hh _ _ hi hiw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hI hIW he
    have step (K) (hK : E396WPartition K) (hKW : ∀ q, (K q).card ≤ W q)
        (hlt : e396_part_bad K J ⊂ e396_part_bad I J) (heq : f I = f K) : f I = f J :=
      heq.trans (ih _ ((card_lt_card hlt).trans_eq he) _ hK hKW rfl)
    have swap {a b : Fin k} (ha : a ∈ e396_part_bad I J)
        (hb : b ∈ e396_part_bad I J) {j : Fin l} (hbj : b ∈ I j) (haj : a ∈ J j) :
        f I = f J := by
      exact step _ (hI.relabel (Equiv.swap a b))
        (fun q => by rw [card_map]; exact hIW q) (e396_part_swap ha hb hbj haj)
        (hs _ hI hIW _).symm
    rcases (e396_part_bad I J).eq_empty_or_nonempty with hempty|⟨a,ha⟩
    · exact congrArg f (e396_part_bad_empty hI hj hempty)
    obtain ⟨i,hai,_⟩ := hI.cover a
    obtain ⟨j,haj,_⟩ := hj.cover a
    have hij : i ≠ j := fun h => (e396_part_bad_iff _).mp ha ⟨j,h ▸ hai,haj⟩
    by_cases h1 : J i ⊆ I i
    · by_cases h2 : I j ⊆ J j
      · obtain ⟨K,hK,hKW,ki,kj,ko,hlt⟩ := e396_part_move hI hIW hj hjw ha hai haj h1 h2
        exact step _ hK hKW hlt (hm _ _ hI hIW hK hKW i j a hij hai ki kj ko)
      obtain ⟨b,hb,hb'⟩ := not_subset.mp h2
      refine swap ha ((e396_part_bad_iff b).mpr ?_) hb haj
      rintro ⟨q,hbq,hbj⟩
      exact hb' ((hI.cover b).unique hbq hb ▸ hbj)
    obtain ⟨b,hb,hb'⟩ := not_subset.mp h1
    refine swap ((e396_part_bad_iff b).mpr ?_) ha hai hb
    rintro ⟨q,hbq,hbj⟩
    exact hb' ((hj.cover b).unique hbj hb ▸ hbq)
end

                       
section
open Finset

section

variable {ι : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wblock_relabel (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) (σ : Equiv.Perm (Fin k)) :
    e396_wblock x (fun j => (I j).map σ.toEmbedding) p h =
      fun S => e396_wblock x I p h (S.map σ.symm.toEmbedding) := by
  funext S
  unfold e396_wblock e396_wsum
  refine congrArg (x + ·) (sum_congr rfl fun j _ => ?_)
  have he : (I j).map σ.toEmbedding ⊆ S ↔ I j ⊆ S.map σ.symm.toEmbedding := by
    constructor
    · intro hs a ha
      rw [mem_map_equiv]
      exact hs (mem_map.mpr ⟨a,ha,rfl⟩)
    · intro hs a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      exact mem_map_equiv.mp (hs hb)
  simp only [e396_wterm,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wblock_erase_pair (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) {i j : Fin l} (hij : i ≠ j) :
    e396_wblock x I p h = fun S =>
      e396_wrest x I p h ((univ.erase j).erase i) S +
        e396_wterm (I i) (e396_wunit p h i) S + e396_wterm (I j) (e396_wunit p h j) S := by
  funext S
  rw [e396_wblock_erase x I p h j,
    e396_wrest_erase x I p h (mem_erase.mpr ⟨hij,mem_univ i⟩)]

                                                                        
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.invariant (hD : E396WCocycle w D) (x : ι → ℝ)
    (p : Fin l → ι) (h : Fin l → ℝ) (I J : Fin l → Finset (Fin k))
    (hI : E396WPartition I) (hwI : ∀ i, (I i).card ≤ w (p i))
    (hJ : E396WPartition J) (hwJ : ∀ i, (J i).card ≤ w (p i)) :
    D (e396_wblock x I p h) = D (e396_wblock x J p h) := by
  refine e396_partition_moves (fun i => w (p i)) (fun K => D (e396_wblock x K p h))
    ?_ ?_ I J hI hwI hJ hwJ
  · intro P _ hwP σ
    rw [e396_wblock_relabel]
    exact hD.symm _ (E396WCube.block x h hwP) σ.symm
  · intro P Q hP hwP hQ hwQ i j a hij ha hi hj ho
    let T := (univ.erase j).erase i
    have hu : e396_wrest x Q p h T = e396_wrest x P p h T := by
      funext S
      unfold e396_wrest e396_wsum
      refine congrArg (x + ·) (sum_congr rfl fun q hq => ?_)
      obtain ⟨hqi,hqj,_⟩ := mem_erase.mp hq |>.imp_right mem_erase.mp
      rw [ho q hqi hqj]
    have hb : ∃ b ∈ P i, b ≠ a := by
      obtain ⟨b,hb⟩ := hQ.pos i
      rw [hi,mem_erase] at hb
      exact ⟨b,hb.2,hb.1⟩
    have hf : e396_wfree (e396_wrest x P p h T) (P i ∪ P j) := by
      intro b hmem
      rcases mem_union.mp hmem with hbi|hbj
      · exact hP.free x p h (notMem_erase i _) b hbi
      · exact hP.free x p h (by simp [T] : j ∉ T) b hbj
    have hwj : (insert a (P j)).card ≤ w (p j) := hj ▸ hwQ j
    rw [e396_wblock_erase_pair x P p h hij,e396_wblock_erase_pair x Q p h hij,hu,hi,hj]
    exact hD.transfer (E396WCube.rest x h T hwP) (e396_wdir_unit (h i) (hwP i))
      (e396_wdir_unit (h j) hwj) ha hb (hP.pos j) (hP.disjoint hij) hf

end
end

                     
section
open Finset

variable {ι : Type} [Fintype ι] {k l m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wform (a : (Fin m → ι) → ℝ) (x : ι → ℝ) :=
  (∑ q : Fin m → ι, a q * ∏ j, x (q j)) / (Nat.factorial m:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wform_continuous (a : (Fin m → ι) → ℝ) : Continuous (e396_wform a) := by
  unfold e396_wform
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_wform_sum (a : (Fin m → ι) → ℝ) (c : Finset (Fin k) → ι → ℝ) :
    e396_wdelta (e396_wform a) c =
      (∑ q, a q * e396_wdelta (fun x => ∏ j, x (q j)) c) / (Nat.factorial m:ℝ) := by
  unfold e396_wform e396_wdelta
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro S _
  ring

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_wform_aux (a : (Fin m → ι) → ℝ) (x : ι → ℝ)
    (I : Fin l → Finset (Fin k)) (p : Fin l → ι) (h : Fin l → ℝ)
    (hm : ∀ q : Fin m → ι, e396_wdelta (fun z => ∏ i, z (q i)) (e396_wblock x I p h) =
      ∑ σ : Fin m ≃ Fin l, if (∀ i, q i = p (σ i)) then ∏ j, h j else 0) :
    e396_wdelta (e396_wform a) (e396_wblock x I p h) =
      (∑ σ : Fin m ≃ Fin l, a (p ∘ σ) * ∏ j, h j) / (Nat.factorial m:ℝ) := by
  rw [e396_wdelta_wform_sum]
  simp_rw [hm, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single (p ∘ σ)]
  · simp
  · intro q _ hq
    have hu : ¬ ∀ i, q i = p (σ i) := fun hu => hq (funext hu)
    rw [ite_eq_right hu,mul_zero]
  · simp

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wform_empty (a : (Fin m → ι) → ℝ) (p : Fin l → ι) (h : Fin l → ℝ)
    (hml : m < l) :
    (∑ σ : Fin m ≃ Fin l, a (p ∘ σ) * ∏ j, h j) / (Nat.factorial m:ℝ) = 0 := by
  have he : IsEmpty (Fin m ≃ Fin l) := ⟨fun σ =>
    hml.ne (by simpa using Fintype.card_congr σ)⟩
  simp

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wform_perm (a : (Fin l → ι) → ℝ) (p : Fin l → ι) (h : Fin l → ℝ)
    (ha : ∀ σ : Equiv.Perm (Fin l), a (p ∘ σ) = a p) :
    (∑ σ : Fin l ≃ Fin l, a (p ∘ σ) * ∏ j, h j) / (Nat.factorial l:ℝ) =
      a p * ∏ j, h j := by
  simp only [ha,sum_const,card_univ,nsmul_eq_mul]
  have hc : Fintype.card (Fin l ≃ Fin l) = Nat.factorial l := by
    simpa using (Fintype.card_perm (α:=Fin l))
  rw [hc,mul_div_cancel_left₀]
  positivity
end

                      
section
open Finset

section

variable {ι : Type} [DecidableEq ι] {k l m : ℕ}

                                                                      
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchoice_missing (hm : m ≤ l) (u : Fin m → Option (Fin l))
    (hu : u ∉ Set.range (fun σ : Fin m ≃ Fin l => fun i => some (σ i))) :
    ∃ j, ∀ i, u i ≠ some j := by
  by_contra! h
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j he
    exact Option.some.inj ((hg i).symm.trans ((congrArg u he).trans (hg j)))
  have hb : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,le_antisymm
      (Fintype.card_le_of_injective g hi) ?_⟩
    simpa only [Fintype.card_fin] using hm
  let e := Equiv.ofBijective g hb
  refine hu ⟨e.symm,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  exact (hg j).symm

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wchoice (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) (S : Finset (Fin k)) :
    Option (Fin l) → ι → ℝ
  | none => x
  | some j => e396_wterm (I j) (e396_wunit p h j) S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchoice_sum (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (S : Finset (Fin k)) (a : ι) :
    e396_wblock x I p h S a = ∑ j, e396_wchoice x I p h S j a := by
  rw [Fintype.sum_option,e396_wblock,Pi.add_apply,e396_wsum,Finset.sum_apply]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchoice_cancel (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (hI : E396WPartition I) (q : Fin m → ι)
    (u : Fin m → Option (Fin l)) (j : Fin l) (hu : ∀ i, u i ≠ some j) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℝ)^(k - S.card) *
      ∏ i, e396_wchoice x I p h S (u i) (q i) = 0 := by
  obtain ⟨a,ha⟩ := hI.pos j
  let c (S : Finset (Fin k)) (_ : Unit) := ∏ i, e396_wchoice x I p h S (u i) (q i)
  have he (S : Finset (Fin k)) : c (insert a S) () = c S () := by
    apply prod_congr rfl
    intro i _
    cases hi : u i with
    | none => rfl
    | some t =>
      have hn : a ∉ I t := fun ht => hu i (hi.trans (congrArg some ((hI.cover a).unique ht ha)))
      rw [e396_wchoice,e396_wchoice,e396_wterm_avoid _ _ hn]
  change e396_wdelta (fun z => z ()) c = 0
  rw [e396_wdelta_split _ _ a]
  simp only [he,sub_self,mul_zero,sum_const_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchoice_equiv (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι)
    (h : Fin l → ℝ) (hI : E396WPartition I) (q : Fin m → ι) (σ : Fin m ≃ Fin l) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℝ)^(k - S.card) *
      ∏ i, e396_wchoice x I p h S (some (σ i)) (q i)) =
        if (∀ i, q i = p (σ i)) then ∏ j, h j else 0 := by
  rw [sum_eq_single_of_mem univ (mem_powerset.mpr (subset_refl _)),card_univ,
    Fintype.card_fin,Nat.sub_self,pow_zero,one_mul]
  · have hs (i : Fin m) : e396_wchoice x I p h univ (some (σ i)) (q i) =
        e396_wunit p h (σ i) (q i) := by
      rw [e396_wchoice,e396_wterm,ite_eq_left (subset_univ _)]
    simp only [hs]
    split
    · rename_i hq
      simp only [hq,e396_wunit,Pi.single_eq_same]
      exact Equiv.prod_comp σ h
    · rename_i hq
      push Not at hq
      obtain ⟨i,hi⟩ := hq
      exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)
  · intro S _ hs
    have hex : ∃ a : Fin k, a ∉ S := by
      by_contra! h'
      exact hs (eq_univ_of_forall h')
    obtain ⟨a,ha⟩ := hex
    obtain ⟨j,hj,_⟩ := hI.cover a
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [prod_eq_zero (mem_univ i),mul_zero]
    rw [e396_wchoice,e396_wterm_zero _ hj ha]
    rfl

                                                                           
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_monomial (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) (hI : E396WPartition I)
    (q : Fin m → ι) (hm : m ≤ l) :
    e396_wdelta (fun z => ∏ i, z (q i)) (e396_wblock x I p h) =
      ∑ σ : Fin m ≃ Fin l, if (∀ i, q i = p (σ i)) then ∏ j, h j else 0 := by
  have hp (S : Finset (Fin k)) :
      (∏ i, e396_wblock x I p h S (q i)) =
      ∑ u : Fin m → Option (Fin l), ∏ i, e396_wchoice x I p h S (u i) (q i) := by
    simp only [e396_wchoice_sum]
    exact Fintype.prod_sum (fun i j => e396_wchoice x I p h S j (q i))
  simp only [e396_wdelta,hp,mul_sum]
  rw [sum_comm]
  symm
  let e := fun σ : Fin m ≃ Fin l => fun i => some (σ i)
  have hi : Function.Injective e := by
    intro σ τ he
    exact Equiv.ext (fun i => Option.some.inj (congrFun he i))
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · intro u hu
    obtain ⟨j,hj⟩ := e396_wchoice_missing hm u hu
    exact e396_wchoice_cancel x I p h hI q u j hj
  · intro σ
    exact (e396_wchoice_equiv x I p h hI q σ).symm

end
end

                  
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k l m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_wform_more (a : (Fin m → ι) → ℝ) (x : ι → ℝ)
    (I : Fin l → Finset (Fin k)) (p : Fin l → ι) (h : Fin l → ℝ)
    (hI : E396WPartition I) (hml : m < l) :
    e396_wdelta (e396_wform a) (e396_wblock x I p h) = 0 := by
  rw [e396_wdelta_wform_aux a x I p h (fun q => e396_wdelta_monomial x I p h hI q hml.le)]
  exact e396_wform_empty a p h hml

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_wform (a : (Fin l → ι) → ℝ) (x : ι → ℝ)
    (I : Fin l → Finset (Fin k)) (p : Fin l → ι) (h : Fin l → ℝ)
    (hI : E396WPartition I) (ha : ∀ σ : Equiv.Perm (Fin l), a (p ∘ σ) = a p) :
    e396_wdelta (e396_wform a) (e396_wblock x I p h) = a p * ∏ j, h j := by
  rw [e396_wdelta_wform_aux a x I p h (fun q => e396_wdelta_monomial x I p h hI q le_rfl)]
  exact e396_wform_perm a p h ha
end

                      
section
open Finset
variable {ι : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}
    {I : Fin l → Finset (Fin k)} {p : Fin l → ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wvalue (w : ι → ℕ) (D : (Finset (Fin k) → ι → ℝ) → ℝ)
    (p : Fin l → ι) : ℝ := by
  classical
  exact if h : ∃ I : Fin l → Finset (Fin k),
      E396WPartition I ∧ ∀ j, (I j).card ≤ w (p j)
    then D (e396_wblock 0 h.choose p 1) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.value (hD : E396WCocycle w D)
    (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i)) :
    e396_wvalue w D p = D (e396_wblock 0 I p 1) := by
  classical
  have he : ∃ J : Fin l → Finset (Fin k),
      E396WPartition J ∧ ∀ j, (J j).card ≤ w (p j) := ⟨I,hI,hp⟩
  rw [e396_wvalue,dite_eq_left he]
  exact hD.invariant 0 p 1 _ _ he.choose_spec.1 he.choose_spec.2 hI hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.perm (hI : E396WPartition I) (σ : Equiv.Perm (Fin l)) :
    E396WPartition (I ∘ σ) := by
  refine ⟨fun i => hI.pos _,?_⟩
  intro a
  obtain ⟨i,hi,hu⟩ := hI.cover a
  refine ⟨σ.symm i,by simpa using hi,fun j hj => σ.injective ?_⟩
  rw [σ.apply_symm_apply]
  exact hu _ hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.value_perm (hD : E396WCocycle w D)
    (hI : E396WPartition I) (hp : ∀ i, (I i).card ≤ w (p i)) (σ : Equiv.Perm (Fin l)) :
    e396_wvalue w D (p ∘ σ) = e396_wvalue w D p := by
  have he : ∀ i, ((I ∘ σ) i).card ≤ w ((p ∘ σ) i) := fun i => hp _
  rw [hD.value (hI.perm σ) he,hD.value hI hp]
  refine congrArg D (funext fun S => ?_)
  exact congrArg ((0:ι→ℝ) + ·) (Equiv.sum_comp σ
    (fun j => e396_wterm (I j) (e396_wunit p 1 j) S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.value_form [Fintype ι] (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) (hl : l < k) (hmore : e396_wpure w D (l+1)) :
    e396_wpure w
      (fun c => D c - e396_wdelta (e396_wform (m:=l) (e396_wvalue w D)) c) l := by
  intro x I p h hI hp
  dsimp only
  rw [hD.block_linear hw hI hp hl hmore,
    e396_wdelta_wform _ _ _ _ _ hI (hD.value_perm hI hp),hD.value hI hp,sub_self]
end

                       
section
open Finset
variable {ι : Type} [Fintype ι] {k : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.partial_primitive [DecidableEq ι] (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) {m : ℕ} (hm : m ≤ k) :
    ∃ φ : (ι→ℝ)→ℝ, Continuous φ ∧ ∀ l, m ≤ l →
      e396_wpure w (fun c => D c - e396_wdelta φ c) l := by
  induction hm using Nat.decreasingInduction with
  | self => exact hD.affine hw
  | of_succ n hn ih =>
    obtain ⟨φ,hφ,hpure⟩ := ih
    let E := fun c => D c - e396_wdelta φ c
    have hE : E396WCocycle w E := hD.sub (e396_wdelta_cocycle w hφ)
    let ψ := e396_wform (m:=n) (e396_wvalue w E)
    refine ⟨fun x => φ x + ψ x,hφ.add (e396_wform_continuous _),?_⟩
    intro l hl
    have he : e396_wpure w (fun c => E c - e396_wdelta ψ c) l := by
      rcases hl.eq_or_lt with rfl|hl
      · exact hE.value_form hw hn (hpure _ le_rfl)
      intro x I p h hI hp
      dsimp only [ψ]
      rw [e396_wdelta_wform_more _ _ _ _ _ hI hl,sub_zero]
      exact hpure l hl x I p h hI hp
    intro x I p h hI hp
    dsimp only
    rw [e396_wdelta_add,← sub_sub]
    exact he x I p h hI hp

                                                                   
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.primitive (hD : E396WCocycle w D) (hw : ∀ i, 0 < w i) :
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧
      ∀ c, E396WCube w c → D c = e396_wdelta φ c := by
  classical
  obtain ⟨φ,hφ,hpure⟩ := hD.partial_primitive hw (Nat.zero_le k)
  exact ⟨φ,hφ,fun c hc => sub_eq_zero.mp
    ((hD.sub (e396_wdelta_cocycle w hφ)).reduce (fun l => hpure l (Nat.zero_le _)) hc)⟩
end

                     
section
section

variable {ι : Type} [Fintype ι] {k : ℕ} {w : ι → ℕ}

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCircleCocycle.primitive {D : (Finset (Fin k) → ι → ℝ) → AddCircle (1:ℝ)}
    (hD : E396WCircleCocycle w D) (hw : ∀ i, 0 < w i) :
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧
      ∀ c, E396WCube w c → D c = (e396_wdelta φ c : AddCircle (1:ℝ)) := by
  obtain ⟨G,hG,hg⟩ := hD.lift
  obtain ⟨φ,hφ,hp⟩ := hG.primitive hw
  exact ⟨φ,hφ,fun c hc => by rw [← hp c hc,hg c hc]⟩

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weighted_torus_primitive {τ : Type}
    (D : (Finset (Fin k) → ι → ℝ) → τ → AddCircle (1:ℝ))
    (hD : ContinuousOn D {c | E396WCube w c})
    (hs : ∀ c, E396WCube w c → ∀ σ : Equiv.Perm (Fin k),
      D (fun S => c (S.map σ.toEmbedding)) = D c)
    (hg : ∀ a c d e, E396WCube w c → E396WCube w d → E396WCube w e →
      E396WGlue a c d e → D e = D c + D d)
    (hw : ∀ i, 0 < w i) :
    ∃ φ : (ι → ℝ) → τ → ℝ, Continuous φ ∧ ∀ c, E396WCube w c →
      ∀ j, D c j = (e396_wdelta (fun x => φ x j) c : AddCircle (1:ℝ)) := by
  have hc (j : τ) : E396WCircleCocycle w (fun c => D c j) :=
    ⟨(continuous_apply j).comp_continuousOn hD,fun c h σ => congr_fun (hs c h σ) j,
      fun a c d e h₁ h₂ h₃ h₄ => congr_fun (hg a c d e h₁ h₂ h₃ h₄) j⟩
  choose φ hφ hp using fun j => (hc j).primitive hw
  exact ⟨fun x j => φ j x,continuous_pi hφ,fun c h j => hp j c h⟩

end
end

                
section
open Finset

                                                                           
                                                                      
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.CubeBundle {ι X : Type} [TopologicalSpace X] (G : E396Nil ι) (j : ℕ)
    (π : X → G.Space) (act : UnitAddCircle → X → X)
    (D : (Finset (Fin (j+1)) → X) → UnitAddCircle) : Prop
    extends E396CircleBundle π act where
  continuous : ContinuousOn D {c | π ∘ c ∈ G.cubes (j+1)}
  symm : ∀ c, π ∘ c ∈ G.cubes (j+1) → ∀ σ : Equiv.Perm (Fin (j+1)),
    D (fun S => c (S.map σ.toEmbedding)) = D c
  glue : ∀ a c d e, π ∘ c ∈ G.cubes (j+1) → π ∘ d ∈ G.cubes (j+1) →
    π ∘ e ∈ G.cubes (j+1) → (∀ S : Finset (Fin (j+1)), a ∉ S →
      c S = e S ∧ c (insert a S) = d S ∧ d (insert a S) = e (insert a S)) →
    D e = D c + D d
  equiv : ∀ c, π ∘ c ∈ G.cubes (j+1) → ∀ u : Finset (Fin (j+1)) → UnitAddCircle,
    D (fun S => act (u S) (c S)) =
      D c + ∑ S ∈ (univ : Finset (Fin (j+1))).powerset, (-1:ℤ)^(j+1-S.card) • u S

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {j : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}
    (H : G.CubeBundle j π act D)

omit [TopologicalSpace X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_section_cube {k : ℕ} {σ : (ι → ℝ) → X} (hσ : ∀ x, π (σ x) = G.proj x)
    {c : Finset (Fin k) → ι → ℝ} (hc : E396WCube G.w c) :
    π ∘ (σ ∘ c) ∈ G.cubes k :=
  ⟨c,hc,fun S => hσ (c S)⟩

include H in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.pullback {σ : (ι → ℝ) → X}
    (hs : Continuous σ) (hσ : ∀ x, π (σ x) = G.proj x) :
    E396WCircleCocycle G.w (fun c => D (σ ∘ c)) where
  continuous := H.continuous.comp (f:=fun c => σ ∘ c)
    (show Continuous _ from continuous_pi (fun i => hs.comp (continuous_apply i))).continuousOn
    (fun _ hc => e396_section_cube hσ hc)
  symm c hc τ := H.symm _ (e396_section_cube hσ hc) τ
  glue a c d e hc hd he hg := by
    refine H.glue a _ _ _ (e396_section_cube hσ hc) (e396_section_cube hσ hd)
      (e396_section_cube hσ he) ?_
    intro S h
    obtain ⟨h₁,h₂,h₃⟩ := hg S h
    exact ⟨congrArg σ h₁,congrArg σ h₂,congrArg σ h₃⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_section_delta {k : ℕ} (u : Finset (Fin k) → ℝ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℤ)^(k-S.card) • (u S:UnitAddCircle)) =
    ((∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℝ)^(k-S.card) * u S : ℝ):UnitAddCircle) := by
  let p : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change _ = p _
  rw [map_sum]
  apply sum_congr rfl
  intro S _
  rw [show (-1:ℝ)^(k-S.card) * u S = (-1:ℤ)^(k-S.card) • u S by
    simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one],map_zsmul]
  rfl

include H in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.adjust {σ : (ι → ℝ) → X}
    (hσ : ∀ x, π (σ x) = G.proj x)
    (φ : (ι → ℝ) → ℝ) {c : Finset (Fin (j+1)) → ι → ℝ} (hc : E396WCube G.w c) :
    D ((fun x => act (φ x) (σ x)) ∘ c) =
      D (σ ∘ c) + (e396_wdelta φ c : UnitAddCircle) := by
  have he := H.equiv _ (e396_section_cube hσ hc) (fun S => (φ (c S) : UnitAddCircle))
  rw [e396_section_delta (fun S => φ (c S))] at he
  exact he

include H in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.flat [CompactSpace X] [T2Space X] [Fintype ι] :
    ∃ σ : (ι → ℝ) → X, Continuous σ ∧ (∀ x, π (σ x) = G.proj x) ∧
      ∀ c, E396WCube G.w c → D (σ ∘ c) = 0 := by
  have := G.instT2
  obtain ⟨s,hs,hπ⟩ := H.toE396CircleBundle.exists_section G.proj G.continuous_proj
  obtain ⟨φ,hφ,hp⟩ := (H.pullback hs hπ).primitive G.pos
  refine ⟨fun x => act ((-φ x:ℝ):UnitAddCircle) (s x),?_,?_,?_⟩
  · exact H.action.comp (((AddCircle.continuous_mk' (1:ℝ)).comp hφ.neg).prodMk hs)
  · intro x
    rw [H.toE396CircleBundle.proj_act,hπ]
  · intro c hc
    rw [H.adjust hπ (fun x => -φ x) hc,hp c hc]
    simp only [e396_wdelta,mul_neg,sum_neg_distrib,AddCircle.coe_neg,add_neg_cancel]
end

              
section
open Finset

section

variable {ι : Type} {k r n : ℕ} {w : ι → ℕ} {c : Finset (Fin k) → ι → ℝ}

                                                                                
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.deck_translate (G : E396Nil ι) (hc : E396WCube G.w c)
    {γ : ι → ℝ} (hint : e396_intPoint γ) (hs : ∀ i, G.w i < r → γ i = 0)
    (A : Finset (Fin k)) (hA : A.card = r) :
    E396WCube G.w (fun S => if A ⊆ S then G.mul (c S) γ else c S) ∧
    ∀ S, G.proj (if A ⊆ S then G.mul (c S) γ else c S) = G.proj (c S) := by
  have hd : e396_wdir G.w A γ := fun i hi => hs i (hi.trans_eq hA)
  have he : (fun S => G.mul (c S) (e396_wterm A γ S)) =
      (fun S => if A ⊆ S then G.mul (c S) γ else c S) := by
    funext S
    unfold e396_wterm
    split
    · rfl
    · exact G.mul_zero _
  constructor
  · rw [← he]
    exact G.cubeProduct_of_poly k _ _ hc (.term hd)
  · intro S
    split
    · exact G.proj_mul_int _ hint
    · rfl

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.pad (hc : E396WCube w c) (e : Fin k ↪ Fin n) :
    E396WCube w (fun S => c (S.preimage e e.injective.injOn)) := by
  obtain ⟨h,hh,he⟩ := hc
  have hd (U : Finset (Fin k)) : e396_wdir w (U.map e) (h U) :=
    fun i hi => hh U i (by rwa [card_map] at hi)
  have hterm (S : Finset (Fin n)) :
      c (S.preimage e e.injective.injOn) =
        ∑ U, e396_wterm (U.map e) (h U) S := by
    rw [he,e396_cube_term_sum]
    simp only [e396_wterm,map_subset_iff_subset_preimage]
  simp only [hterm]
  exact E396WCube.sum _ _ (fun U _ => .term (hd U))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.scale_real (hc : E396WCube w c) (t : ℝ) :
    E396WCube w (fun S => t • c S) := by
  obtain ⟨h,hh,he⟩ := hc
  refine ⟨fun U => t • h U,?_,?_⟩
  · intro U i hi
    simp [hh U i hi]
  · intro S
    simp [he,smul_sum]

                                                                          
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_delta_padded_face (e : Fin k ↪ Fin n) (f : (ι → ℝ) → ℝ)
    (c : Finset (Fin k) → ι → ℝ) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset, if (univ.map e)ᶜ ⊆ S then
      (-1:ℝ)^(n-S.card) * f (c (S.preimage e e.injective.injOn)) else 0) = e396_wdelta f c := by
  let A := (univ.map e)ᶜ
  let E (T : Finset (Fin k)) := A ∪ T.map e
  have hinv (T : Finset (Fin k)) : (E T).preimage e e.injective.injOn = T := by
    ext i
    rw [mem_preimage]
    simp [E,A]
  have hcard (T : Finset (Fin k)) : (E T).card = (n-k) + T.card := by
    have hd : Disjoint A (T.map e) := by
      exact disjoint_left.mpr fun _ h h' =>
        (mem_compl.mp h) (map_subset_map.mpr (subset_univ T) h')
    rw [show E T = A ∪ T.map e from rfl,card_union_of_disjoint hd]
    simp [A,card_compl]
  rw [← sum_filter,e396_wdelta]
  symm
  refine sum_bij (fun T _ => E T) (fun T _ => mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),subset_union_left⟩) ?_ ?_ ?_
  · intro T _ T' _ h
    rw [← hinv T,← hinv T',h]
  · intro S hS
    have hs : A ⊆ S := (mem_filter.mp hS).2
    refine ⟨S.preimage e e.injective.injOn,mem_powerset.mpr (subset_univ _),?_⟩
    refine Subset.antisymm (union_subset hs (map_subset_iff_subset_preimage.mpr (subset_refl _))) ?_
    intro i hi
    by_cases h : i ∈ univ.map e
    · obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact mem_union_right _ (mem_map.mpr ⟨j,mem_preimage.mpr hi,rfl⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  · intro T _
    have hkn : k ≤ n := by simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective e e.injective
    rw [hinv,hcard,show n-(n-k+T.card) = k-T.card by omega]

                                                                       
                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_circle_path_zero (F : ℝ → ℝ) (hf : Continuous F)
    (h0 : F 0 = 0) (hint : ∀ t, (F t : UnitAddCircle) = 0) : F 1 = 0 := by
  have hgap (t : ℝ) (ht : F t ≠ 0) : 1 ≤ |F t| := by
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp (hint t)
    have hme : (m:ℝ) = F t := by simpa [zsmul_eq_mul] using hm
    have hm0 : m ≠ 0 := by intro h; exact ht (by rw [← hme,h]; simp)
    rw [← hme]
    exact_mod_cast (show 1 ≤ |m| by have h := abs_pos.mpr hm0; omega)
  by_contra hn
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one hf.abs.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc |F 0| |F 1| from
      ⟨by rw [h0,abs_zero]; norm_num, (by norm_num : (1:ℝ)/2 ≤ 1).trans (hgap 1 hn)⟩)
  change |F t| = 1 / 2 at ht
  have ht0 : F t ≠ 0 := abs_pos.mp (by rw [ht]; norm_num)
  linarith only [hgap t ht0,ht]

end
end

               
section
open Finset

section

variable {ι : Type} {k r : ℕ} {w : ι → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_deck_delta_mod (hr : r ≤ k) (f : (ι → ℝ) → ℝ)
    (hface : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c →
      ∀ A : Finset (Fin k), A.card = r →
      ((∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
        (-1:ℝ)^(k-S.card) * f (c S) else 0 : ℝ) : UnitAddCircle) = 0)
    (c : Finset (Fin (k-r)) → ι → ℝ) (hc : E396WCube w c) :
    (e396_wdelta f c : UnitAddCircle) = 0 := by
  let e : Fin (k-r) ↪ Fin k := Fin.castLEEmb (Nat.sub_le _ _)
  have hcard : ((univ.map e)ᶜ).card = r := by
    rw [card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  rw [← e396_delta_padded_face e f c]
  exact hface _ (hc.pad e) _ hcard

                                                                           
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_deck_delta (hr : r < k) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (hface : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c →
      ∀ A : Finset (Fin k), A.card = r →
      ((∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
        (-1:ℝ)^(k-S.card) * f (c S) else 0 : ℝ) : UnitAddCircle) = 0)
    (c : Finset (Fin (k-r)) → ι → ℝ) (hc : E396WCube w c) :
    e396_wdelta f c = 0 := by
  let F : ℝ → ℝ := fun t => e396_wdelta f (fun S => t • c S)
  have hf' : Continuous F := by unfold F e396_wdelta; fun_prop
  have h0 : F 0 = 0 := by
    unfold F
    rw [e396_wdelta_split _ _ ⟨0,by omega⟩]
    simp
  have hz := e396_circle_path_zero F hf' h0
    (fun t => e396_deck_delta_mod hr.le f hface _ (hc.scale_real t))
  simpa only [F,one_smul] using hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_deck_full (f : (ι → ℝ) → ℝ)
    (hface : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c →
      ∀ A : Finset (Fin k), A.card = k →
      ((∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
        (-1:ℝ)^(k-S.card) * f (c S) else 0 : ℝ) : UnitAddCircle) = 0)
    (x : ι → ℝ) : (f x : UnitAddCircle) = 0 := by
  have he := hface _ (.const x) univ (by simp)
  rw [sum_eq_single univ] at he
  · simpa using he
  · intro S _ hs
    exact ite_eq_right fun h => hs (Subset.antisymm (subset_univ S) h)
  · simp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_deck_delta_lift [Fintype ι] (hr : r < k)
    (g : (ι → ℝ) → UnitAddCircle) (hg : Continuous g)
    (hface : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c →
      ∀ A : Finset (Fin k), A.card = r →
      (∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
        (-1:ℤ)^(k-S.card) • g (c S) else 0) = 0) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧ (∀ x, (f x:UnitAddCircle) = g x) ∧
      ∀ c : Finset (Fin (k-r)) → ι → ℝ, E396WCube w c → e396_wdelta f c = 0 := by
  obtain ⟨f,hf,he⟩ := e396_circle_lift g hg
  refine ⟨f,hf,he,e396_deck_delta hr f hf ?_⟩
  intro c hc A hA
  let p : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  suffices hh : p (∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
      (-1:ℝ)^(k-S.card) * f (c S) else 0) = 0 from hh
  rw [map_sum,← hface c hc A hA]
  refine sum_congr rfl fun S _ => ?_
  split
  · rw [show (-1:ℝ)^(k-S.card) * f (c S) = (-1:ℤ)^(k-S.card) • f (c S) by
      simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one],map_zsmul]
    exact congrArg ((-1:ℤ)^(k-S.card) • ·) (he (c S))
  · exact p.map_zero

end
end

                 
section
open Finset

section

variable {ι X A : Type} [TopologicalSpace X] [TopologicalSpace A] [AddCommGroup A]

                                                                              
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.CubeSection (G : E396Nil ι) (k : ℕ)
    (act : A → X → X) (σ : (ι → ℝ) → X) : Prop where
  cont : Continuous σ
  action : Continuous (Function.uncurry act)
  zero : ∀ x, act 0 x = x
  add : ∀ a b x, act (a+b) x = act a (act b x)
  free : ∀ x, Function.Injective (fun a => act a x)
  fibres : ∀ x γ, e396_intPoint γ → ∃ t, act t (σ (G.mul x γ)) = σ x
  cubes : ∀ c d : Finset (Fin k) → ι → ℝ, E396WCube G.w c → E396WCube G.w d →
    (∀ S, G.proj (d S) = G.proj (c S)) → ∀ u : Finset (Fin k) → A,
    (∀ S, act (u S) (σ (d S)) = σ (c S)) →
    (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℤ)^(k-S.card) • u S) = 0

variable {G : E396Nil ι} {k r : ℕ} {act : A → X → X} {σ : (ι → ℝ) → X}
  (h : G.CubeSection k act σ) {γ δ : ι → ℝ}

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.CubeSection.shift (x γ : ι → ℝ) : A :=
  if hγ : e396_intPoint γ then (h.fibres x γ hγ).choose else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_spec (x : ι → ℝ) (hγ : e396_intPoint γ) :
    act (h.shift x γ) (σ (G.mul x γ)) = σ x := by
  rw [E396Nil.CubeSection.shift,dite_eq_left hγ]
  exact (h.fibres x γ hγ).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_law (x : ι → ℝ)
    (hγ : e396_intPoint γ) (hδ : e396_intPoint δ) :
    h.shift x γ + h.shift (G.mul x γ) δ = h.shift x (G.mul γ δ) := by
  apply h.free (σ (G.mul x (G.mul γ δ)))
  dsimp only
  rw [h.add,h.shift_spec _ (G.int_mul hγ hδ),← G.assoc,h.shift_spec _ hδ,h.shift_spec _ hγ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_continuous [CompactSpace A] [T2Space X]
    (hγ : e396_intPoint γ) : Continuous (fun x => h.shift x γ) := by
  apply continuous_of_isClosed_graph
  have he : Function.graph (fun x => h.shift x γ) =
      {z : (ι → ℝ) × A | act z.2 (σ (G.mul z.1 γ)) = σ z.1} := by
    ext z
    change h.shift z.1 γ = z.2 ↔ act z.2 (σ (G.mul z.1 γ)) = σ z.1
    rw [← h.shift_spec z.1 hγ]
    exact (h.free _).eq_iff.symm.trans (eq_comm)
  rw [he]
  exact isClosed_eq (h.action.comp (continuous_snd.prodMk
    (h.cont.comp (G.continuous_mul.comp (continuous_fst.prodMk continuous_const)))))
    (h.cont.comp continuous_fst)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_discrete [CompactSpace A] [T2Space X]
    {F : Type} [TopologicalSpace F] [DiscreteTopology F] {φ : A → F} (hφ : Continuous φ)
    (hγ : e396_intPoint γ) (x : ι → ℝ) : φ (h.shift x γ) = φ (h.shift 0 γ) :=
  ((IsLocallyConstant.iff_continuous _).mpr
    (hφ.comp (h.shift_continuous hγ))).apply_eq_of_preconnectedSpace x 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_face (hγ : e396_intPoint γ)
    (hs : ∀ i, G.w i < r → γ i = 0)
    (c : Finset (Fin k) → ι → ℝ) (hc : E396WCube G.w c)
    (U : Finset (Fin k)) (hU : U.card = r) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, if U ⊆ S then
      (-1:ℤ)^(k-S.card) • h.shift (c S) γ else 0) = 0 := by
  obtain ⟨hd,hp⟩ := G.deck_translate hc hγ hs U hU
  have he := h.cubes _ _ hc hd hp (fun S => if U ⊆ S then h.shift (c S) γ else 0) (by
    intro S
    split
    · exact h.shift_spec _ hγ
    · exact h.zero _)
  simpa only [smul_ite,smul_zero] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_lift [Fintype ι] [CompactSpace A] [T2Space X]
    (χ : A →+ UnitAddCircle) (hχ : Continuous χ)
    (hγ : e396_intPoint γ) (hs : ∀ i, G.w i < r → γ i = 0) (hr : r < k) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧ (∀ x, (f x:UnitAddCircle) = χ (h.shift x γ)) ∧
      ∀ c : Finset (Fin (k-r)) → ι → ℝ, E396WCube G.w c → e396_wdelta f c = 0 := by
  apply e396_deck_delta_lift hr _ (hχ.comp (h.shift_continuous hγ))
  intro c hc U hU
  simpa only [map_sum,apply_ite χ,Function.comp_apply,map_zsmul,map_zero] using
    congrArg χ (h.shift_face hγ hs c hc U hU)

end
end

                    
section
open Finset Function Polynomial

noncomputable section

                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ff_poly (a : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => e396_ff_poly a n * (X * C a - C (n:ℝ)) * C ((n+1:ℝ)⁻¹)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ff_poly_eval (a t : ℝ) (n : ℕ) :
    (e396_ff_poly a n).eval t = e396_ff (t*a) n := by
  induction n with
  | zero => simp [e396_ff_poly,e396_ff]
  | succ n ih =>
    rw [e396_ff_poly,eval_mul,eval_mul,ih,eval_sub,eval_mul,eval_X,eval_C,eval_C,eval_C,
      e396_ff,div_eq_mul_inv]

variable {ι : Type} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_real_newton (f : (ι → ℝ) → ℝ) (h : ι → ℝ) (d : ℕ)
    (x : ι → ℝ) (a : ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (d+1), e396_ff_poly a j * C ((e396_ND (fun z => z+h))^[j] f x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_real_newton_eval (f : (ι → ℝ) → ℝ) (h : ι → ℝ) (d : ℕ)
    (x : ι → ℝ) (a t : ℝ) :
    (e396_real_newton f h d x a).eval t =
      e396_newton (fun z => z+h) f d 0 x (t*a) := by
  simp only [e396_real_newton,eval_finsetSum,eval_mul,e396_ff_poly_eval,eval_C,
    e396_newton,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_translate {h : ι → ℝ}
    (hvan : ∀ z, (e396_ND (fun y => y+h))^[d+1] f z = 0)
    (x : ι → ℝ) (n : ℤ) :
    e396_newton (fun z => z+h) f d 0 x n = f (x + (n:ℝ) • h) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp [e396_newton_zero]
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,e396_newton_step hvan,ih,add_smul,one_smul,
      (add_assoc),add_comm h]
  | pred n ih =>
    have hu := e396_newton_step hvan (x - h) ((-↑n - 1 : ℤ) : ℝ)
    rw [show ((-↑n - 1 : ℤ) : ℝ)+1 = ((-↑n:ℤ):ℝ) by push_cast; ring, ih, sub_add_cancel] at hu
    rw [← hu,Int.cast_sub,Int.cast_one,sub_smul,one_smul]
    congr 1
    abel


                                                                     
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_real_newton_line (hf : Continuous f) (h : ι → ℝ)
    (hvan : ∀ u : ι → ℝ, ∀ z, (e396_ND (fun y => y+u))^[d+1] f z = 0)
    (x : ι → ℝ) (t : ℝ) :
    f (x + t • h) = e396_newton (fun z => z+h) f d 0 x t := by
  let P := e396_real_newton f h d x 1
  have he (r : ℝ) : P.eval r = e396_newton (fun z => z+h) f d 0 x r := by
    unfold P
    rw [e396_real_newton_eval,mul_one]
  rw [← he]
  suffices hh : (fun r : ℝ => f (x + r • h)) = (fun r : ℝ => P.eval r) from
    congrFun hh t
  refine Continuous.ext_on (Rat.denseRange_cast (𝕜:=ℝ))
    (hf.comp (continuous_const.add (continuous_id.smul continuous_const))) P.continuous ?_
  rintro _ ⟨q,rfl⟩
  let a := (q.den : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr q.den_pos
  let u := a⁻¹ • h
  let Q := e396_real_newton f u d x a
  have heq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Int.cast_injective (α:=ℝ)))
    rintro _ ⟨n,rfl⟩
    change P.eval (n:ℝ) = Q.eval (n:ℝ)
    unfold Q
    rw [he,e396_newton_translate (hvan h),e396_real_newton_eval,
      show (n:ℝ)*a = ((n*q.den:ℤ):ℝ) by unfold a; push_cast; rfl,
      e396_newton_translate (hvan u)]
    rw [show ((n*q.den:ℤ):ℝ) = (n:ℝ)*a by unfold a; push_cast; rfl]
    unfold u
    rw [smul_smul,mul_inv_cancel_right₀ ha.ne']
  change f (x + (q:ℝ) • h) = P.eval (q:ℝ)
  rw [heq]
  unfold Q
  rw [e396_real_newton_eval,show (q:ℝ)*a = (q.num:ℝ) by
        rw [Rat.cast_def]; exact div_mul_cancel₀ _ ha.ne',
      e396_newton_translate (hvan u)]
  unfold u
  rw [smul_smul,Rat.cast_def,div_eq_mul_inv]

end
end

                        
section
open Finset Function

variable {ι : Type} {k d r : ℕ} {w : ι → ℕ} {f : (ι → ℝ) → ℝ}

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396WDiff (w : ι → ℕ) (k : ℕ) (f : (ι → ℝ) → ℝ) :=
  ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c → e396_wdelta f c = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.wdelta {rat : Bool} (hf : E396WPoly rat w d f) (hdk : d < k)
    {c : Finset (Fin k) → ι → ℝ} (hc : E396WCube w c) : e396_wdelta f c = 0 :=
  (hf.evalCube hc).delta_zero () hdk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.zero (hf : E396WDiff w 0 f) (x : ι → ℝ) : f x = 0 := by
  simpa [e396_wdelta] using hf _ (.const x)

                                                                     
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.diff (hf : E396WDiff w k f) (h : ι → ℝ)
    (hh : ∀ i, w i < r → h i = 0) :
    E396WDiff w (k-r) (e396_ND (fun x => x+h) f) := by
  intro c hc
  let e := Fin.castLEEmb (Nat.sub_le k r)
  let A := (univ.map e)ᶜ
  have ha : A.card ≤ r := by
    simp only [A,card_compl,card_map,card_univ,Fintype.card_fin]
    omega
  have hu : e396_wdir w A h := fun i hi => hh i (hi.trans_le ha)
  have he := hc.pad e
  have hz := hf _ (he.add (.term hu))
  have hz' := hf _ he
  rw [← e396_delta_padded_face e]
  refine Eq.trans ?_ (show _ = 0 from (congrArg₂ (· - ·) hz hz').trans (sub_self _))
  unfold e396_wdelta
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  simp only [e396_wterm,e396_ND,A]
  by_cases hs : A ⊆ S
  · simp only [A] at hs
    simp only [hs,ite_true,mul_sub]
  · simp only [A] at hs
    simp only [ite_eq_right hs,add_zero,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.iterate (hf : E396WDiff w k f) (h : ι → ℝ)
    (hh : ∀ i, w i < r → h i = 0) (j : ℕ) :
    E396WDiff w (k-r*j) ((e396_ND (fun x => x+h))^[j] f) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [iterate_succ_apply',Nat.mul_succ,← Nat.sub_sub]
    exact ih.diff h hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.iterate_zero (hf : E396WDiff w k f) (hw : ∀ i, 0 < w i)
    (h x : ι → ℝ) : (e396_ND (fun y => y+h))^[k] f x = 0 := by
  have hu := hf.iterate (r:=1) h (fun i hi => by have := hw i; omega) k
  rw [one_mul,Nat.sub_self] at hu
  exact hu.zero x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.newton (hf : E396WDiff w (d+1) f) (hw : ∀ i, 0 < w i)
    (hfc : Continuous f) (h x : ι → ℝ) (t : ℝ) :
    f (x+t • h) = ∑ j ∈ range (d+1), e396_ff t j * (e396_ND (fun y => y+h))^[j] f x :=
  e396_real_newton_line hfc h (hf.iterate_zero hw) x t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_continuous_iterated_diff (hf : Continuous f) (h : ι → ℝ) (j : ℕ) :
    Continuous ((e396_ND (fun y => y+h))^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [iterate_succ_apply']
    exact (ih.comp (continuous_id.add continuous_const)).sub ih
end

                       
section
open Finset Function

variable {ι : Type} {k d : ℕ} {w : ι → ℕ} {f : (ι → ℝ) → ℝ}

section
variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_coord_mask (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ s then x i else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_coord_mask_map (w : ι → ℕ) (s : Finset ι) :
    E396WMap false w w (e396_coord_mask s) := by
  intro i
  by_cases hi : i ∈ s
  · simp only [e396_coord_mask,hi,ite_true]
    exact .var i
  · simp only [e396_coord_mask,ite_eq_right hi]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_coord_mask_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (x : ι → ℝ) :
    e396_coord_mask (insert i s) x = e396_coord_mask s x + x i • Pi.single i 1 := by
  funext j
  by_cases he : j = i
  · subst j
    simp [e396_coord_mask,hi]
  · simp [e396_coord_mask,he]

                                                                
                                                                    
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.mask_poly (hf : E396WDiff w (d+1) f)
    (hw : ∀ i, 0 < w i) (hfc : Continuous f)
    (ih : ∀ j < d+1, ∀ g, Continuous g → E396WDiff w j g → E396APoly w (j-1) g)
    (s : Finset ι) : E396APoly w d (fun x => f (e396_coord_mask s x)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (x : ι → ℝ) : e396_coord_mask ∅ x = 0 := by ext; simp [e396_coord_mask]
    simp only [he]
    exact .num _
  | @insert i s hi hs =>
    let u : ι → ℝ := Pi.single i 1
    let D (j : ℕ) := (e396_ND (fun z => z+u))^[j] f
    have hu : ∀ a, w a < w i → u a = 0 := by
      intro a ha
      have hne : a ≠ i := fun e => (ne_of_lt ha) (congrArg w e)
      simp [u,hne]
    have he (x : ι → ℝ) : f (e396_coord_mask (insert i s) x) =
        ∑ j ∈ range (d+1), e396_ff (x i) j * D j (e396_coord_mask s x) := by
      rw [e396_coord_mask_insert hi]
      exact hf.newton hw hfc u _ _
    simp only [he]
    apply E396WPoly.sum _ (fun j x => e396_ff (x i) j * D j (e396_coord_mask s x))
    intro j _
    by_cases hj : j = 0
    · subst j
      simpa only [D,iterate_zero_apply,e396_ff,one_mul] using hs
    have hdiff : E396WDiff w (d+1-w i*j) (D j) := hf.iterate u hu _
    by_cases hl : d+1 ≤ w i*j
    · rw [Nat.sub_eq_zero_of_le hl] at hdiff
      simp only [hdiff.zero,mul_zero]
      exact .zero
    have hp : 0 < w i*j := Nat.mul_pos (hw i) (Nat.pos_of_ne_zero hj)
    have hd := ih (d+1-w i*j) (by omega) (D j) (e396_continuous_iterated_diff hfc u j) hdiff
    have hb := (E396WPoly.var (rat:=false) (w:=w) i).ff j
    exact .mono (hb.mul (hd.comp (e396_coord_mask_map w s))) (by omega)

end

                                                                     
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WDiff.poly [Fintype ι] (hf : E396WDiff w k f)
    (hw : ∀ i, 0 < w i) (hfc : Continuous f) : E396APoly w (k-1) f := by
  classical
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show f = (fun _ => 0) from funext hf.zero]
      exact .zero
    | succ d =>
      have hmask := hf.mask_poly hw hfc (fun j hj _ hg hd => ih j hj hd hg) univ
      have he (x : ι → ℝ) : e396_coord_mask univ x = x := by ext; simp [e396_coord_mask]
      simpa only [he,Nat.add_sub_cancel] using hmask

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_poly [Fintype ι] (hw : ∀ i, 0 < w i) (hk : 0 < k)
    (hf : Continuous f)
    (h : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube w c → e396_wdelta f c = 0) :
    E396APoly w (k-1) f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact E396WDiff.poly h hw hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_iff_poly [Fintype ι] (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    (Continuous f ∧ ∀ c : Finset (Fin k) → ι → ℝ,
      E396WCube w c → e396_wdelta f c = 0) ↔ E396APoly w (k-1) f :=
  ⟨fun h => e396_wdelta_poly hw hk h.1 h.2, fun h =>
    ⟨h.continuous,fun _ hc => h.wdelta (by omega) hc⟩⟩
end

                    
section
open Finset

section

variable {ι : Type} [Fintype ι] {k r j : ℕ}

                                                                       
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.deck_poly (G : E396Nil ι) (hr : r < k)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (hface : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube G.w c →
      ∀ A : Finset (Fin k), A.card = r →
      ((∑ S ∈ (univ : Finset (Fin k)).powerset, if A ⊆ S then
        (-1:ℝ)^(k-S.card) * f (c S) else 0 : ℝ) : UnitAddCircle) = 0) :
    E396APoly G.w (k-r-1) f :=
  e396_wdelta_poly G.pos (Nat.sub_pos_of_lt hr) hf (e396_deck_delta hr f hf hface)

variable {G : E396Nil ι} {X A : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace A] [CompactSpace A] [AddCommGroup A]
    {act : A → X → X} {σ : (ι → ℝ) → X} (h : G.CubeSection (j+1) act σ)

                                                                     
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.CubeSection.deck
    (hb : ∀ i, G.w i ≤ j) (χ : A →+ UnitAddCircle) (hχ : Continuous χ) : G.Deck j where
  bound := hb
  shift x γ := χ (h.shift x γ)
  law x _ _ hγ hδ := by rw [← map_add,h.shift_law x hγ hδ]
  lift i γ hγ hs := by
    have hr : G.w i < j+1 := Nat.lt_succ_of_le (hb i)
    obtain ⟨f,hf,he,hd⟩ := h.shift_lift χ hχ hγ hs hr
    refine ⟨f,?_,he⟩
    rw [show j-G.w i = j+1-G.w i-1 by omega]
    exact e396_wdelta_poly G.pos (Nat.sub_pos_of_lt hr) hf hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.central
    (hb : ∀ i, G.w i ≤ j) (χ : A →+ UnitAddCircle) (hχ : Continuous χ) :
    ∃ U : G.Central j, ∃ b, E396APoly G.w j b ∧
      ∀ x y, e396_intPoint y → (U.C x y:UnitAddCircle) =
        χ (h.shift x y) + (b x:UnitAddCircle) - (b (G.mul x y):UnitAddCircle) :=
  (h.deck hb χ hχ).central

end

section

variable {ι X A : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace A] [CompactSpace A] [AddCommGroup A] {k : ℕ} {G : E396Nil ι}
    {act : A → X → X} {σ : (ι → ℝ) → X} (h : G.CubeSection k act σ)

                                                                  
                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeSection.shift_discrete_law
    {F : Type} [TopologicalSpace F] [DiscreteTopology F] [AddCommGroup F]
    (φ : A →+ F) (hφ : Continuous φ) {γ δ : ι → ℝ}
    (hγ : e396_intPoint γ) (hδ : e396_intPoint δ) :
    φ (h.shift 0 (G.mul γ δ)) = φ (h.shift 0 γ) + φ (h.shift 0 δ) := by
  rw [← h.shift_law 0 hγ hδ,map_add,h.shift_discrete hφ hδ]

end
end

               
section
open Finset

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {j : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.cubeSection (H : G.CubeBundle j π act D)
    {σ : (ι → ℝ) → X} (hs : Continuous σ) (hπ : ∀ x, π (σ x) = G.proj x)
    (hd : ∀ c, E396WCube G.w c → D (σ ∘ c) = 0) : G.CubeSection (j+1) act σ where
  cont := hs
  action := H.action
  zero := H.zero
  add := H.add
  free := H.free
  fibres x γ hγ := (H.fibre _ _).mp (by rw [hπ,hπ,G.proj_mul_int _ hγ])
  cubes c d hc hd' _ u hu := by
    have he := H.equiv _ (e396_section_cube hπ hd') u
    rw [show (fun S => act (u S) ((σ ∘ d) S)) = σ ∘ c from funext hu,
      hd c hc,hd d hd',zero_add] at he
    exact he.symm

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Central.Chart (U : G.Central j) (π : X → G.Space)
    (act : UnitAddCircle → X → X) (D : (Finset (Fin (j+1)) → X) → UnitAddCircle)
    (σ : (ι → ℝ) → X) : Prop where
  bundle : G.CubeBundle j π act D
  cont : Continuous σ
  proj : ∀ x, π (σ x) = G.proj x
  flat : ∀ c, E396WCube G.w c → D (σ ∘ c) = 0
  lattice : ∀ x y, e396_intPoint y → act (U.C x y) (σ (G.mul x y)) = σ x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.central_chart [CompactSpace X] [T2Space X] [Fintype ι]
    (H : G.CubeBundle j π act D) (hw : ∀ i, G.w i ≤ j) :
    ∃ U : G.Central j, ∃ σ, U.Chart π act D σ := by
  obtain ⟨s,hs,hπ,hflat⟩ := H.flat
  have E := H.cubeSection hs hπ hflat
  obtain ⟨U,b,hb,htrans⟩ := E.central hw (AddMonoidHom.id _) continuous_id
  let σ (x : ι → ℝ) := act (b x) (s x)
  refine ⟨U,σ,H,?_,?_,?_,?_⟩
  · exact H.action.comp (((AddCircle.continuous_mk' (1:ℝ)).comp hb.continuous).prodMk hs)
  · intro x
    unfold σ
    rw [H.toE396CircleBundle.proj_act,hπ]
  · intro c hc
    unfold σ
    rw [H.adjust hπ b hc,hflat c hc,hb.wdelta (by omega) hc,zero_add]
    rfl
  · intro x y hy
    unfold σ
    rw [← H.add,htrans _ _ hy,sub_add_cancel,add_comm]
    exact (H.add _ _ _).trans (congrArg (act (b x)) (E.shift_spec x hy))
end
