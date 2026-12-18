import Conjectures.Erdos.P389.Part024


                 
section
open Function

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {j : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}
    {U : G.Central j} {σ : (ι → ℝ) → X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.eq_iff (H : U.Chart π act D σ) (hj : 1 ≤ j)
    (x y : ι → ℝ) (t s : ℝ) :
    act t (σ x) = act s (σ y) ↔
      (U.extend hj).proj (Option.elim · t x) = (U.extend hj).proj (Option.elim · s y) := by
  rw [U.extend_proj_eq]
  have he (z) (hz : e396_intPoint z) : act t (σ x) = act s (σ (G.mul x z)) ↔
      ((s-t-U.C x z:ℝ):UnitAddCircle) = 0 := by
    conv_lhs => lhs; rw [← H.lattice x z hz,← H.bundle.add]
    rw [(H.bundle.free _).eq_iff,AddCircle.coe_sub,AddCircle.coe_sub,sub_eq_zero,
      sub_eq_iff_eq_add',eq_comm]
  constructor
  · intro h
    have hp := congrArg π h
    rw [H.bundle.toE396CircleBundle.proj_act,H.bundle.toE396CircleBundle.proj_act,
      H.proj,H.proj] at hp
    obtain ⟨z,hz,rfl⟩ := (G.proj_eq_mul _ _).mp hp
    exact ⟨z,hz,rfl,(he z hz).mp h⟩
  · rintro ⟨z,hz,rfl,h⟩
    exact (he z hz).mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.coord_eq (H : U.Chart π act D σ) (hj : 1 ≤ j)
    (u v : Option ι → ℝ) :
    act (u none) (σ (u ∘ some)) = act (v none) (σ (v ∘ some)) ↔
      (U.extend hj).proj u = (U.extend hj).proj v := by
  have he (a : Option ι → ℝ) : (Option.elim · (a none) (a ∘ some)) = a := by
    funext i; cases i <;> rfl
  rw [H.eq_iff hj,he,he]

                                                                   
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.descend [Finite ι] [T2Space X]
    (H : U.Chart π act D σ) (hj : 1 ≤ j) :
    ∃ F : (U.extend hj).Space ≃ₜ X,
      ∀ u, F ((U.extend hj).proj u) = act (u none) (σ (u ∘ some)) := by
  let G' := U.extend hj
  let f : G'.Space → X := Quotient.lift
    (fun u : Option ι → ℝ => act (u none) (σ (u ∘ some)))
    (fun u v h => (H.coord_eq hj u v).mpr ((G'.proj_eq u v).mpr h))
  have hc : Continuous f := by
    apply G'.quotient_proj.continuous_iff.mpr
    exact H.bundle.action.comp
      (((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply none)).prodMk
        (H.cont.comp (continuous_pi (fun i => continuous_apply (some i)))))
  have hb : Bijective f := by
    constructor
    · intro a b h
      obtain ⟨u,rfl⟩ := G'.proj_surjective a
      obtain ⟨v,rfl⟩ := G'.proj_surjective b
      exact (H.coord_eq hj u v).mp h
    · intro y
      obtain ⟨x,hx⟩ := G.proj_surjective (π y)
      obtain ⟨a,ha⟩ := (H.bundle.fibre _ _).mp ((H.proj x).trans hx)
      obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective a
      exact ⟨G'.proj (Option.elim · s x),ha⟩
  have := G'.instCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc,
    fun _ => rfl⟩
end

               
section
open Finset Function

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_bundle_small {X : Type} {k : ℕ} (D : (Finset (Fin k) → X) → UnitAddCircle)
    (z : ℤ → X) (ε : ℝ) : Prop :=
  ∀ x : ℤ, ∀ h : Fin k → ℤ, ‖D (fun S => z (x + ∑ i ∈ S, h i))‖ ≤ ε

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {j P : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}
    {U : G.Central j} {σ : (ι → ℝ) → X}
    {g : ℝ → ι → ℝ} {z : ℤ → X} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.phase (H : U.Chart π act D σ)
    (hg : G.Seq g) (hz : ∀ n : ℤ, π (z n) = G.proj (g n)) (hp : Periodic z (P:ℤ))
    (hd : e396_bundle_small D z ε) :
    ∃ f : ℤ → UnitAddCircle, (∀ n, act (f n) (σ (g n)) = z n) ∧
      (∀ n : ℤ, f (n+P) - f n = (U.C (g n) (G.mul (G.inv (g n)) (g (n+P:ℤ))) : UnitAddCircle)) ∧
      e396_torus_small (j+1) f ε := by
  choose f hf using fun n : ℤ => (H.bundle.fibre (σ (g n)) (z n)).mp
    ((H.proj _).trans (hz n).symm)
  refine ⟨f,hf,?_,?_⟩
  · intro n
    let u := G.mul (G.inv (g n)) (g (n+P:ℤ))
    have hu : e396_intPoint u := (G.proj_eq_iff _ _).mp (by rw [← hz,← hz,hp n])
    have he := H.lattice (g n) u hu
    rw [show G.mul (g n) u = _ from G.mul_inv_cancel _ _] at he
    rw [sub_eq_iff_eq_add']
    apply H.bundle.free (σ (g (n+P:ℤ)))
    dsimp only
    rw [H.bundle.add,he,hf,hf,hp n]
  · intro x h
    let m (S : Finset (Fin (j+1))) := x + ∑ i ∈ S, h i
    let c (S : Finset (Fin (j+1))) := g (m S)
    have hc : E396WCube G.w c := by
      simpa only [c,m,Int.cast_add,Int.cast_sum] using hg.weighted x (fun i => (h i:ℝ))
    have he := H.bundle.equiv _ (e396_section_cube H.proj hc) (f ∘ m)
    have hh : (fun S => act ((f ∘ m) S) ((σ ∘ c) S)) = fun S => z (m S) := funext fun _ => hf _
    rw [hh,H.flat c hc,zero_add,powerset_univ] at he
    change ‖∑ S, (-1:ℤ)^(j+1-S.card) • (f ∘ m) S‖ ≤ ε
    rw [← he]
    exact hd x h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.lift (H : U.Chart π act D σ) (hj : 1 ≤ j)
    (F : (U.extend hj).Space → X)
    (hF : ∀ u, F ((U.extend hj).proj u) = act (u none) (σ (u ∘ some)))
    (hP : 0 < P) (hε : 3*ε < 1)
    (hg : G.Seq g) (hz : ∀ n : ℤ, π (z n) = G.proj (g n)) (hp : Periodic z (P:ℤ))
    (hd : e396_bundle_small D z ε) :
    ∃ g' : ℝ → Option ι → ℝ, (U.extend hj).Seq g' ∧
      (∀ r, g' r ∘ some = g r) ∧
      Periodic (fun n : ℤ => (U.extend hj).proj (g' n)) (P:ℤ) ∧
      ∀ n : ℤ, ∃ a : UnitAddCircle, ‖a‖ ≤ ε ∧
        act a (F ((U.extend hj).proj (g' n))) = z n := by
  obtain ⟨f,hf,hinc,hsmall⟩ := H.phase hg hz hp hd
  have hper (n : ℤ) : G.proj (g (n+P:ℤ)) = G.proj (g n) := by rw [← hz,← hz,hp n]
  obtain ⟨p,_,he,hseq,hp'⟩ := U.periodic_correction hj hP hg hper hinc hε hsmall
  refine ⟨_,hseq,fun _ => rfl,hp',fun n => ⟨_,he n,?_⟩⟩
  rw [hF]
  change act (f n - (↑(p.eval (n:ℝ)):UnitAddCircle))
    (act (↑(p.eval (n:ℝ))) (σ (g n))) = z n
  rw [← H.bundle.add,sub_add_cancel,hf]
end

              
section
open Finset Function

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {j : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}
    {U : G.Central j} {σ : (ι → ℝ) → X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.Chart.cubes (H : U.Chart π act D σ) (hj : 1 ≤ j)
    (F : (U.extend hj).Space → X)
    (hF : ∀ u, F ((U.extend hj).proj u) = act (u none) (σ (u ∘ some)))
    (y : Finset (Fin (j+1)) → (U.extend hj).Space)
    (hy : y ∈ (U.extend hj).cubes (j+1)) :
    π ∘ (F ∘ y) ∈ G.cubes (j+1) ∧ D (F ∘ y) = 0 := by
  obtain ⟨c,hc,hval⟩ := hy
  let d := fun S => c S ∘ some
  have hd : E396WCube G.w d := E396WCube.of_coord fun i => hc.single_coord (some i)
  have he : F ∘ y = fun S => act (c S none) (σ (d S)) := by
    funext S
    rw [comp_apply,hval,hF]
  rw [he]
  refine ⟨⟨d,hd,?_⟩,?_⟩
  · intro S
    rw [comp_apply,H.bundle.toE396CircleBundle.proj_act,H.proj]
  have h := H.bundle.equiv _ (e396_section_cube H.proj hd) (fun S => (c S none:UnitAddCircle))
  have hz : e396_wdelta (fun z => z none) c = 0 :=
    hc.delta_zero none (by rw [U.extend_w_none]; omega)
  rw [H.flat d hd,zero_add,e396_section_delta (fun S => c S none)] at h
  exact h.trans (congrArg (fun t : ℝ => (t:UnitAddCircle)) hz)

                                                                        
                                                                       
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.lift [CompactSpace X] [T2Space X] [Fintype ι]
    (H : G.CubeBundle j π act D) (hw : ∀ i, G.w i ≤ j) (hj : 1 ≤ j) :
    ∃ G' : E396Nil (Option ι), (∀ i, G'.w i ≤ j) ∧
      ∃ F : G'.Space ≃ₜ X,
        (∀ u, π (F (G'.proj u)) = G.proj (u ∘ some)) ∧
        (∀ y ∈ G'.cubes (j+1), π ∘ (F ∘ y) ∈ G.cubes (j+1) ∧ D (F ∘ y) = 0) ∧
        ∀ {P : ℕ} {ε : ℝ} {g : ℝ → ι → ℝ} {z : ℤ → X}, 0 < P → 3*ε < 1 →
          G.Seq g → (∀ n : ℤ, π (z n) = G.proj (g n)) → Periodic z (P:ℤ) →
          e396_bundle_small D z ε →
          ∃ g' : ℝ → Option ι → ℝ, G'.Seq g' ∧ (∀ r, g' r ∘ some = g r) ∧
            Periodic (fun n : ℤ => G'.proj (g' n)) (P:ℤ) ∧
            ∀ n : ℤ, ∃ a : UnitAddCircle, ‖a‖ ≤ ε ∧ act a (F (G'.proj (g' n))) = z n := by
  obtain ⟨U,σ,hσ⟩ := H.central_chart hw
  obtain ⟨F,hF⟩ := hσ.descend hj
  refine ⟨U.extend hj,?_,F,?_,hσ.cubes hj F hF,?_⟩
  · rintro (_|i)
    · exact le_rfl
    · exact hw i
  · intro u
    rw [hF,H.toE396CircleBundle.proj_act,hσ.proj]
  · intro P ε g z hP hε hg hz hp hd
    exact hσ.lift hj F hF hP hε hg hz hp hd
end

                
section
open Finset Function

variable {ι X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396CircleBundle.small_action {B : Type} [TopologicalSpace B]
    {π : X → B} {act : UnitAddCircle → X → X}
    (H : E396CircleBundle π act) (f : X → Y) (hf : Continuous f)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε < 1 ∧ ∀ a : UnitAddCircle, ‖a‖ ≤ ε →
      ∀ x, dist (f (act a x)) (f x) < η := by
  let S := {z : UnitAddCircle × X | η ≤ dist (f (act z.1 z.2)) (f z.2)}
  have hs : IsClosed S := isClosed_le continuous_const
    ((hf.comp H.action).dist (hf.comp continuous_snd))
  have hz : (0 : UnitAddCircle) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨a,x⟩,ha,h₀⟩
    change a = 0 at h₀
    change η ≤ dist (f (act a x)) (f x) at ha
    rw [h₀,H.zero,dist_self] at ha
    exact hη.not_ge ha
  obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace _ hs).isOpen_compl _ hz
  refine ⟨min (δ/2) (1/4),by positivity,by linarith [min_le_right (δ/2) (1/4:ℝ)],?_⟩
  intro a ha x
  by_contra! h
  have ha' : a ∈ Metric.ball (0:UnitAddCircle) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [min_le_left (δ/2) (1/4:ℝ)]
  exact hh ha' ⟨(a,x),h,rfl⟩

                                                                 
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.approx [T2Space X] [Fintype ι]
    {G : E396Nil ι} {j : ℕ} {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (j+1)) → X) → UnitAddCircle}
    (H : G.CubeBundle j π act D) (hw : ∀ i, G.w i ≤ j) (hj : 1 ≤ j) :
    ∃ G' : E396Nil (Option ι), (∀ i, G'.w i ≤ j) ∧ ∃ F : G'.Space ≃ₜ X,
      ∀ f : X → Y, Continuous f → ∀ η : ℝ, 0 < η →
        ∃ ε : ℝ, 0 < ε ∧
        ∀ {P : ℕ} {g : ℝ → ι → ℝ} {z : ℤ → X}, 0 < P →
          G.Seq g → (∀ n : ℤ, π (z n) = G.proj (g n)) → Periodic z (P:ℤ) →
          e396_bundle_small D z ε →
          ∃ g' : ℝ → Option ι → ℝ, G'.Seq g' ∧ (∀ r, g' r ∘ some = g r) ∧
            Periodic (fun n : ℤ => G'.proj (g' n)) (P:ℤ) ∧
            ∀ n : ℤ, dist (f (z n)) ((f ∘ F) (G'.proj (g' n))) < η := by
  obtain ⟨G',hw',F,_,_,hlift⟩ := H.lift hw hj
  refine ⟨G',hw',F,?_⟩
  intro f hf η hη
  obtain ⟨ε,hε,hsmall,ha⟩ := H.toE396CircleBundle.small_action f hf hη
  refine ⟨ε,hε,?_⟩
  intro P g z hP hg hz hp hd
  obtain ⟨g',hseq,he,hper,hz'⟩ := hlift hP hsmall hg hz hp hd
  refine ⟨g',hseq,he,hper,?_⟩
  intro n
  obtain ⟨a,hb,heq⟩ := hz' n
  rw [← heq]
  exact ha a hb _
end

               
section
open Finset

                                                                      
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph (V L : Type) where
  step : V → L → V
  ok : V → L → Prop
  rev : L → L
  invol : Function.Involutive rev
  back : ∀ x a, ok x a → ok (step x a) (rev a) ∧ step (step x a) (rev a) = x

variable {V L : Type} (G : E396LiftGraph V L)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.finish (x : V) (w : List L) : V := w.foldl G.step x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.walk (U : Finset V) : V → List L → Prop
  | x, [] => x ∈ U
  | x, a :: w => x ∈ U ∧ G.ok x a ∧ E396LiftGraph.walk U (G.step x a) w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_nil (U : Finset V) (x : V) : G.walk U x [] ↔ x ∈ U :=
  Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_cons (U : Finset V) (x : V) (a : L) (w : List L) :
    G.walk U x (a :: w) ↔ x ∈ U ∧ G.ok x a ∧ G.walk U (G.step x a) w :=
  Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.finish_nil (x : V) : G.finish x [] = x := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.finish_cons (x : V) (a : L) (w : List L) :
    G.finish x (a :: w) = G.finish (G.step x a) w := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.finish_append (x : V) (u v : List L) :
    G.finish x (u ++ v) = G.finish (G.finish x u) v :=
  List.foldl_append

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_start {U : Finset V} {x : V} {w : List L} (h : G.walk U x w) :
    x ∈ U := by
  cases w with
  | nil => exact h
  | cons a w => exact h.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_end {U : Finset V} {x : V} {w : List L} (h : G.walk U x w) :
    G.finish x w ∈ U := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih h.2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_append (U : Finset V) (x : V) (u v : List L) :
    G.walk U x (u ++ v) ↔ G.walk U x u ∧ G.walk U (G.finish x u) v := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,G.walk_nil,G.finish_nil]
    exact ⟨fun h => ⟨G.walk_start h,h⟩,fun h => h.2⟩
  | cons a u ih =>
    rw [List.cons_append,G.walk_cons,G.walk_cons,G.finish_cons,ih]
    simp only [and_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.walk_mono {U W : Finset V} {x : V} {w : List L} (hUW : U ⊆ W)
    (h : G.walk U x w) : G.walk W x w := by
  induction w generalizing x with
  | nil => exact hUW h
  | cons a w ih => exact ⟨hUW h.1,h.2.1,ih h.2.2⟩

variable [Fintype L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.paths (U : Finset V) (x : V) (t : ℕ) :
    Finset (Fin t → L) := by
  classical
  exact univ.filter (fun w => G.walk U x (List.ofFn w))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_paths {U : Finset V} {x : V} {t : ℕ} {w : Fin t → L} :
    w ∈ G.paths U x t ↔ G.walk U x (List.ofFn w) := by
  classical
  simp [paths]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.core (T : ℕ) (c : ℝ) (U : Finset V) : Prop :=
  ∀ x ∈ U, c * (Fintype.card L : ℝ)^T ≤ (G.paths U x T).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.survive (U : Finset V) (x : V) (t : ℕ) : ℝ :=
  ((G.paths U x t).card:ℝ) / (Fintype.card L:ℝ)^t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.potential (T : ℕ) (U : Finset V) : ℝ :=
  ∑ x ∈ U, G.survive U x (2*T)
end

                
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev e396_liftData (V A J : Type) (t : ℕ) :=
  V × (Fin t → A) × (Fin t → A × A × J) × (Fin t → A × A × J)

variable {V A J : Type} {t : ℕ} [DecidableEq A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_liftMiss (d : e396_liftData V A J t) : Finset (Fin t) :=
  univ.filter (fun i => ¬((d.2.2.1 i).2.1 = d.2.1 i ∧ (d.2.2.2 i).2.1 = d.2.1 i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_liftMatch {d : e396_liftData V A J t} {i : Fin t} :
    i ∉ e396_liftMiss d ↔
      (d.2.2.1 i).2.1 = d.2.1 i ∧ (d.2.2.2 i).2.1 = d.2.1 i := by
  simp [e396_liftMiss]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_liftSame (d e : e396_liftData V A J t) : Prop :=
  e396_liftMiss d = e396_liftMiss e ∧
  (∀ i, (d.2.2.1 i).1 = (e.2.2.1 i).1 ∧ (d.2.2.1 i).2.2 = (e.2.2.1 i).2.2 ∧
        (d.2.2.2 i).1 = (e.2.2.2 i).1 ∧ (d.2.2.2 i).2.2 = (e.2.2.2 i).2.2) ∧
  (∀ i ∈ e396_liftMiss d, d.2.1 i = e.2.1 i ∧
        (d.2.2.1 i).2.1 = (e.2.2.1 i).2.1 ∧ (d.2.2.2 i).2.1 = (e.2.2.2 i).2.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_liftSame.words {d e : e396_liftData V A J t} (h : e396_liftSame d e)
    (he : d.2.1 = e.2.1) : d.2 = e.2 := by
  have hn (i : Fin t) :
      (d.2.2.1 i).2.1 = (e.2.2.1 i).2.1 ∧ (d.2.2.2 i).2.1 = (e.2.2.2 i).2.1 := by
    by_cases hi : i ∈ e396_liftMiss d
    · exact (h.2.2 i hi).2
    have hd := e396_liftMatch.mp hi
    rw [h.1] at hi
    have hh := e396_liftMatch.mp hi
    rw [hd.1,hd.2,hh.1,hh.2,he]
    simp
  refine Prod.ext he (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact Prod.ext (h.2.1 i).1 (Prod.ext (hn i).1 (h.2.1 i).2.1)
  exact Prod.ext (h.2.1 i).2.2.1 (Prod.ext (hn i).2 (h.2.1 i).2.2.2)
end

             
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftLabel (A J : Type) := A × A × J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftWord (A J : Type) (t : ℕ) := Fin t → E396LiftLabel A J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftList (A J : Type) := List (E396LiftLabel A J)

variable {A J V C K : Type} {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftLetters (w : E396LiftList A J) : List A :=
  w.flatMap (fun a => [a.1,a.2.1])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftFresh (O : Finset A) (w : E396LiftList A J) : Prop :=
  (e396LiftLetters w).Nodup ∧ ∀ p ∈ e396LiftLetters w, p ∉ O

                                                                           
                                                                            
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw (G : E396LiftGraph V (E396LiftLabel A J)) (C : Type) where
  legal : V → A → C → Prop
  compat : V → E396LiftList A J → A → C → C → Prop
  side : V → E396LiftList A J → A → C
  side_legal : ∀ x w p, legal x p (side x w p)
  refl : ∀ x p a, legal x p a → compat x [] p a a
  trans : ∀ x u v p a b c, compat x u p a b → compat (G.finish x u) v p b c →
    compat x (u ++ v) p a c
  adjust : ∀ x w p a b c, compat x w p a b → compat (G.finish x w) [] p c b →
    compat x w p a c

variable {G : E396LiftGraph V (E396LiftLabel A J)} (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.Chart where
  slots : Finset A
  jet : V → A → C
  legal : ∀ x p, R.legal x p (jet x p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.bad (Q : R.Chart) (x : V) (w : E396LiftList A J) : Finset A := by
  classical
  exact Q.slots.filter (fun p => ¬R.compat x w p (Q.jet x p) (Q.jet (G.finish x w) p))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.cert (q : ℕ) (Q : R.Chart) (x : V) (w : E396LiftList A J) : Prop :=
  e396LiftFresh Q.slots w ∧ q * (R.bad Q x w).card ≤ Q.slots.card

variable [Fintype V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.ready (Q : R.Chart) (x : V) (w : E396LiftList A J) : Prop :=
  G.walk univ x w ∧ R.cert 16 Q x w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.triple (Q : R.Chart) (w : E396LiftList A J)
    (d : e396_liftData V A J t) : Prop :=
  R.ready Q d.1 w ∧ R.ready Q d.1 (List.ofFn d.2.2.1) ∧
  R.ready Q (G.finish d.1 w) (List.ofFn d.2.2.2)

variable [DecidableEq A]
                                                                      
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.Comparison (K : Type) [DecidableEq K]
    (T B : ℕ) (cost : ℕ → ℕ) where
  key : V → E396LiftList A J → E396LiftList A J → E396LiftList A J → K
  den : K → Finset A
  count : ∀ (t : ℕ) (Q : R.Chart), T ≤ t →
    (t = T ∨ B * t ≤ 2 * Q.slots.card) →
    ∀ (w : E396LiftList A J), w.length ≤ t →
    ∀ (S : Finset (e396_liftData V A J t)), (∀ d ∈ S, R.triple Q w d) →
    (∀ d ∈ S, ∀ e ∈ S, e396_liftSame d e) →
    (S.image (fun d => key d.1 w (List.ofFn d.2.2.1) (List.ofFn d.2.2.2))).card ≤
      Fintype.card V * cost t
  start : ∀ x y w u v, G.walk univ x u → G.walk univ y u →
    key x w u v = key y w u v → x = y
  support : ∀ x w u v, G.walk univ x w → G.walk univ x u →
    G.walk univ (G.finish x w) v → ∀ p ∈ den (key x w u v),
    p ∈ e396LiftLetters u ∨ p ∈ e396LiftLetters v ∨ p ∈ e396LiftLetters w
  cancel : ∀ x w u v p, G.walk univ x w → G.walk univ x u →
    G.walk univ (G.finish x w) v → (e396LiftLetters u).Nodup → (e396LiftLetters v).Nodup →
    p ∈ u.map (fun a => a.2.1) → p ∈ v.map (fun a => a.2.1) →
    p ∉ e396LiftLetters w → p ∉ den (key x w u v) →
    R.compat x w p (R.side x u p) (R.side (G.finish x w) v p)

variable [Fintype A] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.good (q : ℕ) (Q : R.Chart) (U : Finset V)
    (x : V) (O : Finset A) (t : ℕ) : Finset (E396LiftWord A J t) := by
  classical
  exact (G.paths U x t).filter fun w =>
    R.cert q Q x (List.ofFn w) ∧ ∀ p ∈ e396LiftLetters (List.ofFn w), p ∉ O

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.lost (q : ℕ) (Q : R.Chart) (U : Finset V)
    (x : V) : Finset (E396LiftLabel A J) := by
  classical
  exact univ.filter fun a => G.ok x a ∧ G.step x a ∈ U ∧ ¬R.cert q Q x [a]
end

                
section
open Filter Finset Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_eta (σ : ℝ) (t : ℕ) := Real.exp (-σ*t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_F (B D t : ℕ) := 4*(B+1)*(2*D-t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftBounds (M J T B D : ℕ) (C a b : ℕ → ℕ) (σ α c ε : ℝ) : Prop where
  hM : 0 < M
  hJ : 0 < J
  hT : 0 < T
  hB : 0 < B
  hD : T ≤ D
  hσ : 0 < σ
  hα : 0 < α
  hc : 0 < c
  hε : 0 < ε
  small : ε ≤ 1/2
  chunk : 4*e396_lift_eta σ T ≤ c/2
  forbidden : 2*(T:ℝ)*(e396_lift_F B D T + 2*(T:ℝ)) ≤ c*M/2
  coupling : 4*Real.sqrt (2*σ) ≤ α
  batches : 64 ≤ ε*(α^2*B)
  ha : ∀ t, T ≤ t → t ≤ D → 0 < a t ∧ a t ≤ t
  hb : ∀ t, T ≤ t → t ≤ D → 0 < b t ∧ b t ≤ t
  slots : ∀ t, T ≤ t → t ≤ D →
    64*(2*α*t*((a t:ℝ)+t) + (b t:ℝ)*a t) ≤ (t:ℝ)*a t
  collisions : ∀ t, T ≤ t → t ≤ D → 8*B*t*(B*t+B*t) < M
  deletion : ∀ t, T ≤ t → t ≤ D → 2*(B:ℝ)*t ≤ ε*M
  scarce : ∀ t, T ≤ t → t ≤ D →
    12*B*((M^t:ℝ)⁻¹*(Real.exp (σ*t)*M^t/(M*M*J:ℝ)^t)^2*
      (C t*2^t*(M*J:ℝ)^(2*t)*(M:ℝ)^(3*a t)*(t:ℝ)^(b t)*(M:ℝ)^(t-b t))) ≤
        ε^2*e396_lift_eta σ t
end

                    
section
open Finset

variable {A J V C : Type} {t s T B D q : ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftLetters_append (w v : E396LiftList A J) :
    e396LiftLetters (w ++ v) = e396LiftLetters w ++ e396LiftLetters v := by
  simp [e396LiftLetters]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftLetters_length (w : E396LiftList A J) :
    (e396LiftLetters w).length = 2*w.length := by
  induction w with
  | nil => simp [e396LiftLetters]
  | cons a w ih => simp only [e396LiftLetters,List.flatMap_cons] at *; simp [ih]; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftList_append (u : E396LiftWord A J t) (v : E396LiftWord A J s) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.append u v (Fin.castAdd _ i)) ++ _ = _
  simp [Fin.append_left,Fin.append_right]

variable (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.bad_mem (Q : R.Chart) (x : V) (w : E396LiftList A J) (p : A) :
    p ∈ R.bad Q x w ↔
      p ∈ Q.slots ∧ ¬R.compat x w p (Q.jet x p) (Q.jet (G.finish x w) p) := by
  classical
  exact mem_filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.cert_nil (q : ℕ) (Q : R.Chart) (x : V) : R.cert q Q x [] := by
  have hb : R.bad Q x [] = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    exact ((R.bad_mem _ _ _ _).mp hp).2 (R.refl _ _ _ (Q.legal x p))
  simp [cert,e396LiftFresh,e396LiftLetters,hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.cert_weaken {Q : R.Chart} {x : V} {w : E396LiftList A J}
    (h : R.cert 32 Q x w) : R.cert 16 Q x w := by
  exact ⟨h.1,(Nat.mul_le_mul_right _ (by decide : 16 ≤ 32)).trans h.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.cert_append {Q : R.Chart} {x : V} {u v : E396LiftList A J}
    (hu : R.cert 32 Q x u) (hv : R.cert 32 Q (G.finish x u) v)
    (hd : ∀ p ∈ e396LiftLetters v, p ∉ e396LiftLetters u) : R.cert 16 Q x (u ++ v) := by
  classical
  have hb : R.bad Q x (u ++ v) ⊆ R.bad Q x u ∪ R.bad Q (G.finish x u) v := by
    intro p hp
    obtain ⟨h1,h2⟩ := (R.bad_mem _ _ _ _).mp hp
    rw [mem_union,R.bad_mem,R.bad_mem]
    by_contra! h
    rw [G.finish_append] at h2
    exact h2 (R.trans _ _ _ _ _ _ _ (by tauto) (by tauto))
  refine ⟨?_,?_⟩
  · unfold e396LiftFresh
    rw [e396LiftLetters_append]
    refine ⟨List.nodup_append.mpr ⟨hu.1.1,hv.1.1,?_⟩,?_⟩
    · intro a ha b hb' he
      exact hd b hb' (he ▸ ha)
    · intro a ha
      exact (List.mem_append.mp ha).elim (hu.1.2 a) (hv.1.2 a)
  have hc := (card_le_card hb).trans (card_union_le _ _)
  have := hu.2
  have := hv.2
  omega

variable [DecidableEq A] [Fintype A] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.good_mem {Q : R.Chart} {U : Finset V} {x : V} {O : Finset A}
    {w : E396LiftWord A J t} :
    w ∈ R.good q Q U x O t ↔ G.walk U x (List.ofFn w) ∧ R.cert q Q x (List.ofFn w) ∧
      ∀ p ∈ e396LiftLetters (List.ofFn w), p ∉ O := by
  classical
  simp only [good,mem_filter,G.mem_paths]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.lost_mem {Q : R.Chart} {U : Finset V} {x : V} {a : E396LiftLabel A J} :
    a ∈ R.lost q Q U x ↔ G.ok x a ∧ G.step x a ∈ U ∧ ¬R.cert q Q x [a] := by
  classical
  simp only [lost,mem_filter,mem_univ,true_and]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.lost_down (Q : R.Chart) (x : V) (U : Finset V) :
    R.lost 16 Q U x ⊆ R.lost 32 Q U x := by
  intro a ha
  obtain ⟨h1,h2,h3⟩ := R.lost_mem.mp ha
  exact R.lost_mem.mpr ⟨h1,h2,fun h => h3 (R.cert_weaken h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.rich (q : ℕ) (Q : R.Chart) (U : Finset V) (t F : ℕ) (mass : ℝ) : Prop :=
  ∀ x ∈ U, ∀ O : Finset A, O.card ≤ F →
    mass * (Fintype.card (E396LiftLabel A J) : ℝ)^t ≤ (R.good q Q U x O t).card

                                                                   
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.double {Q : R.Chart} {U : Finset V} {m : ℝ} {F f : ℕ}
    (hr : R.rich 32 Q U t F m) (hm : 0 ≤ m) (hf : f + 2*t ≤ F) :
    R.rich 16 Q U (t+t) f (m*m) := by
  classical
  intro x hx O hO
  let S := R.good 32 Q U x O t
  let D (u : E396LiftWord A J t) := O ∪ (e396LiftLetters (List.ofFn u)).toFinset
  let W (u : E396LiftWord A J t) := R.good 32 Q U (G.finish x (List.ofFn u)) (D u) t
  have hi : (S.sigma W).card ≤ (R.good 16 Q U x O (t+t)).card := by
    apply card_le_card_of_injOn (fun z => Fin.append z.1 z.2)
    · intro z hz
      obtain ⟨hu,hv⟩ := mem_sigma.mp hz
      obtain ⟨h1,h2,h3⟩ := R.good_mem.mp hu
      obtain ⟨g1,g2,g3⟩ := R.good_mem.mp hv
      apply R.good_mem.mpr
      rw [e396LiftList_append]
      refine ⟨(G.walk_append _ _ _ _).mpr ⟨h1,g1⟩,R.cert_append h2 g2 ?_,?_⟩
      · intro p hp h
        exact g3 p hp (mem_union.mpr (Or.inr (List.mem_toFinset.mpr h)))
      · intro p hp h
        rw [e396LiftLetters_append,List.mem_append] at hp
        exact hp.elim (fun h' => h3 p h' h) (fun h' => g3 p h' (mem_union.mpr (Or.inl h)))
    intro z _ y _ he
    have hu : z.1 = y.1 := funext fun i => by
      simpa only [Fin.append_left] using congrFun he (Fin.castAdd t i)
    have hv : z.2 = y.2 := funext fun i => by
      simpa only [Fin.append_right] using congrFun he (Fin.natAdd t i)
    exact Sigma.ext hu (heq_of_eq hv)
  let N := (Fintype.card (E396LiftLabel A J) : ℝ)^t
  have hS : m*N ≤ (S.card:ℝ) := hr x hx O (by omega)
  have hW (u) (hu : u ∈ S) : m*N ≤ ((W u).card:ℝ) := by
    apply hr _ (G.walk_end (R.good_mem.mp hu).1)
    have hr' := List.toFinset_card_le (e396LiftLetters (List.ofFn u))
    rw [e396LiftLetters_length,List.length_ofFn] at hr'
    exact (card_union_le _ _).trans ((Nat.add_le_add hO hr').trans hf)
  apply le_trans _ (Nat.cast_le.mpr hi)
  rw [card_sigma,Nat.cast_sum,pow_add]
  refine le_trans ?_ (Finset.sum_le_sum hW)
  rw [sum_const,nsmul_eq_mul]
  have hN : 0 ≤ N := by unfold N; positivity
  exact (show m*m*(N*N) = m*N*(m*N) by ring).le.trans
    (mul_le_mul_of_nonneg_right hS (mul_nonneg hm hN))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_eta_double (σ : ℝ) (t : ℕ) :
    2*e396_lift_eta σ t*(2*e396_lift_eta σ t) = 4*e396_lift_eta σ (t+t) := by
  unfold e396_lift_eta
  rw [Nat.cast_add,mul_add,Real.exp_add]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_F_step {B D t : ℕ} (ht : t+t ≤ D) :
    e396_lift_F B D (t+t) + 2*t + B*t ≤ e396_lift_F B D t := by
  have h : 2*D-t = 2*D-(t+t)+t := by omega
  unfold e396_lift_F
  rw [h,mul_add]
  nlinarith
end

                
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_fibers {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (N : ℕ) (hf : ∀ a ∈ S, f a ∈ T)
    (h : ∀ U ⊆ S, U.Nonempty → (∀ a ∈ U, ∀ b ∈ U, f a = f b) → U.card ≤ N) :
    S.card ≤ T.card * N := by
  classical
  by_contra! hne
  obtain ⟨b,_,hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hne
  exact hc.not_ge (h _ (filter_subset _ _) (card_pos.mp ((Nat.zero_le _).trans_lt hc))
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_univ {α β : Type*} [Fintype β] (S : Finset α)
    (f : α → β) (N : ℕ)
    (h : ∀ U ⊆ S, U.Nonempty → (∀ a ∈ U, ∀ b ∈ U, f a = f b) → U.card ≤ N) :
    S.card ≤ Fintype.card β * N := by
  classical
  simpa only [card_univ] using e396_scarce_fibers S univ f N (fun _ _ => mem_univ _) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_inj {α β : Type*} [Fintype β] (S : Finset α)
    (f : α → β) (hf : Set.InjOn f (↑S : Set α)) : S.card ≤ Fintype.card β := by
  classical
  simpa only [card_univ] using card_le_card_of_injOn f (s:=S) (t:=univ) (fun _ _ => mem_univ _) hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_words {α β : Type*} [Fintype β] {t : ℕ} (S : Finset α)
    (W : α → Fin t → β) (T : Finset (Fin t))
    (h : ∀ a ∈ S, ∀ b ∈ S, (∀ i ∈ T, W a i = W b i) → a = b) :
    S.card ≤ Fintype.card β ^ T.card := by
  classical
  let f : α → ↥T → β := fun a i => W a i.1
  have hf : Set.InjOn f (↑S : Set α) :=
    fun a ha b hb he => h a ha b hb (fun i hi => congrFun he ⟨i,hi⟩)
  simpa only [Fintype.card_fun,Fintype.card_coe] using e396_scarce_inj S f hf
end

                     
section
open Finset

variable {V A J : Type} {t : ℕ} [Fintype A] [Fintype J] [DecidableEq A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_liftRecord_count {a N : ℕ} (S : Finset (e396_liftData V A J t))
    (hA : 0 < Fintype.card A) (ha : ∀ d ∈ S, (e396_liftMiss d).card ≤ a)
    (h : ∀ T ⊆ S, (∀ d ∈ T, ∀ e ∈ T, e396_liftSame d e) → T.card ≤ N) :
    S.card ≤ 2^t * (Fintype.card A * Fintype.card J)^(2*t) *
      Fintype.card A^(3*a) * N := by
  classical
  let R := Finset (Fin t) × (Fin t → (A × J) × A × J)
  let f : e396_liftData V A J t → R := fun d =>
    (e396_liftMiss d,fun i => (((d.2.2.1 i).1,(d.2.2.1 i).2.2),
      (d.2.2.2 i).1,(d.2.2.2 i).2.2))
  have hr : Fintype.card R = 2^t * (Fintype.card A * Fintype.card J)^(2*t) := by
    simp only [R,Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
    rw [pow_mul,sq]
  rw [←hr,mul_assoc]
  refine e396_scarce_univ S f _ ?_
  intro U hu hu' hU
  obtain ⟨x,hx⟩ := hu'
  let P := e396_liftMiss x
  let g : e396_liftData V A J t → ↥P → A × A × A := fun d i =>
    (d.2.1 i.1,(d.2.2.1 i.1).2.1,(d.2.2.2 i.1).2.1)
  have hg : Fintype.card (↥P → A × A × A) ≤ Fintype.card A ^ (3*a) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,Fintype.card_prod,
      show Fintype.card A * (Fintype.card A * Fintype.card A) = Fintype.card A ^ 3 by ring,
      ←pow_mul]
    exact Nat.pow_le_pow_right hA (Nat.mul_le_mul_left _ (ha x (hu hx)))
  refine le_trans (e396_scarce_univ U g N ?_) (Nat.mul_le_mul_right _ hg)
  intro T ht _ hT
  refine h T (ht.trans hu) ?_
  intro d hd e he
  have hh := hU d (ht hd) e (ht he)
  refine ⟨congrArg Prod.fst hh,?_,?_⟩
  · intro i
    have hu' := congrFun (congrArg Prod.snd hh) i
    simpa only [f,Prod.mk.injEq,and_assoc] using hu'
  intro i hi
  have hp : e396_liftMiss d = P := congrArg Prod.fst (hU d (ht hd) x hx)
  rw [hp] at hi
  simpa only [g,Prod.mk.injEq] using congrFun (hT d hd e he) ⟨i,hi⟩
end

                     
section
open Finset

                                                                          
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scarce_positions {α β : Type*} [Fintype β] {t k : ℕ} (S : Finset α)
    (W : α → Fin t → β) (B : Finset β) (hB : k ≤ B.card)
    (hW : Set.InjOn W (↑S : Set α)) (hs : ∀ a ∈ S, ∀ b ∈ B, ∃ i, W a i = b) :
    S.card ≤ t^k * Fintype.card β ^ (t-k) := by
  classical
  obtain ⟨T,hT,hk⟩ := Finset.exists_subset_card_eq hB
  have he : ∀ a : ↥S, ∀ b : ↥T, ∃ i, W a.1 i = b.1 :=
    fun a b => hs _ a.2 _ (hT b.2)
  choose p hp using he
  have hc : Fintype.card (↥T → Fin t) = t^k := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hk]
  rw [← card_attach,←hc]
  refine e396_scarce_univ S.attach p _ ?_
  intro U _ hu hsame
  obtain ⟨a,ha⟩ := hu
  let A := univ.image (p a)
  have hinj : Function.Injective (p a) := by
    intro b c h
    apply Subtype.ext
    rw [← hp a b,← hp a c,h]
  have hA : A.card = k := by
    rw [show A = univ.image (p a) from rfl,card_image_of_injective _ hinj,card_univ,
      Fintype.card_coe,hk]
  have heA : Aᶜ.card = t - k := by rw [card_compl,Fintype.card_fin,hA]
  rw [← heA]
  refine e396_scarce_words U (fun x => W x.1) Aᶜ ?_
  intro x hx y hy hxy
  apply Subtype.ext
  apply hW x.2 y.2
  funext i
  by_cases hi : i ∈ A
  · obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    rw [hsame a ha x hx,hp x b,hsame x hx y hy,hp y b]
  exact hxy _ (mem_compl.mpr hi)
end

                
section
open Finset

variable {V A J K : Type} {t : ℕ} [Fintype V] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq K]

                                                                       
                                                                         
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_scarce {a b C : ℕ} (S : Finset (e396_liftData V A J t))
    (key : e396_liftData V A J t → K) (hA : 0 < Fintype.card A)
    (ha : ∀ d ∈ S, (e396_liftMiss d).card ≤ a)
    (hk : ∀ T ⊆ S, (∀ d ∈ T, ∀ e ∈ T, e396_liftSame d e) →
      (T.image key).card ≤ Fintype.card V*C)
    (hx : ∀ d ∈ S, ∀ e ∈ S, key d = key e → d.2 = e.2 → d.1 = e.1)
    (hb : ∀ T ⊆ S, T.Nonempty → (∀ d ∈ T, ∀ e ∈ T, e396_liftSame d e ∧ key d = key e) →
      ∃ B : Finset A, b ≤ B.card ∧ ∀ d ∈ T, ∀ p ∈ B, ∃ i, d.2.1 i = p) :
    S.card ≤ Fintype.card V*C*2^t * (Fintype.card A * Fintype.card J)^(2*t) *
      Fintype.card A^(3*a) * t^b * Fintype.card A^(t-b) := by
  classical
  refine le_trans (e396_liftRecord_count (N:=Fintype.card V*C*(t^b*Fintype.card A^(t-b)))
    S hA ha ?_) (by exact le_of_eq (by ring))
  intro T ht hsame
  refine le_trans (e396_scarce_fibers T (T.image key) key _
    (fun d hd => mem_image_of_mem _ hd) ?_) (Nat.mul_le_mul_right _ (hk T ht hsame))
  intro U hu hu' hU
  obtain ⟨B,hB,hslots⟩ := hb U (hu.trans ht) hu'
    (fun d hd e he => ⟨hsame d (hu hd) e (hu he),hU d hd e he⟩)
  refine e396_scarce_positions U (fun d => d.2.1) B hB ?_ hslots
  intro d hd e he h
  have hw := (hsame d (hu hd) e (hu he)).words h
  exact Prod.ext (hx d (ht (hu hd)) e (ht (hu he)) (hU d hd e he) hw) hw
end

                
section
open Finset

variable {V A J K : Type} {t : ℕ} [DecidableEq A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_liftFresh (w : Fin t → A × A × J) : Prop :=
  Function.Injective (fun i => (w i).2.1) ∧ ∀ i j, (w i).1 ≠ (w j).2.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_liftSame.hidden {d e : e396_liftData V A J t} (h : e396_liftSame d e)
    (hu : e396_liftFresh d.2.2.1) (hv : e396_liftFresh d.2.2.2)
    {i : Fin t} (hi : i ∉ e396_liftMiss d)
    (hh : (∃ j, (e.2.2.1 j).1 = d.2.1 i) ∨ (∃ j, (e.2.2.1 j).2.1 = d.2.1 i) ∨
      (∃ j, (e.2.2.2 j).1 = d.2.1 i) ∨ (∃ j, (e.2.2.2 j).2.1 = d.2.1 i)) :
    ∃ j, e.2.1 j = d.2.1 i := by
  obtain ⟨h₁,h₂⟩ := e396_liftMatch.mp hi
  rcases hh with ⟨j,hj⟩|⟨j,hj⟩|⟨j,hj⟩|⟨j,hj⟩
  · exact (hu.2 j i (((h.2.1 j).1.trans hj).trans h₁.symm)).elim
  · by_cases hm : j ∈ e396_liftMiss d
    · have heq : j = i := hu.1 (((h.2.2 j hm).2.1.trans hj).trans h₁.symm)
      exact (hi (heq ▸ hm)).elim
    rw [h.1] at hm
    exact ⟨j,(e396_liftMatch.mp hm).1.symm.trans hj⟩
  · exact (hv.2 j i (((h.2.1 j).2.2.1.trans hj).trans h₂.symm)).elim
  by_cases hm : j ∈ e396_liftMiss d
  · have heq : j = i := hv.1 (((h.2.2 j hm).2.2.trans hj).trans h₂.symm)
    exact (hi (heq ▸ hm)).elim
  rw [h.1] at hm
  exact ⟨j,(e396_liftMatch.mp hm).2.symm.trans hj⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_hidden {b : ℕ} (S : Finset (e396_liftData V A J t))
    (key : e396_liftData V A J t → K) (den : K → Finset A) (center : Finset A)
    (E : e396_liftData V A J t → Finset (Fin t))
    (hf : ∀ d ∈ S, e396_liftFresh d.2.2.1 ∧ e396_liftFresh d.2.2.2)
    (hs : ∀ d ∈ S, ∀ p ∈ den (key d), (∃ i, (d.2.2.1 i).1 = p) ∨
      (∃ i, (d.2.2.1 i).2.1 = p) ∨ (∃ i, (d.2.2.2 i).1 = p) ∨
      (∃ i, (d.2.2.2 i).2.1 = p) ∨ p ∈ center)
    (hb : ∀ d ∈ S, b ≤ (E d).card)
    (he : ∀ d ∈ S, ∀ i ∈ E d, i ∉ e396_liftMiss d ∧ d.2.1 i ∈ den (key d) ∧ d.2.1 i ∉ center) :
    ∀ T ⊆ S, T.Nonempty → (∀ d ∈ T, ∀ e ∈ T, e396_liftSame d e ∧ key d = key e) →
      ∃ B : Finset A, b ≤ B.card ∧ ∀ d ∈ T, ∀ p ∈ B, ∃ i, d.2.1 i = p := by
  intro T ht hn ht'
  obtain ⟨d,hd⟩ := hn
  obtain ⟨hu,hv⟩ := hf _ (ht hd)
  have he' := he _ (ht hd)
  refine ⟨(E d).image d.2.1,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact hb _ (ht hd)
    intro i hi j hj hij
    exact hu.1 (((e396_liftMatch.mp (he' i hi).1).1.trans hij).trans
      (e396_liftMatch.mp (he' j hj).1).1.symm)
  intro e he'' p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := he' i hi
  obtain ⟨hrec,hkey⟩ := ht' d hd e he''
  rw [hkey] at h₂
  apply hrec.hidden hu hv h₁
  exact Or.imp_right (Or.imp_right (Or.imp_right (fun h => h.resolve_right h₃)))
    (hs _ (ht he'') _ h₂)
end

                
section
open Finset

variable {V A J C : Type} {t : ℕ} [DecidableEq A]
  {G : E396LiftGraph V (E396LiftLabel A J)} (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.errors (w : E396LiftList A J)
    (d : e396_liftData V A J t) : Finset (Fin t) := by
  classical
  exact univ.filter (fun i => i ∉ e396_liftMiss d ∧
    ¬ R.compat d.1 w (d.2.1 i)
      (R.side d.1 (List.ofFn d.2.2.1) (d.2.1 i))
      (R.side (G.finish d.1 w) (List.ofFn d.2.2.2) (d.2.1 i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.errors_mem (w : E396LiftList A J) (d : e396_liftData V A J t)
    (i : Fin t) : i ∈ R.errors w d ↔ i ∉ e396_liftMiss d ∧
    ¬ R.compat d.1 w (d.2.1 i)
      (R.side d.1 (List.ofFn d.2.2.1) (d.2.1 i))
      (R.side (G.finish d.1 w) (List.ofFn d.2.2.2) (d.2.1 i)) := by
  classical
  simp [E396LiftLaw.errors]

variable [Fintype V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.scarce (Q : R.Chart) (w : E396LiftList A J) (a b : ℕ)
    (d : e396_liftData V A J t) : Prop :=
  R.triple Q w d ∧ (∀ i, d.2.1 i ∉ e396LiftLetters w) ∧
    (e396_liftMiss d).card ≤ a ∧ b ≤ (R.errors w d).card
end

             
section
open Finset

variable {A J : Type} [DecidableEq A] {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftGap (l : Fin t → A) (u : E396LiftWord A J t) : Finset (Fin t) :=
  Finset.univ.filter fun i => (u i).2.1 ≠ l i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftLoss (l : Fin t → A) (u v : E396LiftWord A J t) : ℝ :=
  ((e396LiftGap l u).card:ℝ) + (e396LiftGap l v).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftGap_le (l : Fin t → A) (u : E396LiftWord A J t) :
    (e396LiftGap l u).card ≤ t :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftLoss_bounds (l : Fin t → A) (u v : E396LiftWord A J t) :
    0 ≤ e396LiftLoss l u v ∧ e396LiftLoss l u v ≤ 2*t := by
  unfold e396LiftLoss
  rw [two_mul]
  exact ⟨by positivity, add_le_add (Nat.cast_le.mpr (e396LiftGap_le l u))
    (Nat.cast_le.mpr (e396LiftGap_le l v))⟩
end

              
section
open Finset

variable {V A J C : Type} {T B D t : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftDraw (V A J : Type) (B t : ℕ) where
  l : Fin B → Fin t → A
  u : Fin B → V → E396LiftWord A J t
  v : Fin B → V → E396LiftWord A J t
  inj : Function.Injective (fun ij : Fin B × Fin t => l ij.1 ij.2)

variable [DecidableEq A] (Z : E396LiftDraw V A J B t) (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftDraw.primes : Finset A := univ.image (fun ij : Fin B × Fin t => Z.l ij.1 ij.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.primes_card : Z.primes.card = B*t := by
  unfold primes
  rw [card_image_of_injective _ Z.inj,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.prime_mem (i : Fin B) (j : Fin t) : Z.l i j ∈ Z.primes :=
  mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftDraw.read (x : V) (p : A) : E396LiftList A J := by
  classical
  exact if h : ∃ ij : Fin B × Fin t, Z.l ij.1 ij.2 = p then List.ofFn (Z.u h.choose.1 x)
        else []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.read_eq (x : V) (i : Fin B) (j : Fin t) :
    Z.read x (Z.l i j) = List.ofFn (Z.u i x) := by
  classical
  have h : ∃ ij : Fin B × Fin t, Z.l ij.1 ij.2 = Z.l i j := ⟨(i,j),rfl⟩
  have hj : h.choose = (i,j) := Z.inj h.choose_spec
  unfold read
  rw [dif_pos h,hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftDraw.chart : R.Chart :=
  ⟨Z.primes,fun x p => R.side x (Z.read x p) p,fun x p => R.side_legal _ _ _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.chart_eq (x : V) (i : Fin B) (j : Fin t) :
    (Z.chart R).jet x (Z.l i j) = R.side x (List.ofFn (Z.u i x)) (Z.l i j) := by
  simp only [chart,Z.read_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftDraw.row (G : E396LiftGraph V (E396LiftLabel A J)) (x : V) (w : E396LiftList A J) (i : Fin B) :
    e396_liftData V A J t :=
  (x,Z.l i,Z.u i x,Z.v i (G.finish x w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftDraw.breaks (x : V) (w : E396LiftList A J) (i : Fin B) :
    Finset (Fin t) := by
  classical
  exact univ.filter (fun j => ¬R.compat x w (Z.l i j)
    (R.side x (List.ofFn (Z.u i x)) (Z.l i j))
    (R.side (G.finish x w) (List.ofFn (Z.v i (G.finish x w))) (Z.l i j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.breaks_mem (x : V) (w : E396LiftList A J) (i : Fin B) (j : Fin t) :
    j ∈ Z.breaks R x w i ↔ ¬R.compat x w (Z.l i j)
      (R.side x (List.ofFn (Z.u i x)) (Z.l i j))
      (R.side (G.finish x w) (List.ofFn (Z.v i (G.finish x w))) (Z.l i j)) := by
  classical
  simp only [breaks,mem_filter,mem_univ,true_and]
                                                                    
                                                                 
                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.bad_card (x : V) (w : E396LiftList A J) :
    (R.bad (Z.chart R) x w).card ≤
      (∑ i, (Z.breaks R x w i).card) + ∑ i, (Z.breaks R (G.finish x w) [] i).card := by
  classical
  let S (i) := Z.breaks R x w i ∪ Z.breaks R (G.finish x w) [] i
  have hs : R.bad (Z.chart R) x w ⊆ univ.biUnion (fun i => (S i).image (Z.l i)) := by
    intro p hp
    obtain ⟨hp,hn⟩ := (R.bad_mem _ _ _ _).mp hp
    change p ∈ Z.primes at hp
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    change ¬R.compat _ _ (Z.l i j) _ _ at hn
    rw [Z.chart_eq,Z.chart_eq] at hn
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,?_,rfl⟩⟩
    unfold S
    rw [mem_union,Z.breaks_mem,Z.breaks_mem,G.finish_nil]
    by_contra! h
    exact hn (R.adjust _ _ _ _ _ _ h.1 h.2)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => card_image_le.trans (card_union_le _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftDraw.loss (x : V) : ℝ :=
  ∑ i, e396LiftLoss (Z.l i) (Z.u i x) (Z.v i x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.misses (G : E396LiftGraph V (E396LiftLabel A J))
    (x : V) (w : E396LiftList A J) :
    (∑ i, ((e396_liftMiss (Z.row G x w i)).card:ℝ)) ≤ Z.loss x + Z.loss (G.finish x w) := by
  classical
  unfold loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let y := G.finish x w
  have hs : e396_liftMiss (Z.row G x w i) ⊆
      e396LiftGap (Z.l i) (Z.u i x) ∪ e396LiftGap (Z.l i) (Z.v i y) := by
    intro j hj
    rw [mem_union]
    by_contra h
    refine absurd hj (e396_liftMatch.mpr ?_)
    simp only [e396LiftGap,mem_filter,mem_univ,true_and,row,y] at *
    tauto
  have hc : ((e396_liftMiss (Z.row G x w i)).card : ℝ) ≤
      ((e396LiftGap (Z.l i) (Z.u i x)).card:ℝ) + (e396LiftGap (Z.l i) (Z.v i y)).card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  apply hc.trans
  unfold e396LiftLoss
  unfold y
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

variable [Fintype V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.breaks_card {Q : R.Chart} {x : V} {w : E396LiftList A J} {a b : ℕ}
    (i : Fin B) (h : R.triple Q w (Z.row G x w i))
    (hf : ∀ p ∈ e396LiftLetters w, p ∉ Z.primes)
    (hs : ¬R.scarce Q w a b (Z.row G x w i)) :
    (Z.breaks R x w i).card * a ≤ (e396_liftMiss (Z.row G x w i)).card * (a + t) + b * a := by
  classical
  let d := Z.row G x w i
  have hg (j : Fin t) : d.2.1 j ∉ e396LiftLetters w :=
    fun h => hf _ h (Z.prime_mem i j)
  by_cases hm : (e396_liftMiss d).card ≤ a
  · have hb : (R.errors w d).card < b :=
      lt_of_not_ge fun he => hs ⟨h,hg,hm,he⟩
    have hu : Z.breaks R x w i ⊆ e396_liftMiss d ∪ R.errors w d := by
      intro j hj
      rw [mem_union]
      by_cases h' : j ∈ e396_liftMiss d
      · exact Or.inl h'
      · exact Or.inr ((R.errors_mem _ _ _).mpr ⟨h',(Z.breaks_mem _ _ _ _ _).mp hj⟩)
    have hc := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb.le _))
    apply (Nat.mul_le_mul_right a hc).trans
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) le_rfl
  · have hk : (Z.breaks R x w i).card ≤ t :=
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    apply le_trans _ (Nat.le_add_right _ _)
    rw [mul_comm (Z.breaks R x w i).card]
    exact Nat.mul_le_mul (Nat.le_of_not_ge hm) (hk.trans (Nat.le_add_left _ _))

variable [Fintype A] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.breaks_sum
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) {Q : R.Chart} {x : V} {w : E396LiftList A J}
    (h : ∀ i, R.triple Q w (Z.row G x w i))
    (hf : ∀ p ∈ e396LiftLetters w, p ∉ Z.primes)
    (hs : ∀ i, ¬R.scarce Q w (a t) (b t) (Z.row G x w i))
    (hx : Z.loss x ≤ α * B * t) (hy : Z.loss (G.finish x w) ≤ α * B * t) :
    64 * (∑ i, (Z.breaks R x w i).card) ≤ B*t := by
  let g (i : Fin B) : ℝ := (e396_liftMiss (Z.row G x w i)).card
  let m (i : Fin B) : ℝ := (Z.breaks R x w i).card
  have ha : 0 < (a t:ℝ) := Nat.cast_pos.mpr (H.ha _ ht hD).1
  have hh (i : Fin B) : m i * a t ≤ g i * ((a t:ℝ) + t) + (b t:ℝ)*a t := by
    unfold m g
    exact_mod_cast Z.breaks_card R i (h i) hf (hs i)
  have he := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [← sum_mul,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hc : (∑ i, g i) ≤ 2*α*B*t := by
    apply (Z.misses G x w).trans
    linarith
  have hl := he.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl)
  have hm : 64 * (∑ i, m i) ≤ (B:ℝ)*t := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [hl, mul_le_mul_of_nonneg_left (H.slots t ht hD) (Nat.cast_nonneg (α:=ℝ) B)]
  unfold m at hm
  exact_mod_cast hm
end

              
section
open Finset

variable {V A J C : Type} {t : ℕ} [Fintype V] [DecidableEq A]
  {G : E396LiftGraph V (E396LiftLabel A J)} (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.mark (Q : R.Chart) (a b : ℕ) (x : V)
    (w : E396LiftList A J) (l : Fin t → A) (u v : V → E396LiftWord A J t) : ℝ := by
  classical
  exact if R.scarce Q w a b (x,l,u x,v (G.finish x w)) then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.mark_nonneg (Q : R.Chart) (a b : ℕ) (x : V)
    (w : E396LiftList A J) (l : Fin t → A) (u v : V → E396LiftWord A J t) :
    0 ≤ R.mark Q a b x w l u v := by
  unfold E396LiftLaw.mark
  split <;> simp
end

               
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    (Z : E396LiftDraw V A J B t) (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftDraw.refused (Q : R.Chart) (a b : ℕ) (x : V)
    (s : ℕ) : Finset (E396LiftWord A J s) := by
  classical
  exact univ.filter fun w => ∃ i, R.scarce Q (List.ofFn w) a b (Z.row G x (List.ofFn w) i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.refused_mem {Q : R.Chart} {a b : ℕ} {x : V}
    {w : E396LiftWord A J s} :
    w ∈ Z.refused R Q a b x s ↔ ∃ i, R.scarce Q (List.ofFn w) a b (Z.row G x (List.ofFn w) i) := by
  classical
  simp [refused]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.refused_bound (Q : R.Chart) (a b : ℕ) (x : V) (s : ℕ) :
    ((Z.refused R Q a b x s).card : ℝ) ≤
      ∑ i, ∑ w : E396LiftWord A J s, R.mark Q a b x (List.ofFn w) (Z.l i) (Z.u i) (Z.v i) := by
  classical
  rw [sum_comm]
  unfold refused
  rw [← sum_boole]
  apply sum_le_sum
  intro w _
  have hn := fun i (_ : i ∈ (univ : Finset (Fin B))) =>
    R.mark_nonneg Q a b x (List.ofFn w) (Z.l i) (Z.u i) (Z.v i)
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      apply le_trans _ (single_le_sum hn (mem_univ i))
      unfold E396LiftLaw.mark
      unfold E396LiftDraw.row at hi
      rw [ite_eq_left hi]
  · exact sum_nonneg hn

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftDraw.Sound (Q : R.Chart) (U : Finset V) (a b : ℕ)
    (α ε σ : ℝ) : Prop where
  loss : ∀ x ∈ U, Z.loss x ≤ α * B * t
  left : ∀ x ∈ U, ∀ i, R.ready Q x (List.ofFn (Z.u i x))
  right : ∀ x ∈ U, ∀ i, R.ready Q x (List.ofFn (Z.v i x))
  few : ∀ x ∈ U, ∀ s ∈ ({0,1,t}:Finset ℕ), ((Z.refused R Q a b x s).card : ℝ) ≤
    ε * e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_eta_le {σ : ℝ} (hσ : 0 ≤ σ) (t : ℕ) : e396_lift_eta σ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (by positivity))

variable {Z R} {Q : R.Chart} {U : Finset V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.Sound.empty
    (S : Z.Sound R Q U (a t) (b t) α ε σ)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    {x : V} (hx : x ∈ U) :
    ∀ i, ¬R.scarce Q [] (a t) (b t) (Z.row G x [] i) := by
  intro i hi
  have hc := S.few x hx 0 (by simp)
  rw [pow_zero,mul_one] at hc
  have hh : ε * e396_lift_eta σ t ≤ 1/2 :=
    (mul_le_of_le_one_right H.hε.le (e396_lift_eta_le H.hσ.le t)).trans H.small
  have hm : (Fin.elim0 : E396LiftWord A J 0) ∈ Z.refused R Q (a t) (b t) x 0 := by
    refine (Z.refused_mem R).mpr ⟨i,?_⟩
    simpa using hi
  have hp : (1:ℝ) ≤ ((Z.refused R Q (a t) (b t) x 0).card : ℝ) :=
    by exact_mod_cast (card_pos.mpr ⟨_,hm⟩)
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.Sound.certify
    (S : Z.Sound R Q U (a t) (b t) α ε σ)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) {x : V} {w : E396LiftList A J}
    (hx : x ∈ U) (hy : G.finish x w ∈ U) (h : R.ready Q x w)
    (hf : ∀ p ∈ e396LiftLetters w, p ∉ Z.primes)
    (hs : ∀ i, ¬R.scarce Q w (a t) (b t) (Z.row G x w i)) :
    R.cert 32 (Z.chart R) x w := by
  refine ⟨⟨h.2.1.1,hf⟩,?_⟩
  have hm := Z.breaks_sum R H ht hD (Q:=Q) (x:=x) (w:=w)
    (fun i => ⟨h,S.left x hx i,S.right _ hy i⟩) hf hs (S.loss x hx) (S.loss _ hy)
  have he := Z.breaks_sum R H ht hD (Q:=Q) (x:=G.finish x w) (w:=[])
    (fun i => ⟨⟨mem_univ _,R.cert_nil _ _ _⟩,S.left _ hy i,S.right _ hy i⟩)
    (by simp [e396LiftLetters]) (S.empty H hy) (S.loss _ hy) (S.loss _ hy)
  have hb := Z.bad_card R x w
  change _ ≤ Z.primes.card
  rw [Z.primes_card]
  omega


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.Sound.rich
    (S : Z.Sound R Q U (a t) (b t) α ε σ)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) {W : Finset V} (hW : W ⊆ U)
    (hr : R.rich 16 Q W t (e396_lift_F B D t) (4*e396_lift_eta σ t)) :
    R.rich 32 (Z.chart R) W t (e396_lift_F B D t - B*t) (2*e396_lift_eta σ t) := by
  classical
  intro x hx O hO
  have hF : B*t ≤ e396_lift_F B D t := by
    unfold e396_lift_F
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc : (O ∪ Z.primes).card ≤ e396_lift_F B D t := by
    apply (card_union_le _ _).trans
    rw [Z.primes_card]
    omega
  have hi : R.good 16 Q W x (O ∪ Z.primes) t ⊆
      R.good 32 (Z.chart R) W x O t ∪ Z.refused R Q (a t) (b t) x t := by
    intro w hw
    obtain ⟨hw,hq,hf⟩ := R.good_mem.mp hw
    rw [mem_union]
    apply or_iff_not_imp_right.mpr
    intro hn
    refine R.good_mem.mpr ⟨hw,?_,fun p hp h => hf p hp (mem_union.mpr (Or.inl h))⟩
    exact S.certify H ht hD (hW hx) (hW (G.walk_end hw)) ⟨G.walk_mono (subset_univ _) hw,hq⟩
      (fun p hp h => hf p hp (mem_union.mpr (Or.inr h)))
      (fun i h => hn ((Z.refused_mem R).mpr ⟨i,h⟩))
  have hk := (card_le_card hi).trans (card_union_le _ _)
  have hr' := (hr x hx _ hc).trans (Nat.cast_le (α:=ℝ) |>.mpr hk)
  rw [Nat.cast_add] at hr'
  have he := S.few x (hW hx) t (by simp)
  have hη : 0 ≤ e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t :=
    by unfold e396_lift_eta; positivity
  linarith only [hr',he,hη,mul_le_mul_of_nonneg_right H.small hη]
end

              
section
open Finset

variable {W A : Type} [Fintype W] [Fintype A] [DecidableEq A] {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_cons_sum (f : (Fin (t+1) → W) → ℝ) :
    ∑ w, f w = ∑ a : W, ∑ u : Fin t → W, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => W)).sum_comp, Fintype.sum_prod_type]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_cost (ρ : W → A) (w : Fin t → W) (l : Fin t → A) : ℝ :=
  ∑ i, if ρ (w i) ≠ l i then 1 else 0

omit [Fintype W] [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_cost_cons (ρ : W → A) (a : W) (b : A)
    (u : Fin t → W) (v : Fin t → A) :
    e396_lift_cost ρ (Fin.cons a u) (Fin.cons b v) =
      (if ρ a ≠ b then 1 else 0) + e396_lift_cost ρ u v := by
  simp [e396_lift_cost,Fin.sum_univ_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_prepend (J : W → A → ℝ)
    (K : W → (Fin t → W) → (Fin t → A) → ℝ)
    (w : Fin (t+1) → W) (l : Fin (t+1) → A) : ℝ :=
  J (w 0) (l 0) * K (w 0) (Fin.tail w) (Fin.tail l)

omit [Fintype W] [Fintype A] [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prepend_cons (J : W → A → ℝ)
    (K : W → (Fin t → W) → (Fin t → A) → ℝ)
    (a : W) (b : A) (u : Fin t → W) (v : Fin t → A) :
    e396_lift_prepend J K (Fin.cons a u) (Fin.cons b v) = J a b * K a u v := by
  simp [e396_lift_prepend]

omit [Fintype W] [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prepend_row (J : W → A → ℝ)
    (K : W → (Fin t → W) → (Fin t → A) → ℝ)
    (hJ : ∀ a, ∑ b, J a b = 1) (hK : ∀ a u, ∑ v, K a u v = 1)
    (w : Fin (t+1) → W) :
    ∑ l, e396_lift_prepend J K w l = 1 := by
  rw [e396_lift_cons_sum]
  simp [e396_lift_prepend,← mul_sum,hK,hJ]

omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prepend_col (J : W → A → ℝ)
    (K : W → (Fin t → W) → (Fin t → A) → ℝ)
    (p : (Fin (t+1) → W) → ℝ) (m : W → ℝ)
    (hm : ∀ a, ∑ u : Fin t → W, p (Fin.cons a u) = m a)
    (hJ : ∀ b, ∑ a, m a * J a b = (∑ a, m a) / (Fintype.card A : ℝ))
    (hK : ∀ a v, ∑ u : Fin t → W, p (Fin.cons a u) * K a u v =
      m a / (Fintype.card A : ℝ)^t) (l : Fin (t+1) → A) :
    ∑ w, p w * e396_lift_prepend J K w l = (∑ w, p w) / (Fintype.card A : ℝ)^(t+1) := by
  rw [e396_lift_cons_sum,e396_lift_cons_sum p]
  trans ∑ a, (m a * J a (l 0)) / (Fintype.card A : ℝ)^t
  · apply sum_congr rfl
    intro a ha
    simp only [e396_lift_prepend,Fin.cons_zero,Fin.tail_cons]
    simp_rw [show ∀ u : Fin t → W, p (Fin.cons a u) * (J a (l 0) * K a u (Fin.tail l)) =
      p (Fin.cons a u) * K a u (Fin.tail l) * J a (l 0) from fun u => by ring]
    rw [← sum_mul,hK,div_mul_eq_mul_div]
  · simp only [← sum_div,hJ,hm,pow_succ',div_div]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prepend_cost (ρ : W → A) (J : W → A → ℝ)
    (K : W → (Fin t → W) → (Fin t → A) → ℝ)
    (p : (Fin (t+1) → W) → ℝ) (m : W → ℝ)
    (hm : ∀ a, ∑ u : Fin t → W, p (Fin.cons a u) = m a)
    (hJ : ∀ a, ∑ b, J a b = 1) (hK : ∀ a u, ∑ v, K a u v = 1) :
    (∑ w, ∑ l, (p w * e396_lift_prepend J K w l) * e396_lift_cost ρ w l) =
      (∑ a, ∑ b, (m a * J a b) * (if ρ a ≠ b then 1 else 0)) +
      (∑ a, ∑ u : Fin t → W, ∑ v, (p (Fin.cons a u) * K a u v) * e396_lift_cost ρ u v) := by
  have he (a : W) (u : Fin t → W) :
      (∑ l, (p (Fin.cons a u) * e396_lift_prepend J K (Fin.cons a u) l) *
        e396_lift_cost ρ (Fin.cons a u) l) =
      (∑ b, (p (Fin.cons a u) * J a b) * (if ρ a ≠ b then 1 else 0)) +
      (∑ v, (p (Fin.cons a u) * K a u v) * e396_lift_cost ρ u v) := by
    rw [e396_lift_cons_sum]
    simp only [e396_lift_prepend_cons,e396_lift_cost_cons,mul_add,sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro b _
      simp_rw [show ∀ v, p (Fin.cons a u) * (J a b * K a u v) *
          (if ρ a ≠ b then 1 else 0) =
        (p (Fin.cons a u) * J a b * (if ρ a ≠ b then 1 else 0)) * K a u v
        from fun v => by ring]
      rw [← mul_sum,hK,mul_one]
    · rw [sum_comm]
      apply sum_congr rfl
      intro v _
      simp_rw [show ∀ b, p (Fin.cons a u) * (J a b * K a u v) * e396_lift_cost ρ u v =
        (p (Fin.cons a u) * K a u v * e396_lift_cost ρ u v) * J a b
        from fun b => by ring]
      rw [← mul_sum,hJ,mul_one]
  rw [e396_lift_cons_sum]
  simp only [he,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [← sum_mul,hm]
end

                   
section
open Finset
open scoped Classical

variable {A J : Type} [Nonempty A] [Nonempty J] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq J]

omit [Nonempty A] [Nonempty J] [Fintype A] [Fintype J] [DecidableEq J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_fresh_cons {t : ℕ} (a : E396LiftLabel A J) (w : E396LiftWord A J t)
    (O : Finset A) (ha : ¬(a.1 ∈ O ∨ a.2.1 ∈ O)) (hd : a.1 ≠ a.2.1)
    (hw : e396LiftFresh (insert a.1 (insert a.2.1 O)) (List.ofFn w)) :
    e396LiftFresh O (List.ofFn (Fin.cons a w)) := by
  simp only [e396LiftFresh,e396LiftLetters,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
    List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    mem_insert] at *
  grind

omit [Nonempty J] [DecidableEq J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_hit (J : Type) [Fintype J] (O : Finset A) :
    ((univ.filter fun a : E396LiftLabel A J => a.1 ∈ O ∨ a.2.1 ∈ O).card : ℝ) ≤
      2*O.card*(Fintype.card (E396LiftLabel A J):ℝ)/(Fintype.card A:ℝ) := by
  rw [← sum_boole]
  trans ∑ a : E396LiftLabel A J, ((if a.1 ∈ O then (1:ℝ) else 0) +
      (if a.2.1 ∈ O then (1:ℝ) else 0))
  · apply sum_le_sum
    intro a _
    split_ifs <;> norm_num
    grind
  · have hs : (∑ a : A, if a ∈ O then (1:ℝ) else 0) = O.card := by simp
    simp only [Fintype.sum_prod_type,sum_add_distrib]
    change (∑ a : A, ∑ _ : A, ∑ _ : J, if a ∈ O then (1:ℝ) else 0) + (∑ _ : A, ∑ a : A, ∑ _ : J, if a ∈ O then (1:ℝ) else 0) ≤ _
    simp only [sum_const,card_univ,nsmul_eq_mul,
      ← mul_sum,hs,E396LiftLabel,Fintype.card_prod,Nat.cast_mul]
    field_simp
    ring_nf
    exact le_rfl

omit [Nonempty J] [DecidableEq J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_equal (J : Type) [Fintype J] :
    (∑ a : E396LiftLabel A J, if a.1 = a.2.1 then (1:ℝ) else 0) =
      (Fintype.card (E396LiftLabel A J):ℝ)/(Fintype.card A:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change (∑ a : A, ∑ b : A, ∑ _ : J, if a = b then (1:ℝ) else 0) = _
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  simp [E396LiftLabel,Fintype.card_prod]
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_collision (T : ℕ) (O : Finset A) :
    ((univ.filter fun w : E396LiftWord A J T => ¬e396LiftFresh O (List.ofFn w)).card:ℝ) ≤
      2*T*(O.card + 2*T)*(Fintype.card (E396LiftLabel A J):ℝ)^T/(Fintype.card A:ℝ) := by
  let L := (Fintype.card (E396LiftLabel A J) : ℝ)
  let M := (Fintype.card A : ℝ)
  have hL : 0 < L := by unfold L; positivity
  have hM : 0 < M := by unfold M; positivity
  induction T generalizing O with
  | zero =>
    rw [← sum_boole]
    simp [e396LiftFresh,e396LiftLetters]
  | succ T ih =>
    let C := 2*T*((O.card:ℝ)+2+2*T)*L^T/M
    let B (a : E396LiftLabel A J) := (if a.1 ∈ O ∨ a.2.1 ∈ O then (1:ℝ) else 0) +
      (if a.1 = a.2.1 then (1:ℝ) else 0)
    have hB : ∑ a, B a ≤ 2*O.card*L/M + L/M := by
      unfold B
      rw [sum_add_distrib,e396_lift_equal, sum_boole]
      exact add_le_add_left (e396_lift_hit J O) _
    have hstep (a : E396LiftLabel A J) :
        (∑ w : E396LiftWord A J T, if ¬e396LiftFresh O (List.ofFn (Fin.cons a w)) then (1:ℝ)
          else 0) ≤ L^T * B a + C := by
      let S := insert a.1 (insert a.2.1 O)
      have hs : (S.card:ℝ) ≤ (O.card:ℝ)+2 := by
        have h : S.card ≤ O.card + 2 := by
          unfold S
          exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
        exact_mod_cast h
      trans ∑ w : E396LiftWord A J T, (B a + if ¬e396LiftFresh S (List.ofFn w) then (1:ℝ) else 0)
      · apply sum_le_sum
        intro w _
        by_cases ha : a.1 ∈ O ∨ a.2.1 ∈ O
        · unfold B
          rw [ite_eq_left ha]
          split_ifs <;> norm_num
        by_cases hd : a.1 = a.2.1
        · unfold B
          rw [ite_eq_left hd]
          split_ifs <;> norm_num
        by_cases hw : e396LiftFresh S (List.ofFn w)
        · rw [ite_eq_right (not_not.mpr (e396_lift_fresh_cons a w O ha hd hw))]
          simp [B,ha,hd,hw]
        simp only [B,ite_eq_right ha,ite_eq_right hd,ite_eq_left hw]
        split <;> norm_num
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole]
      simp only [E396LiftWord,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      refine add_le_add le_rfl ((ih S).trans ?_)
      unfold C L M
      gcongr
    rw [← sum_boole,e396_lift_cons_sum]
    refine (sum_le_sum (fun a _ => hstep a)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) le_rfl).trans ?_
    change L^T * (2*O.card*L/M + L/M) + L * C ≤ 2*((T+1:ℕ):ℝ)*
        (O.card + 2*((T+1:ℕ):ℝ))*L^(T+1)/M
    unfold C
    push_cast
    field_simp
    rw [pow_succ]
    linarith only [show 0 ≤ (4*(T:ℝ)+3)*L^T*L by positivity]
end

               
section
open Finset

variable {V A J C : Type} {T B D t s : ℕ} {σ α c ε : ℝ} {cost a b : ℕ → ℕ}
    {G : E396LiftGraph V (E396LiftLabel A J)}
    [DecidableEq A] [Fintype V] [Fintype A] [Fintype J]
    [Nonempty A] [Nonempty J] [DecidableEq J]
    {R : E396LiftLaw G C} {Q : R.Chart} {U W : Finset V}
    {Z : E396LiftDraw V A J B t} {κ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftDraw.Sound.lost
    (S : Z.Sound R Q W (a t) (b t) α ε σ)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (ht : T ≤ t) (hD : t ≤ D) (hW : W ⊆ U) {x : V} (hx : x ∈ W)
    (hl : ((R.lost 16 Q U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J)) :
    ((R.lost 32 (Z.chart R) W x).card:ℝ) ≤
      (κ + 2*ε) * Fintype.card (E396LiftLabel A J) := by
  classical
  let L : ℝ := Fintype.card (E396LiftLabel A J)
  let E := univ.filter (fun a : E396LiftLabel A J => a.1 ∈ Z.primes ∨ a.2.1 ∈ Z.primes)
  let F := Z.refused R Q (a t) (b t) x 1
  let f (w : E396LiftWord A J 1) := w 0
  have hc : (E.card : ℝ) ≤ ε * L := by
    apply (e396_lift_hit J Z.primes).trans
    rw [Z.primes_card,Nat.cast_mul,div_le_iff₀ (by positivity)]
    have hL : 0 ≤ L := by unfold L; positivity
    change 2*((B:ℝ)*t)*L ≤ ε*L*_
    linarith only [mul_le_mul_of_nonneg_right (H.deletion t ht hD) hL]
  have hf : ((F.image f).card:ℝ) ≤ ε * L := by
    have hh := S.few x hx 1 (by simp)
    rw [pow_one] at hh
    exact (Nat.cast_le.mpr card_image_le).trans (hh.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right H.hε.le (e396_lift_eta_le H.hσ.le t)) (by positivity)))
  have hs : R.lost 32 (Z.chart R) W x ⊆ R.lost 16 Q U x ∪ (E ∪ F.image f) := by
    intro z hz
    obtain ⟨hok,hy,hn⟩ := R.lost_mem.mp hz
    rw [mem_union,mem_union]
    apply or_iff_not_imp_left.mpr
    intro h₁
    apply or_iff_not_imp_left.mpr
    intro h₂
    have hc' : R.cert 16 Q x [z] :=
      Classical.byContradiction fun hh => h₁ (R.lost_mem.mpr ⟨hok,hW hy,hh⟩)
    have hready : R.ready Q x [z] := ⟨⟨mem_univ _,hok,mem_univ _⟩,hc'⟩
    have hfree : ∀ p ∈ e396LiftLetters [z], p ∉ Z.primes := by
      intro p hp h
      apply h₂
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [e396LiftLetters,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> tauto
    by_contra hn'
    apply hn
    refine S.certify H ht hD hx hy hready hfree ?_
    intro i hi
    apply hn'
    refine mem_image.mpr ⟨fun _ => z,(Z.refused_mem R).mpr ⟨i,?_⟩,rfl⟩
    simpa [List.ofFn_succ] using hi
  have hh := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) (card_union_le _ _)))
  apply (Nat.cast_le (α:=ℝ) |>.mpr hh).trans
  rw [Nat.cast_add,Nat.cast_add]
  unfold L at hc hf
  linarith only [hl,hc,hf]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.initial (R : E396LiftLaw G C) : R.Chart :=
  ⟨∅,fun x p => R.side x [] p,fun x p => R.side_legal x [] p⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.initial_cert (R : E396LiftLaw G C) (x : V)
    (w : E396LiftList A J) :
    R.cert 16 R.initial x w ↔ (e396LiftLetters w).Nodup := by
  classical
  simp [cert,e396LiftFresh,initial,bad]
  exact fun _ => eq_empty_of_forall_notMem fun p hp => notMem_empty p (mem_filter.mp hp).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.initial_edges (R : E396LiftLaw G C)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (U : Finset V) (x : V) :
    ((R.lost 16 R.initial U x).card:ℝ) ≤ ε * Fintype.card (E396LiftLabel A J) := by
  classical
  have h : R.lost 16 R.initial U x ⊆
      univ.filter (fun z : E396LiftLabel A J => z.1 = z.2.1) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra he
    exact (R.lost_mem.mp hz).2.2 ((R.initial_cert x _).mpr (by simp [e396LiftLetters,he]))
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h)).trans
  rw [← sum_boole,e396_lift_equal,div_le_iff₀ (by positivity)]
  have he : (1:ℝ) ≤ ε * Fintype.card A := by
    apply le_trans _ (H.deletion T le_rfl H.hD)
    exact_mod_cast (show 0 < 2*B*T from by have := H.hB; have := H.hT; positivity)
  have := mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (E396LiftLabel A J)))
  linarith only [this]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.initial_rich (R : E396LiftLaw G C)
    (H : E396LiftBounds (Fintype.card A) (Fintype.card J) T B D cost a b σ α c ε)
    (hU : G.core T c U) :
    R.rich 16 R.initial U T (e396_lift_F B D T) (4*e396_lift_eta σ T) := by
  classical
  intro x hx O hO
  let L : ℝ := Fintype.card (E396LiftLabel A J)
  let Bad := univ.filter (fun w : E396LiftWord A J T => ¬e396LiftFresh O (List.ofFn w))
  have hs : G.paths U x T ⊆ R.good 16 R.initial U x O T ∪ Bad := by
    intro w hw
    rw [mem_union]
    apply or_iff_not_imp_right.mpr
    intro h
    have hf : e396LiftFresh O (List.ofFn w) :=
      Classical.byContradiction fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact R.good_mem.mpr ⟨G.mem_paths.mp hw,(R.initial_cert x _).mpr hf.1,hf.2⟩
  have hc : (Bad.card:ℝ) ≤ c/2*L^T := by
    apply (e396_lift_collision (J:=J) T O).trans
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add
      (Nat.cast_le (α:=ℝ) |>.mpr hO) (le_refl (2*(T:ℝ)))) (by positivity : 0 ≤ 2*(T:ℝ))
    have h2 := mul_le_mul_of_nonneg_right (h1.trans H.forbidden)
      (by unfold L; positivity : 0 ≤ L^T)
    exact h2.trans_eq (by ring)
  have he := (hU x hx).trans (Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add] at he
  have hc' := mul_le_mul_of_nonneg_right H.chunk (by unfold L; positivity : 0 ≤ L^T)
  unfold L at hc hc'
  linarith only [hc,he,hc']
end

              
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) [Fintype L]

                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.labels (U : Finset V) (x : V) : Finset L := by
  classical
  exact univ.filter (fun a => G.ok x a ∧ G.step x a ∈ U)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_labels {U : Finset V} {x : V} {a : L} :
    a ∈ G.labels U x ↔ G.ok x a ∧ G.step x a ∈ U := by
  classical
  simp [labels]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.arcs (x y : V) : Finset L := by
  classical
  exact univ.filter (fun a => G.ok x a ∧ G.step x a = y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_arcs {x y : V} {a : L} :
    a ∈ G.arcs x y ↔ G.ok x a ∧ G.step x a = y := by
  classical
  simp [arcs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.rev_mem {x y : V} {a : L} (ha : a ∈ G.arcs x y) :
    G.rev a ∈ G.arcs y x := by
  obtain ⟨hok,rfl⟩ := G.mem_arcs.mp ha
  exact G.mem_arcs.mpr (G.back x a hok)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.kernel (x y : V) : ℝ :=
  ((G.arcs x y).card : ℝ) / Fintype.card L

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.kernel_nonneg (x y : V) : 0 ≤ G.kernel x y := by
  unfold kernel
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.kernel_symm (x y : V) : G.kernel x y = G.kernel y x := by
  have he : (G.arcs x y).card = (G.arcs y x).card :=
    card_bij' (fun a _ => G.rev a) (fun a _ => G.rev a)
      (fun _ ha => G.rev_mem ha) (fun _ ha => G.rev_mem ha)
      (fun a _ => G.invol a) (fun a _ => G.invol a)
  rw [kernel,kernel,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.paths_card_zero {U : Finset V} {x : V} (hx : x ∈ U) :
    (G.paths U x 0).card = 1 := by
  classical
  have he : G.paths U x 0 = univ := by
    ext w
    simp only [G.mem_paths, List.ofFn_zero, G.walk_nil, hx,mem_univ]
  rw [he, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.paths_card_succ {U : Finset V} {x : V} (hx : x ∈ U) (t : ℕ) :
    (G.paths U x (t+1)).card =
      ∑ a ∈ G.labels U x, (G.paths U (G.step x a) t).card := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (t+1) => L)
  have he (a : L) (w : Fin t → L) :
      G.walk U x (List.ofFn (e (a,w))) ↔
        (G.ok x a ∧ G.step x a ∈ U) ∧ G.walk U (G.step x a) (List.ofFn w) := by
    change G.walk U x (List.ofFn (Fin.cons a w)) ↔ _
    rw [List.ofFn_cons, G.walk_cons]
    exact ⟨fun h => ⟨⟨h.2.1,G.walk_start h.2.2⟩,h.2.2⟩,fun h => ⟨hx,h.1.1,h.2⟩⟩
  unfold paths labels
  simp only [card_filter]
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : G.ok x a ∧ G.step x a ∈ U
  · simp only [he,ha,true_and,ite_true]
  · simp only [he,ha,false_and,ite_false,sum_const_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.paths_card_rec {U : Finset V} {x : V} (hx : x ∈ U) (t : ℕ) :
    (G.paths U x (t+1)).card =
      ∑ y ∈ U, (G.arcs x y).card * (G.paths U y t).card := by
  classical
  have hm (a : L) (ha : a ∈ G.labels U x) : G.step x a ∈ U := (G.mem_labels.mp ha).2
  rw [G.paths_card_succ hx, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun y hy => ?_
  have he : (G.labels U x).filter (fun a => G.step x a = y) = G.arcs x y := by
    ext a
    simp only [mem_filter,G.mem_labels,G.mem_arcs]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hy⟩,h.2⟩⟩
  rw [he,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun a ha => by rw [(G.mem_arcs.mp ha).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_zero {U : Finset V} {x : V} (hx : x ∈ U) :
    G.survive U x 0 = 1 := by
  rw [survive,G.paths_card_zero hx,Nat.cast_one,pow_zero,div_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_one {U : Finset V} {x : V} (hx : x ∈ U) :
    G.survive U x 1 = ((G.labels U x).card : ℝ) / Fintype.card L := by
  have hu : (G.paths U x 1).card = (G.labels U x).card := by
    rw [G.paths_card_succ hx]
    simpa using sum_congr (s₁ := G.labels U x) (g := fun _ => 1) rfl
      (fun a ha => G.paths_card_zero (G.mem_labels.mp ha).2)
  rw [survive,hu,pow_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_succ {U : Finset V} {x : V} (hx : x ∈ U) (t : ℕ) :
    G.survive U x (t+1) = ∑ y ∈ U, G.kernel x y * G.survive U y t := by
  simp only [survive,kernel,G.paths_card_rec hx,Nat.cast_sum,Nat.cast_mul,pow_succ',
    Finset.sum_div,div_mul_div_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_nonneg (U : Finset V) (x : V) (t : ℕ) :
    0 ≤ G.survive U x t := by
  unfold survive
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_mono {U W : Finset V} (h : U ⊆ W) (x : V) (t : ℕ) :
    G.survive U x t ≤ G.survive W x t := by
  have hs : G.paths U x t ⊆ G.paths W x t :=
    fun _ hw => G.mem_paths.mpr (G.walk_mono h (G.mem_paths.mp hw))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

variable [Nonempty L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_le_one (U : Finset V) (x : V) (t : ℕ) :
    G.survive U x t ≤ 1 := by
  have hc := card_le_univ (G.paths U x t)
  rw [Fintype.card_fun,Fintype.card_fin] at hc
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_antitone {U : Finset V} {x : V} (hx : x ∈ U) :
    Antitone (G.survive U x) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing x with
  | zero =>
    rw [G.survive_zero hx]
    exact G.survive_le_one _ _ _
  | succ t ih =>
    rw [G.survive_succ hx (t+1),G.survive_succ hx t]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih hy) (G.kernel_nonneg x y)
end

              
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) [Fintype L]

                                                                   
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.mixed (U W : Finset V) (j n : ℕ) : ℝ :=
  ∑ x ∈ W, G.survive U x j * G.survive W x n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_left {W U : Finset V} (h : W ⊆ U) (n : ℕ) :
    G.mixed U W 0 n = ∑ x ∈ W, G.survive W x n := by
  refine sum_congr rfl fun x hx => ?_
  rw [G.survive_zero (h hx),one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_right (U W : Finset V) (j : ℕ) :
    G.mixed U W j 0 = ∑ x ∈ W, G.survive U x j := by
  refine sum_congr rfl fun x hx => ?_
  rw [G.survive_zero hx,mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_move {W U : Finset V} (h : W ⊆ U) (j n : ℕ) :
    G.mixed U W (j+1) n =
      ∑ x ∈ U, G.survive U x j * (∑ y ∈ W, G.kernel x y * G.survive W y n) := by
  calc
    _ = ∑ y ∈ W, ∑ x ∈ U, G.survive U x j * (G.kernel x y * G.survive W y n) := by
      refine sum_congr rfl fun y hy => ?_
      rw [G.survive_succ (h hy),sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [G.kernel_symm y x]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_self_step (U : Finset V) (j n : ℕ) :
    G.mixed U U (j+1) n = G.mixed U U j (n+1) := by
  rw [G.mixed_move (Subset.refl U)]
  refine sum_congr rfl fun x hx => ?_
  rw [G.survive_succ hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mass_succ (U : Finset V) (n : ℕ) :
    (∑ x ∈ U, G.survive U x (n+1)) =
      ∑ x ∈ U, G.survive U x 1 * G.survive U x n := by
  rw [← G.mixed_left (Subset.refl U),← G.mixed_self_step]
  rfl

variable [DecidableEq V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_step {W U : Finset V} (h : W ⊆ U) (j n : ℕ) :
    G.mixed U W (j+1) n ≤ G.mixed U W j (n+1) +
      ∑ x ∈ U \ W, G.survive U x j * G.survive U x (n+1) := by
  rw [G.mixed_move h,← sum_sdiff h,add_comm]
  apply add_le_add
  · refine sum_le_sum fun x hx => ?_
    rw [G.survive_succ hx]
  · refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (G.survive_nonneg _ _ _)
    rw [G.survive_succ (mem_sdiff.mp hx).1]
    refine le_trans (sum_le_sum (s := W) (g := fun y => G.kernel x y * G.survive U y n)
      (fun y _ => mul_le_mul_of_nonneg_left (G.survive_mono h y n) (G.kernel_nonneg x y))) ?_
    exact sum_le_sum_of_subset_of_nonneg h fun y _ _ =>
      mul_nonneg (G.kernel_nonneg x y) (G.survive_nonneg _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mixed_loss {W U : Finset V} (h : W ⊆ U) (j n : ℕ) :
    (∑ x ∈ U, G.survive U x (j+n)) ≤ G.mixed U W j n +
      ∑ l ∈ range (n+1), ∑ x ∈ U \ W, G.survive U x (j+l) * G.survive U x (n-l) := by
  induction n generalizing j with
  | zero =>
    rw [G.mixed_right,sum_range_one,← sum_sdiff h,add_comm]
    simp only [Nat.add_zero,Nat.sub_zero]
    apply add_le_add le_rfl
    refine sum_le_sum fun x hx => ?_
    rw [G.survive_zero (mem_sdiff.mp hx).1,mul_one]
  | succ n ih =>
    rw [show j+n.succ = j+1+n by omega]
    refine le_trans (ih (j+1)) ?_
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_add_right]
    rw [add_comm _ (∑ x ∈ U \ W, G.survive U x j * G.survive U x n.succ),← add_assoc]
    refine add_le_add (G.mixed_step h j n) ?_
    refine sum_le_sum fun l _ => ?_
    rw [show j+1+l = j+(l+1) by omega]

                                                                       
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mass_loss {W U : Finset V} (h : W ⊆ U) (n : ℕ) :
    (∑ x ∈ U, G.survive U x n) - (∑ x ∈ W, G.survive W x n) ≤
      ∑ l ∈ range (n+1), ∑ x ∈ U \ W, G.survive U x l * G.survive U x (n-l) := by
  rw [sub_le_iff_le_add,add_comm]
  simpa only [Nat.zero_add,G.mixed_left h] using G.mixed_loss h 0 n

variable [Nonempty L]

omit [DecidableEq V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.survive_product {U : Finset V} {x : V} (hx : x ∈ U) (T j : ℕ) :
    G.survive U x j * G.survive U x (2*T-j) ≤ G.survive U x T := by
  by_cases hj : T ≤ j
  · exact (mul_le_of_le_one_right (G.survive_nonneg _ _ _) (G.survive_le_one _ _ _)).trans
      (G.survive_antitone hx hj)
  · exact (mul_le_of_le_one_left (G.survive_nonneg _ _ _) (G.survive_le_one _ _ _)).trans
      (G.survive_antitone hx (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_loss (T : ℕ) {W U : Finset V} (h : W ⊆ U) :
    G.potential T U - G.potential T W ≤
      (2*(T:ℝ)+1) * ∑ x ∈ U \ W, G.survive U x T := by
  refine le_trans (G.mass_loss h (2*T)) ?_
  calc
    _ ≤ ∑ _l ∈ range (2*T+1), ∑ x ∈ U \ W, G.survive U x T := by
      exact sum_le_sum fun l _ => sum_le_sum fun x hx =>
        G.survive_product (mem_sdiff.mp hx).1 T l
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; rfl
end

               
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) [Fintype L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.badLabels (x : V) : Finset L := by
  classical
  exact univ.filter (fun a => ¬G.ok x a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_badLabels {x : V} {a : L} :
    a ∈ G.badLabels x ↔ ¬G.ok x a := by
  classical
  simp [badLabels]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.missing [Fintype V] : ℝ :=
  (∑ x : V, ((G.badLabels x).card:ℝ)) / Fintype.card L

variable [Nonempty L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.missing_eq [Fintype V] :
    G.missing = (Fintype.card V:ℝ) - ∑ x : V, G.survive univ x 1 := by
  classical
  have he : (Fintype.card V:ℝ) = ∑ _x : V, (1:ℝ) := by simp
  rw [missing,sum_div,he,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hbad : G.badLabels x = (G.labels univ x)ᶜ := by
    ext a
    simp [G.mem_badLabels,G.mem_labels]
  have htot : (G.badLabels x).card + (G.labels univ x).card = Fintype.card L := by
    rw [hbad,card_compl_add_card]
  rw [G.survive_one hx,eq_sub_iff_add_eq,← add_div,← Nat.cast_add,htot,div_self (by positivity)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.sum_survive_le_card (U W : Finset V) (n : ℕ) :
    (∑ x ∈ W, G.survive U x n) ≤ W.card := by
  calc
    _ ≤ ∑ _x ∈ W, (1:ℝ) := sum_le_sum fun x _ => G.survive_le_one U x n
    _ = _ := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_le_card (T : ℕ) (U : Finset V) :
    G.potential T U ≤ U.card := G.sum_survive_le_card U U (2*T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mass_lower (U : Finset V) (n : ℕ) :
    (U.card:ℝ) - n * ((U.card:ℝ) - ∑ x ∈ U, G.survive U x 1) ≤
      ∑ x ∈ U, G.survive U x n := by
  induction n with
  | zero =>
    have he : (∑ x ∈ U, G.survive U x 0) = ∑ _x ∈ U, (1:ℝ) :=
      sum_congr rfl fun x hx => G.survive_zero hx
    simp [he]
  | succ n ih =>
    have hs : (∑ x ∈ U, (G.survive U x n - (1 - G.survive U x 1))) ≤
        ∑ x ∈ U, G.survive U x 1 * G.survive U x n := by
      refine sum_le_sum fun x _ => ?_
      have h := mul_nonneg (sub_nonneg.mpr (G.survive_le_one U x 1))
        (sub_nonneg.mpr (G.survive_le_one U x n))
      linarith only [h]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
    rw [G.mass_succ U n,Nat.cast_succ]
    linarith only [ih,hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_lower (T : ℕ) (U : Finset V) :
    (U.card:ℝ) - 2*(T:ℝ)*((U.card:ℝ) - ∑ x ∈ U, G.survive U x 1) ≤
      G.potential T U := by
  simpa only [potential,Nat.cast_mul,Nat.cast_ofNat] using G.mass_lower U (2*T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_univ [Fintype V] (T : ℕ) :
    (Fintype.card V:ℝ) - 2*(T:ℝ)*G.missing ≤ G.potential T univ := by
  rw [G.missing_eq]
  simpa only [card_univ] using G.potential_lower T univ

variable [DecidableEq V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_sdiff (T : ℕ) (U F : Finset V) :
    G.potential T U - G.potential T (U \ F) ≤ (2*(T:ℝ)+1) * F.card := by
  have hs : U \ (U \ F) ⊆ F := by
    intro x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact by_contra fun hf => hn (mem_sdiff.mpr ⟨hu,hf⟩)
  refine le_trans (G.potential_loss T (sdiff_subset (s := U) (t := F))) ?_
  exact mul_le_mul_of_nonneg_left
    ((G.sum_survive_le_card _ _ _).trans (Nat.cast_le.mpr (card_le_card hs))) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.potential_erase (T : ℕ) {U : Finset V} {x : V} (hx : x ∈ U) :
    G.potential T U - G.potential T (U.erase x) ≤ (2*(T:ℝ)+1) * G.survive U x T := by
  have he : U \ U.erase x = {x} := by
    ext y
    simp only [mem_sdiff,mem_erase,mem_singleton]
    exact ⟨fun h => by_contra fun hn => h.2 ⟨hn,h.1⟩,
      fun h => h.symm ▸ ⟨hx,fun hh => hh.1 rfl⟩⟩
  simpa only [he,sum_singleton] using G.potential_loss T (erase_subset x U)

                                                                         
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.prune (T : ℕ) {c : ℝ} (hc : 0 ≤ c) (U F : Finset V) :
    ∃ W ⊆ U \ F, G.core T c W ∧ G.potential T U - G.potential T W ≤
      (2*(T:ℝ)+1) * (c * ((U \ W).card:ℝ) + F.card) := by
  let score (Z : Finset V) := G.potential T Z - (2*(T:ℝ)+1) * c * Z.card
  have hn : (U \ F).powerset.Nonempty := ⟨U \ F,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨W,hw,hmax⟩ := exists_max_image _ score hn
  have hs := mem_powerset.mp hw
  refine ⟨W,hs,?_,?_⟩
  · intro x hx
    have hm := hmax (W.erase x) (mem_powerset.mpr ((erase_subset x W).trans hs))
    dsimp only [score] at hm
    rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one] at hm
    have hp : (2*(T:ℝ)+1)*c ≤ (2*(T:ℝ)+1) * G.survive W x T := by
      linarith only [hm,G.potential_erase T hx]
    have hsurv : c ≤ G.survive W x T :=
      le_of_mul_le_mul_left hp (by positivity)
    exact (le_div_iff₀ (by positivity)).mp hsurv
  · have hm := hmax (U \ F) (mem_powerset.mpr (Subset.refl _))
    dsimp only [score] at hm
    have hwU : W ⊆ U := hs.trans sdiff_subset
    have hcost : (2*(T:ℝ)+1)*c*((U \ F).card:ℝ) ≤ (2*(T:ℝ)+1)*c*U.card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
    rw [card_sdiff_of_subset hwU,Nat.cast_sub (card_le_card hwU)]
    linarith only [hm,hcost,G.potential_sdiff T U F]
end

                
section
open Finset

variable {V L : Type} (G : E396LiftGraph V L) [Fintype L]

                                                                       
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mass_loss_card [DecidableEq V] [Nonempty L]
    {W U : Finset V} (h : W ⊆ U) (n : ℕ) :
    (∑ x ∈ U, G.survive U x n) - (∑ x ∈ W, G.survive W x n) ≤
      ((n:ℝ)+1) * (U \ W).card := by
  refine le_trans (G.mass_loss h n) ?_
  calc
    _ ≤ ∑ _l ∈ range (n+1), ∑ _x ∈ U \ W, (1:ℝ) := by
      exact sum_le_sum fun l _ => sum_le_sum fun x _ =>
        (mul_le_of_le_one_right (G.survive_nonneg U x l)
          (G.survive_le_one U x (n-l))).trans (G.survive_le_one _ _ _)
    _ = _ := by simp

variable [Fintype V]

                                                                     
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.budget (T : ℕ) (c : ℝ) (U : Finset V) (z : ℝ) : Prop :=
  G.potential T univ - G.potential T U ≤
    (2*(T:ℝ)+1) * (c * ((Fintype.card V:ℝ) - U.card) + z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget_init (T : ℕ) (c : ℝ) :
    G.budget T c univ 0 := by
  simp [budget]

variable {G} {T : ℕ} {c z Z : ℝ} {U W : Finset V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.mono (hb : G.budget T c U z) (h : z ≤ Z) :
    G.budget T c U Z :=
  le_trans hb (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.extend [DecidableEq V] (hb : G.budget T c U z)
    (h : W ⊆ U) (hp : G.potential T U - G.potential T W ≤
      (2*(T:ℝ)+1) * (c * ((U \ W).card:ℝ) + Z)) :
    G.budget T c W (z+Z) := by
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)] at hp
  unfold budget at hb ⊢
  linarith only [hb,hp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget_chain [DecidableEq V] (G : E396LiftGraph V L)
    (S : ℕ → Finset V) (b : ℕ → ℝ) (n : ℕ) (h0 : S 0 = univ)
    (hs : ∀ i < n, S (i+1) ⊆ S i)
    (hp : ∀ i < n, G.potential T (S i) - G.potential T (S (i+1)) ≤
      (2*(T:ℝ)+1) * (c * ((S i \ S (i+1)).card:ℝ) + b i)) :
    G.budget T c (S n) (∑ i ∈ range n, b i) := by
  induction n with
  | zero =>
    rw [h0,range_zero,sum_empty]
    exact G.budget_init T c
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => hs i (by omega)) (fun i hi => hp i (by omega))).extend
      (hs n (by omega)) (hp n (by omega))

variable [Nonempty L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.prune [DecidableEq V] (hb : G.budget T c U z)
    (hc : 0 ≤ c) (F : Finset V) (hF : (F.card:ℝ) ≤ Z) :
    ∃ W ⊆ U \ F, G.core T c W ∧ G.budget T c W (z+Z) := by
  obtain ⟨W,hw,hcW,hp⟩ := G.prune T hc U F
  exact ⟨W,hw,hcW,(hb.extend (hw.trans sdiff_subset) hp).mono (by gcongr)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.sharp (hb : G.budget T c U z) :
    (1-(2*(T:ℝ)+1)*c) * ((Fintype.card V:ℝ) - U.card) ≤
      2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*z := by
  unfold budget at hb
  linarith only [hb,G.potential_univ T,G.potential_le_card T U]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.potential_loss (hb : G.budget T c U z) (hc : 0 ≤ c) :
    (Fintype.card V:ℝ) - G.potential T U ≤
      2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) := by
  have hn := mul_nonneg (show 0 ≤ 2*(T:ℝ)+1 by positivity)
    (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) U.card))
  unfold budget at hb
  linarith only [hb,hn,G.potential_univ T]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.card_loss (hb : G.budget T c U z) (hc : 0 ≤ c) :
    (Fintype.card V:ℝ) - U.card ≤
      2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) := by
  exact le_trans (sub_le_sub_left (G.potential_le_card T U) _) (hb.potential_loss hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.mass_loss (hb : G.budget T c U z) (hc : 0 ≤ c)
    {n : ℕ} (hn : n ≤ 2*T) :
    (Fintype.card V:ℝ) - (∑ x ∈ U, G.survive U x n) ≤
      2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) := by
  have hp : G.potential T U ≤ ∑ x ∈ U, G.survive U x n :=
    sum_le_sum fun _ hx => G.survive_antitone hx hn
  exact le_trans (sub_le_sub_left hp _) (hb.potential_loss hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.edge_loss (hb : G.budget T c U z) (hc : 0 ≤ c)
    (hT : 0 < T) :
    (Fintype.card V:ℝ) - (∑ x ∈ U, G.survive U x 1) ≤
      2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) :=
  hb.mass_loss hc (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.edge_card_loss (hb : G.budget T c U z) (hc : 0 ≤ c)
    (hT : 0 < T) :
    (Fintype.card V:ℝ) * Fintype.card L - (∑ x ∈ U, ((G.labels U x).card:ℝ)) ≤
      (2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z)) * Fintype.card L := by
  have he : (∑ x ∈ U, ((G.labels U x).card:ℝ) / Fintype.card L) =
      (∑ x ∈ U, G.survive U x 1) := sum_congr rfl fun _ hx => (G.survive_one hx).symm
  have hp : 0 < (Fintype.card L:ℝ) := by positivity
  rw [← div_le_iff₀ hp,sub_div,mul_div_cancel_right₀ _ hp.ne',sum_div,he]
  exact hb.edge_loss hc hT
end

                  
section
open Finset

noncomputable section

variable {V W L : Type} [Fintype V] [DecidableEq V] [Fintype W]

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Batch.mass (f : V → W → ℝ) (u : V → W) : ℝ := ∏ x, f x (u x)

open E396Batch

omit [Fintype W] [DecidableEq V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_nonneg {f : V → W → ℝ} (hf : ∀ x a, 0 ≤ f x a) (u : V → W) :
    0 ≤ mass f u := prod_nonneg fun _ _ => hf _ _

omit [Fintype W] [DecidableEq V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_pos {f : V → W → ℝ} (hf : ∀ x a, 0 ≤ f x a) {u : V → W}
    (hu : 0 < mass f u) (x : V) : 0 < f x (u x) := by
  refine lt_of_le_of_ne (hf _ _) fun he => hu.ne' ?_
  exact prod_eq_zero (mem_univ x) he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_sum {f : V → W → ℝ} (hf : ∀ x, ∑ a, f x a = 1) :
    ∑ u, mass f u = 1 := by
  simpa only [mass,hf,prod_const_one] using (Fintype.prod_sum f).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_slot {f : V → W → ℝ} (hf : ∀ x, ∑ a, f x a = 1) (x : V) (C : W → ℝ) :
    ∑ u, mass f u * C (u x) = ∑ a, f x a * C a := by
  let g (i : V) (a : W) := f i a * (if i = x then C a else 1)
  have he (u : V → W) : (∏ i, g i (u i)) = mass f u * C (u x) := by
    simp only [g,prod_mul_distrib,Fintype.prod_ite_eq',mass]
  have hs (i : V) : ∑ a, g i a = if i = x then (∑ a, f x a * C a) else 1 := by
    by_cases h : i = x <;> simp [h,g,hf]
  simpa only [he,hs,Fintype.prod_ite_eq'] using (Fintype.prod_sum g).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_cross {f : V → W → ℝ} (hf : ∀ x, ∑ a, f x a = 1) {x y : V}
    (hxy : x ≠ y) (C D : W → ℝ) :
    ∑ u, mass f u * (C (u x) * D (u y)) = (∑ a, f x a * C a) * (∑ b, f y b * D b) := by
  let g (i : V) (a : W) :=
    f i a * ((if i = x then C a else 1) * (if i = y then D a else 1))
  have he (u : V → W) : (∏ i, g i (u i)) = mass f u * (C (u x) * D (u y)) := by
    simp only [g,prod_mul_distrib,Fintype.prod_ite_eq',mass]
  have hs (i : V) : ∑ a, g i a =
      (if i = x then (∑ a, f x a * C a) else 1) *
      (if i = y then (∑ a, f y a * D a) else 1) := by
    by_cases hx : i = x
    · subst i; simp [g,hxy]
    by_cases hy : i = y
    · subst i; simp [g,hxy.symm]
    simp [g,hx,hy,hf]
  simpa only [he,hs,prod_mul_distrib,Fintype.prod_ite_eq'] using (Fintype.prod_sum g).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.mass_pair [DecidableEq W] {f : V → W → ℝ}
    (hf : ∀ x, ∑ a, f x a = 1) {x y : V} (hxy : x ≠ y) (C : W → W → ℝ) :
    ∑ u, mass f u * C (u x) (u y) = ∑ a, ∑ b, f x a * f y b * C a b := by
  have he (u : V → W) :
      C (u x) (u y) = ∑ b, C (u x) b * (if u y = b then 1 else 0) := by simp
  simp_rw [he,mul_sum]
  rw [sum_comm]
  trans ∑ b, (∑ a, f x a * C a b) * f y b
  · apply sum_congr rfl
    intro b _
    simpa using mass_cross hf hxy (fun a => C a b) (fun d => if d=b then 1 else 0)
  rw [sum_comm (f:=fun a b => f x a * f y b * C a b)]
  simp only [sum_mul,mul_right_comm]


end
end

                   
section
open Finset
noncomputable section

open E396Batch

variable {Ω V : Type} [Fintype Ω] {p : Ω → ℝ} {B : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_first (hp : ∑ z, p z = 1) (C : Ω → ℝ) :
    ∑ u : Fin B → Ω, mass (fun _ => p) u * (∑ i, C (u i)) =
      (B:ℝ) * ∑ z, p z * C z := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mass_slot (f:=fun _ : Fin B => p) (fun _ => hp),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sum]

                                                               
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_second (hp : ∑ z, p z = 1) (C : Ω → ℝ) (hc : ∑ z, p z * C z = 0) :
    ∑ u : Fin B → Ω, mass (fun _ => p) u * (∑ i, C (u i))^2 =
      (B:ℝ) * ∑ z, p z * C z^2 := by
  have he (i j : Fin B) : ∑ u : Fin B → Ω, mass (fun _ => p) u * (C (u i) * C (u j)) =
      if i = j then ∑ z, p z * C z^2 else 0 := by
    split
    · rename_i h
      subst j
      simp only [← sq]
      exact mass_slot (f:=fun _ : Fin B => p) (fun _ => hp) i (fun z => C z^2)
    · rename_i h
      rw [mass_cross (f:=fun _ : Fin B => p) (fun _ => hp) h C C,hc,zero_mul]
  have hsq (u : Fin B → Ω) : (∑ i, C (u i))^2 = ∑ i, ∑ j, C (u i) * C (u j) := by
    rw [sq,sum_mul_sum]
  simp_rw [hsq,mul_sum]
  rw [sum_comm]
  trans (∑ _ : Fin B, ∑ z, p z * C z^2)
  · apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [he,sum_ite_eq,mem_univ,ite_true]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_chebyshev (hp0 : ∀ z, 0 ≤ p z) (hp : ∑ z, p z = 1) (hB : 0 < B)
    {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (D : Ω → ℝ)
    (hD : ∀ z, 0 ≤ D z ∧ D z ≤ 2*t) (hd : ∑ z, p z * D z ≤ α*t/2) :
    ∑ u : Fin B → Ω, mass (fun _ => p) u *
      (if α * B * t < ∑ i, D (u i) then 1 else 0) ≤ 16 / (α^2 * B) := by
  rcases ht.eq_or_lt with rfl | ht
  · have he (z : Ω) : D z = 0 := le_antisymm (by simpa using (hD z).2) (hD z).1
    simp only [he,sum_const_zero,mul_zero,lt_self_iff_false,ite_false]
    positivity
  let m := ∑ z, p z * D z
  have hm : 0 ≤ m := sum_nonneg fun z _ => mul_nonneg (hp0 z) (hD z).1
  have hm' : m ≤ 2*t := by
    calc
      _ ≤ ∑ z, p z * (2*t) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hD z).2 (hp0 z)
      _ = _ := by rw [← sum_mul,hp,one_mul]
  let C z := D z - m
  have hc : ∑ z, p z * C z = 0 := by
    simp only [C,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
    exact sub_self _
  have hv : ∑ z, p z * C z^2 ≤ (2*t)^2 := by
    calc
      _ ≤ ∑ z, p z * (2*t)^2 := by
        apply sum_le_sum
        intro z _
        refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
        have h := hD z
        unfold C
        exact sq_le_sq' (by linarith) (by linarith)
      _ = _ := by rw [← sum_mul,hp,one_mul]
  let r := α * (B:ℝ) * t / 2
  have hr : 0 < r := by unfold r; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [sum_mul]
  calc
    _ ≤ ∑ u : Fin B → Ω, mass (fun _ => p) u * (∑ i, C (u i))^2 := by
      apply sum_le_sum
      intro u _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg (fun _ z => hp0 z) _)
      split
      · rename_i hu
        rw [one_mul]
        apply pow_le_pow_left₀ hr.le
        simp only [C,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hv' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) B)
        change (B:ℝ) * m ≤ _ at hv'
        unfold r
        linarith
      · rw [zero_mul]; exact sq_nonneg _
    _ ≤ B * (2*t)^2 := by
      rw [iid_second hp C hc]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by unfold r; field_simp; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.iid_bad_vertices [Fintype V] (hp0 : ∀ z, 0 ≤ p z) (hp : ∑ z, p z = 1)
    (hB : 0 < B) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (D : V → Ω → ℝ)
    (hD : ∀ x z, 0 ≤ D x z ∧ D x z ≤ 2*t) (hd : ∀ x, ∑ z, p z * D x z ≤ α*t/2) :
    ∑ u : Fin B → Ω, mass (fun _ => p) u *
      ((univ.filter (fun x => α * B * t < ∑ i, D x (u i))).card:ℝ) ≤
        16 * Fintype.card V / (α^2 * B) := by
  simp only [← sum_boole,mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun x _ => iid_chebyshev hp0 hp hB hα ht (D x) (hD x) (hd x))) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_comm (Fintype.card V:ℝ)]


end
end

               
section
open Finset
noncomputable section

open E396Batch

variable {V W L : Type} [Fintype V] [DecidableEq V] [Fintype W] [Fintype L]

                                                                    
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Batch.batchMean (f : V → L → W → ℝ) (C : L → (V → W) → (V → W) → ℝ) : ℝ :=
  (Fintype.card L:ℝ)⁻¹ * ∑ l, ∑ u, ∑ v,
    ((∏ x, f x l (u x)) * (∏ y, f y l (v y))) * C l u v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batchMean_pair (f : V → L → W → ℝ) (hf1 : ∀ x l, ∑ w, f x l w = 1)
    (x y : V) (C : L → W → W → ℝ) :
    batchMean f (fun l u v => C l (u x) (v y)) =
      (Fintype.card L:ℝ)⁻¹ * ∑ l, ∑ a, ∑ b, f x l a * f y l b * C l a b := by
  unfold batchMean
  congr 1
  apply sum_congr rfl
  intro l _
  have hn : ∀ x, ∑ w, (fun x => f x l) x w = 1 := fun x => hf1 x l
  change (∑ u, ∑ v, mass (fun x => f x l) u * mass (fun x => f x l) v * C l (u x) (v y)) = _
  simp only [mul_assoc,← mul_sum]
  simp_rw [mass_slot hn y (C l _)]
  exact mass_slot hn x (fun a => ∑ b, f y l b * C l a b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batchMean_sum {ι : Type} (f : V → L → W → ℝ) (s : Finset ι)
    (C : ι → L → (V → W) → (V → W) → ℝ) :
    batchMean f (fun l u v => ∑ i ∈ s, C i l u v) = ∑ i ∈ s, batchMean f (C i) := by
  unfold batchMean
  rw [← mul_sum]
  congr 1
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro l _
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s:=s)]
  simp only [mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batchMean_const_mul (f : V → L → W → ℝ) (a : ℝ)
    (C : L → (V → W) → (V → W) → ℝ) :
    batchMean f (fun l u v => a * C l u v) = a * batchMean f C := by
  unfold batchMean
  simp only [mul_sum,mul_left_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batchMean_add (f : V → L → W → ℝ) (C D : L → (V → W) → (V → W) → ℝ) :
    batchMean f (fun l u v => C l u v + D l u v) = batchMean f C + batchMean f D := by
  simp only [batchMean,mul_add,sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.batchMean_list (f : V → L → W → ℝ) (hf1 : ∀ x l, ∑ w, f x l w = 1)
    (C : L → ℝ) :
    batchMean f (fun l _ _ => C l) = (Fintype.card L:ℝ)⁻¹ * ∑ l, C l := by
  unfold batchMean
  congr 1
  apply sum_congr rfl
  intro l _
  have hn : ∀ x, ∑ w, (fun x => f x l) x w = 1 := fun x => hf1 x l
  change (∑ u, ∑ v, mass (fun x => f x l) u * mass (fun x => f x l) v * C l) = C l
  rw [← show 1 * C l = C l by ring]
  simp only [← sum_mul,← mul_sum,mass_sum hn,one_mul,mul_one]

                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Batch.Trial (V W L : Type) := L × (V → W) × (V → W)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Batch.weight (f : V → L → W → ℝ) (z : Trial V W L) : ℝ :=
  (Fintype.card L:ℝ)⁻¹ *
    (mass (fun x => f x z.1) z.2.1 * mass (fun x => f x z.1) z.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.weighted_sum (f : V → L → W → ℝ) (C : L → (V → W) → (V → W) → ℝ) :
    ∑ z, weight f z * C z.1 z.2.1 z.2.2 = batchMean f C := by
  simp only [batchMean,Fintype.sum_prod_type,weight,mass,mul_assoc,mul_sum]

omit [Fintype W] [DecidableEq V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.weight_nonneg {f : V → L → W → ℝ} (hf0 : ∀ x l w, 0 ≤ f x l w) (z : Trial V W L) :
    0 ≤ weight f z :=
  mul_nonneg (by positivity)
    (mul_nonneg (mass_nonneg (fun x a => hf0 x _ a) _) (mass_nonneg (fun x a => hf0 x _ a) _))

omit [Fintype W] [DecidableEq V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.weight_pos {f : V → L → W → ℝ} (hf0 : ∀ x l w, 0 ≤ f x l w)
    {z : Trial V W L} (hz : 0 < weight f z) (x : V) :
    0 < f x z.1 (z.2.1 x) ∧ 0 < f x z.1 (z.2.2 x) := by
  have hp := pos_of_mul_pos_right hz (by positivity : 0 ≤ (Fintype.card L:ℝ)⁻¹)
  have hn := fun a b => hf0 a z.1 b
  exact ⟨mass_pos hn (pos_of_mul_pos_left hp (mass_nonneg hn _)) x,
    mass_pos hn (pos_of_mul_pos_right hp (mass_nonneg hn _)) x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Batch.weight_sum [Nonempty L] {f : V → L → W → ℝ} (hf1 : ∀ x l, ∑ w, f x l w = 1) :
    ∑ z, weight f z = 1 := by
  have h := weighted_sum f (fun _ _ _ => 1)
  rw [batchMean_list f hf1 (fun _ => 1)] at h
  simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ (by positivity :
    (Fintype.card L:ℝ) ≠ 0)] using h


end
end
