import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part061RedB04
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part007RedA01

-- RedB05. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/B05.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
variable [YoungWuDegree]

section
noncomputable section
namespace R63
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62
variable {I J : Type} (P : Pack I J)
variable [Fintype J] {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
abbrev action (p : ℕ) [Fact p.Prime] := parity p core * twist P p
def color (p : ℕ) [Fact p.Prime] (f : Axis → Bool) :=
  sign ℂ_[p] f * R52.orient P ℂ_[p] f
theorem action_pull : Pull (action P p) (whirl (flipAll P)) (fun x => color P p x.face) := by
  intro x i
  change _=(sign ℂ_[p] i.face * R52.orient P ℂ_[p] i.face)*x (whirl (flipAll P) i)
  rw [action,mul_apply_eq_comp,signed,Equiv.refl_apply,twisted,mul_assoc]
theorem action_solo {v : Axis} (e : ∀ a t, legAt P a t≠v) (u : Tile)
    (f : u.face v=false) : color P p (raised v u)= -color P p u.face := by
  rw [color,color,flip_sign _ _ f,raised,orient_fix P _ _ e,neg_mul]
theorem action_pair (a : J × Bool) (s : Bool) (u : Tile) (f : u.face (legAt P a s)=false) :
    color P p (raised (legAt P a s) u)=
    -(tone ℂ_[p] (u.face (legAt P a (!s)))*color P p u.face) := by
  rw [color,color,flip_sign _ _ f,raised,orient_move P _ a s _ f,neg_mul,mul_left_comm]
theorem act_move (a : J × Bool) (s : Bool) :
    Moves (axisSlot (curveChart h) D (legAt P a s))
      (axisSlot (curveChart h) D (legAt P a (!s))) (action P p).toLinearMap :=
  spin_moves D h (action_pull P) (by rw [dir_leg,Bool.not_not]) (action_pair P a s)
end R63
end
end

section
noncomputable section
namespace R63
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62
variable {I J : Type} (P : Pack I J)
variable [Fintype J] {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
def indexAt (S : Set Axis) :=
  trOn (sectionSpace (curveChart h) D z S) (action P p).toLinearMap
variable {S : Set Axis} {v : Axis}
theorem collapse (hz : z≠0) (b : Back (flipAll P) S)
    (e : direction (flipAll P) v=v) (q : ∀ a s, legAt P a s≠v)
    (l : v∉S) (u : Onto (curveChart h) D z S v) :
    indexAt P D h z S=indexAt P D h z (insert v S) :=
  by
    apply one_at (curveChart h) D z (A:=action P p) hz core_ready l u
    · exact spin_keeps D h z (action_pull P) b
    · exact spin_low (action_pull P (p:=p)) e
    intro x
    have ax := @spin_odd _ p hp D h v (flipAll P) (action P p) (color P p)
      (action_pull P (p:=p)) e (action_solo P (p:=p) (v:=v) q) x
    rw [ax]
theorem collapse_pair (hz : z≠0) (b : Back (flipAll P) S)
    (a : J × Bool) (l : legAt P a false∉S) (r : legAt P a true∉S)
    (u : Onto (curveChart h) D z S (legAt P a false))
    (t : Onto (curveChart h) D z (insert (legAt P a false) S) (legAt P a true)) :
    indexAt P D h z S=indexAt P D h z (insert (legAt P a true) (insert (legAt P a false) S)) :=
  two_at _ _ _ hz core_ready (show legAt P a false≠legAt P a true from leg_free P a false)
    l r u t (spin_keeps D h z (action_pull P) b)
    (act_move P D h a false) (act_move P D h a true)
theorem gaussian (hz : z≠0) (b : Bool) :
    indexAt P D h z (before b)=indexAt P D h z (insert (G0 b) (before b)) := by
  have u : Back (flipAll P) (before b) := by
    intro i l
    cases b
    · exact (show False from l).elim
    have e : i=G0 false := by simpa [before] using l
    exact ⟨i,l,by rw [e,dir_g]⟩
  exact collapse P D h z hz u (dir_g _ b) (fun a t => leg_g P a t b)
    (fresh b) (g_onto D h hz b)
end R63
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
def reorder (p : ℕ) [Fact p.Prime] (σ : Perm) : Op ℂ_[p] Tile :=
  (exists_pull (whirl σ) (c:=fun _ => (1:ℂ_[p])) (by simp)).choose
theorem ordered (σ : Perm) :
    Pull (reorder p σ) (whirl σ) (fun x => (fun _ : Axis → Bool => (1:ℂ_[p])) x.face) :=
  (exists_pull (whirl σ) (c:=fun _ => (1:ℂ_[p])) (by simp)).choose_spec
theorem follows (σ : Perm) (x : Board p) (v : Tile) :
    reorder p σ x v=x (whirl σ v) := by rw [ordered,one_mul]
theorem dir_mul (σ τ : Perm) (i : Axis) : direction (σ*τ) i=direction σ (direction τ i) := by
  revert i
  refine split_axis ?_ ?_ ?_ <;> intros <;> rfl
theorem dir_id (i : Axis) : direction 1 i=i := by
  revert i
  refine split_axis ?_ ?_ ?_ <;> intros <;> rfl
theorem whirl_mul (σ τ : Perm) (v : Tile) : whirl (σ*τ) v=whirl τ (whirl σ v) :=
  Key.ext (funext fun i => congrArg v.face (dir_mul σ τ i))
    (funext fun i => congrArg v.pos (dir_mul σ τ i))
theorem whirl_id (v : Tile) : whirl 1 v=v :=
  Key.ext (funext fun i => congrArg v.face (dir_id i))
    (funext fun i => congrArg v.pos (dir_id i))
theorem reorder_mul (σ τ : Perm) (x : Board p) :
    reorder p (σ*τ) x=reorder p σ (reorder p τ x) := by
  apply box_ext
  intro i
  rw [follows,follows,follows,whirl_mul]
theorem reorder_id (x : Board p) : reorder p 1 x=x := by
  apply box_ext
  intro i
  rw [follows,whirl_id]
theorem swap_at (x : Board p) (i j : Label) :
    reorder p (Equiv.swap i j) x= -x ↔ Against x i j := by
  constructor
  · intro e v
    rw [← follows,e]
    rfl
  intro e
  exact box_ext fun v => (follows _ _ _).trans (e v)
theorem dir_back (σ : Perm) : Back σ axes := by
  intro i g
  obtain ⟨j,rfl⟩ := (direction σ).surjective i
  exact ⟨j,fun e => g (congrArg (direction σ) e),rfl⟩
end R64
end
end

section
noncomputable section
namespace R63
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62
structure Fit (S : Set Axis) : Prop where
  no : S0∉S
  has : ∀ b, G0 b∈S
  prior : ∀ j, U j∈S → X j∈S
variable {S : Set Axis} {i : Label} {b : Bool}
theorem Fit.plus (f : Fit S) (e : b=true → X i∈S) : Fit (insert (B0 i b) S) := by
  refine ⟨by simp only [Set.mem_insert_iff];exact not_or.mpr ⟨by simp [S0,B0],f.no⟩,
    fun a => Set.mem_insert_of_mem _ (f.has a),?_⟩
  intro j h
  rcases Set.mem_insert_iff.mp h with d|g
  · have q : j=i ∧ true=b := by simpa [U,B0] using d
    rw [q.1]
    exact Set.mem_insert_of_mem _ (e q.2.symm)
  exact Set.mem_insert_of_mem _ (f.prior _ g)
variable {p : ℕ} [Fact p.Prime] (D : Scale p) (h : 1344≤p) {z : ℂ_[p]}
theorem fit_onto (hz : z≠0) (f : Fit S) (e : b=true → X i∈S)
    (l : B0 i b∉S) : Onto (curveChart h) D z S (B0 i b) := by
  cases b
  · change X i∉S at l
    exact x_onto i D h hz (fun t g =>
      ⟨fun a => f.no (a ▸ g),fun a => l (a ▸ g),fun a => l (f.prior i (a ▸ g))⟩)
  change U i∉S at l
  let T := S \ {X i}
  have a (t) (g : t∈T) : Far i t :=
    ⟨fun a => f.no (a ▸ g.1),g.2,fun a => l (a ▸ g.1)⟩
  have m (b) : G0 b∈T := ⟨f.has b,by simp [G0,X,B0]⟩
  have k : insert (X i) T=S := by
    ext t
    by_cases q : t=X i
    · simp [q,e rfl]
    simp [T,q]
  have u := u_onto i D h hz a m
  rw [k] at u
  exact u
end R63
end
end

section
noncomputable section
namespace R63
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62
variable {I J : Type} (P : Pack I J)
variable [Fintype J] {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
structure Stage (S : Set Axis) : Prop where
  good : Fit S
  back : Back (flipAll P) S
  same : indexAt P D h z ∅=indexAt P D h z S
theorem start (hz : z≠0) : ∃ S, Stage P D h z S := by
  refine ⟨insert (G0 true) (before true),?_,?_,?_⟩
  · refine ⟨by simp [before,S0,G0],?_,?_⟩
    · intro b
      cases b <;> simp [before]
    intro j t
    simp [before,G0,U,B0] at t
  · intro i g
    refine ⟨i,g,?_⟩
    simp [before] at g
    rcases g with rfl|rfl <;> rfl
  have a := gaussian P D h z hz false
  have f : insert (G0 false) (before false)=before true := by simp [before]
  rw [f] at a
  exact a.trans (gaussian P D h z hz true)
variable {S : Set Axis}
theorem solo_step (hz : z≠0) (u : Stage P D h z S) (i : I) (b : Bool)
    (e : b=true → X (solo P i)∈S) (g : B0 (solo P i) b∉S) :
    Stage P D h z (insert (B0 (solo P i) b) S) := by
  have t : direction (flipAll P) (B0 (solo P i) b)=B0 (solo P i) b := by rw [dir_b,flip_single]
  exact ⟨u.good.plus e,u.back.one t,u.same.trans (collapse P D h z hz u.back t
    (fun a s => leg_solo P i a s b) g (fit_onto D h hz u.good e g))⟩
omit [Fintype J] in
theorem absent_reverse (u : Back (flipAll P) S) {a : J × Bool} {s : Bool}
    (g : legAt P a s∉S) : legAt P a (!s)∉S := by
  intro m
  obtain ⟨v,w,y⟩ := u _ m
  have e := (direction (flipAll P)).injective (y.trans (dir_leg P a s).symm)
  exact g (e ▸ w)
theorem pair_step (hz : z≠0) (u : Stage P D h z S) (j : J) (b : Bool)
    (e : ∀ t, b=true → X (pair P j t)∈S)
    (g : ∀ t, legAt P (j,b) t∉S) :
    Stage P D h z (insert (legAt P (j,b) true) (insert (legAt P (j,b) false) S)) := by
  let a := (j,b)
  have f : Fit (insert (legAt P a false) S) := u.good.plus (e false)
  have v (s : b=true) : X (pair P j true)∈insert (legAt P a false) S :=
    Set.mem_insert_of_mem _ (e true s)
  have m : legAt P a true∉insert (legAt P a false) S := by
    rw [Set.mem_insert_iff]
    exact not_or.mpr ⟨leg_free P a true,g true⟩
  exact ⟨f.plus v,u.back.two (dir_leg P a false) (dir_leg P a true),
    u.same.trans (collapse_pair P D h z hz u.back a (g false) (g true)
      (fit_onto D h hz u.good (e false) (g false)) (fit_onto D h hz f v m))⟩
theorem complete (hz : z≠0) (m : Maximal (Stage P D h z) S)
    (b : Bool) (e : b=true → ∀ i, X i∈S) (i : Label) : B0 i b∈S := by
  refine split_labels P (M:=fun i => B0 i b∈S) ?_ ?_ i
  · intro a
    by_contra g
    have y := solo_step P D h z hz m.1 a b (fun t => e t _) g
    exact g (m.2 y (Set.subset_insert _ _) (Set.mem_insert _ _))
  intro j t
  by_contra g
  have f (s : Bool) : legAt P (j,b) s∉S := by
    change legAt P (j,b) t∉S at g
    have l := absent_reverse P m.1.back g
    cases t <;> cases s
    · exact g
    · exact l
    · exact l
    exact g
  have y := pair_step P D h z hz m.1 j b (fun _ h => e h _) f
  have d := m.2 y (Set.Subset.trans (Set.subset_insert _ _) (Set.subset_insert _ _))
  apply g
  apply d
  cases t
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  exact Set.mem_insert _ _
theorem all_reached (hz : z≠0) : indexAt P D h z ∅=indexAt P D h z axes := by
  let U := {S | Stage P D h z S}
  obtain ⟨S,m⟩ := U.toFinite.exists_maximal (start P D h z hz)
  change Maximal (Stage P D h z) S at m
  have allX : ∀ i, X i∈S := complete P D h z hz m false (by simp)
  have allU : ∀ i, R56.U i∈S := complete P D h z hz m true (fun _ => allX)
  have d : S=axes := by
    ext a
    revert a
    refine split_axis ?_ (fun b => iff_of_true (m.1.good.has b) (axes_g b)) ?_
    · exact iff_of_false m.1.good.no (fun h => h rfl)
    rintro i (_|_)
    · exact iff_of_true (allX i) (axes_b i false)
    exact iff_of_true (allU i) (axes_b i true)
  exact d ▸ m.1.same
end R63
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
def pane (t : Bool) :=
  carrier (curveChart h) D z axes (fun f => allOn axes f ∧ f S0=t)
theorem pane_fin (hz : z≠0) (t : Bool) : FiniteDimensional ℂ_[p] (pane D h z t) :=
  finite_carrier _ _ _ _ hz _
variable {t : Bool} {x : Board p}
theorem mark_and (B F : Faces Axis) :
    Marked (fun f => B f ∧ F f) x ↔ Marked B x ∧ Marked F x :=
  ⟨fun a => ⟨fun v g => (a v g).1,fun v g => (a v g).2⟩,
    fun a v g => ⟨a.1 v g,a.2 v g⟩⟩
theorem logic {A B C F : Prop} : (A ∧ (B ∧ F) ∧ C) ↔ ((A ∧ B ∧ C) ∧ F) := by tauto
theorem pane_mem :
    x∈pane D h z t ↔ x∈relative D h z ∧ Marked (fun f => f S0=t) x := by
  rw [pane,relative,carried,carried]
  rw [mark_and (B:=allOn axes) (F:=fun f => f S0=t),logic]
theorem re_keeps (σ : Perm) (t : Bool) :
    Keeps (pane D h z t) (reorder p σ).toLinearMap := by
  intro x u
  rw [pane_mem] at u ⊢
  refine ⟨spin_keeps D h z (c:=fun _ => (1:ℂ_[p])) (ordered σ) (dir_back σ) _ u.1,?_⟩
  intro v g
  change reorder p σ x v≠0 at g
  rw [follows] at g
  exact u.2 (whirl σ v) g
end R64
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
abbrev ds := R47.diff (curveChart h) D S0
theorem ds_comm (σ : Perm) (x : Board p) :
    ds D h (reorder p σ x)=reorder p σ (ds D h x) := by
  apply box_ext
  intro u
  unfold ds
  rw [spin_der D h (c:=fun _ => (1:ℂ_[p])) (ordered σ) (dir_s σ),one_mul,follows]
theorem ds_into {x : Board p} (m : x∈pane D h z true) :
    ds D h x∈pane D h z false := by
  have f := (stable_slot (curveChart h) D z axes core_ready
    (show S0∉axes from fun h => h rfl)).2 x ((pane_mem D h z).mp m).1
  apply (pane_mem D h z).mpr
  refine ⟨f,fun u g => ?_⟩
  exact (diff_witness (curveChart h) D S0 x u g).1
theorem ds_top {x : Board p} (m : x∈pane D h z true) (l : ds D h x=0) :
    x∈Root ((curveChart h).frob D) z ∧ Cycle (curveChart h) D x := by
  apply (carrier_end _ _ _).mp
  have e : insert S0 axes=Set.univ := by ext i;simp [axes];tauto
  rw [← e,higher_iff]
  exact ⟨m,l⟩
end R64
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {I J : Type} [Fintype J] (P : Pack I J)
variable (K : Type) [Field K]
theorem orient_top (f : Axis → Bool) (a : allOn axes f) :
    R52.orient P K f=1 := by
  have e (i : Label) (b : Bool) := a _ (axes_b i b)
  unfold R52.orient
  apply prod_eq_one
  intro j _
  simp [orientation,e,swapSign]
omit [Fintype J] in
theorem top_parity (f : Axis → Bool) (a : allOn axes f) :
    sign K f=tone K (f S0) := by
  have e (i : Label) (b : Bool) : f (B0 i b)=true := a _ (axes_b i b)
  have d (b : Bool) : f (G0 b)=true := a _ (axes_g b)
  rw [sign,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,
    Fintype.prod_unique,Fintype.prod_bool]
  change tone K (f S0) * (((if f (G0 true) then -1 else 1)*(if f (G0 false) then -1 else 1))*
    ∏ i, ∏ t, if f (B0 i t) then (-1:K) else 1) = _
  simp [d,e]
theorem tr_congr {V : Type} [AddCommGroup V] [Module K V] {W : Submodule K V}
    {A B : Module.End K V} (b : Keeps W B) (c : ∀ x∈W, A x=B x) :
    trOn W A=trOn W B := by
  have a : Keeps W A := fun x e => (c x e).symm ▸ b x e
  rw [tr_eq a,tr_eq b]
  congr 1
  exact LinearMap.ext fun x => Subtype.ext (c _ x.property)
end R64
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
variable {I J : Type} [Fintype J] (P : Pack I J)
variable {t : Bool} {x : Board p}
theorem pane_action (m : x∈pane D h z t) :
    action P p x = tone ℂ_[p] t • reorder p (flipAll P) x := by
  let σ := flipAll P
  have g : reorder p σ x∈pane D h z t := re_keeps D h z σ t x m
  obtain ⟨_,b,_⟩ := (carried _ _ _ _ _).mp g
  apply box_ext
  intro v
  change action P p x v = tone ℂ_[p] t * reorder p σ x v
  rw [action_pull,← follows]
  by_cases e : reorder p σ x v=0
  · change color P p v.face*reorder p σ x v=_
    rw [e,mul_zero,mul_zero]
  have l := b v e
  have a : color P p v.face=tone ℂ_[p] t := by
    rw [color,orient_top P _ _ l.1,top_parity _ _ l.1,l.2,mul_one]
  exact congrArg (· * reorder p σ x v) a
def chi (t : Bool) (σ : Perm) := trOn (pane D h z t) (reorder p σ).toLinearMap
def deltaChi (σ : Perm) := chi D h z false σ-chi D h z true σ
theorem pane_tr :
    trOn (pane D h z false) (action P p).toLinearMap+
    trOn (pane D h z true) (action P p).toLinearMap=deltaChi D h z (flipAll P) := by
  have lo (y) (m : y∈pane D h z false) :
      (action P p).toLinearMap y=(reorder p (flipAll P)).toLinearMap y := by
    rw [show (action P p).toLinearMap y=action P p y from rfl,pane_action D h z P m]
    simp [tone]
  have hi (y) (m : y∈pane D h z true) :
      (action P p).toLinearMap y=(-(reorder p (flipAll P)).toLinearMap) y := by
    rw [show (action P p).toLinearMap y=action P p y from rfl,pane_action D h z P m]
    simp [tone]
  rw [tr_congr _ (re_keeps D h z _ false) lo,tr_congr _ (re_keeps D h z _ true).neg hi,
    tr_neg (re_keeps D h z _ true),deltaChi,sub_eq_add_neg]
  rfl
theorem flip_trace (hz : z≠0) :
    trOn (Root ((curveChart h).frob D) z) (action P p).toLinearMap =
      deltaChi D h z (flipAll P) := by
  have y : trOn (Root ((curveChart h).frob D) z) (action P p).toLinearMap =
      trOn (relative D h z) (action P p).toLinearMap := by
    have a := all_reached P D h z hz
    unfold indexAt sectionSpace at a
    rw [carrier_start] at a
    exact a
  have b := spin_keeps D h z (action_pull P) (dir_back (flipAll P))
  have r := p_short (curveChart h) D S0 z axes
  have := finite_carrier (curveChart h) D z axes hz (allOn axes)
  rw [y]
  exact (r.trace b (fun w _ => spin_low (action_pull P) (dir_s _) w)).trans (pane_tr D h z P)
end R64
end
end

section
noncomputable section
namespace R64
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56 R57 R58 R59 R60 R61 R62 R63
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
theorem found {x : Board p} (m : x∈pane D h z true) (g : x≠0) (e : ds D h x=0) :
    ∃ y : Board p, y≠0 ∧ R48.Cycle (curveChart h) D y ∧ (curveChart h).frob D y=z • y := by
  have b := (carrier_end (curveChart h) D z).mpr (ds_top D h z m e)
  have a := fixed_stable D (curveChart h) Set.univ (allOn Set.univ)
  obtain ⟨y,k,u,l⟩ := R54.extract (z:=z) a b.2 g b.1
  have r : y∈Root ((curveChart h).frob D) z := by
    rw [Root,Module.End.mem_maxGenEigenspace]
    refine ⟨1,?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr l
  exact ⟨y,u,((carrier_end _ _ _).mp ⟨r,k⟩).2,l⟩
open Module
theorem large_kernel {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {L M : Submodule K V} [FiniteDimensional K M]
    (F : V →ₗ[K] V) (a : ∀ x∈L, F x∈M) (b : finrank K M < finrank K L) :
    ∃ x∈L, x≠0 ∧ F x=0 := by
  by_contra! u
  let f := (F.comp L.subtype).codRestrict M (fun x => a x.val x.property)
  have t : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x e
    exact Subtype.ext (by
      by_contra l
      exact u _ x.property l (congrArg Subtype.val e))
  exact (not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective t)) b
end R64
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (R : Family K E) {i j k : Label} {x : E} {S : Finset Label}
theorem braid (a : i≠k) (b : j≠k) (x : E) :
    sw R i j (sw R i k x)=sw R j k (sw R i j x) := by
  have e := move R (Equiv.swap i j) i k x
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne a.symm b.symm] at e
  exact e
theorem centre (a : i≠j) (c : j≠k) (x : E) :
    sw R i k (sw R j k x)=sw R i j (sw R i k x) := by
  have e := move R (Equiv.swap i k) j k x
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne a.symm c,sw_flip R j i] at e
  exact e
theorem shift_sign (a : i≠k) (b : j≠k) (f : sw R i j x= -x) :
    sw R i j (sw R i k x)= -sw R j k x := by rw [braid R a b,f,map_neg]
theorem three (a : i≠j) (b : i≠k) (c : j≠k) (u : x∈R.W) (f : sw R i j x= -x) :
    sw R i k x-sw R i j (sw R i k x)=x := by
  let t := sw R i k x+sw R j k x-x
  have m : t∈R.W := R.W.sub_mem (R.W.add_mem (R.inv _ _ u) (R.inv _ _ u)) u
  have v : sw R j i x= -x := (congrArg (· x) (sw_flip R j i)).trans f
  have h := shift_sign R b c f
  have g := shift_sign R c b v
  rw [sw_flip R j i] at g
  have l : sw R i j t= -t := by
    unfold t
    rw [map_sub,map_add,h,g,f]
    abel
  have r : sw R i k t= -t := by
    unfold t
    rw [map_sub,map_add,sw_twice,centre R a c,h]
    abel
  have w : sw R j k t= -t := by
    unfold t
    rw [map_sub,map_add,sw_twice,centre R a.symm b,sw_flip R j i,g]
    abel
  have z := R.triple i j k a b c t m l r w
  rw [h,sub_neg_eq_add]
  exact sub_eq_zero.mp z
end R65
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (R : Family K E) {i j k : Label} {x : E} {S : Finset Label}
def extension (i : Label) (S : Finset Label) (x : E) := x+∑ k∈S, sw R i k x
theorem rest (e : i≠j) (g : j≠k) (h : sw R k j x=x) :
    sw R i j (sw R i k x)=sw R i k x := by
  have u := move R (Equiv.swap i k) k j x
  rw [h,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne e.symm g] at u
  exact u.symm
theorem extend_sym (a : i∉S) (m : x∈symmetric R S) :
    extension R i S x∈symmetric R (insert i S) := by
  obtain ⟨v,b⟩ := (sym_iff _ _ _).mp m
  have h (k) (g : k∈S) : i≠k := fun t => a (t.symm ▸ g)
  refine hub R (R.W.add_mem v (R.W.sum_mem fun _ _ => R.inv _ _ v)) ?_
  intro j l
  unfold extension
  rw [← add_sum_erase _ _ l,map_add,map_add,sw_twice,map_sum]
  have u (k) (d : k∈S.erase j) : sw R i j (sw R i k x)=sw R i k x :=
    rest R (h j l) (mem_erase.mp d).1.symm (b k (mem_erase.mp d).2 j l)
  rw [sum_congr rfl u,add_left_comm]
def skew (i j : Label) : Module.End K E := LinearMap.id-sw R i j
theorem skew_apply (i j : Label) (x : E) : skew R i j x=x-sw R i j x := rfl
theorem skew_extend (a : i∉S) (b : j∉S) (c : i≠j) (m : x∈anti R S i j) :
    skew R i j (extension R i S x) = (S.card+2 : K) • x := by
  obtain ⟨u,t⟩ := (anti_iff _ _ _ _ _).mp m
  have g (k) (d : k∈S) : skew R i j (sw R i k x)=x :=
    three R c (fun e => a (e.symm ▸ d)) (fun e => b (e.symm ▸ d)) (s_sub R _ u) t
  rw [extension,map_add,map_sum,sum_congr rfl g,sum_const,skew_apply,t,sub_neg_eq_add, add_smul,two_smul,Nat.cast_smul_eq_nsmul,add_comm]
end R65
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (R : Family K E) {i j k : Label} {x : E} {S : Finset Label}
variable (a : i∉S) (b : j∉S)
include a b in
theorem skew_into (m : x∈symmetric R S) : skew R i j x∈anti R S i j := by
  rw [anti_iff,skew_apply]
  exact ⟨(symmetric R S).sub_mem m (s_keep R (outside a b) _ m),by
    rw [map_sub,sw_twice,neg_sub]⟩
theorem skew_ker (c : i≠j) (b : j∉S) :
    x∈symmetric R (insert j (insert i S)) ↔ x∈symmetric R (insert i S) ∧ skew R i j x=0 := by
  rw [skew_apply,sub_eq_zero]
  constructor
  · intro m
    exact ⟨s_small R (subset_insert _ _) m,((sym_iff _ _ _).mp m).2 i
      (mem_insert_of_mem (mem_insert_self _ _)) j (mem_insert_self _ _) |>.symm⟩
  rintro ⟨m,g⟩
  apply insert_s R m
  intro k l
  rcases mem_insert.mp l with rfl|l
  · rw [sw_flip,g.symm]
  by_cases q : i=k
  · rw [← q,sw_flip,g.symm]
  have f : j≠k := fun t => b (t.symm ▸ l)
  have h := braid R (Ne.symm (Ne.symm q)) f x
  have s := ((sym_iff R _ _).mp m).2 i (mem_insert_self _ _) k (mem_insert_of_mem l)
  rw [s,g.symm] at h
  exact h.symm
variable [CharZero K]
include a b in
theorem skew_short (c : i≠j) :
    Short (symmetric R (insert i S)) (anti R S i j)
      (symmetric R (insert j (insert i S))) (skew R i j) := by
  refine ⟨fun _ m => skew_into R a b (s_small R (subset_insert i S) m),?_,
    fun _ => skew_ker R c b⟩
  intro y m
  have e := extend_sym R a ((anti_iff _ _ _ _ _).mp m).1
  refine ⟨(S.card+2 : K)⁻¹ • extension R i S y,(symmetric R _).smul_mem _ e,?_⟩
  rw [map_smul,skew_extend R a b c m,inv_smul_smul₀]
  exact_mod_cast (show S.card+2≠0 by omega)
end R65
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (R : Family K E) {i j k : Label} {x : E} {S : Finset Label}
def equalPart (S : Finset Label) (i j : Label) := symmetric R S ⊓ LinearMap.ker (skew R i j)
def character (S : Finset Label) (σ : Perm) := trOn (symmetric R S) (R.A σ)
theorem skew_comm {σ : Perm} (d : σ i=i) (e : σ j=j) (x : E) :
    skew R i j (R.A σ x)=R.A σ (skew R i j x) := by
  rw [skew_apply,skew_apply,map_sub,held R d e]
theorem anti_flip (i j : Label) (x : E) :
    skew R i j (sw R i j x)= -skew R i j x := by
  rw [skew_apply,sw_twice,skew_apply,neg_sub]
theorem sym_fin [FiniteDimensional K R.W] (S : Finset Label) :
    FiniteDimensional K (symmetric R S) :=
  FiniteDimensional.of_injective (Submodule.inclusion (s_sub R S))
    (Submodule.inclusion_injective _)
variable [CharZero K]
theorem split_anti (a : i∉S) (b : j∉S) :
    Short (symmetric R S) (anti R S i j) (equalPart R S i j) (skew R i j) := by
  refine ⟨fun _ => skew_into R a b,?_,fun _ => Iff.rfl⟩
  intro y m
  obtain ⟨w,v⟩ := (anti_iff _ _ _ _ y).mp m
  refine ⟨(2:K)⁻¹ • y,(symmetric R S).smul_mem _ w,?_⟩
  rw [map_smul,skew_apply,v,sub_neg_eq_add,← two_smul K,inv_smul_smul₀ (by norm_num)]
theorem flip_code [FiniteDimensional K R.W] {σ : Perm}
    (a : i∉S) (b : j∉S) (m : fixLabels S σ) (d : σ i=i) (e : σ j=j) :
    character R S σ-character R S (Equiv.swap i j * σ)=
      2*trOn (anti R S i j) (R.A σ) := by
  have := sym_fin R S
  have g := split_anti R a b
  have l := s_keep R m
  have p := g.preserve l (fun x _ => skew_comm R d e x)
  have r : Keeps (symmetric R S) (R.A (Equiv.swap i j * σ)) := by
    intro x h
    rw [R.act]
    exact s_keep R (outside a b) _ (l _ h)
  have q (x) (_ : x∈symmetric R S) :
      skew R i j (R.A (Equiv.swap i j * σ) x)=(-R.A σ) (skew R i j x) := by
    rw [R.act,anti_flip,skew_comm R d e]
    rfl
  have t (x) (h : x∈equalPart R S i j) : R.A (Equiv.swap i j * σ) x=R.A σ x := by
    have f := (g.kernel _).mp h
    rw [skew_apply,sub_eq_zero] at f
    rw [R.act,← held R d e,← f.2]
  rw [character,character,g.trace l (fun x _ => skew_comm R d e x),g.trace r q,
    tr_neg p.1,R64.tr_congr K p.2 t]
  ring
theorem recur [FiniteDimensional K R.W] {σ : Perm}
    (a : i∉S) (b : j∉S) (c : i≠j) (m : fixLabels S σ) (d : σ i=i) (e : σ j=j) :
    character R (insert j (insert i S)) σ =
      character R (insert i S) σ -
      2⁻¹*(character R S σ-character R S (Equiv.swap i j * σ)) := by
  have := sym_fin R (insert i S)
  have p : fixLabels (insert i S) σ := by
    intro k g
    rcases mem_insert.mp g with rfl|l
    · exact d
    exact m k l
  have t := (skew_short R a b c).trace (s_keep R p) (fun x _ => skew_comm R d e x)
  rw [flip_code R a b m d e,← mul_assoc,inv_mul_cancel₀ (by norm_num),one_mul,
    character,character,t,add_sub_cancel_left]
end R65
end
end

section
noncomputable section
namespace R66
open R52 Finset
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Filter Topology R54 R55 R56 R57 R58 R59 R60 R61 R62 R63 R64 R65 Module
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
def actual (t : Bool) : Family ℂ_[p] (Board p) where
  A σ := (reorder p σ).toLinearMap
  one := reorder_id
  act := reorder_mul
  W := pane D h z t
  inv σ := re_keeps D h z σ t
  triple i j k a b c x m d e f :=
    triple_zero D h z a b c ((pane_mem D h z).mp m).1
      ((swap_at x i j).mp d) ((swap_at x i k).mp e) ((swap_at x j k).mp f)
def net (S : Finset Label) (σ : Perm) :=
  character (actual D h z false) S σ-character (actual D h z true) S σ
abbrev full (t : Bool) := symmetric (actual D h z t) univ
theorem full_fin (hz : z≠0) (t : Bool) : FiniteDimensional ℂ_[p] (full D h z t) := by
  have b : FiniteDimensional ℂ_[p] (actual D h z t).W := pane_fin D h z hz t
  exact sym_fin _ _
theorem net_one {S : Finset Label} (e : S.card≤1) (σ : Perm) :
    net D h z S σ=deltaChi D h z σ := by
  rw [net,character,character,s_one _ e,s_one _ e]
  rfl
def countNet : ℤ :=
  (finrank ℂ_[p] (full D h z false) : ℤ)-finrank ℂ_[p] (full D h z true)
theorem trace_id (hz : z≠0) (t : Bool) :
    character (actual D h z t) univ 1=(finrank ℂ_[p] (full D h z t) : ℂ_[p]) := by
  have := full_fin D h z hz t
  have f : (actual D h z t).A 1=LinearMap.id := LinearMap.ext (actual D h z t).one
  rw [character,f]
  exact (tr_scalar _ _ (1:ℂ_[p]) (fun _ _ => (one_smul _ _).symm)).trans (one_mul _)
theorem net_id (hz : z≠0) : net D h z univ 1=(countNet D h z:ℂ_[p]) := by
  rw [net,trace_id D h z hz,trace_id D h z hz,countNet,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast]
end R66
end
end

section
noncomputable section
namespace R66
open R52 Finset
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Filter Topology R54 R55 R56 R57 R58 R59 R60 R61 R62 R63 R64 R65 Module
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
theorem ds_full {x : Board p} (m : x∈full D h z true) :
    ds D h x∈full D h z false := by
  obtain ⟨u,t⟩ := (sym_iff _ _ _).mp m
  refine (sym_iff _ _ _).mpr ⟨ds_into D h z u,?_⟩
  intro i a j b
  have f : reorder p (Equiv.swap i j) x=x := t _ a _ b
  change reorder p (Equiv.swap i j) (ds D h x)=_
  rw [← ds_comm,f]
theorem neg_has (hz : z≠0) (e : countNet D h z<0) :
    ∃ y : Board p, y≠0 ∧ R48.Cycle (curveChart h) D y ∧ (curveChart h).frob D y=z • y := by
  have t : finrank ℂ_[p] (full D h z false) < finrank ℂ_[p] (full D h z true) := by
    unfold countNet at e
    omega
  have := full_fin D h z hz false
  obtain ⟨x,m,g,a⟩ := large_kernel (L:=full D h z true) (M:=full D h z false) (ds D h).toLinearMap (fun _ => ds_full D h z) t
  exact found D h z (s_sub (actual D h z true) univ m) g a
theorem net_recur (hz : z≠0) {S : Finset Label} {i j : Label} {σ : Perm}
    (a : i∉S) (b : j∉S) (c : i≠j) (m : fixLabels S σ) (d : σ i=i) (e : σ j=j) :
    net D h z (insert j (insert i S)) σ =
      net D h z (insert i S) σ -
      2⁻¹*(net D h z S σ-net D h z S (Equiv.swap i j * σ)) := by
  have l : FiniteDimensional ℂ_[p] (actual D h z false).W := pane_fin D h z hz _
  have r : FiniteDimensional ℂ_[p] (actual D h z true).W := pane_fin D h z hz _
  unfold net
  rw [recur (actual D h z false) a b c m d e,recur (actual D h z true) a b c m d e]
  ring
end R66
end
end

section
noncomputable section
namespace R66
open R52 Finset
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Filter Topology R54 R55 R56 R57 R58 R59 R60 R61 R62 R63 R64 R65 Module
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p) (z : ℂ_[p])
open R42
variable {I J : Type} [Fintype J] (P : Pack I J)
theorem paired_comm : Commute (action P p) ((curveChart h).frob D) :=
  whirl_commute D h (action_pull P)
theorem paired_weight (hz : z≠0) :
    wt (Green.lift_comm (paired_comm D h P)) z=deltaChi D h z (flipAll P) := by
  rw [← flip_trace D h z P hz]
  have m : Keeps (Root ((curveChart h).frob D) z) (action P p).toLinearMap :=
    fun _ b => carried_by (curveChart h) D z (paired_comm D h P) b
  rw [tr_eq m]
  rfl
theorem paired_exp {f : ℕ → ℂ_[p]}
    (t : ∀ m, 0 < m → Traced (action P p * (curveChart h).frob D ^ m) (f m)) :
    Expansion f (fun z => deltaChi D h z (flipAll P)) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Tile)
  exact R45.agree (((curveChart h).approx D).series (paired_comm D h P) t)
    (fun _ _ => rfl) (fun z e => paired_weight D h z P e)
theorem starting {f : ℕ → ℂ_[p]} {σ : Perm} (u : Function.Involutive σ)
    (t : ∀ m, 0 < m → Traced (action (bundle u) p * (curveChart h).frob D ^ m) (f m)) :
    Expansion f (fun z => deltaChi D h z σ) := by
  have e := paired_exp D h (bundle u) t
  rw [bundled] at e
  exact e
end R66
end
end

section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
open Classical
variable [Fact p.Prime]
theorem odd_term (n : ℕ) :
    ∑ f, gy ℂ_[p] q (2*n) f = Scale.axis (p:=p) q n := by
  rw [Fintype.sum_bool,gy,gy,Scale.axis,OddSlot]
  split <;> simp [faceVal,sub_eq_add_neg,add_comm]
def bitpair : Bool×Bool ≃ (Bool → Bool) where
  toFun x b := if b then x.2 else x.1
  invFun f := (f false,f true)
  left_inv _ := rfl
  right_inv _ := funext fun b => by cases b <;> rfl
theorem curve_term (n : Bool → ℕ) :
    ∑ f, bx ℂ_[p] q n f = Scale.slot (p:=p) q (n false) (n true) := by
  rw [← bitpair.sum_comp,Fintype.sum_prod_type,Scale.slot]
  by_cases e : R41.Proj (q-1) (n false) (n true)
  · rw [ite_eq_left e]
    by_cases z : n false=0 <;>
      simp only [bx,CurveSlot,e,true_and,Fintype.sum_bool,Fintype.prod_bool,bitpair,Equiv.coe_fn_mk,faceVal] <;> simp [z] <;> ring
  simp [bx,CurveSlot,e]
end R52
end
end

section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
open R40.PAdic.Scale
abbrev Dig (m d : ℕ) (L : Type) := Fin m × L → Fin d
abbrev GD (m d : ℕ) := Dig m d Delta
abbrev CD (m d : ℕ) := Dig m d (Fin 3)
def gRow (x : Dig m d Seed) (b : Bool) : GD m d := fun v => x (v.1,.inl (b,v.2))
def cRow (x : Dig m d Seed) (i : Label) : CD m d := fun v => x (v.1,.inr (i,v.2))
def loadAt {L : Type} (p : ℕ) (x : Dig m d L) := collect p (Function.curry x)
theorem single_load (x : Dig m d Seed) (b : Bool) :
    move home (loadAt p x) (G0 b) = 2*orbit p (gRow x b) := by
  have w := mass_word (p:=p) (gRow x b) (fun _ => 2)
  conv_rhs at w => rw [exponent,← Finset.mul_sum]
  change _ = 2 * ∑ v, mass (p:=p) (gRow x b) v
  rw [← w,move,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have r (t : Bool) (j : Delta) : home (.inl (t,j)) (G0 b) = if b=t then 2 else 0 := by
    simp [home,R45.gauss,atom,G0,S0]
  have l (i : Label) (j : Fin 3) : home (.inr (i,j)) (G0 b) = 0 := by
    simp [home,curve,atom,G0,S0,B0]
  simp only [r,l,zero_mul,sum_const_zero,add_zero,ite_mul,sum_ite_irrel,sum_ite_eq,
    mem_univ,ite_true]
  rfl
def ex (b : Bool) := if b then ua else xa
theorem part_load (x : Dig m d Seed) (i : Label) (b : Bool) :
    partMove (loadAt p x) i b = exponent (p:=p) (cRow x i) (ex b) := by
  rw [← mass_word,partMove,move,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have r (t : Bool) (j : Delta) : home (.inl (t,j)) (B0 i b) = 0 := by
    simp [home,R45.gauss,atom,G0,S0,B0]
  have l (u : Label) (j : Fin 3) :
      home (.inr (u,j)) (B0 i b) = if i=u then ex b j else 0 := by
    cases b <;> simp [home,curve,atom,S0,B0,ex]
  simp only [r,l,zero_mul,sum_const_zero,zero_add,ite_mul,sum_ite_irrel,sum_ite_eq,
    mem_univ,ite_true]
  rfl
end R52
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
def glue (m d : ℕ) : CD m d × CD m d ≃ CD (m+m) d where
  toFun t v := Fin.append (Function.curry t.1) (Function.curry t.2) v.1 v.2
  invFun x := (fun v => x (Fin.castAdd m v.1,v.2),fun v => x (Fin.natAdd m v.1,v.2))
  left_inv t := by
    apply Prod.ext <;> funext v <;> rcases v with ⟨i,a⟩ <;> simp only [Fin.append_left,Fin.append_right,Function.curry_apply]
  right_inv x := by
    funext v
    exact congrFun (congrFun (Fin.append_castAdd_natAdd (m:=m) (n:=m)
      (f:=Function.curry x)) v.1) v.2
theorem glue_lo (x y : CD m d) (i : Fin m) (a : Fin 3) :
    glue m d (x,y) (Fin.castAdd m i,a)=x (i,a) :=
  congrFun (Fin.append_left (Function.curry x) (Function.curry y) i) a
theorem glue_hi (x y : CD m d) (i : Fin m) (a : Fin 3) :
    glue m d (x,y) (Fin.natAdd m i,a)=y (i,a) :=
  congrFun (Fin.append_right (Function.curry x) (Function.curry y) i) a
theorem glue_mass (x y : CD m d) (e : Fin 3 → ℕ) :
    exponent (p:=p) (glue m d (x,y)) e =
      exponent (p:=p) x e + p^m * exponent (p:=p) y e := by
  simp only [exponent,Fintype.sum_prod_type,mass,Finset.mul_sum]
  rw [Fin.sum_univ_add]
  simp only [glue_lo,glue_hi,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc,mul_left_comm (p^m)]
variable [hp : Fact p.Prime] (D : Scale p)
theorem glue_entry (x y : CD m d) :
    D.entry (glue m d (x,y)) = D.entry x * D.entry y := by
  simp only [entry,Fintype.prod_prod_type]
  rw [Fin.prod_univ_add]
  simp only [glue_lo,glue_hi]
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
def restrictLift (F : Type) [Field F] [Algebra F E] : Lift p F where
  e := H.e.comp (algebraMap F E)
  z := H.z.comp (algebraMap F E).toMonoidWithZeroHom
  back s := H.back (algebraMap F E s)
theorem rep_map (s : F) : H.rep (algebraMap F E s) = (restrictLift H F).rep s := rfl
theorem coeff_map (s : F) (i : Fin 3) :
    H.rep (coeffs (algebraMap F E s) i) = (restrictLift H F).rep (coeffs s i) := by
  by_cases h : i=0 <;> simp [coeffs,h,rep_map]
variable [Fintype F]
theorem rep_q (t : F) (h : Fintype.card F=p^m) : L.rep t ^ (p^m) = L.rep t := by
  rw [← h,← map_pow,FiniteField.pow_card]
theorem glue_mono (s : F) (h : Fintype.card F=p^m) (x y : CD m d) :
    mono H (glue m d (x,y)) (coeffs (algebraMap F E s)) =
    mono (restrictLift H F) x (coeffs s)*mono (restrictLift H F) y (coeffs s) := by
  simp only [mono,Fintype.prod_prod_type,coeff_map]
  rw [Fin.prod_univ_add]
  simp only [mass,glue_lo,glue_hi,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc]
  have r (u : F) (v : ℕ) : (restrictLift H F).rep u ^ (p^m*v) = (restrictLift H F).rep u ^ v :=
    by rw [pow_mul,rep_q _ _ h]
  simp only [r]
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
def gateG (p : ℕ) [Fact p.Prime] (x : GD m d) := Scale.axis (p:=p) (p^m) (orbit p x)
def gateC (p : ℕ) [Fact p.Prime] (x : CD m d) :=
  Scale.slot (p:=p) (p^m) (exponent (p:=p) x xa) (exponent (p:=p) x ua)
omit [Fintype I] [Fintype J] in
theorem gate_double (x : Dig m d Seed) (j : J) :
    (∑ f, bx ℂ_[p] ((p^m)^2) (sqMove P (p^m) (loadAt p x) j) f) =
      gateC p (glue m d (cRow x (pair P j true),cRow x (pair P j false))) := by
  rw [curve_term,gateC,pow_add,glue_mass,glue_mass,sqMove]
  simp only [together,part_load,sq]
  rfl
variable [Fintype F]
def gates (x : Dig m d Seed) :=
    (∏ b, gateG p (gRow x b)) * ((∏ i, gateC p (cRow x (solo P i))) *
    (∏ j, gateC p (glue m d (cRow x (pair P j true),cRow x (pair P j false)))))
theorem cell_open (h : Fintype.card F=p^m) (x : Dig m d Seed) :
    cell P p (p^m) (loadAt p x) =
      (∑ s, L.rep s^move home (loadAt p x) S0)*gates (p:=p) P x := by
  rw [cell,stamp_sum,face_sum,L.orthogonal,Lift.weight,h]
  simp only [true_and,single_load,odd_term,gate_double]
  simp only [curve_term,part_load]
  rfl
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
def oneG (s : F) (x : GD m d) :=
  D.entry x * mono L x (disc s) * gateG p x
def oneC (s : F) (x : CD m d) :=
  D.entry x * mono L x (coeffs s) * gateC p x
def twoC (s : F) (t : CD m d × CD m d) :=
  oneC H D (algebraMap F E s) (glue m d t)
variable [Fintype F] [Fintype E]
theorem oneG_sum (s : F) (h : Fintype.card F=p^m) :
    (∑ x : GD m d, oneG L D s x) = D.oddCut L m d (disc s) := by
  rw [oddCut,h]
  rfl
theorem oneC_sum (s : F) (h : Fintype.card F=p^m) :
    (∑ x : CD m d, oneC L D s x) = D.projected L m d (coeffs s) xa ua := by
  rw [projected,h]
  rfl
omit [Fintype F] in
theorem twoC_sum (s : F) (h : Fintype.card E=p^(m*2)) :
    (∑ x : CD m d × CD m d, twoC H D s x) =
      D.projected H (m*2) d (coeffs (algebraMap F E s)) xa ua := by
  rw [mul_two] at h ⊢
  exact (Equiv.sum_comp (glue m d) (oneC H D (algebraMap F E s))).trans (oneC_sum H D _ h)
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} (P : Pack I J)
abbrev Groups (m d : ℕ) (I J : Type) :=
  (Bool → GD m d) × (I → CD m d) × (J → CD m d × CD m d)
def separate (x : Dig m d Seed) : Groups m d I J :=
  (gRow x,fun i => cRow x (solo P i),
    fun j => (cRow x (pair P j true),cRow x (pair P j false)))
def reunion (u : Groups m d I J) (v : Fin m × Seed) := match v.2 with
  | .inl (b,z) => u.1 b (v.1,z)
  | .inr (i,z) =>
    combineLabel P u.2.1 (fun j t => if t then (u.2.2 j).1 else (u.2.2 j).2) i (v.1,z)
theorem reunion_single (u : Groups m d I J) (i : I) :
    cRow (reunion P u) (solo P i)=u.2.1 i := by
  funext v
  simp only [reunion,cRow,at_solo]
theorem reunion_pair (u : Groups m d I J) (j : J) (t : Bool) :
    cRow (reunion P u) (pair P j t)=if t then (u.2.2 j).1 else (u.2.2 j).2 := by
  funext v
  simp only [reunion,cRow,at_pair]
def splitEquiv (m d : ℕ) : Dig m d Seed ≃ Groups m d I J where
  toFun := separate P
  invFun := reunion P
  right_inv u := Prod.ext rfl (Prod.ext (funext (reunion_single P u))
    (funext fun j => Prod.ext (reunion_pair P u j true) (reunion_pair P u j false)))
  left_inv x := by
    funext v
    rcases v with ⟨t,⟨b,z⟩|⟨i,z⟩⟩
    · rfl
    obtain ⟨i|⟨j,b⟩,rfl⟩ := P.surjective i
    · exact congrFun (reunion_single P (separate P x) i) (t,z)
    cases b <;> exact congrFun (reunion_pair P (separate P x) j _) (t,z)
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
open Classical
theorem factors {K : Type} [Field K] (g : GD m d → K) (a : CD m d → K)
    (b : CD m d × CD m d → K) :
    (∑ x : Dig m d Seed,
      (∏ v, g (gRow x v)) * ((∏ i, a (cRow x (solo P i))) *
      ∏ j, b (cRow x (pair P j true),cRow x (pair P j false)))) =
      (∑ t, g t)^2 * ((∑ t, a t)^Fintype.card I * (∑ t, b t)^Fintype.card J) := by
  let u (y : Groups m d I J) := (∏ v, g (y.1 v)) * ((∏ i, a (y.2.1 i)) *
      ∏ j, b (y.2.2 j))
  change (∑ x, u (splitEquiv P m d x)) = _
  rw [Equiv.sum_comp]
  have c {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (w : B → K) :
      (∑ t : A → B, ∏ i, w (t i)) = (∑ t, w t)^Fintype.card A := by
    rw [← Fintype.prod_sum]
    simp
  simp only [u,Groups,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  rw [c,c,c,Fintype.card_bool,Fintype.sum_prod_type b]
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
theorem rows_prod {K : Type} [CommMonoid K] (f : Fin m × Seed → K) :
    ∏ v, f v =
    (∏ b : Bool, ∏ t : Fin m × Delta, f (t.1,.inl (b,t.2))) *
    ((∏ i, ∏ t : Fin m × Fin 3, f (t.1,.inr (solo P i,t.2))) *
    (∏ j, (∏ t : Fin m × Fin 3, f (t.1,.inr (pair P j true,t.2))) *
      ∏ t : Fin m × Fin 3, f (t.1,.inr (pair P j false,t.2)))) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,prod_mul_distrib]
  congr 1
  · exact congrArg₂ (·*·) Finset.prod_comm Finset.prod_comm
  rw [Finset.prod_comm (s:=(univ : Finset (Fin m))) (t:=(univ : Finset Label)),
    ← Equiv.prod_comp P,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,pair,solo,prod_mul_distrib]
variable [hp : Fact p.Prime] (D : Scale p)
theorem rows_entry (x : Dig m d Seed) :
    D.entry x = (∏ b, D.entry (gRow x b)) *
      ((∏ i, D.entry (cRow x (solo P i))) *
        (∏ j, D.entry (cRow x (pair P j true)) * D.entry (cRow x (pair P j false)))) :=
  rows_prod P (fun v => digit D (x v).val)
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
theorem disc_s (s : F) (b : Bool) (u : Delta) :
    s^home (.inl (b,u)) S0=disc s u := by
  cases u <;> simp [home,R45.gauss,atom,powD,S0,G0,disc]
theorem coeff_s (s : F) (i : Label) (u : Fin 3) :
    s^home (.inr (i,u)) S0=coeffs s u := by
  by_cases h : u=0 <;> simp [home,curve,atom,S0,B0,coeffs,powS,h]
theorem rows_mono (x : Dig m d Seed) (s : F) :
    L.rep s^move home (loadAt p x) S0 =
      (∏ b, mono L (gRow x b) (disc s)) *
      ((∏ i, mono L (cRow x (solo P i)) (coeffs s)) *
       (∏ j, mono L (cRow x (pair P j true)) (coeffs s) *
        mono L (cRow x (pair P j false)) (coeffs s))) := by
  have h : move home (loadAt p x) S0=exponent (p:=p) x (fun j => home j S0) :=
    mass_word x (fun j => home j S0)
  rw [h,exponent,← prod_pow_eq_pow_sum,rows_prod P]
  have w (j : Seed) : L.rep s^home j S0 = L.rep (s^home j S0) := (map_pow _ _ _).symm
  simp only [pow_mul,w]
  simp only [disc_s,coeff_s]
  rfl
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
variable [Fintype F]
theorem by_row (s : F) (h : Fintype.card F=p^m) (x : Dig m d Seed) :
    D.entry x * ((restrictLift H F).rep s ^ move home (loadAt p x) S0 * gates (p:=p) P x) =
    (∏ b, oneG (restrictLift H F) D s (gRow x b)) *
    ((∏ i, oneC (restrictLift H F) D s (cRow x (solo P i))) *
    (∏ j, twoC H D s (cRow x (pair P j true),cRow x (pair P j false)))) := by
  rw [rows_entry P,rows_mono P,gates]
  simp only [oneG,twoC,oneC,glue_entry,glue_mono H s h,prod_mul_distrib]
  ac_rfl
variable [Fintype E]
def localPair (i j : ℕ) (m d : ℕ) (s : F) :=
  D.oddCut (restrictLift H F) m d (disc s) ^ 2 *
    (D.projected (restrictLift H F) m d (coeffs s) xa ua ^ i *
      D.projected H (m*2) d (coeffs (algebraMap F E s)) xa ua ^ j)
theorem by_fibre (s : F) (h : Fintype.card F=p^m) (l : Fintype.card E=p^(m*2)) :
    (∑ x : Dig m d Seed, D.entry x *
      ((restrictLift H F).rep s ^ move home (loadAt p x) S0 * gates (p:=p) P x)) =
    localPair H D (Fintype.card I) (Fintype.card J) m d s := by
  have b := factors P (oneG (restrictLift H F) D s (m:=m) (d:=d))
    (oneC (restrictLift H F) D s) (twoC H D s)
  rw [oneG_sum _ _ _ h,oneC_sum _ _ _ h,twoC_sum _ _ _ l] at b
  exact (sum_congr rfl fun x _ => by_row P H D s h x).trans b
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
variable [Fintype F] [Fintype E]
theorem by_pool (b : 1344 ≤ p) (h : Fintype.card F=p^m) (l : Fintype.card E=p^(m*2))
    (d : ℕ) :
    ((curveChart b).packet D).pool (cell P p (p^m)) m d =
      ∑ s : F, localPair H D (Fintype.card I) (Fintype.card J) m d s := by
  rw [Chart.packet,convert_pool]
  have w (x : Dig m d Seed) := cell_open P (restrictLift H F) h x
  change (∑ x : Dig m d Seed, D.entry x * cell P p (p^m) (loadAt p x)) = _
  simp only [w,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by_fibre P H D s h l
end R53
end
end

section
noncomputable section
namespace R40.PAdic.Scale
open R41 R28Linear Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
variable (L : Lift p F) (J : Lift p E) {m : ℕ}
variable [Algebra (ZMod p) F] [Algebra (ZMod p) E]
end R40.PAdic.Scale
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] (P : Pack I J)
variable [hp : Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
variable (L : Lift p F) (H : Lift p E) (D : Scale p)
open R40 R28Linear R33
variable [Fintype F] [Fintype E] [Algebra (ZMod p) F] [Algebra (ZMod p) E]
def initial (z : ℂ_[p]) (g : IsPrimitiveRoot z p) (F : Type) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (s : F) :=
  cutoff (fieldGrid F) (absolute g F) (delta s s)^2
def slotPower (z : ℂ_[p]) (g : IsPrimitiveRoot z p) (F : Type) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (s : F) :=
  firstPower (fieldGrid F) (absolute g F) s s
include H in
theorem power_terms (b : 1344≤p) (hm : 0<m)
    (h : Fintype.card F=p^m) (l : Fintype.card E=p^(m*2))
    (r : Module.finrank (ZMod p) F=m) (v : Module.finrank (ZMod p) E=m*2)
    (two : (2:F)≠0) :
    let g := D.unity_primitive (by omega)
    R42.Traced (parity p core * twist P p * (curveChart b).frob D ^ m)
      (∑ s : F, initial _ g F s * (slotPower _ g F s ^ Fintype.card I *
        slotPower _ g E (algebraMap F E s) ^ Fintype.card J)) := by
  classical
  apply cell_traced P D b hm
  have u : 5≤p := by omega
  have t : Nat.card F=p^m := by rw [← Fintype.card_eq_nat_card,h]
  have y : Nat.card E=p^(m*2) := by rw [← Fintype.card_eq_nat_card,l]
  apply Tendsto.congr (fun d => (by_pool P H D b h l d).symm)
  apply tendsto_finsetSum
  intro s _
  have f := D.cutoff_limit u (restrictLift H F) r t (char_ne two) s
  have a := D.first_limit u (restrictLift H F) r t (char_ne two) s
  have c := D.first_limit u H v y (char_ne (char_ext two)) (algebraMap F E s)
  exact (f.pow 2).mul ((a.pow _).mul (c.pow _))
end R53
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
open R40 R28Linear
def Joint (Y : Op ℂ_[p] Tile) (a : ℂ_[p]) : Prop :=
  ∃ (S : Type) (_f : Fintype S) (C U V : S → ℂ_[p]),
    (∑ s, C s * symTrace (U s) (detFromTwo (U s) (V s)) ywDegree) = a ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (P : Pack I J),
      R42.Traced (parity p core * twist P p * Y)
        (∑ s, C s * (U s ^ Fintype.card I * V s ^ Fintype.card J))
variable {F E : Type} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
variable [Algebra (ZMod p) F] [Algebra (ZMod p) E]
theorem joint (H : Lift p E) (hm : 0<m)
    (u : Fintype.card F=p^m) (l : Fintype.card E=p^(m*2))
    (r : Module.finrank (ZMod p) F=m) (v : Module.finrank (ZMod p) E=m*2)
    (two : (2:F)≠0) :
    Joint ((curveChart h).frob D ^ m) (diagonal (D.unity_primitive (by omega)) F E) := by
  have g := D.unity_primitive (by omega)
  refine ⟨F,inferInstance,initial _ g F,slotPower _ g F,
    fun s => slotPower _ g E (algebraMap F E s),rfl,?_⟩
  intro I J _ _ P
  exact power_terms P H D h hm u l r v two
end R53
end
end

section
noncomputable section
namespace R67
open R52 R65 R66 R28Linear R40 Finset
open R42 R40.PAdic R44 R45 R46 R51 R53 R63 R64
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
def Realizes (m : ℕ) (a : ℂ_[p]) (L : R67.Eval ℂ_[p]) :=
  L (term ywDegree 1)=a ∧ ∀ σ : Perm, ∀ u : Function.Involutive σ,
    Traced (action (bundle u) p * (curveChart h).frob D ^ m) (L (mon σ))
theorem matching {m : ℕ} {a : ℂ_[p]} (b : Joint ((curveChart h).frob D ^ m) a) :
    ∃ L, Realizes D h m a L := by
  obtain ⟨T,f,C,U,V,k,g⟩ := b
  refine ⟨combine C U V,?_,fun σ u => g (bundle u)⟩
  rw [end_term]
  exact k
theorem match_all (f : ℕ → ℂ_[p])
    (b : ∀ m, 0 < m → Joint ((curveChart h).frob D ^ m) (f m)) :
    ∃ L : ℕ → R67.Eval ℂ_[p], ∀ m, 0 < m → Realizes D h m (f m) (L m) := by
  classical
  have e (m : ℕ) : ∃ L, 0 < m → Realizes D h m (f m) L := by
    by_cases g : 0 < m
    · obtain ⟨L,hL⟩ := matching D h (b m g)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun l => (g l).elim⟩
  exact ⟨fun m => (e m).choose,fun m => (e m).choose_spec⟩
def Series (L : ℕ → R67.Eval ℂ_[p]) (S : Finset Label) (σ : Perm) :=
  Expansion (fun m => L m (term S.card σ)) (fun z => net D h z S σ)
theorem first {L : ℕ → R67.Eval ℂ_[p]} {f : ℕ → ℂ_[p]} {S : Finset Label} {σ : Perm}
    (t : ∀ m, 0 < m → Realizes D h m (f m) (L m)) (u : Function.Involutive σ)
    (a : fixLabels S σ) (s : S.card≤1) : Series D h L S σ := by
  have w := starting D h (f:=fun m => L m (mon σ)) u (fun m g => (t m g).2 _ u)
  exact R45.agree w (fun m _ => by rw [small_term s (fixed_min a)])
    (fun z _ => (net_one D h z s σ).symm)
end R67
end
end

section
noncomputable section
namespace R67
open R52 R65 R66 R28Linear R40 Finset
theorem pieces {S : Finset Label} (m : ¬ S.card≤1) :
    ∃ (T : Finset Label) (i j : Label), i∉T ∧ j∉T ∧ i≠j ∧ insert j (insert i T)=S := by
  rw [card_le_one] at m
  push Not at m
  obtain ⟨i,h,j,g,c⟩ := m
  have k : i∈S.erase j := mem_erase.mpr ⟨c,h⟩
  refine ⟨(S.erase j).erase i,i,j,notMem_erase _ _,?_,c,?_⟩
  · simp
  rw [insert_erase k,insert_erase g]
theorem joined {S : Finset Label} {i j : Label} {σ : Perm} (a : i∉S) (b : j∉S)
    (m : fixLabels S σ) : fixLabels S (Equiv.swap i j * σ) := by
  intro k g
  rw [Equiv.Perm.mul_apply,m _ g,outside a b k g]
theorem count_two {S : Finset Label} {i j : Label} (a : i∉S) (b : j∉S) (c : i≠j) :
    (insert j (insert i S)).card=S.card+2 := by
  rw [card_insert_of_notMem (by simp [b,Ne.symm c]),card_insert_of_notMem a]
end R67
end
end

section
noncomputable section
namespace R67
open R52 R65 R66 R28Linear R40 Finset
open R42 R40.PAdic R44 R45 R46 R51 R53 R63 R64
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable {S : Finset Label} {σ : Perm} {L : ℕ → R67.Eval ℂ_[p]}
theorem combine_step {i j : Label} (a : i∉S) (b : j∉S) (c : i≠j)
    (u : Function.Involutive σ) (g : fixLabels (insert j (insert i S)) σ)
    (f : Series D h L (insert i S) σ)
    (q : Series D h L S σ) (r : Series D h L S (Equiv.swap i j * σ)) :
    Series D h L (insert j (insert i S)) σ := by
  have s := fixed_min g
  have e := count_two a b c
  rw [e] at s
  have v : σ i=i := g _ (mem_insert_of_mem (mem_insert_self _ _))
  have w : σ j=j := g _ (mem_insert_self _ _)
  have m : fixLabels S σ := fun i l => g i (mem_insert_of_mem (mem_insert_of_mem l))
  unfold Series at f q r ⊢
  refine R45.agree (f.sub ((q.sub r).mul (2:ℂ_[p])⁻¹)) ?_ ?_
  · intro n _
    rw [e,step_term u v w c s,map_sub,map_smul,map_sub,card_insert_of_notMem a]
    rfl
  intro z hz
  exact (net_recur D h z hz a b c m v w).symm
theorem all_terms {f : ℕ → ℂ_[p]} (t : ∀ m, 0 < m → Realizes D h m (f m) (L m))
    (u : Function.Involutive σ) (g : fixLabels S σ) : Series D h L S σ := by
  generalize l : S.card=n
  induction n using Nat.strong_induction_on generalizing S σ with
  | ind n ih =>
    by_cases y : S.card≤1
    · exact R67.first D h t u g y
    obtain ⟨T,i,j,a,b,c,rfl⟩ := pieces y
    rw [count_two a b c] at l
    have w : σ i=i := g _ (mem_insert_of_mem (mem_insert_self _ _))
    have v : σ j=j := g _ (mem_insert_self _ _)
    have r : fixLabels (insert i T) σ := fun k m => g k (mem_insert_of_mem m)
    have q : fixLabels T σ := fun k m => r k (mem_insert_of_mem m)
    exact combine_step D h a b c u g
      (ih (T.card+1) (by omega) u r (card_insert_of_notMem a))
      (ih T.card (by omega) u q rfl)
      (ih T.card (by omega) (join_twice u w v) (joined a b q) rfl)
theorem symmetric_series (f : ℕ → ℂ_[p])
    (b : ∀ m, 0 < m → Joint ((curveChart h).frob D ^ m) (f m)) :
    Expansion f (fun z => (countNet D h z:ℂ_[p])) := by
  obtain ⟨L,a⟩ := match_all D h f b
  have g := all_terms D h (S:=univ) (σ:=1) a (fun _ => rfl) (fun _ _ => rfl)
  unfold Series at g
  refine R45.agree g ?_ (fun z e => net_id D h z e)
  intro m hm
  rw [card_univ,show Fintype.card Label=ywDegree from Fintype.card_fin ywDegree]
  exact (a m hm).1
end R67
end
end

section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
def indices (S : Finset (Blocks k)) : Set (Big k) := some '' (S : Set (Blocks k))
theorem indices_excl (S : Finset (Blocks k)) : none∉indices S := by
  rintro ⟨i,_,e⟩
  contradiction
theorem indices_one {S : Finset (Blocks k)} {i : Blocks k} :
    some i∈indices S ↔ i∈S := by
  simp only [indices,Set.mem_image,Option.some.injEq,exists_eq_right,Finset.mem_coe]
include hz in
theorem aff_onto (S : Finset (Blocks k)) (i : Blocks k) (e : i∉S) :
    Onto (machine k h) D z (indices S) (some i) := by
  have g := mt indices_one.mp e
  intro y a
  rw [carried] at a
  obtain ⟨x,b,m,t,l⟩ := relative_onto D h (highOn (indices S) (some i)) hz a.1 e
    (fun v w => (low_add _ _ g _).mp (a.2.1 v w))
    (fun j d => a.2.2 _ (indices_one.mpr d))
  refine ⟨x,(carried _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,d,rfl⟩
  exact t j d
include hz in
theorem last_onto (k : ℕ) :
    Onto (machine k h) D z (indices univ) none := by
  let S := indices (univ : Finset (Blocks k))
  intro y a
  rw [carried] at a
  obtain ⟨x,b,m,t,l⟩ := toric_onto D h (highOn S none) (fun _ q => q.2) hz a.1
    (fun v w => (low_add _ _ (indices_excl univ) _).mp (a.2.1 v w))
    (fun j => a.2.2 _ (indices_one.mpr (mem_univ j)))
  refine ⟨x,(carried _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,_,rfl⟩
  exact t j
end R51
end
end

section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
include hz in
theorem cut_blocks (S : Finset (Blocks k)) :
    eChar (machine k h) D z ∅ = eChar (machine k h) D z (indices S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [indices,coe_empty,Set.image_empty]
  | @insert i S e ih =>
    have b := eChar_step (machine k h) D (some i) z (indices S) hz
      (affine_ready _ _) (mt indices_one.mp e) (aff_onto D h hz _ _ e)
    rw [ih,b]
    simp only [indices,coe_insert,Set.image_insert_eq]
theorem final_step (k : ℕ) :
    insert none (indices (univ : Finset (Blocks k)))=Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (_|i)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ (indices_one.mpr (mem_univ i))
include hz in
theorem cut_all (k : ℕ) :
    eChar (machine k h) D z ∅ = eChar (machine k h) D z Set.univ := by
  have b := eChar_step (machine k h) D none z (indices univ) hz
    (affine_ready _ _) (indices_excl _) (last_onto D h hz _)
  rw [final_step] at b
  exact (cut_blocks D h hz univ).trans b
end R51
end
end

section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
def orient (k : ℕ) := (-1:ℤ)^Fintype.card (Big k)
theorem square_orient (k : ℕ) : orient k*orient k=1 := by
  rw [orient,← mul_pow,neg_mul_neg,one_mul,one_pow]
include hz in
theorem wide_rank (k : ℕ) :
    orient k * (machine k h).euler D z = totalRank (machine k h) D z := by
  have e := cut_all D h hz k
  rw [char_start _ _ _ hz,char_end _ _ _ hz] at e
  have l : (machine k h).euler D z = orient k*(totalRank (machine k h) D z:ℤ) := by
    apply Int.cast_injective (α:=ℂ_[p])
    simpa only [orient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast] using e
  rw [l,← mul_assoc,square_orient,one_mul]
include hz in
theorem positive_term {x : Box ℂ_[p] (BigKey k)} (a : R48.Cycle (machine k h) D x)
    (l : (machine k h).frob D x=z • x) (u : x≠0) :
    0<orient k*(machine k h).euler D z := by
  rw [wide_rank _ _ hz]
  exact_mod_cast rank_pos _ _ _ hz a l u
include hz in
theorem sent_weight {Z : ZMod p → Scale p} (e : Z 1=D) (k : ℕ)
    {x : Box ℂ_[p] Tile} (a : R48.Cycle (curveChart h) D x)
    (l : (curveChart h).frob D x=z • x) (u : x≠0) :
    bigIndex k h Z (z^(k+1)) ≠ 0 := by
  obtain ⟨v,b,g,m⟩ := cycle_lift h D hz a l u k
  refine bigIndex_nonzero D k h e (s:=orient k) (fun L => ?_)
    (positive_term D h (pow_ne_zero _ hz) m g b)
  rw [wide_rank _ _ (pow_ne_zero _ hz)]
  exact Int.natCast_nonneg _
end R51
end
end

section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
include large in
theorem turn {a : ZMod p} (ha : a ≠ 0) :
    ∃ E : Scale p, E.unity = D.unity^a.val := by
  let _ := residue_char p
  let _ := ZMod.algebra (Resid p) p
  have hq : ((Fintype.card (ZMod p)-1:ℕ) : Resid p) ≠ 0 := by
    rw [ZMod.card,Nat.cast_sub hp.out.pos,Nat.cast_one,CharP.cast_eq_zero (Resid p) p,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨L⟩ := lift_exists (algebraMap (ZMod p) (Resid p)) hq
  have u : incl p (L.z a)^(p-1) = 1 := by
    rw [← map_pow,← map_pow,show p-1=Fintype.card (ZMod p)-1 by rw [ZMod.card],FiniteField.pow_card_sub_one_eq_one a ha,
      map_one,map_one]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.pi * incl p (L.z a)) (by decide : 0 < 24)
  let E : Scale p := ⟨t,by rw [pow_mul,ht,mul_pow,D.pi_root,u,mul_one]⟩
  have hx : E.pi = D.pi * incl p (L.z a) := ht
  have ew : E.w = D.w := by
    rw [w,hx,norm_mul,torsion_norm (by have := hp.out.one_lt;omega) u,mul_one]
    rfl
  have b : D.Near E.unity (L.z a) := by
    have e := E.unity_near large
    unfold Near at *
    rwa [map_one,mul_one,hx,ew] at e
  obtain ⟨n,_,en⟩ := (D.unity_primitive large).eq_pow_of_pow_eq_one
    (E.unity_primitive large).pow_eq_one
  rw [← en] at b
  have e := b.agree ((D.unity_near large).pow n)
  rw [L.back,nsmul_eq_mul,mul_one,map_natCast,← map_natCast L.e] at e
  have eq : (n:ZMod p) = (a.val:ZMod p) := (L.e.injective e).symm.trans
    (ZMod.natCast_zmod_val _).symm
  refine ⟨E,?_⟩
  rw [← en]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)
    (D.unity_primitive large).pow_eq_one
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
end R40.PAdic.Scale
end
end
end

-- RedTransfer. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/C01.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
variable [YoungWuDegree]

section
noncomputable section
namespace R40
open R28Linear R33
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
def twoLocal (E : Type) [Field E] [Fintype E] [Algebra F E] (χ : F → ℂ) (s : F) :=
  let u := firstPower (fieldGrid F) χ s s
  let v := firstPower (fieldGrid E) (liftedChar E χ) (algebraMap F E s) (algebraMap F E s)
  cutoff (fieldGrid F) χ (delta s s) ^ 2 * symTrace u (detFromTwo u v) ywDegree
def twoGlobal (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] (χ : F → ℂ) := ∑ s : F, twoLocal E χ s
theorem sym_complex (a b : ℝ) (n : ℕ) :
    symTrace (a:ℂ) (b:ℂ) n = Complex.ofReal (symTrace a b n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n i j =>
    rw [symTrace.eq_3,symTrace.eq_3 a b,i,j,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
variable [DecidableEq F]
theorem weight_cast (s : F) :
    ywTenth (fieldGrid F) (sign ℂ) s s =
      standard.ywDiagonalCurve (enumField F) (quadReal F) s := by
  have h (x : F) : sign ℂ x = (quadReal F x : ℂ) := by
    rw [sign_cast,quadReal,Complex.ofReal_intCast]
  have ct : curveTrace (fieldGrid F) (sign ℂ) s s =
      Complex.ofReal (curveTrace (enumField F) (quadReal F) s s) := by
    unfold curveTrace
    rw [sumGrid,fieldSum,Complex.ofReal_sum]
    simp only [h,Complex.ofReal_sub,Complex.ofReal_zero]
  change _ = Complex.ofReal (ywTenth (enumField F) (quadReal F) s s)
  have wt : weight (fieldGrid F) ℂ = Complex.ofReal (weight (enumField F) ℝ) := by
    rw [wtGrid,fieldSize,Complex.ofReal_natCast]
  simp only [ywTenth,ct,wt,sym_complex,apply_ite Complex.ofReal,Complex.ofReal_zero]
theorem twoLocal_eq {χ : F → ℂ} (h : (2:F) ≠ 0)
    (sz : Fintype.card E = Fintype.card F ^ 2) (e : R28Linear.Additive standard χ) (s : F) :
    twoLocal E χ s = (sign ℂ (-1:F) * (Fintype.card F : ℂ))^ywScale *
      standard.ywDiagonalCurve (enumField F) (quadReal F) s := by
  obtain ⟨z,ns⟩ := FiniteField.exists_nonsquare (char_ne h)
  have hz : z ≠ 0 := fun h0 => ns (h0 ▸ (show IsSquare (0:F) from ⟨0,by simp⟩))
  dsimp only [twoLocal]
  rw [add_second h sz e ns]
  have ht := ywTrace_eq (fieldGrid F) h (two_ne_zero : (2:ℂ) ≠ 0) e hz
    (mt (sq_iff _).mp ns) s s
  rw [weight_cast,wtGrid] at ht
  exact ht
variable (p : ℕ) [Fact p.Prime]
theorem twoGlobal_eq (hp : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    {χ : GaloisField p n → ℂ} (e : R28Linear.Additive standard χ)
    [Algebra (GaloisField p n) E]
    (sz : Fintype.card E = Fintype.card (GaloisField p n)^2) :
    twoGlobal (GaloisField p n) E χ = ((R43.ywTwistedPrime p:ℂ)^n)^ywScale * diagonalTotal p n := by
  have ht := (goodCharacteristic p hp n).1
  have card : (Fintype.card (GaloisField p n) : ℂ) = (p:ℂ)^n := by
    rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne',Nat.cast_pow]
  have hq : sign ℂ (-1:GaloisField p n) * (Fintype.card (GaloisField p n):ℂ) =
      (R43.ywTwistedPrime p:ℂ)^n := by
    have hc : ringChar (GaloisField p n) ≠ 2 := by
      rw [ringChar.eq (GaloisField p n) p]
      omega
    rw [sign_cast, quadraticChar_neg_one hc, card, Fintype.card_eq_nat_card,
      GaloisField.card _ _ hn.ne', Nat.cast_pow, map_pow, R43.ywTwistedPrime,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, mul_pow]
  unfold twoGlobal diagonalTotal
  rw [fieldSum]
  simp only [twoLocal_eq ht sz e,hq,curveWeight,Finset.mul_sum]
end R40
end
end

section
noncomputable section
namespace R41
open R28Linear R40 Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem usable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    {z : ℂ} (h : IsPrimitiveRoot z p) : R28Linear.Additive standard (absolute h F) := by
  have e := absolute_primitive h F (one_ne_zero : (1:F) ≠ 0)
  rw [AddChar.mulShift_one] at e
  exact ⟨(absolute h F).map_zero_eq_one,(absolute h F).map_add_eq_mul,
    (absolute h F).map_neg_eq_conj,AddChar.ne_one_iff.mp e⟩
theorem complex_diagonal (large : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    [Algebra (GaloisField p n) (GaloisField p (n*2))]
    {z : ℂ} (h : IsPrimitiveRoot z p) :
    diagonal h (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : ℂ) := by
  have hs : Fintype.card (GaloisField p (n*2)) = Fintype.card (GaloisField p n)^2 := by
    rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,GaloisField.card _ _ (by omega),
      GaloisField.card _ _ hn.ne',pow_mul]
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_pow,ordinary_eq p large,
    ← twoGlobal_eq p large hn (usable h) hs]
  have e : liftedChar (GaloisField p (n*2)) (absolute h (GaloisField p n)) =
      absolute h (GaloisField p (n*2)) := funext (tower h)
  simp only [twoGlobal,twoLocal,diagonal,component,e]
theorem cp_diagonal (large : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    [Algebra (GaloisField p n) (GaloisField p (n*2))]
    {z : ℂ_[p]} (h : IsPrimitiveRoot z p) :
    diagonal h (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : ℂ_[p]) := by
  obtain ⟨a,ha,rfl⟩ := pull h
  have e : diagonal ha (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : Common) := by
    apply (into ℂ).injective
    rw [diagonal_map,map_intCast,complex_diagonal large hn]
  have m := congrArg (into ℂ_[p]) e
  rw [diagonal_map,map_intCast] at m
  exact m
end R41
end
end

section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
open R28Linear R40
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem joint_actual (hm : 0 < m) :
    Joint ((curveChart h).frob D ^ m) (scaled p m : ℂ_[p]) := by
  have g : 5 ≤ p := by omega
  have r := GaloisField.finrank p hm.ne'
  have v := GaloisField.finrank p (show m*2≠0 by omega)
  have dv : Module.finrank (ZMod p) (GaloisField p m) ∣
      Module.finrank (ZMod p) (GaloisField p (m*2)) := by
    rw [r,v]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd dv
  let alg := i.toRingHom.toAlgebra
  obtain ⟨H⟩ := ordinary_lift p (m*2) (by omega)
  rw [← cp_diagonal g hm (D.unity_primitive g)]
  exact joint D h H hm
    (by rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne'])
    (by rw [Fintype.card_eq_nat_card,GaloisField.card _ _ (by omega)])
    r v (goodCharacteristic p g m).1
end R53
end
end

section
noncomputable section
namespace R41
open R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
theorem individual_bound {z : ℂ} (h : IsPrimitiveRoot z p) {a : ZMod p}
    (ha : a ≠ 0) (k : ℕ) :
    ‖ywMoment (fieldGrid F) (twisted h F a) k‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^(ywWidth*k+(ywWidth+2))) := by
  have c : a.val.Coprime p :=
    ZMod.val_coe_unit_coprime (Units.mk0 a ha)
  have he := h.pow_of_coprime _ c
  have t : twisted h F a = (absolute he F : F → ℂ) := by
    funext x
    rw [twist_pow,absolute_apply]
  apply Real.le_sqrt_of_sq_le
  rw [t,Complex.sq_norm]
  have b := ywMoment_bound standard (fieldGrid F) (usable he) k
  rw [wtGrid] at b
  exact b
theorem averaged_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    (averaged p F k : ℝ)^2 ≤ ((p:ℝ)-1)^2 * (Fintype.card F:ℝ)^(ywWidth*k+(ywWidth+2)) := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ p
  have e : ‖(averaged p F k : ℂ)‖ ≤ ((p:ℝ)-1)*Real.sqrt ((Fintype.card F:ℝ)^(ywWidth*k+(ywWidth+2))) := by
    rw [← moment_twist h]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => individual_bound F h (mem_erase.mp hi).1 k)).trans
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at f
  exact f
def wide (p : ℕ) [Fact p.Prime] (k m : ℕ) := averaged p (GaloisField p m) k
theorem wide_bound (k m : ℕ) (hm : 0 < m) :
    (wide p k m : ℝ)^2 ≤ ((p:ℝ)-1)^2 * ((p:ℝ)^(ywWidth*k+(ywWidth+2)))^m := by
  have b := averaged_bound p (GaloisField p m) k
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne',Nat.cast_pow,pow_right_comm] at b
  exact b
end R41
end
end

section
noncomputable section
namespace R41
open R40 Filter Topology Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : PAdic.Scale p)
theorem both_sides (large : 5 ≤ p) :
    ∃ E : ZMod p → PAdic.Scale p, E 1 = D ∧
      ∀ k n : ℕ, 0 < n →
      ∑ a ∈ univ.erase (0:ZMod p), ywMoment (fieldGrid (GaloisField p n))
        (absolute ((E a).unity_primitive large) (GaloisField p n)) k =
        (wide p k n : ℂ_[p]) := by
  have ex (a : ZMod p) : ∃ E : PAdic.Scale p, (a=1 → E=D) ∧
      (a ≠ 0 → E.unity = D.unity^a.val) := by
    by_cases e : a=1
    · exact ⟨D,fun _ => rfl,fun _ => by rw [e,ZMod.val_one,pow_one]⟩
    by_cases f : a=0
    · exact ⟨D,fun _ => rfl,fun g => False.elim (g f)⟩
    obtain ⟨E,h⟩ := D.turn large f
    exact ⟨E,fun g => False.elim (e g),fun _ => h⟩
  choose E h using ex
  refine ⟨E,(h 1).1 rfl,?_⟩
  intro k n _
  unfold wide
  rw [← moment_twist (D.unity_primitive large)]
  apply sum_congr rfl
  intro a ha
  have e : twisted (D.unity_primitive large) (GaloisField p n) a =
      (absolute ((E a).unity_primitive large) (GaloisField p n) : GaloisField p n → ℂ_[p]) := by
    funext x
    rw [twist_pow,absolute_apply,(h a).2 (mem_erase.mp ha).1]
  rw [e]
end R41
end
end

section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic R41 R42 R43
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem wide_spectrum :
    ∃ Z : ZMod p → Scale p, Z 1=D ∧ ∀ k : ℕ, Expands (wide p (k+1)) (bigIndex k h Z) := by
  have l : 5 ≤ p := by omega
  obtain ⟨Z,e,t⟩ := both_sides D l
  refine ⟨Z,e,fun k => ?_⟩
  let f (a : ZMod p) (n : ℕ) :=
    R40.ywMoment (R40.fieldGrid (GaloisField p n))
      (absolute ((Z a).unity_primitive l) (GaloisField p n)) (k+1)
  let b (a : ZMod p) (z : ℂ_[p]) := ((machine k h).euler (Z a) z:ℂ_[p])
  have v := Expansion.sum (univ.erase 0) f b (fun a _ => moments (Z a) k h)
  apply agree v
  · intro n hn
    rw [Finset.sum_apply]
    exact t _ n hn
  intro z _
  simp only [Finset.sum_apply,b,bigIndex,Int.cast_sum]
end R45
end
end

section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R28Linear RamanujanPetersson R41
variable (p : ℕ) [Fact p.Prime]
def Transfer := ∃ a : ℂ_[p] → ℤ, Expands (scaled p) a ∧ Sends a (wide p)
end R43
end
end

section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50 R43
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def HasRoot (z : ℂ_[p]) :=
  ∃ x : Box ℂ_[p] Tile, x≠0 ∧ R48.Cycle (curveChart h) D x ∧ (curveChart h).frob D x=z • x
def Original :=
  ∃ a : ℂ_[p] → ℤ, Expands (R41.scaled p) a ∧ ∀ z≠0, a z<0 → HasRoot D h z
theorem sends {a : ℂ_[p] → ℤ} (b : ∀ z≠0, a z<0 → HasRoot D h z) : Sends a (R41.wide p) := by
  obtain ⟨Z,e,t⟩ := wide_spectrum D h
  intro n
  refine ⟨n+1,Nat.le_succ _,bigIndex n h Z,t n,fun z hz m => ?_⟩
  obtain ⟨x,r,w,g⟩ := b z hz m
  exact sent_weight D h hz e n w g r
theorem transfer (e : Original D h) : Transfer p := by
  obtain ⟨a,m,b⟩ := e
  exact ⟨a,m,sends D h b⟩
end R51
end
end

section
noncomputable section
namespace R67
open R40.PAdic R41 R43 R51 R53 R66
variable {p : ℕ} [Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem scaled_series : Expands (scaled p) (countNet D h) :=
  symmetric_series D h (fun m => (scaled p m : ℂ_[p])) (fun _ e => joint_actual D h e)
theorem original : Original D h :=
  ⟨countNet D h,scaled_series D h,fun z hz b => neg_has D h z hz b⟩
theorem yw_spectral_bound (p : ℕ) [Fact p.Prime] (large : 1344 ≤ p)
    (S : Multiset ℂ) (e : R28Linear.ywFormula p S) {x : ℂ} (hx : x ∈ S) :
    ‖x‖^2 ≤ (p:ℝ)^(ywDegree+1) := by
  have l : 5 ≤ p := by omega
  obtain ⟨a,v,r⟩ := R51.transfer (chooseScale p) large (original (chooseScale p) large)
  apply ywShrink (by omega : 3 ≤ p)
  exact ywAmplify (g:=R41.wide p) (scaled_error p l e)
    (fun k => square_bound (by positivity) (wide_bound (p:=p) k)) v r
      (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)

end R67
end
end

noncomputable section
namespace R67
open RamanujanPetersson
omit [YoungWuDegree] in
theorem yw_root_bound (p : ℕ) [Fact p.Prime] (hp : 1344 ≤ p) (w : ℕ) (hw : Even w)
    (hw0 : 0 < w) (S : Multiset ℂ)
    (e : ∀ n : ℕ, 1 ≤ n →
      (ellSum (GaloisField p n) (fun W => symTrace w (traceFrob W) (p ^ n)) : ℂ) =
        -(variableChangeCard (p ^ n):ℂ)*((S.map (· ^ n)).sum / 2 + 1))
    {x : ℂ} (hx : x ∈ S) : ‖x‖^2 ≤ (p:ℝ)^(w+1) := by
  obtain ⟨m,hm⟩ := hw
  letI : YoungWuDegree := ⟨m-1⟩
  have he : w = ywDegree := by
    change w = 2 * (m-1+1)
    omega
  rw [he] at e ⊢
  exact yw_spectral_bound p hp S e hx

end R67
end
end
