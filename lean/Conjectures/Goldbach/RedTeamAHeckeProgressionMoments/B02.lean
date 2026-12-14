import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.B01

-- SheetCut
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
open Classical
variable [hp : Fact p.Prime] (D : Scale p) (f : Small → ℂ_[p]) {x : BigKey k}
theorem cut_front (hd : 0 < d) (b : frontier x) :
    rawCut (ν:=amp) D d (sheet f) x =
      ∏ i, rawCut (ν:=home) D d f (panel x i) := by
  let o : Fin d := ⟨0,hd⟩
  unfold rawCut
  rw [merge_sum o,Fintype.prod_sum]
  · apply sum_congr rfl
    intro a _
    rw [expand_merge o rfl,piece_merge,sheet_pick _ _ b,prod_mul_distrib]
  intro a h
  obtain ⟨j,hj⟩ := h
  have t : ∃ l : Extra k, expand a (.inr l) ≠ 0 :=
    ⟨j,fun e => hj (Fin.ext e)⟩
  rw [sheet_extra _ _ b.1.ge _ t,mul_zero]
theorem cut_match (hd : 0 < d) (b : 0 ≤ x.pos none) :
    rawCut (ν:=amp) D d (sheet f) x =
      sheet (rawCut (ν:=home) D d f) x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,cut_front _ _ hd e]
  rw [sheet_off _ e,rawCut]
  exact sum_eq_zero fun a _ => by rw [sheet_else _ _ b e,mul_zero]
theorem sheet_cont {g : ℕ → Small → ℂ_[p]} (e : ∀ y, Tendsto (g · y) atTop (𝓝 (f y))) :
    Tendsto (fun d => sheet (g d) x) atTop (𝓝 (sheet f x)) := by
  by_cases b : frontier x
  · simp only [sheet_at _ b]
    exact tendsto_finsetProd _ fun i _ => e _
  simp only [sheet_off _ b]
  exact tendsto_const_nhds
end R46
end
end

-- TensorFrob
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (f : Box ℂ_[p] Small)
theorem total_match (x : BigKey k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get (((machine k h).packet D).total (embed h D f k)) x =
      sheet (((plain h).space D).get (((plain h).packet D).total f)) x := by
  classical
  have y := raw_limit (machine k h) D (embed h D f k) x
  rw [embed_get] at y
  exact tendsto_nhds_unique y
    ((sheet_cont ((plain h).space D |>.get (((plain h).packet D).total f))
      (g:=fun d => rawCut (ν:=home) D d (((plain h).space D).get f))
      (x:=x) (raw_limit (plain h) D f)).congr'
        ((eventually_gt_atTop 0).mono fun _ hd => (cut_match D _ hd e).symm))
theorem frob_get {V J : Type} [Fintype J] [Fintype V]
    {E : Region V} {ν : J → V → ℕ} (C : Chart p E ν) (u : Box ℂ_[p] (Key E)) (i : Key E) :
    (C.space D).get (C.frob D u) i=toll ℂ_[p] p i.face *
      (C.space D).get ((C.packet D).total u) i := by
  rw [Chart.frob,mul_apply_eq_comp,adjusted.read _ (fun _ => rfl)]
  rfl
theorem frob_match (x : BigKey k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get ((machine k h).frob D (embed h D f k)) x =
      sheet (((plain h).space D).get ((plain h).frob D f)) x := by
  rw [frob_get,total_match _ _ _ _ e]
  by_cases b : frontier x
  · rw [sheet_at _ b,sheet_at _ b,panel_toll x b.2,← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => (frob_get _ _ _ _).symm)
  rw [sheet_off _ b,sheet_off _ b,mul_zero]
end R46
end
end

-- TensorLift
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (f : Box ℂ_[p] Small)
theorem depth_zero (x : BigKey k) : depth x ≤ 0 ↔ 0 ≤ x.pos none := by
  unfold depth
  omega
theorem hidden_sub {K I : Type} [NontriviallyNormedField K]
    {x y : Box K I} (U : Weight K I) {w : I → ℕ}
    (e : ∀ i, w i ≤ 0 → U.get x i=U.get y i) : Hidden w (x-y) 0 := by
  intro i a
  change x i-y i=0
  exact sub_eq_zero.mpr (mul_left_cancel₀ (U.nz i) (e _ a))
theorem tensor_mod {z : ℂ_[p]} (e : (plain h).frob D f=z • f) (k : ℕ) :
    Hidden depth ((machine k h).frob D (embed h D f k)-z^(k+1) • (embed h D f k)) 0 := by
  apply hidden_sub ((machine k h).space D)
  intro i a
  rw [frob_match _ _ _ _ ((depth_zero i).mp a),e,
    Weight.get_smul,embed_get]
  have b : ((plain h).space D).get (z • f) =
      fun j => z*((plain h).space D).get f j := funext fun j => Weight.get_smul _ _ _ _
  rw [b,sheet_smul]
theorem sheet_nonzero (u : f≠0) (k : ℕ) :
    ∃ x : BigKey k, 0 ≤ x.pos none ∧ sheet (((plain h).space D).get f) x ≠ 0 := by
  have g := mt ((plain h).space D).vanishes.mp u
  obtain ⟨i,b⟩ := Function.ne_iff.mp g
  let x := bind (k:=k) true 0 (fun _ => i)
  refine ⟨x,le_refl 0,?_⟩
  rw [sheet_at _ (show frontier x from ⟨rfl,rfl⟩)]
  apply prod_ne_zero_iff.mpr
  intro j _
  unfold x
  rw [panel_bind]
  exact b
theorem tensor_lift {z : ℂ_[p]} (hz : z ≠ 0)
    (e : (plain h).frob D f=z • f) (u : f≠0) (k : ℕ) :
    ∃ y : Box ℂ_[p] (BigKey k), y ≠ 0 ∧ (machine k h).frob D y = z^(k+1) • y ∧
      ∀ x : BigKey k, 0 ≤ x.pos none →
        ((machine k h).space D).get y x=sheet (((plain h).space D).get f) x := by
  obtain ⟨v,a,c⟩ := elevate h D (pow_ne_zero _ hz) (tensor_mod h D f e k)
  have m (x : BigKey k) (b : 0≤x.pos none) :
      ((machine k h).space D).get (embed h D f k + v) x=sheet (((plain h).space D).get f) x := by
    rw [Weight.get_add,embed_get,Weight.get,a x ((depth_zero _).mpr b),mul_zero,add_zero]
  refine ⟨_,?_,c,m⟩
  intro n
  obtain ⟨x,t,q⟩ := sheet_nonzero h D f u k
  exact q (by rw [← m _ t,n,Weight.get_zero])
end R46
end
end

-- Fill
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (g : Box K Tile)
open Classical in
def put (x : Small) := if e : band x.pos then g ⟨x.face,x.pos,x.valid,e⟩ else 0
def fill : Box K Small := pack (put g) (A:=‖g‖) (by
  intro i
  rw [put]
  split
  · exact at_most _ _
  simp)
theorem fill_yes (x : Tile) : fill g (forget x)=g x := by
  change put g (forget x)=_
  rw [put,dite_eq_left (show band (forget x).pos from x.valid.2)]
  rfl
theorem fill_no (x : Small) (e : ¬band x.pos) : fill g x=0 := by
  change put g x=_
  rw [put,dite_eq_right e]
theorem fill_nz (e : g ≠ 0) : fill g ≠ 0 := by
  intro a
  apply e
  apply box_ext
  intro x
  rw [← fill_yes,a]
  rfl
theorem fill_scale (c : K) : fill (c • g)=c • fill g := by
  apply box_ext
  intro x
  change put _ _=c*put _ _
  unfold put
  split
  · rfl
  rw [mul_zero]
end R46
end
end

-- FillRead
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : 1344≤p) (D : Scale p) (g : Box ℂ_[p] Tile)
theorem read_yes (x : Tile) : ((plain h).space D).get (fill g) (forget x) =
    ((curveChart h).space D).get g x := by
  rw [Weight.get,fill_yes]
  rfl
theorem read_no (x : Small) (e : ¬band x.pos) :
    ((plain h).space D).get (fill g) x=0 := by
  rw [Weight.get,fill_no _ _ e,mul_zero]
theorem pick_yes (a : Seed → ℕ) (x : Tile) :
    pick flat home hp.out.pos a (((plain h).space D).get (fill g)) (forget x) =
      pick core home hp.out.pos a (((curveChart h).space D).get g) x := by
  rw [pick,pick]
  by_cases e : ∃ y, (jump core home hp.out.pos a).hit x y
  · obtain ⟨y,b⟩ := e
    have t : (jump flat home hp.out.pos a).hit (forget x) (forget y) := b
    rw [Slot.get _ t,Slot.get _ b,read_yes]
  rw [Slot.off _ e]
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ⟨⟨_,_,y.valid,s⟩,b⟩
theorem pick_no (a : Seed → ℕ) (x : Small) (e : ¬band x.pos) :
    pick flat home hp.out.pos a (((plain h).space D).get (fill g)) x=0 := by
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ((band_iff (strong h) b.2).mpr s)
end R46
end
end

-- CoreLift
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : 1344≤p) (D : Scale p) (g : Box ℂ_[p] Tile)
theorem total_yes (x : Tile) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) (forget x) =
      ((curveChart h).space D).get (((curveChart h).packet D).total g) x := by
  have b := has_read (plain h) D (fill g) (forget x)
  simp only [pick_yes] at b
  exact b.unique (has_read (curveChart h) D g x)
theorem total_no (x : Small) (e : ¬band x.pos) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) x = 0 := by
  have b := has_read (plain h) D (fill g) x
  simp only [pick_no _ _ _ _ _ e,mul_zero] at b
  exact b.unique hasSum_zero
theorem frob_fill :
    (plain h).frob D (fill g) = fill ((curveChart h).frob D g) := by
  apply ((plain h).space D).ext
  intro x
  by_cases e : band x.pos
  · let i : Tile := ⟨x.face,x.pos,x.valid,e⟩
    change ((plain h).space D).get _ (forget i) = ((plain h).space D).get _ (forget i)
    rw [read_yes,frob_get,frob_get,total_yes]
    rfl
  rw [read_no _ _ _ _ e,frob_get,total_no _ _ _ _ e,mul_zero]
theorem core_lift {z : ℂ_[p]} (hz : z ≠ 0)
    (e : (curveChart h).frob D g=z • g) (u : g≠0) (k : ℕ) :
    ∃ y : Box ℂ_[p] (BigKey k), y ≠ 0 ∧ (machine k h).frob D y = z^(k+1) • y ∧
      ∀ x : BigKey k, 0 ≤ x.pos none →
        ((machine k h).space D).get y x=sheet (((plain h).space D).get (fill g)) x := by
  apply tensor_lift h D (fill g) hz _ (fill_nz _ u) k
  rw [frob_fill,e,fill_scale]
end R46
end
end

-- RealLink
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ}
theorem band_shove (u : Axis → ℤ) (j : Seed) :
    band u ↔ band (shove u (home j)) := by
  apply band_iff (a:=up j 1 0) (show unitSix 1 from ⟨0,Or.inl (by norm_num)⟩)
  intro i
  simp [move_up,move_zero,shove]
theorem core_ready : Ready core home := by
  have l := affine_ready (fun _ : Axis => false) home
  exact ⟨fun i h e => ⟨l.keep i h.1 e,h.2⟩,
    fun i j h e => ⟨l.grow i j h.1 e,(band_shove _ _).mp h.2⟩⟩
variable [Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
theorem curve_link (i : Axis) :
    Commute (diff (curveChart h) D i) ((curveChart h).frob D) :=
  diff_link _ _ _ core_ready
theorem wide_link (k : ℕ) (i : Big k) :
    Commute (diff (machine k h) D i) ((machine k h).frob D) :=
  diff_link _ _ _ (affine_ready _ _)
end R47
end
end

-- TopCycle
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (x : Box ℂ_[p] (Key E))
def High {K : Type} [NontriviallyNormedField K] (x : Box K (Key E)) :=
  ∀ v : Key E, ∀ i, v.face i=false → x v=0
def Cycle := High x ∧ ∀ i, diff C D i x=0
omit [DecidableEq V] in
theorem high_get {x : Box ℂ_[p] (Key E)} (a : High x) (v : Key E) (e : v.face i=false) :
    (C.space D).get x v=0 := by rw [Weight.get,a _ _ e,mul_zero]
theorem diff_null {x : Box ℂ_[p] (Key E)} :
    diff C D i x = 0 ↔
      ∀ v : Key E, v.face i=false →
        direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos=0 := by
  constructor
  · intro h v e
    have y := diff_get C D i x v
    rw [h,Weight.get_zero,e] at y
    exact y.symm
  intro h
  apply (C.space D).ext
  intro v
  rw [Weight.get_zero,diff_get]
  cases a : v.face i
  · exact h v a
  rfl
omit [DecidableEq V] [Fintype V] in
theorem direct_zero {K : Type} [NontriviallyNormedField K] (c : K) (u : V → ℤ) :
    direct ν i c (fun _ => 0) u=0 := by simp [direct,leg]
end R48
end
end

-- SheetOutside
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
def extract {A : Type} (i : Fin (k+1)) (u : Big k → A) (v : Axis) := u (inside i v)
def factor (x : Small → K) (f : Big k → Bool) (u : Big k → ℤ) (i : Fin (k+1)) :=
  read x (extract i f) (extract i u)
theorem read_invalid {V : Type} {E : Region V} (x : Key E → K) {f : V → Bool}
    {u : V → ℤ} (e : ¬E f u) : read x f u=0 := by
  rw [R47.read,dite_eq_right e]
theorem existence (f : Big k → Bool) (u : Big k → ℤ) :
    wide k f u ↔ ∀ i, flat (extract i f) (extract i u) := by
  constructor
  · intro b i v
    exact b (inside i v)
  rintro e (_ | ⟨i,v⟩)
  · exact Or.inl rfl
  exact e i v
theorem sheet_outside (x : Small → K) (f : Big k → Bool) (u : Big k → ℤ) :
    read (sheet x) f u=
      if u none=0 ∧ f none=true then ∏ i, factor x f u i else 0 := by
  by_cases e : wide k f u
  · rw [read_valid _ e]
    let w : BigKey k := ⟨f,u,e⟩
    split
    next h =>
      rw [sheet_at _ (show frontier w from h)]
      exact prod_congr rfl fun i _ => (read_valid x ((existence f u).mp e i)).symm
    next h => exact sheet_off x h
  rw [read_invalid _ e]
  split
  · obtain ⟨i,b⟩ := not_forall.mp (mt (existence f u).mpr e)
    exact (prod_eq_zero (mem_univ i) (read_invalid x b)).symm
  rfl
end R48
end
end

-- FactorSheet
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : Small → K) (f : Big k → Bool) (u : Big k → ℤ) (t : Fin (k+1))
def other :=
  if u none=0 ∧ f none=true then ∏ i ∈ univ.erase t, factor x f u i else 0
theorem read_isolate :
    read (sheet x) f u = read x (extract t f) (extract t u)*other x f u t := by
  rw [sheet_outside,other]
  split
  · exact (mul_prod_erase _ _ (mem_univ t)).symm
  rw [mul_zero]
theorem extract_one (j : Seed) :
    extract t (shove u (amp (.inl (t,j)))) = shove (extract t u) (home j) := by
  funext v
  simp only [extract,shove,inside_eq,ite_true]
theorem extract_else {l : Fin (k+1)} (e : l ≠ t) (j : Seed) :
    extract l (shove u (amp (.inl (t,j)))) = extract l u := by
  funext v
  simp only [extract,shove,inside_eq,Ne.symm e,ite_false,Nat.cast_zero,add_zero]
theorem other_stays (j : Seed) :
    other x f (shove u (amp (.inl (t,j)))) t = other x f u t := by
  rw [other,other]
  have h : shove u (amp (.inl (t,j))) none=u none := by
    rw [shove,free_none,Nat.cast_zero,add_zero]
  rw [h]
  split
  · apply prod_congr rfl
    intro l hl
    rw [factor,factor,extract_else u t (mem_erase.mp hl).1 j]
  rfl
end R48
end
end

-- SheetDifferential
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : Small → K) (f : Big k → Bool) (u : Big k → ℤ)
    (c : K) (i : Big k)
theorem absent (e : 0≤u none) (a : Term k) (g : 0<amp a none) :
    leg amp i c a (read (sheet x) f) u = 0 := by
  have b : ¬ (shove u (amp a) none=0 ∧ f none=true) := by
    rw [shove]
    omega
  rw [leg,sheet_outside,ite_eq_right b,mul_zero]
theorem sheet_direct (e : 0≤u none) :
    direct amp i c (read (sheet x) f) u =
      (u i:K)*read (sheet x) f u+
      ∑ t : Fin (k+1), ∑ j : Seed, leg amp i c (.inl (t,j)) (read (sheet x) f) u := by
  rw [direct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h (a : Extra k) : leg amp i c (.inr a) (read (sheet x) f) u = 0 :=
    absent x f u c i e _ (extra_pos _)
  rw [sum_eq_zero (fun a _ => h a),add_zero]
theorem none_direct (e : 0≤u none) : direct amp none c (read (sheet x) f) u=0 := by
  rw [sheet_direct _ _ _ _ _ e,sheet_outside]
  have h (a : Fin (k+1) × Seed) : leg amp none c (.inl a) (read (sheet x) f) u = 0 := by
    rw [leg,free_none,Nat.cast_zero,mul_zero,zero_mul]
  simp only [h,sum_const_zero,add_zero]
  split
  next b => rw [b.1,Int.cast_zero,zero_mul]
  rw [mul_zero]
theorem part_direct (e : 0≤u none) (t : Fin (k+1)) (v : Axis) :
    direct amp (inside t v) c (read (sheet x) f) u =
      (u (inside t v):K)*read (sheet x) f u+
      ∑ j : Seed, leg amp (inside t v) c (.inl (t,j)) (read (sheet x) f) u := by
  rw [sheet_direct _ _ _ _ _ e,sum_eq_single t]
  · intro l _ b
    apply sum_eq_zero
    intro j _
    rw [leg,inside_eq,ite_eq_right b,Nat.cast_zero,mul_zero,zero_mul]
  simp
end R48
end
end

-- FillCycle
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : 1344≤p) (D : Scale p) (g : Box ℂ_[p] Tile)
theorem read_fill (f : Axis → Bool) (u : Axis → ℤ) :
    read (((plain h).space D).get (fill g)) f u =
    read (((curveChart h).space D).get g) f u := by
  by_cases e : core f u
  · rw [read_valid _ e,read_valid _ e.1]
    exact read_yes h D g ⟨f,u,e⟩
  simp only [R47.read,dite_eq_right e]
  split
  next a => exact read_no _ _ _ _ (fun t => e ⟨a,t⟩)
  rfl
theorem read_bad (f : Axis → Bool) {u : Axis → ℤ} (e : ¬band u) :
    read (((curveChart h).space D).get g) f u=0 := by
  rw [R47.read,dite_eq_right (show ¬core f u from fun t => e t.2)]
theorem fill_cycle (c : Cycle (curveChart h) D g) : Cycle (plain h) D (fill g) := by
  constructor
  · intro v i t
    by_cases a : band v.pos
    · let w : Tile := ⟨v.face,v.pos,v.valid,a⟩
      exact (fill_yes g w).trans (c.1 w i t)
    exact fill_no _ _ a
  intro i
  rw [diff_null]
  intro v t
  have l : read (((plain h).space D).get (fill g)) (raised i v) =
      read (((curveChart h).space D).get g) (raised i v) := funext (read_fill h D g _)
  rw [l]
  by_cases a : band v.pos
  · exact (diff_null _ _ _).mp (c.2 i) ⟨v.face,v.pos,v.valid,a⟩ t
  rw [direct,read_bad _ _ _ _ a,mul_zero,zero_add]
  apply sum_eq_zero
  intro j _
  rw [leg,read_bad _ _ _ _ (mt (band_shove v.pos j).mpr a),mul_zero]
end R48
end
end

-- PartCycle
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : Small → K) (f : Big k → Bool) (u : Big k → ℤ) (t : Fin (k+1))
theorem part_isolate (c : K) (v : Axis) (e : 0≤u none) :
    direct amp (inside t v) c (read (sheet x) f) u =
      direct home v c (read x (extract t f)) (extract t u) * other x f u t := by
  rw [part_direct _ _ _ _ e,read_isolate x f u t,direct,add_mul,Finset.sum_mul]
  congr 1
  · rw [mul_assoc]
    rfl
  apply sum_congr rfl
  intro j _
  rw [leg,leg,inside_eq,ite_eq_left rfl,read_isolate _ _ _ t,extract_one,other_stays]
  simp only [mul_assoc]
theorem extract_set (v : Axis) :
    extract t (setAt (inside t v) true f)=setAt v true (extract t f) := by
  funext w
  by_cases h : w=v
  · simp only [extract,h,set_self]
  have b : inside t w ≠ inside t v := by simp [inside,h]
  rw [set_else h,extract,set_else b]
  rfl
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (g : Box ℂ_[p] Small)
theorem sheet_cycle (a : Cycle (plain h) D g) (i : Big k) (v : BigKey k)
    (e : 0≤v.pos none) (b : v.face i=false) :
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos = 0 := by
  rcases i with _ | ⟨l,w⟩
  · exact none_direct _ _ _ _ e
  change direct amp (inside l w) _ (read (sheet _) (raised (inside l w) v)) _ = 0
  rw [part_isolate _ _ _ l _ _ e,raised,extract_set]
  have t := (diff_null _ _ _).mp (a.2 w) (panel v l) b
  exact (congrArg (· * _) t).trans (zero_mul _)
end R48
end
end

-- TopTransfer
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (g : Box ℂ_[p] Small) (y : Box ℂ_[p] (BigKey k))
def Covers :=
  ∀ v : BigKey k, 0≤v.pos none →
    ((machine k h).space D).get y v=sheet (((plain h).space D).get g) v
theorem cover_read (a : Covers h D g y) (f : Big k → Bool) (u : Big k → ℤ)
    (e : 0 ≤ u none) :
    read (((machine k h).space D).get y) f u =
      read (sheet (((plain h).space D).get g)) f u := by
  by_cases b : wide k f u
  · rw [read_valid _ b,read_valid _ b]
    exact a ⟨f,u,b⟩ e
  rw [read_invalid _ b,read_invalid _ b]
theorem cover_high (a : Covers h D g y) (u : High g) (v : BigKey k)
    (e : 0≤v.pos none) (i : Big k) (b : v.face i=false) : y v=0 := by
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get y v=0
  rw [a v e]
  by_cases t : frontier v
  · rw [sheet_at _ t]
    rcases i with _|⟨l,w⟩
    · exact False.elim ((Bool.false_ne_true) (b.symm.trans t.2))
    exact prod_eq_zero (mem_univ l) (high_get _ _ w u (panel v l) b)
  exact sheet_off _ t
theorem top_all (a : Covers h D g y) (u : High g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) : High y := by
  intro v i b
  let f := fun m : Big k → Bool => m i=false
  let S := sectionOp ℂ_[p] (wide k) f
  have s : Hidden depth (S y) 0 := by
    intro w t
    rw [show S=sectionOp ℂ_[p] (wide k) f from rfl,section_get]
    split
    next c => exact cover_high _ _ _ _ a u w ((depth_zero _).mp t) i c
    rfl
  have q : (machine k h).frob D (S y) = z • S y := by
    rw [← mul_apply_eq_comp,← (section_frob (machine k h) D f).eq,mul_apply_eq_comp,e,map_smul]
  have m := (big_pushes h D k).kill s hz q
  have r : S y v=0 := by rw [m];rfl
  rwa [show S=sectionOp ℂ_[p] (wide k) f from rfl,section_get,ite_eq_left (show f _ from b)] at r
end R48
end
end

-- CycleLift
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (g : Box ℂ_[p] Small) (y : Box ℂ_[p] (BigKey k))
theorem cover_direct (a : Covers h D g y) (i : Big k) (v : BigKey k)
    (e : 0≤v.pos none) :
    direct amp i D.pi (read (((machine k h).space D).get y) (raised i v)) v.pos =
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos := by
  rw [direct,direct,cover_read h D g y a _ _ e]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [leg,leg,cover_read h D g y a _ _ (by rw [shove];omega)]
theorem cover_cycle (a : Covers h D g y) (u : Cycle (plain h) D g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) :
    Cycle (machine k h) D y := by
  refine ⟨top_all h D g y a u.1 hz e,fun i => ?_⟩
  apply (big_pushes h D k).kill _ hz
  · rw [← mul_apply_eq_comp,← (wide_link h D k i).eq,mul_apply_eq_comp,e,map_smul]
  intro v t
  have m := (depth_zero v).mp t
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get _ v=0
  rw [diff_get,cover_direct h D g y a _ _ m]
  cases b : v.face i
  · exact sheet_cycle h D g u i v m b
  rfl
theorem cycle_lift {x : Box ℂ_[p] Tile} {z : ℂ_[p]} (hz : z≠0)
    (u : Cycle (curveChart h) D x) (e : (curveChart h).frob D x=z • x)
    (a : x≠0) (k : ℕ) :
    ∃ v : Box ℂ_[p] (BigKey k), v ≠ 0 ∧
      (machine k h).frob D v = z^(k+1) • v ∧ Cycle (machine k h) D v := by
  obtain ⟨v,r,b,t⟩ := core_lift h D x hz e a k
  exact ⟨v,r,b,cover_cycle h D (fill x) v t (fill_cycle h D x u) (pow_ne_zero _ hz) b⟩
end R48
end
end

-- Spikes
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
def chief : Big k → Term k
  | some t => .inr (.inl t)
  | none => .inr (.inr (.inr ()))
def spike (i : Big k) := amp (chief i)
def cap : Big k → ℕ
  | some _ => 336
  | none => 1056
def floorCost : Big k → ℕ
  | some _ => 672
  | none => 1344
theorem spike_none (i : Big k) :
    spike i none = if i=none then 7 else 1 := by
  cases i <;> simp [spike,chief,amp,atom]
theorem spike_inner (i : Big k) (t : Blocks k) :
    spike i (some t) = if i=some t then 18 else 0 := by
  cases i <;> simp [spike,chief,amp,atom,eq_comm]
theorem spike_self (i : Big k) :
    spike i i = if i=none then 7 else 18 := by
  cases i
  · exact spike_none _
  simp [spike_inner]
theorem spike_pos (i : Big k) : 0<spike i i := by rw [spike_self];split <;> decide
theorem room (i : Big k) : 192≤cap i ∧ cap i < floorCost i := by
  cases i <;> simp [cap,floorCost]
theorem lower_term {i : Big k} {j : Term k} (e : j≠chief i) (b : amp j i ≠ 0) :
    load gain (amp j)≤cap i := by
  rcases j with ⟨l,d⟩|(t|(⟨u,v⟩|_))
  · rw [amp,spread_load]
    refine (home_cost _).trans ?_
    cases i <;> norm_num [cap]
  · cases i with
    | none => simp [cap,amp,load_add,load_atom,gain]
    | some s =>
      have m : s≠t := by rintro rfl;exact e rfl
      simp [amp,atom,m] at b
  · simp only [amp,tie,inside,load_add,load_atom,gain]
    cases i <;> norm_num [cap]
  cases i
  · exact (e rfl).elim
  simp [amp,atom] at b
theorem b_width {t : Blocks k} {j : Term k} (e : amp j (some t) ≠ 0) :
    amp j none ≤ 1 := by
  rcases j with ⟨l,d⟩|(w|(⟨u,v⟩|_))
  · rw [free_none];decide
  · simp [amp,atom]
  · simp [amp,tie,inside,atom]
  simp [amp,atom] at e
end R49
end
end

-- SpikeRows
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable (i : Big k) (x : BigKey k)
def ascend : BigKey k :=
  ⟨raised i x,shove x.pos (spike i),
    (affine_ready torus amp).grow i (chief i) x.valid (spike_pos i).ne'⟩
def mayDrop := x.face i=true ∧ (spike i i:ℤ) ≤ x.pos i
theorem ascending (v : BigKey k) (w : Blocks k) :
    (if v.face (some w) then 1 else 0:ℤ) ≤ v.pos (some w) :=
  (v.valid (some w)).resolve_left (by simp [torus])
theorem inner_nonneg (t : Blocks k) : 0 ≤ x.pos (some t) := by
  have a := ascending x t
  split at a <;> omega
def descend (b : mayDrop i x) : BigKey k where
  face := setAt i false x.face
  pos := fun j => x.pos j-(spike i j:ℤ)
  valid := by
    rintro (_ | t)
    · exact Or.inl rfl
    right
    by_cases e : some t=i
    · subst i
      rw [set_self]
      exact sub_nonneg.mpr b.2
    simp only [set_else e,spike_inner,Ne.symm e,ite_false,Nat.cast_zero,sub_zero]
    exact ascending x t
theorem down_front (b : mayDrop i x) : (descend i x b).face i=false := set_self _ _ _
theorem asc_desc (b : mayDrop i x) : ascend i (descend i x b)=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no b.1]
  funext j
  simp only [ascend,descend,shove,sub_add_cancel]
theorem desc_asc (e : x.face i=false) (b : mayDrop i (ascend i x)) :
    descend i (ascend i x) b=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no e]
  funext j
  simp only [ascend,descend,shove,add_sub_cancel_right]
theorem can_asc (e : 0 ≤ x.pos i) : mayDrop i (ascend i x) :=
  ⟨set_self _ _ _,le_add_of_nonneg_left e⟩
theorem down_nonneg (b : mayDrop i x) : 0 ≤ (descend i x b).pos i := sub_nonneg.mpr b.2
end R49
end
end

-- GainStep
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable (x : BigKey k)
theorem inner_grows (s t : Blocks k) :
    ((ascend (some t) x).pos (some s)).natAbs =
      (x.pos (some s)).natAbs + if t=s then 18 else 0 := by
  have e := inner_nonneg x s
  have g : (ascend (some t) x).pos (some s) =
      x.pos (some s) + (spike (some t) (some s):ℤ) := rfl
  rw [g,spike_inner]
  by_cases b : t=s <;> simp only [b,Option.some.injEq,ite_true,ite_false] <;> omega
theorem inner_spent (t : Blocks k) :
    (∑ s, 48*((ascend (some t) x).pos (some s)).natAbs) =
      (∑ s, 48*(x.pos (some s)).natAbs) + 864 := by
  simp only [inner_grows,mul_add,sum_add_distrib,← Finset.mul_sum,
    sum_ite_eq,mem_univ,ite_true]
  rfl
theorem rise_cost (i : Big k) (e : 0 ≤ x.pos i) :
    degree gain x+floorCost i ≤ degree gain (ascend i x) := by
  simp only [degree,level,Fintype.sum_option,gain]
  cases i with
  | some t =>
    rw [inner_spent,floorCost]
    have h : (ascend (some t) x).pos none=x.pos none+1 := by
      change shove x.pos (spike (some t)) none = _
      simp [shove,spike_none]
    rw [h]
    omega
  | none =>
    have h : (ascend none x).pos none=x.pos none+7 := by
      change shove x.pos (spike none) none = _
      simp [shove,spike_none]
    have b (s) : (ascend none x).pos (some s)=x.pos (some s) := by
      change shove x.pos (spike none) (some s)=_
      simp [shove,spike_inner]
    simp only [b,h,floorCost]
    omega
end R49
end
end

-- SpikeBounds
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def amount (i : Big k) := D.pi * (spike i i:ℂ_[p])
theorem amount_nz (i : Big k) : amount D i ≠ 0 :=
  mul_ne_zero D.pi_ne (Nat.cast_ne_zero.mpr (spike_pos i).ne')
theorem pi_inv : ‖D.pi‖⁻¹=base D^192 := by
  rw [← norm_inv,show 192=8*24 from rfl,pow_mul,base_power]
  exact D.c_norm
include h in
theorem amount_norm (i : Big k) : ‖(amount D i)⁻¹‖=base D^192 := by
  have l : spike i i<p := by rw [spike_self];split <;> omega
  rw [amount,norm_inv,norm_mul,cp_unit p (spike_pos i) l,mul_one,pi_inv]
def invRate (i : Big k) := base D^192 / base D^floorCost i
def errRate (i : Big k) := ‖D.pi‖*base D^cap i
theorem inv_nonneg (i : Big k) : 0 ≤ invRate D i := by
  have := base_pos D
  unfold invRate
  positivity
theorem inv_le (i : Big k) : invRate D i ≤ 1 := by
  unfold invRate
  have b := base_pos D
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (base_large D).le ((room i).1.trans (room i).2.le)
theorem err_big (i : Big k) : 1 ≤ errRate D i := by
  rw [errRate,mul_comm,← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr D.pi_ne),pi_inv]
  exact pow_le_pow_right₀ (base_large D).le (room i).1
theorem strict_gap (i : Big k) : invRate D i * errRate D i < 1 := by
  have u := base_pos D
  rw [invRate,errRate,← pi_inv,div_mul_eq_mul_div,← mul_assoc,inv_mul_cancel₀
    (norm_pos_iff.mpr D.pi_ne).ne',one_mul,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (base_large D) (room i).2
end R49
end
end

-- Backward
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (i : Big k)
def lowerSlot : Slot (BigKey k) (BigKey k) where
  hit v w := ∃ b : mayDrop i v, w=descend i v b
  unique := by
    rintro v w z ⟨b,rfl⟩ ⟨a,rfl⟩
    rfl
theorem backwards_bound (v w : BigKey k) (e : (lowerSlot i).hit v w) :
    ‖(amount D i)⁻¹‖*‖((machine k h).space D).val w‖ ≤
      ‖((machine k h).space D).val v‖*invRate D i := by
  obtain ⟨b,rfl⟩ := e
  have l := rise_cost (descend i v b) i (down_nonneg _ _ _)
  rw [asc_desc] at l
  have r := base_pos D
  rw [amount_norm _ h,Chart.norm_space,Chart.norm_space,invRate,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_assoc,← pow_add,mul_comm _ (base D^192)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le l) (by positivity)
def back := ((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose
theorem back_norm (x : Box ℂ_[p] (BigKey k)) :
    ‖back D h i x‖ ≤ invRate D i*‖x‖ :=
  ((back D h i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
      (inv_nonneg D i) (backwards_bound D h i)).choose_spec.1) (norm_nonneg _))
open Classical in
theorem back_get (x : Box ℂ_[p] (BigKey k)) (v : BigKey k) :
    ((machine k h).space D).get (back D h i x) v =
      if b : mayDrop i v then (amount D i)⁻¹*((machine k h).space D).get x (descend i v b)
      else 0 := by
  rw [back,((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose_spec.2]
  split
  next b => rw [Slot.get _ (show (lowerSlot i).hit v (descend i v b) from ⟨b,rfl⟩)]
  next b => rw [(lowerSlot i).off (i:=v) (fun ⟨_,t,_⟩ => b t),mul_zero]
end R49
end
end

-- MinorTerms
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (i : Big k)
theorem tap_norm {V J : Type} [Fintype V] [Fintype J] {E : Region V} {ν : J → V → ℕ}
    (C : Chart p E ν) (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (b : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) :
    ‖tap C D g w b e‖ ≤ A*base D^load C.r w :=
  (tap_exists C D g w b e).choose_spec.1
theorem toe_bound (j : Term k) (e : j≠chief i) :
    ‖toe (machine k h) D i j‖ ≤ errRate D i := by
  have l := base_pos D
  rw [toe]
  apply (tap_norm _ _ _ _ _ _).trans
  by_cases t : amp j i=0
  · rw [t,Nat.cast_zero,mul_zero,norm_zero,zero_mul]
    exact zero_le_one.trans (err_big _ _)
  rw [norm_mul,errRate]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_le_pow_right₀ (base_large D).le (lower_term e t)) (by positivity) (norm_nonneg _)
theorem vertical_bound :
    ‖vertical (machine k h) D i‖ ≤ errRate D i := by
  rw [vertical]
  apply (tap_norm _ _ _ _ _ _).trans
  simpa only [load,mul_zero,sum_const_zero,pow_zero,one_mul] using err_big D i
open Classical R42 in
theorem other_bound (x : Box ℂ_[p] (BigKey k)) :
    ‖(∑ j ∈ univ.erase (chief i), toe (machine k h) D i j) x‖ ≤ errRate D i*‖x‖ := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey k)
  rw [sum_apply]
  have b := zero_le_one.trans (err_big D i)
  refine ultra_sum _ _ (by positivity) (fun j hj => ?_)
  exact ((toe (machine k h) D i j).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (toe_bound D h i j (mem_erase.mp hj).1) (norm_nonneg _))
end R49
end
end

-- ForwardTerm
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (i : Big k)
def front :=
  sectionOp ℂ_[p] (wide k) (fun f => f i=false) * toe (machine k h) D i (chief i)
variable (x : Box ℂ_[p] (BigKey k))
theorem front_get (v : BigKey k) :
    ((machine k h).space D).get (front D h i x) v =
      if v.face i then 0 else amount D i*((machine k h).space D).get x (ascend i v) := by
  rw [front,mul_apply_eq_comp,section_read,toe_get,leg]
  cases e : v.face i
  · simp only [ite_true,Bool.false_eq_true,ite_false]
    exact congrArg (_*·) (read_valid _ (ascend i v).valid)
  simp
theorem mask_norm {K I : Type} [NontriviallyNormedField K] {E : Region I}
    (b : (I → Bool) → Prop) (y : Box K (Key E)) : ‖sectionOp K E b y‖ ≤ ‖y‖ := by
  apply supremum (norm_nonneg _)
  intro v
  rw [section_get]
  split
  · exact at_most _ _
  rw [norm_zero]
  exact norm_nonneg y
theorem front_error :
    ‖(diff (machine k h) D i - front D h i) x‖ ≤ errRate D i*‖x‖ := by
  classical
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey k)
  have e : fullOp (machine k h) D i - toe (machine k h) D i (chief i) =
      vertical (machine k h) D i + ∑ j ∈ univ.erase (chief i), toe (machine k h) D i j := by
    rw [fullOp,add_sub_assoc,sum_erase_eq_sub (mem_univ (chief i))]
  rw [diff,front,← mul_sub,mul_apply_eq_comp,e,add_apply]
  apply (mask_norm _ _).trans
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (((vertical (machine k h) D i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (vertical_bound D h i) (norm_nonneg _))) (other_bound D h i x))
end R49
end
end

-- FrontBack
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (i : Big k)
variable (x : Box ℂ_[p] (BigKey k))
theorem row_zero {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v : Box K I) (i : I) :
    U.get v i=0 ↔ v i=0 := by rw [Weight.get,mul_eq_zero];simp [U.nz]
theorem row_same {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v w : Box K I) (i : I) :
    U.get v i=U.get w i ↔ v i=w i := by
  rw [Weight.get,Weight.get,mul_right_inj' (U.nz _)]
theorem front_back (a : ∀ v, x v≠0 → v.face i=false ∧ 0≤v.pos i) :
    front D h i (back D h i x)=x := by
  apply ((machine k h).space D).ext
  intro v
  rw [front_get]
  by_cases e : v.face i=false ∧ 0≤v.pos i
  · rw [e.1,back_get,dite_eq_left (can_asc i v e.2),desc_asc _ _ e.1,
      mul_inv_cancel_left₀ (amount_nz _ _)]
    rfl
  rw [(row_zero _ _ _).mpr (not_ne_iff.mp (mt (a v) e))]
  split
  · rfl
  next b =>
    have t : ¬mayDrop i (ascend i v) := by
      intro l
      have y : (spike i i:ℤ) ≤ v.pos i+(spike i i:ℤ) := l.2
      exact e ⟨Bool.eq_false_iff.mpr b,by omega⟩
    rw [back_get,dite_eq_right t,mul_zero]
theorem back_front : ‖x-back D h i (front D h i x)‖ ≤ ‖x‖ := by
  apply supremum (norm_nonneg _)
  intro v
  change ‖x v-back D h i (front D h i x) v‖ ≤ _
  by_cases b : mayDrop i v
  · have t : back D h i (front D h i x) v = x v := by
      rw [← row_same ((machine k h).space D),back_get,dite_eq_left b,front_get,
        down_front,asc_desc,ite_eq_right Bool.false_ne_true,inv_mul_cancel_left₀ (amount_nz _ _)]
    rw [t,sub_self,norm_zero]
    exact norm_nonneg _
  have t : back D h i (front D h i x) v=0 := by
    rw [← row_zero ((machine k h).space D),back_get,dite_eq_right b]
  rw [t,sub_zero]
  exact at_most _ _
end R49
end
end

-- BlocksWall
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable {K I : Type} [NontriviallyNormedField K]
def wall (K I : Type) [NontriviallyNormedField K] (P : I → Prop) : Submodule K (Box K I) :=
  { carrier := {x | ∀ i, x i≠0 → P i}, add_mem' := by
      intro x y a b i e
      by_contra h
      have u := not_ne_iff.mp (mt (a i) h)
      have t := not_ne_iff.mp (mt (b i) h)
      apply e
      change x i+y i=0
      rw [u,t,add_zero]
    zero_mem' := fun _ h => (h rfl).elim
    smul_mem' := by
      intro c x a i e
      apply a
      intro h
      apply e
      change c*x i=0
      rw [h,mul_zero]
  }
theorem wall_iff (P : I → Prop) (x : Box K I) : x ∈ wall K I P ↔ ∀ i, x i≠0 → P i := Iff.rfl
theorem wall_closed (P : I → Prop) : IsClosed (wall K I P : Set (Box K I)) := by
  have e : (wall K I P : Set (Box K I)) =
      ⋂ i, ⋂ (_ : ¬P i), {x | atRow (K:=K) i x=0} := by
    ext x
    simp only [SetLike.mem_coe,wall_iff,Set.mem_iInter,Set.mem_ofPred,row_apply]
    exact forall_congr' fun _ => by tauto
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (atRow (K:=K) i).continuous continuous_const
abbrev BandFace (k : ℕ) := (Big k → Bool) → Prop
def strip (B : BandFace k) (P : ℤ → Prop) :=
  wall K (BigKey k) (fun v => B v.face ∧ P (v.pos none))
def below (B : BandFace k) (i : Big k) : BandFace k :=
  fun f => f i=false ∧ B (setAt i true f)
end R49
end
end

-- DiffWitness
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
theorem read_witness {K V : Type} [NontriviallyNormedField K] {E : Region V} {f : V → Bool}
    {u : V → ℤ} (U : Weight K (Key E)) (x : Box K (Key E))
    (e : read (U.get x) f u ≠ 0) : ∃ w, x w ≠ 0 ∧ w.face=f ∧ w.pos=u := by
  by_cases b : E f u
  · rw [read_valid _ b] at e
    exact ⟨⟨f,u,b⟩,mt (row_zero _ _ _).mpr e,rfl,rfl⟩
  exact (e (read_invalid _ b)).elim
theorem diff_witness (x : Box ℂ_[p] (Key E)) (v : Key E)
    (e : diff C D i x v≠0) :
    v.face i=false ∧ ∃ w, x w≠0 ∧ w.face=raised i v ∧
      (w.pos=v.pos ∨ ∃ j, ν j i ≠ 0 ∧ w.pos=shove v.pos (ν j)) := by
  have l := mt (row_zero (C.space D) _ _).mp e
  rw [diff_get] at l
  cases t : v.face i
  case true => exact (l (by rw [t];rfl)).elim
  refine ⟨rfl,?_⟩
  simp only [t,Bool.false_eq_true,ite_false,direct] at l
  by_contra m
  apply l
  have b : read ((C.space D).get x) (raised i v) v.pos = 0 := by
    by_contra h
    obtain ⟨w,y,r,a⟩ := read_witness _ _ h
    exact m ⟨w,y,r,Or.inl a⟩
  rw [b,mul_zero,zero_add]
  apply sum_eq_zero
  intro j _
  rw [leg]
  by_cases h : ν j i=0
  · rw [h,Nat.cast_zero,mul_zero,zero_mul]
  apply mul_eq_zero_of_right
  by_contra g
  obtain ⟨w,y,r,a⟩ := read_witness _ _ g
  exact m ⟨w,y,r,Or.inr ⟨j,h,a⟩⟩
end R49
end
end

-- DropInterchange
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable (s t : Blocks k) (v : BigKey k) (e : s≠t)
include e in
theorem other_up : (ascend (some t) v).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) true _
include e in
theorem other_down (b : mayDrop (some t) v) : (descend (some t) v b).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) false _
include e in
theorem may_swap : mayDrop (some s) (ascend (some t) v) ↔ mayDrop (some s) v := by
  rw [mayDrop,other_up s t v e,mayDrop]
  have b : (ascend (some t) v).pos (some s) = v.pos (some s) := by
    change shove v.pos (spike (some t)) (some s)=_
    simp [shove,spike_inner,Ne.symm e]
  rw [b]
include e in
theorem drop_swap (b : mayDrop (some s) v) (a : mayDrop (some s) (ascend (some t) v)) :
    ascend (some t) (descend (some s) v b) = descend (some s) (ascend (some t) v) a := by
  apply Key.ext
  · exact set_swap (show some t ≠ some s by simpa using e.symm) _ _ _
  funext i
  simp only [ascend,descend,shove]
  omega
end R49
end
end

-- BackSwap
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem back_swap (s t : Blocks k) (e : t≠s) :
    Commute (back D h (some s)) (front D h (some t)) := by
  apply op_ext
  intro x v
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  change ((machine k h).space D).get _ v=((machine k h).space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,back_get,front_get,back_get]
  by_cases b : mayDrop (some s) v
  · have r := (may_swap s t v e.symm).mpr b
    rw [dite_eq_left b,dite_eq_left r,front_get,other_down t s v e,drop_swap s t v e.symm b r]
    split
    · rw [mul_zero]
    rw [mul_left_comm]
  have t := mt (may_swap s t v e.symm).mp b
  rw [dite_eq_right b,dite_eq_right t,mul_zero,ite_self]
end R49
end
end

-- StripMoves
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (i : Big k)
theorem width_all {i : Big k} {j : Term k} (b : amp j i ≠ 0) :
    amp j none ≤ spike i none := by
  rw [spike_none]
  cases i
  · rcases j with a|(s|(⟨t,v⟩|_))
    · rw [free_none];simp
    · simp [amp,atom]
    · simp [amp,tie,atom,inside]
    simp [amp,atom]
  exact b_width b
def target (B : BandFace k) (P : ℤ → Prop) (i : Big k) :=
  strip (K:=ℂ_[p]) (below B i) (fun n => P (n+spike i none))
variable (B : BandFace k) (P : ℤ → Prop) (x : Box ℂ_[p] (BigKey k))
theorem strip_diff (m : Monotone P) (e : x∈strip B P) :
    diff (machine k h) D i x ∈ target (p:=p) B P i := by
  intro v t
  obtain ⟨a,w,b,g,r⟩ := diff_witness (machine k h) D i x v t
  have l : B w.face ∧ P (w.pos none) := e w b
  refine ⟨⟨a,by rw [g] at l;exact l.1⟩,m (a:=w.pos none) ?_ l.2⟩
  rcases r with r|⟨j,y,r⟩
  · rw [r]
    omega
  rw [r,shove]
  have := width_all y
  omega
theorem strip_back (e : x∈target (p:=p) B P i) :
    back D h i x∈strip B P := by
  intro v t
  have a := mt (row_zero ((machine k h).space D) _ _).mp t
  rw [back_get] at a
  split at a
  next b =>
    have m := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul a)
    have l : below B i (descend i v b).face ∧
        P ((descend i v b).pos none+spike i none) := e _ m
    exact ⟨by simpa only [descend,set_twice,set_no b.1] using l.1.2,
      by simpa only [descend,sub_add_cancel] using l.2⟩
  exact (a rfl).elim
end R49
end
end

-- TorusRegime
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
abbrev outerD (k : ℕ) := diff (machine k h) D none
variable (B : BandFace k)
set_option maxRecDepth 20000 in
def toric : Principal (fun _ : Unit => outerD D h k) univ
    (strip B (fun t => 7≤t)) (fun _ => target (p:=p) B (fun t => 7≤t) none) where
  L _ := front D h none
  A _ := back D h none
  a := invRate D (none : Big k)
  b := errRate D (none : Big k)
  pa := R49.inv_nonneg D (none : Big k)
  pb := zero_le_one.trans (err_big D (none : Big k))
  one := inv_le D (none : Big k)
  gap := strict_gap D (none : Big k)
  closed := wall_closed _
  comm _ _ _ _ := Commute.refl _
  maps _ _ x e := strip_diff D h none B _ x (fun _ _ d t => le_trans t d) e
  lifts _ _ x e := strip_back D h none B _ x e
  norm _ _ := back_norm D h none
  error _ _ := front_error D h none
  undo _ _ w e := by
    apply front_back D h none
    intro v b
    have t := (e v b).2
    change 7≤v.pos none + (spike none none:ℤ) at t
    rw [spike_none,ite_eq_left rfl] at t
    exact ⟨(e v b).1.1,by omega⟩
  proj _ _ := back_front D h none
  swap _ _ _ _ b := (b (Subsingleton.elim _ _)).elim
theorem toric_solve (x : Box ℂ_[p] (BigKey k)) (e : x∈strip (below B none) (fun t => 0≤t)) :
    ∃ y∈strip B (fun t => 7≤t), ‖y‖≤‖x‖ ∧ outerD D h k y=x := by
  have := box_ultra (I:=BigKey k) (K:=ℂ_[p])
  have t : x∈target (p:=p) B (fun t => 7≤t) none := by
    intro v b
    refine ⟨(e v b).1,?_⟩
    change 7≤v.pos none + (spike none none:ℤ)
    rw [spike_none,ite_eq_left rfl]
    have a : 0≤v.pos none := (e v b).2
    omega
  obtain ⟨y,m,a,b⟩ := (toric D h B).control.solve (v:=fun _ => x)
    ⟨fun _ _ => t,fun _ _ _ _ => rfl⟩ (norm_nonneg x) (fun _ _ => le_rfl)
  exact ⟨y,m,a,b () (mem_univ _)⟩
end R49
end
end

-- AffineRegime
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
abbrev derivs (k : ℕ) (t : Blocks k) := diff (machine k h) D (some t)
abbrev outputs (B : BandFace k) (P : ℤ → Prop) (t : Blocks k) :=
  target (p:=p) B P (some t)
variable (B : BandFace k) (P : ℤ → Prop) (S : Finset (Blocks k))
set_option maxRecDepth 20000 in
def regime (m : Monotone P) :
    Principal (derivs D h k) S (strip B P) (outputs (p:=p) B P) where
  L t := front D h (some t)
  A t := back D h (some t)
  a := invRate D (some ((0,S0) : Blocks k))
  b := errRate D (some ((0,S0) : Blocks k))
  pa := R49.inv_nonneg D (some ((0,S0) : Blocks k))
  pb := zero_le_one.trans (err_big D (some ((0,S0) : Blocks k)))
  one := inv_le D (some ((0,S0) : Blocks k))
  gap := strict_gap D (some ((0,S0) : Blocks k))
  closed := wall_closed _
  comm i _ j _ := diff_swap (machine k h) D (some i) (affine_ready _ _) (some j)
  maps i _ x e := strip_diff D h (some i) B P x m e
  lifts i _ x e := strip_back D h (some i) B P x e
  norm i _ := back_norm D h (some i)
  error i _ := front_error D h (some i)
  undo i _ w a := front_back D h (some i) w (fun v b => ⟨(a v b).1.1,inner_nonneg _ _⟩)
  proj i _ := back_front D h (some i)
  swap i _ j _ := back_swap D h i j
theorem affine_solve (m : Monotone P) {v : Blocks k → Box ℂ_[p] (BigKey k)}
    (a : Fits (derivs D h k) S (outputs (p:=p) B P) v) {M : ℝ} (u : 0≤M)
    (l : Minor S v M) :
    ∃ x∈strip (K:=ℂ_[p]) B P, ‖x‖≤M ∧ ∀ i∈S, derivs D h k i x = v i := by
  have := box_ultra (I:=BigKey k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.solve a u l
theorem affine_correct (m : Monotone P) {x : Box ℂ_[p] (BigKey k)} (e : x∈strip B P)
    {M : ℝ} (u : 0≤M) (l : ∀ i∈S, ‖derivs D h k i x‖ ≤ M) :
    ∃ y∈strip B P, ‖x-y‖≤M ∧ ∀ i∈S, derivs D h k i y=0 := by
  have := box_ultra (I:=BigKey k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.correct e u l
end R49
end
end

-- TorusRows
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable (x : BigKey k)
def minusSeven : BigKey k where
  face := setAt none false x.face
  pos v := x.pos v - (spike none v:ℤ)
  valid := by
    rintro (_|t)
    · exact Or.inl rfl
    right
    simpa only [set_else (show some t ≠ (none : Big k) by simp),spike_inner,
      reduceCtorEq,ite_false,Nat.cast_zero,sub_zero] using ascending x t
theorem pre_none : (minusSeven x).face none=false := set_self none false x.face
theorem pre_pos : (minusSeven x).pos none=x.pos none-7 := by
  simp [minusSeven,spike_none]
theorem post_pos : (ascend none x).pos none=x.pos none+7 := by
  simp [ascend,shove,spike_none]
theorem pre_post (e : x.face none=false) : minusSeven (ascend none x)=x := by
  apply Key.ext
  · simp only [minusSeven,ascend,raised,set_twice,set_no e]
  funext i
  simp only [minusSeven,ascend,shove,add_sub_cancel_right]
theorem post_pre (e : x.face none=true) : ascend none (minusSeven x)=x := by
  apply Key.ext
  · simp only [minusSeven,ascend,raised,set_twice,set_no e]
  funext i
  simp only [minusSeven,ascend,shove,sub_add_cancel]
theorem pre_cost : degree gain (minusSeven x) ≤ degree gain x + 1344 := by
  have b (s) : (minusSeven x).pos (some s)=x.pos (some s) := by
    simp [minusSeven,spike_inner]
  simp only [degree,level,Fintype.sum_option,gain,pre_pos,b]
  omega
theorem only_high {j : Term k} (e : j≠chief none) : amp j none ≤ 1 := by
  rcases j with a | (_| (⟨i,v⟩|_))
  · rw [free_none];decide
  · simp [amp,atom]
  · simp [amp,tie,atom,inside]
  exact (e rfl).elim
end R50
end
end

-- PreData
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (x : Box ℂ_[p] (BigKey k))
def preData (v : BigKey k) :=
  if v.face none then (amount D (none : Big k))⁻¹*
    ((machine k h).space D).get x (minusSeven v) else 0
theorem pre_bound (v : BigKey k) :
    ‖preData D h x v‖ ≤ ‖((machine k h).space D).val v‖ *
      (base D^192*(base D^1344*‖x‖)) := by
  have r := base_pos D
  rw [preData]
  split
  · rw [norm_mul,amount_norm D h]
    apply (mul_le_mul_of_nonneg_left (((machine k h).space D).size x (minusSeven v))
      (show 0 ≤ base D ^ 192 by positivity)).trans
    rw [Chart.norm_space,Chart.norm_space,mul_left_comm (base D^degree (machine k h).r v),
      ← mul_assoc (base D^degree (machine k h).r v),← pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_large D).le (pre_cost v)) (norm_nonneg _))
      (by positivity)
  rw [norm_zero]
  positivity
def takePre := ((machine k h).space D).build (preData D h x) (pre_bound D h x)
theorem pre_read (v : BigKey k) :
    ((machine k h).space D).get (takePre D h x) v=preData D h x v := by
  rw [takePre,Weight.build_get]
end R50
end
end

-- LowestTerm
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def BoundedAt (n : ℤ) (x : Box ℂ_[p] (BigKey k)) :=
  ∀ v, x v ≠ 0 → n ≤ v.pos none
theorem light {n : ℤ} {x : Box ℂ_[p] (BigKey k)} (g : BoundedAt n x)
    (f : Big k → Bool) (u : Big k → ℤ) (a : u none<n) :
    read (((machine k h).space D).get x) f u=0 := by
  by_contra t
  obtain ⟨w,y,_,b⟩ := read_witness _ _ t
  have := g w y
  rw [b] at this
  omega
theorem alone {n : ℤ} {x : Box ℂ_[p] (BigKey k)} (g : BoundedAt n x)
    (v : BigKey k) (e : v.pos none + 1 < n) (r : v.face none=false) :
    ((machine k h).space D).get (outerD D h k x) v =
      amount D (none : Big k)*((machine k h).space D).get x (ascend none v) := by
  classical
  rw [outerD,diff_get,r,ite_eq_right Bool.false_ne_true,direct,light D h g _ _ (by omega),
    mul_zero,zero_add,sum_eq_single (chief none)]
  · rw [leg]
    exact congrArg (_*·) (read_valid _ (ascend none v).valid)
  · intro j _ t
    have := only_high t
    rw [leg,light D h g _ _ (by rw [shove];omega),mul_zero]
  simp
end R50
end
end

-- TorusResidual
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (B : BandFace k) {n : ℤ} {x : Box ℂ_[p] (BigKey k)}
abbrev since (n t : ℤ) := n ≤ t
abbrev slab (p : ℕ) [Fact p.Prime] (B : BandFace k) (n : ℤ) :=
  strip (K:=ℂ_[p]) B (since n)
theorem bound_of (a : x∈slab p B n) : BoundedAt n x := fun v e => (a v e).2
theorem pre_mem (a : x∈slab p (below B none) n) :
    takePre D h x ∈ slab p B (n+7) := by
  intro v e
  have m := mt (row_zero ((machine k h).space D) _ _).mp e
  rw [pre_read,preData] at m
  split at m
  next b =>
    have y := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul m)
    have t := a _ y
    have l : n ≤ (minusSeven v).pos none := t.2
    rw [pre_pos] at l
    exact ⟨by simpa only [minusSeven,set_twice,set_no b] using t.1.2,by unfold since;omega⟩
  exact (m rfl).elim
theorem slab_output (a : x∈slab p B (n+7)) :
    outerD D h k x ∈ slab p (below B none) n := by
  have l := strip_diff D h none B (since (n+7)) x (fun _ _ e t => le_trans t e) a
  intro v e
  have r := l v e
  have t : n+7≤v.pos none+(spike none none:ℤ) := r.2
  rw [spike_none,ite_eq_left rfl] at t
  exact ⟨r.1,by unfold since;omega⟩
theorem residual (a : x∈slab p (below B none) n) :
    x-outerD D h k (takePre D h x) ∈ slab p (below B none) (n+1) := by
  have b := pre_mem D h B a
  have l := (slab p (below B none) n).sub_mem a (slab_output D h B b)
  intro v e
  have m := l v e
  refine ⟨m.1,?_⟩
  unfold since
  by_contra c
  have f := m.1.1
  have r := alone D h (bound_of B b) v (by omega) f
  have j : (ascend none v).face none = true := set_self none true v.face
  rw [pre_read,preData,ite_eq_left j,pre_post v f,mul_inv_cancel_left₀ (amount_nz _ _)] at r
  exact e (sub_eq_zero.mpr ((row_same _ _ _ _).mp r).symm)
end R50
end
end

-- TorusKernel
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {n : ℤ} {x : Box ℂ_[p] (BigKey k)}
theorem drops_more (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : BoundedAt (n+1) x := by
  intro v b
  by_contra r
  have t := alone D h g (minusSeven v) (by rw [pre_pos];omega) (pre_none v)
  rw [e,Weight.get_zero,post_pre _ (m v b)] at t
  exact b ((row_zero _ _ _).mp ((mul_eq_zero.mp t.symm).resolve_left (amount_nz D _)))
theorem toric_kernel (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : x=0 := by
  have r (j : ℕ) : BoundedAt (n+j) x := by
    induction j with
    | zero => simpa only [Nat.cast_zero,add_zero] using g
    | succ j y =>
      rw [Nat.cast_succ,← add_assoc]
      exact drops_more D h y m e
  apply box_ext
  intro v
  change x v=0
  by_contra b
  have t := r (v.pos none-n+1).toNat v b
  omega
theorem outer_keeps_bound (g : BoundedAt n x) (i : Blocks k) :
    BoundedAt (n-1) (derivs D h k i x) := by
  intro v b
  obtain ⟨_,w,c,_,r⟩ := diff_witness (machine k h) D (some i) x v b
  have l := g w c
  rcases r with r | ⟨j,y,r⟩
  · rw [r] at l
    omega
  rw [r,shove] at l
  have := b_width y
  omega
end R50
end
end

-- AllSlab
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (B : BandFace k) {n : ℤ} {x : Box ℂ_[p] (BigKey k)}
theorem weaken_slab {r : ℤ} (a : x∈slab p B n) (e : r ≤ n) : x∈slab p B r :=
  fun v b => ⟨(a v b).1,e.trans (a v b).2⟩
theorem solve_neg (m : ℕ) (a : x∈slab p (below B none) (-(m:ℤ))) :
    ∃ y∈slab p B (-(m:ℤ)+7), outerD D h k y=x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_add] at a ⊢
    obtain ⟨y,b,_,e⟩ := toric_solve D h B x a
    exact ⟨y,b,e⟩
  | succ m ih =>
    have r := residual D h B a
    rw [show -(↑(m+1):ℤ)+1= -(m:ℤ) by omega] at r
    obtain ⟨y,b,e⟩ := ih r
    exact ⟨y+takePre D h x,(slab p B _).add_mem (weaken_slab B b (by omega)) (pre_mem D h B a),
      by rw [map_add,e,sub_add_cancel]⟩
theorem all_slab (a : x∈slab p (below B none) n) :
    ∃ y∈slab p B (min n 0+7), outerD D h k y=x := by
  have t : -(↑(-n).toNat:ℤ)=min n 0 := by omega
  rw [← t]
  exact solve_neg D h B _ (weaken_slab _ a (by omega))
def Relative (x : Box ℂ_[p] (BigKey k)) := ∀ i, derivs D h k i x=0
theorem pre_relative (a : x∈slab p B n) (b : ∀ f, B f → f none=true)
    (r : Relative D h (outerD D h k x)) :
    Relative D h x := by
  intro i
  have t := outer_keeps_bound D h (bound_of B a) i
  apply toric_kernel D h t
  · intro v e
    obtain ⟨_,w,c,g,_⟩ := diff_witness (machine k h) D (some i) x v e
    have m := b _ (a w c).1
    rw [g,raised,set_else (show (none : Big k) ≠ some i from by simp)] at m
    exact m
  have g : Commute (outerD D h k) (derivs D h k i) :=
    diff_swap _ _ _ (affine_ready _ _) _
  rw [← mul_apply_eq_comp,g.eq,mul_apply_eq_comp]
  exact r i
end R50
end
end

-- SingleSpot
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
open R42 Module Module.End
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {T : E →L[K] E} {z : K}
variable [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K]
    [CompleteSpace E] [IsUltrametricDist E]
theorem focus (e : Approx T) (hz : z ≠ 0) :
    Nonempty (Spot T z) ∧ ∀ x∈Root T z, ∃ y, T y=x := by
  have v := norm_pos_iff.mpr hz
  obtain ⟨R,hr,⟨G⟩⟩ := e.green (show 0 < 1/‖z‖ by positivity)
  have := G.finite e
  have w := (div_lt_iff₀' v).mp hr
  obtain ⟨P,m,f,c⟩ := finite_spot G.part z
  have t : Continuous G.proj := G.P.continuous.subtype_mk (fun x => ⟨x,rfl⟩)
  let Q : E →L[K] E := ⟨G.fast.subtype.comp (P.comp G.proj),
    continuous_subtype_val.comp (P.continuous_of_finiteDimensional.comp t)⟩
  refine ⟨⟨Q,fun x => (G.member _ z).mp (m _),?_,?_⟩,?_⟩
  · intro x a
    have y : G.P x=x := G.in_fast.mp (G.contain w a)
    have u : (G.proj x).val = x := y
    have b : G.proj x∈G.part.maxGenEigenspace z := (G.member _ _).mpr (u.symm ▸ a)
    exact (congrArg Subtype.val (f _ b)).trans u
  · intro A a
    apply ContinuousLinearMap.ext
    intro x
    have r : G.proj (A x)=G.along a (G.proj x) := Subtype.ext (G.goes a x)
    change (P (G.proj (A x))).val=A (P (G.proj x)).val
    rw [r]
    exact congrArg Subtype.val (LinearMap.congr_fun (c _ (G.along_comm a)).eq _)
  intro x a
  refine ⟨-G.U (-1) x,?_⟩
  rw [map_neg,← G.back,G.in_fast.mp (G.contain w a)]
variable (R : Spot T z)
omit [IsAlgClosed K] [CompleteSpace K] [IsUltrametricDist K] [CompleteSpace E]
    [IsUltrametricDist E] in
theorem Spot.follows (R : Spot T z) {A : E →L[K] E} (a : Commute A T) (x : E) :
    R.P (A x) = A (R.P x) := DFunLike.congr_fun (R.comm _ a).eq _
end R50
end
end

-- SpotRange
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
open R42 Module Module.End
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {T : E →L[K] E} {z : K}
theorem spot_preserves (R : Spot T z) {A : E →L[K] E} (a : Commute A T)
    {x : E} (h : x∈Root T z) : A x∈Root T z := by
  have b := R.into (A x)
  rwa [R.follows a,R.fix _ h] at b
theorem spot_range (R : Spot T z) [CompleteSpace K] [FiniteDimensional K (Root T z)]
    {x : E} (h : x∈Root T z) {A : E →L[K] E} (a : Commute A T)
    (U : Submodule K E) (m : ∀ v∈U, R.P v∈U)
    (e : ∀ ε : ℝ, 0<ε → ∃ v ∈ U, ‖x-A v‖<ε) :
    ∃ v∈U, v∈Root T z ∧ A v=x := by
  let L := (U ⊓ Root T z).map A.toLinearMap
  have b : L ≤ Root T z := by
    rintro _ ⟨v,t,rfl⟩
    exact spot_preserves R a t.2
  have d := FiniteDimensional.of_injective (Submodule.inclusion b)
    (Submodule.inclusion_injective b)
  have l : x∈L := by
    apply (L.isClosed_of_finiteDimensional).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε g
    obtain ⟨v,t,w⟩ := e (ε/(‖R.P‖+1)) (by positivity)
    refine ⟨R.P (A v),⟨R.P v,⟨m _ t,R.into _⟩,(R.follows a _).symm⟩,?_⟩
    rw [dist_eq_norm,← show R.P (x-A v)=x-R.P (A v) by rw [map_sub,R.fix _ h]]
    exact ((R.P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans_lt
      ((lt_div_iff₀' (by positivity)).mp w)
  obtain ⟨v,t,w⟩ := l
  exact ⟨v,t.1,t.2,w⟩
end R50
end
end

-- Trim
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {I K : Type} [NontriviallyNormedField K] {T : Op K I}
open Classical in
theorem trim (h : Tail T) (x : Box K I) {ε : ℝ} (e : 0<ε) :
    ∃ s : Finset I, ∃ y : Box K I, (∀ i, y i=if i∈s then T x i else 0) ∧
      ‖T x-y‖ < ε := by
  classical
  obtain ⟨s,l⟩ := h (ε/(‖x‖+1)) (by positivity)
  refine ⟨s,truncate T s x,trunc_apply _ _ _,?_⟩
  have a := ((T-truncate T s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (trunc_le (by positivity) l) (norm_nonneg _))
  apply a.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_add,mul_one]
  exact lt_add_of_pos_right _ e
variable (B : BandFace k) (x : Box ℂ_[p] (BigKey k))
theorem trim_slab (e : ∀ v, (machine k h).frob D x v≠0 → B v.face)
    {ε : ℝ} (t : 0<ε) :
    ∃ n : ℤ, ∃ y∈slab p B n, ‖(machine k h).frob D x-y‖ < ε := by
  classical
  obtain ⟨s,y,b,l⟩ := trim ((machine k h).tight D).outer x t
  refine ⟨-↑(s.sup depth),y,?_,l⟩
  intro v j
  rw [b] at j
  split at j
  next u =>
    have d : depth v ≤ s.sup depth := le_sup u
    refine ⟨e v j,?_⟩
    rw [depth] at d
    unfold since
    omega
  exact (j rfl).elim
end R50
end
end

-- NearRelative
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem fee (k : ℕ) : ∃ C : ℝ, 1≤C ∧ ∀ i, ‖derivs D h k i‖ ≤ C := by
  classical
  let g := fun i => ‖derivs D h k i‖
  refine ⟨1+∑ i,g i,le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _),?_⟩
  exact fun i => (single_le_sum (f:=g) (fun j _ => norm_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
variable {x : Box ℂ_[p] (BigKey k)} (B : BandFace k)
theorem approximate_rel (e : ∃ w, (machine k h).frob D w=x)
    (a : ∀ v, x v≠0 → B v.face) (r : Relative D h x) {ε : ℝ} (t : 0<ε) :
    ∃ n, ∃ y∈slab p B n, Relative D h y ∧ ‖x-y‖<ε := by
  obtain ⟨C,b,u⟩ := fee D h k
  have c := zero_lt_one.trans_le b
  obtain ⟨w,g⟩ := e
  obtain ⟨n,y,m,l⟩ := trim_slab D h B w (by rw [g];exact a)
    (show 0<ε/2/C by positivity)
  rw [g] at l
  have j := (lt_div_iff₀' c).mp l
  have q (i) : ‖derivs D h k i y‖ ≤ ε/2 := by
    have v := (((derivs D h k i).le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right (u i) (norm_nonneg _))).trans j.le
    rwa [map_sub,r i,zero_sub,norm_neg] at v
  obtain ⟨v,z,f,d⟩ := affine_correct D h B (since n) univ
    (fun _ _ e t => le_trans t e) m (show 0≤ε/2 by positivity) (fun i _ => q i)
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey k)
  have yx := (le_mul_of_one_le_left (norm_nonneg _) b).trans j.le
  have o := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le yx f)
  rw [sub_add_sub_cancel] at o
  exact ⟨n,v,z,fun i => d i (mem_univ _),o.trans_lt (half_lt_self t)⟩
end R50
end
end

-- Supported
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {K I V : Type} [NontriviallyNormedField K]
    {E : Region V} {T : Op K (Key E)} {z : K}
def Marked (B : (V → Bool) → Prop) (x : Box K (Key E)) :=
  ∀ v, x v≠0 → B v.face
def Stay (S : Set I) (A : I → Op K (Key E)) (B : (V → Bool) → Prop) :
    Submodule K (Box K (Key E)) :=
  wall K (Key E) (fun v => B v.face) ⊓ ⨅ i∈S, LinearMap.ker (A i).toLinearMap
theorem stay_iff (S : Set I) (A : I → Op K (Key E)) (B : (V → Bool) → Prop)
    (x : Box K (Key E)) :
    x∈Stay S A B ↔ Marked B x ∧ ∀ i∈S, A i x=0 := by
  simp only [Stay,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,wall_iff,Marked]
  rfl
theorem marked_iff (B : (V → Bool) → Prop) (x : Box K (Key E)) :
    Marked B x ↔ sectionOp K E B x=x := by
  constructor
  · intro m
    apply box_ext
    intro i
    rw [section_get]
    split
    · rfl
    next b => exact (not_ne_iff.mp (mt (m i) b)).symm
  intro e i r
  by_contra c
  have t := section_get B x i
  rw [e,ite_eq_right c] at t
  exact r t
theorem stay_proj (R : Spot T z) {S : Set I} {A : I → Op K (Key E)}
    {B : (V → Bool) → Prop}
    (a : Commute (sectionOp K E B) T) (e : ∀ i∈S, Commute (A i) T)
    (x : Box K (Key E)) (t : x∈Stay S A B) : R.P x∈Stay S A B := by
  rw [stay_iff,marked_iff] at t ⊢
  exact ⟨by rw [← R.follows a,t.1],fun i b => by rw [← R.follows (e i b),t.2 i b,map_zero]⟩
end R50
end
end

-- TorusOnto
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (B : BandFace k) {x : Box ℂ_[p] (BigKey k)}
theorem dense_rel (b : ∀ f, B f → f none=true)
    (e : ∃ w, (machine k h).frob D w=x)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∀ ε : ℝ, 0<ε → ∃ y∈Stay Set.univ (derivs D h k) B, ‖x-outerD D h k y‖<ε := by
  intro ε t
  obtain ⟨n,v,g,c,l⟩ := approximate_rel D h _ e a r t
  obtain ⟨y,u,m⟩ := all_slab D h B g
  have j := pre_relative D h B u b (by rw [m];exact c)
  exact ⟨y,(stay_iff _ _ _ _).mpr
    ⟨fun i e => (u i e).1,fun i _ => j i⟩,by rw [m];exact l⟩
abbrev bigRoots (k : ℕ) (z : ℂ_[p]) := Root ((machine k h).frob D) z
theorem toric_onto (b : ∀ f, B f → f none=true)
    {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ Relative D h y ∧ outerD D h k y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey k)
  have := R45.eig_finite (machine k h) D hz
  obtain ⟨⟨R⟩,e⟩ := focus ((machine k h).approx D) hz
  have l := dense_rel D h B b (e x g) a r
  obtain ⟨y,u,m,t⟩ := spot_range R g (wide_link h D k none) _
    (stay_proj R (section_frob (machine k h) D B)
      (S:=Set.univ) (A:=derivs D h k) (fun i _ => wide_link h D k (some i))) l
  rw [stay_iff] at u
  exact ⟨y,m,u.1,fun i => u.2 i (Set.mem_univ _),t⟩
end R50
end
end

-- RelativeOnto
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (B : BandFace k) {x : Box ℂ_[p] (BigKey k)}
    {S : Finset (Blocks k)} {t : Blocks k}
theorem affine_pre (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧ derivs D h k t y=x := by
  classical
  let v (i : Blocks k) := if i=t then x else 0
  have m (i) (hi : i∈S) : v i=0 := ite_eq_right (show i≠t from fun j => d (j ▸ hi))
  have w : v t=x := ite_eq_left rfl
  have u : Fits (derivs D h k) (insert t S) (outputs (p:=p) B (fun _ => True)) v := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with b | b
      · subst i
        rw [w]
        exact fun j hj => ⟨a j hj,trivial⟩
      rw [m i b]
      exact Submodule.zero_mem _
    intro i hi j hj
    rcases mem_insert.mp hi with c'|b <;> rcases mem_insert.mp hj with c|c
    · rw [c,c']
    · subst i
      rw [w,e _ c,m _ c,map_zero]
    · subst j
      rw [w,e _ b,m _ b,map_zero]
    rw [m _ b,m _ c,map_zero,map_zero]
  have z : Minor (insert t S) v ‖x‖ := by
    intro i _
    simp only [v]
    split
    · exact le_rfl
    simp
  obtain ⟨y,r,_,g⟩ := affine_solve D h B (fun _ => True) _ (fun _ _ _ _ => trivial)
    u (norm_nonneg x) z
  exact ⟨y,fun i b => (r i b).1,fun i b => (g i (mem_insert_of_mem b)).trans (m _ b),
    (g t (mem_insert_self _ _)).trans w⟩
end R50
end
end

-- BothOnto
section
noncomputable section
namespace R50
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (B : BandFace k) {x : Box ℂ_[p] (BigKey k)}
    {S : Finset (Blocks k)} {t : Blocks k}
theorem relative_onto {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧
      derivs D h k t y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey k)
  obtain ⟨R⟩ := (focus ((machine k h).approx D) hz).1
  obtain ⟨v,b,c,r⟩ := affine_pre D h B d a e
  have l : v∈Stay (S : Set (Blocks k)) (derivs D h k) B := (stay_iff _ _ _ _).mpr ⟨b,c⟩
  have u := stay_proj R (section_frob (machine k h) D B)
      (A:=derivs D h k) (fun i _ => wide_link h D k (some i)) v l
  rw [stay_iff] at u
  exact ⟨_,R.into v,u.1,u.2,by
    exact (R.follows (A:=derivs D h k t) (wide_link h D k (some t)) v).symm.trans
      ((congrArg R.P r).trans (R.fix _ g))⟩
end R50
end
end

-- MarkStep
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
def allOn {V : Type} (S : Set V) (f : V → Bool) := ∀ j∈S, f j=true
def lowOn {V : Type} (S : Set V) (i : V) (f : V → Bool) := allOn S f ∧ f i=false
def highOn {V : Type} (S : Set V) (i : V) (f : V → Bool) := allOn S f ∧ f i=true
omit [Fintype V] [DecidableEq V] in
theorem high_insert (f : V → Bool) : highOn S i f ↔ allOn (insert i S) f := by
  simp only [highOn,allOn,Set.forall_mem_insert]
  exact and_comm
omit [Fintype V] in
theorem low_add (e : i∉S) (f : V → Bool) :
    lowOn S i f ↔ f i=false ∧ highOn S i (setAt i true f) := by
  have b : allOn S (setAt i true f) ↔ allOn S f := by
    unfold allOn
    exact forall_congr' fun j => forall_congr' fun a => by
      rw [set_else (show j≠i from fun t => e (t ▸ a))]
  rw [lowOn,highOn,b,set_self]
  tauto
abbrev Faces (V : Type) := (V → Bool) → Prop
abbrev carrier (F : Faces V) : Submodule ℂ_[p] (Box ℂ_[p] (Key E)) :=
  Root (C.frob D) z ⊓ Stay S (R47.diff C D) F
theorem carried (F : Faces V) :
    x∈carrier C D z S F ↔ x∈Root (C.frob D) z ∧ Marked F x ∧ ∀ i∈S, R47.diff C D i x=0 := by
  rw [carrier,Submodule.mem_inf,stay_iff]
theorem finite_carrier (hz : z≠0) (F : Faces V) : FiniteDimensional ℂ_[p] (carrier C D z S F) := by
  have := eig_finite C D hz
  have b : carrier C D z S F ≤ Root (C.frob D) z := inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion b) (Submodule.inclusion_injective b)
omit [DecidableEq V] in
theorem carried_by {A : Op ℂ_[p] (Key E)} (a : Commute A (C.frob D))
    (e : x∈Root (C.frob D) z) : A x∈Root (C.frob D) z :=
  mapsTo_maxGenEigenspace_of_comm (R42.Green.lift_comm a).symm z e
end R51
end
end

-- StepDiff
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
def Onto (C : Chart p E ν) (D : Scale p) (z : ℂ_[p]) (S : Set V) (i : V) :=
  ∀ y∈carrier C D z S (lowOn S i), ∃ x∈carrier C D z S (highOn S i), R47.diff C D i x = y
theorem higher_iff :
    x∈carrier C D z (insert i S) (allOn (insert i S)) ↔
      x∈carrier C D z S (highOn S i) ∧ R47.diff C D i x=0 := by
  simp only [carried,Marked,← high_insert i S,Set.forall_mem_insert]
  tauto
theorem d_short (b : Ready E ν) (e : i∉S) (m : Onto C D z S i) :
    Short (carrier C D z S (highOn S i)) (carrier C D z S (lowOn S i))
      (carrier C D z (insert i S) (allOn (insert i S))) (R47.diff C D i).toLinearMap := by
  refine ⟨?_,m,fun x => higher_iff _ _ _ _ _⟩
  intro x a
  rw [carried] at a ⊢
  refine ⟨carried_by C D z (diff_link C D i b) a.1,?_,?_⟩
  · intro v t
    obtain ⟨r,w,l,h,_⟩ := diff_witness C D i x v t
    have g := a.2.1 w l
    rw [h] at g
    exact (low_add _ _ e _).mpr ⟨r,g⟩
  intro j t
  change R47.diff C D j (R47.diff C D i x)=0
  rw [← mul_apply_eq_comp,(diff_swap _ _ _ b i).eq,mul_apply_eq_comp,a.2.2 j t,map_zero]
end R51
end
end

-- ColorLink
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable {A : Op ℂ_[p] (Key E)}
    {r : (V → Bool) → ℂ_[p]} (a : Pull A (Equiv.refl _) (fun v => r v.face))
    (x : Box ℂ_[p] (Key E))
include a in
omit [DecidableEq V] in
theorem read_pull (f : V → Bool) (u : V → ℤ) :
    read ((C.space D).get (A x)) f u = r f * read ((C.space D).get x) f u := by
  unfold R47.read
  split
  · exact a.read (C.space D) (fun _ => rfl) _ _
  rw [mul_zero]
include a in
theorem diff_pull (v : Key E) :
    (C.space D).get (R47.diff C D i (A x)) v =
      r (raised i v)*(C.space D).get (R47.diff C D i x) v := by
  rw [diff_get,diff_get]
  split
  · rw [mul_zero]
  rw [direct,direct,mul_add,Finset.mul_sum]
  congr 1
  · rw [read_pull _ _ a,mul_left_comm]
  apply sum_congr rfl
  intro j _
  rw [leg,leg,read_pull _ _ a,mul_left_comm]
include a in
theorem diff_killed (e : R47.diff C D i x=0) : R47.diff C D i (A x)=0 := by
  apply (C.space D).ext
  intro v
  rw [diff_pull _ _ _ a,e,Weight.get_zero,mul_zero]
end R51
end
end
