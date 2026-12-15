import Mathlib
import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination
import Conjectures.CaccettaHaggkvist.VertexTransitiveElimination
import Conjectures.CaccettaHaggkvist.HighOutConnectivityElimination
import Conjectures.CaccettaHaggkvist.OutdegreeFourElimination
import Conjectures.CaccettaHaggkvist.HompeOddSinkTower
import Conjectures.CaccettaHaggkvist.IndependenceTwoElimination
import Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold
import Conjectures.CaccettaHaggkvist.ChvatalSzemerediGlobalGirth

/- The bounded independence argument below reuses our proof for
HompeIndependenceElimination. We only need the form stated in
TopHompe.finish here. -/

namespace MidHompe
open OddTower Finset
open scoped Classical

variable {V : Type} [Fintype V] {A : V → V → Prop} {a d : ℕ} {v : V}

/- The first leaf sees only vertices of distance one from v. In particular
it is independent of the entire out-neighborhood, where we can now take
a sink. -/
lemma nextSink (h : Setup A a d v) :
    ∃ x ∈ out A v, ∀ y ∈ out A v, ¬ A x y := by
  have big := h.big
  obtain ⟨u,leaf,aim,_⟩ := OddTower.unique (k:=0) h (by omega)
  obtain ⟨w,aw⟩ := edgeOut h u
  have back := (edge aw).join (memS.mp (aim (memO.mpr aw))).2.1
  have quiet : Quiet A {u} (out A v) := by
    refine ⟨single A u, ?_⟩
    intro z hz y hy
    obtain rfl := mem_singleton.mp hz
    have vy := memO.mp hy
    refine ⟨fun e => (memR.mp leaf.1).2.1 (e.symm ▸ vy),?_,?_⟩
    · intro zy
      exact h.no _ _ (by decide) (by omega) ((edge vy).join (memS.mp (aim (memO.mpr zy))).2.1)
    · intro yz
      exact h.no _ _ (by decide) (by omega) (((edge vy).join (edge yz)).join back)
  obtain ⟨x,hx⟩ := edgeOut h v
  obtain ⟨y,hy,_,_,_,stop⟩ := reach h.bound h.no quiet (by simp) (memO.mpr hx)
  exact ⟨y,hy,stop⟩

noncomputable def hit (A : V → V → Prop) (a : ℕ) (v : V) :=
  (rest A (2*a-3) v).filter (fun z => ∃ x ∈ out A v, A x z)

lemma many (h : Setup A a d v) : d ≤ (hit A a v).card := by
  obtain ⟨x,hx,stop⟩ := nextSink h
  have vx := memO.mp hx
  have big := h.big
  apply (h.deg x).trans
  apply card_le_card
  intro y hy
  have xy := memO.mp hy
  refine mem_filter.mpr ⟨memR.mpr ⟨?_,fun vy => stop _ (memO.mpr vy) xy,?_⟩,x,hx,xy⟩
  · intro e
    subst y
    exact h.no _ _ (by decide) (by omega) ((edge vx).join (edge xy))
  · intro m mp ml w
    exact h.no _ _ (by omega) (by omega) (((edge vx).join (edge xy)).join w)

lemma lastClique (h : Setup A a d v) :
    ∀ x ∈ rest A (2*a-3) v, ∀ y ∈ rest A (2*a-3) v, x ≠ y → A x y ∨ A y x := by
  have big := h.big
  obtain ⟨T,quiet,size⟩ := seedFor (k:=a-2) h (by omega)
  rw [show 2*(a-2)+1 = 2*a-3 by omega] at quiet
  intro x hx y hy ne
  by_contra! bad
  have sub : ({x,y} : Finset V) ⊆ rest A (2*a-3) v := by
    intro z hz
    rcases mem_insert.mp hz with h1|h2
    · exact h1.symm ▸ hx
    · exact (mem_singleton.mp h2).symm ▸ hy
  have ind : Ind A {x,y} := by
    intro u hu w hw uw
    simp only [mem_insert,mem_singleton] at hu hw
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> tauto
  obtain ⟨p,q⟩ := quiet.fuse sub ind
  have sz := h.bound _ p
  rw [q,card_pair ne] at sz
  omega

lemma total (h : Setup A a d v) :
    (2*a-2)*d+1+(rest A (2*a-3) v).card ≤ Fintype.card V := by
  have big := h.big
  have b := volume (k:=a-2) h (by omega)
  rw [show 2*(a-2)+2 = 2*a-2 by omega, show 2*(a-2)+1 = 2*a-3 by omega] at b
  have eq := card_sdiff_add_card_eq_card (subset_univ (rest A (2*a-3) v))
  rw [card_univ] at eq
  exact (Nat.add_le_add_right b _).trans_eq eq

end MidHompe

namespace LastHompe
open OddTower Finset
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {a d : ℕ} {v : V}

lemma gap (h : Setup A a d v) (ev : ∀ x m, 0 < m → m ≤ 2*a → ¬ Walk A m x x)
    (hit : Finset V) (sub : hit ⊆ rest A (2*a-3) v)
    (cl : ∀ x ∈ hit, ∀ y ∈ hit, x ≠ y → A x y ∨ A y x)
    (iffhit : ∀ z ∈ rest A (2*a-3) v, z ∈ hit ↔ ∃ x ∈ out A v, A x z)
    (non : hit.Nonempty) : d + hit.card ≤ (rest A (2*a-3) v).card := by
  have ha := h.big
  obtain ⟨z,hz,least⟩ := hit.exists_min_image (fun w => (hit.filter (A w)).card) non
  have stop : ∀ w ∈ hit, ¬ A z w := by
    intro w hw zw
    have dec : hit.filter (A w) ⊂ hit.filter (A z) := by
      constructor
      · intro t ht
        obtain ⟨ht,wt⟩ := mem_filter.mp ht
        have ne : z ≠ t := by
          rintro rfl
          exact ev z 2 (by decide) (by omega) ((edge zw).join (edge wt))
        exact mem_filter.mpr ⟨ht,(cl z hz t ht ne).resolve_right (fun tz =>
          ev z 3 (by decide) (by omega) (((edge zw).join (edge wt)).join (edge tz)))⟩
      · intro bad
        exact h.nl w (mem_filter.mp (bad (mem_filter.mpr ⟨hw,zw⟩))).2
    exact (not_lt_of_ge (least w hw)) (card_lt_card dec)
  obtain ⟨x,hx,xz⟩ := (iffhit z (sub hz)).mp hz
  have inside : out A z ⊆ rest A (2*a-3) v := by
    intro y hy
    have zy := memO.mp hy
    have nv : ¬ A v y := by
      intro vy
      obtain ⟨w,hw,yw⟩ := bridge (i := 2*a-3) h (by omega) vy
      have wh := (iffhit w hw).mpr ⟨y,memO.mpr vy,yw⟩
      by_cases e : z = w
      · subst w
        exact ev z 2 (by decide) (by omega) ((edge zy).join (edge yw))
      have wz := (cl z hz w wh e).resolve_left (stop w wh)
      exact ev z 3 (by decide) (by omega) (((edge zy).join (edge yw)).join (edge wz))
    by_contra bad
    have path := (memS.mp (approach (sub hz) zy (by omega) bad nv)).2.1
    exact ev v (3+(2*a-3)) (by omega) (by omega)
      ((((edge (memO.mp hx)).join (edge xz)).join (edge zy)).join path)
  have hd : Disjoint (out A z) hit :=
    disjoint_left.mpr fun _ hy ht => stop _ ht (memO.mp hy)
  have hc := card_le_card (union_subset inside sub)
  rw [card_union_of_disjoint hd] at hc
  exact (Nat.add_le_add_right (h.deg z) _).trans hc

end LastHompe

namespace MidHompe
open OddTower Finset
open scoped Classical

variable {V : Type} [Fintype V] {A : V → V → Prop} {a d : ℕ} {v : V}

lemma critical (h : Setup A a d v) :
    (Fintype.card V ≤ (2*a-1)*d → False) ∧
    ((∀ x m, 0 < m → m ≤ 2*a → ¬ Walk A m x x) → Fintype.card V ≤ (2*a)*d → False) := by
  have H := total h
  have big := h.big
  have pos := h.pos
  have sub : hit A a v ⊆ rest A (2*a-3) v := filter_subset _ _
  have hc := many h
  constructor
  · have M := card_le_card sub
    rw [show 2*a-1 = 2*a-2+1 by omega, Nat.add_mul, one_mul]
    omega
  intro ev
  have hh := LastHompe.gap h ev (hit A a v) sub
    (fun x hx y hy => lastClique h x (sub hx) y (sub hy))
    (fun z hz => ⟨fun k => (mem_filter.mp k).2,fun k => mem_filter.mpr ⟨hz,k⟩⟩)
    (card_pos.mp (pos.trans_le hc))
  have eq : 2*a*d = (2*a-2)*d + 2*d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega
end MidHompe

namespace TopHompe
open OddTower Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop} {a r : ℕ}

lemma finish
    (crit : ∀ {b d : ℕ} {v : V}, Setup A b d v →
      (Fintype.card V ≤ (2*b-1)*d → False) ∧
      ((∀ x m, 0 < m → m ≤ 2*b → ¬ Walk A m x x) → Fintype.card V ≤ (2*b)*d → False))
    (hr : 0 < r) (free : ∀ x, ¬ A x x) (deg : ∀ x, r ≤ (out A x).card)
    (ind : IndepLe A a) (lo : 2*a ≤ (Fintype.card V+r-1)/r + 1) :
    ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V+r-1)/r ∧ Cycle A m := by
  by_cases big : 3 ≤ a
  · by_contra absent
    let k := (Fintype.card V+r-1)/r
    have nw : ∀ x m, 0 < m → m ≤ k → ¬ Walk A m x x :=
      OddTower.none free (fun m hm mk cyc => absent ⟨m,hm,mk,cyc⟩)
    obtain ⟨v,_,hv⟩ := univ.exists_min_image (fun x => (out A x).card) univ_nonempty
    let d := (out A v).card
    have rd : r ≤ d := deg v
    have h : Setup A a d v :=
      ⟨hr.trans_le rd, big, free, fun x => hv x (mem_univ x), rfl, ind,
       fun x m pm hm => nw x m pm (by omega)⟩
    have num : Fintype.card V ≤ k*d := by
      have up : Fintype.card V+r-1 < (k+1)*r :=
        (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self k)
      rw [Nat.add_mul, one_mul] at up
      exact le_trans (by omega : Fintype.card V ≤ k*r) (Nat.mul_le_mul_left k rd)
    by_cases low : k ≤ 2*a-1
    · exact (crit h).1 (num.trans (Nat.mul_le_mul_right d low))
    by_cases mid : k ≤ 2*a
    · exact (crit h).2 (fun x m pm hm => nw x m pm (by omega))
        (num.trans (Nat.mul_le_mul_right d mid))
    have ac := OddTower.acyclic ind (fun x m pm hm => nw x m pm (by omega))
    obtain ⟨_,w,_,stop⟩ := OddTower.sink ac v
    obtain ⟨u,wu⟩ := edgeOut h w
    exact stop u wu
  · apply Conjectures.CaccettaHaggkvist.IndependenceTwoElimination V A r ⟨hr,free,deg⟩
    intro x y z xy yz xz
    by_contra! no
    obtain ⟨nxy,nyx,nyz,nzy,nxz,nzx⟩ := no
    have small := ind {x,y,z} (by
      intro u hu w hw ne
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | assumption | exact free _)
    simp [xy,yz,xz] at small
    omega

end TopHompe

/- We work directly on a sink component as in ExactBranchFrontierEndpoint.
The two published versions of Shen's layers share declaration names, so
all short-walk arguments here use the version in the seven-window proof. -/

namespace ReduceDegree
open Conjectures.CaccettaHaggkvist Finset OddTower
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop} {r : ℕ}

lemma large (hr : 0 < r) (nl : ∀ x, ¬ A x x) (dg : ∀ x, r ≤ (out A x).card)
    (sz : 2*r*r+1 ≤ Fintype.card V+3*r) :
    ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V+r-1)/r ∧ Cycle A m := by
  obtain ⟨l,u⟩ := Shen.quotient hr sz
  have sh := Shen.shortWalk univ (out A) univ_nonempty
    (fun _ _ => subset_univ _) (fun x _ => dg x) hr l (by rwa [card_univ])
  obtain ⟨m,lo,hi,f,inj,ef⟩ := Shen.shorten (out A) sh (fun x e => nl x (memO.mp e))
  exact ⟨m,lo,hi,f,inj,fun i => memO.mp (ef i)⟩

def Conn (B : V → V → Prop) := ∀ x y, x = y ∨ ∃ m, 0 < m ∧ Walk B m x y

lemma reduce (hr : 0 < r) (nl : ∀ x, ¬ A x x) (dg : ∀ x, r ≤ (out A x).card)
    (solve : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      (∀ x, ¬ B x x) → (∀ x, r ≤ (out B x).card) → Conn B →
      ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card W+r-1)/r ∧ Cycle B m) :
    ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V+r-1)/r ∧ Cycle A m := by
  obtain ⟨S,hs,succ,conn⟩ := (SinkSccAndBaseCases V A r ⟨hr,nl,dg⟩).1
  let inst : Nonempty ↥S := hs.to_subtype
  let B := fun u v : ↥S => A u.val v.val
  have toB (x : ↥S) : r ≤ (out B x).card := by
    suffices s : out A x.val ⊆ (out B x).image Subtype.val from
      (dg _).trans ((card_le_card s).trans card_image_le)
    intro y hy
    exact mem_image.mpr ⟨⟨y,succ x x.property y (memO.mp hy)⟩,memO.mpr (show A x.val y from memO.mp hy),rfl⟩
  have inside : Conn B := by
    intro x y
    rcases conn x x.property y y.property with e|⟨m,hp,f,s,t,E⟩
    · exact Or.inl (Subtype.ext e)
    have mem : ∀ j, j ≤ m → f j ∈ S := by
      intro j hj
      induction j with
      | zero => exact s.symm ▸ x.property
      | succ j ih => exact succ _ (ih (by omega)) _ (E j hj)
    let path := fun j => (⟨f (min j m),mem _ (min_le_right _ _)⟩ : ↥S)
    refine Or.inr ⟨m,hp,path,Subtype.ext (by simpa [path] using s),Subtype.ext (by simpa [path] using t),?_⟩
    intro j hj
    change A (f (min j m)) (f (min (j+1) m))
    rw [min_eq_left hj.le,min_eq_left hj]
    exact E j hj
  obtain ⟨m,lo,hi,f,inj,cy⟩ := solve ↥S B (fun _ => nl _) toB inside
  have c : Fintype.card ↥S ≤ Fintype.card V :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  exact ⟨m,lo,hi.trans (Nat.div_le_div_right (by omega)),Subtype.val ∘ f,
    Subtype.val_injective.comp inj,cy⟩
end ReduceDegree

section
open scoped Classical
open Finset Shen

/- Adapted from the two-ball count of TripleRows in the community proof
   Conjectures.CaccettaHaggkvist.OutdegreeThreeElimination. We use the
   seven-window version of Shen's layer lemmas and its small-set sink. -/
lemma ThreeCase (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop)
    (nl : ∀ i, ¬ A i i) (deg : ∀ i, 3 ≤ (Finset.univ.filter (A i)).card)
    (lo : 6 < Fintype.card V) (hi : Fintype.card V ≤ 9) :
    ∃ m, 2 ≤ m ∧ m ≤ 3 ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  let R := fun x => univ.filter (A x)
  have od : ∀ v, 3 ≤ (R v).card := deg
  have free : ∀ x, x ∉ R x := fun x t => nl x (mem_filter.mp t).2
  have ret : ∃ d, 0 < d ∧ d ≤ 3 ∧ ∃ x, Walk R d x x := by
    by_contra no
    have h : Nice univ R 3 :=
      ⟨univ_nonempty, fun v _ => card_pos.mp ((show 0 < 3 by decide).trans_le (od v)),
       fun _ _ => subset_univ _, fun x _ d hd dl w => no ⟨d,hd,dl,x,w⟩⟩
    have two (x : V) : 7 ≤ (ball univ R x 2).card := by
      obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (od x)
      obtain ⟨y,hy,_,sink⟩ := Shen.Three.small h (subset_univ T)
        (card_pos.mp (by omega)) (by omega)
      have dis : Disjoint (R y) T := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (sink ct.le))
      have sep : x ∉ R y ∪ T := by
        intro t
        rcases mem_union.mp t with t|t
        · exact no ⟨2,by decide,by decide,x,(edge (sub hy)).join (edge t)⟩
        exact free x (sub t)
      have sub2 : insert x (R y ∪ T) ⊆ ball univ R x 2 := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ballX R (mem_univ _) _
        rcases mem_union.mp hz with hz|hz
        · exact mem_filter.mpr ⟨mem_univ _,2,le_rfl,(edge (sub hy)).join (edge hz)⟩
        exact mem_filter.mpr ⟨mem_univ _,1,by decide,edge (sub hz)⟩
      have n := card_le_card sub2
      rw [card_insert_of_notMem sep,card_union_of_disjoint dis,ct] at n
      have := od y
      omega
    have low := sum_le_sum (s := univ) (fun x hx =>
      Nat.add_le_add (two x) (show 4 ≤ (ball univ R x 1).card by
        obtain ⟨h0,h1⟩ := headBall h hx (by decide)
        rw [numShell _ _ x 0,h1,h0]
        have := od x
        omega))
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums univ R 1] at low
    have up := sum_le_sum (s := univ) (fun x hx => cross (p:=2) (q:=1) h hx le_rfl)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
    have cnt := low.trans up
    rw [card_univ] at cnt
    have := Nat.le_of_mul_le_mul_left cnt (by omega)
    omega
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R ret free
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩

end

open Conjectures.CaccettaHaggkvist OddTower ReduceDegree Finset
open scoped Classical


theorem Conjectures.CaccettaHaggkvist.SmallOutdegreeFrontierEndpoint : (by
  classical
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Frontier : Rel → Finset V → Finset V := fun A X =>
        Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let StrongConn : Rel → Prop := fun A => ∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v
      let Oriented : Rel → Prop := fun A => ∀ u v : V, A u v → ¬ A v u
      let VertexTrans : Rel → Prop := fun A =>
        ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      ∀ A r, Prem A r → 5 ≤ r → StrongConn A → Oriented A → ¬ VertexTrans A →
        (∃ S : Finset V, IndepSet A S ∧ (Fintype.card V + r - 1) / r + 2 ≤ 2 * S.card) →
        (∃ X : Finset V, X.Nonempty ∧ X ∪ Frontier A X ≠ Finset.univ ∧ (Frontier A X).card < r) →
        2 * r < Fintype.card V → Fintype.card V + 3 * r ≤ 2 * r * r →
        (3 * r < Fintype.card V → Fintype.card V ≤ 4 * r → 100000 * r < 28866 * Fintype.card V) →
        (∃ m, 2 ≤ m ∧ m ≤ 2 * Fintype.card V / r ∧ Cycle A m) →
        Target A r) →
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      ∀ A r, Prem A r → Target A r)) := by
  intro frontier
  dsimp only
  intro U _ _ G r premG
  have hr := premG.1
  apply ReduceDegree.reduce hr premG.2.1 premG.2.2
  intro V _ _ A nl dg conn
  have prem : 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (out A i).card := ⟨hr,nl,dg⟩
  have base := SinkSccAndBaseCases V A r prem
  by_cases one : r = 1
  · subst r
    exact base.2.1 rfl
  by_cases two : r = 2
  · subst r
    exact OutdegreeTwoElimination V A prem
  by_cases wide : 2*r*r+1 ≤ Fintype.card V+3*r
  · exact ReduceDegree.large hr nl dg wide
  have bound : r < Fintype.card V := by
    obtain ⟨x,_⟩ := (univ_nonempty : (univ : Finset V).Nonempty)
    have l := card_le_card (subset_univ (insert x (out A x)))
    rw [card_insert_of_notMem (fun e => nl x (memO.mp e)),card_univ] at l
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (dg x)) l
  let k := (Fintype.card V + r - 1) / r
  have k2 : 2 ≤ k := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : ¬ Cycle A 2 := fun c => bad ⟨2,le_rfl,k2,c⟩
  have size : 2*r < Fintype.card V := lt_of_not_ge (fun e => free (base.2.2 e))
  by_cases e3 : r = 3
  · subst r
    obtain ⟨m,m2,m3,c⟩ := ThreeCase V A nl dg size (by omega)
    exact bad ⟨m,m2,by omega,c⟩
  by_cases e4 : r = 4
  · subst r
    exact bad (OutdegreeFourElimination V A prem)
  have orient : ∀ u v : V, A u v → ¬ A v u := by
    intro u v uv vu
    exact OddTower.none (i:=2) nl
      (fun m m2 m2' => by rw [show m = 2 by omega]; exact free)
      u 2 (by decide) le_rfl ((edge uv).join (edge vu))
  have dense : 3 * r < Fintype.card V → Fintype.card V ≤ 4 * r →
      100000 * r < 28866 * Fintype.card V := by
    intro big _
    by_contra! bd
    have k4 : 4 ≤ k := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    rcases FourCycleDensityThreshold V A r prem bd with c | c | c
    · exact free c
    · exact bad ⟨3,by decide,le_trans (by decide : 3 ≤ 4) k4,c⟩
    · exact bad ⟨4,by decide,k4,c⟩
  apply bad
  apply frontier V A r prem (by omega) conn orient _ _ _ size (by omega) dense
    (ChvatalSzemerediGlobalGirth V A r prem)
  · exact fun tr => bad (VertexTransitiveElimination V A r prem tr)
  · by_contra no
    apply bad
    apply TopHompe.finish (A:=A) (a:=(k+1)/2) (r:=r) (fun h => MidHompe.critical h) hr nl dg
    · intro S ind
      have h : ¬ k+2 ≤ 2*S.card := fun large => no ⟨S,ind,large⟩
      omega
    change 2*((k+1)/2) ≤ k+1
    omega
  · by_contra! con
    exact bad (HighOutConnectivityElimination V A r prem con)

