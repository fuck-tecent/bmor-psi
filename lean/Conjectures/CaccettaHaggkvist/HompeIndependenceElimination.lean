import Mathlib
import Conjectures.CaccettaHaggkvist.HompeOddSinkTower
import Conjectures.CaccettaHaggkvist.IndependenceTwoElimination

/- We use the first level of Hompe's odd tower to get a sink in the
out-neighborhood. At the last level, a clique argument forces an extra
disjoint out-neighborhood if the forbidden length includes 2a. -/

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

theorem Conjectures.CaccettaHaggkvist.HompeIndependenceElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r =>
      ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepLe : Rel → ℕ → Prop := fun A a =>
      ∀ S : Finset V, IndepSet A S → S.card ≤ a
    ∀ A r a, Prem A r → IndepLe A a → 2 * a ≤ (Fintype.card V + r - 1) / r + 1 → Target A r) := by
  intro V inst ne
  dsimp only
  intro A r a prem ind lo
  exact TopHompe.finish (A:=A) (a:=a) (r:=r) (fun h => MidHompe.critical h) prem.1 prem.2.1 prem.2.2 ind lo
