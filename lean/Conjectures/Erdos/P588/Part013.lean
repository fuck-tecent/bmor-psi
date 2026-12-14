import Mathlib
import Conjectures.Erdos.P588.Part012

/-
Part of the port of ThVerg/open-math-agents pull request 275920 (commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P588.
-/


section SourceSpread

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d}

theorem Sweep.Cut.group_large (h : T.Rigid u v) (E : ↥(T.keep u) → Prop)
    (hu : ∀ p i j, E (T.role u p i) → E (T.role u p j)) {l : T.keep u} (hl : E l) :
    T.c / 2 * u.R ≤ ((univ.filter E).card:ℝ) := by
  let A := T.role u
  let F (i j) := univ.filter fun p => Section.carries A i p ∧ Section.carries A j p
  let Z := (univ.filter E).erase l
  let Q := univ.filter fun p => Section.carries A l p
  have hh : T.c * u.R ≤ (Q.card:ℝ) := by
    apply (h.good.rich l (Section.foot _ _) (by
      rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) T.length.le)).trans
    apply Nat.cast_le.mpr
    exact card_le_card fun _ hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  have hs : Q ⊆ Z.biUnion (F l) := by
    intro p hp
    obtain ⟨r,hr⟩ := (mem_filter.mp hp).2
    obtain ⟨s,hs⟩ := exists_ne r
    have hn : A p s ≠ l := fun he => hs (h.frame.transverse p
      (congrArg (T.m u) (he.trans hr.symm)))
    exact mem_biUnion.mpr ⟨A p s,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,
      hu _ r _ ((congrArg E hr).mpr hl)⟩⟩,mem_filter.mpr ⟨mem_univ _,⟨r,hr⟩,s,rfl⟩⟩
  have ht : Q.card ≤ (univ.filter E).card * 2 := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    have hp : (∑ j ∈ Z, (F l j).card) ≤ ∑ _j ∈ Z, 2 :=
      sum_le_sum fun j hj => h.good.pairs l j (mem_erase.mp hj).1.symm
    rw [sum_const,smul_eq_mul] at hp
    exact hp.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at ht'
  linarith only [hh,ht']

def Block.slice (h : Block D v f H) (T : Cut P G) (u : View) : Slice (T.role u) where
  ok l := f (v l.val) = 1
  together p i j hi :=
    (h.2.1 _ (T.mem_marks.mp p.property).2.1 j i).trans hi

def chartLift (T : Cut P G) (u : View) (h : Block D v f H)
    (l : (h.slice T u).Labels) := localLift P v H u l.val.val

def SmallWindow (T : Cut P G) (u : View) (v : B.Decoration d) (f : Row d) (H : Space d) :=
  HyperSmall (tagged v f (u.active G B T.K)) (localLift P v H u) (T.c/2*u.R)

theorem Sweep.Cut.force_row (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (E : ↥(T.keep u) → Prop) (hu : ∀ p i j, E (T.role u p i) → E (T.role u p j))
    {l : T.keep u} (hl : E l) {y : LiftSpace H →ₗ[ℝ] ℝ}
    (hy : ∀ j, E j → f (v j.val) = 1 ∧ y (localLift P v H u j.val) = 0) : y = 0 := by
  by_contra hn
  apply (hs y hn).not_ge
  apply (group_large h E hu hl).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro j hj
  obtain ⟨hf,h₁⟩ := hy _ (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(T.mem_keep.mp j.property).1,hf⟩,h₁⟩

theorem Sweep.Cut.span_lift (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hne : Nonempty (hb.slice T u).Labels) :
    Function.Injective (evaluate (chartLift T u hb)) := by
  obtain ⟨l⟩ := hne
  intro a b he
  apply sub_eq_zero.mp
  apply force_row h hs (hb.slice T u).ok (hb.slice T u).together l.property
  intro j hj
  refine ⟨hj,sub_eq_zero.mpr ?_⟩
  exact congrFun he ⟨j,hj⟩

end FourLines.FiniteRank
end
end SourceSpread

section SourceCompleteLift

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d}

def liftRow (H : Space d) (a : Row d) (t : ℝ) : LiftSpace H →ₗ[ℝ] ℝ :=
  (a.comp H.subtype).comp (LinearMap.fst ℝ H ℝ) + t • LinearMap.snd ℝ H ℝ

theorem liftRow_apply {l : B.Carrier} (hv : v l ∈ H) (u : View) (P : B.Physical D)
    (a : Row d) (t : ℝ) :
    liftRow H a t (localLift P v H u l) = a (v l) + t * u.off P l := by
  change a (restrictAttr H (v l)).val + t * u.off P l = _
  rw [attr_coe hv]

theorem Sweep.Cut.constant_row (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (z : Row d)
    (hz : ∀ p : T.marks u, ∀ i j, z (v (B.atRole p.val i)) = z (v (B.atRole p.val j)))
    (hne : Nonempty (hb.slice T u).Labels) :
    ∃ t : ℝ, ∀ l : (hb.slice T u).Labels, z (v l.val.val) = t := by
  obtain ⟨l⟩ := hne
  let t := z (v l.val.val)
  let E := fun x : T.keep u => f (v x.val) = 1 ∧ z (v x.val) = t
  have he (p : T.marks u) (i j) (hi : E (T.role u p i)) : E (T.role u p j) :=
    ⟨(hb.slice T u).together p i j hi.1,(hz p j i).trans hi.2⟩
  let y := liftRow H (z - t • f) 0
  have hy : y = 0 := by
    apply force_row h hs E he (l := l.val) ⟨l.property,rfl⟩
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [show y = _ from rfl,liftRow_apply (hb.2.2.2 _ (T.live x.property) hx.1),
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hx.2,hx.1,mul_one,sub_self,
      zero_mul,add_zero]
  refine ⟨t,fun x => ?_⟩
  have hh : liftRow H (z - t • f) 0 (localLift P v H u x.val.val) = 0 :=
    DFunLike.congr_fun hy _
  have hx : f (v x.val.val) = 1 := x.property
  rw [liftRow_apply (hb.2.2.2 _ (T.live x.val.property) hx),LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hx,mul_one,zero_mul,add_zero] at hh
  exact sub_eq_zero.mp hh

theorem Sweep.Cut.complete_lift (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hd : ListData G B v) (hne : Nonempty (hb.slice T u).Labels) :
    CompleteLift (hb.slice T u).role (fun l => T.m u l.val) (chartLift T u hb) := by
  let s := hb.slice T u
  intro g hg
  have hg' := s.expand_redraw (m := T.m u) hg
  obtain ⟨a,b,ha,hb',hc,he⟩ := h.frame.generate_zero h.constant hg'
  obtain ⟨i,hi⟩ := hd.one
  have h₁ (x : T.keep u) : T.feat u v x i = 1 := hi _ (T.live x.property)
  obtain ⟨y,hy⟩ := linear_read h₁ ha
  obtain ⟨z,hz⟩ := linear_read h₁ hb'
  have hz' (p : T.marks u) (i j) :
      z (v (B.atRole p.val i)) = z (v (B.atRole p.val j)) := by
    obtain ⟨t,ht⟩ := hc p
    exact (hz (T.role u p i)).trans ((ht i).trans ((ht j).symm.trans (hz (T.role u p j)).symm))
  obtain ⟨t,ht⟩ := Cut.constant_row h hs hb z hz' hne
  refine ⟨liftRow H y t,?_⟩
  funext l
  have hu := hb.2.2.2 _ (T.live l.val.property) l.property
  change liftRow H y t (localLift P v H u l.val.val) = g l
  rw [liftRow_apply hu,← s.on_label g l,he,Pi.add_apply,Pi.mul_apply,
    ← hy l.val,← hz l.val,mul_comm (T.h u l.val)]
  exact congrArg (fun b => y (v l.val.val) + b * u.off P l.val.val) (ht l).symm

theorem read_lift {Site Label : Type*} {A : Site → Fin 4 → Label}
    (h : B.Redraws D v) (H : Space d) (ι : Label → B.Carrier) (b : Label → ℝ)
    (hb : b ∈ redrawings A (B.slope ∘ ι))
    (hf : ∀ e, ∃ p, B.chosen D p ∧ ∀ i, ι (A e i) = B.atRole p i)
    (y : LiftSpace H →ₗ[ℝ] ℝ) :
    evaluate (fun l => (restrictAttr H (v (ι l)), b l)) y ∈ redrawings A (B.slope ∘ ι) := by
  by_cases hz : y = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨z,t,_,he⟩ := split_row y hz
  have hv : (fun l => z (v (ι l))) ∈ redrawings A (B.slope ∘ ι) := by
    apply redraw_iff.mpr
    intro e
    obtain ⟨p,hp,ha⟩ := hf e
    simp only [Function.comp_def,ha]
    exact row_redraw h z p hp
  rw [show evaluate (fun l => (restrictAttr H (v (ι l)), b l)) y =
    (fun l => z (v (ι l))) + t • b from funext fun _ => he _ _]
  exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ hb)

theorem Sweep.Cut.realization (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hd : ListData G B v) (hne : Nonempty (hb.slice T u).Labels) :
    Realization (hb.slice T u).role (fun l => T.m u l.val) (chartLift T u hb) := by
  let s := hb.slice T u
  refine ⟨span_lift h hs hb hne,?_⟩
  have ho := s.restrict_redraw (redraw_offset _ _ _ _ (T.incident u))
  exact read_lift hd.redraws H (fun l : s.Labels => l.val.val) (fun l => T.h u l.val)
    (A := s.role) ho (fun e => ⟨e.val.val,(T.mem_marks.mp e.val.property).2.1,fun _ => rfl⟩)

theorem global_redraw {Site Label : Type*} {A : Site → Fin 4 → Label}
    (h : B.Redraws D v) (P : B.Physical D) (H : Space d) (ι : Label → B.Carrier)
    (hf : ∀ e, ∃ p, B.chosen D p ∧ ∀ i, ι (A e i) = B.atRole p i)
    (y : LiftSpace H →ₗ[ℝ] ℝ) :
    evaluate (globalLift P v H ∘ ι) y ∈ redrawings A (B.slope ∘ ι) := by
  apply read_lift h H ι (P.offset ∘ ι) _ hf y
  apply redraw_iff.mpr
  intro e
  obtain ⟨p,hp,ha⟩ := hf e
  simp only [Function.comp_def,ha]
  exact redraw_iff.mp (redraw_offset _ _ _ _ P.incident) p

end FourLines.FiniteRank
end
end SourceCompleteLift

section SourceRecenter

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {q : ℕ → Index}

def neighborhood (D : S.Data) (v : B.Decoration d) (f : Row d) (p : Index) (t : ℕ) :=
  tagged v f ((((⟨p,t,0⟩ : View).nodes B 1).biUnion fun z =>
    univ.image (B.atRole z)).filter (B.live D))

theorem mem_neighborhood {p : Index} {t : ℕ} {l : B.Carrier} :
    l ∈ neighborhood D v f p t ↔ (∃ z : B.Node, z.val ∈ box p t ∧ B.incident l z) ∧
      B.live D l ∧ f (v l) = 1 := by
  simp only [neighborhood,tagged,mem_filter,mem_biUnion,mem_nodes,one_mul,mem_image,mem_univ,
    true_and,incident,and_assoc]

theorem near_subset {p p' : Index} {t z : ℕ} (h : box p t ⊆ box p' z) :
    neighborhood D v f p t ⊆ neighborhood D v f p' z := by
  intro l hl
  obtain ⟨⟨x,hx,he⟩,hl',hf⟩ := mem_neighborhood.mp hl
  exact mem_neighborhood.mpr ⟨⟨x,h hx,he⟩,hl',hf⟩

theorem active_subset (u : View) (G : Schedule D.tests) (K : ℕ) :
    tagged v f (u.active G B K) ⊆ neighborhood D v f u.q (K*u.R) := by
  intro l hl
  obtain ⟨hl',hh⟩ := mem_filter.mp hl
  obtain ⟨ha,i,hi,hx,_⟩ := mem_active.mp hl'
  exact mem_neighborhood.mpr ⟨⟨i.1,mem_nodes.mp hx,i.2,hi⟩,ha,hh⟩

def copyLabel (B : Rooted S) (B' : Rooted S) (q : ℕ → Index) (n : ℕ)
    (l : B'.Carrier) :=
  B.atRole (B.copyNode q (B'.rep l).1 n) (B'.rep l).2

namespace Rooted.Transport

variable (tr : Transport B B' G q)
include tr

theorem copy_at (p : B'.Node) (i : Fin 4) :
    ∀ᶠ n in U, copyLabel B B' q n (B'.atRole p i) = B.atRole (B.copyNode q p n) i :=
  tr.copy_carrier (p := (B'.rep (B'.atRole p i)).1)
    (i := (B'.rep (B'.atRole p i)).2) (B'.carrier_rep _)

theorem slope_limit (l : B'.Carrier) :
    Tendsto (fun n => B.slope (copyLabel B B' q n l)) U (𝓝 (B'.slope l)) := by
  have he : B'.atRole (B'.rep l).1 (B'.rep l).2 = l := B'.carrier_rep _
  have ht := tr.copy_slope (B'.rep l).1 (B'.rep l).2
  rw [he] at ht
  exact ht

theorem copy_bit (hu : OldLimit B B' D q v w) (hb : Block D v f H)
    (p : B'.Node) (i : Fin 4) (hl : B'.live D (B'.atRole p i)) :
    ∀ᶠ n in U, f (v (B.atRole (B.copyNode q p n) i)) = f (w (B'.atRole p i)) :=
  (bit_limit (((rowContinuous f).tendsto _).comp (hu p i hl))
    (((tr.copy_live p i).mp hl).mono fun _ hn => hb.1 _ hn)).2

theorem inherit (hu : OldLimit B B' D q v w) (h : MinimalBlock G v f H)
    (hw : ListData G B' w) (hz : ∀ᶠ n in U, f (v (B.atRole (B.lookup (q n)) 0)) = 1) :
    MinimalBlock G w f H := by
  obtain ⟨h₁,h₂,h₃⟩ := tr.old_block hu h.block
  have hl := tr.target.rich.good.chosen_live tr.target.chosen 0
  obtain ⟨n,hf,he,hc⟩ := (hz.and ((tr.copy_bit hu h.block B'.center 0 hl).and
    (tr.copied B'.center))).exists
  change B.lookup (q n + 0) = _ at hc
  rw [add_zero] at hc
  rw [hc,he] at hf
  exact ⟨hw,h.maximal,⟨h₁,h₂,⟨B'.center,tr.target.chosen,hf⟩,h₃⟩,h.least⟩

theorem match_one (hu : OldLimit B B' D q v w) (hb : Block D v f H) (x : Index)
    (i : Fin 4) :
    ∀ᶠ n in U, ∀ z : B.Node, z.val = q n + x → B.live D (B.atRole z i) →
      f (v (B.atRole z i)) = 1 → ∃ p : B'.Node, p.val = x ∧ B'.live D (B'.atRole p i) ∧
        f (w (B'.atRole p i)) = 1 ∧ copyLabel B B' q n (B'.atRole p i) = B.atRole z i := by
  by_cases hx : S.active (S.atIndex B'.root x)
  · let p : B'.Node := ⟨x,hx⟩
    by_cases hl : B'.live D (B'.atRole p i)
    · filter_upwards [tr.copy p,tr.copy_bit hu hb p i hl,tr.copy_at p i] with n hn he hc
      intro z hz h₁ h₂
      have hh : z = B.copyNode q p n := Subtype.ext (hz.trans hn.symm)
      subst z
      exact ⟨p,rfl,hl,he.symm.trans h₂,hc⟩
    have hh := Ultrafilter.eventually_not.mpr (mt (tr.copy_live p i).mpr hl)
    filter_upwards [tr.copy p,hh] with n hn he
    intro z hz h₁
    have heq : z = B.copyNode q p n := Subtype.ext (hz.trans hn.symm)
    exact (he (heq ▸ h₁)).elim
  filter_upwards [tr.inactive hx] with n hn
  intro z hz
  exact (hn (hz ▸ z.2)).elim

theorem cover_neighborhood (hu : OldLimit B B' D q v w) (hb : Block D v f H)
    (t : ℕ) :
    ∀ᶠ n in U, neighborhood D v f (q n) t ⊆
      (neighborhood D w f 0 t).image (copyLabel B B' q n) := by
  filter_upwards [(eventually_all_finset (box 0 t)).mpr (fun x _ =>
    eventually_all.mpr (fun i => tr.match_one hu hb x i))] with n hn
  intro l hl
  obtain ⟨⟨z,hz,i,rfl⟩,hl',hf⟩ := mem_neighborhood.mp hl
  have hx : z.val - q n ∈ box 0 t := by
    rw [mem_box] at hz ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
    omega
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := hn _ hx i z (add_sub_cancel _ _).symm hl' hf
  exact mem_image.mpr ⟨_,mem_neighborhood.mpr ⟨⟨p,hp.symm ▸ hx,i,rfl⟩,h₁,h₂⟩,h₃⟩

end Rooted.Transport

end FourLines.FiniteRank
end
end SourceRecenter

section SourceRetarget

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

section General
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α β : Type*}

def SpansOn (X : Finset α) (x : α → E) :=
  ∀ y : E →ₗ[ℝ] ℝ, (∀ l ∈ X, y (x l) = 0) → y = 0

theorem SpansOn.mono {X Z : Finset α} {x : α → E} (h : SpansOn X x)
    (hx : X ⊆ Z) : SpansOn Z x :=
  fun y hy => h y fun l hl => hy l (hx hl)

theorem SpansOn.inj  {X : Finset α} {x : α → E} (h : SpansOn X x)
    {g : β → α} (hu : ∀ i ∈ X, ∃ l, g l = i) : Function.Injective (evaluate (x ∘ g)) := by
  intro a b he
  apply sub_eq_zero.mp
  apply h
  intro i hi
  obtain ⟨l,rfl⟩ := hu i hi
  exact sub_eq_zero.mpr (congrFun he l)

end General

theorem HyperSmall.spans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {X : Finset α} {x : α → E} (h : HyperSmall X x t) (hx : t ≤ X.card) :
    SpansOn X x := fun _ hz => h.unique (Subset.refl _) hx hz

variable {f : Row d} {H : Space d} {q : ℕ → Index}

theorem MinimalBlock.finite_core (h : MinimalBlock G v f H) (hS : Setting S k r)
    (g : Regular T v ν) (t : ℕ) :
    ∃ n : ℕ, let u := rootView ν n
      T.Rigid u v ∧ SmallWindow T u v f H ∧ Nonempty (h.block.slice T u).Labels ∧
        ∀ l ∈ neighborhood D v f 0 t, l ∈ T.keep u := by
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨p,hp,hf⟩ := h.block.2.2.1
  have hh : ∀ᶠ n in atTop, ∀ l ∈ neighborhood D v f 0 t, l ∈ T.keep (rootView ν n) :=
    (eventually_all_finset _).mpr fun _ hl => g.fixed_keep (mem_neighborhood.mp hl).2.1
  have hs := h.local_small hS g.survey Z T.K (half_pos T.density)
  obtain ⟨n,hn,hs',hl,hh'⟩ := (g.rigid.and
    ((hs.and ((g.fixed_keep (P.good.chosen_live hp 0)).and hh)).filter_mono U_le)).exists
  exact ⟨n,hn,hs',⟨⟨⟨_,hl⟩,hf⟩⟩,hh'⟩

namespace Rooted.Transport

variable {P' : B'.Physical D} {T' : Cut P' G} (tr : Transport B B' G q)
    {j : ℕ → ℕ}

def transfer (B : Rooted S) (q : ℕ → Index) (s : Slice (T'.role u))
    (n : ℕ) (l : s.Labels) :=
  copyLabel B B' q n l.val.val

include tr

theorem transfer_rows (s : Slice (T'.role u)) :
    ∀ᶠ n in U, ∀ e : s.Marks, ∃ p, B.chosen D p ∧
      ∀ i, transfer B q s n (s.role e i) = B.atRole p i := by
  apply eventually_all.mpr
  intro e
  let p := e.val.val
  have he : B'.chosen D p := (T'.mem_marks.mp e.val.property).2.1
  filter_upwards [(tr.copy_chosen p).mp he,eventually_all.mpr (tr.copy_at p)] with n hn hi
  exact ⟨_,hn,hi⟩

set_option maxHeartbeats 300000 in
theorem move_table (P : B.Physical D) (hv : B.Redraws D v) (hw : MinimalBlock G w f H)
    (hr : T'.Rigid u w) (hs : SmallWindow T' u w f H)
    (he : Nonempty (hw.block.slice T' u).Labels)
    {Z : ℕ → Finset B.Carrier} (hZ : ∀ᶠ n in U,
      ∀ i ∈ Z n, ∃ l, transfer B q (hw.block.slice T' u) n l = i)
    (hz : ∀ᶠ n in U, SpansOn (Z n) (globalLift P v H)) (hj : Tendsto j U atTop) :
    ∀ᶠ n in U, HasTable (algebraicTable (j n)) (globalLift P v H) (Z n) := by
  let s := hw.block.slice T' u
  let X := fun e : s.Marks => T'.X u e.val
  let m := fun l : s.Labels => T'.m u l.val
  let a := fun l : s.Labels => T'.h u l.val
  let g := transfer B q s
  let y (n) := globalLift P v H ∘ g n
  let b (n) := B.slope ∘ g n
  have ht (e) : Function.Injective (m ∘ s.role e) := hr.frame.transverse e.val
  have ha : FourLines.FiniteRank.Incident s.role X m a := fun e => T'.incident u e.val
  have hg : GeneratedOne s.role X m a := s.generated hr.affine
  have hlim (l : s.Labels) : Tendsto (fun n => b n l) U (𝓝 (m l)) :=
    tr.slope_limit l.val.val
  have hy : ∀ᶠ n in U, Realization s.role (b n) (y n) := by
    filter_upwards [hZ,hz,tr.transfer_rows s] with n hn h₁ h₂
    exact ⟨h₁.inj (g := g n) hn,global_redraw (A := s.role) hv P H (g n) h₂⟩
  have hin : ∀ᶠ n in U, ∀ e, Function.Injective (b n ∘ s.role e) := by
    filter_upwards [tr.transfer_rows s] with n hn
    intro e
    obtain ⟨p,_,hp⟩ := hn e
    have hh : b n ∘ s.role e = B.slope ∘ B.atRole p :=
      funext fun i => congrArg B.slope (hp i)
    rw [hh]
    exact Cut.injective_role P p
  have hl := (Cut.complete_lift hr hs hw.block hw.data he).moving_tables
    (Cut.realization hr hs hw.block hw.data he) ha hg ht hlim hy hin hj
  filter_upwards [hl,hZ] with n hn hsub
  obtain ⟨C,hC⟩ := hn
  refine ⟨C,fun i hi => ?_⟩
  obtain ⟨l,rfl⟩ := hsub i hi
  exact hC l (mem_univ _)

end Rooted.Transport

end FourLines.FiniteRank
end
end SourceRetarget

section SourceTight

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d}

def markedTag (D : S.Data) (v : B.Decoration d) (f : Row d) (x : Index) :=
  observed S.plane B.root D.markedCells x ∧ f (v (B.atRole (B.lookup x) 0)) = 1

def noFormat (P : B.Physical D) (v : B.Decoration d) (f : Row d) (H : Space d)
    (t j : ℕ) (x : Index) :=
  SpansOn (neighborhood D v f x t) (globalLift P v H) ∧
    ¬ HasTable (algebraicTable j) (globalLift P v H) (neighborhood D v f x t)

theorem MinimalBlock.tightly (h : MinimalBlock G v f H) (hS : Setting S k r)
    (P : B.Physical D) (t J : ℕ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n in U, (((box 0 (J*n)).filter fun x =>
      markedTag D v f x ∧ noFormat P v f H t j x).card:ℝ) < ε*(n:ℝ)^2 := by
  by_contra! hfail
  let E (j n : ℕ) := (box 0 (J*n)).filter fun x =>
    markedTag D v f x ∧ noFormat P v f H t j x
  have ha (j) : ∀ᶠ n : ℕ in U, ε*(n:ℝ)^2 ≤ (E j n).card := hfail j
  obtain ⟨ν,hν,hb⟩ := slow _ ha
  have hp : Window.Populous J (fun n => E (ν n) n) :=
    ⟨.of_forall fun _ => filter_subset _ _,ε,he,hb.mono fun n hn => hn (ν n) le_rfl⟩
  obtain ⟨s,hp',hi,hs⟩ := hp.select (h.data.translate J)
  let q := Window.centers J s
  have hx : ∀ᶠ n in U, markedTag D v f (q n) ∧ noFormat P v f H t (ν n) (q n) :=
    hs.mono fun _ hn => (mem_filter.mp hn).2
  obtain ⟨B',w,tr,hu,hw,_⟩ := hp' hi (hx.mono fun _ hn => hn.1.1)
  have hc := tr.inherit hu h hw (hx.mono fun _ hn => hn.1.2)
  obtain ⟨P',T',b,hR⟩ := regular_of_list hw (hw.reproduces h.maximal)
  obtain ⟨m,hr,hl,hr',hh⟩ := hc.finite_core hS hR t
  let a := hc.block.slice T' (rootView b m)
  let Z := fun n => neighborhood D v f (q n) t
  have he' : ∀ᶠ n in U, ∀ i ∈ Z n, ∃ l, Transport.transfer B q a n l = i := by
    filter_upwards [tr.cover_neighborhood hu h.block t] with n hn
    intro l hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hn hx')
    let j : a.Labels := ⟨⟨z,hh z hz⟩,(mem_neighborhood.mp hz).2.2⟩
    exact ⟨j,rfl⟩
  have hz : ∀ᶠ n in U, SpansOn (Z n) (globalLift P v H) := hx.mono fun _ hn => hn.2.1
  have hres := tr.move_table P h.data.redraws hc hr hl hr' he' hz hν
  obtain ⟨_,hn,hx'⟩ := (hres.and hx).exists
  exact hx'.2.2 hn

end FourLines.FiniteRank
end
end SourceTight

section SourceTagMarks

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

theorem markedTag_at (D : S.Data) (v : B.Decoration d) (f : Row d) (p : B.Node) :
    markedTag D v f p.val ↔ B.chosen D p ∧ f (v (B.atRole p 0)) = 1 := by
  have hh : B.lookup p.val = p := dif_pos p.property
  exact and_congr (B.observed_at D.chosen p) (by rw [hh])

theorem markedTag_active {x : Index} (h : markedTag D v f x) :
    (B.lookup x).val = x ∧ B.chosen D (B.lookup x) := by
  obtain ⟨p,rfl,hp⟩ := B.observed_site h.1
  have hh : B.lookup p.val = p := dif_pos p.property
  rw [hh]
  exact ⟨rfl,hp⟩

theorem MinimalBlock.tag_gate (h : MinimalBlock G v f H) (x : Index) :
    gate (markedTag D v f x) = B.cells (readAt D v 0 f) x := by
  by_cases hx : S.active (S.atIndex B.root x)
  · let p : B.Node := ⟨x,hx⟩
    change gate (markedTag D v f p.val) = B.cells (readAt D v 0 f) p.val
    rw [markedTag_at,B.cells_node,readAt]
    by_cases hp : B.chosen D p
    · rcases h.block.1 _ (h.data.root.rich.good.chosen_live hp 0) with hz|hz <;> simp [gate,hp,hz]
    · simp [gate,hp]
  have hn : ¬markedTag D v f x := by
    intro ht
    exact hx ((markedTag_active ht).1 ▸ (B.lookup x).property)
  rw [gate_of_not hn,cells,dif_neg hx]

theorem MinimalBlock.tag_density (h : MinimalBlock G v f H) (P : B.Physical D) :
    ∃ c : ℝ, 0 < c ∧ Homogeneous (fun x => gate (markedTag D v f x)) c := by
  let g (x : Attribute d) := max 0 (f x)
  obtain ⟨p,hp,hf⟩ := h.block.2.2.1
  have hg : Continuous g := continuous_const.max (rowContinuous f)
  have hv := P.measured h.data.measured
  obtain ⟨c,hc,he⟩ := hv.marks (fun a => g (a 0).1) (by fun_prop)
  have ht : 0 < g (v (B.atRole p 0)) := by simp [g,hf]
  refine ⟨c,he (fun _ => le_max_left _ _) p hp ht,?_⟩
  have hu : readAt D v 0 f = readAt D v 0 g := by
    funext a
    unfold readAt g
    split
    · rename_i ha
      rcases h.block.1 _ (h.data.root.rich.good.chosen_live ha 0) with hz|hz <;> simp [hz]
    · rfl
  simp_rw [h.tag_gate,hu]
  exact hc

theorem MinimalBlock.near_tag (h : MinimalBlock G v f H) (P : B.Physical D) (J : ℕ) :
    ∀ᶠ x in typical J, ∃ p ∈ box x.2.2 (2*x.1), markedTag D v f p := by
  obtain ⟨c,hc,hh⟩ := h.tag_density P
  filter_upwards [Homogeneous.wide hh hc 1 J] with x hx
  exact hx _ le_rfl _ (center_mem_box _ _)

end FourLines.FiniteRank
end
end SourceTagMarks

section SourceNearTables

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

theorem MinimalBlock.with_format (h : MinimalBlock G v f H) (hS : Setting S k r)
    (P : B.Physical D) (J K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ᶠ x in typical J,
      ∀ p ∈ box x.2.2 (2*x.1), markedTag D v f p →
        ¬ noFormat P v f H ((K+2)*x.1) (b x.1) p := by
  let c (t : ℕ) := (((2*(2*t)+1)^2:ℕ):ℝ)
  have hc (t) : 0 < c t := by unfold c;positivity
  choose b hb using fun t => h.tightly hS P ((K+2)*t) (J+1) (div_pos (dyad_pos t) (hc t))
  refine ⟨b,eventually_typical.mpr fun ε he => ?_⟩
  filter_upwards [dyad_zero.eventually (gt_mem_nhds he)] with t ht
  filter_upwards [hb t,(eventually_ge_atTop (2*t)).filter_mono U_le] with n hn hn'
  let X := (box 0 ((J+1)*n)).filter fun p =>
    markedTag D v f p ∧ noFormat P v f H ((K+2)*t) (b t) p
  apply lt_of_le_of_lt (b := (X.card:ℝ) * c t)
  · unfold c
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    apply le_trans _ (show (X.biUnion (fun p => box p (2*t))).card ≤
      X.card * (2*(2*t)+1)^2 from card_biUnion_le.trans
      (by simp only [card_box,sum_const,smul_eq_mul,le_refl]))
    apply card_le_card
    intro q hq
    simp only [mem_filter] at hq
    obtain ⟨hq,hb'⟩ := hq
    push Not at hb'
    obtain ⟨p,hp,h₁,h₂⟩ := hb'
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨distant le_rfl hn' hq hp,h₁,h₂⟩,mem_box_comm.mp hp⟩
  apply (mul_lt_mul_of_pos_right hn (hc t)).trans_le
  rw [mul_right_comm,div_mul_cancel₀ _ (hc t).ne']
  exact mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)

theorem MinimalBlock.typical_tables (h : MinimalBlock G v f H) (hS : Setting S k r)
    (P : B.Physical D) (J K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ᶠ x in typical J,
      ∀ Z ⊆ neighborhood D v f x.2.2 (K*x.1), SpansOn Z (globalLift P v H) →
        HasTable (algebraicTable (b x.1)) (globalLift P v H) Z := by
  obtain ⟨b,hb⟩ := h.with_format hS P J K
  refine ⟨b,?_⟩
  filter_upwards [hb,h.near_tag P J] with x hx hy
  obtain ⟨p,hp,hp'⟩ := hy
  intro Z hZ hs
  have hh : Z ⊆ neighborhood D v f p ((K+2)*x.1) := by
    apply hZ.trans
    apply near_subset
    rw [add_mul]
    exact fun _ hl => mem_box_add hl (mem_box_comm.mp hp)
  have he : HasTable (algebraicTable (b x.1)) (globalLift P v H)
      (neighborhood D v f p ((K+2)*x.1)) :=
    Classical.byContradiction fun ht => hx p hp hp' ⟨hs.mono hh,ht⟩
  exact he.mono (Subset.refl _) hh

theorem MinimalBlock.moving_format (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G (typical J) (moving η)) (K : ℕ) :
    ∃ b : ℕ → ℕ, (∀ᶠ x in typical J, let Z := tagged v f ((moving η x).active G B K)
      SpansOn Z (globalLift P v H) → HasTable (algebraicTable (b x.1)) (globalLift P v H) Z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, HyperSmall (tagged v f ((moving η x).active G B K))
        (globalLift P v H) (ε*x.1) := by
  obtain ⟨b,hb⟩ := h.typical_tables hS P J K
  obtain ⟨Z⟩ := P.good.routing
  exact ⟨b,hb.mono fun _ hx => hx _ (active_subset _ _ _),fun _ he => h.global_small hS s Z K he⟩

end FourLines.FiniteRank
end
end SourceNearTables

section SourceAllowed

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Allowed (M : ℝ) (U : Finset ℝ) (x : α → E) (c : α → Bool) :=
  ∀ (I : Finset α) (t : ℝ), 0 < t → (∀ i ∈ I, x i ≠ 0) →
    HasTable U x I → HyperSmall I x t →
    ∃ b : Bool, ((I.filter fun l => c l ≠ b).card:ℝ) ≤ M*t

theorem Allowed.mono {M : ℝ} {U V : Finset ℝ} {x : α → E} {c : α → Bool}
    (h : Allowed M V x c) (hu : U ⊆ V) : Allowed M U x c :=
  fun I t ht hn hh => h I t ht hn (hh.mono hu (Subset.refl _))

theorem Allowed.minority {M : ℝ} {U : Finset ℝ} {x : α → E} {c : α → Bool}
    (h : Allowed M U x c) (hM : 1 ≤ M)
    {I : Finset α} (hn : ∀ i ∈ I, x i ≠ 0) (hh : SpansOn I x → HasTable U x I)
    (ht : 0 < t) (hs : HyperSmall I x t) :
    ∃ b : Bool, ((I.filter fun l => c l ≠ b).card:ℝ) ≤ M*t := by
  by_cases hi : t ≤ I.card
  · exact h I t ht hn (hh (hs.spans hi)) hs
  exact ⟨false,(Nat.cast_le.mpr (card_filter_le _ _)).trans
    ((le_of_not_ge hi).trans (le_mul_of_one_le_left ht.le hM))⟩

theorem Block.nonzero (h : Block D v f H) (P : B.Physical D) {l : B.Carrier}
    (hl : B.live D l) (hf : f (v l) = 1) : globalLift P v H l ≠ 0 := by
  intro he
  have hz : (restrictAttr H (v l)).val = 0 := congrArg (fun x : LiftSpace H => x.1.val) he
  rw [attr_coe (h.2.2.2 l hl hf)] at hz
  rw [hz,map_zero] at hf
  exact zero_ne_one hf

variable {M : ℝ}

def colors (M : ℝ) (P : B.Physical D) (v : B.Decoration d) (H : Space d) (j : ℕ) :=
  {c | Allowed M (algebraicTable j) (globalLift P v H) c}

theorem MinimalBlock.minorities (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G (typical J) (moving η)) (hM : 1 ≤ M) (K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J,
      ∀ c ∈ colors M P v H (b x.1), ∃ z : Bool,
        (((tagged v f ((moving η x).active G B K)).filter fun l => c l ≠ z).card:ℝ) ≤ ε*x.1 := by
  obtain ⟨b,hb,hh⟩ := h.moving_format hS s K
  refine ⟨b,fun ε he => ?_⟩
  have hm : 0 < M := one_pos.trans_le hM
  filter_upwards [hb,hh _ (div_pos he hm),s.pos] with x hx hx' h₀
  intro c hc
  have hn : ∀ l ∈ tagged v f ((moving η x).active G B K), globalLift P v H l ≠ 0 := by
    intro l hl
    obtain ⟨hl',hz⟩ := mem_filter.mp hl
    exact h.block.nonzero P (mem_active.mp hl').1 hz
  have hp : (0:ℝ) < x.1 := by exact_mod_cast (show 0 < x.1 from h₀)
  obtain ⟨z,hz⟩ := Allowed.minority hc hM hn hx (mul_pos (div_pos he hm) hp) hx'
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at hz
  exact ⟨z,hz⟩

end FourLines.FiniteRank
end
end SourceAllowed

section SourceMaxCosts

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {a₁ : α → ℝ} {c : ℝ} {ok : Τ → Prop}

def captured (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α) (V : Τ → Finset α)
    (ok : Τ → Prop) (b : α → ℝ) (x : Τ) :=
  if ok x ∧ V x ⊆ W x.2.1 then
    localSum P loc V (fun n i => front P n (loc i)*b i) x else 0

def overhead (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α) (V : Τ → Finset α)
    (ok : Τ → Prop) (b : α → ℝ) (x : Τ) :=
  covered P loc W (fun _ => b) x - captured P loc W V ok b x

theorem captured_nn {x : Τ} (h : ∀ i ∈ W x.2.1, 0 ≤ a₁ i) :
    0 ≤ captured P loc W V ok a₁ x := by
  unfold captured
  split
  · rename_i hu
    exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (kernel_nonneg _)
      (mul_nonneg (cutoff_nonneg _) (h i (hu.2 hi)))) (sq_nonneg _)
  · exact le_rfl

theorem overhead_nn {x : Τ} (h : ∀ i ∈ W x.2.1, 0 ≤ a₁ i) :
    0 ≤ overhead P loc W V ok a₁ x := by
  rw [overhead,sub_nonneg,captured]
  split
  · rename_i hu
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hu.2
      (fun i hi _ => mul_nonneg (kernel_nonneg _) (mul_nonneg (cutoff_nonneg _) (h i hi))))
      (sq_nonneg _)
  · exact covered_nonneg (f := fun _ => a₁) h x.2.2

theorem cost_upper {x : Τ} {g : α → ℝ}
    (hg : ∀ i ∈ W x.2.1, 0 ≤ g i ∧ g i ≤ a₁ i) (he : 0 ≤ ε)
    (hh : ok x → V x ⊆ W x.2.1 → localSum P loc V (fun _ => g) x ≤ ε) :
    covered P loc W (fun _ => g) x ≤ overhead P loc W V ok a₁ x + ε := by
  have hn := overhead_nn (P := P) (loc := loc) (V := V) (ok := ok) (a₁ := a₁ - g)
    (x := x) (fun i hi => sub_nonneg.mpr (hg i hi).2)
  have hc : captured P loc W V ok g x ≤ ε := by
    unfold captured
    split
    · rename_i hu
      apply le_trans _ (hh hu.1 hu.2)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (hg _ (hu.2 hi)).1 (cutoff_le _)) (kernel_nonneg _)
    · exact he
  have hd : overhead P loc W V ok (a₁-g) x =
      overhead P loc W V ok a₁ x - overhead P loc W V ok g x := by
    simp only [overhead,captured,covered,localSum,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]
    split <;> ring
  rw [hd,show overhead P loc W V ok g x = covered P loc W (fun _ => g) x -
    captured P loc W V ok g x from rfl] at hn
  linarith only [hn,hc]

theorem captured_close (hm : Mass P J loc W V a₁ c)
    (ho : ∀ᶠ x in typical J, ok x) (he : 0 < ε) :
    ∀ᶠ x in typical J, target P (fun _ => c) x ≤ captured P loc W V ok a₁ x + ε := by
  obtain ⟨d,hd,hd'⟩ := eps_bound (half_pos he) (c * (∫ z, kernel z) + ε/2)
  filter_upwards [ho,hm.included,(typical_global J).eventually hm.positive,typical_cutoff P J hd,
    Metric.tendsto_nhds.mp hm.small (ε/2) (half_pos he)] with x hx hv hf hu h
  rw [Real.dist_eq] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rw [captured,if_pos (And.intro hx hv)]
  have hc := cover_lower (W := fun _ => V x) (V := V) (loc := loc) (f := fun _ => a₁)
    (fun i hi => hf i (hv hi)) (Subset.refl _) hu
  let k := front P x.2.1 x.2.2
  have hk : 0 ≤ k := cutoff_nonneg _
  have hk' : k ≤ 1 := cutoff_le _
  have hs : localSum P loc V (fun _ => a₁) x ≤ c * (∫ z, kernel z) + ε/2 := by
    linarith only [h₂]
  have hh : k*(ε/2) ≤ ε/2 := mul_le_of_le_one_left (half_pos he).le hk'
  change (k-d)*_ ≤ localSum P loc V (fun n i => front P n (loc i)*a₁ i) x at hc
  change k * _ ≤ _
  linarith only [hc,hh,mul_le_mul_of_nonneg_left h₁.le hk,
    (mul_le_mul_of_nonneg_right hs hd.le).trans hd']

theorem overhead_small (hm : Mass P J loc W V a₁ c) (hj : aperture P.A 4 ≤ J)
    (ho : ∀ᶠ x in typical J, ok x) (he : 0 < ε) :
    ∀ᶠ b in nested, volumeMean J (overhead P loc W V ok a₁) b ≤ ε := by
  have hh := volume_upper (mul_nonneg (abs_nonneg c) kernel_pos.le)
    (target_bound (P := P) (m := fun _ => c) (abs_nonneg c) (fun _ => le_abs_self _))
    (w := captured P loc W V ok a₁)
    (hm.positive.mono fun _ h _ _ => captured_nn h) (fun _ => captured_close hm ho)
    (ε/2) (half_pos he)
  have hc := (((mass_limit P).comp nested_local).mul (hm.large.comp nested_global)).sub
    ((mean_const P hj c).const_mul (κ P))
  rw [sub_self] at hc
  filter_upwards [hh,nested_global.eventually hm.positive,
    nested_local.eventually (eventually_gt_atTop 0),
    hc.eventually (gt_mem_nhds (half_pos he))] with b ht hb hn ha
  change _ - _ < ε/2 at ha
  simp only [Function.comp_apply] at ha
  rw [target_mean] at ht
  have hd : volumeMean J (overhead P loc W V ok a₁) b =
      volumeMean J (covered P loc W (fun _ => a₁)) b -
      volumeMean J (captured P loc W V ok a₁) b := by
    simp only [overhead,volumeMean,amount,sum_sub_distrib,sub_div]
  rw [hd]
  have hw := cover_le (P := P) (J := J) (loc := loc) (f := fun _ => a₁) hn hb
  linarith only [ht,ha,hw]

end Sweep

end FourLines.FiniteRank
end
end SourceMaxCosts

section SourceVitali

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

theorem maximal_boxes (E T : Finset Index) (K : ℕ) {g : Index → ℝ}
    (hg : ∀ p, 0 ≤ g p) (he : 0 ≤ ε)
    (h : ∀ p ∈ T, ∃ r : ℕ, 0 < r ∧ box p (K*r) ⊆ E ∧
      ε*(r:ℝ)^2 ≤ ∑ z ∈ box p (K*r), g z) :
    (T.card:ℝ)*ε ≤ cap (K+K) * ∑ z ∈ E, g z := by
  induction E using Finset.strongInductionOn generalizing T with
  | _ E ih =>
    have hc := (cap_pos (K+K)).le
    rcases T.eq_empty_or_nonempty with ht | ht
    · simpa only [ht,card_empty,Nat.cast_zero,zero_mul] using
        (mul_nonneg hc (sum_nonneg fun z (_ : z ∈ E) => hg z))
    choose! r hpos hsub hsum using h
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image r ht
    let V := box p (K*r p)
    let W := box p ((K+K)*r p)
    have hV : V ⊆ E := hsub p hp
    have hlt : E \ V ⊂ E := by
      refine ⟨sdiff_subset, ?_⟩
      intro hh
      have hv : p ∈ V := center_mem_box _ _
      exact (mem_sdiff.mp (hh (hV hv))).2 hv
    have hs (q) (hq : q ∈ T \ W) :
        ∃ n : ℕ, 0 < n ∧ box q (K*n) ⊆ E \ V ∧
          ε*(n:ℝ)^2 ≤ ∑ z ∈ box q (K*n), g z := by
      obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
      refine ⟨r q,hpos q hq,?_,hsum q hq⟩
      intro x hx
      refine mem_sdiff.mpr ⟨hsub q hq hx, ?_⟩
      intro hv
      apply hq'
      apply box_mono _ (mem_box_add (mem_box_comm.mp hx) hv)
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hmax q hq)) le_rfl
    have hw : (W.card:ℝ)*ε ≤ cap (K+K) * ∑ z ∈ V, g z := by
      apply (mul_le_mul_of_nonneg_right (box_card_le _ (hpos p hp) p) he).trans
      rw [mul_assoc,mul_comm _ ε]
      exact mul_le_mul_of_nonneg_left (hsum p hp) hc
    have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card_sdiff_add_card (s := T) (t := W))
    rw [Nat.cast_add] at hh
    apply (mul_le_mul_of_nonneg_right hh he).trans
    rw [add_mul]
    apply (add_le_add (ih _ hlt _ hs) hw).trans
    rw [← mul_add,sum_sdiff hV]

def Light (J K : ℕ) (g : Τ → ℝ) (ε : ℝ) (x : Τ) :=
  ∀ r : ℕ, 0 < r → box x.2.2 (K*r) ⊆ box 0 (J*x.2.1) →
    ∑ z ∈ box x.2.2 (K*r), g (x.1,x.2.1,z) ≤ ε*(r:ℝ)^2

theorem typical_from_light {W : Τ → Prop} (J K N : ℕ) (he : 0 < ε)
    (h : ∀ a : ℝ, 0 < a → ∃ g : Τ → ℝ, (∀ x, 0 ≤ g x) ∧
      (∀ᶠ b in nested, volumeMean N g b ≤ a) ∧
      ∀ᶠ b in nested, ∀ q ∈ box 0 (J*b.2), Light N K g ε (b.1,b.2,q) → W (b.1,b.2,q)) :
    ∀ᶠ x in typical J, W x := by
  refine eventually_typical.mpr fun e he' => ?_
  suffices hh : ∀ᶠ b in nested,
      (((box 0 (J*b.2)).filter (fun q => ¬ W (b.1,b.2,q))).card : ℝ) < e * (b.2:ℝ)^2 from
    eventually_curry_iff.mp hh
  have hc := cap_pos (K+K)
  let a := (e*ε/2)/cap (K+K)
  obtain ⟨g,hg,hm,hw⟩ := h a (by unfold a; positivity)
  filter_upwards [hm,hw,nested_global.eventually ((eventually_gt_atTop 0).filter_mono U_le)]
    with b hb hu hn
  let T := (box 0 (J*b.2)).filter (fun q => ¬ W (b.1,b.2,q))
  change (T.card:ℝ) < e * (b.2:ℝ)^2
  have hh := maximal_boxes (box 0 (N*b.2)) T K (fun z => hg (b.1,b.2,z)) he.le
    (by
      intro q hq
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      have hf := mt (hu q hq) hq'
      unfold Light at hf
      push Not at hf
      obtain ⟨r,hr,hv,hs⟩ := hf
      exact ⟨r,hr,hv,hs.le⟩)
  unfold volumeMean amount at hb
  rw [div_le_iff₀ (by positivity : 0 < (b.2:ℝ)^2)] at hb
  have hn' := mul_le_mul_of_nonneg_left hb hc.le
  rw [← mul_assoc,show cap (K+K)*a = e*ε/2 from mul_div_cancel₀ _ hc.ne'] at hn'
  apply lt_of_mul_lt_mul_right _ he.le
  apply lt_of_le_of_lt (hh.trans hn')
  have hp : 0 < e*ε*(b.2:ℝ)^2 := by positivity
  linarith only [hp]

theorem light_of_limit {g : Τ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hl : ∀ a : ℝ, 0 < a → ∀ᶠ b in nested, volumeMean N g b ≤ a)
    (J K : ℕ) (he : 0 < ε) : ∀ᶠ x in typical J, Light N K g ε x :=
  typical_from_light J K N he (fun a ha => ⟨g,hg,hl a ha,.of_forall fun _ _ _ h => h⟩)

end Sweep

end FourLines.FiniteRank
end
end SourceVitali

section SourceRareBoxes

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {q : Index} {R m : ℕ}

theorem shift_sum_bound {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hm : 0 < m) (hr : m ≤ R) :
    ∑ p ∈ box q R, rectShift g m p ≤ ∑ z ∈ box q (2*R), g z := by
  let c := ∑ z ∈ box q (2*R), g z
  have hc (i j : ℕ) (hi : i ∈ range m) (hj : j ∈ range m) :
      ∑ p ∈ box q R, g (((i:ℤ),(j:ℤ))+p) ≤ c := by
    let d := ((i:ℤ),(j:ℤ))
    rw [← sum_image (f := g) (show Set.InjOn (d+·) ↑(box q R) from
      fun _ _ _ _ h => add_left_cancel h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hg _)
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [mem_box] at hp ⊢
    rw [mem_range] at hi hj
    simp only [d,Prod.fst_add,Prod.snd_add]
    omega
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  simp only [rectShift,rectangle,signed,if_true,expect_eq_sum_div_card,card_range]
  rw [← sum_div,sum_comm,div_le_iff₀ hp]
  change _ ≤ c * m
  have he : c*m = ∑ _ ∈ range m, c := by simp [mul_comm]
  rw [he]
  apply sum_le_sum
  intro j hj
  rw [← sum_div,sum_comm,div_le_iff₀ hp]
  rw [he]
  exact sum_le_sum fun i hi => hc i j hi hj

theorem shift_lower {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z) (hb : 0 < b)
    (hm : 0 < m) (hr : m ≤ R)
    (hl : ∑ p ∈ box q R, |rectShift g m p - b| ≤ b/2*(R:ℝ)^2) :
    b/2*(R:ℝ)^2 ≤ ∑ z ∈ box q (2*R), g z := by
  have hc : (R:ℝ)^2 ≤ ((box q R).card:ℝ) := by
    rw [card_box]
    push_cast
    gcongr
    linarith
  have hh := sum_le_sum (s := box q R) (fun p _ => neg_le_abs (rectShift g m p - b))
  rw [sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_trans _ (shift_sum_bound hg hm hr)
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hc hb.le]

theorem root_rare (s : Survey P G U (rootView ν)) (J K N : ℕ)
    (he : 0 < ε) :
    ∀ᶠ x in typical J, Light N K (fun y => gate (B.bad G (ν y.2.1) y.2.2)) ε x := by
  refine light_of_limit (fun _ => gate_nonneg _) (fun a ha => ?_) J K he
  exact nested_global.eventually (((s.small N).eventually (gt_mem_nhds ha)).mono fun _ h => h.le)

theorem shifted_density {g : Index → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hb : 0 < b) (hh : Homogeneous g b) (J : ℕ) :
    ∀ᶠ x in typical J, ∀ R : ℕ, x.1 ≤ R → R ≤ x.2.1 →
      b/2*(R:ℝ)^2 ≤ ∑ z ∈ box x.2.2 (2*R), g z := by
  refine typical_from_light J 1 (J+1) (half_pos hb) (fun a ha => ?_)
  obtain ⟨e,he,hc⟩ := eps_bound ha (8*((↑(J+1:ℕ) : ℝ)+1)^2)
  obtain ⟨m,hm,d,hd,hd'⟩ := hh.2 e he
  refine ⟨fun x => |rectShift g m x.2.2 - b|,fun _ => abs_nonneg _,?_,?_⟩
  · filter_upwards [nested_global.eventually
      ((rect_upper (fun _ => abs_nonneg _) hd' hd.le he (J+1)).filter_mono U_le),
      nested_global.eventually ((eventually_gt_atTop 0).filter_mono U_le)] with u h₁ hu
    unfold volumeMean amount
    rw [div_le_iff₀ (by positivity : 0 < (u.2:ℝ)^2)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  filter_upwards [nested_local.eventually (eventually_ge_atTop m)] with u hu
  intro q hq h R hR hR'
  have hr : m ≤ R := hu.trans hR
  apply shift_lower hg hb hm hr
  have hs : box q (1*R) ⊆ box 0 ((J+1)*u.2) := by
    intro z hz
    refine box_mono ?_ (mem_box_add hz hq)
    rw [add_mul]
    omega
  simpa only [one_mul] using h R (hm.trans_le hr) hs

end Sweep

end FourLines.FiniteRank
end
end SourceRareBoxes

section SourceSliders

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {q z : Index} {R n : ℕ}

def green (ν : ℕ → ℕ) (G : Schedule D.tests) (v : B.Decoration d)
    (f : Row d) (n : ℕ) (z : Index) :=
  markedTag D v f z ∧ ¬ B.bad G (ν n) z

def pool (g : Index → Prop) (q : Index) (R : ℕ) :=
  (box q (2*R)).filter g

theorem mem_pool {g : Index → Prop} :
    z ∈ pool g q R ↔ z ∈ box q (2*R) ∧ g z := mem_filter

theorem pool_mono {g : Index → Prop} {R' : ℕ} (h : R ≤ R') :
    pool g q R ⊆ pool g q R' := fun _ hz =>
  mem_pool.mpr ⟨box_mono (Nat.mul_le_mul_left _ h) (mem_pool.mp hz).1,(mem_pool.mp hz).2⟩

theorem pool_lower {g h : Index → Prop} {C : ℝ}
    (ht : b * (R:ℝ)^2 ≤ ∑ z ∈ box q (2*R), gate (g z))
    (hf : ∑ z ∈ box q (2*R), gate (h z) ≤ C * (R:ℝ)^2) :
    (b-C)*(R:ℝ)^2 ≤ ((pool (fun z => g z ∧ ¬h z) q R).card:ℝ) := by
  rw [pool,← gate_sum,sub_mul]
  apply (sub_le_sub ht hf).trans
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  by_cases hh : h z
  · rw [gate_of hh]
    exact (sub_nonpos.mpr (gate_le _)).trans (gate_nonneg _)
  simp [hh,gate_of_not]

def Plentiful (g : Index → Prop) (b : ℝ) (x : Τ) :=
  ∀ R : ℕ, x.1 ≤ R → R ≤ x.2.1 → b*(R:ℝ)^2 ≤ ((pool g x.2.2 R).card:ℝ)

theorem plentiful_typical (h : MinimalBlock G v f H) (s : Survey P G U (rootView ν))
    (J : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in typical J, Plentiful (green ν G v f x.2.1) b x := by
  obtain ⟨c,hc,hh⟩ := h.tag_density P
  refine ⟨c/2 - c/4,by linarith,?_⟩
  filter_upwards [shifted_density (fun _ => gate_nonneg _) hc hh J,typical_center J,
    (typical_local J).eventually (eventually_gt_atTop 0),
    root_rare s J 2 (J+2) (by positivity : 0 < c/4)] with x hx hq ht hu
  intro R hl hr
  apply pool_lower (hx R hl hr)
  apply hu R (ht.trans_le hl)
  intro z hz
  apply box_mono _ (mem_box_add hz hq)
  rw [add_mul]
  omega

theorem green_live {z : Index} (h : green ν G v f n z)
    (P : B.Physical D) (i : Fin 4) :
    B.live D (B.atRole (B.lookup z) i) :=
  P.good.chosen_live (markedTag_active h.1).2 i

def tooth (B : Rooted S) (i : Fin 4) (z : Index) := B.atRole (B.lookup z) i

theorem tooth_tag (h : Block D v f H) (hz : markedTag D v f z) (i : Fin 4) :
    f (v (tooth B i z)) = 1 :=
  (h.2.1 _ (markedTag_active hz).2 i 0).trans hz.2

theorem tooth_active {w : View} (P : B.Physical D) (hz : markedTag D v f z)
    (hb : ¬B.bad G w.j z) (hq : z ∈ box w.q (K*w.R)) (i : Fin 4) :
    tooth B i z ∈ w.active G B K := by
  obtain ⟨he,hp⟩ := markedTag_active hz
  exact mem_active.mpr ⟨P.good.chosen_live hp _,⟨B.lookup z,i⟩,rfl,
    mem_nodes.mpr (by rw [he]; exact hq),by rw [he]; exact hb⟩

end Sweep

end FourLines.FiniteRank
end
end SourceSliders

section SourceAllScales

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

def AllScales (P : B.Physical D) :=
  ∀ J K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, ∀ R ≥ x.1, P.Accurate x.2.2 R K ε

theorem AllScales.localAccuracy (h : AllScales P) : LocalAccuracy P :=
  fun K J e he => (h J K e he).mono fun _ hx => hx _ le_rfl

theorem allScales_of_rich (h : B.Rich G) :
    ∃ P : B.Physical D, P.Geometry ∧ AllScales P := by
  obtain ⟨A⟩ := h.anchor
  obtain ⟨Y⟩ := B.drawing A
  obtain ⟨C⟩ := Y.chart A
  refine ⟨Y.physical C,Y.geometry C,fun J K ε he => ?_⟩
  apply A.localCenters (fun q T => ∀ R ≥ T, (Y.physical C).Accurate q R K ε) _ J
  intro q R hr
  by_contra ht
  have hh : ∀ᶠ n in U, ∃ t ≥ R n, ¬ (Y.physical C).Accurate (q n) t K ε := by
    filter_upwards [Ultrafilter.eventually_not.mpr ht] with n hn
    push Not at hn
    exact hn
  let T (n : ℕ) := Classical.epsilon (fun t => R n ≤ t ∧
    ¬ (Y.physical C).Accurate (q n) t K ε)
  have hh' : ∀ᶠ n in U, R n ≤ T n ∧ ¬ (Y.physical C).Accurate (q n) (T n) K ε :=
    hh.mono fun _ hn => Classical.epsilon_spec hn
  obtain ⟨_,hn,ha⟩ := (hh'.and (Y.prepared_accurate C
    (hr.larger (hh'.mono fun _ hn => hn.1)) K he)).exists
  exact hn.2 ha

theorem offset_le {p : B.Node} {w : View} (hr : 0 < w.R)
    (hp : p.val ∈ box w.q (2*w.R)) (h : P.Accurate w.q w.R 2 1) (i : Fin 4) :
    |w.off P (B.atRole p i)| ≤ (1+L)*reach P.A 2 := by
  have ht := norm_sub_norm_le (w.site P p) (w.pos P p)
  have hu : ‖w.pos P p‖ ≤ ‖P.A.toContinuousLinearMap‖ * (↑(2:ℕ) : ℝ) := rank_bound hr hp
  have hk : ‖w.site P p‖ ≤ reach P.A 2 := by
    have hh : ‖w.site P p - w.pos P p‖ ≤ 1 :=
      (norm_le_l1 _).trans (h.site p (.inl hp))
    unfold reach
    linarith only [ht,hh,hu]
  have he := w.site_incident P (B.incident_at p i)
  rw [← sub_eq_iff_eq_add'.mpr he,add_mul,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ((snd_le _).trans hk)
    (mul_le_mul (B.slope_bound _) ((fst_le _).trans hk) (abs_nonneg _) (S.patch 0).L_pos.le)

theorem transverse_bound {m h m' h' : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hm : |m| ≤ L) (hs : a ≤ |m - m'|) (hh : |h| ≤ C) (hh' : |h'| ≤ C) :
    l1 (Transverse.hit m h m' h') ≤ (1+L)*((C+C)/a)+C := by
  let x := (h'-h)/(m-m')
  have hx : |x| ≤ (C+C)/a := by
    rw [show x = _ from rfl,abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hh' hh))
      (abs_nonneg _)).trans (div_le_div_of_nonneg_left
        (add_nonneg ((abs_nonneg _).trans hh) ((abs_nonneg _).trans hh)) ha hs)
  change |x| + |m*x+h| ≤ _
  rw [add_mul,one_mul,add_assoc]
  refine add_le_add hx ((abs_add_le ..).trans (add_le_add ?_ hh))
  rw [abs_mul]
  exact mul_le_mul hm hx (abs_nonneg _) hL.le

end Sweep

end FourLines.FiniteRank
end
end SourceAllScales

section SourceClusters

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q : Index}

def Nearby (P : B.Physical D) (K : ℕ) (q : Index) (R : ℕ) :=
  ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
    (∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident l.val p) →
    (∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident j.val p) →
    P.assign l.val j.val ∈ box q (K*R)

theorem nearby_typical (hp : AllScales P) (J : ℕ) :
    ∃ K : ℕ, ∀ᶠ x in typical J, ∀ R ≥ x.1, Nearby P K x.2.2 R := by
  let c := (1+L)*reach P.A 2
  let d := (1+L)*((c+c)/a)+c
  refine ⟨aperture P.A (d+1),?_⟩
  filter_upwards [hp J 2 1 one_pos,hp J ⌈d⌉₊ 1 one_pos,
    (typical_local J).eventually (eventually_gt_atTop 0)] with x hx hy ht
  intro R hr l j hlj hl hj
  let w : View := ⟨x.2.2,R,0⟩
  have hR := ht.trans_le hr
  have hoff (l : Live B D) (hl : ∃ p : B.Node, p.val ∈ box x.2.2 (2*R) ∧ B.incident l.val p) :
      |w.height P l| ≤ c := by
    obtain ⟨p,hp',i,hi⟩ := hl
    unfold View.height
    rw [← hi]
    exact offset_le (w := w) hR hp' (hx R hr) i
  have hb : l1 (pairPoint w P l j) ≤ d :=
    transverse_bound (S.patch 0).pos (S.patch 0).L_pos (B.slope_bound _)
      (live_separation hlj) (hoff _ hl) (hoff _ hj)
  rw [pairPoint_eq _ _ hlj] at hb
  have he := (norm_le_l1 _).trans ((hy R hr).pair _ _ hlj (.inr (hb.trans (Nat.le_ceil _))))
  have hn := sub_le_iff_le_add.mp ((norm_sub_norm_le
    (P.scaledRank x.2.2 R (P.assign l.val j.val)) (P.scaledHit x.2.2 R l.val j.val)).trans
    ((norm_sub_rev ..).le.trans he))
  apply scaledRank_le hR
  rw [add_comm]
  exact hn.trans (add_le_add le_rfl ((norm_le_l1 _).trans hb))

def Interior (P : B.Physical D) (J N A m n : ℕ) :=
  2*m ≤ n ∧ ∀ q ∈ box 0 m, ∀ R ≤ 2*m,
    box q (2*R) ⊆ box 0 (N*n) ∧ box q (A*R) ⊆ box 0 (J*n) ∧
    ∀ z ∈ box q (A*R), front P n z = 1

theorem interior (P : B.Physical D) (A : ℕ) (hj : 1 ≤ J) (hn : 1 ≤ N) :
    ∃ u : ℕ, 1 ≤ u ∧ ∀ n : ℕ, 0 < n → Interior P J N A (n/u) n := by
  let h := 2*A+5
  obtain ⟨u,hu⟩ := exists_nat_gt (‖P.A.toContinuousLinearMap‖*(h:ℝ))
  refine ⟨u+h,by unfold h; omega,fun n hpos => ?_⟩
  let m := n/(u+h)
  have he : (u+h)*m ≤ n := Nat.mul_div_le n _
  have hh : h*m ≤ n := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans he
  have hh' : 5*m ≤ n := (Nat.mul_le_mul_right m (by unfold h; omega : 5 ≤ h)).trans hh
  change Interior P J N A m n
  refine ⟨by omega,fun q hq R hr => ?_⟩
  have hR : A*R+m ≤ h*m := by
    unfold h
    have := Nat.mul_le_mul_left A hr
    nlinarith
  refine ⟨fun z hz => box_mono ?_ (mem_box_add hz hq),
    fun z hz => box_mono (hR.trans (hh.trans (Nat.le_mul_of_pos_left n hj))) (mem_box_add hz hq),?_⟩
  · exact le_trans (by omega : 2*R+m ≤ n) (Nat.le_mul_of_pos_left _ hn)
  intro z hz
  have hz' := box_mono hR (mem_box_add hz hq)
  apply cutoff_one
  have hz'' : ‖indexReal (z-0)‖ ≤ ((h*m:ℕ):ℝ) := index_le.mpr hz'
  rw [Physical.scaledRank,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (P.A.toContinuousLinearMap.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left hz'' (norm_nonneg _)).trans
  rw [Nat.cast_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg m)).trans
  have h' : (u:ℝ)*m ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right m (Nat.le_add_right u h)).trans he
  exact h'.trans (by linarith)

end Sweep

end FourLines.FiniteRank
end
end SourceClusters

section SourcePairCost

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

def opposed (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (p : Ordered B D) :=
  f (v p.2.val) = 1 ∧ c p.2.val = true ∧ f (v p.1.val) = 1 ∧ c p.1.val = false

def cost (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (p : Ordered B D) :=
  if opposed v f c p then 1/(2*L) else (0 : ℝ)

theorem cost_bound {I : Finset (Live B D)} {p : Ordered B D} (hij : i ≠ j)
    (hp : p ∈ pairSet I i j) :
    0 ≤ cost v f c p ∧ cost v f c p ≤ pairBase p := by
  have ha := (S.patch 0).pos
  have hL := (S.patch 0).L_pos
  unfold cost
  split
  · refine ⟨by positivity,one_div_le_one_div_of_le
      (ha.trans_le (live_separation (pair_diff hij hp))) ?_⟩
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (B.slope_bound _) (B.slope_bound _))
  · exact ⟨le_rfl,pairBase_nonneg p⟩

def shade (G : Schedule D.tests) (K : ℕ) (u : View)
    (v : B.Decoration d) (f : Row d) (c : B.Carrier → Bool) (z : Bool) :=
  (u.population G B K).filter (fun l => f (v l.val) = 1 ∧ c l.val = z)

theorem shade_le (z : Bool) :
    (shade G K u v f c z).card ≤ (u.active G B K).card :=
  (card_filter_le _ _).trans (population_card ..)

theorem shade_minor (z : Bool) :
    (shade G K u v f c (!z)).card ≤ ((tagged v f (u.active G B K)).filter
      fun l => c l ≠ z).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro l hl
  obtain ⟨hp,hf,hc⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_population.mp hp,hf⟩,by simp [hc]⟩

theorem cost_support {p : Ordered B D} (hp : p ∈ pairSet (u.population G B K) i j)
    (ho : opposed v f c p) :
    p ∈ shade G K u v f c false ×ˢ shade G K u v f c true := by
  obtain ⟨hj,hi⟩ := mem_pairSet.mp hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_group.mp hj).1,ho.2.2⟩,
    mem_filter.mpr ⟨(mem_group.mp hi).1,ho.1,ho.2.1⟩⟩

theorem kernel_le (x : Pt) : kernel x ≤ 1 :=
  max_le zero_le_one (by linarith [sq_nonneg x.1,sq_nonneg x.2])

theorem cost_small {x : Τ} {z : Bool}
    (ht : 0 < x.1) (hC : 0 < C) (he : 0 < ε)
    (hc : (((moving η x).active G B K).card:ℝ) ≤ C*x.1)
    (hz : (((tagged v f ((moving η x).active G B K)).filter fun l => c l ≠ z).card:ℝ) ≤
      (ε*(2*L)/C)*x.1) (i j : Fin 4) :
    localSum P (pairLoc P) (localPairs η G B K i j) (fun _ => cost v f c) x ≤ ε := by
  let I := localPairs η G B K i j x
  let A := shade G K (moving η x) v f c
  have hx : (0:ℝ) < x.1 := by exact_mod_cast ht
  have hL := (S.patch 0).L_pos
  have hc' (b) : ((A b).card:ℝ) ≤ C*x.1 := (Nat.cast_le.mpr (shade_le b)).trans hc
  have hz' : ((A (!z)).card:ℝ) ≤ (ε*(2*L)/C)*x.1 :=
    (Nat.cast_le.mpr (shade_minor z)).trans hz
  have hprod : ((A false).card:ℝ) * ((A true).card:ℝ) ≤ (ε*(2*L)/C*x.1)*(C*x.1) := by
    cases z
    · rw [mul_comm]
      exact mul_le_mul hz' (hc' false) (by positivity) (by positivity)
    · exact mul_le_mul hz' (hc' true) (by positivity) (by positivity)
  have hsub : I.filter (opposed v f c) ⊆ A false ×ˢ A true :=
    fun p hp => cost_support (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hcard : ((I.filter (opposed v f c)).card:ℝ) ≤ (ε*(2*L)/C*x.1)*(C*x.1) := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [card_product,Nat.cast_mul]
    exact hprod
  unfold localSum
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ p ∈ I, if opposed v f c p then 1/(2*L) else (0 : ℝ) := by
      apply sum_le_sum
      intro p _
      exact mul_le_of_le_one_left (show 0 ≤ cost v f c p by unfold cost; split <;> positivity)
        (kernel_le _)
    _ = ((I.filter (opposed v f c)).card:ℝ)*(1/(2*L)) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/(2*L))).trans
      (by field_simp; exact le_rfl)

def lowCost (η : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (K : ℕ)
    (M : ℝ) (b : ℕ → ℕ) (ε : ℝ) (x : Τ) :=
  ∀ c ∈ colors M P v H (b x.1), ∀ i j : Fin 4,
    localSum P (pairLoc P) (localPairs η G B K i j) (fun _ => cost v f c) x ≤ ε

theorem lowCost_typical (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G (typical J) (moving η)) (hM : 1 ≤ M) (K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, lowCost η G P v f H K M b ε x := by
  obtain ⟨b,hb⟩ := h.minorities hS s hM K
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨C,hC,hc⟩ := s.count Z K
  refine ⟨b,fun ε he => ?_⟩
  have hL := (S.patch 0).L_pos
  filter_upwards [s.pos,hc,hb (ε*(2*L)/C) (by positivity)] with x ht hu hx
  intro c hc'
  obtain ⟨z,hz⟩ := hx c hc'
  exact cost_small ht hC he hu hz

end Sweep

end FourLines.FiniteRank
end
end SourcePairCost

section SourceUncovered

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

def debt (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (N : ℕ) (i j : Fin 4)
    (c : B.Carrier → Bool) :=
  covered P (pairLoc P) (largePairs ν G B N i j) (fun _ => cost v f c)

def Frugal (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (N : ℕ)
    (M : ℝ) (b : ℕ → ℕ) (J K : ℕ) (ε : ℝ) (x : Τ) :=
  ∀ i j : Fin 4, i ≠ j → ∀ c ∈ colors M P v H (b x.1),
    Light J K (debt ν G P v f N i j c) ε x

theorem frugal_typical (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (hM : 1 ≤ M) (hj : aperture P.A 4 ≤ J) (hn : J+1 ≤ N) (hk : aperture P.A 1 ≤ K) :
    ∃ b : ℕ → ℕ, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in typical J, Frugal ν G P v f H N M b J A ε x := by
  obtain ⟨b,hb⟩ := lowCost_typical h hS u hM K
  obtain ⟨Z⟩ := P.good.routing
  refine ⟨b,fun A ε he => ?_⟩
  obtain ⟨e,he',hc⟩ := eps_bound (half_pos he) (cap A)
  unfold Frugal
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun _ h => (h hij).elim
  have hm := pair_mass s u Z (P.measured h.data.measured) (hj.trans (by omega)) hk
    (s.includes K hn η) hij
  let ok := lowCost η G P v f H K M b e
  let w := overhead P (pairLoc P) (largePairs ν G B N i j) (localPairs η G B K i j)
    ok pairBase
  have hw : ∀ x, 0 ≤ w x := fun _ => overhead_nn fun _ _ => pairBase_nonneg _
  filter_upwards [light_of_limit hw (fun _ => overhead_small hm hj (hb e he')) J A
    (half_pos he)] with x hx
  intro _ c hcol r hr hs
  have hh (q : Index) : debt ν G P v f N i j c (x.1,x.2.1,q) ≤ w (x.1,x.2.1,q)+e :=
    cost_upper (fun _ hp => cost_bound hij hp) he'.le (fun hu _ => hu c hcol i j)
  apply (sum_le_sum (fun q _ => hh q)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc' := mul_le_mul_of_nonneg_right (box_card_le A hr x.2.2) he'.le
  linarith only [hx r hr hs,hc',mul_le_mul_of_nonneg_right hc (sq_nonneg (r:ℝ))]

end Sweep

end FourLines.FiniteRank
end
end SourceUncovered

section SourceReverseCost

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q : Index}

theorem micro_lower {Z : Finset Index} (n : ℕ)
    (hz : box p (aperture P.A 1*m) ⊆ Z) :
    massAt P m ≤ (∑ z ∈ Z, micro P (m,n,z) p) / (m:ℝ)^2 := by
  let V := box 0 (aperture P.A 1*m)
  have he : ∑ i ∈ V, kernel (P.scaledRank 0 m i) =
      ∑ z ∈ V.image (fun i => p-i), micro P (m,n,z) p := by
    rw [sum_image]
    · simp only [micro,Physical.scaledRank,sub_zero,sub_sub_cancel]
    exact fun _ _ _ _ h => sub_right_inj.mp h
  unfold massAt
  rw [he]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernel_nonneg _)
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  apply hz
  rw [mem_box_comm,← index_le,sub_sub_cancel]
  rw [← index_le,sub_zero] at hi
  exact hi

def gain (P : B.Physical D) := κ P / 2 * (1/(2*L))

theorem gain_pos (P : B.Physical D) : 0 < gain P := by
  have := κ_pos P
  have := (S.patch 0).L_pos
  unfold gain
  positivity

theorem debt_lower {Z : Finset Index} {I : Finset (Ordered B D)}
    (hij : i ≠ j) (hm : κ P / 2 ≤ massAt P m)
    (hi : I ⊆ largePairs ν G B N i j n) (ho : ∀ p ∈ I, opposed v f c p)
    (hf : ∀ p ∈ I, front P n (pairLoc P p) = 1)
    (hz : ∀ p ∈ I, box (pairLoc P p) (aperture P.A 1*m) ⊆ Z) :
    (I.card:ℝ) * gain P ≤ ∑ z ∈ Z, debt ν G P v f N i j c (m,n,z) := by
  unfold debt covered localSum
  dsimp only
  rw [← sum_div,sum_comm,sum_div,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi ?_)
  · apply sum_le_sum
    intro p hp
    rw [← sum_mul,← div_mul_eq_mul_div,hf p hp,one_mul,cost,if_pos (ho p hp)]
    exact mul_le_mul_of_nonneg_right (hm.trans (micro_lower n (hz p hp)))
      (by have := (S.patch 0).L_pos; positivity)
  intro p hp _
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (kernel_nonneg _)
    (mul_nonneg (cutoff_nonneg _) (cost_bound hij hp).1)) (sq_nonneg _)

end Sweep

end FourLines.FiniteRank
end
end SourceReverseCost

section SourceTooth

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

def width (L : ℝ) : ℝ := ((2*stepBound L 2 2+1 : ℕ):ℝ)
theorem width_pos (L : ℝ) : 0 < width L := by unfold width; positivity

theorem tooth_count (Z : B.Routing) (hr : 0 < R)
    (hx : ∀ z ∈ X, z ∈ box q (2*R) ∧ markedTag D v f z) (i : Fin 4)
    {I : Finset B.Carrier} (hi : ∀ z ∈ X, tooth B i z ∈ I) :
    (X.card:ℝ) ≤ width L*R*I.card := by
  let w : View := ⟨q,R,0⟩
  have hh : X.card ≤ ((2*stepBound L 2 2+1)*R)*I.card := by
    refine card_le_mul_card_image_of_maps_to hi _ fun l _ => ?_
    apply le_trans _ (through_card (w := w) Z l hr 2)
    apply card_le_card_of_injOn B.lookup
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hq,hz'⟩ := hx z hz
      exact mem_through.mpr ⟨mem_nodes.mpr (by rw [(markedTag_active hz').1]; exact hq),i,he⟩
    intro x h y k he
    have hu := congrArg Subtype.val he
    rw [(markedTag_active (hx x (mem_filter.mp h).1).2).1,
      (markedTag_active (hx y (mem_filter.mp k).1).2).1] at hu
    exact hu
  unfold width
  exact_mod_cast hh

def seen (D : S.Data) (B : Rooted S) (i : Fin 4) (X : Finset Index) :=
  (X.image (tooth B i)).subtype (B.live D)

theorem mem_seen {l : Live B D} :
    l ∈ seen D B i X ↔ ∃ z ∈ X, tooth B i z = l.val :=
  mem_subtype.trans mem_image

theorem seen_count (P : B.Physical D) (hr : 0 < R)
    (hx : ∀ z ∈ X, z ∈ box q (2*R) ∧ markedTag D v f z) (i : Fin 4)
    (hX : ε * (R:ℝ)^2 ≤ X.card) :
    ε/width L * R ≤ ((seen D B i X).card:ℝ) := by
  obtain ⟨Z⟩ := P.good.routing
  have hh := tooth_count Z hr hx i (I := X.image (tooth B i))
    (fun z hz => mem_image_of_mem _ hz)
  have he : ∀ l ∈ X.image (tooth B i), B.live D l := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact P.good.chosen_live (markedTag_active (hx _ hz).2).2 _
  rw [seen,card_subtype,filter_true_of_mem he]
  apply le_of_mul_le_mul_left _ (mul_pos (width_pos L) (by positivity : 0 < (R:ℝ)))
  rw [show width L * (R:ℝ)*(ε/width L * R) = ε * (R:ℝ)^2 from by
    have := width_pos L; field_simp]
  exact hX.trans hh

def votes (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (i : Fin 4) (a : Bool) :=
  X.filter fun z => c (tooth B i z) = a

theorem vote_total (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (i : Fin 4)
    (z : Bool) :
    ((votes B c X i z).card:ℝ) + ((votes B c X i (!z)).card:ℝ) = X.card := by
  rw [← Nat.cast_add,votes,votes]
  have hh : (fun p => c (tooth B i p) = !z) = (fun p => ¬c (tooth B i p) = z) := by
    funext p
    cases z <;> simp
  have he : (X.filter fun p => c (tooth B i p) = !z) =
      (X.filter fun p => ¬c (tooth B i p) = z) :=
    filter_congr (fun p _ => Iff.of_eq (congrFun hh p))
  rw [he]
  exact congrArg Nat.cast (card_filter_add_card_filter_not _)

def NoSplit (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (t : ℝ) :=
  ∀ i j : Fin 4, i ≠ j → t ≤ (votes B c X i true).card → t ≤ (votes B c X j false).card → False

def Dominates (B : Rooted S) (c : B.Carrier → Bool) (X : Finset Index) (z : Bool) (t : ℝ) :=
  ∀ i : Fin 4, ((votes B c X i (!z)).card:ℝ) ≤ t

end Sweep

end FourLines.FiniteRank
end
end SourceTooth

section SourceFootprint

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

variable {T₀ : ℕ}

def supporters (D : S.Data) (B : Rooted S) (c : B.Carrier → Bool)
    (X : Finset Index) (i : Fin 4) (z : Bool) :=
  seen D B i (votes B c X i z)

theorem support_enough (P : B.Physical D)
    (hx : X = pool (green ν G v f n) q R) (hr : 0 < R)
    (hv : ε*(R:ℝ)^2 ≤ (votes B c X i a₁).card) :
    ε/width L * R ≤ ((supporters D B c X i a₁).card:ℝ) := by
  subst X
  refine seen_count (D := D) (v := v) (f := f) (q := q) P hr ?_ i hv
  intro z hz
  obtain ⟨hl,hh,_⟩ := mem_pool.mp (mem_filter.mp hz).1
  exact ⟨hl,hh⟩

theorem support_info (P : B.Physical D) (hb : Block D v f H)
    (hx : X = pool (green ν G v f n) q R) (hz : box q (2*R) ⊆ box 0 (N*n))
    {l : Live B D} (hl : l ∈ supporters D B c X i a₁) :
    l ∈ group ((rootView ν n).population G B N) i ∧
    (f (v l.val) = 1 ∧ c l.val = a₁) ∧
    ∃ p : B.Node, p.val ∈ box q (2*R) ∧ B.incident l.val p := by
  subst X
  obtain ⟨p,hp,he⟩ := mem_seen.mp hl
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_pool.mp hp
  refine ⟨mem_group.mpr ⟨mem_population.mpr ?_,?_⟩,?_,?_⟩
  · rw [← he]
    exact tooth_active (w := rootView ν n) P h₂ h₃ (hz h₁) i
  · rw [← he,tooth,B.role_at]
  · rw [← he]
    exact ⟨tooth_tag hb h₂ i,hc⟩
  · exact ⟨B.lookup p,by rw [(markedTag_active h₂).1]; exact h₁,i,he⟩

def toll (P : B.Physical D) (ε : ℝ) := (ε/width L)^2 * gain P / 2

theorem toll_pos (P : B.Physical D) (he : 0 < ε) : 0 < toll P ε := by
  have := gain_pos P
  have := width_pos L
  unfold toll
  positivity

theorem no_split (hb : Block D v f H)
    (hx : X = pool (green ν G v f n) q R)
    (hi : Interior P J N (aperture P.A 1+K) m n) (hq : q ∈ box 0 m)
    (hnear : Nearby P K q R) (hT : κ P / 2 ≤ massAt P T₀)
    (hr : 0 < R) (h₁ : T₀ ≤ R) (h₂ : R ≤ 2*m) (he : 0 < ε)
    (hcost : ∀ i j : Fin 4, i ≠ j →
      Light J (aperture P.A 1+K) (debt ν G P v f N i j c) (toll P ε) (T₀,n,q)) :
    NoSplit B c X (ε*(R:ℝ)^2) := by
  intro i j hij hu hv
  let I := supporters D B c X j false ×ˢ supporters D B c X i true
  let Z := box q ((aperture P.A 1+K)*R)
  obtain ⟨hbig,hs,hfr⟩ := hi.2 q hq R h₂
  have hinfo (p : Ordered B D) (hp : p ∈ I) :
      p ∈ largePairs ν G B N i j n ∧ opposed v f c p ∧ pairLoc P p ∈ box q (K*R) := by
    obtain ⟨h₃,h₄⟩ := mem_product.mp hp
    obtain ⟨hl,hl',hl''⟩ := support_info P hb hx hbig h₄
    obtain ⟨hk,hk',hk''⟩ := support_info P hb hx hbig h₃
    have hh := mem_pairSet.mpr ⟨hk,hl⟩
    exact ⟨hh,⟨hl'.1,hl'.2,hk'⟩,hnear _ _ (pair_diff hij hh) hl'' hk''⟩
  have hl := debt_lower (Z := Z) hij hT (I := I) (ν := ν) (G := G) (N := N) (n := n)
    (fun p hp => (hinfo p hp).1) (fun p hp => (hinfo p hp).2.1)
    (fun p hp => hfr _ (box_mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (hinfo p hp).2.2))
    (fun p hp z hz => by
      unfold Z
      rw [add_mul]
      exact box_mono (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) le_rfl)
        (mem_box_add hz (hinfo p hp).2.2))
  have hh := hl.trans (hcost i j hij R hr hs)
  have hw := width_pos L
  have hg := gain_pos P
  have hcard : (ε/width L * R)^2 ≤ (I.card:ℝ) := by
    unfold I
    rw [sq,card_product,Nat.cast_mul]
    exact mul_le_mul (support_enough P hx hr hv) (support_enough P hx hr hu)
      (by positivity) (by positivity)
  have hh' := (mul_le_mul_of_nonneg_right hcard hg.le).trans hh
  have hpos : 0 < (ε/width L * R)^2 * gain P := by positivity
  change _ ≤ (ε/width L)^2 * gain P / 2 * (R:ℝ)^2 at hh'
  linarith only [hh',hpos]

end Sweep

end FourLines.FiniteRank
end
end SourceFootprint

section SourcePolarize

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

theorem NoSplit.other (h : NoSplit B c X t) (hij : i ≠ j)
    (hi : t ≤ (votes B c X i a₁).card) : ((votes B c X j (!a₁)).card:ℝ) ≤ t := by
  apply le_of_not_ge
  cases a₁
  · intro hj
    exact h j i hij.symm hj hi
  exact h i j hij hi

theorem NoSplit.dominates (h : NoSplit B c X t) (hx : 2*t ≤ X.card) :
    ∃ z, Dominates B c X z t := by
  obtain ⟨z,hz⟩ : ∃ z, t ≤ (votes B c X 0 z).card := by
    by_cases hz : t ≤ (votes B c X 0 false).card
    · exact ⟨false,hz⟩
    have he := vote_total B c X 0 false
    simp only [Bool.not_false] at he
    exact ⟨true,by linarith only [hx,hz,he]⟩
  refine ⟨z,fun i => ?_⟩
  by_cases hi : (0 : Fin 4) = i
  · subst i
    have hh := h.other (by decide : (0 : Fin 4) ≠ 1) hz
    exact h.other (by decide : (1 : Fin 4) ≠ 0)
      (by linarith only [hx,hh,vote_total B c X 1 z])
  exact h.other hi hz

theorem Dominates.agree {a₂ : Bool} (h₁ : Dominates B c X a₁ t)
    (h₂ : Dominates B c Y' a₂ b) (h : X ⊆ Y') (hx : t+b < X.card) :
    a₁ = a₂ := by
  by_contra hn
  have he : (!a₂) = a₁ := by cases a₁ <;> cases a₂ <;> simp_all
  have hh : ((votes B c X 0 a₁).card:ℝ) ≤ b := by
    rw [← he]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans (h₂ 0)
  linarith only [h₁ 0,hx,hh,vote_total B c X 0 a₁]

variable {g : Index → Prop} {T₀ : ℕ}

def Steady (B : Rooted S) (c : B.Carrier → Bool) (g : Index → Prop) (q : Index)
    (T₀ m : ℕ) (b : ℝ) :=
  ∀ R : ℕ, T₀ ≤ R → R ≤ 2*m →
    b*(R:ℝ)^2 ≤ (pool g q R).card ∧ NoSplit B c (pool g q R) (b/16*(R:ℝ)^2)

theorem Steady.some (h : Steady B c g q T₀ m b) (hb : 0 < b)
    (hl : T₀ ≤ R) (hr : R ≤ 2*m) :
    ∃ z, Dominates B c (pool g q R) z (b/16*(R:ℝ)^2) := by
  obtain ⟨hx,hh⟩ := h R hl hr
  apply hh.dominates
  have hnn := mul_nonneg hb.le (sq_nonneg (R:ℝ))
  linarith only [hx,hnn]

theorem overlap_limit (hb : 0 < b) (hr : 0 < R) (hm : m ≤ 2*R)
    (hx : b*(R:ℝ)^2 ≤ X.card) :
    b/16*(R:ℝ)^2 + b/16*(m:ℝ)^2 < X.card := by
  have hn : (m:ℝ)^2 ≤ (2*(R:ℝ))^2 := by gcongr; exact_mod_cast hm
  have hp : 0 < b*(R:ℝ)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hn hb.le,hx,hp]

theorem Steady.extend (h : Steady B c g q T₀ m b) (hb : 0 < b) (ht : 0 < T₀)
    (hd : Dominates B c (pool g q T₀) a₁ (b/16*(T₀:ℝ)^2))
    (hl : T₀ ≤ R) (hr : R ≤ 2*m) :
    Dominates B c (pool g q R) a₁ (b/16*(R:ℝ)^2) := by
  induction R,hl using Nat.le_induction with
  | base => exact hd
  | succ k hk ih =>
    obtain ⟨z,hz⟩ := h.some hb (by omega : T₀ ≤ k+1) hr
    have he := (ih (by omega)).agree hz (pool_mono (Nat.le_succ k))
      (overlap_limit hb (by omega) (by omega) (h k hk (by omega)).1)
    exact he.symm ▸ hz

theorem Steady.same {p q : Index}
    (h : Steady B c g q T₀ m b)
    (hq : q ∈ box 0 m) (hp : p ∈ box 0 m) (hb : 0 < b)
    (ht : 0 < T₀) (hm : T₀ ≤ m)
    (hd : Dominates B c (pool g p (2*m)) a₁ (b/16*(↑(2*m:ℕ):ℝ)^2)) :
    Dominates B c (pool g q T₀) a₁ (b/16*(T₀:ℝ)^2) := by
  obtain ⟨z,hz⟩ := h.some hb (le_refl _) (by omega)
  have hs : pool g q m ⊆ pool g p (2*m) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_pool.mp hx
    refine mem_pool.mpr ⟨?_,hx'⟩
    exact box_mono (by omega) (mem_box_add hx (mem_box_add hq (mem_box_comm.mp hp)))
  have he := (h.extend hb ht hz hm (by omega)).agree hd hs
    (overlap_limit hb (by omega) le_rfl (h m hm (by omega)).1)
  exact he ▸ hz

end Sweep

end FourLines.FiniteRank
end
end SourcePolarize

section SourceMajorities

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

variable {T₀ U₀ : ℕ} {j₀ : ℕ → ℕ}

def Center (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (U₀ : ℕ) (M b : ℝ)
    (j₀ : ℕ → ℕ) (x : Τ) :=
  0 < x.1 ∧ x.1 ≤ x.2.1 / U₀ ∧
  b*(x.1:ℝ)^2 ≤ (pool (green ν G v f x.2.1) x.2.2 x.1).card ∧
  (x.2.2 ∈ box 0 (x.2.1/U₀) → ∀ c ∈ colors M P v H (j₀ x.1),
    Steady B c (green ν G v f x.2.1) x.2.2 x.1 (x.2.1 / U₀) b)

theorem centers_typical (h : MinimalBlock G v f H) (hS : Setting S k r)
    (hp : AllScales P) (s : Survey P G U (rootView ν))
    (u : Survey P G (typical J) (moving η))
    (hM : 1 ≤ M) (hj : aperture P.A 4 ≤ J) (hj' : 1 ≤ J) :
    ∃ b : ℝ, 0 < b ∧ ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∃ j₀ : ℕ → ℕ,
      ∀ᶠ x in typical J, Center ν G P v f H U₀ M b j₀ x := by
  obtain ⟨b,hb,hx⟩ := plentiful_typical h s J
  obtain ⟨K,hK⟩ := nearby_typical hp J
  let A := aperture P.A 1+K
  obtain ⟨U₀,h₀,hU⟩ := interior P A hj' (show 1 ≤ J+1 by omega)
  obtain ⟨j₀,hj₀⟩ := frugal_typical h hS s u hM hj (le_refl _) (le_refl _)
  have he : 0 < b/16 := by positivity
  have hh : ∀ᶠ t in nested, t.1 ≤ t.2/U₀ :=
    eventually_curry_iff.mpr (.of_forall fun t =>
      (eventually_ge_atTop t).filter_mono ((Nat.tendsto_div_const_atTop
        (show U₀ ≠ 0 by omega)).mono_left U_le))
  refine ⟨b,hb,U₀,h₀,j₀,?_⟩
  filter_upwards [hx,hK,hj₀ A _ (toll_pos P he),nested_typical J hh,
    (typical_global J).eventually ((eventually_gt_atTop 0).filter_mono U_le),
    (typical_local J).eventually (eventually_gt_atTop 0),
    (typical_local J).eventually ((mass_limit P).eventually
      (lt_mem_nhds (half_lt_self (κ_pos P))))] with x hx' hK' hc hm hn ht hmass
  have hi := hU _ hn
  have ht' : x.1 ≤ x.2.1 := hm.trans (Nat.div_le_self _ _)
  refine ⟨ht,hm,hx' _ le_rfl ht',?_⟩
  intro hq c hcol R hR hR'
  refine ⟨hx' R hR (hR'.trans hi.1),?_⟩
  exact no_split h.block rfl hi hq (hK' R hR) hmass.le (ht.trans_le hR) hR hR' he
    (fun i j hij => hc _ _ hij c hcol)

theorem common_vote (hb : 0 < b) (hc : c ∈ colors M P v H (j₀ T₀)) :
    ∃ z, ∀ q ∈ box 0 (n/U₀), Center ν G P v f H U₀ M b j₀ (T₀,n,q) →
      Dominates B c (pool (green ν G v f n) q T₀) z (b/16*(T₀:ℝ)^2) := by
  by_cases hh : ∃ q ∈ box 0 (n/U₀), Center ν G P v f H U₀ M b j₀ (T₀,n,q)
  · obtain ⟨p,hp,ht,hm,_,hh⟩ := hh
    change T₀ ≤ n/U₀ at hm
    obtain ⟨z,hz⟩ := (hh hp c hc).some hb (show T₀ ≤ 2*(n/U₀) by omega) le_rfl
    exact ⟨z,fun q hq h => (h.2.2.2 hq c hc).same hq hp hb ht hm hz⟩
  exact ⟨true,fun q hq h => (hh ⟨q,hq,h⟩).elim⟩

end Sweep

end FourLines.FiniteRank
end
end SourceMajorities

section SourceRational

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

abbrev Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E ≃ₗ[ℝ] TabCoord E

abbrev Idx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (finrank ℝ E)

def Rational (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) :=
  ∀ i, C x i ∈ K

def Ray (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) :=
  ∃ t : ℝ, t ≠ 0 ∧ Rational K C (t • x)

theorem table_field (j : ℕ) :
    ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ ∀ u ∈ algebraicTable j, u ∈ K := by
  let L : Set ℝ := ↑(algebraicTable j)
  let K := IntermediateField.adjoin ℚ L
  let : Finite L := inferInstanceAs (Finite ↥(algebraicTable j))
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    fun u hu => (algebraicTable_alg j u hu).isIntegral
  exact ⟨K,NumberField.mk,fun _ hu => IntermediateField.subset_adjoin ℚ L hu⟩

theorem projection (K : IntermediateField ℚ ℝ) :
    ∃ g : ℝ →ₗ[K] K, ∀ u : K, g u = u := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap K ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun x y h => Subtype.ext h))
  exact ⟨g,fun u => DFunLike.congr_fun hg u⟩

def takeK (K : IntermediateField ℚ ℝ) := (projection K).choose

@[simp] theorem takeK_coe (x : K) : takeK K x = x := (projection K).choose_spec x

theorem coe_takeK {u : ℝ} (hu : u ∈ K) : (takeK K u : ℝ) = u :=
  congrArg Subtype.val (takeK_coe (⟨u,hu⟩ : K))

theorem takeK_eq {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) :
    takeK K u = takeK K v ↔ u = v :=
  ⟨fun h => by rw [← coe_takeK hu,← coe_takeK hv,h],congrArg _⟩

theorem takeK_mul {u : ℝ} (hu : u ∈ K) (v : ℝ) :
    takeK K (u*v) = takeK K u * takeK K v := by
  have hh := map_smul (takeK K) (⟨u,hu⟩ : K) v
  change takeK K (u*v) = (⟨u,hu⟩ : K) * takeK K v at hh
  exact hh.trans (congrArg (· * takeK K v) (takeK_coe (⟨u,hu⟩ : K)).symm)

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

theorem rational_table (h : ∀ a ∈ U, a ∈ K)
    (hu : ∀ i, C u i ∈ U) : Rational K C u := fun i => h _ (hu i)

theorem Rational.smul (h : Rational K C u) (ha : a ∈ K) : Rational K C (a • u) := by
  intro i
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact K.mul_mem ha (h _)

theorem Rational.sum {ι : Type*} {z : ι → E} {I : Finset ι}
    (h : ∀ i ∈ I, Rational K C (z i)) : Rational K C (∑ i ∈ I, z i) := by
  intro j
  rw [map_sum,Finset.sum_apply]
  exact K.sum_mem fun i hi => h i hi j

theorem exists_entry (C : Chart E) (hu : u ≠ 0) : ∃ i, C u i ≠ 0 := by
  by_contra! h
  exact hu (C.injective (by rw [map_zero]; exact funext h))

theorem Rational.factor (hu : u ≠ 0) (h : Rational K C u)
    (ha : Rational K C (a • u)) : a ∈ K := by
  obtain ⟨i,hi⟩ := exists_entry C hu
  have hh := ha i
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at hh
  simpa only [mul_div_cancel_right₀ _ hi] using K.div_mem hh (h i)

theorem projected {ι : Type*} {z : ι → E} {I : Finset ι}
    (h : ∀ i ∈ I, Rational K C (z i)) (hu : Rational K C u)
    {r : ι → ℝ} (he : u = ∑ i ∈ I, r i • z i) :
    u = ∑ i ∈ I, (takeK K (r i) : ℝ) • z i := by
  apply C.injective
  funext j
  have hh := congrArg (fun x => takeK K (C x j)) he
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at hh ⊢
  rw [← coe_takeK (hu j),hh]
  rw [show (↑(∑ i ∈ I, takeK K (r i * C (z i) j)) : ℝ) =
    ∑ i ∈ I, (takeK K (r i * C (z i) j):ℝ) from map_sum K.val _ _]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm (r i),takeK_mul (h i hi j)]
  change (takeK K (C (z i) j):ℝ) * (takeK K (r i):ℝ) = _
  rw [coe_takeK (h i hi j),mul_comm]

theorem Rational.coord {ι : Type*} [Fintype ι] {B : Basis ι ℝ E}
    (h : Rational K C u) (hb : ∀ i, Rational K C (B i)) (i : ι) :
    B.equivFun u i ∈ K := by
  have hp := projected (I := univ) (fun j _ => hb j) h (B.sum_equivFun u).symm
  have he : u = B.equivFun.symm (fun j => (takeK K (B.equivFun u j) : ℝ)) := by
    rw [Basis.equivFun_symm_apply]
    exact hp
  have hh := congrFun (B.equivFun.eq_symm_apply.mp he) i
  exact hh.symm ▸ (takeK K (B.equivFun u i)).property

theorem pair_rational {z : E} (hu : Rational K C u) (hw : Rational K C w)
    (hz : Rational K C z) (he : z = a • u + b • w)
    (hi : ∀ c d : ℝ, z = c • u + d • w → c = a ∧ d = b) : a ∈ K ∧ b ∈ K := by
  have hp := projected (I := univ) (z := fun s : Bool => if s then u else w)
    (r := fun s : Bool => if s then a else b)
    (by intro s _; cases s <;> simp [hu,hw]) hz (by simpa [Fintype.sum_bool] using he)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at hp
  obtain ⟨ha,hb⟩ := hi _ _ hp
  exact ⟨ha ▸ (takeK K a).property,hb ▸ (takeK K b).property⟩

end Atlas

end FourLines.FiniteRank
end
end SourceRational

section SourceInterpolate

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {ι : Type*} [Fintype ι] {B : Basis (Idx E) ℝ E}

def solve (W : ι → TabCoord E) (y : TabCoord E) : ι → ℝ :=
  Classical.epsilon (fun v => y = ∑ i, v i • W i)

def arrangements (ι : Type*) [Fintype ι] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Finset ℝ) : Finset ℝ :=
  let Z : Finset (TabCoord E) := Fintype.piFinset (fun _ => U)
  let W : Finset (ι → TabCoord E) := Fintype.piFinset (fun _ => Z)
  W.biUnion fun A => Z.biUnion fun y => univ.image (solve (E := E) A y)

theorem entries {r : ι → ℝ} {y : ι → E} (h : ∀ i j, C (y i) j ∈ U)
    (hu : ∀ j, C u j ∈ U) (he : u = ∑ i, r i • y i)
    (hi : ∀ a : ι → ℝ, u = ∑ i, a i • y i → a = r) (i : ι) :
    r i ∈ arrangements ι E U := by
  let W : ι → TabCoord E := fun i => C (y i)
  have he' (a : ι → ℝ) : C u = ∑ i, a i • W i ↔ u = ∑ i, a i • y i := by
    rw [← C.injective.eq_iff (a := u) (b := ∑ i, a i • y i)]
    simp only [map_sum,map_smul,W]
  have hs : solve (E := E) W (C u) = r :=
    hi _ ((he' _).mp (Classical.epsilon_spec (p := fun v : ι → ℝ => C u = ∑ i, v i • W i)
      ⟨r,(he' r).mpr he⟩))
  exact mem_biUnion.mpr ⟨W,Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mpr (h k)),
    mem_biUnion.mpr ⟨C u,Fintype.mem_piFinset.mpr hu,mem_image.mpr ⟨i,mem_univ _,congrFun hs i⟩⟩⟩

def cache (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Finset ℝ) :=
  let V := insert (0:ℝ) (insert 1 U)
  V ∪ arrangements (Idx E) E V ∪ arrangements Bool E V

theorem mem_cache (h : a ∈ U) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    a ∈ cache E U := mem_union_left _ (mem_union_left _ (mem_insert_of_mem
      (mem_insert_of_mem h)))

theorem basis_cache (h : ∀ i j, C (B i) j ∈ U) (hu : ∀ j, C u j ∈ insert 0 (insert 1 U))
    (i : Idx E) : B.equivFun u i ∈ cache E U := by
  refine mem_union_left _ (mem_union_right _ ?_)
  refine entries (C := C) (y := B) (fun j k => mem_insert_of_mem (mem_insert_of_mem (h j k)))
    hu (B.sum_equivFun u).symm ?_ i
  intro a ha
  have he : u = B.equivFun.symm a := by rw [Basis.equivFun_symm_apply]; exact ha
  exact (B.equivFun.eq_symm_apply.mp he).symm

theorem pair_cache {z : E} (hu : ∀ j, C u j ∈ U) (hw : ∀ j, C w j ∈ U)
    (hz : ∀ j, C z j ∈ U) (he : z = a • u + b • w)
    (hi : ∀ c d : ℝ, z = c • u + d • w → c = a ∧ d = b) :
    a ∈ cache E U ∧ b ∈ cache E U := by
  let r := fun s : Bool => if s then a else b
  let y := fun s : Bool => if s then u else w
  have hh (i : Bool) : r i ∈ cache E U := by
    refine mem_union_right _ (entries (C := C) (u := z) (r := r) (y := y) ?_ ?_ ?_ ?_ i)
    · intro i j
      refine mem_insert_of_mem (mem_insert_of_mem ?_)
      cases i
      · exact hw j
      exact hu j
    · exact fun j => mem_insert_of_mem (mem_insert_of_mem (hz j))
    · simpa [r,y,Fintype.sum_bool] using he
    intro f hf
    rw [Fintype.sum_bool] at hf
    obtain ⟨ha,hb⟩ := hi _ _ hf
    ext z
    cases z
    · exact hb
    exact ha
  exact ⟨hh true,hh false⟩

end Atlas

end FourLines.FiniteRank
end
end SourceInterpolate

section SourcePrimes

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

def sizeAt (v : AbsoluteValue K ℝ) (x : ℝ) : ℝ := v (takeK K x)

theorem sizeAt_nn (v : AbsoluteValue K ℝ) (a : ℝ) : 0 ≤ sizeAt v a := v.nonneg _

@[simp] theorem sizeAt_zero (v : AbsoluteValue K ℝ) : sizeAt v 0 = 0 := by
  simp [sizeAt]

@[simp] theorem sizeAt_one (v : AbsoluteValue K ℝ) : sizeAt v 1 = 1 := by
  have hh : takeK K 1 = 1 := takeK_coe (1 : K)
  simp [sizeAt,hh]

theorem takeK_ne (ha : a ∈ K) (hn : a ≠ 0) : takeK K a ≠ 0 := by
  intro he
  apply hn
  rw [← coe_takeK ha,he]
  rfl

theorem sizeAt_pos (v : AbsoluteValue K ℝ) (ha : a ∈ K) (hn : a ≠ 0) :
    0 < sizeAt v a := v.pos (takeK_ne ha hn)

theorem sizeAt_mul (v : AbsoluteValue K ℝ) (ha : a ∈ K) (b : ℝ) :
    sizeAt v (a*b) = sizeAt v a * sizeAt v b := by
  rw [sizeAt,takeK_mul ha,map_mul]; rfl

structure Clean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Finset ℝ) (v : AbsoluteValue K ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  above : ∀ a ∈ cache E U, a ∈ K → sizeAt v a ≤ M
  below : ∀ a ∈ cache E U, a ∈ K → a ≠ 0 → 1 ≤ M * sizeAt v a
  total : ∀ (f : Idx E → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) →
    v (∑ i, f i) ≤ M * b

theorem Clean.pos (h : Clean E U v M) : 0 < M := one_pos.trans_le h.one

theorem Clean.unit (h : Clean E U v 1) (ha : a ∈ cache E U) (hk : a ∈ K) (hn : a ≠ 0) :
    sizeAt v a = 1 :=
  le_antisymm (h.above _ ha hk) (by simpa only [one_mul] using h.below _ ha hk hn)

theorem clean_large (v : AbsoluteValue K ℝ) (U : Finset ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ M : ℝ in atTop, Clean E U v M := by
  have hh : ∀ᶠ M : ℝ in atTop, ∀ a ∈ cache E U, sizeAt v a ≤ M ∧ (sizeAt v a)⁻¹ ≤ M :=
    (eventually_all_finset _).mpr fun a _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (finrank ℝ E : ℝ)]
    with M hm hM he
  refine ⟨hM,fun a ha _ => (hm a ha).1,?_,?_⟩
  · intro a ha hk hn
    rw [← div_le_iff₀ (sizeAt_pos v hk hn),one_div]
    exact (hm a ha).2
  intro f b hb hf
  apply (v.sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hf i)).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,Idx,Fintype.card_fin] using
    (mul_le_mul_of_nonneg_right he hb)

variable [NumberField K]

theorem good_places (K : IntermediateField ℚ ℝ) [NumberField K] (U : Finset ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S → Clean E U v.val 1 := by
  have hh : ∀ᶠ v : FinitePlace K in cofinite, ∀ a ∈ cache E U,
      a ∈ K → a ≠ 0 → sizeAt v.val a = 1 := by
    refine (eventually_all_finset _).mpr fun a _ => ?_
    by_cases h : a ∈ K ∧ a ≠ 0
    · have he : ∀ᶠ v : FinitePlace K in cofinite, v (takeK K a) = 1 :=
        FinitePlace.hasFiniteMulSupport (takeK_ne h.1 h.2)
      exact he.mono fun _ hv _ _ => hv
    exact .of_forall fun _ ha hn => (h ⟨ha,hn⟩).elim
  have hS := eventually_cofinite.mp hh
  refine ⟨hS.toFinset,fun v hv => ?_⟩
  have hh' : ∀ a ∈ cache E U, a ∈ K → a ≠ 0 → sizeAt v.val a = 1 :=
    Classical.byContradiction fun h => hv (hS.mem_toFinset.mpr h)
  refine ⟨le_rfl,?_,fun a ha hk hn => by rw [hh' a ha hk hn,one_mul],?_⟩
  · intro a ha hk
    by_cases hn : a = 0
    · simp [hn]
    exact (hh' a ha hk hn).le
  intro f b hb hf
  rw [one_mul]
  have hna : IsNonarchimedean v.val := v.add_le
  rcases (univ : Finset (Idx E)).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,map_zero]
    exact hb
  exact (hna.apply_sum_le_sup he).trans (sup'_le he _ fun i _ => hf i)

end Atlas

end FourLines.FiniteRank
end
end SourcePrimes

section SourceFFrame

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

def budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  (finrank ℝ E : ℝ) + 1

theorem one_budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    1 ≤ budget E := by unfold budget; simp

theorem basis_on [FiniteDimensional ℝ E] (h : SpansOn X x) (hs : ∀ i ∈ X, s i ≠ 0) :
    ∃ B : Basis (Idx E) ℝ E, ∀ j, ∃ l ∈ X, B j = s l • x l := by
  have hh := h.inj (g := (Subtype.val : X → α)) (fun l hl => ⟨⟨l,hl⟩,rfl⟩)
  obtain ⟨B,hB⟩ := basis_in_range (span_rescaled hh
    (s := fun l => s l.val) (fun l => hs _ l.property))
  exact ⟨B,fun j => by
    obtain ⟨l,hl⟩ := hB j
    exact ⟨l.val,l.property,hl⟩⟩

theorem avoids (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card) (B : Basis (Idx E) ℝ E) :
    ∃ l ∈ X, ∀ i, B.equivFun (x l) i ≠ 0 := by
  by_contra! h
  let T (i : Idx E) := X.filter fun l => B.coord i (x l) = 0
  have he : X ⊆ univ.biUnion T := by
    intro l hl
    obtain ⟨i,hi⟩ := h l hl
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hl,hi⟩⟩
  have hi (i : Idx E) : ((T i).card:ℝ) ≤ t := by
    have hh : B.coord i ≠ 0 := by
      intro hz
      have hh : B.equivFun (B i) i = 0 := DFunLike.congr_fun hz (B i)
      simp [Basis.equivFun_self] at hh
    exact (hx _ hh).le
  have hl := (Nat.cast_le (α := ℝ)).mpr ((card_le_card he).trans card_biUnion_le)
  rw [Nat.cast_sum] at hl
  have hp := hl.trans (sum_le_sum (fun i _ => hi i))
  simp only [sum_const,card_univ,nsmul_eq_mul,Idx,Fintype.card_fin] at hp
  unfold budget at hc
  linarith only [hp,hc,ht]

theorem frame_on [FiniteDimensional ℝ E] (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card) (hs : ∀ i ∈ X, s i ≠ 0) :
    ∃ B : Basis (Idx E) ℝ E, (∀ j, ∃ l ∈ X, B j = s l • x l) ∧
      ∃ l ∈ X, ∀ j, B.equivFun (s l • x l) j ≠ 0 := by
  have hh := hx.spans ((le_mul_of_one_le_left ht.le (one_budget E)).trans hc.le)
  obtain ⟨B,hb⟩ := basis_on hh hs
  obtain ⟨l,hl,h⟩ := avoids hx ht hc B
  exact ⟨B,hb,l,hl,fun j => by
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (hs l hl) (h _)⟩

theorem choose_ray (h : ∀ i ∈ X, Ray K C (x i)) :
    ∃ s : α → ℝ, (∀ i ∈ X, s i ≠ 0) ∧ ∀ i ∈ X, Rational K C (s i • x i) := by
  unfold Ray at h
  choose! s hs hs' using h
  exact ⟨s,hs,hs'⟩

def Listed (U : Finset ℝ) (C : Chart E) (x : α → E) (X : Finset α) (s : α → ℝ) :=
  (∀ i ∈ X, s i ≠ 0) ∧ ∀ l ∈ X, ∀ i, C (s l • x l) i ∈ U

theorem choose_list (h : HasTable U x X) :
    ∃ (C : Chart E) (s : α → ℝ), Listed U C x X s := by
  obtain ⟨C,h⟩ := h
  unfold Uses at h
  choose! s hs h₁ using h
  exact ⟨C,s,hs,h₁⟩

theorem Listed.rays (h : Listed U C x X s) (hU : ∀ a ∈ U, a ∈ K) :
    ∀ i ∈ X, Ray K C (x i) :=
  fun i hi => ⟨s i,h.1 _ hi,rational_table hU (h.2 _ hi)⟩

end Atlas

end FourLines.FiniteRank
end
end SourceFFrame

section SourceRelations

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {B : Basis (Idx E) ℝ E}

def shifted (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ} (hr : ∀ i, r i ≠ 0) :=
  B.unitsSMul fun i => Units.mk0 _ (hr i)

theorem shifted_apply (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ}
    (hr : ∀ i, r i ≠ 0) (i : Idx E) : shifted B hr i = r i • B i := by
  rw [shifted,Basis.unitsSMul_apply]
  rfl

theorem shifted_coord (B : Basis (Idx E) ℝ E) {r : Idx E → ℝ}
    (hr : ∀ i, r i ≠ 0) (u : E) (a : ℝ) (i : Idx E) :
    (shifted B hr).equivFun (a • u) i = a * B.equivFun u i / r i := by
  have he : a • u = (shifted B hr).equivFun.symm
      (fun i => a * B.equivFun u i / r i) := by
    rw [Basis.equivFun_symm_apply]
    calc
      _ = ∑ i, a • B.equivFun u i • B i := by rw [← Finset.smul_sum,B.sum_equivFun]
      _ = _ := sum_congr rfl fun j _ => by
        rw [shifted_apply,smul_smul,smul_smul,div_mul_cancel₀ _ (hr j)]
  exact congrFun ((shifted B hr).equivFun.eq_symm_apply.mp he) i

theorem rational_iff (hb : ∀ i, Rational K C (B i)) :
    Rational K C u ↔ ∀ i, B.equivFun u i ∈ K := by
  refine ⟨fun h => h.coord hb,fun h => ?_⟩
  have hh := Rational.sum (I := univ) (fun i _ => (hb i).smul (h i))
  rwa [B.sum_equivFun] at hh

def Match (K : IntermediateField ℚ ℝ) (C D : Chart E) (a : ℝ) :=
  a ≠ 0 ∧ ∀ u, Rational K C u ↔ Rational K D (a • u)

theorem Match.refl (K : IntermediateField ℚ ℝ) (C : Chart E) : Match K C C 1 :=
  ⟨one_ne_zero,fun _ => by rw [one_smul]⟩

theorem Match.symm (h : Match K C D a) : Match K D C a⁻¹ := by
  refine ⟨inv_ne_zero h.1,fun v => ?_⟩
  rw [h.2,smul_inv_smul₀ h.1]

theorem Match.trans (h : Match K C D a) (h' : Match K D A b) : Match K C A (b*a) :=
  ⟨mul_ne_zero h'.1 h.1,fun v => by rw [h.2,h'.2,mul_smul]⟩

theorem Match.ray (h : Match K C D a) (hu : Ray K C u) : Ray K D u := by
  obtain ⟨t,ht,hu⟩ := hu
  exact ⟨a*t,mul_ne_zero h.1 ht,by rw [mul_smul]; exact (h.2 _).mp hu⟩

theorem Ray.smul (h : Ray K C u) (ha : a ≠ 0) : Ray K C (a • u) := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t/a,div_ne_zero ht ha,by rw [smul_smul,div_mul_cancel₀ _ ha]; exact hu⟩

theorem match_of_basis (hc : ∀ i, Rational K C (B i))
    (ha : a ≠ 0) (hd : ∀ i, Rational K D (a • B i)) : Match K C D a := by
  let hr : ∀ _ : Idx E, a ≠ 0 := fun _ => ha
  have hd' : ∀ i, Rational K D (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact hd i
  refine ⟨ha,fun v => ?_⟩
  rw [rational_iff hc,rational_iff hd']
  simp only [shifted_coord,mul_div_cancel_left₀ _ ha]

theorem match_of_frame (hc : ∀ i, Rational K C (B i)) (hd : ∀ i, Ray K D (B i))
    (hu : Rational K C u) (hn : ∀ i, B.equivFun u i ≠ 0) (hv : Ray K D u) :
    ∃ a : ℝ, Match K C D a := by
  unfold Ray at hd
  choose r hr h using hd
  obtain ⟨a,ha,hu'⟩ := hv
  refine ⟨a,match_of_basis hc ha ?_⟩
  have hh : ∀ i, Rational K D (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact h i
  intro i
  have he := hu'.coord hh i
  rw [shifted_coord] at he
  have hdiv : a/r i ∈ K := by
    have := K.div_mem he (hu.coord hc i)
    rwa [div_right_comm,mul_div_cancel_right₀ _ (hn i)] at this
  have hz := (h i).smul hdiv
  rwa [smul_smul,div_mul_cancel₀ _ (hr i)] at hz

end Atlas

end FourLines.FiniteRank
end
end SourceRelations

section SourceArch

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

def peak {ι : Type*} [Fintype ι] (g : ι → ℝ) :=
  (insert (0:ℝ) (univ.image g)).max' (insert_nonempty ..)

theorem peak_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) : 0 ≤ peak g :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_peak {ι : Type*} [Fintype ι] (g : ι → ℝ) (i : ι) : g i ≤ peak g :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem g (mem_univ i)))

theorem peak_le {ι : Type*} [Fintype ι] {g : ι → ℝ} (hb : 0 ≤ b) (h : ∀ i, g i ≤ b) :
    peak g ≤ b := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h i

theorem peak_mul {ι : Type*} [Fintype ι] (g : ι → ℝ) (ha : 0 ≤ a) :
    peak (fun i => a*g i) = a*peak g := by
  apply le_antisymm (peak_le (mul_nonneg ha (peak_nonneg g))
    (fun i => mul_le_mul_of_nonneg_left (le_peak _ i) ha))
  have he : peak g ∈ insert (0:ℝ) (univ.image g) := max'_mem ..
  rcases mem_insert.mp he with he|he
  · rw [he,mul_zero]
    exact peak_nonneg _
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  rw [← hi]
  exact le_peak (fun i => a*g i) i

def mag (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) :=
  peak fun i => sizeAt v (C u i)

theorem mag_nonneg (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) :
    0 ≤ mag v C u := peak_nonneg _

theorem entry_le (v : AbsoluteValue K ℝ) (C : Chart E) (u : E) (i : Idx E) :
    sizeAt v (C u i) ≤ mag v C u := le_peak (fun i => sizeAt v (C u i)) i

theorem mag_pos (v : AbsoluteValue K ℝ) (h : Rational K C u) (hu : u ≠ 0) :
    0 < mag v C u := by
  obtain ⟨i,hi⟩ := exists_entry C hu
  exact (sizeAt_pos v (h i) hi).trans_le (entry_le ..)

theorem mag_smul (v : AbsoluteValue K ℝ) (C : Chart E) (ha : a ∈ K) (u : E) :
    mag v C (a • u) = sizeAt v a * mag v C u := by
  simp only [mag,map_smul,Pi.smul_apply,smul_eq_mul,sizeAt_mul v ha]
  exact peak_mul _ (sizeAt_nn ..)

theorem Clean.mag_one (h : Clean E U v 1) (hk : Rational K C u)
    (hu : u ≠ 0) (hh : ∀ i, C u i ∈ U) : mag v C u = 1 := by
  refine le_antisymm (peak_le zero_le_one fun i => h.above _ (mem_cache (hh i) E) (hk i)) ?_
  obtain ⟨i,hi⟩ := exists_entry C hu
  exact (h.unit (mem_cache (hh i) E) (hk i) hi).symm.le.trans (entry_le ..)

theorem Clean.combine (h : Clean E U v M) {y : Idx E → E}
    {r : Idx E → ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, r i ∈ K)
    (hc : ∀ i, sizeAt v (r i)*mag v C (y i) ≤ b) :
    mag v C (∑ i, r i • y i) ≤ M*b := by
  refine peak_le (mul_nonneg h.pos.le hb) (fun j => ?_)
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,sizeAt]
  apply h.total _ _ hb
  intro i
  rw [takeK_mul (hr i),map_mul]
  exact (mul_le_mul_of_nonneg_left (entry_le v C _ j) (sizeAt_nn _ _)).trans (hc i)

theorem Clean.eval (h : Clean E U v M)
    (hd : ∀ i j, D (B i) j ∈ U) (hu : ∀ i, D u i ∈ insert 0 (insert 1 U))
    (hc : ∀ i, Rational K C (a • B i)) (hx : Rational K C (a • u)) (ha : a ≠ 0)
    (hb : 0 ≤ b) (hh : ∀ i, mag v C (a • B i) ≤ b) :
    mag v C (a • u) ≤ M^2*b := by
  let hr : ∀ _ : Idx E, a ≠ 0 := fun _ => ha
  have hc' : ∀ i, Rational K C (shifted B hr i) :=
    fun i => by rw [shifted_apply]; exact hc i
  have hr' (i) : B.equivFun u i ∈ K := by
    have := hx.coord hc' i
    rwa [shifted_coord,mul_div_cancel_left₀ _ ha] at this
  have he : a • u = ∑ i, B.equivFun u i • (a • B i) := by
    conv => lhs; rhs; rw [← B.sum_equivFun u]
    rw [Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..
  rw [he,sq,mul_assoc]
  exact h.combine (mul_nonneg h.pos.le hb) hr' fun i =>
    mul_le_mul (h.above _ (basis_cache hd hu i) (hr' i)) (hh i) (mag_nonneg ..) h.pos.le

end Atlas

end FourLines.FiniteRank
end
end SourceArch
