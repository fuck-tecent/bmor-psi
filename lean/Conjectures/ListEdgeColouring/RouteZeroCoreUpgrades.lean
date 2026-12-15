import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.ListEdgeColouring.OrdinaryOptimum
import Conjectures.ListEdgeColouring.RigidStarPattern
import Conjectures.ListEdgeColouring.PerfectOrdinaryClasses
import Conjectures.ListEdgeColouring.JointCompressionAndReturn

namespace ProofRouteZeroCoreUpgrades
private theorem KernelPerfectListLemma : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    ∀ (S : SetE) (Dir : E → E → Prop) (L : Lists),
      (∀ U ⊆ S, U.Nonempty → ∃ K ⊆ U, Match K ∧ ∀ e ∈ U \ K, ∃ f ∈ K, Dir e f) →
      (∀ e ∈ S, (S.filter (fun f => Dir e f)).card + 1 ≤ (L e).card) →
      Sol S L) := by
  classical
  intro V E _ ends
  dsimp only
  intro S Dir L
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    intro hk hl
    rcases Finset.eq_empty_or_nonempty S with hempty | ⟨e₀, he₀⟩
    · exact ⟨fun _ => 0, by simp [hempty]⟩
    have hpos : 0 < (L e₀).card :=
      lt_of_lt_of_le (Nat.succ_pos _) (hl e₀ he₀)
    obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
    -- Take a matching kernel among the edges whose lists contain this colour.
    let U := S.filter (fun e => col ∈ L e)
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have h₀ : e₀ ∈ U := Finset.mem_filter.mpr ⟨he₀, hcol⟩
    obtain ⟨K, hKU, hmatch, habs⟩ := hk U hUS ⟨e₀, h₀⟩
    have hKS : K ⊆ S := fun _ hx => hUS (hKU hx)
    have hne : K.Nonempty := by
      by_cases h : e₀ ∈ K
      · exact ⟨e₀, h⟩
      obtain ⟨f, hf, _⟩ := habs e₀ (Finset.mem_sdiff.mpr ⟨h₀, h⟩)
      exact ⟨f, hf⟩
    let T := S \ K
    have hTS : T ⊆ S := Finset.sdiff_subset
    -- Deleting the colour costs at most one, and whenever it does cost
    -- one the absorbing kernel removes an out-neighbour as well.
    have hsize : ∀ e ∈ T, (T.filter (fun f => Dir e f)).card + 1 ≤
        ((L e).erase col).card := by
      intro e he
      have heS := hTS he
      have hlist := hl e heS
      have hsub := Finset.filter_subset_filter (fun f => Dir e f) hTS
      by_cases hc : col ∈ L e
      · obtain ⟨f, hf, hef⟩ := habs e (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨heS, hc⟩, (Finset.mem_sdiff.mp he).2⟩)
        have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨f, Finset.mem_filter.mpr ⟨hKS hf, hef⟩, fun hm =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hf⟩)
        rw [Finset.card_erase_of_mem hc]
        omega
      · rw [Finset.erase_eq_of_notMem hc]
        exact le_trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1) hlist
    obtain ⟨c, hproper, hfits⟩ := ih T (Finset.sdiff_ssubset hKS hne)
      (fun e => (L e).erase col) (fun U hU => hk U (fun _ h => hTS (hU h))) hsize
    have hrest (e : E) (he : e ∈ S) (hn : e ∉ K) : c e ≠ col ∧ c e ∈ L e :=
      Finset.mem_erase.mp (hfits e (Finset.mem_sdiff.mpr ⟨he, hn⟩))
    -- Put the chosen colour on the kernel and the recursive colouring elsewhere.
    refine ⟨fun e => if e ∈ K then col else c e, ?_, ?_⟩
    · intro e he f hf hadj
      by_cases h : e ∈ K <;> by_cases h' : f ∈ K
      · exact (hmatch e h f h' hadj).elim
      · simpa only [ite_eq_left h, ite_eq_right h'] using (hrest f hf h').1.symm
      · simpa only [ite_eq_right h, ite_eq_left h'] using (hrest e he h).1
      · simpa only [ite_eq_right h, ite_eq_right h'] using hproper e
          (Finset.mem_sdiff.mpr ⟨he, h⟩) f (Finset.mem_sdiff.mpr ⟨hf, h'⟩) hadj
    · intro e he
      by_cases h : e ∈ K
      · simpa only [ite_eq_left h] using (Finset.mem_filter.mp (hKU h)).2
      · simpa only [ite_eq_right h] using (hrest e he h).2
end ProofRouteZeroCoreUpgrades

namespace ProofRouteZeroCoreUpgrades
open Finset

private theorem GaleShapleyLineKernel : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    (Loop → ∀ (S : SetE) (p : V → Bool) (c : Color),
      (∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v) →
      Proper S c →
      let Dir : E → E → Prop := fun e f =>
        e ≠ f ∧
        ((∃ u, u ∈ ends e ∧ u ∈ ends f ∧ p u = true ∧ c e < c f) ∨
         (∃ v, v ∈ ends e ∧ v ∈ ends f ∧ p v = false ∧ c f < c e))
      (∀ U ⊆ S, U.Nonempty → ∃ K ⊆ U, Match K ∧ ∀ e ∈ U \ K, ∃ f ∈ K, Dir e f) ∧
      (∀ e ∈ S, (S.filter (fun f => Dir e f)).card + 1 ≤ (S.image c).card))) := by
  classical
  intro V E _ ends SetE Color Loop Adj Proper Match _ S p c hbi hpr Dir
  have uniqueSide {e : E} (he : e ∈ S) {u v : V}
      (hu : u ∈ ends e) (hv : v ∈ ends e) (h : p u = p v) : u = v := by
    by_contra hne
    exact hbi e he u hu v hv hne h
  let left : E → E → Prop := fun e f =>
    ∃ u, u ∈ ends e ∧ u ∈ ends f ∧ p u = true ∧ c e < c f
  let right : E → E → Prop := fun e f =>
    ∃ v, v ∈ ends e ∧ v ∈ ends f ∧ p v = false ∧ c f < c e
  have orient {e f : E} (h : left e f ∨ right e f) : Dir e f := by
    refine ⟨?_,h⟩
    intro he
    subst f
    rcases h with ⟨_,_,_,_,hlt⟩|⟨_,_,_,_,hlt⟩ <;> exact (lt_irrefl _) hlt
  constructor
  · intro U hUS _
    let beaten : Finset E → E → Prop := fun X f => ∃ g ∈ X, right f g
    let valid : Finset E → Prop := fun X => ∀ e ∈ X, ∀ f ∈ U, left e f → beaten X f
    let candidates := U.powerset.filter valid
    have hn : candidates.Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
      intro e he
      exact (notMem_empty e he).elim
    obtain ⟨X,hX,hmax⟩ := candidates.exists_max_image card hn
    obtain ⟨hx,hval⟩ := mem_filter.mp hX
    have hxu : X ⊆ U := mem_powerset.mp hx
    have addProposal {e : E} (he : e ∈ U) (h : ∀ f ∈ U, left e f → beaten X f) :
        e ∈ X := by
      by_contra hne
      have hi : insert e X ∈ candidates := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hxu),?_⟩
        intro i hi f hf hif
        have hb : beaten X f := by
          rcases mem_insert.mp hi with rfl|hx'
          · exact h f hf hif
          · exact hval i hx' f hf hif
        obtain ⟨g,hg,hfg⟩ := hb
        exact ⟨g,mem_insert_of_mem hg,hfg⟩
      have hh := hmax _ hi
      rw [card_insert_of_notMem hne] at hh
      omega
    let K := X.filter fun e => ¬beaten X e
    have hku : K ⊆ U := fun e he => hxu (mem_filter.mp he).1
    refine ⟨K,hku,?_,?_⟩
    · intro e he f hf hadj
      obtain ⟨hex,hbe⟩ := mem_filter.mp he
      obtain ⟨hfx,hbf⟩ := mem_filter.mp hf
      have heu := hku he
      have hfu := hku hf
      have hne := hpr e (hUS heu) f (hUS hfu) hadj
      obtain ⟨_,u,hue,huf⟩ := hadj
      cases hu : p u with
      | false =>
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · exact hbf ⟨e,hex,u,huf,hue,hu,hlt⟩
        · exact hbe ⟨f,hfx,u,hue,huf,hu,hlt⟩
      | true =>
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · exact hbf (hval e hex f hfu ⟨u,hue,huf,hu,hlt⟩)
        · exact hbe (hval f hfx e heu ⟨u,huf,hue,hu,hlt⟩)
    · intro e he
      obtain ⟨heu,hne⟩ := mem_sdiff.mp he
      by_cases hb : beaten X e
      · let better := X.filter (right e)
        obtain ⟨f,hf,hmin⟩ := better.exists_min_image c (by
          obtain ⟨g,hg,heg⟩ := hb
          exact ⟨g,mem_filter.mpr ⟨hg,heg⟩⟩)
        obtain ⟨hfx,hef⟩ := mem_filter.mp hf
        refine ⟨f,mem_filter.mpr ⟨hfx,?_⟩,orient (Or.inr hef)⟩
        obtain ⟨u,hue,huf,hu,hlt⟩ := hef
        rintro ⟨g,hg,v,hvf,hvg,hv,hlt'⟩
        have huv := uniqueSide (hUS (hxu hfx)) huf hvf (hu.trans hv.symm)
        subst v
        exact hlt'.not_ge (hmin g (mem_filter.mpr ⟨hg,u,hue,hvg,hu,lt_trans hlt' hlt⟩))
      · let available := U.filter fun f => left e f ∧ ¬beaten X f
        have hne' : available.Nonempty := by
          by_contra hem
          refine hne (mem_filter.mpr ⟨addProposal heu ?_,hb⟩)
          intro f hf hef
          by_contra hbf
          exact hem ⟨f,mem_filter.mpr ⟨hf,hef,hbf⟩⟩
        obtain ⟨f,hf,hmax'⟩ := available.exists_max_image c hne'
        obtain ⟨hfu,hef,hbf⟩ := mem_filter.mp hf
        refine ⟨f,mem_filter.mpr ⟨addProposal hfu ?_,hbf⟩,orient (Or.inl hef)⟩
        obtain ⟨u,hue,huf,hu,hlt⟩ := hef
        rintro g hg ⟨v,hvf,hvg,hv,hlt'⟩
        have huv := uniqueSide (hUS hfu) huf hvf (hu.trans hv.symm)
        subst v
        by_contra hbg
        exact hlt'.not_ge (hmax' g (mem_filter.mpr ⟨hg,⟨u,hue,hvg,hu,lt_trans hlt hlt'⟩,hbg⟩))
  · intro e he
    let out := S.filter (fun f => Dir e f)
    have hno : e ∉ out := fun h => (mem_filter.mp h).2.1 rfl
    have hs : insert e out ⊆ S := insert_subset he (filter_subset _ _)
    have diff {f : E} (hf : f ∈ out) : c e ≠ c f := by
      obtain ⟨_,_,hd⟩ := mem_filter.mp hf
      rcases hd with ⟨_,_,_,_,hl⟩|⟨_,_,_,_,hl⟩
      · exact hl.ne
      · exact hl.ne'
    have hinj : Set.InjOn c ↑(insert e out) := by
      intro f hf g hg heq
      rcases mem_insert.mp hf with rfl|hf
      · rcases mem_insert.mp hg with rfl|hg
        · rfl
        · exact (diff hg heq).elim
      rcases mem_insert.mp hg with rfl|hg
      · exact (diff hf heq.symm).elim
      obtain ⟨hfs,_,hdf⟩ := mem_filter.mp hf
      obtain ⟨hgs,_,hdg⟩ := mem_filter.mp hg
      by_contra hfg
      refine hpr f hfs g hgs ⟨hfg,?_⟩ heq
      rcases hdf with ⟨u,hue,huf,hu,hlt⟩|⟨u,hue,huf,hu,hlt⟩ <;>
        rcases hdg with ⟨v,hve,hvg,hv,hlt'⟩|⟨v,hve,hvg,hv,hlt'⟩
      · have huv := uniqueSide he hue hve (hu.trans hv.symm)
        subst v
        exact ⟨u,huf,hvg⟩
      · exact (hlt.not_ge (heq ▸ hlt'.le)).elim
      · exact (hlt'.not_ge (heq ▸ hlt.le)).elim
      · have huv := uniqueSide he hue hve (hu.trans hv.symm)
        subst v
        exact ⟨u,huf,hvg⟩
    rw [← card_insert_of_notMem hno]
    exact card_le_card_of_injOn c (fun f hf => mem_image_of_mem _ (hs hf)) hinj
end ProofRouteZeroCoreUpgrades

namespace ProofRouteZeroCoreUpgrades
private theorem KonigBipartiteIndex : (
by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    (Loop → ∀ (S : SetE) (k : ℕ), Bip S → DegBound S k → Plain S k)
) := by
  classical
  intro V E _ ends SetE Color Loop Adj Proper Plain Star DegBound Bip hloop S k hb hd
  obtain ⟨p, hp⟩ := hb
  suffices ∃ c, Proper S c ∧ ∀ f ∈ S, c f < k by
    obtain ⟨c, hc, hc'⟩ := this
    refine ⟨c, hc, ?_⟩
    rw [← Finset.card_range k]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hc' f hf)
  change Finset E at S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by intro e he; exact (Finset.notMem_empty _ he).elim,
      by intro e he; exact (Finset.notMem_empty _ he).elim⟩
  | @insert e T he ih =>
    have sub : T ⊆ insert e T := Finset.subset_insert _ _
    have subStar (v : V) : Star T v ⊆ Star (insert e T) v :=
      Finset.filter_subset_filter _ sub
    obtain ⟨c,hc,hbound⟩ := ih (fun v => (Finset.card_le_card (subStar v)).trans (hd v))
      (fun f hf => hp f (sub hf))
    obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective (ends e)
    change s(x, y) = ends e at hxy
    have hne : x ≠ y := by
      intro heq
      apply hloop e
      rw [← hxy, Sym2.mk_isDiag_iff]
      exact heq
    have hx : x ∈ ends e := hxy ▸ Sym2.mem_mk_left x y
    have hy : y ∈ ends e := hxy ▸ Sym2.mem_mk_right x y
    have hpne := hp e (Finset.mem_insert_self _ _) x hx y hy hne
    have missing (v : V) (hv : v ∈ ends e) :
        ∃ a : ℕ, a < k ∧ ∀ f ∈ T, v ∈ ends f → c f ≠ a := by
      have hlt : Star T v ⊂ Star (insert e T) v := by
        refine ⟨subStar v, ?_⟩
        intro h
        exact he (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self _ _, hv⟩))).1
      have hcard : ((Star T v).image c).card < (Finset.range k).card := by
        rw [Finset.card_range]
        exact lt_of_le_of_lt Finset.card_image_le
          ((Finset.card_lt_card hlt).trans_le (hd v))
      obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨a, Finset.mem_range.mp ha, ?_⟩
      intro f hf hvf hf'
      exact hna (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩, hf'⟩)
    obtain ⟨a,ha,hxa⟩ := missing x hx
    obtain ⟨b,hb,hyb⟩ := missing y hy
    -- Direct the two colours in opposite directions across the bipartition.
    let out (v : V) : ℕ := if p v = p x then a else b
    let step (u v : V) : Prop := ∃ f ∈ T, u ≠ v ∧ u ∈ ends f ∧ v ∈ ends f ∧ c f = out u
    have sinkx (v : V) : ¬step x v := by
      rintro ⟨f, hf, -, hxf, -, h⟩
      exact hxa f hf hxf (by simpa [out] using h)
    have sinky (v : V) : ¬step y v := by
      rintro ⟨f, hf, -, hyf, -, h⟩
      exact hyb f hf hyf (by simpa [out, hpne.symm] using h)
    have unique {u v w : V} (huv : step u v) (huw : step u w) : v = w := by
      obtain ⟨f,hf,huv,huf,hvf,cf⟩ := huv
      obtain ⟨g,hg,huw,hug,hwg,cg⟩ := huw
      have hfg : f = g := by
        by_contra hn
        exact hc f hf g hg ⟨hn,u,huf,hug⟩ (cf.trans cg.symm)
      subst g
      rw [(Sym2.mem_and_mem_iff huv).mp ⟨huf,hvf⟩] at hwg
      exact (Sym2.mem_iff.mp hwg).resolve_left huw.symm |>.symm
    -- The vertices reaching the first sink form a union of alternating components.
    let R (v : V) := Relation.ReflTransGen step v x
    have rx : R x := .refl
    have nry : ¬R y := by
      intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨v,hv,-⟩
      · exact hne h.symm
      · exact sinky v hv
    have along {u v : V} (h : step u v) : R u ↔ R v := by
      refine ⟨?_, fun hv => Relation.ReflTransGen.head h hv⟩
      intro hu
      rcases Relation.ReflTransGen.cases_head hu with hux | ⟨w,hw,hwx⟩
      · exact (sinkx v (hux ▸ h)).elim
      · exact (unique hw h) ▸ hwx
    have stable (f : E) (hf : f ∈ T) (u v : V)
        (hu : u ∈ ends f) (hv : v ∈ ends f) (hr : R u) (hn : ¬R v) :
        c f ≠ a ∧ c f ≠ b := by
      have huv : u ≠ v := fun eq => hn (eq ▸ hr)
      have hpv := hp f (sub hf) u hu v hv huv
      have h1 : c f ≠ out u :=
        fun h => hn ((along ⟨f,hf,huv,hu,hv,h⟩).mp hr)
      have h2 : c f ≠ out v :=
        fun h => hn ((along ⟨f,hf,huv.symm,hv,hu,h⟩).mpr hr)
      unfold out at h1 h2
      by_cases heq : p u = p x
      · rw [ite_eq_left heq] at h1
        rw [ite_eq_right (show p v ≠ p x from fun h => hpv (heq.trans h.symm))] at h2
        exact ⟨h1,h2⟩
      · have hvx : p v = p x := by
          cases hpu : p u <;> cases hpv' : p v <;> cases hpx : p x <;>
            simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true]
        rw [ite_eq_right heq] at h1
        rw [ite_eq_left hvx] at h2
        exact ⟨h2,h1⟩
    let swap := Equiv.swap a b
    let c' (f : E) := if ∃ v ∈ ends f, R v then swap (c f) else c f
    have atVertex (f : E) (hf : f ∈ T) (v : V) (hv : v ∈ ends f) :
        c' f = if R v then swap (c f) else c f := by
      unfold c'
      by_cases hr : R v
      · rw [ite_eq_left hr, ite_eq_left (show ∃ u ∈ ends f, R u from ⟨v,hv,hr⟩)]
      rw [ite_eq_right hr]
      split
      · rename_i h
        obtain ⟨u,hu,hr'⟩ := h
        obtain ⟨ha', hb'⟩ := stable f hf u v hu hv hr' hr
        exact Equiv.swap_apply_of_ne_of_ne ha' hb'
      · rfl
    have hc' : Proper T c' := by
      rintro f hf g hg ⟨hne',v,hv,hv'⟩
      have diff := hc f hf g hg ⟨hne',v,hv,hv'⟩
      rw [atVertex f hf v hv, atVertex g hg v hv']
      split
      · exact swap.injective.ne diff
      · exact diff
    have free (f : E) (hf : f ∈ T) (h : Adj e f) : c' f ≠ b := by
      obtain ⟨-,v,hve,hvf⟩ := h
      rw [← hxy] at hve
      rw [atVertex f hf v hvf]
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · rw [ite_eq_left rx]
        exact fun heq => hxa f hf hvf (swap.injective
          (heq.trans (Equiv.swap_apply_left a b).symm))
      · rw [ite_eq_right nry]
        exact hyb f hf hvf
    refine ⟨fun f => if f = e then b else c' f, ?_, ?_⟩
    · intro f hf g hg h
      dsimp only
      rcases Finset.mem_insert.mp hf with hfe | hf
      · subst f
        rw [ite_eq_left rfl, ite_eq_right h.1.symm]
        exact (free g ((Finset.mem_insert.mp hg).resolve_left h.1.symm) h).symm
      rw [ite_eq_right (show f ≠ e from fun eq => he (eq ▸ hf))]
      rcases Finset.mem_insert.mp hg with hge | hg
      · subst g
        rw [ite_eq_left rfl]
        obtain ⟨hfe,v,hvf,hve⟩ := h
        exact free f hf ⟨hfe.symm,v,hve,hvf⟩
      rw [ite_eq_right (show g ≠ e from fun eq => he (eq ▸ hg))]
      exact hc' f hf g hg h
    · intro f hf
      dsimp only
      split
      · exact hb
      rename_i hne'
      have hcf := hbound f ((Finset.mem_insert.mp hf).resolve_left hne')
      unfold c'
      split
      · by_cases heq : c f = a
        · rw [heq, show swap a = b from Equiv.swap_apply_left a b]
          exact hb
        by_cases heq' : c f = b
        · rw [heq', show swap b = a from Equiv.swap_apply_right a b]
          exact ha
        rw [show swap (c f) = c f from Equiv.swap_apply_of_ne_of_ne heq heq']
        exact hcf
      · exact hcf
end ProofRouteZeroCoreUpgrades

namespace ProofRouteZeroCoreUpgrades
private theorem GalvinBipartiteMultigraphs : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    (Loop → ∀ (S : SetE) (k : ℕ) (L : Lists), Bip S → Exact S k L → (Plain S k ∨ DegBound S k) → Sol S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star DegBound Bip
    hloop S k L hb hl h
  have plain : Plain S k := by
    rcases h with hc | hd
    · exact hc
    · exact ProofRouteZeroCoreUpgrades.KonigBipartiteIndex V E ends hloop S k hb hd
  obtain ⟨c,hc,hk⟩ := plain
  obtain ⟨p,hp⟩ := hb
  obtain ⟨hkernel,hout⟩ :=
    ProofRouteZeroCoreUpgrades.GaleShapleyLineKernel V E ends hloop S p c hp hc
  refine ProofRouteZeroCoreUpgrades.KernelPerfectListLemma V E ends S _ L hkernel ?_
  intro e he
  rw [hl e he]
  have hbound := le_trans (hout e he) hk
  convert hbound using 2
  congr 2
end ProofRouteZeroCoreUpgrades

namespace ProofRouteZeroCoreUpgrades
private theorem CompleteFourThreeList : (
by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    (Loop → ∀ (S : SetE) (L : Lists),
      Reg S 3 → (S.biUnion (fun e => (ends e).toFinset)).card = 4 → Exact S 3 L → Sol S L)
) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star Par Full Reg
    hloop S L hreg hfour hlist
  let W := S.biUnion fun e => (ends e).toFinset
  -- Counting incidences in two ways gives six edges.
  have hsix : S.card = 6 := by
    have count : 4 * 3 = S.card * 2 := by
      calc
        4 * 3 = ∑ _v ∈ W, (3 : ℕ) := by simp [W,hfour]
        _ = ∑ v ∈ W, (Star S v).card := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hv
          exact ((hreg e he).2 v (Sym2.mem_toFinset.mp h)).symm
        _ = ∑ e ∈ S, (W.filter (fun v => v ∈ ends e)).card := by
          simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
        _ = ∑ _e ∈ S, (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro e he
          have h : W.filter (fun v => v ∈ ends e) = (ends e).toFinset := by
            ext v
            rw [Finset.mem_filter, Sym2.mem_toFinset]
            exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr
              ⟨e,he,Sym2.mem_toFinset.mpr h⟩,h⟩⟩
          rw [h, Sym2.card_toFinset_of_not_isDiag _ (hloop e)]
        _ = S.card * 2 := by simp
    omega
  let Opp (e f : E) := ¬ ∃ v, v ∈ ends e ∧ v ∈ ends f
  have swap {e f : E} (h : Opp e f) : Opp f e := by
    rintro ⟨v,hv,hw⟩
    exact h ⟨v,hw,hv⟩
  have neq {e f : E} (h : Opp e f) : e ≠ f := by
    rintro rfl
    exact h ⟨_,Sym2.out_fst_mem (ends e),Sym2.out_fst_mem (ends e)⟩
  let Paired (R : SetE) := ∀ e ∈ R, ∃! f, f ∈ R ∧ Opp e f
  -- Each edge meets exactly five edges including itself.
  have pairS : Paired S := by
    intro e he
    obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := ⟨_,Sym2.out_fst_mem _⟩
    obtain ⟨y,hxy⟩ := Sym2.mem_iff_exists.mp hx
    have hy : y ∈ ends e := by rw [hxy]; exact Sym2.mem_mk_right _ _
    have hne : x ≠ y := fun h => hloop e (hxy.symm ▸ Sym2.mk_isDiag_iff.mpr h)
    let U := Star S x ∪ Star S y
    have hu : U ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hi : Star S x ∩ Star S y = Par S e := by
      ext f
      rw [Finset.mem_inter]
      simp only [Star, Par, Finset.mem_filter, hxy,
        ← Sym2.mem_and_mem_iff hne]
      exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
    have hcard : (S \ U).card = 1 := by
      have hu' : U.card + (Star S x ∩ Star S y).card =
          (Star S x).card + (Star S y).card := Finset.card_union_add_card_inter _ _
      rw [hi,(hreg e he).1,(hreg e he).2 x hx,(hreg e he).2 y hy] at hu'
      rw [Finset.card_sdiff_of_subset hu,hsix]
      omega
    have hf (f : E) : f ∈ S \ U ↔ f ∈ S ∧ Opp e f := by
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨h,h'⟩
        refine ⟨h,?_⟩
        rintro ⟨v,hv,hw⟩
        apply h'
        rw [hxy] at hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨h,hw⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨h,hw⟩))
      · rintro ⟨h,h'⟩
        refine ⟨h,fun hf => ?_⟩
        rcases Finset.mem_union.mp hf with h1|h2
        · exact h' ⟨x,hx,(Finset.mem_filter.mp h1).2⟩
        · exact h' ⟨y,hy,(Finset.mem_filter.mp h2).2⟩
    obtain ⟨f, heq⟩ := Finset.card_eq_one.mp hcard
    refine ⟨f,(hf f).mp (by rw [heq]; exact Finset.mem_singleton_self f),?_⟩
    intro g hg
    have hu' := (hf g).mpr hg
    rw [heq] at hu'
    exact Finset.mem_singleton.mp hu'
  -- More than half the edges of a paired family contain an opposite pair.
  have crowded (R T : SetE) (hP : Paired R) (hT : T ⊆ R)
      (hbig : R.card < 2*T.card) : ∃ e ∈ T, ∃ f ∈ T, Opp e f := by
    have ex : ∀ e : E, ∃ f : E, e ∈ T → f ∈ R ∧ Opp e f := by
      intro e
      by_cases he : e ∈ T
      · obtain ⟨f,hf⟩ := (hP e (hT he)).exists
        exact ⟨f, fun _ => hf⟩
      · exact ⟨e, fun h => (he h).elim⟩
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice ex
    by_contra h
    have hcard : T.card ≤ (R \ T).card := by
      apply Finset.card_le_card_of_injOn p
      · intro e he
        exact Finset.mem_sdiff.mpr ⟨(hp e he).1,fun hf => h ⟨e,he,p e,hf,(hp e he).2⟩⟩
      · intro e he f hf hpf
        exact (hP (p e) (hp e he).1).unique
          ⟨hT he, swap (hp e he).2⟩ ⟨hT hf, hpf.symm ▸ swap (hp f hf).2⟩
    rw [Finset.card_sdiff_of_subset hT] at hcard
    have hc := Finset.card_le_card hT
    omega
  -- When all opposite lists are disjoint, Hall gives distinct colours.
  have distinct (k : ℕ) (R : SetE) (Q : Lists) (hP : Paired R) (hR : R.card = 2*k)
      (hQ : ∀ e ∈ R, k ≤ (Q e).card)
      (hd : ∀ e ∈ R, ∀ f ∈ R, Opp e f → Disjoint (Q e) (Q f)) : Sol R Q := by
    have hall (T : SetE) (hT : T ⊆ R) : T.card ≤ (T.biUnion Q).card := by
      rcases Finset.eq_empty_or_nonempty T with h | ⟨x,hx⟩
      · rw [h, Finset.card_empty]; exact Nat.zero_le _
      by_cases h : T.card ≤ k
      · exact h.trans ((hQ x (hT hx)).trans
          (Finset.card_le_card (Finset.subset_biUnion_of_mem Q hx)))
      obtain ⟨e,he,f,hf,hop⟩ := crowded R T hP hT (by omega)
      have sub : Q e ∪ Q f ⊆ T.biUnion Q :=
        Finset.union_subset (Finset.subset_biUnion_of_mem Q he) (Finset.subset_biUnion_of_mem Q hf)
      refine le_trans ?_ (Finset.card_le_card sub)
      rw [Finset.card_union_of_disjoint (hd e (hT he) f (hT hf) hop)]
      have h1 := hQ e (hT he)
      have h2 := hQ f (hT hf)
      have h3 := Finset.card_le_card hT
      omega
    have hall' (T : Finset (↥R)) : T.card ≤ (T.biUnion (fun e => Q e.val)).card := by
      have hT : T.image Subtype.val ⊆ R := by
        intro x hx
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
        exact e.property
      have h := hall _ hT
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
      refine h.trans (Finset.card_le_card ?_)
      intro i hi
      obtain ⟨e,he,hie⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨e',he',hie⟩
    obtain ⟨g,hg,hfit⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun e : ↥R => Q e.val)).mp hall'
    let c : Color := fun e => if he : e ∈ R then g ⟨e,he⟩ else 0
    have hc (e : E) (he : e ∈ R) : c e = g ⟨e,he⟩ := dite_eq_left he
    refine ⟨c,?_,?_⟩
    · intro e he f hf h
      rw [hc e he,hc f hf]
      exact fun heq => h.1 (congrArg Subtype.val (hg heq))
    · intro e he
      rw [hc e he]
      exact hfit ⟨e,he⟩
  -- Otherwise colour a pair identically and remove its colour from all other lists.
  have solve (k : ℕ) (R : SetE) (Q : Lists) (hP : Paired R) (hR : R.card = 2*k)
      (hQ : ∀ e ∈ R, k ≤ (Q e).card) : Sol R Q := by
    induction k generalizing R Q with
    | zero =>
      have he : R = ∅ := Finset.card_eq_zero.mp hR
      subst R
      exact ⟨fun _ => 0, fun e he => (Finset.notMem_empty e he).elim,
        fun e he => (Finset.notMem_empty e he).elim⟩
    | succ k ih =>
      by_cases h : ∃ e ∈ R, ∃ f ∈ R, Opp e f ∧ ¬ Disjoint (Q e) (Q f)
      · obtain ⟨e,he,f,hf,hop,hmeet⟩ := h
        obtain ⟨i,hie,hif⟩ := Finset.not_disjoint_iff.mp hmeet
        let T : SetE := (R.erase e).erase f
        have ht (a : E) : a ∈ T ↔ a ≠ f ∧ a ≠ e ∧ a ∈ R := by
          dsimp [T]
          rw [Finset.mem_erase,Finset.mem_erase]
        have hc : T.card = 2*k := by
          dsimp [T]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(neq hop).symm,hf⟩),
            Finset.card_erase_of_mem he]
          omega
        have hp : Paired T := by
          intro a ha
          obtain ⟨haf,hae,har⟩ := (ht a).mp ha
          obtain ⟨b,⟨hb,hab⟩,hu⟩ := hP a har
          have hbf : b ≠ f := by
            rintro rfl
            exact hae ((hP b hb).unique ⟨har,swap hab⟩ ⟨he,swap hop⟩)
          have hbe : b ≠ e := by
            rintro rfl
            exact haf ((hP b hb).unique ⟨har,swap hab⟩ ⟨hf,hop⟩)
          refine ⟨b,⟨(ht b).mpr ⟨hbf,hbe,hb⟩,hab⟩,?_⟩
          rintro a' ⟨ha',hoa⟩
          exact hu a' ⟨((ht a').mp ha').2.2,hoa⟩
        have hl (a : E) (ha : a ∈ T) : k ≤ ((Q a).erase i).card := by
          have H := hQ a ((ht a).mp ha).2.2
          exact (Nat.sub_le_sub_right H 1).trans Finset.pred_card_le_card_erase
        obtain ⟨g,hg,hfit⟩ := ih T (fun a => (Q a).erase i) hp hc hl
        have old {a : E} (ha : a ∈ R) (hna : a ∉ T) : a = e ∨ a = f := by
          by_cases hae : a = e
          · exact .inl hae
          by_cases haf : a = f
          · exact .inr haf
          exact (hna ((ht a).mpr ⟨haf,hae,ha⟩)).elim
        refine ⟨fun a => if a ∈ T then g a else i,?_,?_⟩
        · intro a ha b hb hab
          dsimp
          split <;> split
          · rename_i ha' hb'
            exact hg a ha' b hb' hab
          · rename_i ha' _
            exact (Finset.mem_erase.mp (hfit a ha')).1
          · rename_i _ hb'
            exact (Finset.mem_erase.mp (hfit b hb')).1.symm
          · rename_i ha' hb'
            rcases old ha ha' with rfl | rfl <;> rcases old hb hb' with h₁ | h₂
            · exact (hab.1 h₁.symm).elim
            · subst b; exact (hop hab.2).elim
            · subst b; exact (swap hop hab.2).elim
            · exact (hab.1 h₂.symm).elim
        · intro a ha
          dsimp
          split
          · rename_i ha'
            exact (Finset.mem_erase.mp (hfit a ha')).2
          · rename_i ha'
            rcases old ha ha' with rfl | rfl
            · exact hie
            · exact hif
      · exact distinct (k+1) R Q hP hR hQ fun e he f hf hop =>
          Classical.byContradiction fun hmeet => h ⟨e,he,f,hf,hop,hmeet⟩
  exact solve 3 S L pairS hsix (fun e he => (hlist e he).ge)
end ProofRouteZeroCoreUpgrades

namespace ProofRouteZeroCoreUpgrades
open Finset

namespace TwoListProof

variable {W : Type} {G : W → W → Prop} {S : Finset W} {L : W → Finset ℕ}

private def Solves (G : W → W → Prop) (S : Finset W) (L : W → Finset ℕ) : Prop :=
  ∃ c : W → ℕ, (∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) ∧ ∀ x ∈ S, c x ∈ L x

private theorem addVertex [DecidableEq W] (hir : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    {x : W} {a : ℕ} (ha : a ∈ L x)
    {c : W → ℕ} (hc : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, G y z → c y ≠ c z)
    (hl : ∀ y ∈ S.erase x, c y ∈ L y) (hav : ∀ y ∈ S.erase x, G x y → c y ≠ a) :
    Solves G S L := by
  classical
  refine ⟨fun y => if y = x then a else c y, ?_, ?_⟩
  · intro y hy z hz hyz
    dsimp only
    by_cases ey : y = x
    · subst y
      have ez : z ≠ x := fun h => hir x (h ▸ hyz)
      rw [ite_eq_left rfl, ite_eq_right ez]
      exact (hav z (mem_erase.mpr ⟨ez,hz⟩) hyz).symm
    rw [ite_eq_right ey]
    by_cases ez : z = x
    · subst z
      rw [ite_eq_left rfl]
      exact hav y (mem_erase.mpr ⟨ey,hy⟩) (hs _ _ hyz)
    rw [ite_eq_right ez]
    exact hc y (mem_erase.mpr ⟨ey,hy⟩) z (mem_erase.mpr ⟨ez,hz⟩) hyz
  · intro y hy
    dsimp only
    split
    · next he => exact he.symm ▸ ha
    · next he => exact hl y (mem_erase.mpr ⟨he,hy⟩)

-- In a smallest obstruction, every vertex sees at least its list size in neighbours.
private theorem critical [DecidableRel G] (hir : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) (hn : ¬Solves G S L) :
    ∃ U ⊆ S, ¬Solves G U L ∧ ∀ x ∈ U, (L x).card ≤ (U.filter (G x)).card := by
  classical
  let candidates := S.powerset.filter fun U => ¬Solves G U L
  have hne : candidates.Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hn⟩⟩
  obtain ⟨U, hU, hmin⟩ := exists_min_image candidates Finset.card hne
  obtain ⟨hus, hub⟩ := mem_filter.mp hU
  refine ⟨U, mem_powerset.mp hus, hub, ?_⟩
  intro x hx
  have hsol : Solves G (U.erase x) L := by
    by_contra h
    exact (card_lt_card (erase_ssubset hx)).not_ge (hmin _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hus)),h⟩))
  obtain ⟨c,hc,hl⟩ := hsol
  by_contra! hsmall
  obtain ⟨a,ha,hav⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (s := U.filter (G x)) (f := c)) hsmall)
  apply hub
  refine addVertex hir hs ha hc hl ?_
  intro y hy hxy heq
  exact hav (mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_erase.mp hy).2,hxy⟩,heq⟩)

-- Count the two orientations of each edge separately using the ordinary colouring.
private theorem parity [DecidableRel G] (hs : ∀ x y, G x y → G y x)
    {c : W → ℕ} (hc : ∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) :
    ∃ n : ℕ, (∑ x ∈ S, (S.filter (G x)).card) = n + n := by
  let w (x y : W) : ℕ := if G x y ∧ c x < c y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, w x y, ?_⟩
  have row (x : W) (hx : x ∈ S) :
      (S.filter (G x)).card = (∑ y ∈ S, w x y) + ∑ y ∈ S, w y x := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y hy
    by_cases h : G x y
    · rcases (hc x hx y hy h).lt_or_gt with H | H
      · simp [w,h,H,H.not_gt]
      · simp [w,h,hs _ _ h,H,H.not_gt]
    · have h' : ¬G y x := fun H => h (hs _ _ H)
      simp [w,h,h']
  rw [sum_congr rfl row, sum_add_distrib]
  exact congrArg (fun n => (∑ x ∈ S, ∑ y ∈ S, w x y) + n) sum_comm

-- A single relabelling for each distinct list handles all equal-list components.
private theorem uniformLists {k : ℕ} {c : W → ℕ} (hp : (S.image c).card ≤ k)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y)
    (hl : ∀ x ∈ S, (L x).card = k)
    (he : ∀ x ∈ S, ∀ y ∈ S, G x y → L x = L y) : Solves G S L := by
  classical
  have maps (T : Finset ℕ) (ht : T.card = k) :
      ∃ f : ℕ → ℕ, (∀ i ∈ S.image c, f i ∈ T) ∧ Set.InjOn f ↑(S.image c) := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(S.image c) ≤ Fintype.card ↥T from by
        rw [Fintype.card_coe, Fintype.card_coe, ht]
        exact hp)
    refine ⟨fun i => if hi : i ∈ S.image c then (g ⟨i,hi⟩).val else 0, ?_, ?_⟩
    · intro i hi
      simpa only [dite_eq_left hi] using (g ⟨i,hi⟩).property
    · intro i hi j hj heq
      change i ∈ S.image c at hi
      change j ∈ S.image c at hj
      dsimp only at heq
      rw [dite_eq_left hi, dite_eq_left hj] at heq
      exact congrArg Subtype.val (g.injective (Subtype.ext heq))
  let F (T : Finset ℕ) : ℕ → ℕ :=
    if ht : T.card = k then (maps T ht).choose else id
  have spec (T : Finset ℕ) (ht : T.card = k) :
      (∀ i ∈ S.image c, F T i ∈ T) ∧ Set.InjOn (F T) ↑(S.image c) := by
    unfold F
    rw [dite_eq_left ht]
    exact (maps T ht).choose_spec
  refine ⟨fun x => F (L x) (c x), ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    rw [he x hx y hy hxy]
    exact fun eq => hc x hx y hy hxy ((spec _ (hl y hy)).2
      (mem_image_of_mem c hx) (mem_image_of_mem c hy) eq)
  · exact fun x hx => (spec _ (hl x hx)).1 _ (mem_image_of_mem c hx)

private theorem twoLists [DecidableRel G] (hir : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) {k : ℕ} {c : W → ℕ}
    (hc : ∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) (hsize : (S.image c).card ≤ k)
    (hl : ∀ x ∈ S, (L x).card = k)
    (hd : ∀ x ∈ S, (S.filter (G x)).card ≤ 2) : Solves G S L := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases heq : ∀ x ∈ S, ∀ y ∈ S, G x y → L x = L y
    · exact uniformLists hsize hc hl heq
    push Not at heq
    obtain ⟨x,hx,y,hy,hxy,hdiff⟩ := heq
    have hk : 2 ≤ k := by
      by_contra! hn
      have hsmall : (S.image c).card ≤ 1 := hsize.trans (Nat.le_of_lt_succ hn)
      exact hc x hx y hy hxy (card_le_one.mp hsmall _ (mem_image_of_mem c hx)
        _ (mem_image_of_mem c hy))
    obtain ⟨a,ha,hay⟩ := Finset.not_subset.mp (show ¬ L x ⊆ L y from
      fun h => hdiff (eq_of_subset_of_card_le h (by rw [hl x hx, hl y hy])))
    -- Reserve a for x. The neighbour y does not lose a colour.
    let M (z : W) := if G x z then (L z).erase a else L z
    suffices Solves G (S.erase x) M by
      obtain ⟨f,hf,hm⟩ := this
      refine addVertex hir hs ha hf ?_ ?_
      · intro z hz
        have h := hm z hz
        unfold M at h
        split at h
        · exact (mem_erase.mp h).2
        · exact h
      · intro z hz hzx
        have h := hm z hz
        rw [show M z = (L z).erase a by simp [M,hzx]] at h
        exact (mem_erase.mp h).1
    by_contra hbad
    obtain ⟨U,hU,hbadU,hcrit⟩ := critical hir hs hbad
    have hus : U ⊆ S := hU.trans (erase_subset _ _)
    have hxu : x ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
    have lower (z : W) (hz : z ∈ U) : 2 ≤ (L z).card := (hl z (hus hz)).symm ▸ hk
    have lost (z : W) (hz : z ∈ U) (hxz : G x z) :
        (U.filter (G z)).card < 2 := by
      have hlt : U.filter (G z) ⊂ S.filter (G z) := by
        refine ⟨filter_subset_filter _ hus, ?_⟩
        intro h
        exact hxu (mem_filter.mp (h (mem_filter.mpr ⟨hx,hs _ _ hxz⟩))).1
      exact lt_of_lt_of_le (card_lt_card hlt) (hd z (hus hz))
    have hyu : y ∉ U := by
      intro h
      have hcrit' := hcrit y h
      rw [show M y = L y by simp [M,hxy,erase_eq_of_notMem hay]] at hcrit'
      exact (lost y h hxy).not_ge ((lower y h).trans hcrit')
    have boundary : (U.filter (G x)).card < 2 := by
      have hlt : U.filter (G x) ⊂ S.filter (G x) := by
        refine ⟨filter_subset_filter _ hus, ?_⟩
        intro h
        exact hyu (mem_filter.mp (h (mem_filter.mpr ⟨hy,hxy⟩))).1
      exact lt_of_lt_of_le (card_lt_card hlt) (hd x hx)
    -- In U, each neighbour of x has degree one, all other vertices degree two.
    have valence (z : W) (hz : z ∈ U) :
        (U.filter (G z)).card + (if G x z then 1 else 0) = 2 := by
      have hlo := lower z hz
      have hcr := hcrit z hz
      by_cases h : G x z
      · rw [ite_eq_left h]
        rw [show M z = (L z).erase a by simp [M,h]] at hcr
        have hlt := lost z hz h
        by_cases ha' : a ∈ L z
        · have := card_erase_add_one ha'
          omega
        · rw [erase_eq_of_notMem ha'] at hcr
          omega
      · rw [ite_eq_right h]
        rw [show M z = L z by simp [M,h]] at hcr
        have := (card_le_card (filter_subset_filter (G z) hus)).trans (hd z (hus hz))
        omega
    have count : (∑ z ∈ U, (U.filter (G z)).card) + (U.filter (G x)).card = U.card * 2 := by
      rw [card_filter (G x), ← sum_add_distrib, sum_congr rfl valence, sum_const, smul_eq_mul]
    obtain ⟨n,hn⟩ := parity hs (S := U) (c := c)
      (fun z hz t ht => hc z (hus hz) t (hus ht))
    have zero : (U.filter (G x)).card = 0 := by omega
    have smaller : U ⊂ S := ⟨hus, fun h => hxu (h hx)⟩
    have subsol : Solves G U L := ih U smaller (fun z hz t ht => hc z (hus hz) t (hus ht))
      ((card_le_card (image_mono c hus)).trans hsize) (fun z hz => hl z (hus hz))
      (fun z hz => (card_le_card (filter_subset_filter _ hus)).trans (hd z (hus hz)))
    obtain ⟨f,hf,hfl⟩ := subsol
    apply hbadU
    refine ⟨f,hf,?_⟩
    intro z hz
    have no : ¬G x z := fun h =>
      (Nat.ne_of_gt (card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,h⟩⟩)) zero
    simpa only [M,ite_eq_right no] using hfl z hz

end TwoListProof

open TwoListProof

private theorem SmallIndexAndDegreeTwo : (
by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    (Loop →
      (∀ (S : SetE) (k : ℕ) (L : Lists), k ≤ 2 → Plain S k → Exact S k L → Sol S L) ∧
      (∀ (S : SetE) (k : ℕ) (L : Lists), DegBound S 2 → Plain S k → Exact S k L → Sol S L))
) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star DegBound _hloop
  have hir : ∀ x, ¬Adj x x := fun _ h => h.1 rfl
  have hs : ∀ x y, Adj x y → Adj y x := by
    rintro x y ⟨hne, v, hv, hv'⟩
    exact ⟨hne.symm,v,hv',hv⟩
  -- Each edge sees at most one other edge at each of its two ends.
  have degreeTwo (S : SetE) (k : ℕ) (L : Lists) (hd : DegBound S 2)
      (hp : Plain S k) (hl : Exact S k L) : Sol S L := by
    obtain ⟨c,hc,hsize⟩ := hp
    apply twoLists (S := S) (L := L) (c := c) (G := Adj) hir hs hc hsize hl
    intro e he
    obtain ⟨⟨u,v⟩, huv⟩ := Sym2.mk_surjective (ends e)
    change s(u,v) = ends e at huv
    have starOne (w : V) (hw : w ∈ ends e) : ((Star S w).erase e).card ≤ 1 := by
      have hew : e ∈ Star S w := mem_filter.mpr ⟨he,hw⟩
      have h := (card_erase_add_one hew).le.trans (hd w)
      omega
    have sub : S.filter (Adj e) ⊆ (Star S u).erase e ∪ (Star S v).erase e := by
      intro f hf
      obtain ⟨hfs,hne,w,hwe,hwf⟩ := mem_filter.mp hf
      rw [← huv] at hwe
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hfs,hwf⟩⟩))
      · exact mem_union.mpr (.inr (mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hfs,hwf⟩⟩))
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (starOne u (huv ▸ Sym2.mem_mk_left u v))
        (starOne v (huv ▸ Sym2.mem_mk_right u v)))
  refine ⟨?_, degreeTwo⟩
  intro S k L hk hp hl
  refine degreeTwo S k L ?_ hp hl
  obtain ⟨c,hc,hsize⟩ := hp
  intro v
  have inj : Set.InjOn c ↑(Star S v) := by
    intro e he f hf eq
    obtain ⟨hes,hve⟩ := mem_filter.mp he
    obtain ⟨hfs,hvf⟩ := mem_filter.mp hf
    by_contra hne
    exact hc e hes f hfs ⟨hne,v,hve,hvf⟩ eq
  rw [← card_image_of_injOn inj]
  exact (card_le_card (image_mono c (filter_subset _ _))).trans (hsize.trans hk)
end ProofRouteZeroCoreUpgrades

open Conjectures.ListEdgeColouring

theorem Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let Basic : SetE → ℕ → Lists → Prop := fun S k L => 2 ≤ k ∧ Plain S k ∧ Exact S k L ∧ (∀ a, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card*(S.card-k)
    let Geo : SetE → ℕ → Lists → Prop := fun S k L => Joint S L ∧ Dominates S L ∧ BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card ∧ (¬ ShortLink S L → Count S k L)
    let Screen : SetE → ℕ → Lists → Prop := fun S k L => Basic S k L ∧ Geo S k L ∧ Orbit S L
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    (Loop → ∀ (S : SetE) (k : ℕ) (L : Lists), Core S k L →
      (3 ≤ k ∧ ¬ Bip S ∧ 5 ≤ S.card ∧ Screen S k L) ∧
      (Rigid S L → Reg S k ∧ 6 ≤ (S.biUnion (fun e => (ends e).toFinset)).card ∧
        Even (S.biUnion (fun e => (ends e).toFinset)).card ∧ 9 ≤ S.card))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First Best Core Class Link Cmp Shared Only Bridge Near Block Shift Closed Joint BridgeAll ShortLink Cross Count Dominates Slide Hist Walk Ring Orbit Basic Geo Screen Moves Star Par Full Reg Rigid Bip hl S k L core
  obtain ⟨hne, _, ⟨c, hc⟩, _⟩ := OrdinaryOptimum V E ends S k L core
  have screen : Screen S k L := JointCompressionAndReturn V E ends hl S k L core
  obtain ⟨hplain, hex, hno⟩ := core.1
  have hk : 3 ≤ k := by
    by_contra! h
    exact hno ((ProofRouteZeroCoreUpgrades.SmallIndexAndDegreeTwo V E ends hl).1 S k L (by omega) hplain hex)
  have hnb : ¬ Bip S := fun bip =>
    hno (ProofRouteZeroCoreUpgrades.GalvinBipartiteMultigraphs V E ends hl S k L bip hex (.inl hplain))
  have hfive : 5 ≤ S.card := by
    obtain ⟨a, b, hab⟩ := screen.2.1.2.2.2.1
    obtain ⟨x,hx,hxb⟩ := Finset.not_subset.mp hab.1
    obtain ⟨y,hy,_⟩ := Finset.not_subset.mp hab.2
    have ha : a ∈ Pot S L := Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mp hx⟩
    have hb : b ∈ Pot S L := Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mp hy⟩
    obtain ⟨z,hz⟩ := screen.2.1.1 a ha b hb
    obtain ⟨hza,hzb⟩ := Finset.mem_inter.mp hz
    have hxz : x ≠ z := fun e => hxb (e.symm ▸ hzb)
    have lo : 1 < (Supp S L a).card := Finset.one_lt_card.mpr ⟨x,hx,z,hza,hxz⟩
    have hi := screen.1.2.2.2.1 a
    omega
  refine ⟨⟨hk,hnb,hfive,screen⟩,?_⟩
  intro rig
  have reg : Reg S k := (RigidStarPattern V E ends hl S k L core rig).1
  let W := S.biUnion fun e => (ends e).toFinset
  obtain ⟨e,he⟩ := hne
  have count : W.card * k = S.card * 2 := by
    calc
      W.card * k = ∑ _v ∈ W, k := by simp
      _ = ∑ v ∈ W, (Star S v).card := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        obtain ⟨f,hf,h⟩ := Finset.mem_biUnion.mp hv
        exact ((reg f hf).2 v (Sym2.mem_toFinset.mp h)).symm
      _ = ∑ f ∈ S, (W.filter (fun v => v ∈ ends f)).card := by
        simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = ∑ _f ∈ S, (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro f hf
        have hh : W.filter (fun v => v ∈ ends f) = (ends f).toFinset := by
          ext v
          rw [Finset.mem_filter, Sym2.mem_toFinset]
          exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr
            ⟨f,hf,Sym2.mem_toFinset.mpr h⟩,h⟩⟩
        rw [hh, Sym2.card_toFinset_of_not_isDiag _ (hl f)]
      _ = S.card * 2 := by simp
  have ev : Even W.card := by
    have h := (PerfectOrdinaryClasses V E ends hl S k reg c hc (c e)
      (Finset.mem_image_of_mem c he)).2
    exact ⟨(Class S c (c e)).card, h.symm.trans (two_mul _)⟩
  have hlt : k < W.card := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ ends e := ⟨_, Sym2.out_fst_mem _⟩
    have huw : u ∈ W := Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hu⟩
    let other (f : E) := if h : u ∈ ends f then Sym2.Mem.other h else u
    have le : (Star S u).card ≤ (W.erase u).card := by
      apply Finset.card_le_card_of_injOn other
      · intro f hf
        obtain ⟨hs,h⟩ := Finset.mem_filter.mp hf
        simp only [other, dite_eq_left h]
        exact Finset.mem_erase.mpr ⟨Sym2.other_ne (hl f) h, Finset.mem_biUnion.mpr
          ⟨f,hs,Sym2.mem_toFinset.mpr (Sym2.other_mem h)⟩⟩
      · intro f hf g hg eq
        obtain ⟨hs,h⟩ := Finset.mem_filter.mp hf
        obtain ⟨hs',h'⟩ := Finset.mem_filter.mp hg
        simp only [other, dite_eq_left h, dite_eq_left h'] at eq
        have same : ends f = ends g := by rw [← Sym2.other_spec h, eq, Sym2.other_spec h']
        obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (reg g hs').1
        have a : f ∈ Par S g := Finset.mem_filter.mpr ⟨hs,same⟩
        have b : g ∈ Par S g := Finset.mem_filter.mpr ⟨hs',rfl⟩
        rw [hi, Finset.mem_singleton] at a b
        exact a.trans b.symm
    rw [(reg e he).2 u hu] at le
    exact lt_of_le_of_lt le (Finset.card_erase_lt_of_mem huw)
  have six : 6 ≤ W.card := by
    by_contra! h
    obtain ⟨m,hm⟩ := ev
    have h3 : k = 3 := by omega
    have h4 : W.card = 4 := by omega
    subst k
    exact hno (ProofRouteZeroCoreUpgrades.CompleteFourThreeList V E ends hl S L reg h4 hex)
  have low := Nat.mul_le_mul six hk
  exact ⟨reg,six,ev,by omega⟩
