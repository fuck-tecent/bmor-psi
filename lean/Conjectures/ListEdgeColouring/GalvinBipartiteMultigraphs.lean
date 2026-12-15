import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

namespace ProofGalvinBipartiteMultigraphs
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
end ProofGalvinBipartiteMultigraphs

namespace ProofGalvinBipartiteMultigraphs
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
end ProofGalvinBipartiteMultigraphs

namespace ProofGalvinBipartiteMultigraphs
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
end ProofGalvinBipartiteMultigraphs

theorem Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs : (by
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
    · exact ProofGalvinBipartiteMultigraphs.KonigBipartiteIndex V E ends hloop S k hb hd
  obtain ⟨c,hc,hk⟩ := plain
  obtain ⟨p,hp⟩ := hb
  obtain ⟨hkernel,hout⟩ :=
    ProofGalvinBipartiteMultigraphs.GaleShapleyLineKernel V E ends hloop S p c hp hc
  refine ProofGalvinBipartiteMultigraphs.KernelPerfectListLemma V E ends S _ L hkernel ?_
  intro e he
  rw [hl e he]
  have hbound := le_trans (hout e he) hk
  convert hbound using 2
  congr 2
