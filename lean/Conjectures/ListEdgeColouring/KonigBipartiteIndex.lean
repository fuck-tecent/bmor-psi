import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

theorem Conjectures.ListEdgeColouring.KonigBipartiteIndex : (by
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
    (Loop → ∀ (S : SetE) (k : ℕ), Bip S → DegBound S k → Plain S k)) := by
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
