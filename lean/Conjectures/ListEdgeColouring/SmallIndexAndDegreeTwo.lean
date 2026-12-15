import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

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

theorem Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo : (by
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
      (∀ (S : SetE) (k : ℕ) (L : Lists), DegBound S 2 → Plain S k → Exact S k L → Sol S L))) := by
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
