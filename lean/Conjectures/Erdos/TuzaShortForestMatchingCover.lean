import Mathlib

/- Short forest reduction for the link problem.  Keep all low-low edges in
   the matching.  A vertex incident with only one edge to a low vertex can be
   omitted from the cover when that edge is matched. -/
namespace ShortForest
open Finset
variable {V : Type} [DecidableEq V]

def vertices (D : Finset (Finset V)) : Finset V := D.biUnion (fun e => e)
def degree (D : Finset (Finset V)) (x : V) : ℕ := (D.filter fun e => x ∈ e).card
def high (E : Finset (Finset V)) := (vertices E).filter (fun x => 3 ≤ degree E x)
def Matching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

structure G (V : Type) [DecidableEq V] where
  E : Finset (Finset V)
  nonempty : E.Nonempty
  pair : ∀ e ∈ E, e.card = 2
  minDeg : ∀ x ∈ vertices E, 2 ≤ degree E x
  forest : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
    (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ vertices D, degree D x = 1
  small : (high E).card ≤ 4
  lowMatch : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
    Disjoint e (high E) → Disjoint f (high E) → Disjoint e f

lemma endpoint {e : Finset V} {x : V} (he : e.card = 2) (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,pair_comm _ _⟩

lemma fromPair {x y z : V} (h : ({x,y} : Finset V) = {x,z}) : y = z := by
  have hy : y ∈ ({x,z} : Finset V) := h ▸ (show y ∈ ({x,y} : Finset V) by simp)
  have hz : z ∈ ({x,y} : Finset V) := h.symm ▸ (show z ∈ ({x,z} : Finset V) by simp)
  simp only [mem_insert, mem_singleton] at hy hz
  grind

lemma avoid {E : Finset (Finset V)} (pair : ∀ e ∈ E, e.card = 2)
    {x : V} (T : Finset V) (ht : T.card < degree E x) :
    ∃ y, ({x,y} : Finset V) ∈ E ∧ y ∉ T := by
  let U := T.image (fun y => ({x,y} : Finset V))
  have hu : U.card ≤ T.card := card_image_le
  obtain ⟨e,he,hu'⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt ht)
  obtain ⟨he,hx⟩ := mem_filter.mp he
  obtain ⟨y,_,rfl⟩ := endpoint (pair _ he) hx
  exact ⟨y,he,fun h => hu' (mem_image.mpr ⟨y,h,rfl⟩)⟩

namespace G
variable (g : G V)
abbrev H := high g.E
def D := g.E.filter fun e => Disjoint e g.H
abbrev S := vertices g.D
def Adj (x y : V) : Prop := ({x,y} : Finset V) ∈ g.E
def Wins : Prop :=
  ∃ (M : Finset (Finset V)) (C : Finset V), M.Nonempty ∧ M ⊆ g.E ∧
    C ⊆ vertices g.E ∧ C.card ≤ M.card ∧ Matching M ∧
    ∀ e ∈ g.E \ M, (e ∩ C).Nonempty

variable {x y z a b c s t u v : V}

lemma flip (h : g.Adj x y) : g.Adj y x := by
  unfold Adj at *
  rwa [pair_comm]

lemma ne (h : g.Adj x y) : x ≠ y := card_pair_eq_two_iff.mp (g.pair _ h)
lemma live (h : g.Adj x y) : x ∈ vertices g.E :=
  mem_biUnion.mpr ⟨_,h,mem_insert_self _ _⟩
lemma hdeg (hx : x ∈ g.H) : 3 ≤ degree g.E x := (mem_filter.mp hx).2
lemma ldeg (hx : x ∉ g.H) (h : x ∈ vertices g.E) : degree g.E x = 2 := by
  have hn : ¬ 3 ≤ degree g.E x := fun hh => hx (mem_filter.mpr ⟨h,hh⟩)
  have := g.minDeg x h
  omega

lemma out (hx : x ∈ g.H) (a b : V) : ∃ y, g.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  obtain ⟨y,h,hn⟩ := avoid g.pair {a,b} (lt_of_le_of_lt card_le_two (g.hdeg hx))
  exact ⟨y,h,by simpa using hn⟩

lemma other (h : g.Adj x y) : ∃ z, g.Adj x z ∧ z ≠ y := by
  obtain ⟨z,hz,hn⟩ := avoid g.pair {y} (by rw [card_singleton]; exact g.minDeg _ (g.live h))
  exact ⟨z,hz,by simpa using hn⟩

lemma lowTwo (hx : x ∉ g.H) (ha : g.Adj x a) (hb : g.Adj x b)
    (hab : a ≠ b) (hc : g.Adj x c) : c = a ∨ c = b := by
  have hs : ({ {x,a}, {x,b} } : Finset (Finset V)) ⊆ g.E.filter (fun e => x ∈ e) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨ha,by simp⟩,hb,by simp⟩
  have hsize := g.ldeg hx (g.live ha)
  have he := eq_of_subset_of_card_le hs (by
    rw [card_pair (show ({x,a} : Finset V) ≠ {x,b} from fun h => hab (fromPair h))]
    exact hsize.le)
  have hmem : ({x,c} : Finset V) ∈ g.E.filter (fun e => x ∈ e) :=
    mem_filter.mpr ⟨hc,by simp⟩
  rw [← he, mem_insert, mem_singleton] at hmem
  exact hmem.imp fromPair fromPair

lemma dSub : g.D ⊆ g.E := filter_subset _ _
lemma dMatch : Matching g.D := by
  intro e he f hf hne
  exact g.lowMatch e (g.dSub he) f (g.dSub hf) hne (mem_filter.mp he).2 (mem_filter.mp hf).2

lemma sBound : g.S.card ≤ g.D.card * 2 :=
  card_biUnion_le_card_mul _ _ 2 (fun e he => (g.pair e (g.dSub he)).le)

lemma sep (hx : x ∈ g.H) : x ∉ g.S := by
  intro h
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (mem_filter.mp he).2 hm hx

lemma atLow (hs : s ∈ g.S) : ∃ t, g.Adj s t ∧ t ∉ g.H := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp hs
  obtain ⟨t,_,rfl⟩ := endpoint (g.pair _ (g.dSub he)) hm
  exact ⟨t,g.dSub he,disjoint_left.mp (mem_filter.mp he).2 (by simp)⟩

lemma uniqueHigh (hs : s ∈ g.S) (hx : x ∈ g.H) (hy : y ∈ g.H)
    (ex : g.Adj x s) (ey : g.Adj y s) : x = y := by
  obtain ⟨t,ht,hlo⟩ := g.atLow hs
  have hsl : s ∉ g.H := fun h => g.sep h hs
  exact (g.lowTwo hsl ht (g.flip ey) (by grind) (g.flip ex)).resolve_left (by grind)

lemma freeNext (hs : s ∉ g.S) (hl : s ∉ g.H) (h : g.Adj s y) : y ∈ g.H := by
  by_contra hn
  have hm : ({s,y} : Finset V) ∈ g.D := mem_filter.mpr ⟨h,by simp [hl,hn]⟩
  exact hs (mem_biUnion.mpr ⟨_,hm,by simp⟩)

/- Extension of the forced matching, with an exact size invariant. -/
def Stage (M : Finset (Finset V)) (k : ℕ) : Prop :=
  g.D ⊆ M ∧ M ⊆ g.E ∧ Matching M ∧ M.card = g.D.card + k

variable {M : Finset (Finset V)} {k : ℕ}

lemma start : g.Stage g.D 0 := ⟨Subset.rfl,g.dSub,g.dMatch,rfl⟩

lemma step (hm : g.Stage M k) (exy : g.Adj x y)
    (hx : x ∉ vertices M) (hy : y ∉ vertices M) :
    g.Stage (insert {x,y} M) (k+1) := by
  have hd (e) (he : e ∈ M) : Disjoint ({x,y} : Finset V) e := by
    rw [disjoint_left]
    intro z hz hz'
    have hz'' : z ∈ vertices M := mem_biUnion.mpr ⟨_,he,hz'⟩
    simp only [mem_insert,mem_singleton] at hz
    grind
  have hn : ({x,y} : Finset V) ∉ M :=
    fun h => hx (mem_biUnion.mpr ⟨_,h,by simp⟩)
  obtain ⟨sub,sub',mat,sz⟩ := hm
  refine ⟨sub.trans (subset_insert _ _),insert_subset exy sub',?_,?_⟩
  · intro e he f hf hne
    rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
    · exact (hne rfl).elim
    · exact hd _ hf
    · exact (hd _ he).symm
    · exact mat _ he _ hf hne
  · rw [card_insert_of_notMem hn,sz,Nat.add_assoc]

lemma addPair (hm : g.Stage M k) (exy : g.Adj x y) (eab : g.Adj a b)
    (hx : x ∉ vertices M) (hy : y ∉ vertices M)
    (ha : a ∉ vertices M) (hb : b ∉ vertices M)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    g.Stage (insert {a,b} (insert {x,y} M)) (k+1+1) := by
  apply g.step (g.step hm exy hx hy) eab
  · simpa [vertices,hax,hay] using ha
  · simpa [vertices,hbx,hby] using hb

lemma finish (hm : g.Stage M k) (hp : 1 ≤ g.D.card + k)
    {C : Finset V} (sub : C ⊆ g.H) (sz : C.card ≤ g.D.card + k)
    (hit : ∀ x ∈ g.H, x ∉ C → ∀ y, g.Adj x y → y ∉ C → ({x,y} : Finset V) ∈ M) :
    g.Wins := by
  obtain ⟨dsub,msub,mat,card⟩ := hm
  refine ⟨M,C,card_pos.mp (by omega),msub,sub.trans (filter_subset _ _),by omega,mat,?_⟩
  intro e he
  obtain ⟨he,hout⟩ := mem_sdiff.mp he
  by_contra hn
  have hc (x) (hx : x ∈ e) : x ∉ C := fun h => hn ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
  by_cases hh : Disjoint e g.H
  · exact hout (dsub (mem_filter.mpr ⟨he,hh⟩))
  obtain ⟨x,hx,hX⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨y,_,rfl⟩ := endpoint (g.pair _ he) hx
  exact hout (hit x hX (hc _ hx) y he (hc _ (by simp)))

lemma allHigh (hm : g.Stage M k) (hp : 1 ≤ g.D.card + k)
    (sz : g.H.card ≤ g.D.card + k) : g.Wins :=
  g.finish hm hp Subset.rfl sz (by intro x h hn; exact (hn h).elim)

def Leaf (x s : V) : Prop := x ∈ g.H ∧ s ∉ g.H ∧ g.Adj x s ∧
  ∀ y, g.Adj x y → y ∉ g.H → y = s

lemma skipLeaf (h : g.Leaf x s) (hm : g.Stage M k) (e : ({x,s} : Finset V) ∈ M)
    (sz : g.H.card ≤ g.D.card + k + 1) : g.Wins := by
  have hp : 0 < M.card := card_pos.mpr ⟨_,e⟩
  have hs := hm.2.2.2
  refine g.finish hm (by omega) (erase_subset x g.H) ?_ ?_
  · rw [card_erase_of_mem h.1]; omega
  intro a ha han b hab hbn
  have : a = x := by
    by_contra hn
    exact han (mem_erase.mpr ⟨hn,ha⟩)
  subst a
  have hbl : b ∉ g.H := fun hb => hbn (mem_erase.mpr ⟨(g.ne hab).symm,hb⟩)
  rwa [h.2.2.2 _ hab hbl]

def Bare (x : V) : Prop := x ∈ g.H ∧ ∀ y, g.Adj x y → y ∈ g.H

lemma universal (hx : g.Bare x) (hy : y ∈ g.H) (hne : x ≠ y) : g.Adj x y := by
  by_contra hn
  have sz : (g.H.erase x).card = g.H.card - 1 := card_erase_of_mem hx.1
  have hy' : y ∈ g.H.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  have sz' := card_erase_of_mem hy'
  have bound : (high g.E).card ≤ 4 := g.small
  change g.H.card ≤ 4 at bound
  obtain ⟨z,hz,hout⟩ := avoid g.pair ((g.H.erase x).erase y)
    (show _ < degree g.E x by have := g.hdeg hx.1; omega)
  have hz' : g.Adj x z := hz
  exact hout (mem_erase.mpr ⟨by rintro rfl; contradiction,
    mem_erase.mpr ⟨(g.ne hz').symm,hx.2 _ hz'⟩⟩)

lemma twoBare (hx : g.Bare x) (hy : g.Bare y) (hne : x ≠ y) : g.Wins := by
  have e := g.universal hx hy.1 hne
  have st := g.step g.start e (g.sep hx.1) (g.sep hy.1)
  have close {P : Finset (Finset V)} {n : ℕ} (hs : g.Stage P n)
      (add : ({x,y} : Finset V) ∈ P) (ge : 2 ≤ g.D.card + n) : g.Wins := by
    refine g.finish hs (by omega) ((erase_subset y _).trans (erase_subset x g.H)) ?_ ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy.1⟩),card_erase_of_mem hx.1]
      have bound : g.H.card ≤ 4 := g.small
      omega
    have either (a) (ha : a ∈ g.H) (h : a ∉ (g.H.erase x).erase y) : a = x ∨ a = y := by
      simp only [mem_erase] at h
      grind
    intro a ha ha' b hab hb'
    have hl : b ∈ g.H := by
      rcases either a ha ha' with rfl|rfl
      · exact hx.2 _ hab
      · exact hy.2 _ hab
    have hn := g.ne hab
    rcases either a ha ha' with rfl|rfl <;> rcases either b hl hb' with rfl|rfl
    · contradiction
    · exact add
    · rwa [pair_comm]
    · contradiction
  by_cases hd : 1 ≤ g.D.card
  · exact close st (by simp) (by omega)
  have hs := g.sBound
  have emp : g.S = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨a,ea,_,hay⟩ := g.out hx.1 x y
  have ha := hx.2 _ ea
  obtain ⟨b,eb,hbx,hby⟩ := g.out ha x y
  have step := g.addPair g.start e eb (g.sep hx.1) (g.sep hy.1) (g.sep ha)
    (show b ∉ g.S by rw [emp]; simp) (g.ne ea).symm hay hbx hby
  exact close step (by simp) (by omega)

/- A nonempty forest has a leaf away from any specified vertex. -/
lemma leafAway (P : Finset (Finset V)) (sub : P ⊆ g.E)
    (ext : ∀ e ∈ P, ¬ e ⊆ g.H) (hp : P.Nonempty) (z : V) :
    ∃ x, x ≠ z ∧ degree P x = 1 := by
  induction P using Finset.strongInductionOn generalizing z with
  | _ P ih =>
    obtain ⟨a,_,ha⟩ := g.forest P sub hp ext
    by_cases he : a = z
    · subst a
      obtain ⟨e,he⟩ := card_eq_one.mp ha
      have hem : e ∈ P.filter (fun e => z ∈ e) := he.symm ▸ mem_singleton_self e
      obtain ⟨hem,hze⟩ := mem_filter.mp hem
      obtain ⟨b,hbz,rfl⟩ := endpoint (g.pair _ (sub hem)) hze
      by_cases hrest : (P.erase {z,b}).Nonempty
      · obtain ⟨x,hx,hdeg⟩ := ih _ (erase_ssubset hem) ((erase_subset _ _).trans sub)
          (fun e h => ext _ (mem_erase.mp h).2) hrest b
        have hxz : x ≠ z := by
          rintro rfl
          obtain ⟨f,hf⟩ := card_pos.mp (show 0 < degree (P.erase {x,b}) x by omega)
          obtain ⟨hf,hfx⟩ := mem_filter.mp hf
          have hm : f ∈ P.filter (fun e => x ∈ e) := mem_filter.mpr ⟨(mem_erase.mp hf).2,hfx⟩
          rw [he,mem_singleton] at hm
          exact (mem_erase.mp hf).1 hm
        refine ⟨x,hxz,?_⟩
        have hi : x ∉ ({z,b} : Finset V) := by simp [hx,hxz]
        have eq : degree (insert {z,b} (P.erase {z,b})) x = 1 := by
          rw [degree,filter_insert,ite_eq_right hi]
          exact hdeg
        rwa [insert_erase hem] at eq
      · refine ⟨b,hbz.symm,?_⟩
        have hp' := insert_erase hem
        rw [not_nonempty_iff_eq_empty.mp hrest, insert_empty_eq] at hp'
        rw [← hp']
        simp [degree,filter_singleton]
    · exact ⟨a,he,ha⟩

def forestPart (U : Finset V) := g.E.filter fun e => ¬ e ⊆ g.H ∧ Disjoint e U

lemma fmem {U : Finset V} (h : g.Adj x y) (hy : y ∉ g.H) (hx' : x ∉ U)
    (hy' : y ∉ U) : ({x,y} : Finset V) ∈ g.forestPart U :=
  mem_filter.mpr ⟨h,fun hh => hy (hh (by simp)),by simp [hx',hy']⟩

lemma peel {U : Finset V} (hu : U = ∅ ∨ U = g.S) (non : (g.forestPart U).Nonempty) (z : V) :
    ∃ x s, x ≠ z ∧ x ∈ g.H ∧ s ∉ g.H ∧ s ∉ U ∧ g.Adj x s ∧
      ∀ y, g.Adj x y → y ∉ g.H → y ∉ U → y = s := by
  have sub : g.forestPart U ⊆ g.E := filter_subset _ _
  obtain ⟨x,hxz,hdeg⟩ := g.leafAway (g.forestPart U) sub
    (fun _ h => (mem_filter.mp h).2.1) non z
  obtain ⟨e,he⟩ := card_eq_one.mp hdeg
  have hm : e ∈ (g.forestPart U).filter (fun e => x ∈ e) := he.symm ▸ mem_singleton_self e
  obtain ⟨hm,hxe⟩ := mem_filter.mp hm
  obtain ⟨s,_,rfl⟩ := endpoint (g.pair _ (sub hm)) hxe
  obtain ⟨had,hn,hd⟩ := mem_filter.mp hm
  have hxU := disjoint_left.mp hd (mem_insert_self _ _)
  have hsU : s ∉ U := disjoint_left.mp hd (by simp)
  have uniq (y) (hy : ({x,y} : Finset V) ∈ g.forestPart U) : y = s := by
    have h : ({x,y} : Finset V) ∈ (g.forestPart U).filter (fun e => x ∈ e) :=
      mem_filter.mpr ⟨hy,by simp⟩
    rw [he,mem_singleton] at h
    exact fromPair h
  have hx : x ∈ g.H := by
    by_contra h
    obtain ⟨y,hy,hne⟩ := g.other (show g.Adj x s from had)
    have hyu : y ∉ U := by
      intro hu'
      rcases hu with rfl | rfl
      · simp at hu'
      have hys := hu'
      have hyl : y ∉ g.H := fun hg => g.sep hg hys
      have hD : ({x,y} : Finset V) ∈ g.D := mem_filter.mpr ⟨hy,by simp [h,hyl]⟩
      have hxs : x ∈ g.S := mem_biUnion.mpr ⟨_,hD,by simp⟩
      exact hxU hxs
    exact hne (uniq y (mem_filter.mpr ⟨hy,fun hs => h (hs (by simp)),by simp [hxU,hyu]⟩))
  have hs : s ∉ g.H := fun h => hn (insert_subset hx (singleton_subset_iff.mpr h))
  exact ⟨x,s,hxz,hx,hs,hsU,had,fun y hy hl hyu => uniq y (g.fmem hy hl hxU hyu)⟩

lemma ordinaryLeaf (non : (g.forestPart ∅).Nonempty) (z : V) :
    ∃ x s, x ≠ z ∧ g.Leaf x s := by
  obtain ⟨x,s,hxz,hx,hs,_,h,hu⟩ := g.peel (Or.inl rfl) non z
  exact ⟨x,s,hxz,hx,hs,h,fun y hy hl => hu y hy hl (notMem_empty _)⟩

lemma noForest (hn : ¬ (g.forestPart ∅).Nonempty) : g.Wins := by
  have all (x y) (h : g.Adj x y) : y ∈ g.H := by
    by_contra hl
    exact hn ⟨_,g.fmem h hl (notMem_empty _) (notMem_empty _)⟩
  obtain ⟨e,he⟩ := g.nonempty
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp (g.pair _ he)
  exact g.twoBare ⟨all _ _ (g.flip (x := x) (y := y) he),all x⟩ ⟨all x y he,all y⟩ hn

lemma leafHigh (h : g.Leaf x s) (e : g.Adj x y) (hn : y ≠ s) : y ∈ g.H := by
  by_contra hl
  exact hn (h.2.2.2 _ e hl)

/- If both leaves use blocked low vertices and there is only one
   low-low edge, the two leaves use up its entire endpoint set. -/
lemma bothBlocked (hx : g.Leaf x s) (hy : g.Leaf y t) (hn : x ≠ y)
    (hs : s ∈ g.S) (ht : t ∈ g.S) (hd : g.D.card ≤ 1) :
    g.Wins ∨ ∃ a b, g.Leaf a b ∧ b ∉ g.S := by
  have hst : s ≠ t := by
    rintro rfl
    exact hn (g.uniqueHigh hs hx.1 hy.1 hx.2.2.1 hy.2.2.1)
  have eq : ({s,t} : Finset V) = g.S := by
    apply eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
    rw [card_pair hst]
    have := g.sBound
    omega
  have clear (a) (ha : a ∈ g.H) (nax : a ≠ x) (nay : a ≠ y)
      (b) (e : g.Adj a b) : b ∉ g.S := by
    rw [← eq,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact nax (g.uniqueHigh hs ha hx.1 e hx.2.2.1)
    · exact nay (g.uniqueHigh ht ha hy.1 e hy.2.2.1)
  by_cases rem : (g.forestPart g.S).Nonempty
  · right
    obtain ⟨a,b,nax,ha,hb,hbs,e,uniq⟩ := g.peel (Or.inr rfl) rem x
    have nay : a ≠ y := by
      intro heq
      subst a
      exact hbs ((hy.2.2.2 _ e hb).symm ▸ ht)
    exact ⟨a,b,⟨ha,hb,e,fun u h hu => uniq u h hu (clear a ha nax nay u h)⟩,hbs⟩
  · left
    have bare (a) (ha : a ∈ g.H) (nax : a ≠ x) (nay : a ≠ y) : g.Bare a := by
      refine ⟨ha,?_⟩
      intro b e
      by_contra hl
      exact rem ⟨_,g.fmem e hl (g.sep ha) (clear _ ha nax nay _ e)⟩
    obtain ⟨a,ea,nas,nay⟩ := g.out hx.1 s y
    have ba := bare a (g.leafHigh hx ea nas) (g.ne ea).symm nay
    obtain ⟨b,eb,nbx,nby⟩ := g.out ba.1 x y
    exact g.twoBare ba (bare b (ba.2 b eb) nbx nby) (g.ne eb)

/- A free leaf can always be matched to its unique low neighbor.
   We need at most two more edges. -/
lemma untouched [Nonempty V] (hs : g.S.card < (g.H.erase x).card) :
    ∃ a, a ∈ g.H ∧ a ≠ x ∧ ∀ b, g.Adj a b → b ∉ g.S := by
  by_contra! bad
  have all (a : V) (ha : a ∈ g.H.erase x) : ∃ b, g.Adj a b ∧ b ∈ g.S :=
    bad _ (mem_erase.mp ha).2 (mem_erase.mp ha).1
  choose! f he hf using all
  refine (not_le.mpr hs) (card_le_card_of_injOn f (fun a ha => hf a ha) ?_)
  intro a ha b hb h
  exact g.uniqueHigh (hf a ha) (mem_erase.mp ha).2 (mem_erase.mp hb).2
    (he a ha) (h.symm ▸ he b hb)

lemma emptyS (hd : g.D.card = 0) : g.S = ∅ :=
  card_eq_zero.mp (by have := g.sBound; omega)

lemma oneMore (h : g.Leaf x s) (hs : s ∉ g.S) (hd : g.D.card ≤ 1)
    (sz : g.H.card = g.D.card + 3) : g.Wins := by
  have lt : g.S.card < (g.H.erase x).card := by
    rw [card_erase_of_mem h.1]
    have := g.sBound
    omega
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨a,ha,hax,un⟩ := g.untouched lt
  obtain ⟨b,eb,hbx,hbs⟩ := g.out ha x s
  have has' : a ≠ s := by intro eq; exact h.2.1 (eq ▸ ha)
  have stage := g.addPair g.start h.2.2.1 eb (g.sep h.1) hs (g.sep ha) (un _ eb)
    hax has' hbx hbs
  exact g.skipLeaf h stage (by simp) (by omega)

lemma twoMore (h : g.Leaf x s) (hd : g.D.card = 0) (sz : g.H.card = 4)
    (ha : a ∈ g.H) (ht : t ∉ g.H) (et : g.Adj a t) (hts : t ≠ s) : g.Wins := by
  have emp := g.emptyS hd
  have fresh (v : V) : v ∉ g.S := by rw [emp]; simp
  obtain ⟨b,eb,hba⟩ := g.other (g.flip et)
  have hb := g.freeNext (fresh t) ht eb
  have hax : a ≠ x := by intro eq; subst a; exact hts (h.2.2.2 _ et ht)
  have hbx : b ≠ x := by intro eq; subst b; exact hts (h.2.2.2 _ (g.flip eb) ht)
  have smaller : ({x,a,b} : Finset V).card < g.H.card := by
    rw [sz]; exact lt_of_le_of_lt card_le_three (by decide)
  obtain ⟨c,hc,hout⟩ := exists_mem_notMem_of_card_lt_card smaller
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨w,ew,hwx,hws⟩ := g.out hc x s
  have hwt : w ≠ t := by
    rintro rfl
    exact (g.lowTwo ht (g.flip et) eb hba.symm (g.flip ew)).elim hout.2.1 hout.2.2
  have hcs : c ≠ s := by intro eq; exact h.2.1 (eq ▸ hc)
  have stage := g.addPair g.start h.2.2.1 ew (fresh x) (fresh s) (fresh c) (fresh w)
    hout.1 hcs hwx hws
  have pick : ∃ u, u ∈ g.H ∧ u ≠ x ∧ u ≠ c ∧ u ≠ w ∧ g.Adj u t := by
    by_cases haw : a = w
    · exact ⟨b,hb,hbx,(Ne.symm hout.2.2),by grind,g.flip eb⟩
    · exact ⟨a,ha,hax,(Ne.symm hout.2.1),haw,et⟩
  obtain ⟨u,hu,hux,huc,huw,eu⟩ := pick
  have hus : u ≠ s := by intro eq; exact h.2.1 (eq ▸ hu)
  have htx : t ≠ x := by intro eq; exact ht (eq.symm ▸ h.1)
  have htc : t ≠ c := by intro eq; exact ht (eq.symm ▸ hc)
  have final := g.step stage eu
    (by simpa [vertices,hux,hus,huc,huw] using fresh u)
    (by simpa [vertices,htx,hts,htc,hwt.symm] using fresh t)
  exact g.skipLeaf h final (by simp) (by omega)

lemma freeLeaf (h : g.Leaf x s) (hs : s ∉ g.S) : g.Wins := by
  have small : g.H.card ≤ 4 := g.small
  by_cases easy : g.H.card ≤ g.D.card + 1 + 1
  · exact g.skipLeaf h (g.step g.start h.2.2.1 (g.sep h.1) hs) (by simp) easy
  by_cases med : g.H.card = g.D.card + 3
  · exact g.oneMore h hs (by omega) med
  have hd : g.D.card = 0 := by omega
  have sz : g.H.card = 4 := by omega
  by_cases extra : ∃ a t, a ∈ g.H ∧ t ∉ g.H ∧ g.Adj a t ∧ t ≠ s
  · obtain ⟨a,t,ha,ht,et,hts⟩ := extra
    exact g.twoMore h hd sz ha ht et hts
  obtain ⟨a,ea,hax⟩ := g.other (g.flip h.2.2.1)
  have ha := g.freeNext hs h.2.1 ea
  have bare (b) (hb : b ∈ (g.H.erase x).erase a) : g.Bare b := by
    obtain ⟨hba,hb'⟩ := mem_erase.mp hb
    obtain ⟨hbx,hB⟩ := mem_erase.mp hb'
    refine ⟨hB,?_⟩
    intro t e
    by_contra ht
    have eq : t = s := Classical.byContradiction fun hn => extra ⟨b,t,hB,ht,e,hn⟩
    subst t
    exact (g.lowTwo h.2.1 (g.flip h.2.2.1) ea hax.symm (g.flip e)).elim hbx hba
  have two : 1 < ((g.H.erase x).erase a).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hax,ha⟩),card_erase_of_mem h.1,sz]
    decide
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp two
  exact g.twoBare (bare _ hb) (bare _ hc) hbc

lemma different (hu : u ∈ g.S) (hx : x ∈ g.H) (hy : y ∈ g.H)
    (eu : g.Adj x u) (ev : g.Adj y v) (hn : x ≠ y) : u ≠ v := by
  intro h
  subst v
  exact hn (g.uniqueHigh hu hx hy eu ev)

/- In the tight four-high, two-low-edge case, the absence of two
   additional disjoint edges would force five different vertices in S. -/
lemma fourTwo (h : g.Leaf x s) (hs : s ∈ g.S) (hd : g.D.card = 2)
    (sz : g.H.card = 4) (ha : a ∈ g.H) (ea : g.Adj x a) : g.Wins := by
  by_contra lose
  obtain ⟨b,eb,hbs,hba⟩ := g.out h.1 s a
  have hx := h.1
  have hb := g.leafHigh h eb hbs
  have hax := (g.ne ea).symm
  have hbx := (g.ne eb).symm
  have smaller : ({x,a,b} : Finset V).card < g.H.card := by
    rw [sz]; exact lt_of_le_of_lt card_le_three (by decide)
  obtain ⟨c,hc,hout⟩ := exists_mem_notMem_of_card_lt_card smaller
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨hcx,hca,hcb⟩ := hout
  have forced {p q r : V} (hp : p ∈ g.H) (hq : q ∈ g.H)
      (ep : g.Adj x p) (er : g.Adj q r)
      (hqx : q ≠ x) (hqp : q ≠ p) (hrx : r ≠ x) (hrp : r ≠ p) : r ∈ g.S := by
    by_contra free
    have st := g.addPair g.start ep er (g.sep hx) (g.sep hp) (g.sep hq) free hqx hqp hrx hrp
    exact lose (g.allHigh st (by omega) (by omega))
  obtain ⟨i,ei,hix,hib⟩ := g.out ha x b
  obtain ⟨j,ej,hjx,hja⟩ := g.out hb x a
  have hi := forced hb ha eb ei hax hba.symm hix hib
  have hj := forced ha hb ea ej hbx hba hjx hja
  have allC {r} (er : g.Adj c r) (hr : r ≠ x) : r ∈ g.S := by
    by_cases hra : r = a
    · exact forced hb hc eb er hcx hcb hr (by grind)
    · exact forced ha hc ea er hcx hca hr hra
  obtain ⟨k',ek,hkx,_⟩ := g.out hc x x
  obtain ⟨l,el,hlx,hlk⟩ := g.out hc x k'
  have hk := allC ek hkx
  have hl := allC el hlx
  have his := g.different hi ha hx ei h.2.2.1 hax
  have hjs := g.different hj hb hx ej h.2.2.1 hbx
  have hji := g.different hj hb ha ej ei hba
  have hks := g.different hk hc hx ek h.2.2.1 hcx
  have hki := g.different hk hc ha ek ei hca
  have hkj := g.different hk hc hb ek ej hcb
  have hls := g.different hl hc hx el h.2.2.1 hcx
  have hli := g.different hl hc ha el ei hca
  have hlj := g.different hl hc hb el ej hcb
  have sub : ({l,k',j,i,s} : Finset V) ⊆ g.S :=
    insert_subset hl (insert_subset hk (insert_subset hj (insert_subset hi (singleton_subset_iff.mpr hs))))
  have ct := card_le_card sub
  rw [card_insert_of_notMem (by simp [hlk,hlj,hli,hls]),
      card_insert_of_notMem (by simp [hkj,hki,hks]),
      card_insert_of_notMem (by simp [hji,hjs]),card_pair his] at ct
  have := g.sBound
  omega

lemma solve : g.Wins := by
  by_cases non : (g.forestPart ∅).Nonempty
  case neg => exact g.noForest non
  obtain ⟨e,he⟩ := g.nonempty
  obtain ⟨z,_,_,_⟩ := card_eq_two.mp (g.pair _ he)
  obtain ⟨x,s,_,h⟩ := g.ordinaryLeaf non z
  by_cases hs : s ∈ g.S
  case neg => exact g.freeLeaf h hs
  by_cases hd : g.D.card ≤ 1
  · obtain ⟨y,t,hn,hy⟩ := g.ordinaryLeaf non x
    by_cases ht : t ∈ g.S
    · rcases g.bothBlocked h hy hn.symm hs ht hd with win | ⟨a,b,hab,hb⟩
      · exact win
      · exact g.freeLeaf hab hb
    · exact g.freeLeaf hy ht
  obtain ⟨a,ea,has',_⟩ := g.out h.1 s s
  have ha := g.leafHigh h ea has'
  by_cases enough : g.H.card ≤ g.D.card + 1
  · exact g.allHigh (g.step g.start ea (g.sep h.1) (g.sep ha)) (by omega) enough
  have small : g.H.card ≤ 4 := g.small
  exact g.fourTwo h hs (by omega) (by omega) ha ea

end G
end ShortForest

theorem Conjectures.Erdos.TuzaShortForestMatchingCover : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let deg := fun (F : Finset (Finset V)) (x : V) => (F.filter (fun e => x ∈ e)).card
    let high := fun F : Finset (Finset V) => (supp F).filter (fun x => 3 ≤ deg F x)
    let core := fun F : Finset (Finset V) =>
      F.Nonempty ∧ (∀ e ∈ F, e.card = 2) ∧ (∀ x ∈ supp F, 2 ≤ deg F x) ∧
      (∀ D : Finset (Finset V), D ⊆ F → D.Nonempty →
        (∀ e ∈ D, ¬ e ⊆ high F) → ∃ x ∈ supp D, deg D x = 1)
    core E → (high E).card ≤ 4 →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint e (high E) → Disjoint f (high E) → Disjoint e f) →
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty)) := by
  classical
  intro V _ _ E supp deg hi core h small low
  obtain ⟨non,pair,md,forest⟩ := h
  let g : ShortForest.G V := ⟨E,non,pair,md,forest,small,low⟩
  exact g.solve
