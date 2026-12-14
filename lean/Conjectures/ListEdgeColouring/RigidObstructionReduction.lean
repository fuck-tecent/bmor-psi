import Mathlib
import Conjectures.ListEdgeColouring.PaletteSpendingCut
import Conjectures.ListEdgeColouring.ComponentPairObstruction
import Conjectures.ListEdgeColouring.SmallestRemovableClass
import Conjectures.ListEdgeColouring.LightClassComponentCap
import Conjectures.ListEdgeColouring.DoubletonSubstitution
import Conjectures.ListEdgeColouring.RigidStarPattern
import Conjectures.ListEdgeColouring.RigidRemovableFactor
import Conjectures.ListEdgeColouring.FrequencyOmissionBudget
import Conjectures.ListEdgeColouring.CooccurrenceAfterMerge
import Conjectures.ListEdgeColouring.RegionalFrequencyOrder
import Conjectures.ListEdgeColouring.IncomparableSupportRoutes
import Conjectures.ListEdgeColouring.RotatingHoleWitness
import Conjectures.ListEdgeColouring.LongBridgeMultiplicity
import Conjectures.ListEdgeColouring.UniqueEndpointSlide
import Conjectures.ListEdgeColouring.TransportedStarPalettes
import Conjectures.ListEdgeColouring.PuncturedEndpointPalettes
import Conjectures.ListEdgeColouring.ActiveSlideInvariants

private theorem LERigid.screen : (by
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
    (Loop → ∀ S k L, Core S k L → Screen S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy
    First Best Core Class Link Cmp Shared Only Bridge Near Block Shift Closed Joint BridgeAll
    ShortLink Cross Count Dominates Slide Hist Walk Ring Orbit Basic Geo Screen loop S k L core
  have budget := Conjectures.ListEdgeColouring.FrequencyOmissionBudget V E ends S k L core
  have joint : Joint S L := Conjectures.ListEdgeColouring.CooccurrenceAfterMerge V E ends S k L core
  have order := Conjectures.ListEdgeColouring.RegionalFrequencyOrder V E ends S k L core
  obtain ⟨paths,pair,big⟩ := Conjectures.ListEdgeColouring.IncomparableSupportRoutes V E ends S k L core
  have rotate := Conjectures.ListEdgeColouring.RotatingHoleWitness V E ends loop S k L core
  have exactSize : Exact S k L := core.1.2.1
  have lower : 2 ≤ k := by
    obtain ⟨a,b,cmp⟩ := pair
    have present (x y) (h : ¬ Supp S L x ⊆ Supp S L y) : x ∈ Pot S L := by
      obtain ⟨e,he,_⟩ := Finset.not_subset.mp h
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨e,hs,hx⟩
    have ne : a ≠ b := by
      intro eq
      apply cmp.1
      rw [eq]
    obtain ⟨e,he⟩ := joint a (present a b cmp.1) b (present b a cmp.2)
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
    obtain ⟨hs,ae⟩ := Finset.mem_filter.mp ha
    have be := (Finset.mem_filter.mp hb).2
    rw [← exactSize e hs,← Finset.card_pair ne]
    apply Finset.card_le_card
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact ae
    · rw [Finset.mem_singleton.mp h]
      exact be
  refine ⟨⟨lower,core.1.1,exactSize,budget⟩,⟨joint,order,paths,pair,big,?_⟩,rotate⟩
  intro noshort
  have triple := Conjectures.ListEdgeColouring.LongBridgeMultiplicity V E ends S L paths noshort
  let P := (Pot S L).offDiag
  let R := fun (z : ℕ × ℕ) (e : E) => z.1 ∈ L e ∧ z.2 ∈ L e
  have row (z : ℕ × ℕ) : Finset.bipartiteAbove R S z = Shared S L z.1 z.2 := by
    ext e
    rw [Finset.mem_bipartiteAbove,Finset.mem_inter,Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  have col (e) (hs : e ∈ S) : Finset.bipartiteBelow R P e = (L e).offDiag := by
    ext z
    rw [Finset.mem_bipartiteBelow,Finset.mem_offDiag,Finset.mem_offDiag]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩,fun h =>
      ⟨⟨Finset.mem_biUnion.mpr ⟨e,hs,h.1⟩,Finset.mem_biUnion.mpr ⟨e,hs,h.2.1⟩,h.2.2⟩,h.1,h.2.1⟩⟩
  let C := fun z : ℕ × ℕ => Cmp S L z.1 z.2
  have cross : P.filter C = Cross S L := by
    ext z
    rw [Finset.mem_filter,Finset.mem_offDiag,Finset.mem_filter,Finset.mem_product]
    constructor
    · exact fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨⟨ha,hb,?_⟩,hc⟩
      intro eq
      apply hc.1
      rw [eq]
  change (Pot S L).card * ((Pot S L).card-1) + 2 * (Cross S L).card ≤ _
  calc
    _ = ∑ z ∈ P, (1 + if C z then 2 else 0) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter C (fun _ => 2),cross,
        Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,Nat.mul_one]
      unfold P
      rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one,Nat.mul_comm 2]
    _ ≤ ∑ z ∈ P, (Finset.bipartiteAbove R S z).card := by
      apply Finset.sum_le_sum
      intro z hz
      rw [row]
      obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hz
      split
      · next cmp => exact triple z.1 z.2 cmp
      · exact Finset.card_pos.mpr (joint z.1 ha z.2 hb)
    _ = ∑ e ∈ S, (Finset.bipartiteBelow R P e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ _e ∈ S, k * (k-1) := by
      apply Finset.sum_congr rfl
      intro e hs
      rw [col e hs,Finset.offDiag_card,exactSize e hs,Nat.mul_sub,Nat.mul_one]
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_assoc]

private theorem LERigid.unchanged : (by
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
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Untouched : SetE → Lists → E → Color → Prop := fun S L e c => ∃ f, Slide S L e c f (Shift c e (c f)) ∧ L f = L e
    let Dormant : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → Untouched S L e c
    (Loop → ∀ S k L, Core S k L → Rigid S L → ¬ ShortLink S L → Dormant S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy
    First Best Core Link Shared Only Near Block Moves Shift Rigid ShortLink Slide Untouched
    Dormant loop S k L core rigid noshort e c near
  obtain ⟨u,v,edge⟩ : ∃ u v, ends e = s(u,v) :=
    Sym2.inductionOn (f := fun z => ∃ u v, z = s(u,v)) (ends e) (fun x y => ⟨x,y,rfl⟩)
  have arms := Conjectures.ListEdgeColouring.UniqueEndpointSlide V E ends loop S k L core rigid e c near
  have rev : ends e = s(v,u) := edge.trans Sym2.eq_swap
  obtain ⟨f,left,_⟩ := arms u v edge
  obtain ⟨g,right,_⟩ := arms v u rev
  by_cases hf : L f = L e
  · exact ⟨f,left.2.2.2,hf⟩
  by_cases hg : L g = L e
  · exact ⟨g,right.2.2.2,hg⟩
  obtain ⟨nf,fs⟩ := Finset.mem_erase.mp left.1
  obtain ⟨ng,gs⟩ := Finset.mem_erase.mp right.1
  have missing (d) (ds : d ∈ S) (hd : L d ≠ L e) : ∃ a ∈ L e, a ∉ L d := by
    apply Finset.not_subset.mp
    intro inc
    exact hd (Finset.eq_of_subset_of_card_le inc (by
      rw [core.1.2.1 d ds,core.1.2.1 e near.1])).symm
  obtain ⟨a,ae,ag⟩ := missing g gs hg
  obtain ⟨b,be,bf⟩ := missing f fs hf
  obtain ⟨p,fp⟩ := Sym2.mem_iff_exists.mp left.2.1
  obtain ⟨q,gq⟩ := Sym2.mem_iff_exists.mp right.2.1
  have transport := Conjectures.ListEdgeColouring.TransportedStarPalettes
    V E ends loop S k L core rigid e c
  have lf := transport u v f p edge fp left
  have lg := transport v u g q rev gq right
  have union := (Conjectures.ListEdgeColouring.PuncturedEndpointPalettes
    V E ends loop S k L core rigid e c near u v edge).1.1
  have cover : L e ⊆ L f ∪ L g := by
    rw [← union]
    exact Finset.union_subset_union lf.2.2.2.2 lg.2.2.2.2
  have af := (Finset.mem_union.mp (cover ae)).resolve_right ag
  have bg := (Finset.mem_union.mp (cover be)).resolve_left bf
  have sep : ¬ Adj f g := by
    rintro ⟨_,w,wf,wg⟩
    rw [fp,Sym2.mem_iff] at wf
    rw [gq,Sym2.mem_iff] at wg
    have uv : u ≠ v := by
      intro h
      apply loop e
      rw [edge,Sym2.mk_isDiag_iff]
      exact h
    have pq : p = q := by
      have vp := lf.1
      have uq := lg.1
      rcases wf with h|h <;> rcases wg with j|j
      · exact (uv (h.symm.trans j)).elim
      · exact (uq (h.symm.trans j)).elim
      · exact (vp (j.symm.trans h)).elim
      · exact h.symm.trans j
    apply ag
    have eq : L f = L g := by
      rw [← lf.2.2.2.1,← lg.2.2.2.1,pq]
    exact eq ▸ af
  have ue : u ∈ ends e := by rw [edge]; exact Sym2.mem_mk_left _ _
  have ve : v ∈ ends e := by rw [edge]; exact Sym2.mem_mk_right _ _
  apply False.elim
  apply noshort
  refine ⟨a,b,f,e,g,?_,?_,?_,⟨nf,u,left.2.1,ue⟩,⟨ng.symm,v,ve,right.2.1⟩,sep⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨fs,af⟩,fun h => bf (Finset.mem_filter.mp h).2⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨gs,bg⟩,fun h => ag (Finset.mem_filter.mp h).2⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨near.1,ae⟩,Finset.mem_filter.mpr ⟨near.1,be⟩⟩

private theorem LERigid.changes : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Untouched : SetE → Lists → E → Color → Prop := fun S L e c => ∃ f, Slide S L e c f (Shift c e (c f)) ∧ L f = L e
    let Dormant : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → Untouched S L e c
    let Calm : SetE → Lists → Prop := fun S L => ∀ e c f d g b, Slide S L e c f d → Slide S L f d g b → e ≠ g → L e = L f ∨ L f = L g
    (∀ S L, Rigid S L → Dormant S L → Calm S L ∧ ∀ m p z, Walk S L m p z → 2*((Finset.range m).filter (fun i => L (p i) ≠ L (p (i+1)))).card ≤ m+1)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Link Near Block Moves Shift Rigid Slide
    Walk Untouched Dormant Calm S L rigid dormant
  have calm : Calm S L := by
    intro e c f d g b first next ne
    obtain ⟨_,_,a,back,_⟩ := Conjectures.ListEdgeColouring.ActiveSlideInvariants
      V E ends S L e c f d first
    have rev : Slide S L f d e a := back
    obtain ⟨h,unchanged,same⟩ := dormant f d next.1
    have mem (i t) (step : Slide S L f d i t) : d i ∈ Moves S L f d :=
      Finset.mem_filter.mpr ⟨step.2.1,by rw [step.2.2.1,Finset.card_singleton]⟩
    have inject (i j t u) (x : Slide S L f d i t) (y : Slide S L f d j u)
        (eq : d i = d j) : i = j := by
      have sing : ({i} : Finset E) = {j} := by rw [← x.2.2.1,eq,y.2.2.1]
      exact Finset.singleton_inj.mp sing
    have diff : d e ≠ d g := fun eq => ne (inject e g a b rev next eq)
    have pair : ({d e,d g} : Finset ℕ) = Moves S L f d := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact mem e a rev
        · rw [Finset.mem_singleton.mp hx]
          exact mem g b next
      · rw [rigid f d next.1,Finset.card_pair diff]
    have mh := mem h _ unchanged
    rw [← pair,Finset.mem_insert,Finset.mem_singleton] at mh
    rcases mh with x|x
    · rw [inject h e _ _ unchanged rev x] at same
      exact Or.inl same
    · rw [inject h g _ _ unchanged next x] at same
      exact Or.inr same.symm
  refine ⟨calm,?_⟩
  intro m p z walk
  let D := fun i => L (p i) ≠ L (p (i+1))
  let T := fun i => (Finset.range i).filter D
  have counts (i) : (T (i+1)).card = (T i).card + if D i then 1 else 0 := by
    have no : i ∉ T i := fun h => (Nat.lt_irrefl i) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    change ((Finset.range (i+1)).filter D).card = _
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h : D i
    · rw [ite_eq_left h,ite_eq_left h,Finset.card_insert_of_notMem no]
    · rw [ite_eq_right h,ite_eq_right h,Nat.add_zero]
  have bound (n : ℕ) : n ≤ m → 2 * (T n).card ≤ n+1 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [T]
    | one =>
      intro _
      have le := Finset.card_filter_le (Finset.range 1) D
      rw [Finset.card_range] at le
      exact Nat.mul_le_mul_left 2 le
    | more n ih _ =>
      intro h
      have old := ih (by omega)
      have limit := calm _ _ _ _ _ _ (walk.2.1 n (by omega)) (walk.2.1 (n+1) (by omega))
        (walk.2.2 n h)
      rw [counts (n+1),counts n]
      rcases limit with eq|eq
      · rw [ite_eq_right (show ¬ D n from fun hn => hn eq)]
        split <;> omega
      · rw [ite_eq_right (show ¬ D (n+1) from fun hn => hn eq)]
        split <;> omega
  exact bound m le_rfl

theorem Conjectures.ListEdgeColouring.RigidObstructionReduction : (by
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
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    let Short : SetE → ℕ → SetE → Prop := fun S k D => D ⊆ S ∧ Match D ∧ Plain (S \ D) (k-1) ∧ ∀ F ⊆ S, Match F → Plain (S \ F) (k-1) → D.card ≤ F.card
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Reach : SetE → E → E → Prop := fun T => Relation.ReflTransGen (fun e f => e ∈ T ∧ f ∈ T ∧ Adj e f)
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Light : SetE → ℕ → SetE → Prop := fun S k D => Short S k D ∧ 2 ≤ D.card ∧ ∀ c, Proper (S \ D) c → ((S \ D).image c).card ≤ k-1 → ∀ a ∈ (S \ D).image c, (∀ e ∈ D, ∃ f ∈ S \ D, c f = a ∧ Adj e f) ∧ ∀ T, Closed (D ∪ Class (S \ D) c a) T → (D ∩ T).card ≤ (Class (S \ D) c a ∩ T).card
    let Double : SetE → ℕ → Lists → SetE → Prop := fun S k L D => D.card = 2 → ∀ e ∈ D, ∀ f ∈ S \ D, ∀ c, Proper (S \ D) c → ((S \ D).image c).card ≤ k-1 → (∀ g ∈ S \ D, c g = c f → Adj e g → g = f) → (∀ h ∈ D.erase e, ¬ Adj f h) → ∀ h ∈ D.erase e, Disjoint (L f) (L h)
    let TwoTest : SetE → ℕ → Lists → Prop := fun S k L => ∀ T ⊆ S, Plain (S \ T) (k-2) → ∀ c a b, a ≠ b → Proper T c → (∀ e ∈ T, c e = a ∨ c e = b) → ∃ e ∈ T, ∃ f ∈ T, Reach T e f ∧ c e ∉ L e ∧ Equiv.swap a b (c f) ∉ L f
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let Calm : SetE → Lists → Prop := fun S L => ∀ e c f d g b, Slide S L e c f d → Slide S L f d g b → e ≠ g → L e = L f ∨ L f = L g
    let Floor : SetE → ℕ → Prop := fun S k => ∀ D ⊆ S, Match D → Plain (S \ D) (k-1) → (∀ e ∈ S, ∀ v ∈ ends e, ∃! f, f ∈ D ∧ v ∈ ends f) ∧ k*D.card = S.card
    let Basic : SetE → ℕ → Lists → Prop := fun S k L => 2 ≤ k ∧ Plain S k ∧ Exact S k L ∧ (∀ a, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card*(S.card-k)
    let Packs : SetE → ℕ → Lists → Prop := fun S k L => TwoTest S k L ∧ ∃ D, Light S k D ∧ Double S k L D ∧ ∀ a, ∃ e ∈ D, a ∉ L e
    let Geo : SetE → ℕ → Lists → Prop := fun S k L => Joint S L ∧ Dominates S L ∧ BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card ∧ (¬ ShortLink S L → Count S k L)
    let Screen : SetE → ℕ → Lists → Prop := fun S k L => Basic S k L ∧ Geo S k L ∧ Orbit S L
    let Tight : SetE → ℕ → Lists → Prop := fun S k L => Rigid S L ∧ Reg S k ∧ Floor S k ∧ (¬ ShortLink S L → Calm S L)
    (Loop → ∀ S k L, Core S k L → Rigid S L → (Screen S k L → Packs S k L → Tight S k L → Sol S L) → False)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy
    First Best Core Class Link Star Match Short Cmp Shared Only Reach Bridge Near Block Moves
    Shift Rigid Closed Light Double TwoTest Joint BridgeAll ShortLink Cross Count Dominates Par
    Full Slide Hist Walk Ring Orbit Reg Calm Floor Basic Packs Geo Screen Tight
    loop S k L core rigid close
  have screen : Screen S k L := LERigid.screen V E ends loop S k L core
  have hk : 2 ≤ k := screen.1.1
  have cut := Conjectures.ListEdgeColouring.PaletteSpendingCut V E ends S k L core
  have two : TwoTest S k L :=
    Conjectures.ListEdgeColouring.ComponentPairObstruction V E ends S k L cut hk
  obtain ⟨D,short,size,omission⟩ := Conjectures.ListEdgeColouring.SmallestRemovableClass V E ends S k L core
  have light : Light S k D := Conjectures.ListEdgeColouring.LightClassComponentCap
    V E ends S k D short size (by omega)
  have double : Double S k L D :=
    Conjectures.ListEdgeColouring.DoubletonSubstitution V E ends S k L D core short
  have packs : Packs S k L := ⟨two,D,light,double,omission⟩
  have reg := (Conjectures.ListEdgeColouring.RigidStarPattern V E ends loop S k L core rigid).1
  have floor := Conjectures.ListEdgeColouring.RigidRemovableFactor V E ends loop S k L core rigid
  apply core.1.2.2
  apply close screen packs
  refine ⟨rigid,reg,floor,?_⟩
  intro noShort
  have same := LERigid.unchanged V E ends loop S k L core rigid noShort
  exact (LERigid.changes V E ends S L rigid same).1
