import Mathlib

noncomputable section
namespace T357
open Finset
open scoped Classical
variable {V E : Type} (t : E → Sym2 V)

def adj (i j : E) : Prop := i ≠ j ∧ ∃ v, v ∈ t i ∧ v ∈ t j
def star (T : Finset E) (v : V) := T.filter fun i => v ∈ t i
def rim (S : Finset E) (e : E) (c : E → ℕ) (v : V) := (star t (S.erase e) v).image c
def proper (S : Finset E) (c : E → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, adj t i j → c i ≠ c j
def fits (S : Finset E) (L : E → Finset ℕ) (c : E → ℕ) :=
  proper t S c ∧ ∀ i ∈ S, c i ∈ L i
def block (S : Finset E) (c : E → ℕ) (e : E) (a : ℕ) :=
  (S.filter (adj t e)).filter fun i => c i = a

lemma exclusive {T : Finset E} {c : E → ℕ} (h : proper t T c) (v : V) :
    Set.InjOn c (star t T v) := by
  intro i hi j hj eq
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  by_contra ne
  exact h i a j d ⟨ne,v,b,e⟩ eq

lemma cap {S : Finset E} {k : ℕ} (plain : ∃ d, proper t S d ∧ (S.image d).card ≤ k)
    (v : V) : (star t S v).card ≤ k := by
  obtain ⟨d,hd,size⟩ := plain
  rw [← card_image_iff.mpr (exclusive t hd v)]
  exact (card_le_card (image_subset_image (filter_subset _ _))).trans size

lemma appears {S : Finset E} {L : E → Finset ℕ} {e : E} {c : E → ℕ}
    (none : ¬ ∃ d, fits t S L d) (near : fits t (S.erase e) L c)
    {a : ℕ} (ha : a ∈ L e) : (block t S c e a).Nonempty := by
  by_contra h
  have other (j : E) (hj : j ∈ S) (ae : adj t e j) : c j ≠ a :=
    fun he => h ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,ae⟩,he⟩⟩
  apply none
  refine ⟨Function.update c e a, ?_, ?_⟩
  · intro i hi j hj ij
    by_cases ie : i = e
    · subst i
      rw [Function.update_self,Function.update_of_ne (Ne.symm ij.1)]
      exact Ne.symm (other j hj ij)
    rw [Function.update_of_ne ie]
    by_cases je : j = e
    · subst j
      rw [Function.update_self]
      obtain ⟨v,vi,ve⟩ := ij.2
      exact other i hi ⟨Ne.symm ij.1,v,ve,vi⟩
    rw [Function.update_of_ne je]
    exact near.1 i (mem_erase.mpr ⟨ie,hi⟩) j (mem_erase.mpr ⟨je,hj⟩) ij
  · intro i hi
    by_cases h : i = e
    · subst i
      rw [Function.update_self]
      exact ha
    rw [Function.update_of_ne h]
    exact near.2 i (mem_erase.mpr ⟨h,hi⟩)

lemma palette {S : Finset E} {L : E → Finset ℕ} {k : ℕ}
    (plain : ∃ d, proper t S d ∧ (S.image d).card ≤ k)
    (exactL : ∀ i ∈ S, (L i).card = k) (none : ¬ ∃ d, fits t S L d)
    {e : E} {c : E → ℕ} (he : e ∈ S) (near : fits t (S.erase e) L c)
    (rigid : ((L e).filter fun a => (block t S c e a).card = 1).card = 2)
    {u v : V} (ends : t e = s(u,v)) :
    ∃ a ∈ L e, a ∉ rim t S e c v ∧ (∀ b ∈ L e, b ∉ rim t S e c v → b = a) ∧
      rim t S e c v = (L e).erase a ∧
      ∃ i ∈ S.erase e, u ∈ t i ∧ c i = a ∧ block t S c e a = {i} := by
  let M := (L e).filter fun a => (block t S c e a).card = 1
  have size (w : V) (hw : w ∈ t e) : (rim t S e c w).card < (L e).card := by
    have sub : star t (S.erase e) w ⊆ (star t S w).erase e := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨(mem_erase.mp h).2,g⟩⟩
    rw [exactL e he]
    exact lt_of_le_of_lt (card_image_le.trans (card_le_card sub))
      ((card_erase_lt_of_mem (show e ∈ star t S w from mem_filter.mpr ⟨he,hw⟩)).trans_le (cap t plain w))
  have forced {w z : V} (hz : t e = s(w,z)) {a : ℕ} (ha : a ∈ L e)
      (hz' : a ∉ rim t S e c z) :
      a ∈ M ∧ a ∈ rim t S e c w ∧
      ∃ i ∈ S.erase e, w ∈ t i ∧ c i = a ∧ block t S c e a = {i} := by
    have key (i) (hi : i ∈ block t S c e a) : i ∈ star t (S.erase e) w ∧ c i = a := by
      obtain ⟨b,hc⟩ := mem_filter.mp hi
      obtain ⟨si,ne,y,ye,yi⟩ := mem_filter.mp b
      have se : i ∈ S.erase e := mem_erase.mpr ⟨Ne.symm ne,si⟩
      rw [hz] at ye
      rcases Sym2.mem_iff.mp ye with rfl | rfl
      · exact ⟨mem_filter.mpr ⟨se,yi⟩,hc⟩
      · exact (hz' (mem_image.mpr ⟨i,mem_filter.mpr ⟨se,yi⟩,hc⟩)).elim
    obtain ⟨i,hi⟩ := appears t none near ha
    obtain ⟨si,ci⟩ := key i hi
    have eq : block t S c e a = {i} := by
      ext j
      rw [mem_singleton]
      exact ⟨fun hj => exclusive t near.1 w (key j hj).1 si ((key j hj).2.trans ci.symm),
        fun h => h.symm ▸ hi⟩
    exact ⟨mem_filter.mpr ⟨ha,card_eq_one.mpr ⟨i,eq⟩⟩,mem_image.mpr ⟨i,si,ci⟩,
      i,(mem_filter.mp si).1,(mem_filter.mp si).2,ci,eq⟩
  have eu : u ∈ t e := by rw [ends]; exact Sym2.mem_mk_left _ _
  have ev : v ∈ t e := by rw [ends]; exact Sym2.mem_mk_right _ _
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card (size v ev)
  obtain ⟨b,hb,nb⟩ := exists_mem_notMem_of_card_lt_card (size u eu)
  obtain ⟨am,au,aw⟩ := forced ends ha na
  obtain ⟨bm,bv,_⟩ := forced (ends.trans Sym2.eq_swap) hb nb
  have ab : a ≠ b := fun h => na (h.symm ▸ bv)
  have em : M = {a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact am
      rw [mem_singleton.mp h]
      exact bm
    · rw [show M.card = 2 from rigid]
      simp [ab]
  have uniq (y) (hy : y ∈ L e) (ny : y ∉ rim t S e c v) : y = a := by
    have ym := (forced ends hy ny).1
    rw [em,mem_insert,mem_singleton] at ym
    exact ym.resolve_right (fun h => ny (h.symm ▸ bv))
  refine ⟨a,ha,na,uniq,?_,aw⟩
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    exact Classical.byContradiction fun n => ne (uniq i h n)
  · rw [card_erase_of_mem ha]
    have := size v ev
    omega

lemma exchanged {S : Finset E} {L : E → Finset ℕ} {e f : E} {c d : E → ℕ}
    (near : fits t (S.erase e) L c) (listed : c f ∈ L e)
    (solo : block t S c e (c f) = {f}) (de : d e = c f)
    (rest : ∀ i, i ≠ e → d i = c i) :
    fits t (S.erase f) L d := by
  have safe (j : E) (hj : j ∈ S.erase f) (h : adj t e j) : d e ≠ d j := by
    rw [de,rest j (Ne.symm h.1)]
    intro eq
    have b : j ∈ block t S c e (c f) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp hj).2,h⟩,eq.symm⟩
    rw [solo,mem_singleton] at b
    exact (mem_erase.mp hj).1 b
  constructor
  · intro i hi j hj h
    by_cases ie : i = e
    · subst i
      exact safe j hj h
    by_cases je : j = e
    · subst j
      obtain ⟨u,ui,ue⟩ := h.2
      exact Ne.symm (safe i hi ⟨Ne.symm h.1,u,ue,ui⟩)
    rw [rest i ie,rest j je]
    exact near.1 i (mem_erase.mpr ⟨ie,(mem_erase.mp hi).2⟩)
      j (mem_erase.mpr ⟨je,(mem_erase.mp hj).2⟩) h
  · intro i hi
    by_cases ie : i = e
    · rw [ie,de]
      exact listed
    rw [rest i ie]
    exact near.2 i (mem_erase.mpr ⟨ie,(mem_erase.mp hi).2⟩)

lemma augment {S : Finset E} {e f : E} {c d : E → ℕ} {y : V}
    (he : e ∈ S.erase f) (hy : y ∈ t e) (de : d e = c f)
    (rest : ∀ i, i ≠ e → i ≠ f → d i = c i) :
    rim t S f d y = insert (c f) (rim t S e c y) := by
  have here : c f ∈ rim t S f d y := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hy⟩,de⟩
  ext a
  rw [mem_insert]
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨si,yi⟩ := mem_filter.mp hi
    by_cases ie : i = e
    · exact .inl ((congrArg d ie).trans de)
    exact .inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨ie,(mem_erase.mp si).2⟩,yi⟩,
      (rest i ie (mem_erase.mp si).1).symm⟩)
  · rintro (rfl|ha)
    · exact here
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨si,yi⟩ := mem_filter.mp hi
    by_cases hif : i = f
    · rw [hif]
      exact here
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨hif,(mem_erase.mp si).2⟩,yi⟩,
      rest i (mem_erase.mp si).1 hif⟩


lemma bound : (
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
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Pal : SetE → Color → V → Finset ℕ := fun T c v => (Star T v).image c
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Rim : SetE → E → Color → V → Finset ℕ := fun S e c u => Pal (S.erase e) c u
    let Arm : SetE → Lists → E → Color → V → V → E → Prop := fun S L e c u v f => f ∈ S.erase e ∧ u ∈ ends f ∧ c f ∈ Rim S e c u \ Rim S e c v ∧ Slide S L e c f (Shift c e (c f))
    (Loop → ∀ S k L, Core S k L → Rigid S L → ∀ e c u v f w, ends e = s(u,v) → ends f = s(u,w) → Arm S L e c u v f → let d := Shift c e (c f); v ≠ w ∧ Rim S f d u = Rim S e c u ∧ Rim S f d v = L e ∧ Rim S e c w = L f ∧ Rim S e c u ⊆ L f)
) := by
  classical
  intro V E inst ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best
    Core Link Star Near Block Moves Shift Pal Rigid Slide Rim Arm loop S k L core rig e c u v f w ee ef arm d
  have eqb (z : E) (d : Color) (a : ℕ) : block ends S d z a = Block S d z a := by
    ext i
    simp [block,Block,Link,Adj,adj]
  have rigid (z : E) (d : Color) (h : Near S L z d) :
      ((L z).filter fun a => (block ends S d z a).card = 1).card = 2 := by
    simp only [eqb]
    exact rig z d h
  obtain ⟨hf,uf,diff,near,listed,solo,_⟩ := arm
  have de : d e = c f := Function.update_self _ _ _
  have rest (i) (hi : i ≠ e) : d i = c i := Function.update_of_ne hi _ _
  have wf : w ∈ ends f := by rw [ef]; exact Sym2.mem_mk_right _ _
  have ue : u ∈ ends e := by rw [ee]; exact Sym2.mem_mk_left _ _
  have ve : v ∈ ends e := by rw [ee]; exact Sym2.mem_mk_right _ _
  have miss : c f ∉ rim ends S e c v := (mem_sdiff.mp diff).2
  have vw : v ≠ w := fun h => miss (mem_image_of_mem c (mem_filter.mpr ⟨hf,h.symm ▸ wf⟩))
  have we : w ∉ ends e := by
    rw [ee]
    intro h
    rcases Sym2.mem_iff.mp h with z | z
    · apply loop f
      rw [ef,z]
      exact Sym2.mk_isDiag_iff.mpr rfl
    · exact vw z.symm
  have he : e ∈ S.erase f := mem_erase.mpr ⟨Ne.symm (mem_erase.mp hf).1,near.1⟩
  have df : Near S L f d :=
    ⟨(mem_erase.mp hf).2,exchanged ends near.2 listed ((eqb _ _ _).trans solo) de rest⟩
  have mw : c f ∉ rim ends S f d w := by
    intro h
    obtain ⟨i,hi,hc⟩ := mem_image.mp h
    obtain ⟨si,wi⟩ := mem_filter.mp hi
    have ne : i ≠ e := fun z => we (z ▸ wi)
    exact near.2.1 i (mem_erase.mpr ⟨ne,(mem_erase.mp si).2⟩) f hf
      ⟨(mem_erase.mp si).1,w,wi,wf⟩ ((rest i ne).symm.trans hc)
  have flip (y : V) (hy : y ∈ ends e) :
      rim ends S f d y = insert (c f) (rim ends S e c y) :=
    augment ends he hy de (fun i hi _ => rest i hi)
  have stay : rim ends S f d u = rim ends S e c u :=
    (flip u ue).trans (insert_eq_of_mem (mem_sdiff.mp diff).1)
  have lf := near.2.2 f hf
  refine ⟨vw,stay,?_,?_,?_⟩
  · obtain ⟨a,ha,_,uniq,eq,_⟩ := palette ends core.1.1 core.1.2.1 core.1.2.2
      near.1 near.2 (rigid e c near) ee
    exact (flip v ve).trans (by rw [eq,uniq _ listed miss,insert_erase ha])
  · obtain ⟨a,ha,_,uniq,eq,_⟩ := palette ends core.1.1 core.1.2.1 core.1.2.2
      df.1 df.2 (rigid f d df) ef
    have rev : rim ends S e c w = insert (c f) (rim ends S f d w) :=
      (augment ends (c := d) (d := c) hf wf de.symm
        (fun i _ hi => (rest i hi).symm)).trans (by rw [de])
    exact rev.trans (by rw [eq,uniq _ lf mw,insert_erase ha])
  · obtain ⟨a,_,_,_,eq,_⟩ := palette ends core.1.1 core.1.2.1 core.1.2.2
      df.1 df.2 (rigid f d df) (ef.trans Sym2.eq_swap)
    change rim ends S e c u ⊆ L f
    rw [← stay,eq]
    exact erase_subset _ _

end T357
end

theorem Conjectures.ListEdgeColouring.TransportedStarPalettes : (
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
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Pal : SetE → Color → V → Finset ℕ := fun T c v => (Star T v).image c
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Rim : SetE → E → Color → V → Finset ℕ := fun S e c u => Pal (S.erase e) c u
    let Arm : SetE → Lists → E → Color → V → V → E → Prop := fun S L e c u v f => f ∈ S.erase e ∧ u ∈ ends f ∧ c f ∈ Rim S e c u \ Rim S e c v ∧ Slide S L e c f (Shift c e (c f))
    (Loop → ∀ S k L, Core S k L → Rigid S L → ∀ e c u v f w, ends e = s(u,v) → ends f = s(u,w) → Arm S L e c u v f → let d := Shift c e (c f); v ≠ w ∧ Rim S f d u = Rim S e c u ∧ Rim S f d v = L e ∧ Rim S e c w = L f ∧ Rim S e c u ⊆ L f)
) := by
  classical
  exact T357.bound
