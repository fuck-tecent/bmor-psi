import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Separation

/-
Verify all simultaneous joint uses and select two linked labels per packed node.
-/

section

open Finset
namespace E611

variable {J m d : ℕ} {L : Fin m → Type} {D : Device J m d L}
  {t u : Kind d} {a b : Label J L} {s r s' r' : Slot J m} {c c' : Ctx L}

private theorem first_fixed (hne : t ≠ u)
    (hs : AtKey D t a s c) (hr : AtKey D u b r c)
    (hs' : AtKey D t a s' c') (hr' : AtKey D u b r' c')
    (h : s.1 ≤ r.1) (ha : s.1 ≤ s'.1) (hb : s.1 ≤ r'.1) : s = s' := by
  apply key_force ha
  rw [hs.eq (by omega), hs'.eq (by omega)]
  refine common_of_key hne hs hr le_rfl h ?_ ?_
  · rw [← hs'.eq (by omega)]
    exact point_mem ha
  · rw [← hr'.eq (by omega)]
    exact point_mem hb

private theorem earlier_fixed (hne : t ≠ u)
    (hs : AtKey D t a s c) (hr : AtKey D u b r c)
    (hs' : AtKey D t a s' c') (hr' : AtKey D u b r' c')
    (h : s.1 ≤ r.1) : s = s' := by
  rcases le_total s'.1 r'.1 with h' | h'
  · rcases le_total s.1 s'.1 with e | e
    · exact first_fixed hne hs hr hs' hr' h e (e.trans h')
    · exact (first_fixed hne hs' hr' hs hr h' e (e.trans h)).symm
  · rcases le_total s.1 r'.1 with e | e
    · exact first_fixed hne hs hr hs' hr' h (e.trans h') e
    · have er := first_fixed hne.symm hr' hs' hr hs h' (e.trans h) e
      subst r'
      exact first_fixed hne hs hr hs' hr' h (h.trans h') h

private theorem beyond_key {i : Fin m} (hk : Key i c c')
    (hr : AtKey D u b r c) (hr' : AtKey D u b r' c') (hne : r ≠ r') :
    i.val + 2 ≤ r.1.val := by
  by_contra! h
  apply hne
  rcases le_total r.1 r'.1 with e | e
  · apply key_force e
    rw [hr.eq (by omega), hr'.eq (by omega)]
    exact hk _ (by omega)
  · symm
    apply key_force e
    rw [hr'.eq (by omega), hr.eq (by omega)]
    exact (hk _ (by omega)).symm

private theorem tree_agrees {i : Fin m} (h : i.val + 2 ≤ r.1.val)
    {x : Bits (height J m)} (hx : x ∈ tree D u b r) :
    Agree (unitSize J (i.val+1)) x b.1.1.1 := by
  have he : Agree (unitSize J (i.val+1)) (point D u b r).1 b.1.1.1 :=
    (D.preserve u b.1 r.1 r.2 i h).1
  have hdep := (unit_mono J (show i.val + 1 ≤ r.1.val by omega)).trans (dep_min J r.1 (b.2 r))
  exact ((mem_tree.mp hx).mono hdep).symm.trans he

private theorem fixed_safe (hs : AtKey D t a s c) (hr : AtKey D u b r c)
    (hs' : AtKey D t a s c') (hr' : AtKey D u b r' c')
    {f g : Equiv.Perm (Bits (height J m))} (hf : Preserves f) (hg : Preserves g)
    (hdeep : unitSize J m ≤ dep J s.1 (a.2 s) →
      Disjoint ((tree D t a s).image f) ((marked D c).image g))
    (hdis : Disjoint ((tree D t a s).image f) ((tree D u b r).image g)) :
    Disjoint ((tree D t a s).image f) ((tree D u b r').image g) := by
  by_cases e : r = r'
  · subst r'
    exact hdis
  rcases dep_low J s.1 (a.2 s) with hl | hd
  · have hk : Key s.1 c c' := Key.trans (Key.symm hs) hs'
    have h := beyond_key hk hr hr' e
    have h' := beyond_key hk.symm hr' hr (Ne.symm e)
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    let y := (point D u b r).1
    have hy : y ∈ tree D u b r := mem_tree.mpr (Agree.refl _ _)
    have hxy := ((tree_agrees h' hx).trans (tree_agrees h hy).symm).mono hl.le
    have hgy : g y ∈ (tree D t a s).image f := by
      unfold tree at hz ⊢
      rw [hf.image_cyl, mem_cyl] at hz ⊢
      exact hz.trans ((hg _ _ _).mp hxy)
    exact disjoint_left.mp hdis hgy (mem_image_of_mem _ hy)
  · exact (hdeep hd).mono_right (image_subset_image (hr.other e))

theorem safeUse : SafeUse := by
  intro J m d L D t u a b s r s' r' c c' hne hs hr hs' hr'
  have left := earlier_fixed hne hs hr hs' hr'
  have right := earlier_fixed hne.symm hr hs hr' hs'
  refine ⟨fun h => ⟨left h.le, right h.ge⟩, ?_⟩
  intro f g hf hg hdeep hdeep' hdis
  rcases le_total s.1 r.1 with h | h
  · obtain rfl := left h
    exact fixed_safe hs hr hs' hr' hf hg hdeep hdis
  · obtain rfl := right h
    exact (fixed_safe hr hs hr' hs' hg hf hdeep' hdis.symm).symm

end E611

end

section

open Finset
open scoped Classical
namespace E611

variable {J m d M : ℕ} {L : Fin m → Type} {D : Device J m d L}
  {p : Fin d → Equiv.Perm (Bits (height J m))} {c c' : Ctx L}
  {z w v : Token (height J m) d M} {x y x' y' : Finset (Bits (height J m))}

private def ClearAt (D : Device J m d L) (c : Ctx L) (x : Finset (Bits (height J m)))
    (f g : Equiv.Perm (Bits (height J m))) : Prop :=
  ∀ h a, x = cyl h a → h ≤ height J m → unitSize J m ≤ h →
    Disjoint (x.image f) ((marked D c).image g)

private theorem clear_leaf {a : Bits (height J m)} {f g : Equiv.Perm (Bits (height J m))}
    (h : ClearAt D c {a} f g) :
    Disjoint (({a} : Finset _).image f) ((marked D c).image g) := by
  refine h _ a ?_ le_rfl (unit_le_height J m)
  ext b
  rw [mem_singleton, mem_cyl]
  exact ⟨fun e => e ▸ Agree.refl _ _, fun ha => funext fun i => (ha i i.isLt).symm⟩

private theorem rows_separate {H : ℕ} {a b : Node H} :
    Disjoint (rows a) (rows b) ↔ (a.1 = b.1 → Disjoint a.2 b.2) := by
  constructor
  · intro h e
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp h (show (a.1,i) ∈ rows a from mem_rows.mpr ⟨rfl,hi⟩)
      (mem_rows.mpr ⟨e,hj⟩)
  · intro h
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨e,hi⟩ := mem_rows.mp hr
    obtain ⟨e',hj⟩ := mem_rows.mp hs
    exact disjoint_left.mp (h (e.symm.trans e')) hi hj

variable [∀ i, Fintype (L i)] {P : Catalog D M}

private theorem move_apart (h : SafeUse) (hne : z.1 ≠ w.1)
    (hx : P.showAt c z x) (hy : P.showAt c w y)
    (hx' : P.showAt c' z x') (hy' : P.showAt c' w y')
    (f g : Equiv.Perm (Bits (height J m))) (hf : Preserves f) (hg : Preserves g)
    (cx : ClearAt D c x f g) (cy : ClearAt D c y g f)
    (hxy : Disjoint (x.image f) (y.image g)) :
    Disjoint (x'.image f) (y'.image g) := by
  obtain ⟨t,a|i⟩ := z <;> obtain ⟨u,b|j⟩ := w <;>
    simp only [Catalog.showAt] at hx hy hx' hy'
  · subst x y x' y'
    exact hxy
  · subst x x'
    obtain ⟨r,hr,rfl⟩ := hy
    obtain ⟨r',_,rfl⟩ := hy'
    by_cases e : r = r'
    · subst r'
      exact hxy
    exact (clear_leaf cx).mono_right (image_subset_image (hr.other e))
  · subst y y'
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨s',_,rfl⟩ := hx'
    by_cases e : s = s'
    · subst s'
      exact hxy
    exact (clear_leaf cy).symm.mono_left (image_subset_image (hs.other e))
  · obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨r,hr,rfl⟩ := hy
    obtain ⟨s',hs',rfl⟩ := hx'
    obtain ⟨r',hr',rfl⟩ := hy'
    exact (h D hne hs hr hs' hr').2 f g hf hg
      (cx _ _ rfl (dep_le _ _ _)) (cy _ _ rfl (dep_le _ _ _)) hxy

private theorem apart_ok (h : SafeUse) (hp : ∀ i, Preserves (p i))
    (hx : P.showAt c z x) (hy : P.showAt c w y)
    (cx : Clean D p c (z.1.1,x)) (cy : Clean D p c (w.1.1,y))
    (hr : Disjoint (rows (z.1.1,x)) (rows (w.1.1,y)))
    (hpj : Disjoint (x.image (p z.1.2.1)) (y.image (p w.1.2.1))) :
    P.ok p z w := by
  by_cases e : z.1 = w.1
  · exact Or.inl e
  refine Or.inr ⟨⟨c,x,y,hx,hy⟩,?_⟩
  intro c' x' y' hx' hy'
  have move := move_apart h e hx hy hx' hy'
  right
  constructor
  · apply rows_separate.mpr
    intro he
    have hi : Preserves (Equiv.refl (Bits (height J m))) := fun _ _ _ => Iff.rfl
    have moveId := move _ _ hi hi
    simp only [ClearAt, Equiv.coe_refl, image_id] at moveId
    exact moveId (fun k a eq le ge => (cx k a eq le ge).1)
      (fun k a eq le ge => (cy k a eq le ge).1) (rows_separate.mp hr he)
  · exact move _ _ (hp _) (hp _) (fun k a eq le ge => (cx k a eq le ge).2 _ _)
      (fun k a eq le ge => (cy k a eq le ge).2 _ _) hpj

private theorem link_again (h : SafeUse) {e : Dir d} {a b : Ticket (height J m) M}
    (hl : P.linked c e a b)
    (hx : P.showAt c' (shade e false,a) x) (hy : P.showAt c' (shade e true,b) y) :
    P.linked c' e a b := by
  cases a <;> cases b <;> simp only [Catalog.linked] at hl ⊢
  · exact hl
  obtain ⟨Z,hZ,q,hq⟩ := hl
  obtain ⟨h₁,h₂⟩ := (P.legal e).1 _ _ _ hZ
  obtain ⟨s,es⟩ := mem_offers.mp h₁
  obtain ⟨r,er⟩ := mem_offers.mp h₂
  have hq' := hq
  rw [← es] at hq
  rw [← er] at hq'
  obtain ⟨hq₁,hs⟩ := own_mem.mp hq
  have hr := (own_mem.mp hq').2
  obtain ⟨s',hs',_⟩ := hx
  obtain ⟨r',hr',_⟩ := hy
  have hband : s.1 = r.1 := congrArg (fun z => z.ind.1) (es.trans er.symm)
  have hne : shade e false ≠ shade e true := fun eq => Bool.false_ne_true (shade_inj eq).2
  have fixed := (h D hne hs hr hs' hr').1 hband
  refine ⟨Z,hZ,q,?_⟩
  rw [← es]
  exact own_mem.mpr ⟨hq₁, fixed.1.symm ▸ hs'⟩

private theorem linked_ok (h : SafeUse) {e : Dir d} {a b : Ticket (height J m) M}
    (hl : P.linked c e a b)
    (hx : P.showAt c (shade e false,a) x) (hy : P.showAt c (shade e true,b) y) :
    P.ok p (shade e false,a) (shade e true,b) := by
  refine Or.inr ⟨⟨c,x,y,hx,hy⟩,?_⟩
  intro c' x' y' hx' hy'
  exact Or.inl ⟨e,a,b,link_again h hl hx' hy',Or.inl ⟨rfl,rfl⟩⟩

private theorem force_partner {r : Row (height J m)}
    (hz : P.lights c z r) (hw : P.lights c w r)
    (hne : z.1 ≠ w.1) (hok : P.ok p z w) (hb : P.bond c w v) : z = v := by
  obtain ⟨x,hx,hr⟩ := hz
  obtain ⟨y,hy,hr'⟩ := hw
  rcases hok with he | ⟨_,hok⟩
  · exact (hne he).elim
  rcases hok c x y hx hy with hb' | ⟨hd,_⟩
  · exact Catalog.bond_unique (Catalog.bond_symm hb') hb
  · exact (disjoint_left.mp hd hr hr').elim

private structure Serves (P : Catalog D M) (X : Finset (Token (height J m) d M))
    (c : Ctx L) (n : Node (height J m)) (i : Fin d) (z : Token (height J m) d M) : Prop where
  spared : z ∉ X
  node : (z.1.1,n.2) = n
  idx : z.1.2.1 = i
  shown : P.showAt c z n.2

variable {X : Finset (Token (height J m) d M)} {n n' : Node (height J m)} {i j : Fin d}

private theorem Serves.lit (hz : Serves P X c n i z)
    {r : Row (height J m)} (hr : r ∈ rows n) : P.lights c z r :=
  ⟨n.2,hz.shown,by rw [hz.node]; exact hr⟩

private theorem get_pair (h : SafeUse) (ha : P.available X c n i)
    (p : Fin d → Equiv.Perm (Bits (height J m))) :
    ∃ z w, Serves P X c n i z ∧ Serves P X c n i w ∧ P.bond c z w ∧ P.ok p z w := by
  obtain ⟨a,b,hl,ha,hb,hx,hy⟩ := ha
  exact ⟨(shade (n.1,i) false,a),(shade (n.1,i) true,b),⟨ha,rfl,rfl,hx⟩,⟨hb,rfl,rfl,hy⟩,
    ⟨_,_,_,hl,Or.inl ⟨rfl,rfl⟩⟩,linked_ok h hl hx hy⟩

private theorem Serves.compatible (h : SafeUse) (hp : ∀ i, Preserves (p i))
    (hz : Serves P X c n i z) (hw : Serves P X c n' j w)
    (ha : Clean D p c n) (hb : Clean D p c n') (hr : Disjoint (rows n) (rows n'))
    (hpj : Disjoint (proj p i n) (proj p j n')) : P.ok p z w := by
  apply apart_ok h hp hz.shown hw.shown
  · rwa [hz.node]
  · rwa [hw.node]
  · rwa [hz.node,hw.node]
  · rw [hz.idx,hw.idx]
    exact hpj

theorem hasSelection (h : SafeUse) : HasSelection := by
  intro J m d M L inst D P p hp X c S f clean valid avail sep packed
  choose a b ha hb bond ok using fun n : ↥S => get_pair h (avail n.val n.property) p
  let R := S.attach.biUnion fun n => {a n, b n}
  have memR (z : Token (height J m) d M) : z ∈ R ↔ ∃ n : ↥S, z = a n ∨ z = b n := by
    simp [R]
  have serves (n : ↥S) (z : Token (height J m) d M) (hz : z = a n ∨ z = b n) :
      Serves P X c n.val (f n.val) z := by
    rcases hz with rfl | rfl
    · exact ha n
    · exact hb n
  have memA (n : ↥S) := (memR _).mpr ⟨n,Or.inl rfl⟩
  have memB (n : ↥S) := (memR _).mpr ⟨n,Or.inr rfl⟩
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro z hz w hw
    obtain ⟨n,hn⟩ := (memR z).mp hz
    obtain ⟨n',hn'⟩ := (memR w).mp hw
    by_cases e : n = n'
    · subst n'
      rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
      · exact P.ok_refl p _
      · exact ok n
      · exact Catalog.ok_symm (ok n)
      · exact P.ok_refl p _
    have ne : n.val ≠ n'.val := fun eq => e (Subtype.ext eq)
    exact Serves.compatible h hp (serves n z hn) (serves n' w hn')
      (clean _ n.property) (clean _ n'.property) (sep _ n.property _ n'.property ne)
      (packed _ n.property _ n'.property ne)
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨n,hn⟩ := (memR z).mp hz
    exact (serves n z hn).spared
  · intro z hz
    obtain ⟨n,hn⟩ := (memR z).mp hz
    obtain ⟨x,hx⟩ := (valid _ n.property).nonempty
    exact ⟨(n.val.1,x),(serves n z hn).lit (mem_rows.mpr ⟨rfl,hx⟩)⟩
  · intro r hr
    obtain ⟨x,hx,hr⟩ := mem_biUnion.mp hr
    let n : ↥S := ⟨x,hx⟩
    exact mem_biUnion.mpr ⟨a n,memA n,Catalog.lights_host ((ha n).lit hr)⟩
  · intro r hr z hz hzok
    obtain ⟨x,hx,hr⟩ := mem_biUnion.mp hr
    let n : ↥S := ⟨x,hx⟩
    by_cases e : z.1 = (a n).1
    · have ne : z.1 ≠ (b n).1 := by
        rw [e]
        exact fun eq => Catalog.bond_color (bond n) (congrArg (fun t => t.2.2) eq)
      rw [force_partner hz ((hb n).lit hr) ne (hzok _ (memB n)) (Catalog.bond_symm (bond n))]
      exact memA n
    · rw [force_partner hz ((ha n).lit hr) e (hzok _ (memA n)) (bond n)]
      exact memB n

end E611

end
