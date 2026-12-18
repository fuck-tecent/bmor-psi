import Conjectures.Cuts.Refute70885568e017a18fede9321f.Geometry

-- Rays to old junctions, the lower chain, and interpolation on upper arcs.

noncomputable section
namespace Kup
open Finset
open scoped Classical

-- In the strip, a ray through the right endpoint and a target can always
-- be extended to the left.  The target numbers specify the order of slopes.
structure Fan (s : ℕ → Pt) (N : ℕ) (Ω : Pt → Prop) (a b t : ℝ) : Prop where
  earlier : ∀ i < N, (s i).1 < t
  time : ∀ v, Ω v → t ≤ v.1
  bound : ∀ i < N, ∀ v, Ω v → a < sec (s i) v ∧ sec (s i) v < b
  mono : ∀ i j, i < j → j < N → ∀ v, Ω v → sec (s i) v < sec (s j) v
  closed : ∀ i < N, ∀ v, Ω v → ∀ x : Pt, t ≤ x.1 → x.1 ≤ v.1 →
    gap (link (s i) v) x = 0 → Ω x

def Aimed (s : ℕ → Pt) (i j : ℕ) (e : Chord) : Prop :=
  ∃ n, i ≤ n ∧ n < j ∧ gap (wire e) (s n) = 0

variable {s : ℕ → Pt} {N i j k r n : ℕ} {Ω : Pt → Prop} {a b t x : ℝ}
    {u v w : Pt} {e f : Chord} {l : Wire}

theorem Aimed.widen (h : Aimed s i j e) (hl : n ≤ i) (hr : j ≤ r) : Aimed s n r e := by
  obtain ⟨m,h₁,h₂,h₃⟩ := h
  exact ⟨m,hl.trans h₁,h₂.trans_le hr,h₃⟩

theorem Fan.lt (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v) :
    (s i).1 < v.1 := (h.earlier _ hi).trans_le (h.time _ hv)

theorem Fan.slope (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v)
    (h₁ : gap l (s i) = 0) (h₂ : gap l v = 0) : l.1 = sec (s i) v :=
  (gap_cmp _ (h.lt hi hv)).2.2.mp (h₁.trans h₂.symm)

theorem Fan.at_end (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v)
    (huv : u.1 < v.1) (he : sec u v = sec (s i) v) :
    link u v = link (s i) v := by
  apply link_eq huv _ (gap_link_r (h.lt hi hv).ne)
  have he' := (gap_cmp (link (s i) v) huv).2.2.mpr he.symm
  exact he'.trans (gap_link_r (h.lt hi hv).ne)

theorem Fan.cross (h : Fan s N Ω a b t) (hu : Ω u) (he : Aimed s i j e)
    (hf : Aimed s j r f) (hr : r ≤ N)
    (he' : gap (wire e) u = 0) (hf' : gap (wire f) u = 0) :
    (wire e).1 < (wire f).1 := by
  obtain ⟨n,-,hn,hn'⟩ := he
  obtain ⟨m,hm,hm',hm''⟩ := hf
  have ht := hn.trans_le hm
  have hx := hm'.trans_le hr
  rw [h.slope (ht.trans hx) hu hn' he',h.slope hx hu hm'' hf']
  exact h.mono _ _ ht hx _ hu

theorem Fan.fill (h : Fan s N Ω a b t) (n : ℕ) (hu : Ω u) (hv : Ω v)
    (ht : u.1 < v.1) (hi : i + weight (n+1) ≤ N)
    (he : gap (link u v) (s (i+weight n)) = 0) :
    ∃ V E, Tree (n+1) u v V E ∧ Lower V ∧ (∀ w ∈ V, Ω w) ∧
      ∀ e ∈ E, Aimed s i (i+weight (n+1)) e := by
  induction n generalizing u v i with
  | zero =>
    refine ⟨{u,v},{(u,v)},Tree.leaf ht,Lower.pair ht,?_,?_⟩
    · simpa using And.intro hu hv
    · intro e hmem
      rw [mem_singleton] at hmem
      subst e
      exact ⟨i+weight 0,Nat.le_add_right _ _,by simp [weight],he⟩
  | succ n ih =>
    let j := i+weight (n+1)+1
    have hw := weight_succ n
    have hw' := weight_succ (n+1)
    have h₁ : i+weight n < i+weight (n+1) := by omega
    have h₂ : i+weight (n+1) < j+weight n := by dsimp [j];omega
    have h₃ : j + weight (n+1) ≤ N := by dsimp [j];omega
    have h₄ : j + weight n < N := by omega
    have h₅ := h₂.trans h₄
    have h₆ := h₁.trans h₅
    have hl : sec (s (i+weight n)) u < sec u v := by
      exact (h.mono _ _ h₁ h₅ u hu).trans_eq (h.slope h₅ hu he (gap_link_l u v)).symm
    have hr : sec u v < sec (s (j+weight n)) v := by
      exact (h.slope h₅ hv he (gap_link_r ht.ne)).trans_lt (h.mono _ _ h₂ h₄ v hv)
    obtain ⟨p,hp,hp',hl',hr'⟩ := split_inc ht hl hr
    have hpr := h.at_end h₄ hv hp' hr'
    have hpl : link u p = link (s (i+weight n)) u := by
      have hq := gap_link_r (h.lt h₆ hu).ne
      exact link_eq hp hq ((gap_of_sec hp hq).mpr hl'.symm)
    have hpo := h.closed _ h₄ _ hv p ((h.time _ hu).trans hp.le) hp'.le
      (by rw [← hpr];exact gap_link_l _ _)
    obtain ⟨V,A,hA,ha,hav,hae⟩ := ih (i:=i) hu hpo hp (by omega)
      (by rw [hpl];exact gap_link_l _ _)
    obtain ⟨U,B,hB,hb,hbv,hbe⟩ := ih (i:=j) hpo hv hp' h₃
      (by rw [hpr];exact gap_link_l _ _)
    refine ⟨_,_,hA.split hB,Lower.glue (Shape.one hA) (Shape.one hB) rfl ha hb ?_,?_,?_⟩
    · intro e he' f hf' hx hy
      exact h.cross hpo ((hae e he').widen le_rfl (show i+weight (n+1) ≤ j by dsimp [j];omega))
        (hbe f hf') h₃ (by rw [← show e.2 = p from hx];exact wire_right (hA.edge he').2.2)
        (by rw [← show f.1 = p from hy];exact wire_left _)
    · intro w hmem
      exact (mem_union.mp hmem).elim (hav _) (hbv _)
    · intro e hmem
      rcases mem_insert.mp hmem with rfl|hmem
      · exact ⟨i+weight (n+1),Nat.le_add_right _ _,by omega,he⟩
      rcases mem_union.mp hmem with ha'|hb'
      · exact (hae _ ha').widen le_rfl (by omega)
      · exact (hbe _ hb').widen (by dsimp [j];omega) (by dsimp [j];omega)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {s : ℕ → Pt} {N i j r n : ℕ} {Ω : Pt → Prop} {a b t x : ℝ}
    {u v w : Pt} {e f : Chord} {l : Wire}

theorem Fan.edge_bound (h : Fan s N Ω a b t) (hu : Ω u) (he : Aimed s i j e)
    (hr : j ≤ N) (hg : gap (wire e) u = 0) : a < (wire e).1 ∧ (wire e).1 < b := by
  obtain ⟨m,-,hm,hm'⟩ := he
  rw [h.slope (hm.trans_le hr) hu hm' hg]
  exact h.bound m (hm.trans_le hr) _ hu

theorem Fan.compare (h : Fan s N Ω a b t) (hu : Ω u)
    (he : (wire e).1 < a ∨ Aimed s i j e)
    (hf : Aimed s j r f) (hr : r ≤ N) (he' : gap (wire e) u = 0) (hf' : gap (wire f) u = 0) :
    (wire e).1 < (wire f).1 :=
  he.elim (fun hs => hs.trans (h.edge_bound hu hf hr hf').1)
    (fun hs => h.cross hu hs hf hr he' hf')

theorem Fan.first (h : Fan s N Ω a b t) (n : ℕ) (hu : t ≤ u.1) (hv : Ω v)
    (ht : u.1 < v.1) (hi : weight (n+1) ≤ N)
    (hlo : x < sec u v) (hhi : sec u v < a) :
    ∃ V E, Tree (n+1) u v V E ∧ Lower V ∧ (∀ w ∈ V, w = u ∨ Ω w) ∧
      ∀ e ∈ E, (e.1 = u ∧ x < (wire e).1 ∧ (wire e).1 ≤ sec u v) ∨
        Aimed s 0 (weight (n+1)) e := by
  induction n generalizing v with
  | zero =>
    refine ⟨{u,v},{(u,v)},Tree.leaf ht,Lower.pair ht,?_,?_⟩
    · simp [hv]
    · intro e hmem
      rw [mem_singleton] at hmem
      subst e
      exact Or.inl ⟨rfl,hlo,le_rfl⟩
  | succ n ih =>
    let j := weight (n+1)+1
    have hw := weight_succ n
    have hw' := weight_succ (n+1)
    have h₃ : j + weight (n+1) = weight (n+1+1) := by dsimp [j];omega
    have h₄ : j + weight n < N := by omega
    have h₅ : weight (n+1) ≤ j := by dsimp [j];omega
    have hl : (x+sec u v)/2 < sec u v := by linarith
    have hr := hhi.trans (h.bound _ h₄ v hv).1
    obtain ⟨p,hp,hp',hl',hr'⟩ := split_inc ht hl hr
    have hpr := h.at_end h₄ hv hp' hr'
    have hpo := h.closed _ h₄ _ hv p (hu.trans hp.le) hp'.le
      (by rw [← hpr];exact gap_link_l _ _)
    have hsm := hl'.trans_lt hl
    obtain ⟨V,A,hA,ha,hav,hae⟩ := ih hpo hp (by omega) (by linarith) (hsm.trans hhi)
    obtain ⟨U,B,hB,hb,hbv,hbe⟩ := h.fill (i:=j) n hpo hv hp' (h₃.trans_le hi)
      (by rw [hpr];exact gap_link_l _ _)
    refine ⟨_,_,hA.split hB,Lower.glue (Shape.one hA) (Shape.one hB) rfl ha hb ?_,?_,?_⟩
    · intro e he' f hf' hx hy
      have hs := (hae e he').imp (fun hh => hh.2.2.trans_lt (hsm.trans hhi))
        (fun hh => hh.widen le_rfl h₅)
      exact h.compare hpo hs (hbe f hf') (h₃.trans_le hi)
        (by rw [← show e.2 = p from hx];exact wire_right (hA.edge he').2.2)
        (by rw [← show f.1 = p from hy];exact wire_left _)
    · intro w hmem
      exact (mem_union.mp hmem).elim (hav _) (fun h' => Or.inr (hbv _ h'))
    · intro e hmem
      rcases mem_insert.mp hmem with rfl|hmem
      · exact Or.inl ⟨rfl,hlo,le_rfl⟩
      rcases mem_union.mp hmem with ha'|hb'
      · exact (hae _ ha').imp (fun hh => ⟨hh.1,hh.2.1,hh.2.2.trans hsm.le⟩)
          (fun hh => hh.widen le_rfl (by omega))
      · exact Or.inr ((hbe _ hb').widen (Nat.zero_le _) h₃.le)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def Opposed (Ω : Pt → Prop) (c : ℝ) (v : Pt) (l : Wire) : Prop :=
  (gap l v < 0 ∧ ∀ p, Ω p → p.1 = c → 0 < gap l p) ∨
  (0 < gap l v ∧ ∀ p, Ω p → p.1 = c → gap l p < 0)

variable {s : ℕ → Pt} {N i j k m n : ℕ} {Ω : Pt → Prop} {a b t c : ℝ}
    {u v w p : Pt} {e f : Chord} {l d : Wire} {L : Finset Wire}

theorem Opposed.hit (h : Opposed Ω c v l) (hu : Ω u) (he : u.1 = c)
    (ht : c < v.1) (h₁ : gap d u = 0) (h₂ : gap d v = 0) :
    ∃ p : Pt, c < p.1 ∧ p.1 < v.1 ∧ gap d p = 0 ∧ gap l p = 0 := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · obtain ⟨p,hp,hp',hd,hl⟩ := hit_between (h₁.trans_lt (h' _ hu he))
      (h.trans_eq h₂.symm) (he.trans_lt ht)
    exact ⟨p,he.symm.trans_lt hp,hp',hd,hl⟩
  · obtain ⟨p,hp,hp',hl,hd⟩ := hit_between ((h' _ hu he).trans_eq h₁.symm)
      (h₂.trans_lt h) (he.trans_lt ht)
    exact ⟨p,he.symm.trans_lt hp,hp',hd,hl⟩

theorem Opposed.shift (h : Opposed Ω c v l)
    (h₁ : gap d p = 0) (h₂ : gap d v = 0) (h₃ : gap d w = 0)
    (hp : p.1 < v.1) (hw : p.1 ≤ w.1) (he : gap l p = 0) (hne : gap l w ≠ 0) :
    Opposed Ω c w l := by
  rcases hw.eq_or_lt with hh|hh
  · have he' : gap l p = gap l w := by
      unfold gap at h₁ h₃ ⊢
      rw [hh] at h₁ ⊢
      linarith
    exact (hne (he'.symm.trans he)).elim
  have hq : sec p v = sec p w := ((gap_cmp d hp).2.2.mp (h₁.trans h₂.symm)).symm.trans
      ((gap_cmp d hh).2.2.mp (h₁.trans h₃.symm))
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · have hs := ((gap_cmp l hp).2.1.mp (h.trans_eq he.symm)).trans_eq hq
    exact Or.inl ⟨(gap_down hh hs).trans_eq he,h'⟩
  · have hs := hq.symm.trans_lt ((gap_cmp l hp).1.mp (he.trans_lt h))
    exact Or.inr ⟨he.symm.trans_lt (gap_up hh hs),h'⟩

theorem Fan.ray (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v)
    (hc : t ≤ c) (ht : c ≤ v.1) :
    ∃ u, Ω u ∧ u.1 = c ∧ gap (link (s i) v) u = 0 := by
  let u : Pt := (c,atX (link (s i) v) c)
  have he : gap (link (s i) v) u = 0 := sub_self _
  exact ⟨u,h.closed _ hi _ hv _ hc ht he,rfl,he⟩

-- Moving backwards, meet all the lines tied for the first crossing at once.
theorem Fan.cut (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v) (hc : t ≤ c)
    (ht : c < v.1) (hl : ∀ l ∈ L, Opposed Ω c v l) (hm : L.card ≤ m + 1) :
    ∃ (u : Pt) (R : Finset Wire), Ω u ∧ c < u.1 ∧ u.1 < v.1 ∧ gap (link (s i) v) u = 0 ∧
      R.card ≤ m ∧ (∀ l ∈ R, Opposed Ω c u l) ∧ (∀ l ∈ L, l ∈ R ∨ gap l u = 0) := by
  rcases L.eq_empty_or_nonempty with rfl|hne
  · obtain ⟨x,hx,hx'⟩ := exists_between ht
    obtain ⟨u,hu,hu',he⟩ := h.ray hi hv (hc.trans hx.le) hx'.le
    exact ⟨u,∅,hu,hx.trans_eq hu'.symm,hu'.trans_lt hx',he,by simp,by simp,by simp⟩
  obtain ⟨p,hp,hp',he⟩ := h.ray hi hv hc ht.le
  have hz := gap_link_r (h.lt hi hv).ne
  have hh := fun l hl' => (hl l hl').hit hp hp' ht he hz
  choose! P hP using hh
  obtain ⟨l,hl',hmax⟩ := exists_max_image L (fun m => (P m).1) hne
  let R := L.filter (fun m => gap m (P l) ≠ 0)
  obtain ⟨hx,hy,hz',hw⟩ := hP l hl'
  refine ⟨P l,R,h.closed _ hi _ hv _ (hc.trans hx.le) hy.le hz',hx,hy,hz',?_,?_,?_⟩
  · have ht' : R ⊂ L := ⟨filter_subset _ _,fun h' => (mem_filter.mp (h' hl')).2 hw⟩
    exact Nat.le_of_lt_succ ((card_lt_card ht').trans_le hm)
  · intro d hd
    obtain ⟨hd',hnd⟩ := mem_filter.mp hd
    obtain ⟨-,hv',hd₁,hd₂⟩ := hP d hd'
    exact (hl d hd').shift hd₁ hz hz' hv' (hmax d hd') hd₂ hnd
  · intro d hd
    by_cases he' : gap d (P l) = 0
    · exact Or.inr he'
    · exact Or.inl (mem_filter.mpr ⟨hd,he'⟩)

theorem Fan.root_line (h : Fan s N Ω a b t) (hi : i < N) (hv : Ω v)
    (hu : gap (link (s i) v) u = 0) (ht : u.1 < v.1) :
    gap (link u v) (s i) = 0 := by
  rw [link_eq ht hu (gap_link_r (h.lt hi hv).ne)]
  exact gap_link_l _ _

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {s : ℕ → Pt} {N i j k m n : ℕ} {Ω : Pt → Prop} {a b t c : ℝ}
    {u v w p : Pt} {e f : Chord} {l d : Wire} {L : Finset Wire}
    {P Q : Row} {A B : Finset Pt}

theorem Shape.count_junctions (h : Shape k P) (g : Shape k Q) (he : P.b = Q.a) :
    P.J.card + 1 ≤ (cat P Q).J.card := by
  have hn : Q.b ∉ P.J := by
    intro hm
    have hz := (h.bounds _ (h.sub hm)).2
    rw [he] at hz
    exact g.lt.not_ge hz
  apply Nat.succ_le_of_lt
  exact card_lt_card ⟨subset_union_left,fun hs => hn (hs (mem_union_right _ g.last))⟩

structure Back (s : ℕ → Pt) (Ω : Pt → Prop) (k m : ℕ) (c : ℝ)
    (v : Pt) (L : Finset Wire) (P : Row) : Prop where
  row : Shape k P
  curve : Lower P.V
  first : P.a.1 = c
  last : P.b = v
  region : ∀ w ∈ P.V, Ω w
  aim : ∀ e ∈ P.E, Aimed s (weight k) ((m+2)*weight k) e
  count : P.E.card ≤ (m+1)*weight k
  many : m+2 ≤ P.J.card
  cover : ∀ l ∈ L, ∃ p ∈ P.J, gap l p = 0

-- The extra left block ends the construction at a prescribed time c.
set_option maxHeartbeats 1000000 in
theorem Fan.back (h : Fan s N Ω a b t) (n m : ℕ) (hv : Ω v) (hc : t ≤ c)
    (ht : c < v.1) (hl : ∀ l ∈ L, Opposed Ω c v l) (hm : L.card ≤ m)
    (hi : (m+2)*weight (n+1) ≤ N) :
    ∃ P, Back s Ω (n+1) m c v L P := by
  induction m generalizing v L with
  | zero =>
    have hw := weight_succ n
    let i := weight (n+1)
    have hq : i + weight n < N := by dsimp [i];omega
    obtain ⟨u,hu,hx,he⟩ := h.ray hq hv hc ht.le
    have ht' := hx.trans_lt ht
    obtain ⟨V,E,hT,ha,hv',he'⟩ := h.fill (i:=i) n hu hv ht' (by dsimp [i];omega)
      (h.root_line hq hv he ht')
    refine ⟨_,Shape.one hT,ha,hx,rfl,hv',?_,?_,?_,?_⟩
    · exact fun _ h' => (he' _ h').widen le_rfl (by dsimp [i];omega)
    · simp [oneRow,hT.size]
    · have hn : u ≠ v := fun e => ht'.ne (congrArg Prod.fst e)
      simp [oneRow,hn]
    · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)]
      simp
  | succ m ih =>
    let i := (m+2)*weight (n+1)
    have hw := weight_succ n
    have hs : i + weight (n+1) = (m+1+2)*weight (n+1) := by
      dsimp [i]
      ring
    have hq : i + weight n < N := by omega
    obtain ⟨u,R,hu,hx,hy,he,hR,hR',hL⟩ := h.cut hq hv hc ht hl hm
    obtain ⟨P,hP⟩ := ih hu hx hR' hR (show i ≤ N by omega)
    obtain ⟨V,E,hT,ha,hv',he'⟩ := h.fill (i:=i) n hu hv hy (hs.trans_le hi)
      (h.root_line hq hv he hy)
    have hQ := Shape.one hT
    refine ⟨_,hP.row.append hQ hP.last,Lower.glue hP.row hQ hP.last hP.curve ha ?_,
      hP.first,rfl,?_,?_,?_,?_,?_⟩
    · intro e he₁ f hf₁ hx' hy'
      exact h.cross hu (hP.aim _ he₁) (he' _ hf₁) (hs.trans_le hi)
        (by rw [← hx'.trans hP.last];exact wire_right (hP.row.edges _ he₁).2.2)
        (by rw [← show f.1 = u from hy'];exact wire_left _)
    · intro w hw'
      exact (mem_union.mp hw').elim (hP.region _) (hv' _)
    · intro e he₁
      rcases mem_union.mp he₁ with he₁|he₁
      · exact (hP.aim _ he₁).widen le_rfl (show i ≤ _ by omega)
      · exact (he' _ he₁).widen (show weight (n+1) ≤ i from
          Nat.le_mul_of_pos_left _ (by omega)) hs.le
    · exact (card_union_le P.E E).trans ((Nat.add_le_add hP.count hT.size.le).trans_eq
        (by ring))
    · exact (Nat.succ_le_succ hP.many).trans (hP.row.count_junctions hQ hP.last)
    · intro d hd
      rcases hL d hd with hh|hh
      · obtain ⟨p,hp,hp'⟩ := hP.cover _ hh
        exact ⟨p,mem_union_left _ hp,hp'⟩
      · exact ⟨u,mem_union_right _ hQ.first,hh⟩

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure Valley (k m : ℕ) (S : Finset Pt) (W D : Finset Wire)
    (d e a b : ℝ) (u v : Pt) (P : Row) : Prop where
  row : Shape k P
  curve : Lower P.V
  first : P.a = u
  last : P.b = v
  edge : ∀ f ∈ P.E, (f.1 = u ∧ d < (wire f).1 ∧ (wire f).1 < e) ∨
    (a < (wire f).1 ∧ (wire f).1 < b ∧ ∃ p ∈ S, gap (wire f) p = 0)
  entry : ∀ f ∈ P.E, f.1 = u → (wire f).1 < e
  count : P.E.card ≤ (m+2)*weight k
  many : m+2 ≤ P.J.card
  cover : ∀ l ∈ W ∪ D, Tracks P l

variable {s : ℕ → Pt} {N i j k m n : ℕ} {Ω : Pt → Prop} {a b t c d e : ℝ}
    {u v w p : Pt} {f : Chord} {l : Wire} {W D : Finset Wire} {P Q : Row}
    {S : Finset Pt}

theorem Shape.rise (h : Shape k P) (hp : p ∈ P.J) (hz : gap l p = 0)
    (he : ∀ f ∈ P.E, (wire f).1 < l.1) : Tracks P l :=
  Tracks.rise hp hz (fun _ hv ht => (h.gap_high he hv (h.sub hp) ht).trans_eq hz)
    (fun _ hv ht => hz.symm.trans_lt (h.gap_high he (h.sub hp) hv ht)) h

theorem Shape.fall (h : Shape k P) (hp : p ∈ P.J) (hz : gap l p = 0)
    (he : ∀ f ∈ P.E, l.1 < (wire f).1) : Tracks P l :=
  Tracks.fall hp hz (fun _ hv ht => hz.symm.trans_lt (h.gap_low he hv (h.sub hp) ht))
    (fun _ hv ht => (h.gap_low he (h.sub hp) hv ht).trans_eq hz) h

theorem Lower.init_slope (h : Shape k P) (hl : Lower P.V) (hf : f ∈ P.E) (hh : f.1 = P.a) :
    (wire f).1 ≤ sec P.a P.b := by
  change sec f.1 f.2 ≤ _
  rw [hh]
  rcases (h.box hf).2.eq_or_lt with h'|h'
  · rw [h.chain.eq (h.edges _ hf).2.1 h.snd h']
  have ht : P.a.1 < f.2.1 := by rw [← hh];exact (h.edges _ hf).2.2
  exact (sec_rise ht h' (hl _ h.fst _ (h.edges _ hf).2.1 _ h.snd ht h')).1.le

theorem Fan.bound_edges (h : Fan s N Ω a b t) (hr : j ≤ N)
    (hs : ∀ i < N, s i ∈ S) (he : Aimed s i j f) (hv : Ω f.1) :
    a < (wire f).1 ∧ (wire f).1 < b ∧ ∃ p ∈ S, gap (wire f) p = 0 := by
  have hb := h.edge_bound hv he hr (wire_left _)
  obtain ⟨r,-,hr',he'⟩ := he
  exact ⟨hb.1,hb.2,_,hs _ (hr'.trans_le hr),he'⟩

theorem Fan.bound_at_right (h : Fan s N Ω a b t) (hr : j ≤ N)
    (hs : ∀ i < N, s i ∈ S) (he : Aimed s i j f) (hv : Ω f.2) (ht : f.1.1 < f.2.1) :
    a < (wire f).1 ∧ (wire f).1 < b ∧ ∃ p ∈ S, gap (wire f) p = 0 := by
  have hb := h.edge_bound hv he hr (wire_right ht)
  obtain ⟨r,-,hr',he'⟩ := he
  exact ⟨hb.1,hb.2,_,hs _ (hr'.trans_le hr),he'⟩

set_option maxHeartbeats 1200000 in
theorem Fan.valley (h : Fan s N Ω a b t) (n m : ℕ) (hs : ∀ i < N, s i ∈ S)
    (hu : t ≤ u.1) (hv : Ω v) (hc : u.1 < c) (ht : c < v.1)
    (h₀ : e < a) (h₁ : a < b)
    (hC : ∀ p, Ω p → p.1 = c → d < sec u p ∧ sec u p < e)
    (hW : ∀ l ∈ W, l.1 < a ∧ 0 ≤ gap l u ∧ gap l v < 0 ∧
      ∀ p, Ω p → p.1 = c → 0 < gap l p)
    (hD : ∀ l ∈ D, b < l.1 ∧ 0 < gap l v ∧ ∀ p, Ω p → p.1 = c → gap l p < 0)
    (hm : (W ∪ D).card ≤ m) (hi : (m+2)*weight (n+1) ≤ N) :
    ∃ P, Valley (n+1) m S W D d e a b u v P := by
  have hop : ∀ l ∈ W ∪ D, Opposed Ω c v l := by
    intro l hl
    exact (mem_union.mp hl).elim (fun h' => .inl (hW l h').2.2) (fun h' => .inr (hD l h').2)
  obtain ⟨Q,hQ⟩ := h.back n m hv (hu.trans hc.le) ht hop hm hi
  have hh := hQ.region _ hQ.row.fst
  have hp := hc.trans_eq hQ.first.symm
  have hz := hC _ hh hQ.first
  have hb := hz.2.trans h₀
  have hn := (Nat.le_mul_of_pos_left (weight (n+1)) (show 0 < m+2 by omega)).trans hi
  obtain ⟨V,E,hT,ha,hV,hE⟩ := h.first n hu hh hp hn hz.1 hb
  let R := oneRow u Q.a V E
  have hR : Shape (n+1) R := Shape.one hT
  have hQE (f) (hf : f ∈ Q.E) :=
    h.bound_edges hi hs (hQ.aim _ hf) (hQ.region _ (hQ.row.edges _ hf).1)
  have hRE (f) (hf : f ∈ R.E) : (f.1 = u ∧ d < (wire f).1 ∧ (wire f).1 < e) ∨
      (a < (wire f).1 ∧ (wire f).1 < b ∧ ∃ p ∈ S, gap (wire f) p = 0) := by
    rcases hE _ hf with ha'|ha'
    · exact .inl ⟨ha'.1,ha'.2.1,ha'.2.2.trans_lt hz.2⟩
    have ht' := (hR.edges _ hf).2.2
    have hx : f.2 ≠ u := fun he => ht'.not_ge ((congrArg Prod.fst he).trans_le (hR.box hf).1)
    exact .inr (h.bound_at_right hn hs ha' ((hV f.2 (hR.edges _ hf).2.1).resolve_left hx) ht')
  refine ⟨_,hR.append hQ.row rfl,Lower.glue hR hQ.row rfl ha hQ.curve ?_,rfl,hQ.last,
    ?_,?_,?_,?_,?_⟩
  · intro f hf g hg hf' hg'
    have hm' := (hE _ hf).imp (fun h' => h'.2.2.trans_lt hb) id
    exact h.compare hh hm' (hQ.aim _ hg) hi
      (by rw [← show f.2 = Q.a from hf'];exact wire_right (hR.edges _ hf).2.2)
      (by rw [← hg'];exact wire_left _)
  · intro f hf
    exact (mem_union.mp hf).elim (hRE _) (fun h' => .inr (hQE _ h'))
  · intro f hf hf'
    rcases mem_union.mp hf with hf|hf
    · exact (Lower.init_slope hR ha hf hf').trans_lt hz.2
    · exact (hp.not_ge ((hQ.row.box hf).1.trans_eq (congrArg Prod.fst hf'))).elim
  · exact (card_union_le E Q.E).trans ((Nat.add_le_add hT.size.le hQ.count).trans_eq (by ring))
  · exact hQ.many.trans (card_le_card subset_union_right)
  · intro l hl
    obtain ⟨p,hp',hpz⟩ := hQ.cover _ hl
    rcases mem_union.mp hl with hw|hd
    · obtain ⟨hl₁,hl₂,-,hl₃⟩ := hW _ hw
      exact Tracks.append hR hQ.row rfl
        (Lower.above hR ha hl₂ (hl₃ _ hh hQ.first).le)
        (hQ.row.fall hp' hpz (fun f hf => hl₁.trans (hQE f hf).1))
    · have h₃ := (hD _ hd).1
      apply (hR.append hQ.row rfl).rise (mem_union_right _ hp') hpz
      intro f hf
      rcases mem_union.mp hf with hf|hf
      · exact (hRE _ hf).elim (fun h' => h'.2.2.trans (h₀.trans (h₁.trans h₃)))
          (fun h' => h'.2.1.trans h₃)
      · exact (hQE _ hf).2.1.trans h₃

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

-- We are free to move the final junction in the lower strip.
-- The rational choices below give uniform margins at both ends.
def ZeroBox (w : ℝ) (p : Pt) : Prop := |p.1| < w/10000 ∧ |p.2| < w/10000
def West (w : ℝ) (p : Pt) : Prop := |p.1-1| < w/10000 ∧ |p.2| < w/10000
def East (w : ℝ) (p : Pt) : Prop := |p.1-2| < w/10000 ∧ |p.2| < w/10000
def WestLine (w : ℝ) (l : Wire) : Prop := |l.1+w| < w/1000 ∧ |l.2-w| < w/1000
def EastLine (w : ℝ) (l : Wire) : Prop := |l.1-3| < w/1000 ∧ |l.2+6| < w/1000
def K (w : ℝ) : Pt := (2-w/8,(-2*w/5)*(2-w/8))
def Zone (w : ℝ) (p : Pt) : Prop :=
  1/2 ≤ p.1 ∧ p.1 ≤ (K w).1 ∧ |p.2-(-2*w/5)*p.1| ≤ w/1000

variable {w a b c : ℝ} {p q u v : Pt} {l : Wire}

theorem K_time (hw : 0 < w) (hu : w ≤ 1) : 15/8 ≤ (K w).1 ∧ (K w).1 < 2 := by
  unfold K
  constructor <;> dsimp <;> linarith

theorem K_z (hw : 0 < w) (hu : w ≤ 1) :
    -4*w/5 ≤ (K w).2 ∧ (K w).2 ≤ -3*w/4 := by
  have h := K_time hw hu
  change -4*w/5 ≤ (-2*w/5)*(K w).1 ∧ (-2*w/5)*(K w).1 ≤ -3*w/4
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hw.le,
    mul_le_mul_of_nonneg_left h.2.le hw.le]

theorem K_mem (hw : 0 < w) (hu : w ≤ 1) : Zone w (K w) := by
  refine ⟨by linarith [(K_time hw hu).1],le_rfl,?_⟩
  simp [K]
  positivity

theorem ZeroBox.strip (h : ZeroBox w p) (hw : 0 < w) (hu : w ≤ 1) :
    |p.2-(-2*w/5)*p.1| ≤ w/1000 := by
  have hx := abs_lt.mp h.1
  have hy := abs_lt.mp h.2
  have ha := mul_lt_mul_of_pos_left hx.1 hw
  have hb := mul_lt_mul_of_pos_left hx.2 hw
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem ZeroBox.small (h : ZeroBox w p) (hu : w ≤ 1) : p.1 < 1/2 :=
  by linarith [(abs_lt.mp h.1).2]

theorem Zone.bound (h : Zone w v) (hs : ZeroBox w u) (hw : 0 < w) (hu : w ≤ 1) :
    -w/2 < sec u v ∧ sec u v < -w/4 := by
  have hl := (hs.small hu).trans_le h.1
  have ha := abs_le.mp h.2.2
  have hb := abs_le.mp (hs.strip hw hu)
  have hx : 1/3 < v.1-u.1 := by linarith [(abs_lt.mp hs.1).2,h.1]
  have hp := mul_lt_mul_of_pos_left hx hw
  exact ⟨(lt_sec hl).mpr (by linarith),(sec_lt hl).mpr (by linarith)⟩

theorem Zone.closed (h : Zone w v) (hs : ZeroBox w u) (hw : 0 < w) (hu : w ≤ 1)
    (hp : 1/2 ≤ p.1) (hp' : p.1 ≤ v.1) (he : gap (link u v) p = 0) :
    Zone w p := by
  have hl := (hs.small hu).trans_le hp
  have ht := hl.trans_le hp'
  have ha := abs_le.mp h.2.2
  have hb := abs_le.mp (hs.strip hw hu)
  have hr := gap_link_r ht.ne
  have hm := gap_link_l u v
  unfold gap at hr hm he
  refine ⟨hp,hp'.trans h.2.1,abs_le.mpr ⟨?_,?_⟩⟩
  · have hh := atX_between (l:=(-2*w/5,-w/1000)) (m:=link u v)
      (a:=u.1) (b:=v.1) (by rw [sub_eq_zero.mp hm];change -2*w/5*u.1 + -w/1000 ≤ u.2;linarith)
      (by rw [sub_eq_zero.mp hr];change -2*w/5*v.1 + -w/1000 ≤ v.2;linarith) hl.le hp'
    rw [sub_eq_zero.mp he] at hh
    change -2*w/5*p.1 + -w/1000 ≤ p.2 at hh
    linarith
  · have hh := atX_between (l:=link u v) (m:=(-2*w/5,w/1000))
      (a:=u.1) (b:=v.1) (by rw [sub_eq_zero.mp hm];change u.2 ≤ -2*w/5*u.1+w/1000;linarith)
      (by rw [sub_eq_zero.mp hr];change v.2 ≤ -2*w/5*v.1+w/1000;linarith) hl.le hp'
    rw [sub_eq_zero.mp he] at hh
    change p.2 ≤ -2*w/5*p.1+w/1000 at hh
    linarith

theorem Zone.entry (h : Zone w p) (hc : p.1 = 7/5) (hs : West w u)
    (hw : 0 < w) (hu : w ≤ 1) : -3*w < sec u p ∧ sec u p < -5*w/4 := by
  have ha := abs_le.mp h.2.2
  rw [hc] at ha
  have hb := abs_lt.mp hs.2
  have hx := abs_lt.mp hs.1
  have ht : u.1 < p.1 := by linarith
  have hd : 39/100 < p.1-u.1 := by linarith
  have hd' : p.1-u.1 < 41/100 := by linarith
  constructor
  · rw [lt_sec ht]
    linarith [mul_lt_mul_of_pos_left hd hw]
  · rw [sec_lt ht]
    linarith [mul_lt_mul_of_pos_left hd' hw]

theorem East.steep (h : East w p) (hw : 0 < w) (hu : w ≤ 1) :
    (K w).1 < p.1 ∧ 4 < sec (K w) p := by
  have hh : (K w).1 = 2-w/8 := rfl
  have hx := abs_lt.mp h.1
  have ht : (K w).1 < p.1 := by linarith
  exact ⟨ht,(lt_sec ht).mpr (by linarith [(abs_lt.mp h.2).1,(K_z hw hu).2])⟩

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {w x : ℝ} {p q u v : Pt} {l : Wire}

theorem WestLine.m (h : WestLine w l) (hw : 0 < w) :
    -5*w/4 < l.1 ∧ l.1 < -w/2 := by
  have h₀ := abs_lt.mp h.1
  constructor <;> linarith

theorem EastLine.m (h : EastLine w l) (hu : w ≤ 1) : 2 < l.1 :=
  by linarith [(abs_lt.mp h.1).1]

theorem WestLine.atK (h : WestLine w l) (hw : 0 < w) (hu : w ≤ 1) :
    gap l (K w) < 0 := by
  have hs := (K_time hw hu).1
  have hm := (abs_lt.mp h.1).2
  have hl : l.1 < 0 := by linarith
  unfold gap atX
  linarith [mul_le_mul_of_nonpos_left hs hl.le,(K_z hw hu).1,(abs_lt.mp h.2).2]

theorem WestLine.atC (h : WestLine w l) (hw : 0 < w)
    (hz : Zone w p) (hc : p.1 = 7/5) : 0 < gap l p := by
  have hb := (abs_le.mp hz.2.2).2
  rw [hc] at hb
  unfold gap atX
  rw [hc]
  linarith [(abs_lt.mp h.1).1,(abs_lt.mp h.2).1]

theorem EastLine.atK (h : EastLine w l) (hw : 0 < w) (hu : w ≤ 1) :
    0 < gap l (K w) := by
  have h₁ := K_time hw hu
  have h₂ := (abs_lt.mp h.1).1
  have ha : 0 < (K w).1 := by linarith
  have hb := mul_lt_mul_of_pos_right h₂ ha
  have hc := mul_lt_mul_of_pos_left h₁.2 hw
  have hd : (K w).1 = 2-w/8 := rfl
  unfold gap atX
  linarith [(K_z hw hu).2,(abs_lt.mp h.2).1]

theorem EastLine.atC (h : EastLine w l) (hu : w ≤ 1)
    (hz : Zone w p) (hc : p.1 = 7/5) : gap l p < 0 := by
  have hb := (abs_le.mp hz.2.2).1
  rw [hc] at hb
  unfold gap atX
  rw [hc]
  linarith [(abs_lt.mp h.1).2,(abs_lt.mp h.2).2]

theorem order_marks (S : Finset Pt) (hc : Chain S) :
    ∃ s : ℕ → Pt, (∀ i < S.card, s i ∈ S) ∧
      ∀ i j, i < j → j < S.card → (s j).1 < (s i).1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => (0,0),by simp⟩
    obtain ⟨u,hu,hmax⟩ := exists_max_image S Prod.fst hne
    have hpos := card_pos.mpr hne
    have he := card_erase_of_mem hu
    obtain ⟨s,hs,hord⟩ := ih _ (erase_ssubset hu) (hc.sub (erase_subset _ _))
    refine ⟨(fun i => if i = 0 then u else s (i-1)),?_,?_⟩
    · rintro (_|i) hi
      · exact hu
      · exact (mem_erase.mp (hs i (by omega))).2
    · rintro (_|i) (_|j) h₁ h₂ <;> try omega
      · have hz := mem_erase.mp (hs j (by omega))
        exact lt_of_le_of_ne (hmax _ hz.2) (fun h' => hz.1 (hc.eq hz.2 hu h'))
      · exact hord i j (by omega) (by omega)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure SortedBox (w : ℝ) (S : Finset Pt) : Prop where
  chain : Chain S
  box : ∀ z ∈ S, ZeroBox w z
  rise : ∀ u ∈ S, ∀ v ∈ S, u.1 < v.1 → -w/100 < sec u v

abbrev Hollow (k m : ℕ) (w : ℝ) (S : Finset Pt) (W D : Finset Wire) (u : Pt) (P : Row) :=
  Valley k m S W D (-3*w) (-5*w/4) (-w/2) (-w/4) u (K w) P

variable {w : ℝ} {k m : ℕ} {P : Row} {S : Finset Pt} {W D : Finset Wire}
    {p q u v : Pt} {l : Wire} {e : Chord}

theorem SortedBox.fan (h : SortedBox w S) (hw : 0 < w) (hu : w ≤ 1) :
    ∃ s, Fan s S.card (Zone w) (-w/2) (-w/4) (1/2) ∧ ∀ i < S.card, s i ∈ S := by
  obtain ⟨s,hs,hord⟩ := order_marks S h.chain
  refine ⟨s,⟨fun i hi => (h.box _ (hs i hi)).small hu,fun _ hz => hz.1,
    fun i hi _ hz => hz.bound (h.box _ (hs i hi)) hw hu,?_,?_⟩,hs⟩
  · intro i j hij hj v hv
    have ht := hord i j hij hj
    have hi := hs i (hij.trans hj)
    have hl := h.rise _ (hs _ hj) _ hi ht
    have hr := (hv.bound (h.box _ hi) hw hu).2
    exact (sec_fall ht (((h.box _ hi).small hu).trans_le hv.1) (by linarith)).1
  · exact fun i hi _ hv _ a b => hv.closed (h.box _ (hs _ hi)) hw hu a b

theorem hollow (h : SortedBox w S) (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < k)
    (hf : West w u) (hW : ∀ l ∈ W, WestLine w l ∧ 0 ≤ gap l u)
    (hD : ∀ l ∈ D, EastLine w l) (hm : (W ∪ D).card ≤ m)
    (hi : (m+2)*weight k ≤ S.card) : ∃ P, Hollow k m w S W D u P := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨s,hf',hs⟩ := h.fan hw hu
  have hx := abs_lt.mp hf.1
  refine hf'.valley (c:=7/5) n m hs (by linarith) (K_mem hw hu) (by linarith)
    (by linarith [(K_time hw hu).1]) (by linarith) (by linarith)
    (fun _ hz hc => hz.entry hc hf hw hu) ?_ ?_ hm hi
  · intro l hl
    obtain ⟨hm',hv⟩ := hW _ hl
    exact ⟨(hm'.m hw).2,hv,hm'.atK hw hu,fun _ => hm'.atC hw⟩
  · intro l hl
    have hd := hD l hl
    exact ⟨by linarith [hd.m hu],hd.atK hw hu,fun _ => hd.atC hu⟩

theorem Hollow.slopes (h : Hollow k m w S W D u P) (hw : 0 < w) (he : e ∈ P.E) :
    -3*w < (wire e).1 ∧ (wire e).1 < -w/4 := by
  rcases h.edge e he with ⟨-,ha,hb⟩|⟨ha,hb,-⟩ <;> constructor <;> linarith

theorem Hollow.below (h : Hollow k m w S W D u P) (hw : 0 < w) (hu : w ≤ 1)
    (hf : West w u) (hp : p ∈ P.V) : p.2 < p.1 := by
  have hx := abs_lt.mp hf.1
  have ht : u.2 < u.1 := by linarith [(abs_lt.mp hf.2).2]
  have hl := (h.row.bounds _ hp).1
  rcases hl.eq_or_lt with hh|hh
  · rw [h.row.chain.eq hp h.row.fst hh.symm,h.first]
    exact ht
  have hb := h.row.slope_ub (m:=0) (fun _ he => (h.slopes hw he).2.trans (by linarith))
    h.row.fst hp hh
  rw [sec_lt hh,h.first] at hb
  rw [h.first] at hh
  linarith

theorem Hollow.many_sources (h : Hollow k m w S W D u P) (hw : 0 < w) (hu : w ≤ 1)
    (hf : West w u) : m+2 ≤ (sources P).card := by
  apply h.many.trans
  exact card_le_card (fun _ hp => mem_filter.mpr ⟨hp,h.below hw hu hf (h.row.sub hp)⟩)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure Crest (k : ℕ) (x y m δ : ℝ) (S : Finset Pt) (U : Finset Wire) (P : Row) : Prop where
  row : Shape k P
  curve : Upper P.V
  first : P.a.1 = x - 2*δ
  last : P.b.1 = y
  left : |P.a.2| < 20*δ
  right : |P.b.2 - m*(y-x)| < 40*δ
  slope : ∀ e ∈ P.E, m-δ < (wire e).1 ∧ (wire e).1 < m+δ
  count : P.E.card ≤ (S.card+U.card+1)*weight k
  keep : S ⊆ P.J
  meet : ∀ l ∈ U, ∃ p ∈ P.J, gap l p = 0

def CrestSpec (k : ℕ) : Prop :=
  ∀ {x y m δ : ℝ} {S : Finset Pt} {U : Finset Wire},
    |m| ≤ 4 → 0 < δ → δ ≤ 1/100 → x+δ < y → y ≤ x+4 →
    Bend S (m-δ) (m+δ) → (∀ p ∈ S, |p.1-x| < δ ∧ |p.2| < δ) →
    (∀ l ∈ U, l.1 < m-δ ∧ (∀ z : ℝ, |z| < 20*δ → z < atX l (x-2*δ)) ∧
      ∀ z : ℝ, |z-m*(y-x)| < 40*δ → atX l y < z) →
    ∃ P, Crest k x y m δ S U P

def SteepSpec (k : ℕ) : Prop :=
  ∀ {u v : Pt} {a b : ℝ}, u.1 < v.1 → a < b → b < sec u v →
    ∃ V E, Tree k u v V E ∧ Upper V ∧
      ∀ f ∈ E, a < (wire f).1 ∧ (f.1 = u ∨ (wire f).1 < b)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def CloseOrigin (δ : ℝ) (l : Wire) : Prop :=
  ∃ p : Pt, |p.1| < δ ∧ |p.2| < δ ∧ gap l p = 0

def ExtraLine (l : Wire) : Prop :=
  (|l.1-1| < 1/100 ∧ |l.2| < 1/100) ∨
    (l.1 = 3/2 ∧ |l.2-1/2| < 1/10) ∨ (|l.1-11/10| < 1/40 ∧ |l.2-1/10| < 1/20)

structure Ascent (d : Bool) (k : ℕ) (w δ L : ℝ) (B : Finset Pt) (U : Finset Wire)
    (R : Row) : Prop where
  built : Built d k R
  start : R.a = K w
  size : R.E.card ≤ (B.card + U.card + 3) * weight k
  slope : ∀ e ∈ R.E, 1 ≤ (wire e).1
  fixed : ∀ l ∈ Wires d R, L < l.1
  guide : ∀ l ∈ Wires d R, EastLine w l ∨ (4 < l.1 ∧ gap l (K w) = 0)
  top : ∀ l ∈ Wires d R, 0 ≤ gap l R.b
  high : ∀ l : Wire, 2 < l.1 → CloseOrigin δ l →
    (∀ v ∈ R.V, 0 < gap l v) ∧ 1/2 < gap l R.b
  meet : ∀ l : Wire, |l.1| < δ → (∃ p ∈ B, gap l p = 0) → Tracks R l ∧ gap l R.b < 0
  extra : ∀ l ∈ U, Tracks R l ∧ gap l R.b < 0

def AscentSpec (k : ℕ) : Prop :=
  ∀ {w δ L : ℝ} {B : Finset Pt},
    0 < w → w ≤ 1 → 0 < δ → δ < w/10000000 → 2 < L → L+10*δ < 3 →
    Bend B (3-δ) (3+δ) → (∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ) →
    ∃ R, Ascent true k w δ L B ∅ R ∧ OnH R.b ∧ (∀ p ∈ R.V, p.2 ≤ p.1) ∧
      Anchored R ∧ (deferE R).card ≤ weight k

def FinalAscentSpec (k : ℕ) : Prop :=
  ∀ {δ L : ℝ} {B : Finset Pt} {U : Finset Wire},
    0 < δ → δ < 1/10000000 → 2 < L → L+10*δ < 3 →
    Bend B (3-δ) (3+δ) → (∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ) →
    (∀ l ∈ U, ExtraLine l) →
    ∃ R, Ascent false k 1 δ L B U R ∧ R.b.1 = 5 ∧ |R.b.2-9| < 40*δ ∧
      ∀ e ∈ R.E, 3-2*δ < (wire e).1

end Kup
end

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {u v p : Pt} {a b c : ℝ}
  {V W : Finset Pt} {E D : Finset Chord}

theorem treeJoin (h : Tree k u p V E) (g : Tree k p v W D)
    (hl : Upper V) (hr : Upper W)
    (hs : ∀ e ∈ E, c < (wire e).1) (ht : ∀ e ∈ D, (wire e).1 < c) :
    Upper (V ∪ W) :=
  Upper.glue (Shape.one h) (Shape.one g) rfl hl hr
    (fun _ he _ hf _ _ => (ht _ hf).trans (hs _ he))

theorem fillTree (hk : 0 < k) (hu : u.1 < v.1) (ha : a < sec u v) (hb : sec u v < b) :
    ∃ V E, Tree k u v V E ∧ Upper V ∧
      ∀ f ∈ E, a < (wire f).1 ∧ (wire f).1 < b := by
  induction k generalizing u v a b with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      refine ⟨_,_,Tree.leaf hu,Upper.pair hu,?_⟩
      intro f hf
      obtain rfl := mem_singleton.mp hf
      exact ⟨ha,hb⟩
    have hk' := Nat.pos_of_ne_zero hz
    obtain ⟨x,hx,hx'⟩ := exists_between hb
    obtain ⟨y,hy,hy'⟩ := exists_between ha
    obtain ⟨p,hp,hp',he,hf⟩ := split_sec hu hx hy'
    obtain ⟨V,E,h,j,h₁⟩ := ih hk' hp (hx.trans_eq he.symm) (he.trans_lt hx')
    obtain ⟨W,D,g,l,h₂⟩ := ih hk' hp' (hy.trans_eq hf.symm) (hf.trans_lt hy')
    refine ⟨_,_,Tree.split h g,treeJoin h g j l
      (fun _ ht => (h₁ _ ht).1) (fun _ ht => (h₂ _ ht).2),?_⟩
    intro f hmem
    rcases mem_insert.mp hmem with hf|hf
    · subst f
      exact ⟨ha,hb⟩
    rcases mem_union.mp hf with ht|ht
    · exact ⟨ha.trans (h₁ _ ht).1,(h₁ _ ht).2⟩
    exact ⟨(h₂ _ ht).1,(h₂ _ ht).2.trans hb⟩

end Kup.UY
end

namespace Kup
open Finset UY
open scoped Classical

theorem steep {k : ℕ} (hk : 0 < k) : SteepSpec k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro u v a b hu ha hb
    by_cases hz : k = 0
    · subst k
      refine ⟨_,_,Tree.leaf hu,Upper.pair hu,?_⟩
      intro f hf
      obtain rfl := mem_singleton.mp hf
      exact ⟨ha.trans hb,Or.inl rfl⟩
    have hk' := Nat.pos_of_ne_zero hz
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    obtain ⟨y,hy,hy'⟩ := exists_between hc
    obtain ⟨x,hx⟩ := exists_gt (sec u v)
    obtain ⟨p,hp,hp',he,hf⟩ := split_sec hu hx (hy'.trans (hc'.trans hb))
    obtain ⟨V,E,h,j,h₁⟩ := ih hk' hp hc' ((hb.trans hx).trans_eq he.symm)
    obtain ⟨W,D,g,l,h₂⟩ := fillTree hk' hp' (hy.trans_eq hf.symm) (hf.trans_lt hy')
    refine ⟨_,_,Tree.split h g,treeJoin h g j l
      (fun _ ht => (h₁ _ ht).1) (fun _ ht => (h₂ _ ht).2),?_⟩
    intro f hmem
    rcases mem_insert.mp hmem with hf|hf
    · subst f
      exact ⟨ha.trans hb,Or.inl rfl⟩
    rcases mem_union.mp hf with ht|ht
    · exact ⟨hc.trans (h₁ _ ht).1,(h₁ _ ht).2⟩
    exact ⟨(h₂ _ ht).1,Or.inr ((h₂ _ ht).2.trans hc')⟩

end Kup

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {ι κ : Type} {a b c : ℝ} {u v p : Pt} {l : Wire}
  {S T : Finset Pt}

theorem aboveBound (s : Finset ι) (f : ι → ℝ) (hab : a < b)
    (h : ∀ i ∈ s, f i < b) : ∃ c, a < c ∧ c < b ∧ ∀ i ∈ s, f i < c := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · obtain ⟨c,x,y⟩ := exists_between hab
    exact ⟨c,x,y,by simp [hs]⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image f hs
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hab (h i hi))
  exact ⟨c,(max_lt_iff.mp hc).1,hc',fun j hj => (hm j hj).trans_lt (max_lt_iff.mp hc).2⟩

theorem belowBound (s : Finset ι) (f : ι → ℝ) (hab : a < b)
    (h : ∀ i ∈ s, a < f i) : ∃ c, a < c ∧ c < b ∧ ∀ i ∈ s, c < f i := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · obtain ⟨c,x,y⟩ := exists_between hab
    exact ⟨c,x,y,by simp [hs]⟩
  obtain ⟨i,hi,hm⟩ := s.exists_min_image f hs
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hab (h i hi))
  exact ⟨c,hc,(lt_min_iff.mp hc').1,fun j hj => (lt_min_iff.mp hc').2.trans_le (hm j hj)⟩

theorem bendPair (hu : u.1 < v.1) (ha : a < sec u v) (hb : sec u v < b) :
    Bend {u,v} a b := by
  refine ⟨(Tree.leaf hu).chain,?_,Upper.pair hu⟩
  intro p hp q hq ht
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact ⟨ha,hb⟩ | linarith

theorem hit (hu : u.1 < v.1) (ha : a < sec u v) (hb : sec u v < b)
    (hl : l.1 < a) (h₁ : 0 < gap l u) (h₂ : gap l v < 0) :
    ∃ p, u.1 < p.1 ∧ p.1 < v.1 ∧ sec u p < b ∧ a < sec p v ∧
      sec p v < sec u p ∧ gap l p = 0 := by
  let m := link u v
  have h₃ : gap m u = 0 := gap_link_l _ _
  have h₄ : gap m v = 0 := gap_link_r hu.ne
  obtain ⟨r,hr,hr',hm,hr₀⟩ := hit_between (h₃.trans_lt h₁) (h₂.trans_eq h₄.symm) hu
  have he : sec u r = sec u v := (congrArg Prod.fst (link_eq hr h₃ hm))
  have he' : sec r v = sec u v := (congrArg Prod.fst (link_eq hr' hm h₄))
  let f : ℝ → Pt := fun x => (x,atX l x)
  have hc : Tendsto f (𝓝 r.1) (𝓝 r) := by
    have h : ContinuousAt f r.1 := by unfold f atX; fun_prop
    have e : f r.1 = r := Prod.ext rfl (sub_eq_zero.mp hr₀)
    simpa only [e] using h.tendsto
  have hu' : Tendsto (fun x => sec u (f x)) (𝓝 r.1) (𝓝 (sec u r)) :=
    (hc.snd_nhds.sub tendsto_const_nhds).div (hc.fst_nhds.sub tendsto_const_nhds)
      (sub_pos.mpr hr).ne'
  have hv' : Tendsto (fun x => sec (f x) v) (𝓝 r.1) (𝓝 (sec r v)) :=
    (tendsto_const_nhds.sub hc.snd_nhds).div (tendsto_const_nhds.sub hc.fst_nhds)
      (sub_pos.mpr hr').ne'
  have ht : ∀ᶠ x in 𝓝 r.1, u.1 < x ∧ sec u (f x) < b ∧ a < sec (f x) v :=
    Eventually.and (lt_mem_nhds hr) ((hu'.eventually_lt tendsto_const_nhds (he.trans_lt hb)).and
      (tendsto_const_nhds.eventually_lt hv' (ha.trans_eq he'.symm)))
  have hy : ∀ᶠ x in 𝓝[<] r.1, u.1 < x ∧ sec u (f x) < b ∧ a < sec (f x) v :=
    ht.filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hy,hb',ha'⟩ := (eventually_mem_nhdsWithin.and hy).exists
  have hxr : (f x).1 < r.1 := hx
  have hxf := hxr.trans hr'
  have hg : gap l (f x) = 0 := sub_self _
  have hs : gap m (f x) < 0 := by
    have hn : sec (f x) r = l.1 := congrArg Prod.fst (link_eq hxr hg hr₀)
    exact (gap_up (l := m) hxr (hn.trans_lt (hl.trans ha))).trans_eq hm
  exact ⟨f x,hy,hxf,hb',ha',((gap_cmp m hxf).1.mp (hs.trans_eq h₄.symm)).trans
    ((gap_cmp m (show u.1 < (f x).1 from hy)).2.1.mp (hs.trans_eq h₃.symm)),hg⟩

theorem sepSlope (hab : a < b) (h : Bend S a b) (hp : p ∈ S) :
    ∃ c, a < c ∧ c < b ∧ (∀ x ∈ S, x.1 < p.1 → c < sec x p) ∧
      (∀ y ∈ S, p.1 < y.1 → sec p y < c) := by
  let X := S.filter fun x => x.1 < p.1
  let Y := S.filter fun y => p.1 < y.1
  have hx (x) (h' : x ∈ X) := mem_filter.mp h'
  have hy (y) (h' : y ∈ Y) := mem_filter.mp h'
  obtain ⟨r,hr,hr',h₁⟩ : ∃ r, a < r ∧ r ≤ b ∧
      (∀ x ∈ X, r ≤ sec x p) ∧ ∀ y ∈ Y, sec p y < r := by
    rcases X.eq_empty_or_nonempty with hX|hX
    · exact ⟨b,hab,le_rfl,by simp [hX],
        fun y h' => (h.2.1 _ hp _ (hy _ h').1 (hy _ h').2).2⟩
    obtain ⟨x,hx',ht⟩ := X.exists_min_image (fun z => sec z p) hX
    have hw := h.2.1 x (hx _ hx').1 p hp (hx _ hx').2
    exact ⟨sec x p,hw.1,hw.2.le,ht,fun y h' =>
      h.2.2 _ (hx _ hx').1 _ hp _ (hy _ h').1 (hx _ hx').2 (hy _ h').2⟩
  obtain ⟨c,x,y,h₂⟩ := aboveBound Y (sec p) hr h₁.2
  exact ⟨c,x,y.trans_le hr',fun _ h' ht => y.trans_le (h₁.1 _ (mem_filter.mpr ⟨h',ht⟩)),
    fun _ h' ht => h₂ _ (mem_filter.mpr ⟨h',ht⟩)⟩

end Kup.UY
end

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {a b c : ℝ} {u v p : Pt} {S T : Finset Pt} {U : Finset Wire}

def frame (u v : Pt) (S : Finset Pt) := insert u (insert v S)
def leftPts (S : Finset Pt) (p : Pt) := S.filter fun v => v.1 < p.1
def rightPts (S : Finset Pt) (p : Pt) := S.filter fun v => p.1 < v.1

theorem bendLeft (hs : Bend S a b) (hp : p ∈ S) (ht : T ⊆ S)
    (hb : ∀ v ∈ T, v.1 ≤ p.1) (hc : ∀ x ∈ S, x.1 < p.1 → c < sec x p) :
    Bend T c b := by
  refine ⟨hs.1.sub ht,?_,Upper.sub hs.2.2 ht⟩
  intro x hx y hy h
  refine ⟨?_,(hs.2.1 _ (ht hx) _ (ht hy) h).2⟩
  have hn := hc _ (ht hx) (h.trans_le (hb y hy))
  rcases (hb y hy).lt_or_eq with h'|h'
  · exact hn.trans (sec_fall h h' (hs.2.2 _ (ht hx) _ (ht hy) _ hp h h')).2
  rw [hs.1.eq (ht hy) hp h']
  exact hn

theorem bendRight (hs : Bend S a b) (hp : p ∈ S) (ht : T ⊆ S)
    (hb : ∀ v ∈ T, p.1 ≤ v.1) (hc : ∀ x ∈ S, p.1 < x.1 → sec p x < c) :
    Bend T a c := by
  refine ⟨hs.1.sub ht,?_,Upper.sub hs.2.2 ht⟩
  intro x hx y hy h
  refine ⟨(hs.2.1 _ (ht hx) _ (ht hy) h).1,?_⟩
  have hn := hc _ (ht hy) ((hb x hx).trans_lt h)
  rcases (hb x hx).lt_or_eq with h'|h'
  · exact (sec_fall h' h (hs.2.2 _ hp _ (ht hx) _ (ht hy) h' h)).1.trans hn
  rw [hs.1.eq hp (ht hx) h' |>.symm]
  exact hn

structure Pivot (u v p : Pt) (a b c : ℝ) (S : Finset Pt) : Prop where
  l : u.1 < p.1
  r : p.1 < v.1
  bot : a < c
  top : c < b
  left : Bend (frame u p (leftPts S p)) c b
  right : Bend (frame p v (rightPts S p)) a c
  eq : ∀ x ∈ S, x.1 = p.1 → x = p

theorem fromPoint (hab : a < b) (hs : Bend (frame u v S) a b)
    (hp : p ∈ S) (hl : u.1 < p.1) (hr : p.1 < v.1) : ∃ c, Pivot u v p a b c S := by
  have hp' : p ∈ frame u v S := by simp [frame,hp]
  obtain ⟨c,ha,hb,hx,hy⟩ := sepSlope hab hs hp'
  refine ⟨c,hl,hr,ha,hb,bendLeft hs hp' ?_ ?_ hx,bendRight hs hp' ?_ ?_ hy,
    fun _ h e => hs.1.eq (by simp [frame,h]) hp' e⟩
  · intro z hz
    simp only [frame,leftPts,mem_insert,mem_filter] at hz
    rcases hz with rfl|rfl|⟨h,_⟩ <;> simp [frame, *]
  · intro z hz
    simp only [frame,leftPts,mem_insert,mem_filter] at hz
    rcases hz with rfl|rfl|⟨_,h⟩ <;> first | exact le_rfl | exact hl.le | exact h.le
  · intro z hz
    simp only [frame,rightPts,mem_insert,mem_filter] at hz
    rcases hz with rfl|rfl|⟨h,_⟩ <;> simp [frame, *]
  · intro z hz
    simp only [frame,rightPts,mem_insert,mem_filter] at hz
    rcases hz with rfl|rfl|⟨_,h⟩ <;> first | exact le_rfl | exact hr.le | exact h.le

theorem fromLine {l : Wire} (hu : u.1 < v.1) (hs : Bend (frame u v ∅) a b)
    (hl : l.1 < a) (h₁ : 0 < gap l u) (h₂ : gap l v < 0) :
    ∃ p c, Pivot u v p a b c ∅ ∧ gap l p = 0 := by
  have hx := hs.2.1 u (by simp [frame]) v (by simp [frame]) hu
  obtain ⟨p,hp,hp',ha,hb,hc,hg⟩ := hit hu hx.1 hx.2 hl h₁ h₂
  obtain ⟨c,hd,he⟩ := exists_between hc
  refine ⟨p,c,⟨hp,hp',hb.trans hd,he.trans ha,?_,?_,?_⟩,hg⟩
  · simpa [frame,leftPts] using bendPair hp he ha
  · simpa [frame,rightPts] using bendPair hp' hb hd
  simp

theorem countSplit {ι : Type} (I : Finset ι) (f : ι → ℝ) :
    (I.filter fun x => f x < 0).card + (I.filter fun x => 0 < f x).card ≤ I.card := by
  classical
  have hd : Disjoint (I.filter fun x => f x < 0) (I.filter fun x => 0 < f x) :=
    disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem countStrict {ι : Type} (I : Finset ι) (f : ι → ℝ)
    (hz : ∃ i ∈ I, f i = 0) :
    (I.filter fun x => f x < 0).card + (I.filter fun x => 0 < f x).card < I.card := by
  obtain ⟨i,hi,he⟩ := hz
  classical
  have hd : Disjoint (I.filter fun x => f x < 0) (I.filter fun x => 0 < f x) :=
    disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
  rw [← card_union_of_disjoint hd]
  apply card_lt_card
  refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),fun h => ?_⟩
  simpa [he] using h hi

def leftW (U : Finset Wire) (p : Pt) := U.filter fun l => gap l p < 0
def rightW (U : Finset Wire) (p : Pt) := U.filter fun l => 0 < gap l p

theorem choosePivot (hu : u.1 < v.1) (hs : Bend (frame u v S) a b)
    (hi : ∀ p ∈ S, u.1 < p.1 ∧ p.1 < v.1)
    (hw : ∀ l ∈ U, l.1 < a ∧ 0 < gap l u ∧ gap l v < 0)
    (hne : 0 < S.card + U.card) :
    ∃ p c, Pivot u v p a b c S ∧ (leftPts S p).card + (leftW U p).card +
      ((rightPts S p).card + (rightW U p).card) < S.card + U.card := by
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · subst S
    have hu' : 0 < U.card := by simpa using hne
    obtain ⟨l,hl⟩ := card_pos.mp hu'
    obtain ⟨h₁,h₂,h₃⟩ := hw _ hl
    obtain ⟨p,c,he,hg⟩ := fromLine hu hs h₁ h₂ h₃
    refine ⟨p,c,he,?_⟩
    simpa [leftPts,rightPts,leftW,rightW] using
      countStrict U (fun l => gap l p) ⟨l,hl,hg⟩
  have ha := hs.2.1 u (by simp [frame]) v (by simp [frame]) hu
  obtain ⟨c,hc⟩ := fromPoint (ha.1.trans ha.2) hs hp (hi _ hp).1 (hi _ hp).2
  refine ⟨p,c,hc,?_⟩
  have h₁ : (leftPts S p).card + (rightPts S p).card < S.card := by
    simpa only [leftPts,rightPts,sub_neg,sub_pos] using
      countStrict S (fun x => x.1-p.1) ⟨p,hp,sub_self _⟩
  have h₂ : (leftW U p).card + (rightW U p).card ≤ U.card :=
    countSplit U (fun l => gap l p)
  omega

end Kup.UY
end

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {a b c : ℝ} {u v p : Pt} {S : Finset Pt} {U : Finset Wire}
  {P Q : Row}

structure Piece (k : ℕ) (a b : ℝ) (u v : Pt) (S : Finset Pt) (U : Finset Wire) (P : Row) : Prop where
  row : Shape k P
  curve : Upper P.V
  fst : P.a = u
  snd : P.b = v
  slope : ∀ e ∈ P.E, a < (wire e).1 ∧ (wire e).1 < b
  count : P.E.card ≤ (S.card+U.card+1)*weight k
  keep : S ⊆ P.J
  meet : ∀ l ∈ U, ∃ p ∈ P.J, gap l p = 0

theorem pairPiece (hk : 0 < k) (hu : u.1 < v.1) (hs : Bend (frame u v ∅) a b) :
    ∃ P, Piece k a b u v ∅ ∅ P := by
  have hx := hs.2.1 u (by simp [frame]) v (by simp [frame]) hu
  obtain ⟨V,E,hv,hc,hf⟩ := fillTree hk hu hx.1 hx.2
  refine ⟨oneRow u v V E,Shape.one hv,hc,rfl,rfl,hf,?_,empty_subset _,?_⟩
  · simp [oneRow,hv.size]
  · simp

theorem Piece.join (hp : Pivot u v p a b c S)
    (hl : Piece k c b u p (leftPts S p) (leftW U p) P)
    (hr : Piece k a c p v (rightPts S p) (rightW U p) Q)
    (hcount : (leftPts S p).card + (leftW U p).card +
      ((rightPts S p).card + (rightW U p).card) < S.card + U.card) :
    Piece k a b u v S U (cat P Q) := by
  have he := hl.snd.trans hr.fst.symm
  have hcur := Upper.glue hl.row hr.row he hl.curve hr.curve
    (fun e h f g _ _ => (hr.slope f g).2.trans (hl.slope e h).1)
  have hm : p ∈ (cat P Q).J :=
    mem_union_left _ (show p ∈ P.J by rw [← hl.snd]; exact hl.row.last)
  refine ⟨hl.row.append hr.row he,hcur,hl.fst,hr.snd,?_,?_,?_,?_⟩
  · intro e h
    rcases mem_union.mp h with h|h
    · exact ⟨hp.bot.trans (hl.slope _ h).1,(hl.slope _ h).2⟩
    · exact ⟨(hr.slope _ h).1,(hr.slope _ h).2.trans hp.top⟩
  · refine (card_union_le P.E Q.E).trans ((Nat.add_le_add hl.count hr.count).trans ?_)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    rcases lt_trichotomy x.1 p.1 with h|h|h
    · exact mem_union_left _ (hl.keep (mem_filter.mpr ⟨hx,h⟩))
    · rw [hp.eq _ hx h]
      exact hm
    exact mem_union_right _ (hr.keep (mem_filter.mpr ⟨hx,h⟩))
  intro l h
  rcases lt_trichotomy (gap l p) 0 with h'|h'|h'
  · obtain ⟨x,hx,hg⟩ := hl.meet _ (mem_filter.mpr ⟨h,h'⟩)
    exact ⟨x,mem_union_left _ hx,hg⟩
  · exact ⟨p,hm,h'⟩
  obtain ⟨x,hx,hg⟩ := hr.meet _ (mem_filter.mpr ⟨h,h'⟩)
  exact ⟨x,mem_union_right _ hx,hg⟩

theorem piece (hk : 0 < k) (hu : u.1 < v.1) (hs : Bend (frame u v S) a b)
    (hi : ∀ p ∈ S, u.1 < p.1 ∧ p.1 < v.1)
    (hw : ∀ l ∈ U, l.1 < a ∧ 0 < gap l u ∧ gap l v < 0) :
    ∃ P, Piece k a b u v S U P := by
  suffices H : ∀ n : ℕ, ∀ {a b : ℝ} {u v : Pt} {S : Finset Pt} {U : Finset Wire},
      u.1 < v.1 → Bend (frame u v S) a b →
      (∀ p ∈ S, u.1 < p.1 ∧ p.1 < v.1) →
      (∀ l ∈ U, l.1 < a ∧ 0 < gap l u ∧ gap l v < 0) →
      S.card+U.card ≤ n → ∃ P, Piece k a b u v S U P from
    H _ hu hs hi hw le_rfl
  intro n
  induction n with
  | zero =>
    intro a b u v S U h₁ h₂ h₃ h₄ h₅
    have hs' : S = ∅ := card_eq_zero.mp (by omega)
    have hu' : U = ∅ := card_eq_zero.mp (by omega)
    subst S U
    exact pairPiece hk h₁ h₂
  | succ n ih =>
    intro a b u v S U h₁ h₂ h₃ h₄ h₅
    by_cases h₀ : S.card + U.card ≤ n
    · exact ih h₁ h₂ h₃ h₄ h₀
    obtain ⟨p,c,hp,hcnt⟩ := choosePivot h₁ h₂ h₃ h₄ (by omega)
    have hl : ∃ P, Piece k c b u p (leftPts S p) (leftW U p) P := by
      refine ih hp.l hp.left ?_ ?_ (by omega)
      · intro x hx
        obtain ⟨h,t⟩ := mem_filter.mp hx
        exact ⟨(h₃ _ h).1,t⟩
      · intro l hl
        obtain ⟨h,t⟩ := mem_filter.mp hl
        exact ⟨(h₄ _ h).1.trans hp.bot,(h₄ _ h).2.1,t⟩
    have hr : ∃ P, Piece k a c p v (rightPts S p) (rightW U p) P := by
      refine ih hp.r hp.right ?_ ?_ (by omega)
      · intro x hx
        obtain ⟨h,t⟩ := mem_filter.mp hx
        exact ⟨t,(h₃ _ h).2⟩
      · intro l hl
        obtain ⟨h,t⟩ := mem_filter.mp hl
        exact ⟨(h₄ _ h).1,t,(h₄ _ h).2.2⟩
    obtain ⟨P,hP⟩ := hl
    obtain ⟨Q,hQ⟩ := hr
    exact ⟨_,Piece.join hp hP hQ hcnt⟩

end Kup.UY
end

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {a b x y : ℝ} {S : Finset Pt} {p u v : Pt}

theorem insLeft (h : Bend S a b) (hu : ∀ x ∈ S, u.1 < x.1)
    (hs : ∀ x ∈ S, a < sec u x ∧ sec u x < b)
    (ht : ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 → sec x y < sec u x) :
    Bend (insert u S) a b := by
  have hm (x) (hx : x ∈ insert u S) (y) (hy : y ∈ insert u S)
      (e : x.1 < y.1) : y ∈ S := by
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hx with rfl|hx
      · exact (lt_irrefl _ e).elim
      exact ((hu _ hx).not_gt e).elim
    exact hy
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · exact ((hu _ hy').ne e).elim
    · exact ((hu _ hx').ne' e).elim
    exact h.1.eq hx' hy' e
  · intro x hx y hy e
    have hy' := hm _ hx _ hy e
    rcases mem_insert.mp hx with rfl|hx
    · exact hs _ hy'
    exact h.2.1 _ hx _ hy' e
  · intro x hx y hy z hz e f
    have hy' := hm _ hx _ hy e
    have hz' := hm _ hy _ hz f
    rcases mem_insert.mp hx with rfl|hx
    · exact ht _ hy' _ hz' f
    exact h.2.2 _ hx _ hy' _ hz' e f

theorem insRight (h : Bend S a b) (hu : ∀ x ∈ S, x.1 < u.1)
    (hs : ∀ x ∈ S, a < sec x u ∧ sec x u < b)
    (ht : ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 → sec y u < sec x y) :
    Bend (insert u S) a b := by
  have hm (x) (hx : x ∈ insert u S) (y) (hy : y ∈ insert u S)
      (e : x.1 < y.1) : x ∈ S := by
    rcases mem_insert.mp hx with rfl|hx
    · rcases mem_insert.mp hy with rfl|hy
      · exact (lt_irrefl _ e).elim
      exact ((hu _ hy).not_gt e).elim
    exact hx
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · exact ((hu _ hy').ne' e).elim
    · exact ((hu _ hx').ne e).elim
    exact h.1.eq hx' hy' e
  · intro x hx y hy e
    have hx' := hm _ hx _ hy e
    rcases mem_insert.mp hy with rfl|hy
    · exact hs _ hx'
    exact h.2.1 _ hx' _ hy e
  · intro x hx y hy z hz e f
    have hx' := hm _ hx _ hy e
    have hy' := hm _ hy _ hz f
    rcases mem_insert.mp hz with rfl|hz
    · exact ht _ hx' _ hy' e
    exact h.2.2 _ hx' _ hy' _ hz e f

theorem extendLeft (h : Bend S a b) (hab : a < b) (hs : S.Nonempty)
    (hu : ∀ u ∈ S, x < u.1) : ∃ u, u.1 = x ∧ Bend (insert u S) a b := by
  obtain ⟨p,hp,hp'⟩ := S.exists_min_image Prod.fst hs
  obtain ⟨c,ha,hb,_,h₁⟩ := sepSlope hab h hp
  let u : Pt := (x,p.2-c*(p.1-x))
  have he : sec u p = c := by
    unfold sec
    rw [div_eq_iff (sub_pos.mpr (hu _ hp)).ne']
    simp [u]
  have h₂ (v) (hv : v ∈ S) (ht : p.1 < v.1) :
      sec p v < sec u v ∧ sec u v < sec u p :=
    sec_fall (show u.1 < p.1 from hu _ hp) ht ((h₁ v hv ht).trans_eq he.symm)
  refine ⟨u,rfl,insLeft h (u := u) hu ?_ ?_⟩
  · intro v hv
    rcases (hp' _ hv).lt_or_eq with ht|ht
    · exact ⟨(h.2.1 _ hp _ hv ht).1.trans (h₂ v hv ht).1,
        (h₂ v hv ht).2.trans (he.trans_lt hb)⟩
    rw [← h.1.eq hp hv ht,he]
    exact ⟨ha,hb⟩
  intro v hv z hz ht
  rcases (hp' _ hv).lt_or_eq with hv'|hv'
  · exact (h.2.2 _ hp _ hv _ hz hv' ht).trans (h₂ v hv hv').1
  have e := h.1.eq hp hv hv'
  subst v
  exact (h₁ _ hz ht).trans_eq he.symm

theorem extendRight (h : Bend S a b) (hab : a < b) (hs : S.Nonempty)
    (hu : ∀ u ∈ S, u.1 < x) : ∃ u, u.1 = x ∧ Bend (insert u S) a b := by
  obtain ⟨p,hp,hp'⟩ := S.exists_max_image Prod.fst hs
  obtain ⟨c,ha,hb,h₁,_⟩ := sepSlope hab h hp
  let u : Pt := (x,p.2+c*(x-p.1))
  have he : sec p u = c := by
    unfold sec
    rw [div_eq_iff (sub_pos.mpr (hu _ hp)).ne']
    simp [u]
  have h₂ (v) (hv : v ∈ S) (ht : v.1 < p.1) :
      sec p u < sec v u ∧ sec v u < sec v p :=
    sec_fall ht (show p.1 < u.1 from hu _ hp) (he.trans_lt (h₁ v hv ht))
  refine ⟨u,rfl,insRight h (u := u) hu ?_ ?_⟩
  · intro v hv
    rcases (hp' _ hv).lt_or_eq with ht|ht
    · exact ⟨(ha.trans_eq he.symm).trans (h₂ v hv ht).1,
        (h₂ v hv ht).2.trans (h.2.1 _ hv _ hp ht).2⟩
    rw [← h.1.eq hp hv ht.symm,he]
    exact ⟨ha,hb⟩
  intro z hz v hv ht
  rcases (hp' _ hv).lt_or_eq with hv'|hv'
  · exact (h₂ v hv hv').2.trans (h.2.2 _ hz _ hv _ hp ht hv')
  have e := h.1.eq hp hv hv'.symm
  subst v
  exact he.trans_lt (h₁ _ hz ht)

end Kup.UY
end

noncomputable section
namespace Kup.UY
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {x y m δ : ℝ} {p u v : Pt} {S : Finset Pt} {U : Finset Wire}

theorem auxSet (x : ℝ) (hd : 0 < δ) (hs : Bend S (m-δ) (m+δ))
    (hh : ∀ p ∈ S, |p.1-x| < δ ∧ |p.2| < δ) :
    ∃ T, S ⊆ T ∧ T.Nonempty ∧ Bend T (m-δ) (m+δ) ∧
    ∀ p ∈ T, |p.1-x| < δ ∧ |p.2| < δ := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    refine ⟨{(x,0)},empty_subset _,singleton_nonempty _,⟨?_,?_,?_⟩,?_⟩
    · intro p hp q hq he
      exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
    · simp
    · simp
    · simp [hd]
  exact ⟨S,Subset.rfl,h,hs,hh⟩

theorem leftEst (hm : |m| ≤ 4) (hd : 0 < δ) (hδ : δ ≤ 1/100)
    (hx : u.1 = x-2*δ) (hp : |p.1-x| < δ ∧ |p.2| < δ)
    (hs : m-δ < sec u p ∧ sec u p < m+δ) : |u.2| < 20*δ := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hp.2
  obtain ⟨h₅,h₆⟩ := abs_le.mp hm
  have ht : u.1 < p.1 := by linarith
  have ha : -5 < sec u p := by linarith [hs.1]
  have hb : sec u p < 5 := by linarith [hs.2]
  rw [lt_sec ht] at ha
  rw [sec_lt ht] at hb
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem rightEst (hm : |m| ≤ 4) (hd : 0 < δ) (hδ : δ ≤ 1/100)
    (hy : x+δ < y) (hy' : y ≤ x+4)
    (hu : u.1 = x-2*δ) (hv : v.1 = y) (hl : |u.2| < 20*δ)
    (hs : m-δ < sec u v ∧ sec u v < m+δ) : |v.2-m*(y-x)| < 40*δ := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  obtain ⟨h₃,h₄⟩ := abs_le.mp hm
  have ht : u.1 < v.1 := by linarith
  have ha := (lt_sec ht).mp hs.1
  have hb := (sec_lt ht).mp hs.2
  rw [hu,hv] at ha hb
  have h₅ := mul_le_mul_of_nonneg_left h₃ hd.le
  have h₆ := mul_le_mul_of_nonneg_left h₄ hd.le
  have h₇ := mul_le_mul_of_nonneg_left
    (show y-(x-2*δ) ≤ 5 by linarith) hd.le
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem chooseEnds (hm : |m| ≤ 4) (hd : 0 < δ) (hδ : δ ≤ 1/100)
    (hy : x+δ < y) (hy' : y ≤ x+4) (hs : Bend S (m-δ) (m+δ))
    (hh : ∀ p ∈ S, |p.1-x| < δ ∧ |p.2| < δ) :
    ∃ u v : Pt, u.1 = x-2*δ ∧ v.1 = y ∧ |u.2| < 20*δ ∧ |v.2-m*(y-x)| < 40*δ ∧
      Bend (frame u v S) (m-δ) (m+δ) := by
  obtain ⟨T,ht,hne,hT,hp⟩ := auxSet x hd hs hh
  have h₁ : m-δ < m+δ := by linarith
  obtain ⟨v,hv,hr⟩ := extendRight (x := y) hT h₁ hne
    (fun p h => by linarith [(abs_lt.mp (hp _ h).1).2])
  have h₂ : ∀ p ∈ insert v T, x-2*δ < p.1 := by
    intro p h
    rcases mem_insert.mp h with rfl|h'
    · linarith
    linarith [(abs_lt.mp (hp _ h').1).1]
  obtain ⟨u,hu,hl⟩ := extendLeft hr h₁ (insert_nonempty _ _) h₂
  obtain ⟨p,hp'⟩ := hne
  have ht' : p ∈ insert v T := mem_insert_of_mem hp'
  have hq := mem_insert_self v T
  have hs' (z) (hz : z ∈ insert v T) :=
    hl.2.1 _ (mem_insert_self _ _) _ (mem_insert_of_mem hz) (hu.trans_lt (h₂ _ hz))
  have hu' := leftEst hm hd hδ hu (hp _ hp') (hs' _ ht')
  refine ⟨u,v,hu,hv,hu',rightEst hm hd hδ hy hy' hu hv hu' (hs' _ hq),?_⟩
  have sub : frame u v S ⊆ insert u (insert v T) := insert_subset_insert _ (insert_subset_insert _ ht)
  exact ⟨hl.1.sub sub,fun _ ha _ hb => hl.2.1 _ (sub ha) _ (sub hb),Upper.sub hl.2.2 sub⟩

end Kup.UY
end

namespace Kup
open Finset UY
open scoped Classical

theorem crest {k : ℕ} (hk : 0 < k) : CrestSpec k := by
  intro x y m δ S U hm hd hδ hy hy' hs hh hw
  obtain ⟨u,v,hu,hv,hu',hv',hb⟩ := chooseEnds hm hd hδ hy hy' hs hh
  have hi : ∀ p ∈ S, u.1 < p.1 ∧ p.1 < v.1 := by
    intro p hp
    obtain ⟨ha,hb'⟩ := abs_lt.mp (hh _ hp).1
    exact ⟨by linarith,by linarith⟩
  have ho : ∀ l ∈ U, l.1 < m-δ ∧ 0 < gap l u ∧ gap l v < 0 := by
    intro l hl
    obtain ⟨ha,hb',hc⟩ := hw l hl
    rw [gap,gap,hu,hv]
    exact ⟨ha,sub_pos.mpr (hb' _ hu'),sub_neg.mpr (hc _ hv')⟩
  obtain ⟨P,h⟩ := piece hk (show u.1 < v.1 by linarith) hb hi ho
  refine ⟨P,h.row,h.curve,?_,?_,?_,?_,h.slope,h.count,h.keep,h.meet⟩
  · rw [h.fst,hu]
  · rw [h.snd,hv]
  · rw [h.fst]
    exact hu'
  · rw [h.snd]
    exact hv'

end Kup

noncomputable section
namespace Kup.UI
open Finset Filter Topology
open scoped Classical

structure Params (w δ L : ℝ) : Prop where
  pos : 0 < w
  unit : w ≤ 1
  tiny : 0 < δ
  bound : δ < w/10000000
  lower : 2 < L
  upper : L+10*δ < 3

variable {k : ℕ} {w δ L y : ℝ} {u p v : Pt} {l : Wire}
  {P : Row} {B : Finset Pt} {U : Finset Wire} {e : Chord}

theorem Params.small (h : Params w δ L) : δ < 1/10000000 := by
  linarith [h.bound,h.unit]

theorem Params.east (h : Params w δ L) (hx : |p.1-2| ≤ 2*δ) (hz : |p.2| ≤ 60*δ) :
    East w p := by
  constructor <;> linarith [h.bound,h.pos]

theorem Params.center (h : Params w δ L) (hx : |p.1-2| ≤ 2*δ) (hz : |p.2| ≤ 60*δ)
    (hm : |l.1-3| ≤ 4*δ) (hg : |gap l p| ≤ 10*δ) : EastLine w l := by
  have hw := h.bound
  have ht := h.tiny
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp hg
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hp : 0 < p.1 := by linarith [h.small]
  have hp' : p.1 < 3 := by linarith [h.small]
  have m₁ := mul_le_mul_of_nonneg_right hm₁ hp.le
  have m₂ := mul_le_mul_of_nonneg_right hm₂ hp.le
  have h₁ := mul_lt_mul_of_pos_left hp' ht
  unfold gap atX at hg₁ hg₂
  exact ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem Params.slab (h : Params w δ L) (hs : Shape k P)
    (ht : ∀ e ∈ P.E, 3-δ < (wire e).1)
    (hy : P.b.1 ≤ 5) (hb : |P.b.2-3*(P.b.1-2)| < 40*δ) (hv : v ∈ P.V) :
    v.2 < 2*v.1-3/4 := by
  have ha : P.b.2 < 2*P.b.1-3/4 := by linarith [(abs_lt.mp hb).2,h.small]
  rcases (hs.bounds _ hv).2.lt_or_eq with hx|hx
  · have hx' := hs.slope_lb (m := 2) (fun e he => by linarith [ht e he,h.small]) hv hs.snd hx
    linarith [(lt_sec hx).mp hx']
  rwa [hs.chain.eq hv hs.snd hx]

theorem Params.clearance (h : Params w δ L) (hl : 2 < l.1) (hc : CloseOrigin δ l)
    (hx : 1 ≤ v.1) (hy : v.2 < 2*v.1-3/4) : 1/2 < gap l v := by
  obtain ⟨p,hp,hq,hg⟩ := hc
  have h₁ := (abs_lt.mp hp).2
  have h₂ := (abs_lt.mp hq).1
  have ht := mul_lt_mul_of_pos_right hl (show 0 < v.1-p.1 by linarith [h.small])
  unfold gap atX at hg ⊢
  linarith [h.small]

theorem upperTop (hs : Shape k P) (hu : Upper P.V) (he : e ∈ P.E) :
    0 ≤ gap (wire e) P.b := by
  obtain ⟨a,b,c⟩ := hs.edges _ he
  rcases (hs.box he).2.lt_or_eq with h|h
  · exact (hu.outside a b c hs.snd (Or.inr h)).le
  rw [← hs.chain.eq b hs.snd h,wire_right c]

theorem upperIncident (hs : Shape k P) (hu : Upper P.V) (he : e ∈ P.E)
    (ht : e.1 = P.a) : sec P.a P.b ≤ (wire e).1 := by
  obtain ⟨a,b,c⟩ := hs.edges _ he
  change sec P.a P.b ≤ sec e.1 e.2
  rw [← ht]
  rcases (hs.box he).2.lt_or_eq with h|h
  · exact (sec_fall c h (hu _ a _ b _ hs.snd c h)).2.le
  rw [hs.chain.eq b hs.snd h]

theorem Params.beginLine (h : Params w δ L) (hs : Shape k P) (hu : Upper P.V)
    (ha : P.a = K w) (hx : |P.b.1-2| ≤ 2*δ) (hz : |P.b.2| ≤ 60*δ)
    (ht : ∀ f ∈ P.E, 3+2*δ < (wire f).1 ∧ (f.1 = P.a ∨ (wire f).1 < 3+3*δ))
    (he : e ∈ P.E) :
    EastLine w (wire e) ∨ (4 < (wire e).1 ∧ gap (wire e) (K w) = 0) := by
  have hj := h.tiny
  have hh := h.small
  have hs' := (h.east hx hz).steep h.pos h.unit
  rcases (ht e he).2 with he'|hm
  · right
    rw [← ha]
    rw [← ha] at hs'
    exact ⟨hs'.2.trans_le (upperIncident hs hu he he'),by rw [← he'];exact wire_left _⟩
  left
  refine h.center hx hz (abs_le.mpr ⟨by linarith [(ht e he).1],by linarith⟩) ?_
  have hp := (hs.edges _ he).1
  have hv := (hs.edges _ he).2.2.trans_le (hs.box he).2
  have hb := (hs.bounds _ hp).1
  rw [ha] at hb
  have h₁ := (K_time h.pos h.unit).1
  have h₂ := (abs_le.mp hx).2
  have hs₁ := hs.slope_lb (m := 3+2*δ) (fun _ hf => (ht _ hf).1) hp hs.snd hv
  have h₃ := mul_lt_mul_of_pos_right
    (show (wire e).1-sec e.1 P.b < δ by linarith) (sub_pos.mpr hv)
  have h₄ := mul_lt_mul_of_pos_left (show P.b.1-e.1.1 < 5 by linarith) hj
  have hg := gap_inc (wire e) hv.ne
  rw [wire_left] at hg
  rw [abs_of_nonneg (upperTop hs hu he)]
  linarith

theorem Params.crestLine (h : Params w δ L) (hc : Crest k 2 y 3 δ B U P)
    (hy : y ≤ 5) (he : e ∈ P.E) : EastLine w (wire e) := by
  have hd := h.tiny
  have hx : |P.a.1-2| ≤ 2*δ := by rw [hc.first];exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs := hc.row
  have hz : |P.a.2| ≤ 60*δ := by linarith [hc.left]
  obtain ⟨h₁,h₂⟩ := hc.slope _ he
  refine h.center hx hz (abs_le.mpr ⟨by linarith,by linarith⟩) ?_
  have hp := (hs.edges _ he).1
  have ht := (hs.box he).1
  rcases ht.lt_or_eq with ht'|ht'
  · have hu := hc.curve.outside hp (hs.edges _ he).2.1 (hs.edges _ he).2.2 hs.fst (Or.inl ht')
    have hb := (hs.bounds _ hp).2
    have hn := hs.slope_ub (m := 3+δ) (fun _ hf => (hc.slope _ hf).2) hs.fst hp ht'
    have hh := mul_lt_mul_of_pos_right (show sec P.a e.1 - (wire e).1 < 2*δ by linarith)
      (sub_pos.mpr ht')
    have hw := mul_lt_mul_of_pos_left
      (show e.1.1-P.a.1 < 4 by linarith [hc.first,hc.last,h.small]) hd
    have hg := gap_inc (wire e) ht'.ne
    rw [wire_left] at hg
    rw [abs_of_pos (show 0 < gap (wire e) P.a from hu)]
    linarith
  rw [hs.chain.eq hs.fst hp ht',wire_left,abs_zero]
  positivity

end Kup.UI
end

noncomputable section
namespace Kup.UI
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {w δ L y : ℝ} {u p v : Pt} {l : Wire}
  {P : Row} {B : Finset Pt} {U : Finset Wire} {e : Chord}

def Crosses (δ y : ℝ) (l : Wire) :=
  l.1 < 3-δ ∧ (∀ z : ℝ, |z| < 20*δ → z < atX l (2-2*δ)) ∧
    ∀ z : ℝ, |z-3*(y-2)| < 40*δ → atX l y < z

structure Core (k : ℕ) (w δ y : ℝ) (B : Finset Pt) (U : Finset Wire) (P : Row) : Prop where
  row : Shape k P
  curve : Upper P.V
  start : P.a = K w
  finish : P.b.1 = y
  last : |P.b.2-3*(y-2)| < 40*δ
  slope : ∀ f ∈ P.E, 3-δ < (wire f).1
  guide : ∀ f ∈ P.E, EastLine w (wire f) ∨
    (4 < (wire f).1 ∧ gap (wire f) (K w) = 0)
  size : P.E.card ≤ (B.card+U.card+2)*weight k
  keep : B ⊆ P.J
  meet : ∀ l ∈ U, ∃ p ∈ P.J, gap l p = 0

theorem makeCore (h : Params w δ L) (hk : 0 < k)
    (hy : 2+δ < y) (hy' : y ≤ 5)
    (hb : Bend B (3-δ) (3+δ)) (ht : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ)
    (hc : ∀ l ∈ U, Crosses δ y l) : ∃ P, Core k w δ y B U P := by
  have hd := h.tiny
  have hm := h.small
  obtain ⟨Q,hq⟩ := crest hk (x := 2) (y := y) (m := 3) (U := U)
    (by norm_num) hd (by linarith) hy (by linarith) hb ht hc
  have hx : |Q.a.1-2| ≤ 2*δ := by
    rw [hq.first]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hz : |Q.a.2| ≤ 60*δ := by linarith [hq.left]
  obtain ⟨hs,hr⟩ := (h.east hx hz).steep h.pos h.unit
  obtain ⟨V,E,hE,hV,hw⟩ := steep hk (a := 3+2*δ) (b := 3+3*δ) hs
    (by linarith) (by linarith)
  let T := oneRow (K w) Q.a V E
  have hs' : Shape k T := Shape.one hE
  have hU : Upper (cat T Q).V := Upper.glue hs' hq.row rfl hV hq.curve
    (fun e he f hf _ _ => by linarith [(hw _ he).1,(hq.slope _ hf).2])
  refine ⟨cat T Q,hs'.append hq.row rfl,hU,rfl,hq.last,hq.right,?_,?_,?_,?_,?_⟩
  · intro f hf
    rcases mem_union.mp hf with hf|hf
    · linarith [(hw _ hf).1]
    exact (hq.slope _ hf).1
  · intro f hf
    rcases mem_union.mp hf with hf|hf
    · exact h.beginLine hs' hV rfl hx hz hw hf
    exact Or.inl (h.crestLine hq hy' hf)
  · refine (card_union_le E Q.E).trans ?_
    rw [hE.size]
    have he : (B.card+U.card+2)*weight k =
        weight k + (B.card+U.card+1)*weight k := by ring
    rw [he]
    exact Nat.add_le_add_left hq.count _
  · exact fun _ hx' => mem_union_right _ (hq.keep hx')
  · intro l hl
    obtain ⟨p,hp,hg⟩ := hq.meet _ hl
    exact ⟨p,mem_union_right _ hp,hg⟩

theorem Core.high (g : Core k w δ y B U P) (h : Params w δ L) (hy : y ≤ 5)
    (hl : 2 < l.1) (hc : CloseOrigin δ l) (hv : v ∈ P.V) : 1/2 < gap l v := by
  have hv' := (g.row.bounds _ hv).1
  rw [g.start] at hv'
  exact h.clearance hl hc (by linarith [(K_time h.pos h.unit).1])
    (h.slab g.row g.slope (g.finish.trans_le hy) (by rw [g.finish];exact g.last) hv)

theorem lowHit (h : Params w δ L) (hs : Shape k P) (ha : ∀ f ∈ P.E, 1 ≤ (wire f).1)
    (ht : B ⊆ P.J) (hb : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ) (hy : 2+δ < P.b.1)
    (hl : |l.1| < δ) (hm : ∃ p ∈ B, gap l p = 0) :
    Tracks P l ∧ gap l P.b < 0 := by
  obtain ⟨p,hp,hg⟩ := hm
  have h₀ : p.1 < P.b.1 := by linarith [(abs_lt.mp (hb _ hp).1).2]
  have hv := hs.sub (ht hp)
  have hw (f) (hf : f ∈ P.E) : l.1 < (wire f).1 :=
    lt_of_lt_of_le (by linarith [(abs_lt.mp hl).2,h.small]) (ha _ hf)
  have h₁ (v) (hv' : v ∈ P.V) (ht' : v.1 < p.1) : 0 < gap l v :=
    hg.symm.trans_lt (hs.gap_low hw hv' hv ht')
  have h₂ (v) (hv' : v ∈ P.V) (ht' : p.1 < v.1) : gap l v < 0 :=
    (hs.gap_low hw hv hv' ht').trans_eq hg
  exact ⟨Tracks.fall (ht hp) hg h₁ h₂ hs,h₂ _ hs.snd h₀⟩

theorem Core.extra (g : Core k w δ y B U P) (h : Crosses δ y l) (hl : l ∈ U) :
    Tracks P l ∧ gap l P.b < 0 := by
  obtain ⟨p,hp,hg⟩ := g.meet _ hl
  have hw (f) (hf : f ∈ P.E) := h.1.trans (g.slope f hf)
  have hv := g.row.sub hp
  refine ⟨Tracks.fall hp hg (fun _ ht h' => hg.symm.trans_lt (g.row.gap_low hw ht hv h'))
    (fun _ ht h' => (g.row.gap_low hw hv ht h').trans_eq hg) g.row,?_⟩
  rw [gap,g.finish]
  exact sub_neg.mpr (h.2.2 _ g.last)

end Kup.UI
end

noncomputable section
namespace Kup.UI
open Finset Filter Topology
open scoped Classical

structure Tour (k : ℕ) (w δ L : ℝ) (B : Finset Pt) (P Q : Row) : Prop where
  h : Params w δ L
  g : Core k w δ (2+2*δ) B ∅ P
  b : InWing k (3-4*δ) (3-2*δ) P.b Q

variable {k : ℕ} {w δ L : ℝ} {p : Pt} {l : Wire}
  {P Q : Row} {B : Finset Pt} {e : Chord}

namespace Tour

theorem down (r : Tour k w δ L B P Q) (hp : p ∈ P.V) : p.2 < p.1 := by
  have h := r.g.row
  have hb := r.b.low
  rcases (h.bounds _ hp).2.lt_or_eq with h'|h'
  · have ht := h.slope_lb (m := 1) (fun x hx => by linarith [r.g.slope _ hx,r.h.small])
      hp h.snd h'
    linarith [(lt_sec h').mp ht]
  rw [h.chain.eq hp h.snd h']
  exact hb

theorem leftSlope (r : Tour k w δ L B P Q) (hl : l ∈ Wires true P) :
    3-δ < l.1 ∧ 0 ≤ gap l Q.a := by
  obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
  exact ⟨r.g.slope _ he,by rw [r.b.first]; exact upperTop r.g.row r.g.curve he⟩

theorem rightSlope (r : Tour k w δ L B P Q) (he : e ∈ Q.E) :
    1 ≤ (wire e).1 ∧ (wire e).1 < 3-δ := by
  rcases r.b.built.toShape.complete he with h|h
  · obtain ⟨_,a,b⟩ := r.b.lines _ h
    exact ⟨by linarith [r.h.small],by linarith [r.h.tiny]⟩
  exact ⟨h.ge,by linarith [r.h.small]⟩

theorem built (r : Tour k w δ L B P Q) : Built true k (cat P Q) := by
  have t : Built true k P := r.g.row.upper r.g.curve
  apply t.append r.b.built r.b.first.symm
  · exact Or.inr fun _ ha _ hb _ _ => Or.inl ((r.rightSlope hb).2.trans (r.g.slope _ ha))
  · exact fun l hl => r.b.built.toShape.right_over (r.leftSlope hl).2
      (fun _ hx => (r.rightSlope hx).2.trans (r.leftSlope hl).1)
  · intro l hl
    obtain ⟨hg,_,ht⟩ := r.b.lines _ hl
    exact r.g.row.left_over hg.ge fun f hf =>
      lt_trans ht (by linarith [r.g.slope f hf,r.h.tiny])

theorem after (r : Tour k w δ L B P Q) (hl : l ∈ Wires true P)
    (hp : p ∈ Q.V) (ht : Q.a.1 < p.1) : 0 < gap l p :=
  (r.leftSlope hl).2.trans_lt (r.b.built.toShape.gap_high
    (fun _ he => (r.rightSlope he).2.trans (r.leftSlope hl).1)
    r.b.built.toShape.fst hp ht)

theorem anchor (r : Tour k w δ L B P Q) : Anchored (cat P Q) := by
  have ha : Anchored P := by
    intro v hv h
    exact ((r.down hv).ne h).elim
  apply Anchored.cat ha r.b.anchor
  · exact fun _ hp ho => ((r.down hp).ne ho).elim
  · intro p hp ho l hl
    have ht := r.b.built.toShape
    have hm : Q.a.1 < p.1 := by
      apply (ht.bounds _ hp).1.lt_of_ne
      intro he
      have he' := ht.chain.eq ht.fst hp he
      rw [← he',r.b.first] at ho
      exact r.b.low.ne ho
    exact (r.after hl hp hm).ne'

theorem defer (r : Tour k w δ L B P Q) : (deferE (cat P Q)).card ≤ weight k := by
  rw [← r.b.size]
  apply card_le_card
  intro f hf
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hf
  exact (mem_union.mp he).resolve_left fun h' => (r.down (r.g.row.edges _ h').1).ne h₁

theorem guide (r : Tour k w δ L B P Q) (hl : l ∈ Wires true (cat P Q)) :
    EastLine w l ∨ (4 < l.1 ∧ gap l (K w) = 0) := by
  rw [Wires.cat_eq] at hl
  rcases mem_union.mp hl with hp|hp
  · obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hp
    exact r.g.guide _ he
  left
  have hd := r.h.tiny
  obtain ⟨h₀,h₁,h₂⟩ := r.b.lines _ hp
  apply r.h.center (p := P.b)
  · rw [r.g.finish]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · obtain ⟨hx,hy⟩ := abs_lt.mp r.g.last
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [h₀,abs_zero]
    positivity

theorem high (r : Tour k w δ L B P Q) (hl : 2 < l.1) (hc : CloseOrigin δ l)
    (hp : p ∈ (cat P Q).V) : 1/2 < gap l p := by
  rcases mem_union.mp hp with hp|hp
  · exact r.g.high r.h (by linarith [r.h.small]) hl hc hp
  have ht := (r.b.built.bounds _ hp).1
  rw [r.b.first,r.g.finish] at ht
  exact r.h.clearance hl hc (by linarith [r.h.tiny]) (by linarith [r.b.hemi _ hp,r.h.tiny])

theorem ascent (r : Tour k w δ L B P Q) (hb : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ) :
    Ascent true k w δ L B ∅ (cat P Q) := by
  have ht := r.b.built.toShape
  have hs (e) (he : e ∈ (cat P Q).E) : 1 ≤ (wire e).1 := by
    rcases mem_union.mp he with h|h
    · linarith [r.g.slope _ h,r.h.small]
    exact (r.rightSlope h).1
  refine ⟨r.built,r.g.start,?_,hs,?_,fun _ h => r.guide h,?_,?_,?_,by simp⟩
  · refine (card_union_le P.E Q.E).trans ((Nat.add_le_add r.g.size r.b.size.le).trans ?_)
    exact le_of_eq (by ring)
  · intro l hl
    rw [Wires.cat_eq] at hl
    rcases mem_union.mp hl with h|h
    · linarith [(r.leftSlope h).1,r.h.upper,r.h.tiny]
    linarith [(r.b.lines _ h).2.1,r.h.upper,r.h.tiny]
  · intro l hl
    rw [Wires.cat_eq] at hl
    rcases mem_union.mp hl with h|h
    · exact (r.after h ht.snd ht.lt).le
    exact r.b.gap_finish (by linarith [r.h.small]) h
  · intro l hl hc
    exact ⟨fun v hv => lt_trans (by norm_num) (r.high hl hc hv),
      r.high hl hc r.built.toShape.snd⟩
  · intro l hl hm
    have hh := ht.lt
    rw [r.b.first,r.g.finish] at hh
    exact lowHit r.h r.built.toShape hs (fun _ h => mem_union_left _ (r.g.keep h)) hb
      (show 2+δ < Q.b.1 by linarith [r.h.tiny]) hl hm

end Tour

end Kup.UI
end

namespace Kup
open Finset UI
open scoped Classical

theorem ascent {k : ℕ} (hk : 0 < k) : AscentSpec k := by
  intro w δ L B hw hu hd hm hl ht hb hh
  have h : Params w δ L := ⟨hw,hu,hd,hm,hl,ht⟩
  obtain ⟨P,g⟩ := makeCore h hk (y := 2+2*δ) (U := ∅) (by linarith)
    (by linarith [h.small]) hb hh (by simp)
  have hp : P.b.2 < P.b.1 := by linarith [(abs_lt.mp g.last).2,g.finish,h.small]
  obtain ⟨Q,b⟩ := arrive hk (a := 3-4*δ) (b := 3-2*δ) (by linarith)
    (by linarith [h.small]) hp
  have r : Tour k w δ L B P Q := ⟨h,g,b⟩
  refine ⟨cat P Q,r.ascent hh,b.finish,?_,r.anchor,r.defer⟩
  intro p hp'
  rcases mem_union.mp hp' with h'|h'
  · exact (r.down h').le
  exact b.hemi p h'

end Kup

noncomputable section
namespace Kup.UI
open Finset Filter Topology
open scoped Classical

variable {δ L : ℝ} {l : Wire}

theorem crossFive (hδ : 0 < δ) (h : δ < 1/10000000) (hl : ExtraLine l) :
    Crosses δ 5 l := by
  have ht : 9/10 ≤ l.1 ∧ l.1 ≤ 3/2 ∧ -(1/5) ≤ l.2 ∧ l.2 ≤ 3/5 := by
    rcases hl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · obtain ⟨a,b⟩ := abs_lt.mp h₁
      obtain ⟨c,d⟩ := abs_lt.mp h₂
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · obtain ⟨a,b⟩ := abs_lt.mp h₂
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · obtain ⟨a,b⟩ := abs_lt.mp h₁
      obtain ⟨c,d⟩ := abs_lt.mp h₂
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rcases ht with ⟨a,b,c,d⟩
  refine ⟨by linarith,?_,?_⟩
  · intro z hz
    have hh := mul_le_mul_of_nonneg_right a (show 0 ≤ 2-2*δ by linarith)
    unfold atX
    linarith [(abs_lt.mp hz).2]
  intro z hz
  unfold atX
  linarith [(abs_lt.mp hz).1]

end Kup.UI
end

namespace Kup
open Finset UI
open scoped Classical

theorem finalAscent {k : ℕ} (hk : 0 < k) : FinalAscentSpec k := by
  intro δ L B U hd hm hl hu hb ht hw
  have h : Params 1 δ L := ⟨by norm_num,le_rfl,hd,hm,hl,hu⟩
  have hc (l) (h' : l ∈ U) := crossFive hd hm (hw l h')
  obtain ⟨P,g⟩ := makeCore h hk (by linarith : 2+δ < 5) le_rfl hb ht hc
  have hs (f) (hf : f ∈ P.E) : 1 ≤ (wire f).1 := by linarith [g.slope f hf]
  refine ⟨P,⟨g.row.upper g.curve,g.start,?_,hs,?_,?_,?_,?_,?_,fun _ h' => g.extra (hc _ h') h'⟩,
    g.finish,?_,fun f hf => by linarith [g.slope f hf]⟩
  · exact g.size.trans (Nat.mul_le_mul_right _ (by omega))
  · intro l h'
    obtain ⟨f,hf,_,rfl⟩ := Wires.mem.mp h'
    linarith [g.slope f hf]
  · intro l h'
    obtain ⟨f,hf,_,rfl⟩ := Wires.mem.mp h'
    exact g.guide _ hf
  · intro l h'
    obtain ⟨f,hf,_,rfl⟩ := Wires.mem.mp h'
    exact upperTop g.row g.curve hf
  · intro l hl' hc'
    have hh {v : Pt} (hv : v ∈ P.V) := g.high h le_rfl hl' hc' hv
    exact ⟨fun _ hv => lt_trans (by norm_num) (hh hv),hh g.row.snd⟩
  · exact fun _ h' h'' => lowHit h g.row hs g.keep ht (by linarith [g.finish]) h' h''
  · simpa only [show 3*((5:ℝ)-2) = 9 by norm_num] using g.last

end Kup
