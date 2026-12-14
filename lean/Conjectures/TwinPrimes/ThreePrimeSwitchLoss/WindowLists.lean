import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerWindows

section PartPackWindowsInput

namespace Tri.Price
open LayerBox

/-- Exact common-scale directions in a pricing box. The level already
includes the local replacement by the safety level, when selected. -/
structure WindowInput (F : Frame) (lo hi : Point) (L W : Point → ℝ) : Prop where
  pos : 0 < F.scale
  size : F.scale ≤ 2^60
  dvd : 168 ∣ F.scale
  k : ∃ v, F.k = Simd.vec v ∧ ∀ i, 3 ∣ v i ∧ 8*v i ≤ F.scale ∧
    (v i : ℝ)/F.scale = 5/8-L (corner lo hi i)
  p : ∃ v, F.p = Simd.vec v ∧ ∀ i, 2 ∣ v i ∧ v i ≤ F.scale ∧
    (v i : ℝ)/F.scale = (corner lo hi i).p
  z : ∃ v, F.z = Simd.vec v ∧ ∀ i, v i ≤ F.scale ∧
    (v i : ℝ)/F.scale = third (corner lo hi i)
  w : ∃ v, F.w = Simd.vec v ∧ ∀ i, v i ≤ F.scale ∧
    (v i : ℝ)/F.scale = W (corner lo hi i)

end Tri.Price

end PartPackWindowsInput

section PartPackWindowsRead

namespace Tri.Price.Win
open Simd LayerBox

/-- A common denominator reconstructs each endpoint from one small word. -/
def Word (N X : ℕ) (x : Values) : Prop :=
  ∃ v, X = vec v ∧ Small v ∧ ∀ i, (v i : ℝ)/N = x i

def BandWord (N : ℕ) (u : ℕ × ℕ) (I : Span) : Prop :=
  Word N u.1 I.a ∧ Word N u.2 I.b

def Reads (N : ℕ) (bs : Bands) (Is : List Span) : Prop :=
  List.Forall₂ (BandWord N) bs Is

structure ScaleOK (N : ℕ) : Prop where
  pos : 0 < N
  size : N ≤ 2^60
  dvd : 168 ∣ N

variable {N X Y : ℕ} {x y : Values}

theorem ScaleOK.real (h : ScaleOK N) : 0 < (N:ℝ) := Nat.cast_pos.mpr h.pos

theorem ScaleOK.small (h : ScaleOK N) {k : ℕ} (hk : k ≤ 16*N) : k < guard width :=
  lt_of_le_of_lt (hk.trans (Nat.mul_le_mul_left 16 h.size)) (by decide)

theorem Word.zero (N : ℕ) : Word N 0 0 := by
  refine ⟨fun _ => 0,?_,fun _ => by change 0 < Simd.guard width; decide,fun i => ?_⟩
  · simpa [fill] using fill_vec 0
  · simp

theorem Word.eq (h : Word N X x) (e : ∀ i, x i = y i) : Word N X y :=
  (funext e : x=y) ▸ h

theorem Word.nonneg (h : Word N X x) (i : Vertex) : 0 ≤ x i := by
  obtain ⟨_,_,_,he⟩ := h
  rw [← he i]
  positivity

theorem Word.scalar (h : ScaleOK N) {v : Vertex → ℕ} (hv : ∀ i, v i ≤ N)
    (he : ∀ i, (v i:ℝ)/N = x i) (c d : ℕ) (hc : c ≤ 16) (hd : 0 < d)
    (hdiv : ∀ i, d ∣ v i) : Word N (c*(vec v / d)) (fun i => (c:ℝ)*x i/d) := by
  refine ⟨fun i => c*(v i/d),?_,?_,?_⟩
  · rw [div_vec hd hdiv,mul_vec]
  · exact fun i => h.small (Nat.mul_le_mul hc ((Nat.div_le_self _ _).trans (hv i)))
  · intro i
    dsimp only
    rw [Nat.cast_mul,Nat.cast_div (hdiv i) (by exact_mod_cast hd.ne'),← he i]
    ring

theorem Word.const (h : ScaleOK N) (c d : ℕ) (hc : c ≤ 16) (hd : 0 < d)
    (hdiv : d ∣ N) : Word N (fill (c*(N/d))) (fun _ => (c:ℝ)/d) := by
  refine ⟨fun _ => c*(N/d),fill_vec _,fun _ => h.small (Nat.mul_le_mul hc (Nat.div_le_self _ _)),?_⟩
  intro i
  rw [Nat.cast_mul,Nat.cast_div hdiv (by exact_mod_cast hd.ne')]
  have hp := h.real
  have hd' : 0 < (d:ℝ) := by positivity
  field_simp

theorem Word.signal (h : ScaleOK N) {v : Vertex → ℕ} (hv : ∀ i, v i ≤ N)
    (he : ∀ i, (v i:ℝ)/N = x i) : Word N (vec v) x :=
  ⟨v,rfl,fun i => h.small ((hv i).trans (by omega)),he⟩

theorem Word.below_iff (hx : Word N X x) (hy : Word N Y y) (h : ScaleOK N) :
    below X Y = true ↔ x ≤ y := by
  obtain ⟨v,hX,hv,hev⟩ := hx
  obtain ⟨w,hY,hw,hew⟩ := hy
  rw [hX,hY,below_vec hv hw]
  change (∀ i, v i ≤ w i) ↔ ∀ i, x i ≤ y i
  apply forall_congr'
  intro i
  rw [← hev,← hew,div_le_div_iff_of_pos_right h.real]
  exact Nat.cast_le.symm

theorem Word.add (hx : Word N X x) (hy : Word N Y y) (h : ScaleOK N)
    (hb : ∀ i, x i+y i ≤ 16) : Word N (X+Y) (fun i => x i+y i) := by
  obtain ⟨v,hX,_,hev⟩ := hx
  obtain ⟨w,hY,_,hew⟩ := hy
  have he (i : Vertex) : ((v i+w i : ℕ):ℝ)/N = x i+y i := by
    rw [Nat.cast_add,add_div,hev,hew]
  rw [hX,hY]
  refine ⟨_,add_vec v w,fun i => h.small ?_,he⟩
  exact_mod_cast (div_le_iff₀ h.real).mp ((he i).le.trans (hb i))

theorem Word.sub (hx : Word N X x) (hy : Word N Y y) (h : ScaleOK N)
    (hle : y ≤ x) : Word N (X-Y) (fun i => x i-y i) := by
  have hsub := (hy.below_iff hx h).mpr hle
  obtain ⟨v,hX,hv,hev⟩ := hx
  obtain ⟨w,hY,hw,hew⟩ := hy
  rw [hX,hY] at hsub ⊢
  have ht := (below_vec hw hv).mp hsub
  refine ⟨_,sub_vec ht,fun i => lt_of_le_of_lt (Nat.sub_le _ _) (hv i),?_⟩
  intro i
  dsimp only
  rw [Nat.cast_sub (ht i),sub_div,hev,hew]

theorem Word.lower (hx : Word N X x) (hy : Word N Y y) :
    Word N (Simd.lower X Y) (x ⊓ y) := by
  obtain ⟨v,hX,hv,hev⟩ := hx
  obtain ⟨w,hY,hw,hew⟩ := hy
  rw [hX,hY]
  refine ⟨_,lower_vec hv hw,fun i => lt_of_le_of_lt (min_le_left _ _) (hv i),?_⟩
  intro i
  change ((min (v i) (w i) : ℕ):ℝ)/N = min (x i) (y i)
  rw [← hev i,← hew i,Nat.cast_min,min_div_div_right (Nat.cast_nonneg _)]

theorem Word.upper (hx : Word N X x) (hy : Word N Y y) :
    Word N (Simd.upper X Y) (x ⊔ y) := by
  obtain ⟨v,hX,hv,hev⟩ := hx
  obtain ⟨w,hY,hw,hew⟩ := hy
  rw [hX,hY]
  refine ⟨_,upper_vec hv hw,fun i => max_lt (hv i) (hw i),?_⟩
  intro i
  change ((max (v i) (w i) : ℕ):ℝ)/N = max (x i) (y i)
  rw [← hev i,← hew i,Nat.cast_max,max_div_div_right (Nat.cast_nonneg _)]

theorem Word.cut (hx : Word N X x) (hy : Word N Y y) :
    Word N (Simd.cut X Y) (fun i => max 0 (x i-y i)) := by
  obtain ⟨v,hX,hv,hev⟩ := hx
  obtain ⟨w,hY,hw,hew⟩ := hy
  rw [hX,hY]
  refine ⟨_,cut_vec hv hw,fun i => lt_of_le_of_lt (Nat.sub_le _ _) (hv i),?_⟩
  intro i
  dsimp only
  rw [← hev i,← hew i]
  rcases le_total (w i) (v i) with ht|ht
  · rw [Nat.cast_sub ht,sub_div,max_eq_right (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)))]
  · rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero,zero_div,max_eq_left (sub_nonpos.mpr
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)))]

end Tri.Price.Win

end PartPackWindowsRead

section PartPackWindowsGaps

namespace Tri.Price.Win
open Simd LayerBox
open scoped Classical

/-- The numeric ordering keys choose a subset of the admissible windows.
Validity of every retained window is independent of their values. -/
def Good (N : ℕ) (low high : Values) (P : Span → Prop) (xs : List Item) : Prop :=
  ∀ x ∈ xs, ∃ I : Span, Word N x.a I.a ∧ Word N x.b I.b ∧
    low ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ high ∧ P I

def Result (N : ℕ) (low high : Values) (P : Span → Prop) (bs : Bands) : Prop :=
  ∃ ws, Chain low high ws ∧ (∀ I ∈ ws, P I) ∧ Reads N bs (liveGaps low high ws)

variable {N A B M H : ℕ} {a b m low high : Values} {P : Span → Prop}
  {xs : List Item} {bs : Bands} {ws : List Span}

theorem good_nil : Good N low high P [] := by
  intro x hx
  simp at hx

private theorem mem_put {x y : Item} (h : x ∈ put y xs) : x=y ∨ x ∈ xs := by
  induction xs with
  | nil => exact Or.inl (List.mem_singleton.mp h)
  | cons z zs ih =>
    rw [put] at h
    split at h
    · exact List.mem_cons.mp h
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inr List.mem_cons_self
    rcases ih h with e|e
    · exact Or.inl e
    exact Or.inr (List.mem_cons_of_mem _ e)

theorem Good.put {y : Item} {I : Span} (h : Good N low high P xs)
    (ha : Word N y.a I.a) (hb : Word N y.b I.b) (hl : low ≤ I.a)
    (hab : I.a ≤ I.b) (hu : I.b ≤ high) (hi : P I) :
    Good N low high P (Win.put y xs) := by
  intro x hx
  rcases mem_put hx with rfl|hx
  · exact ⟨I,ha,hb,hl,hab,hu,hi⟩
  exact h x hx

private theorem retained (hn : ScaleOK N) (h : Good N low high P xs)
    (hbox : low ≤ high) (hm : Word N M m) (key : ℕ) :
    ∃ ws, Chain low high ws ∧ (∀ I ∈ ws, P I) ∧ Reads N (retain key M xs) ws ∧
      (∀ I ∈ ws, m ≤ I.b) := by
  induction xs generalizing m M key with
  | nil =>
    refine ⟨[],⟨hbox,by simp,by simp⟩,by simp,List.Forall₂.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨I,ha,hb,hl,hab,hu,hI⟩ := h x List.mem_cons_self
    have hx : Good N low high P xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [retain]
    split
    · rename_i he
      have hmb := (hm.below_iff hb hn).mp (Bool.and_eq_true_iff.mp he).2
      obtain ⟨ws,⟨_,hh,hpair⟩,hws,hread,hprev⟩ :=
        ih hx (hm.upper ha) (Nat.succ x.right)
      refine ⟨I::ws,⟨hbox,?_,List.pairwise_cons.mpr ⟨?_,hpair⟩⟩,?_,
        List.Forall₂.cons ⟨ha,hb⟩ hread,?_⟩
      · intro J hJ
        rcases List.mem_cons.mp hJ with rfl|hJ
        · exact ⟨hl,hab,hu⟩
        exact hh _ hJ
      · exact fun J hJ => le_sup_right.trans (hprev J hJ)
      · intro J hJ
        rcases List.mem_cons.mp hJ with rfl|hJ
        · exact hI
        exact hws _ hJ
      · intro J hJ
        rcases List.mem_cons.mp hJ with rfl|hJ
        · exact hmb
        exact le_sup_left.trans (hprev J hJ)
    · exact ih hx hm key

private theorem suffix_first (h : Reads N bs ws) (hH : Word N H high) :
    Word N (suffix H bs).1 (cap high ws) := by
  unfold Reads at h
  induction h with
  | nil => exact hH
  | cons hxy _ ih =>
    rw [suffix,cap]
    exact hxy.2.lower ih

private theorem keep_reads (hn : ScaleOK N) (ha : Word N A a) (hb : Word N B b)
    (h : Reads N bs ws) :
    Reads N (keepGap A B bs)
      (if decide (Span.mk a (a ⊔ b)).alive then ⟨a,a ⊔ b⟩::ws else ws) := by
  by_cases hv : b ≤ a
  · have he := (hb.below_iff ha hn).mpr hv
    have hz : ¬ (Span.mk a (a ⊔ b)).alive := fun e => e (sup_le le_rfl hv)
    simpa only [keepGap,he,hz,decide_false,ite_true,Bool.false_eq_true,ite_false] using h
  · have he := Bool.eq_false_iff.mpr (mt (hb.below_iff ha hn).mp hv)
    have hz : (Span.mk a (a ⊔ b)).alive := fun e => hv (le_sup_right.trans e)
    rw [keepGap,he,decide_eq_true hz]
    exact List.Forall₂.cons ⟨ha,ha.upper hb⟩ h

private theorem forward_reads (hn : ScaleOK N) (h : Reads N bs ws)
    (hA : Word N A low) (hH : Word N H high) :
    Reads N (forward A H (suffix H bs).2) (liveGaps low high ws) := by
  unfold Reads at h
  induction h generalizing low A with
  | nil =>
    rw [suffix,liveGaps,gaps,List.filter_cons]
    exact keep_reads hn hA hH List.Forall₂.nil
  | cons hxy hh ih =>
    have hs := hxy.2.lower (suffix_first hh hH)
    rw [suffix,liveGaps,gaps,List.filter_cons]
    exact keep_reads hn hA hxy.1 (ih hs)

theorem collect_ok (hn : ScaleOK N) (h : Good N low high P xs)
    (ha : Word N A low) (hb : Word N B high) (hbox : low ≤ high) :
    Result N low high P (collect A B xs) := by
  obtain ⟨ws,hchain,hp,hread,_⟩ := retained hn h hbox ha 0
  exact ⟨ws,hchain,hp,forward_reads hn hread ha hb⟩

end Tri.Price.Win

end PartPackWindowsGaps

section PartPackWindowsOffer

namespace Tri.Price.Win
open Simd LayerBox

variable {F : Frame} {A B O L H : ℕ} {a b o low high : Values}
  {P : Span → Prop} {xs : List Item}

/-- An accepted window lies in the clamped domain. The two inequalities
refer to the original endpoints before removing the common offset. -/
theorem offer_good (hn : ScaleOK F.scale)
    (hl : Word F.scale L low) (hh : Word F.scale H high) (hbox : low ≤ high)
    (ha : Word F.scale A a) (hb : Word F.scale B b) (ho : Word F.scale O o)
    (hoff : ∀ i, high i+o i ≤ 16)
    (hx : Good F.scale low high P xs)
    (hP : ∀ I : Span, I.a ≤ I.b → (∀ i, ∀ t ∈ Set.Icc (I.a i) (I.b i),
      a i ≤ t+o i ∧ t+o i ≤ b i) → P I) :
    Good F.scale low high P (offer F L H A B O xs) := by
  have hu := ha.upper (hl.add ho hn (fun i => (add_le_add_left (hbox i) _).trans (hoff i)))
  have hv := hb.lower (hh.add ho hn hoff)
  let u : Values := a ⊔ (low+o)
  let v : Values := b ⊓ (high+o)
  have h₁ : a ≤ u := le_sup_left
  have h₂ : low+o ≤ u := le_sup_right
  have h₃ : v ≤ high+o := inf_le_right
  have h₄ : v ≤ b := inf_le_left
  unfold offer
  dsimp only
  split
  · rename_i he
    have huv : u ≤ v := (hu.below_iff hv hn).mp he
    have hou : o ≤ u := le_trans (show o ≤ low+o from fun i => le_add_of_nonneg_left
      (hl.nonneg i)) h₂
    let I : Span := ⟨fun i => u i-o i,fun i => v i-o i⟩
    refine hx.put (I := I) (hu.sub ho hn hou) (hv.sub ho hn (hou.trans huv)) ?_ ?_ ?_ ?_
    · exact fun i => le_sub_iff_add_le.mpr (h₂ i)
    · exact fun i => sub_le_sub_right (huv i) _
    · exact fun i => sub_le_iff_le_add.mpr (h₃ i)
    · refine hP I (fun i => sub_le_sub_right (huv i) _) ?_
      intro i t ht
      exact ⟨(h₁ i).trans (sub_le_iff_le_add.mp ht.1),(le_sub_iff_add_le.mp ht.2).trans (h₄ i)⟩
  · exact hx

theorem offer_marked {lo hi : Point} {f g : Point → ℝ}
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hn : ScaleOK F.scale)
    (hl : Word F.scale L low) (hh : Word F.scale H high) (hbox : low ≤ high)
    (ha : Word F.scale A a) (hb : Word F.scale B b) (ho : Word F.scale O o)
    (hoff : ∀ i, high i+o i ≤ 16)
    (hx : Good F.scale low high P xs)
    (hP : ∀ I, Marked lo hi f g Q I → P I)
    (hQ : ∀ i t, a i ≤ t+o i → t+o i ≤ b i →
      let r := corner lo hi i; Q (f r) r.p (third r) (g r) t) :
    Good F.scale low high P (offer F L H A B O xs) := by
  apply offer_good hn hl hh hbox ha hb ho hoff hx
  intro I h hI
  apply hP
  intro i
  have ht := hI i (I.a i) ⟨le_rfl,h i⟩
  have hu := hI i (I.b i) ⟨h i,le_rfl⟩
  exact ⟨hQ i _ ht.1 ht.2,hQ i _ hu.1 hu.2⟩

end Tri.Price.Win

end PartPackWindowsOffer

section PartPackWindowsValues

namespace Tri.Price.Win

open Simd LayerBox

noncomputable section

structure Site where
  lo : Point
  hi : Point
  f : Point → ℝ
  g : Point → ℝ

def Site.Input (c : Site) (F : Frame) : Prop := WindowInput F c.lo c.hi c.f c.g

def Site.L (c : Site) (i : Vertex) := c.f (corner c.lo c.hi i)
def Site.k (c : Site) (i : Vertex) := 5/8-c.L i
def Site.p (c : Site) (i : Vertex) := (corner c.lo c.hi i).p
def Site.z (c : Site) (i : Vertex) := third (corner c.lo c.hi i)
def Site.w (c : Site) (i : Vertex) := c.g (corner c.lo c.hi i)

def Site.ell (c : Site) (i : Vertex) := (5*c.L i-2)/3
def Site.rho (c : Site) (i : Vertex) := 1-c.L i
def Site.alpha (c : Site) (i : Vertex) := 2*c.L i-1
def Site.beta (c : Site) (i : Vertex) := 2*(1-c.L i)/3

namespace Site.Input

variable {c : Site} {F : Frame} (h : c.Input F)
include h

theorem scale : ScaleOK F.scale :=
  ⟨WindowInput.pos h,WindowInput.size h,WindowInput.dvd h⟩

theorem bounds (i : Vertex) : 1/2 ≤ c.L i ∧ c.L i ≤ 5/8 ∧
    0 ≤ c.p i ∧ c.p i ≤ 1 ∧ 0 ≤ c.z i ∧ c.z i ≤ 1 ∧ 0 ≤ c.w i ∧ c.w i ≤ 1 := by
  have hN := h.scale.real
  have hunit {v : ℕ} {t : ℝ} (hv : v ≤ F.scale) (he : (v:ℝ)/F.scale = t) :
      0 ≤ t ∧ t ≤ 1 := by
    rw [← he]
    exact ⟨by positivity,(div_le_one hN).mpr (Nat.cast_le.mpr hv)⟩
  obtain ⟨k,_,hk⟩ := WindowInput.k h
  obtain ⟨p,_,hp⟩ := WindowInput.p h
  obtain ⟨z,_,hz⟩ := WindowInput.z h
  obtain ⟨w,_,hw⟩ := WindowInput.w h
  obtain ⟨_,h₁,h₂⟩ := hk i
  change (k i:ℝ)/F.scale = 5/8-c.L i at h₂
  have he := (div_le_iff₀ hN).mpr (show (k i:ℝ) ≤ 1/8*F.scale by
    have hh : 8*(k i:ℝ) ≤ F.scale := by exact_mod_cast h₁
    linarith)
  have hp₀ := hunit (hp i).2.1 (hp i).2.2
  have hz₀ := hunit (hz i).1 (hz i).2
  have hw₀ := hunit (hw i).1 (hw i).2
  have hl : 0 ≤ (k i:ℝ)/F.scale := by positivity
  exact ⟨by linarith,by linarith,hp₀.1,hp₀.2,hz₀.1,hz₀.2,hw₀⟩

theorem kword : Word F.scale F.k c.k := by
  obtain ⟨v,he,hv⟩ := WindowInput.k h
  rw [he]
  exact Word.signal h.scale (fun i => by have := (hv i).2.1; omega) (fun i => (hv i).2.2)

theorem pword : Word F.scale F.p c.p := by
  obtain ⟨v,he,hv⟩ := WindowInput.p h
  rw [he]
  exact Word.signal h.scale (fun i => (hv i).2.1) (fun i => (hv i).2.2)

theorem zword : Word F.scale F.z c.z := by
  obtain ⟨v,he,hv⟩ := WindowInput.z h
  rw [he]
  exact Word.signal h.scale (fun i => (hv i).1) (fun i => (hv i).2)

theorem wword : Word F.scale F.w c.w := by
  obtain ⟨v,he,hv⟩ := WindowInput.w h
  rw [he]
  exact Word.signal h.scale (fun i => (hv i).1) (fun i => (hv i).2)

theorem halfword : Word F.scale (Win.half F) (fun i => c.p i/2) := by
  obtain ⟨v,he,hv⟩ := WindowInput.p h
  have hh := Word.scalar h.scale (v := v) (x := c.p) (fun i => (hv i).2.1)
    (fun i => (hv i).2.2) 1 2 (by decide) (by decide) (fun i => (hv i).1)
  change Word F.scale (F.p/2) _
  rw [he]
  simpa using hh

theorem lowword : Word F.scale (twoSevenths F) angleLow := by
  have hh := Word.const h.scale 2 7 (by decide) (by decide) (dvd_trans (by decide) h.scale.dvd)
  change Word F.scale (fill (2*(F.scale/7))) (fun _ => 2/7)
  norm_num at hh
  exact hh

theorem highword : Word F.scale (threeSevenths F) angleHigh := by
  have hh := Word.const h.scale 3 7 (by decide) (by decide) (dvd_trans (by decide) h.scale.dvd)
  change Word F.scale (fill (3*(F.scale/7))) (fun _ => 3/7)
  norm_num at hh
  exact hh

private theorem quarter : Word F.scale (fill (F.scale/4)) (fun _ => 1/4) := by
  simpa using Word.const h.scale 1 4 (by decide) (by decide) (dvd_trans (by decide) h.scale.dvd)

private theorem eighths : Word F.scale (fill (3*(F.scale/8))) (fun _ => 3/8) := by
  simpa using Word.const h.scale 3 8 (by decide) (by decide) (dvd_trans (by decide) h.scale.dvd)

theorem headword : Word F.scale (fill (5*(F.scale/24))) (fun _ => 5/24) := by
  simpa using Word.const h.scale 5 24 (by decide) (by decide) (dvd_trans (by decide) h.scale.dvd)

private theorem kmul (n : ℕ) (hn : n ≤ 16) :
    Word F.scale (n*(F.k/3)) (fun i => (n:ℝ)*c.k i/3) := by
  obtain ⟨v,he,hv⟩ := WindowInput.k h
  rw [he]
  exact Word.scalar h.scale (fun i => by have := (hv i).2.1; omega)
    (fun i => (hv i).2.2) n 3 hn (by decide) (fun i => (hv i).1)

theorem ellword : Word F.scale (Win.ell F) c.ell := by
  have hv := h.eighths.sub (h.kmul 5 (by decide)) h.scale (by
    intro i
    have hi := (h.bounds i).1
    simp only [Site.k]
    norm_num
    linarith)
  exact hv.eq (by intro i; simp only [Site.k,Site.ell]; norm_num; ring)

theorem rhoword : Word F.scale (Win.rho F) c.rho := by
  have hv := h.eighths.add h.kword h.scale (by
    intro i
    have hi := (h.bounds i).1
    simp only [Site.k]
    linarith)
  exact hv.eq (by intro i; simp only [Site.k,Site.rho]; ring)

theorem alphaword : Word F.scale (Win.alpha F) c.alpha := by
  have hk : Word F.scale (2*F.k) (fun i => c.k i+c.k i) := by
    rw [two_mul]
    exact h.kword.add h.kword h.scale (fun i => by
      have hi := (h.bounds i).1
      simp only [Site.k]
      linarith)
  have hv := h.quarter.sub hk h.scale (fun i => by
    have hi := (h.bounds i).1
    simp only [Site.k]
    linarith)
  exact hv.eq (by intro i; simp only [Site.k,Site.alpha]; ring)

theorem betaword : Word F.scale (Win.beta F) c.beta := by
  have hv := h.quarter.add (h.kmul 2 (by decide)) h.scale (by
    intro i
    have hi := (h.bounds i).1
    simp only [Site.k]
    norm_num
    linarith)
  exact hv.eq (by intro i; simp only [Site.k,Site.beta]; norm_num; ring)

end Site.Input

end
end Tri.Price.Win

end PartPackWindowsValues

section PartPackWindowsT

namespace Tri.Price.Win
open Simd LayerBox

noncomputable section

def Site.angle (c : Site) (F : Frame) (I : Span) := TGood c.lo c.hi c.f c.g F.late I

namespace Site.Input

variable {c : Site} {F : Frame} (h : c.Input F) {xs : List Item}
include h

private theorem angleWindow (j : ThinT) (hj : j.late = true → F.late = true)
    {A B O : ℕ} {a b o : Values}
    (ha : Word F.scale A a) (hb : Word F.scale B b) (ho : Word F.scale O o)
    (hoff : ∀ i, o i ≤ 1)
    (hx : Good F.scale angleLow angleHigh (c.angle F) xs)
    (hh : ∀ i t, a i ≤ t+o i → t+o i ≤ b i → j.hit (c.L i) (c.p i) (c.z i) (c.w i) t) :
    Good F.scale angleLow angleHigh (c.angle F)
      (offer F (twoSevenths F) (threeSevenths F) A B O xs) := by
  apply offer_marked (lo := c.lo) (hi := c.hi) (f := c.f) (g := c.g) j.hit
    h.scale h.lowword h.highword (fun _ => by change (2/7:ℝ) ≤ 3/7; norm_num)
    ha hb ho _ hx (fun I hI => ⟨j,hj,hI⟩) hh
  intro i
  change 3/7+o i ≤ 16
  linarith [hoff i]

private theorem angleShift (j : ThinT) (hj : j.late = true → F.late = true)
    {O : ℕ} {o : Values} (ho : Word F.scale O o) (hoff : ∀ i, o i ≤ 1)
    (hx : Good F.scale angleLow angleHigh (c.angle F) xs)
    (hh : ∀ i t, Last (c.L i) (t+o i) → j.hit (c.L i) (c.p i) (c.z i) (c.w i) t) :
    Good F.scale angleLow angleHigh (c.angle F)
      (offer F (twoSevenths F) (threeSevenths F) (Win.ell F) (Win.rho F) O xs) := by
  exact h.angleWindow j hj h.ellword h.rhoword ho hoff hx fun i t ha hb => hh i t ⟨ha,hb⟩

private theorem angleQ (j : ThinT) (hj : j.late = true → F.late = true)
    {Q : ℕ} {q : Values} (hq : Word F.scale Q q) (hsize : ∀ i, q i ≤ 2)
    (hx : Good F.scale angleLow angleHigh (c.angle F) xs)
    (hh : ∀ i t, ShortQ (c.L i) (q i) t → j.hit (c.L i) (c.p i) (c.z i) (c.w i) t) :
    Good F.scale angleLow angleHigh (c.angle F) (sourcePair F Q xs) := by
  have hk := hq.add h.kword h.scale (fun i => by
    simp only [Site.k]
    linarith [hsize i,(h.bounds i).1])
  apply h.angleWindow j hj hq (hk.lower h.ellword) (Word.zero _) (fun _ => zero_le_one) hx
  intro i t ha hb
  change q i ≤ t+0 at ha
  change t+0 ≤ min (q i+c.k i) (c.ell i) at hb
  rw [add_zero] at ha hb
  exact hh i t ⟨ha,hb⟩

theorem tGood : Good F.scale angleLow angleHigh (c.angle F) (tWindows F) := by
  have h₀ := h.angleShift .flat (by intro h; cases h) (Word.zero _) (fun _ => zero_le_one)
    good_nil (by intro i t ht; change Last _ _; simpa only [Pi.zero_apply,add_zero] using ht)
  have h₁ := h.angleShift .shift (by intro h; cases h) h.zword (fun i => (h.bounds i).2.2.2.2.2.1)
    h₀ (fun _ _ ht => ht)
  have h₂ := h.angleQ .pair (by intro h; cases h) h.pword
    (fun i => by linarith [(h.bounds i).2.2.2.1]) h₁ (fun _ _ ht => ht)
  have hpz (i : Vertex) : c.p i+c.z i ≤ 2 := by
    obtain ⟨_,_,_,hp,_,hz,_⟩ := h.bounds i
    linarith
  have h₃ := h.angleQ .triple (by intro h; cases h)
    (h.pword.add h.zword h.scale (fun i => by linarith [hpz i])) hpz
    h₂ (fun _ _ ht => ht)
  unfold tWindows
  dsimp only
  split
  · rename_i he
    have h₄ := h.angleShift .fourth (fun _ => he) h.wword
      (fun i => (h.bounds i).2.2.2.2.2.2.2) h₃ (fun _ _ ht => ht)
    have hpw (i : Vertex) : c.p i+c.w i ≤ 2 := by
      obtain ⟨_,_,_,hp,_,_,_,hw⟩ := h.bounds i
      linarith
    exact h.angleQ .pairFourth (fun _ => he)
      (h.pword.add h.wword h.scale (fun i => by linarith [hpw i])) hpw
      h₄ (fun _ _ ht => ht)
  · exact h₃

theorem tBands_ok : Result F.scale angleLow angleHigh (c.angle F) (tBands F) :=
  collect_ok h.scale h.tGood h.lowword h.highword
    (fun _ => by change (2/7:ℝ) ≤ 3/7; norm_num)

end Site.Input
end

end Tri.Price.Win

end PartPackWindowsT

section PartPackWindowsD

namespace Tri.Price.Win
open Simd LayerBox

noncomputable section

def Site.strip (c : Site) (F : Frame) (I : Span) := DGood c.lo c.hi c.f c.g F.late I
def Site.top (c : Site) (j : DBound) (i : Vertex) :=
  max 0 (j.raw (c.L i) (c.p i) (c.z i))

namespace Site.Input

variable {c : Site} {F : Frame} (h : c.Input F) {xs : List Item} {d : DBound}
include h

theorem top_bound (d : DBound) (i : Vertex) : c.top d i ≤ 1 := by
  obtain ⟨_,hl,hp,hp',hz,_,_,_⟩ := h.bounds i
  refine max_le zero_le_one ?_
  cases d <;> simp only [DBound.raw] <;> linarith

theorem height_ok : ∃ d : DBound, Word F.scale (height F) (c.top d) := by
  have ho : Word F.scale (cut (Win.half F) F.z) (c.top .order) :=
    h.halfword.cut h.zword
  have ht : Word F.scale (cut (fill (5*(F.scale/24))) (Win.half F)) (c.top .head) :=
    h.headword.cut h.halfword
  have hm : Word F.scale (cut (Win.alpha F) (Win.half F)) (c.top .middle) :=
    h.alphaword.cut h.halfword
  unfold height pick
  dsimp only
  split
  · split
    · exact ⟨.order,ho⟩
    · exact ⟨.middle,hm⟩
  · split
    · exact ⟨.head,ht⟩
    · exact ⟨.middle,hm⟩

private theorem dPair {A B M : ℕ} {a b m : Values}
    (hd : Word F.scale (height F) (c.top d))
    (ha : Word F.scale A a) (hb : Word F.scale B b) (hm : Word F.scale M m)
    (hs : ∀ i, a i ≤ 3 ∧ b i ≤ 3 ∧ m i ≤ 3)
    (j k : DMark) (hj : j.late = true → F.late = true)
    (hk : k.late = true → F.late = true)
    (hplus : ∀ i t, a i ≤ t+m i → t+m i ≤ b i → j.hit (c.L i) (c.p i) (c.z i) (c.w i) t)
    (hminus : ∀ i t, a i ≤ m i-t → m i-t ≤ b i → k.hit (c.L i) (c.p i) (c.z i) (c.w i) t)
    (hx : Good F.scale 0 (c.top d) (c.strip F) xs) :
    Good F.scale 0 (c.top d) (c.strip F) (reflectPair F (height F) A B M xs) := by
  have hlo : (0 : Values) ≤ c.top d := hd.nonneg
  have h₁ := offer_marked (lo := c.lo) (hi := c.hi) (f := c.f) (g := c.g) j.hit
    h.scale (Word.zero _) hd hlo ha hb hm
    (fun i => by linarith [h.top_bound d i,(hs i).2.2]) hx
    (fun I hI => ⟨j,hj,hI⟩) hplus
  have hma := hm.add ha h.scale (fun i => by linarith [(hs i).1,(hs i).2.2])
  have hmb := hm.add hb h.scale (fun i => by linarith [(hs i).2.1,(hs i).2.2])
  have hab := ha.add hb h.scale (fun i => by linarith [(hs i).1,(hs i).2.1])
  apply offer_marked (lo := c.lo) (hi := c.hi) (f := c.f) (g := c.g) k.hit
    h.scale (Word.zero _) hd hlo hma hmb hab
    (fun i => by linarith [h.top_bound d i,(hs i).1,(hs i).2.1]) h₁
    (fun I hI => ⟨k,hk,hI⟩)
  intro i t h₁ h₂
  exact hminus i t (by linarith) (by linarith)

private theorem dEarly (hd : Word F.scale (height F) (c.top d)) :
    Good F.scale 0 (c.top d) (c.strip F)
      (reflectPair F (height F) (Win.alpha F) (Win.beta F) (Win.half F+F.z) []) := by
  have hs (i : Vertex) : c.alpha i ≤ 3 ∧ c.beta i ≤ 3 ∧ c.p i/2+c.z i ≤ 3 := by
    obtain ⟨hl,hl',_,hp,_,hz,_⟩ := h.bounds i
    simp only [Site.alpha,Site.beta]
    exact ⟨by linarith,by linarith,by linarith⟩
  apply h.dPair hd h.alphaword h.betaword
    (h.halfword.add h.zword h.scale (fun i => by linarith [(hs i).2.2]))
    hs .xz .yz (by intro he; cases he) (by intro he; cases he) _ _ good_nil
  · intro i t ha hb
    change LayerR _ (c.p i/2+t+c.z i)
    exact ⟨by unfold Site.alpha at ha; linarith,by unfold Site.beta at hb; linarith⟩
  · intro i t ha hb
    change LayerR _ (c.p i/2-t+c.z i)
    exact ⟨by unfold Site.alpha at ha; linarith,by unfold Site.beta at hb; linarith⟩

theorem dGood (hd : Word F.scale (height F) (c.top d)) :
    Good F.scale 0 (c.top d) (c.strip F) (dWindows F) := by
  have he := h.dEarly hd
  unfold dWindows
  dsimp only
  split
  · rename_i hlate
    have hpz := h.pword.add h.zword h.scale (fun i => by
      obtain ⟨_,_,_,hp,_,hz,_⟩ := h.bounds i
      linarith)
    have hpzw := hpz.add h.wword h.scale (fun i => by
      obtain ⟨_,_,_,hp,_,hz,_,hw⟩ := h.bounds i
      linarith)
    let a : Values := fun i => max (c.alpha i) (max 0 (c.p i+c.z i+c.w i-2/7))
    have ha : Word F.scale
        (upper (Win.alpha F) (cut (F.p+F.z+F.w) (twoSevenths F))) a :=
      h.alphaword.upper (hpzw.cut h.lowword)
    have hsz (i : Vertex) : a i ≤ 3 ∧ c.beta i ≤ 3 ∧ c.p i/2+c.w i ≤ 3 ∧
        c.p i/2+c.w i+c.z i ≤ 3 := by
      obtain ⟨hl,hl',_,hp,_,hz,_,hw⟩ := h.bounds i
      simp only [a,Site.alpha,Site.beta,max_le_iff]
      exact ⟨⟨by linarith,by norm_num,by linarith⟩,by linarith,by linarith,by linarith⟩
    have hm := h.halfword.add h.wword h.scale (fun i => by linarith [(hsz i).2.2.1])
    have hm' := hm.add h.zword h.scale (fun i => by linarith [(hsz i).2.2.2])
    have ht (i : Vertex) : max (2*c.L i-1) (c.p i+c.z i+c.w i-2/7) ≤ a i :=
      max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    have he' := h.dPair hd ha h.betaword hm
      (fun i => ⟨(hsz i).1,(hsz i).2.1,(hsz i).2.2.1⟩)
      .xw .yw (fun _ => hlate) (fun _ => hlate)
      (fun i t hl hr => by
        change FourthR (c.L i) (c.p i+c.z i+c.w i) (c.p i/2+t+c.w i)
        exact ⟨(ht i).trans (by linarith),by unfold Site.beta at hr; linarith⟩)
      (fun i t hl hr => by
        change FourthR (c.L i) (c.p i+c.z i+c.w i) (c.p i/2-t+c.w i)
        exact ⟨(ht i).trans (by linarith),by unfold Site.beta at hr; linarith⟩) he
    apply h.dPair hd ha h.betaword hm'
      (fun i => ⟨(hsz i).1,(hsz i).2.1,(hsz i).2.2.2⟩)
      .xzw .yzw (fun _ => hlate) (fun _ => hlate) _ _ he'
    · intro i t hl hr
      change FourthR (c.L i) (c.p i+c.z i+c.w i) (c.p i/2+t+c.z i+c.w i)
      exact ⟨(ht i).trans (by linarith),by unfold Site.beta at hr; linarith⟩
    · intro i t hl hr
      change FourthR (c.L i) (c.p i+c.z i+c.w i) (c.p i/2-t+c.z i+c.w i)
      exact ⟨(ht i).trans (by linarith),by unfold Site.beta at hr; linarith⟩
  · exact he

theorem dBands_ok :
    ∃ d, Word F.scale (dBands F).1 (c.top d) ∧
      Result F.scale 0 (c.top d) (c.strip F) (dBands F).2 := by
  obtain ⟨d,hd⟩ := h.height_ok
  exact ⟨d,hd,collect_ok h.scale (h.dGood hd) (Word.zero _) hd hd.nonneg⟩

end Site.Input
end

end Tri.Price.Win

end PartPackWindowsD
