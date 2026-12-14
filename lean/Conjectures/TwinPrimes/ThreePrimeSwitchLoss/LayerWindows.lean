import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerGeometry

section PartSieveLayerInterp

namespace Tri.LayerBox

noncomputable section

def remaining (r : Point) : ℝ := level r-r.p-third r

/-- The last coordinate is the local interpolation parameter of the strip. -/
def highStrip (r : Point) : ℝ := remaining r/4+r.v*(third r-remaining r/4)

def lowStrip (r : Point) : ℝ := remaining r/5+r.v*(third r-remaining r/5)

def fullStrip (r : Point) : ℝ := remaining r/5+r.v*remaining r/20

theorem highStrip_affine : MultiAffine highStrip := by
  apply MultiAffine.of_axes <;> intros <;> simp only [highStrip,remaining,third,level,edge] <;> ring

theorem lowStrip_affine : MultiAffine lowStrip := by
  apply MultiAffine.of_axes <;> intros <;> simp only [lowStrip,remaining,third,level,edge] <;> ring

theorem fullStrip_affine : MultiAffine fullStrip := by
  apply MultiAffine.of_axes <;> intros <;> simp only [fullStrip,remaining,third,level,edge] <;> ring

private theorem segment_mem {a b t : ℝ} (h : a ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a+t*(b-a) ∈ Set.Icc a b :=
  ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h)),
    by linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)]⟩

theorem highStrip_mem {r : Point} (hp : r.p ≤ level r) (hu : 1/5 ≤ r.u)
    (hv : r.v ∈ Set.Icc (0:ℝ) 1) :
    highStrip r ∈ Set.Icc (remaining r/4) (third r) := by
  apply segment_mem _ hv
  unfold remaining third
  linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp)]

theorem lowStrip_mem {r : Point} (hp : r.p ≤ level r) (hu : r.u ∈ Set.Icc (1/6:ℝ) (1/5))
    (hv : r.v ∈ Set.Icc (0:ℝ) 1) :
    lowStrip r ∈ Set.Icc (remaining r/5) (min (third r) (remaining r/4)) := by
  have h₁ : remaining r/5 ≤ third r := by
    unfold remaining third
    linarith [mul_le_mul_of_nonneg_right hu.1 (sub_nonneg.mpr hp)]
  have h₂ : third r ≤ remaining r/4 := by
    unfold remaining third
    linarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hp)]
  rw [min_eq_left h₂]
  exact segment_mem h₁ hv

theorem fullStrip_mem {r : Point} (hp : r.p ≤ level r) (hu : r.u ∈ Set.Icc (1/5:ℝ) 1)
    (hv : r.v ∈ Set.Icc (0:ℝ) 1) :
    fullStrip r ∈ Set.Icc (remaining r/5) (min (third r) (remaining r/4)) := by
  have h₁ : 0 ≤ remaining r := by
    unfold remaining third
    linarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hp)]
  have h₂ : remaining r/4 ≤ third r := by
    unfold remaining third
    linarith [mul_le_mul_of_nonneg_right hu.1 (sub_nonneg.mpr hp)]
  rw [min_eq_right h₂,show fullStrip r = remaining r/5+r.v*(remaining r/4-remaining r/5)
    by unfold fullStrip; ring]
  exact segment_mem (by linarith) hv

/-- A marked window is stable under the same convex combination applied
to the level, p, z, w and the moving endpoint. -/
def Stable (P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ {s : Point}, UnitPoint s → ∀ L p z w x : Vertex → ℝ,
    (∀ i, P (L i) (p i) (z i) (w i) (x i)) →
      P (interp L s) (interp p s) (interp z s) (interp w s) (interp x s)

variable {s lo hi : Point} {L p z w x y : Vertex → ℝ}

theorem MultiAffine.le_interp {f : Point → ℝ} (hf : MultiAffine f)
    (hs : UnitPoint s) (h : ∀ i, f (corner lo hi i) ≤ x i) :
    f (coord lo hi s) ≤ interp x s := by
  rw [hf]
  exact interp_mono hs h

theorem MultiAffine.interp_le {f : Point → ℝ} (hf : MultiAffine f)
    (hs : UnitPoint s) (h : ∀ i, x i ≤ f (corner lo hi i)) :
    interp x s ≤ f (coord lo hi s) := by
  rw [hf]
  exact interp_mono hs h

private theorem between {a b d : ℝ} (ha : a ≤ d) (hb : d ≤ b) :
    ∃ r, UnitPoint r ∧ interp (fun i => if i.1 then b else a) r = d := by
  obtain ⟨r,hr,he⟩ := Inside.exists_coord
    (lo := ⟨a,0,0,0⟩) (hi := ⟨b,0,0,0⟩) (r := ⟨d,0,0,0⟩)
    ⟨⟨ha,hb⟩,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  have hd : edge r.k a b = d := congrArg Point.k he
  refine ⟨⟨r.k,0,0,0⟩,⟨hr.1,⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩,
    ⟨le_rfl,zero_le_one⟩⟩,?_⟩
  simpa [interp,Fintype.sum_prod_type,Fintype.sum_bool,basis,bit,edge] using hd

theorem Stable.interval {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : Stable P)
    {l q u v a b d : ℝ} (ha : P l q u v a) (hb : P l q u v b)
    (hd : d ∈ Set.Icc a b) : P l q u v d := by
  obtain ⟨r,hr,he⟩ := between hd.1 hd.2
  have hu := h hr (fun _ => l) (fun _ => q) (fun _ => u) (fun _ => v)
    (fun i => if i.1 then b else a) (fun _ => by split <;> assumption)
  simpa only [interp_const,he] using hu

/-- If both ends carry the same mark on every corner, the whole
interpolated interval has this mark at each interior point. The level
function can be the requested level or the safety level p+3z. -/
theorem Stable.window {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : Stable P)
    {f g : Point → ℝ} (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hx : ∀ i, let r := corner lo hi i; P (f r) r.p (third r) (g r) (x i))
    (hy : ∀ i, let r := corner lo hi i; P (f r) r.p (third r) (g r) (y i))
    {d : ℝ} (hd : d ∈ Set.Icc (interp x s) (interp y s)) :
    let r := coord lo hi s; P (f r) r.p (third r) (g r) d := by
  dsimp only
  rw [hf,p_affine,third_affine,hg]
  exact h.interval (h hs _ _ _ _ _ hx) (h hs _ _ _ _ _ hy) hd

theorem layerR_interp (hs : UnitPoint s) (h : ∀ i, LayerR (L i) (x i)) :
    LayerR (interp L s) (interp x s) := by
  constructor
  · simpa only [interp_sub,interp_mul,interp_const] using
      interp_mono hs (f := fun i => 2*L i-1) (g := x) (fun i => (h i).1)
  · simpa only [interp_div,interp_sub,interp_mul,interp_const] using
      interp_mono hs (f := x) (g := fun i => 2*(1-L i)/3) (fun i => (h i).2)

theorem fourthR_interp (hs : UnitPoint s) (h : ∀ i, FourthR (L i) (p i) (x i)) :
    FourthR (interp L s) (interp p s) (interp x s) := by
  have hr := layerR_interp (L := L) (x := x) hs
    (fun i => ⟨(max_le_iff.mp (h i).1).1,(h i).2⟩)
  refine ⟨max_le hr.1 ?_,hr.2⟩
  simpa only [interp_sub,interp_const] using
    interp_mono hs (f := fun i => p i-2/7) (g := x) (fun i => (max_le_iff.mp (h i).1).2)

theorem layerQ_interp (hs : UnitPoint s) (h : ∀ i, LayerQ (L i) (p i) (x i)) :
    LayerQ (interp L s) (interp p s) (interp x s) := by
  refine ⟨interp_mono hs (fun i => (h i).1),le_min ?_ ?_⟩
  · simpa only [interp_sub,interp_add,interp_const] using
      interp_mono hs (f := x) (g := fun i => p i+(5/8-L i))
        (fun i => (le_min_iff.mp (h i).2).1)
  · simpa only [interp_div,interp_sub,interp_add,interp_const] using
      interp_mono hs (f := x) (g := fun i => (p i+1-L i)/2)
        (fun i => (le_min_iff.mp (h i).2).2)

def Last (l t : ℝ) : Prop := (5*l-2)/3 ≤ t ∧ t ≤ 1-l

def LastShort (l p t : ℝ) : Prop := (5*l-2)/3 ≤ t ∧ t ≤ min (1-l) (1/2-p/4)

theorem last_interp (hs : UnitPoint s) (h : ∀ i, Last (L i) (x i)) :
    Last (interp L s) (interp x s) := by
  constructor
  · simpa only [interp_div,interp_sub,interp_mul,interp_const] using
      interp_mono hs (f := fun i => (5*L i-2)/3) (g := x) (fun i => (h i).1)
  · simpa only [interp_sub,interp_const] using
      interp_mono hs (f := x) (g := fun i => 1-L i) (fun i => (h i).2)

theorem lastShort_interp (hs : UnitPoint s) (h : ∀ i, LastShort (L i) (p i) (x i)) :
    LastShort (interp L s) (interp p s) (interp x s) := by
  have ht := last_interp (L := L) (x := x) hs
    (fun i => ⟨(h i).1,(le_min_iff.mp (h i).2).1⟩)
  refine ⟨ht.1,le_min ht.2 ?_⟩
  simpa only [interp_sub,interp_div,interp_const] using
    interp_mono hs (f := x) (g := fun i => 1/2-p i/4) (fun i => (le_min_iff.mp (h i).2).2)

end
end Tri.LayerBox

end PartSieveLayerInterp

section PartSieveLayerMarks

namespace Tri.LayerBox

noncomputable section

/-- Six d-windows in order. Each of the last four uses the fourth factor. -/
inductive DMark where
  | xz | yz | xw | yw | xzw | yzw
  deriving DecidableEq

def DMark.late : DMark → Bool
  | .xz | .yz => false
  | _ => true

def DMark.amount (i : DMark) (p z w d : ℝ) : ℝ :=
  match i with
  | .xz => p/2+d+z
  | .yz => p/2-d+z
  | .xw => p/2+d+w
  | .yw => p/2-d+w
  | .xzw => p/2+d+z+w
  | .yzw => p/2-d+z+w

def DMark.hit (i : DMark) (L p z w d : ℝ) : Prop :=
  if i.late then FourthR L (p+z+w) (i.amount p z w d)
  else LayerR L (i.amount p z w d)

private theorem DMark.amount_interp (i : DMark) (s : Point) (p z w d : Vertex → ℝ) :
    i.amount (interp p s) (interp z s) (interp w s) (interp d s) =
      interp (fun j => i.amount (p j) (z j) (w j) (d j)) s := by
  cases i <;> simp only [amount,interp_add,interp_sub,interp_div]

theorem DMark.stable (i : DMark) : Stable i.hit := by
  intro s hs L p z w d hh
  unfold hit at *
  rw [i.amount_interp]
  cases hi : i.late
  · simp only [hi,Bool.false_eq_true,ite_false] at hh ⊢
    exact layerR_interp hs hh
  · simp only [hi,ite_true] at hh ⊢
    rw [← interp_add,← interp_add]
    exact fourthR_interp hs hh

theorem DMark.gives (i : DMark) {L x y z w d : ℝ} (hd : d=x-(x+y)/2)
    (h : i.hit L (x+y) z w d) :
    if i.late then FourthX L x y z w else LayerX L x y z := by
  have hx : (x+y)/2+d = x := by linarith
  have hy : (x+y)/2-d = y := by linarith
  cases i <;> simp only [hit,late,amount,hx,hy,ite_true,Bool.false_eq_true,ite_false] at h ⊢
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- Eight t-windows in order. The sixth combines two overlapping tests. -/
inductive TMark where
  | flat | shift | pair | triple | large | both | fourth | pairFourth
  deriving DecidableEq

def TMark.late : TMark → Bool
  | .fourth | .pairFourth => true
  | _ => false

def TMark.hit (i : TMark) (L p z w t : ℝ) : Prop :=
  match i with
  | .flat => LastShort L p t
  | .shift => LastShort L p (t+z)
  | .pair => LayerQ L p t
  | .triple => LayerQ L (p+z) t
  | .large => p ≤ t ∧ Last L t
  | .both => p ≤ 2/5 ∧ Last L t
  | .fourth => LastShort L p (t+w)
  | .pairFourth => LayerQ L (p+w) t

theorem TMark.stable (i : TMark) : Stable i.hit := by
  intro s hs L p z w t h
  cases i <;> simp only [hit] at h ⊢
  · exact lastShort_interp hs h
  · rw [← interp_add]
    exact lastShort_interp hs h
  · exact layerQ_interp hs h
  · rw [← interp_add]
    exact layerQ_interp hs h
  · exact ⟨interp_mono hs (fun j => (h j).1),last_interp hs (fun j => (h j).2)⟩
  · refine ⟨?_,last_interp hs (fun j => (h j).2)⟩
    simpa only [interp_const] using
      interp_mono hs (f := p) (g := fun _ => 2/5) (fun j => (h j).1)
  · rw [← interp_add]
    exact lastShort_interp hs h
  · rw [← interp_add]
    exact layerQ_interp hs h

theorem TMark.gives (i : TMark) {L p z w t : ℝ} (h : i.hit L p z w t) :
    if i.late then FourthT L p z w t else LayerT L p z t := by
  cases i <;> simp only [hit,late,ite_true,Bool.false_eq_true,ite_false] at h ⊢
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl ⟨max_le h.1 h.2.1,h.2.2⟩)
  · rcases le_total p t with hp|hp
    · exact Or.inr (Or.inl ⟨max_le hp h.2.1,h.2.2⟩)
    exact Or.inl ⟨h.2.1,le_min h.2.2 (by linarith [h.1])⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

/-- Any one of the three upper limits on d may be chosen throughout
the box, including the limit minimizing its weighted vertex mean. -/
inductive DBound where
  | order | head | middle
  deriving DecidableEq

def DBound.raw (i : DBound) (L p z : ℝ) : ℝ :=
  match i with
  | .order => p/2-z
  | .head => 5/24-p/2
  | .middle => 2*L-1-p/2

theorem DBound.raw_affine (i : DBound) {f : Point → ℝ} (hf : MultiAffine f) :
    MultiAffine (fun r => i.raw (f r) r.p (third r)) := by
  intro lo hi s
  cases i <;> simp only [raw,interp_sub,interp_div,interp_mul,interp_const,
    hf lo hi s,p_affine lo hi s,third_affine lo hi s]

theorem DBound.raw_upper (i : DBound) {L x y z : ℝ}
    (hL : L ≤ 5/8) (hx : x ≤ 5/24) (hyz : z ≤ y) (h : ¬ LayerX L x y z) :
    x-(x+y)/2 ≤ i.raw L (x+y) z := by
  have hh : x < 2*L-1 := by
    by_contra! he
    exact h (Or.inl ⟨he,by linarith only [hL,hx]⟩)
  cases i <;> simp only [raw] <;> linarith

theorem DBound.upper (i : DBound) {f : Point → ℝ} (hf : MultiAffine f) {lo hi s : Point}
    (hs : UnitPoint s) {x y : ℝ} (hp : x+y = (coord lo hi s).p)
    (hL : f (coord lo hi s) ≤ 5/8) (hx : x ≤ 5/24) (hyz : third (coord lo hi s) ≤ y)
    (h : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s))) :
    x-(x+y)/2 ≤ interp (fun j => let r := corner lo hi j; max 0 (i.raw (f r) r.p (third r))) s := by
  refine (i.raw_upper hL hx hyz h).trans ?_
  rw [hp]
  exact (i.raw_affine hf).le_interp hs (fun _ => le_max_right _ _)

end
end Tri.LayerBox

end PartSieveLayerMarks

section PartSieveLayerGaps

namespace Tri.LayerBox

noncomputable section
open scoped Classical

abbrev Values := Vertex → ℝ

/-- Prescribed left and right endpoint values at the sixteen vertices. -/
structure Span where
  a : Values
  b : Values

def Span.Contains (I : Span) (s : Point) (x : ℝ) : Prop :=
  x ∈ Set.Icc (interp I.a s) (interp I.b s)

def Span.alive (I : Span) : Prop := ¬ I.b ≤ I.a

/-- Suffix minimum of the right endpoints, computed separately at each vertex. -/
def cap (high : Values) : List Span → Values
  | [] => high
  | I::ws => I.b ⊓ cap high ws

/-- The forward pass starts each gap at the current suffix minimum and
raises the left endpoint of the next forbidden interval if necessary. -/
def gaps (low high : Values) : List Span → List Span
  | [] => [⟨low,low ⊔ high⟩]
  | I::ws => ⟨low,low ⊔ I.a⟩ :: gaps (cap high (I::ws)) high ws

def liveGaps (low high : Values) (ws : List Span) : List Span :=
  (gaps low high ws).filter (fun I => decide I.alive)

theorem cap_le_high (high : Values) (ws : List Span) : cap high ws ≤ high := by
  induction ws with
  | nil => exact le_rfl
  | cons I ws ih => exact inf_le_right.trans ih

theorem le_cap {a high : Values} {ws : List Span} (ha : a ≤ high)
    (h : ∀ I ∈ ws, a ≤ I.b) : a ≤ cap high ws := by
  induction ws with
  | nil => exact ha
  | cons I ws ih =>
    exact le_inf (h I List.mem_cons_self) (ih fun J hJ => h J (List.mem_cons_of_mem _ hJ))

theorem cap_le {high : Values} {ws : List Span} {I : Span} (h : I ∈ ws) :
    cap high ws ≤ I.b := by
  induction ws with
  | nil => simp at h
  | cons J ws ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

variable {low high : Values} {ws : List Span} {s : Point} {x : ℝ}

/-- Every point outside the discarded windows belongs to a live gap.
Coverage holds for any order of the retained windows. -/
theorem gaps_cover (hs : UnitPoint s) (hactive : ¬ high ≤ low)
    (hx : x ∈ Set.Icc (interp low s) (interp high s))
    (hout : ∀ I ∈ ws, ¬ I.Contains s x) :
    ∃ J ∈ liveGaps low high ws, J.Contains s x := by
  suffices ∃ J ∈ gaps low high ws, J.alive ∧ J.Contains s x by
    obtain ⟨J,hJ,ha,hc⟩ := this
    exact ⟨J,List.mem_filter.mpr ⟨hJ,decide_eq_true ha⟩,hc⟩
  induction ws generalizing low with
  | nil =>
    refine ⟨⟨low,low ⊔ high⟩,List.mem_cons_self,?_,hx.1,?_⟩
    · exact fun h => hactive (le_sup_right.trans h)
    exact hx.2.trans (interp_mono hs (fun _ => le_sup_right))
  | cons I ws ih =>
    rcases lt_or_ge x (interp I.a s) with ha|ha
    · have hu : x < interp (low ⊔ I.a) s := ha.trans_le (interp_mono hs (fun _ => le_sup_right))
      refine ⟨⟨low,low ⊔ I.a⟩,List.mem_cons_self,?_,hx.1,hu.le⟩
      exact fun h => hu.not_ge ((interp_mono hs h).trans hx.1)
    have hb : interp I.b s < x := lt_of_not_ge fun h =>
      hout I List.mem_cons_self ⟨ha,h⟩
    have hc : interp (cap high (I::ws)) s < x :=
      (interp_mono hs (fun _ => inf_le_left)).trans_lt hb
    have hn : ¬ high ≤ cap high (I::ws) := fun h =>
      hc.not_ge (hx.2.trans (interp_mono hs h))
    obtain ⟨J,hJ,hrest⟩ := ih hn ⟨hc.le,hx.2⟩ fun K hK =>
      hout K (List.mem_cons_of_mem _ hK)
    exact ⟨J,List.mem_cons_of_mem _ hJ,hrest⟩

/-- The order check on the retained windows compares each earlier
left endpoint to each later right endpoint at every vertex. -/
def Chain (low high : Values) (ws : List Span) : Prop :=
  low ≤ high ∧
  (∀ I ∈ ws, low ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ high) ∧
  ws.Pairwise (fun I J => I.a ≤ J.b)

private theorem gaps_order_aux (hfloor : low ≤ cap high ws)
    (hbound : ∀ I ∈ ws, I.a ≤ I.b ∧ I.b ≤ high)
    (horder : ws.Pairwise (fun I J => I.a ≤ J.b)) :
    (∀ J ∈ gaps low high ws, low ≤ J.a ∧ J.a ≤ J.b ∧ J.b ≤ high) ∧
    (gaps low high ws).Pairwise (fun I J => I.b ≤ J.a) := by
  induction ws generalizing low with
  | nil =>
    refine ⟨?_,by simp [gaps]⟩
    intro J hJ
    have he : J = ⟨low,low ⊔ high⟩ := List.mem_singleton.mp hJ
    rw [he]
    exact ⟨le_rfl,le_sup_left,sup_le hfloor le_rfl⟩
  | cons I ws ih =>
    obtain ⟨hI,hrest⟩ := List.pairwise_cons.mp horder
    obtain ⟨hab,hb⟩ := hbound I List.mem_cons_self
    have hra : I.a ≤ cap high (I::ws) := le_inf hab (le_cap (hab.trans hb) hI)
    have htop : low ⊔ I.a ≤ cap high (I::ws) := sup_le hfloor hra
    obtain ⟨hbounds,hpair⟩ := ih (low := cap high (I::ws)) inf_le_right
      (fun J hJ => hbound J (List.mem_cons_of_mem _ hJ)) hrest
    rw [gaps,List.pairwise_cons]
    refine ⟨?_,?_,hpair⟩
    · intro J hJ
      rcases List.mem_cons.mp hJ with rfl|hJ
      · exact ⟨le_rfl,le_sup_left,htop.trans (cap_le_high _ _)⟩
      · exact ⟨hfloor.trans (hbounds J hJ).1,(hbounds J hJ).2⟩
    · exact fun J hJ => htop.trans (hbounds J hJ).1

theorem Chain.bounds (h : Chain low high ws) :
    (∀ J ∈ liveGaps low high ws, low ≤ J.a ∧ J.a ≤ J.b ∧ J.b ≤ high) ∧
    (liveGaps low high ws).Pairwise (fun I J => I.b ≤ J.a) := by
  obtain ⟨hh,hb,hpair⟩ := h
  have hv := le_cap (ws := ws) hh (fun I hI => (hb I hI).1.trans (hb I hI).2.1)
  obtain ⟨hbounds,horder⟩ := gaps_order_aux hv (fun I hI => (hb I hI).2) hpair
  exact ⟨fun J hJ => hbounds J (List.mem_filter.mp hJ).1,horder.filter _⟩

theorem Chain.interp_bounds (h : Chain low high ws) (hs : UnitPoint s) :
    (∀ J ∈ liveGaps low high ws, interp low s ≤ interp J.a s ∧
      interp J.a s ≤ interp J.b s ∧ interp J.b s ≤ interp high s) ∧
    (liveGaps low high ws).Pairwise (fun I J => interp I.b s ≤ interp J.a s) := by
  obtain ⟨h₁,h₂⟩ := h.bounds
  refine ⟨?_,h₂.imp fun hij => interp_mono hs hij⟩
  intro J hJ
  obtain ⟨ha,hb,hc⟩ := h₁ J hJ
  exact ⟨interp_mono hs ha,interp_mono hs hb,interp_mono hs hc⟩

end
end Tri.LayerBox

end PartSieveLayerGaps

section PartSieveLayerThin

namespace Tri.LayerBox

noncomputable section

/-- After a failure of the x-only test, the two source upper bounds
collapse. The last two labels use the fourth factor. -/
inductive ThinT where
  | flat | shift | pair | triple | fourth | pairFourth
  deriving DecidableEq

def ThinT.late : ThinT → Bool
  | .fourth | .pairFourth => true
  | _ => false

def ShortQ (L q t : ℝ) : Prop := q ≤ t ∧ t ≤ min (q+(5/8-L)) ((5*L-2)/3)

def ThinT.hit (i : ThinT) (L p z w t : ℝ) : Prop :=
  match i with
  | .flat => Last L t
  | .shift => Last L (t+z)
  | .pair => ShortQ L p t
  | .triple => ShortQ L (p+z) t
  | .fourth => Last L (t+w)
  | .pairFourth => ShortQ L (p+w) t

theorem ShortQ.toLayerQ {L q t : ℝ} (h : ShortQ L q t) (hL : L ≤ 5/8) : LayerQ L q t := by
  obtain ⟨hq,ht⟩ := h
  obtain ⟨ht,hℓ⟩ := le_min_iff.mp ht
  exact ⟨hq,le_min ht (by linarith)⟩

theorem shortQ_interp {s : Point} {L q t : Values}
    (hs : UnitPoint s) (h : ∀ i, ShortQ (L i) (q i) (t i)) :
    ShortQ (interp L s) (interp q s) (interp t s) := by
  refine ⟨interp_mono hs (fun i => (h i).1),le_min ?_ ?_⟩
  · simpa only [interp_sub,interp_add,interp_const] using
      interp_mono hs (f := t) (g := fun i => q i+(5/8-L i))
        (fun i => (le_min_iff.mp (h i).2).1)
  · simpa only [interp_div,interp_mul,interp_sub,interp_const] using
      interp_mono hs (f := t) (g := fun i => (5*L i-2)/3)
        (fun i => (le_min_iff.mp (h i).2).2)

theorem ThinT.stable (i : ThinT) : Stable i.hit := by
  intro s hs L p z w t h
  cases i <;> simp only [hit] at h ⊢
  · exact last_interp hs h
  · rw [← interp_add]
    exact last_interp hs h
  · exact shortQ_interp hs h
  · rw [← interp_add]
    exact shortQ_interp hs h
  · rw [← interp_add]
    exact last_interp hs h
  · rw [← interp_add]
    exact shortQ_interp hs h

theorem p_small {L x y z : ℝ} (hL : L ≤ 5/8) (hx : x ≤ 5/24) (hy : y ≤ x)
    (h : ¬ LayerX L x y z) : x+y ≤ 2*(2*L-1) := by
  have hh : x < 2*L-1 := by
    by_contra! he
    exact h (Or.inl ⟨he,by linarith only [hL,hx]⟩)
  linarith

theorem ThinT.gives (i : ThinT) {L p z w t : ℝ} (hL : L ≤ 5/8) (hp : p ≤ 2*(2*L-1))
    (h : i.hit L p z w t) :
    if i.late then FourthT L p z w t else LayerT L p z t := by
  have hv : 1-L ≤ 1/2-p/4 := by linarith
  cases i <;> simp only [hit,late,ite_true,Bool.false_eq_true,ite_false] at h ⊢
  · exact Or.inl ⟨h.1,le_min h.2 (h.2.trans hv)⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,le_min h.2 (h.2.trans hv)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.toLayerQ hL))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.toLayerQ hL))))
  · exact Or.inl ⟨h.1,le_min h.2 (h.2.trans hv)⟩
  · exact Or.inr (Or.inr (Or.inl (h.toLayerQ hL)))

end
end Tri.LayerBox

end PartSieveLayerThin

section PartSieveLayerCover

namespace Tri.LayerBox

noncomputable section

/-- The vertex certificate checks both ends of one window with a single
label. The label is allowed to change between windows. -/
def Marked (lo hi : Point) (f g : Point → ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (I : Span) : Prop :=
  ∀ i, let r := corner lo hi i
       P (f r) r.p (third r) (g r) (I.a i) ∧ P (f r) r.p (third r) (g r) (I.b i)

def DGood (lo hi : Point) (f g : Point → ℝ) (late : Bool) (I : Span) : Prop :=
  ∃ i : DMark, (i.late = true → late = true) ∧ Marked lo hi f g i.hit I

def TGood (lo hi : Point) (f g : Point → ℝ) (late : Bool) (I : Span) : Prop :=
  ∃ i : ThinT, (i.late = true → late = true) ∧ Marked lo hi f g i.hit I

def angleLow : Values := fun _ => 2/7
def angleHigh : Values := fun _ => 3/7

variable {lo hi s : Point} {f g : Point → ℝ} {late : Bool} {I : Span} {ws : List Span}
  {x y t : ℝ}

theorem const_affine (c : ℝ) : MultiAffine (fun _ => c) :=
  fun _ _ _ => (interp_const c _).symm

theorem Marked.inside {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : Marked lo hi f g P I) (hP : Stable P)
    (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s) (ht : I.Contains s t) :
    let r := coord lo hi s; P (f r) r.p (third r) (g r) t :=
  hP.window hf hg hs (fun i => (h i).1) (fun i => (h i).2) ht

/-- A point charged to the residual term failed the original d-test
and, on the last two strips, the fourth test as well. -/
theorem DGood.excludes (h : DGood lo hi f g late I)
    (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hp : x+y=(coord lo hi s).p)
    (h₃ : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s)))
    (h₄ : late = true → ¬ FourthX (f (coord lo hi s)) x y (third (coord lo hi s))
      (g (coord lo hi s))) :
    ¬ I.Contains s (x-(x+y)/2) := by
  intro he
  obtain ⟨i,hl,hm⟩ := h
  have hit := hm.inside i.stable hf hg hs he
  dsimp only at hit
  rw [← hp] at hit
  have hx := i.gives (x := x) (y := y) rfl hit
  split at hx
  · exact h₄ (hl (by assumption)) hx
  exact h₃ hx

theorem TGood.excludes (h : TGood lo hi f g late I)
    (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hL : f (coord lo hi s) ≤ 5/8)
    (hp : (coord lo hi s).p ≤ 2*(2*f (coord lo hi s)-1))
    (h₃ : ¬ LayerT (f (coord lo hi s)) (coord lo hi s).p (third (coord lo hi s)) t)
    (h₄ : late = true → ¬ FourthT (f (coord lo hi s)) (coord lo hi s).p
      (third (coord lo hi s)) (g (coord lo hi s)) t) :
    ¬ I.Contains s t := by
  intro he
  obtain ⟨i,hl,hm⟩ := h
  have hit := hm.inside i.stable hf hg hs he
  have ht := i.gives hL hp hit
  split at ht
  · exact h₄ (hl (by assumption)) ht
  exact h₃ ht

/-- A vertex upper enclosure may round outwards independently of
the vertex window endpoints. -/
theorem d_cover {high : Values} (i : DBound)
    (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hwin : ∀ I ∈ ws, DGood lo hi f g late I)
    (hhigh : ∀ j, let r := corner lo hi j; i.raw (f r) r.p (third r) ≤ high j)
    (hactive : ¬ high ≤ 0) (hp : x+y=(coord lo hi s).p)
    (hL : f (coord lo hi s) ≤ 5/8) (hx : x ≤ 5/24)
    (hy : y ≤ x) (hz : third (coord lo hi s) ≤ y)
    (h₃ : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s)))
    (h₄ : late = true → ¬ FourthX (f (coord lo hi s)) x y (third (coord lo hi s))
      (g (coord lo hi s))) :
    ∃ J ∈ liveGaps 0 high ws, J.Contains s (x-(x+y)/2) := by
  apply gaps_cover hs hactive _ (fun I hI => (hwin I hI).excludes hf hg hs hp h₃ h₄)
  refine ⟨?_,(i.raw_upper hL hx hz h₃).trans ?_⟩
  · change interp (fun _ => 0) s ≤ _
    rw [interp_const]
    linarith
  · rw [hp]
    exact (i.raw_affine hf).le_interp hs hhigh

theorem t_cover (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hwin : ∀ I ∈ ws, TGood lo hi f g late I)
    (hp : x+y=(coord lo hi s).p) (hL : f (coord lo hi s) ≤ 5/8)
    (hx : x ≤ 5/24) (hy : y ≤ x)
    (hd : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s)))
    (ht : t ∈ Set.Icc (2/7:ℝ) (3/7))
    (h₃ : ¬ LayerT (f (coord lo hi s)) (x+y) (third (coord lo hi s)) t)
    (h₄ : late = true → ¬ FourthT (f (coord lo hi s)) (x+y)
      (third (coord lo hi s)) (g (coord lo hi s)) t) :
    ∃ J ∈ liveGaps angleLow angleHigh ws, J.Contains s t := by
  have hsmall := p_small hL hx hy hd
  rw [hp] at hsmall h₃ h₄
  refine gaps_cover hs ?_ ?_ (fun I hI => (hwin I hI).excludes hf hg hs hL hsmall h₃ h₄)
  · intro h
    have := h (false,false,false,false)
    norm_num [angleHigh,angleLow] at this
  change t ∈ Set.Icc (interp (fun _ => 2/7) s) (interp (fun _ => 3/7) s)
  rw [interp_const,interp_const]
  exact ht

end
end Tri.LayerBox

end PartSieveLayerCover
