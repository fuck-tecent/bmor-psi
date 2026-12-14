import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestAtlas

/-!
Restricted fourth moment for finite cubic-cone packets.
The frequency hypotheses have a geometric and a discrete content:
1. lift the planar coordinates a,b to c,d on a cubic cone with error ε;
2. bound populations of angular caps and of short oblique edges;
3. count genuine additive coincidences excluding both trivial diagonals.
No decoupling theorem is imported: dyadic forks, positive-kernel projection
of high values, cubic cap separation, and both overlap counts are finite.
-/

/- CrestCup -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι : Type*}

def slot (s : ι → ℝ) (R : ℝ) (x : ι) := ⌊s x/R⌋₊
def cup (P : Finset ι) (s : ι → ℝ) (R : ℝ) (i : ℕ) :=
  P.filter (fun x => slot s R x=i)
def bins (P : Finset ι) (s : ι → ℝ) (R δ : ℝ) (i : ℕ) :=
  (cup P s R i).image (slot s δ)
def stepWidth (n : ℕ) := (16:ℝ)/2^n

variable {P : Finset ι} {s : ι → ℝ} {R δ : ℝ} {i k J : ℕ} {x : ι}

theorem in_cup : x ∈ cup P s R i ↔ x ∈ P ∧ slot s R x=i := by
  exact mem_filter

theorem cup_sub (P : Finset ι) (s : ι → ℝ) (R : ℝ) (i : ℕ) :
    cup P s R i ⊆ P := filter_subset _ _

theorem cup_range (hx : x ∈ cup P s R i) (hs : 0≤ s x) (hr : 0< R) :
    (i:ℝ)*R ≤ s x ∧ s x < (i+1:ℝ)*R := by
  have h := (Nat.floor_eq_iff (show 0≤ s x/R by positivity)).mp (in_cup.mp hx).2
  exact ⟨(le_div_iff₀ hr).mp h.1,(div_lt_iff₀ hr).mp h.2⟩

theorem cup_start (hs : ∀ x ∈ P, 0≤ s x ∧ s x≤ 8) :
    cup P s (stepWidth 0) 0=P := by
  refine filter_true_of_mem fun x hx => ?_
  obtain ⟨hs,hx⟩ := hs x hx
  unfold slot stepWidth
  rw [Nat.floor_eq_iff (by positivity)]
  norm_num;constructor <;> linarith

theorem cut_slot (hx : x ∈ cup P s R i) (hs : 0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) :
    slot s δ x ∈ Ico (i*J) ((i+1)*J) := by
  have hd : 0< δ := he.symm ▸ (by positivity : 0< R/(J:ℝ))
  obtain ⟨h1,h2⟩ := cup_range hx hs hr
  rw [mem_Ico,slot,Nat.floor_lt (by positivity)]
  constructor
  · apply Nat.le_floor
    rw [le_div_iff₀ hd,he,Nat.cast_mul]
    field_simp;exact h1
  rw [div_lt_iff₀ hd,he,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp;exact h2

theorem in_bins (h : k ∈ bins P s R δ i) : (cup P s δ k).Nonempty := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact ⟨y,in_cup.mpr ⟨(in_cup.mp hy).1,rfl⟩⟩

theorem bins_sub (hs : ∀ x ∈ P, 0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) (i : ℕ) :
    bins P s R δ i ⊆ Ico (i*J) ((i+1)*J) := by
  intro k hk
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
  exact cut_slot hy (hs _ (in_cup.mp hy).1) hr hJ he

theorem bins_card (hs : ∀ x ∈ P, 0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) (i : ℕ) :
    (bins P s R δ i).card ≤ J := by
  have hh := card_le_card (bins_sub hs hr hJ he i)
  rwa [Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left] at hh

theorem bins_div (hs : ∀ x ∈ P, 0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) (hk : k ∈ bins P s R δ i) :
    k/J=i := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp (bins_sub hs hr hJ he _ hk)
  exact Nat.div_eq_of_lt_le h1 h2

theorem fine_sub (hs : ∀ x ∈ P, 0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) (hk : k ∈ bins P s R δ i) :
    cup P s δ k ⊆ cup P s R i := by
  intro x hx
  obtain ⟨hx,he'⟩ := in_cup.mp hx
  refine in_cup.mpr ⟨hx,?_⟩
  have hh : k ∈ bins P s R δ (slot s R x) :=
    mem_image.mpr ⟨x,in_cup.mpr ⟨hx,rfl⟩,he'⟩
  exact (bins_div hs hr hJ he hh).symm.trans (bins_div hs hr hJ he hk)

theorem cup_decompose (hs : ∀ x ∈ P,0≤ s x) (hr : 0< R)
    (hJ : 0< J) (he : δ=R/J) (i : ℕ) (f : ι → ℂ) :
    (∑ x ∈ cup P s R i,f x) =
      ∑ k ∈ bins P s R δ i,∑ x ∈ cup P s δ k, f x := by
  have hh : ∀ x ∈ cup P s R i,slot s δ x ∈ bins P s R δ i :=
    fun _ hx => mem_image_of_mem _ hx
  rw [←sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun k hk => sum_congr ?_ (fun _ _ => rfl)
  ext x
  constructor
  · intro h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    exact in_cup.mpr ⟨(in_cup.mp hx).1,he⟩
  exact fun hx => mem_filter.mpr ⟨fine_sub hs hr hJ he hk hx,(in_cup.mp hx).2⟩

theorem cup_fork (hs : ∀ x ∈ P,0≤ s x) (i n : ℕ) (f : ι → ℂ) :
    (∑ x ∈ cup P s (stepWidth n) i,f x) =
      (∑ x ∈ cup P s (stepWidth (n+1)) (2*i),f x)+
      ∑ x ∈ cup P s (stepWidth (n+1)) (2*i+1),f x := by
  unfold cup
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd : stepWidth (n+1)=stepWidth n/((2:ℕ):ℝ) := by
    unfold stepWidth;push_cast;rw [pow_succ];ring
  have hh := cut_slot (i:=slot s (stepWidth n) x) (in_cup.mpr ⟨hx,rfl⟩)
    (hs x hx) (by unfold stepWidth;positivity) (by decide : 0< 2) hd
  rw [mem_Ico] at hh
  split_ifs <;> try simp
  all_goals omega

theorem component_count {A : Finset ℕ} (P : Finset ι) (s : ι → ℝ) (R : ℝ) :
    ∑ i ∈ A,((cup P s R i).card:ℝ) ≤ P.card := by
  rw [←Nat.cast_sum]
  unfold cup
  rw [sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem residual_count {A : Finset ℕ} (P : Finset ι) (s : ι → ℝ) (R : ℝ) (ν : ι → Γ) :
    ∑ i ∈ A,((residual (cup P s R i) ν).card:ℝ) ≤ (residual P ν).card := by
  classical
  let π₀ := fun p : (ι × ι) × (ι × ι) => slot s R p.1.1
  have hc (i) (_ : i ∈ A) : residual (cup P s R i) ν ⊆
      (residual P ν).filter (fun p => π₀ p=i) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h1 := mem_offDiag.mp hp
    have h2 := (mem_offDiag.mp h1.1).1
    have h3 := offDiag_mono (offDiag_mono (cup_sub P s R i)) hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,he⟩,(in_cup.mp h2).2⟩
  rw [←Nat.cast_sum,Nat.cast_le]
  refine (sum_le_sum fun i hi => card_le_card (hc i hi)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_le_card (filter_subset _ _)


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- QuiltBase2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι : Type*}

structure Quilt (g : Plane X Code) (j : Jet Code) (N : Grade) (P : Finset ι)
    (ν : ι → Code) (s : ι → ℝ) (w : ι → ℂ) (A V ε : ℝ) : Prop where
  room : Jet.Room g N
  area : 1≤ A
  size : (P.card:ℝ)≤ 4*A
  thick : 1≤ V
  unit : ∀ x ∈ P,‖w x‖≤ 1
  bounds : ∀ x ∈ P,0≤ s x ∧ s x≤ 8
  wide : ∀ x ∈ P,∀ y ∈ P,Within N 1 (ν x-ν y)
  radial : ∀ x ∈ P,∀ y ∈ P,|j.a (ν x)-j.a (ν y)|≤ 1/512
  seed : ∀ δ,0< δ → ε≤ δ^3 → ∀ x ∈ P, j.Seed N (s x) δ (ν x)
  cap : ∀ δ,0< δ → 1≤ V*δ → ∀ Q ⊆ P,(∀ x ∈ Q,∀ y ∈ Q,|s x-s y|≤ δ) →
    (Q.card:ℝ)≤ 10^10*A*δ
  edge : ∀ R δ,0< δ → δ≤ R → R≤ 8 → 1≤ V*δ^3/R^2 → ∀ a ∈ P,∀ b ∈ P,∀ x ∈ P,
    ∀ Q ⊆ P,(∀ y ∈ Q, |j.a (ν x-ν y)|≤ 10^11*δ^2/R^2 ∧
      |j.line ((2*s a+s b)/3) (ν x-ν y)|≤ 10^12*δ^3/R^2) →
    (Q.card:ℝ)≤ 10^40*A*δ^5/R^4

structure Scale (A V ε R δ r : ℝ) (J : ℕ) : Prop where
  positive : 0< δ
  upper : R≤ 8
  inside : 0< J
  span : δ=R/J
  accuracy : ε≤ δ^3
  rows : 1≤ V*δ^3/R^2
  volume : 10^10*A*δ≤ r^2
  threshold : 0< r

namespace Scale
variable {A V ε R δ r : ℝ} {J : ℕ} (e : Scale A V ε R δ r J)
include e

theorem parent : 0< R := by
  have hh := e.positive
  rw [e.span] at hh
  have hJ := e.inside
  simpa only [zero_mul] using (lt_div_iff₀ (show (0:ℝ)< J by positivity)).mp hh

theorem narrow : δ≤ R := by
  rw [e.span]
  exact div_le_self e.parent.le (by exact_mod_cast e.inside)

theorem level : δ≤ 8 := e.narrow.trans e.upper

theorem rows' (hv : 1≤ V) : 1≤ V*δ := by
  have hp := e.parent
  have hd := e.positive
  have h1 := (le_div_iff₀ (sq_pos_of_pos hp)).mp e.rows
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le e.narrow 2)
    (show 0≤ V*δ by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [h1,h2]

end Scale

namespace Quilt
variable {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i k n : ℕ}
    (q : Quilt g j N P ν s w A V ε)

include q
theorem slope : ∀ x ∈ P,0≤ s x := fun x hx => (q.bounds x hx).1

theorem valid {Q : Finset ι} (h : Q ⊆ P) : ∀ p ∈ Q.offDiag,g.good (delta ν p) := by
  intro p hp
  obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hp
  exact q.room.safe _ ((q.wide _ (h h1) _ (h h2)).mono (by decide))

theorem close (hr : 0< R) {x y} (hx : x ∈ cup P s R i) (hy : y ∈ cup P s R i) :
    |s x-s y|≤ R := by
  obtain ⟨h1,h2⟩ := cup_range hx (q.slope _ (in_cup.mp hx).1) hr
  obtain ⟨h3,h4⟩ := cup_range hy (q.slope _ (in_cup.mp hy).1) hr
  exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h3,h2]⟩

theorem cap_bound (hr : 0< R) (hv : 1≤ V*R) (i : ℕ) :
    ((cup P s R i).card:ℝ) ≤ 10^10*A*R :=
  q.cap _ hr hv _ (cup_sub ..) (fun _ hx _ hy => q.close hr hx hy)

theorem distant (hr : 0< R) (hc : (i,k) ∈ coupled n)
    {x y} (hx : x ∈ cup P s R i) (hy : y ∈ cup P s R k) :
    R≤|s x-s y| ∧ |s x-s y|≤ 16*R := by
  have h := (mem_filter.mp hc).2
  have hi : (i:ℝ)+2≤ k := by exact_mod_cast (show i+2≤ k from h.1)
  have hk : (k:ℝ)≤ i+3 := by exact_mod_cast (show k≤ i+3 from h.2)
  obtain ⟨h1,h2⟩ := cup_range hx (q.slope _ (in_cup.mp hx).1) hr
  obtain ⟨h3,h4⟩ := cup_range hy (q.slope _ (in_cup.mp hy).1) hr
  have hh : R≤ s y-s x := by linarith only [h2,h3,mul_le_mul_of_nonneg_right hi hr.le]
  rw [abs_sub_comm,abs_of_pos (hr.trans_le hh)]
  exact ⟨hh,by linarith only [h1,h4,mul_le_mul_of_nonneg_right hk hr.le,hr]⟩

omit q in
theorem choose_anchors (hp : P.Nonempty) (s : ι → ℝ) (δ : ℝ) :
    ∃ a : ℕ → ι,(∀ k,a k ∈ P) ∧
      ∀ k,(cup P s δ k).Nonempty → a k ∈ cup P s δ k := by
  classical
  have h : ∀ k,∃ x ∈ P,(cup P s δ k).Nonempty → x ∈ cup P s δ k := by
    intro k
    rcases (cup P s δ k).eq_empty_or_nonempty with hv|⟨x,hx⟩
    · exact ⟨hp.choose,hp.choose_spec,by simp [hv]⟩
    exact ⟨x,(in_cup.mp hx).1,fun _ => hx⟩
  choose a ha hb using h
  exact ⟨a,ha,hb⟩
end Quilt


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- QuiltPatch2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

omit [AddCommGroup Γ] in
theorem mem_activeSet {T : Finset ι} {α : ι → Γ} {F : Γ → Prop} {x : ι} :
    x ∈ activeSet T α F ↔ x ∈ T ∧ F (α x) := by
  classical
  exact mem_filter

structure Patch (q : Quilt g j N P ν s w A V ε) (e : Scale A V ε R δ r J) where
  a : ℕ → ι
  mem : ∀ k,a k ∈ P
  inside : ∀ k,(cup P s δ k).Nonempty → a k ∈ cup P s δ k

def Quilt.patch (q : Quilt g j N P ν s w A V ε) (e : Scale A V ε R δ r J)
    (hp : P.Nonempty) : Patch q e :=
  let h := Quilt.choose_anchors hp s δ
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

namespace Patch
variable {q : Quilt g j N P ν s w A V ε} {e : Scale A V ε R δ r J} (p : Patch q e)

theorem hit (k : ℕ) : j.Seed N (s (p.a k)) δ (ν (p.a k)) :=
  q.seed δ e.positive e.accuracy _ (p.mem k)

def lens (k : ℕ) : Screen g := j.screen q.room (s (p.a k)) e.positive (p.hit k).inside
def angle (k : ℕ) := s (p.a k)

theorem active (hk : k ∈ bins P s R δ i) : p.a k ∈ cup P s δ k :=
  p.inside k (in_bins hk)

theorem base (hk : k ∈ bins P s R δ i) : p.a k ∈ cup P s R i :=
  fine_sub q.slope e.parent e.inside e.span hk (p.active hk)

theorem access (hk : k ∈ bins P s R δ i) {x : ι} (hx : x ∈ cup P s δ k) :
    (p.lens k).kept (ν x) := by
  have h := (in_cup.mp hx).1
  have b := q.seed δ e.positive e.accuracy x h
  have he := q.close e.positive hx (p.active hk)
  have ht : |s (p.a k)-s (p.a k)|≤ δ := by simp [e.positive.le]
  have ha := b.fits (p.hit k) e.positive e.level he ht
    (q.radial x h _ (p.mem k)) (q.wide x h _ (p.mem k))
  exact Jet.keep q.room e.positive (p.hit k).inside b.inside ha

theorem band (i : ℕ) : j.Band N (bins P s R δ i) p.angle p.lens δ R := by
  refine ⟨fun k hk l hl => q.close e.parent (p.base hk) (p.base hl),?_,?_,?_⟩
  · intro k hk l hl
    have h1 := (cup_range (p.active hk) (q.slope _ (p.mem k)) e.positive).1
    have h2 := (cup_range (p.active hl) (q.slope _ (p.mem l)) e.positive).2
    unfold angle
    linarith only [h1,h2,le_abs_self (s (p.a k)-s (p.a l))]
  · intro k _ x hx
    obtain ⟨b,hb,c,hc,rfl⟩ := hx
    have h1 : j.Slab N (p.angle k) δ 1 b := Jet.in_plate.mp hb
    have h2 : j.Slab N (p.angle k) δ 2 c := Jet.in_plate.mp hc
    exact ((p.hit k).inside.add h2.inside).sub h1.inside
  exact fun k _ _ hx => Jet.polar q.room e.positive e.level (p.hit k) hx

theorem sep (hc : (i,i') ∈ coupled n) :
    j.Apart N (bins P s R δ i) (bins P s R δ i') p.angle p.lens δ R :=
  ⟨q.room,e.positive,e.narrow,p.band _,p.band _,
    fun _ hk _ hl => q.distant e.parent hc (p.base hk) (p.base hl)⟩

def stack (i : ℕ) (z : X) :=
  ∑ k ∈ bins P s R δ i,(p.lens k).high (cup P s δ k) ν w r z

theorem low (i : ℕ) (z : X) :
    ‖g.packet (cup P s R i) ν w z - p.stack i z‖ ≤ 16*J*r := by
  have ht := e.threshold
  rw [Plane.packet,cup_decompose q.slope e.parent e.inside e.span i,stack,←sum_sub_distrib]
  refine le_trans (norm_sum_le ..) ?_
  refine le_trans (sum_le_card_nsmul _ _ (16*r) ?_) ?_
  · intro k hk
    exact (p.lens k).trim_bound ht.le (g.packet_band (fun _ hx => p.access hk hx)) z
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bins_card q.slope e.parent e.inside
    e.span i)) (show 0≤ 16*r by positivity)).trans_eq (by ring)

theorem edge_row (hk : k ∈ bins P s R δ i) (_hl : l ∈ bins P s R δ i')
    (hd : R≤|p.angle k-p.angle l|) (x : ι) (hx : x ∈ cup P s δ k)
    (U : Finset ι) (hu : ∀ y ∈ U,(x,y) ∈ (p.lens k).edge (p.lens l) (cup P s δ k) ν) :
    (U.card:ℝ)≤ 10^40*A*δ^5/R^4 := by
  classical
  have hp (y) (hy : y ∈ U) :
      y ∈ cup P s δ k ∧
        (p.lens k).diff (ν x-ν y) ∧ (p.lens l).diff (ν x-ν y) := by
    obtain ⟨h,h'⟩ := mem_activeSet.mp (hu y hy)
    exact ⟨(mem_offDiag.mp h).2.1,h'⟩
  have hx' := (in_cup.mp hx).1
  refine q.edge R δ e.positive e.narrow e.upper e.rows
    (p.a k) (p.mem k) (p.a l) (p.mem l) x hx' U
    (fun y hy => (in_cup.mp (hp y hy).1).1) ?_
  intro y hy
  obtain ⟨hy,h1,h2⟩ := hp y hy
  have hy' := (in_cup.mp hy).1
  have h3 := Jet.differ q.room e.positive (p.hit k).inside h1
  have h4 := Jet.differ q.room e.positive (p.hit l).inside h2
  have h5 := q.close e.positive hx (p.active hk)
  have h6 := q.close e.positive hy (p.active hk)
  have h7 : |s (p.a l)-s (p.a k)| ≤ 8 := by
    obtain ⟨aa,bb⟩ := q.bounds _ (p.mem k)
    obtain ⟨cc,dd⟩ := q.bounds _ (p.mem l)
    exact abs_le.mpr ⟨by linarith only [cc,bb],by linarith only [aa,dd]⟩
  unfold angle at hd
  rw [abs_sub_comm] at hd
  have hr := e.parent
  obtain ⟨h8,h9⟩ := Jet.transverse (q.seed δ e.positive e.accuracy x hx').toModel
    (q.seed δ e.positive e.accuracy y hy').toModel h3 h4 h5 h6 (e.positive)
    (e.narrow.trans hd) h7
  have h10 := pow_le_pow_left₀ hr.le hd 2
  exact ⟨(le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left h10 (abs_nonneg _)).trans (by rw [mul_comm];exact h8)),
    (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left h10 (abs_nonneg _)).trans (by rw [mul_comm];exact h9))⟩

theorem edge_cost (hk : k ∈ bins P s R δ i) (hl : l ∈ bins P s R δ i')
    (hd : R≤|p.angle k-p.angle l|) :
    (((p.lens k).edge (p.lens l) (cup P s δ k) ν).card:ℝ) ≤
    (cup P s δ k).card*(10^40*A*δ^5/R^4) := by
  classical
  let E := (p.lens k).edge (p.lens l) (cup P s δ k) ν
  have hm : ∀ z ∈ E,z.1 ∈ cup P s δ k :=
    fun _ hz => (mem_offDiag.mp (mem_activeSet.mp hz).1).1
  have he : (E.card:ℝ) =
      ∑ x ∈ cup P s δ k, ((E.filter (fun z => z.1=x)).card:ℝ) := by
    simpa [nsmul_eq_mul] using (sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))).symm
  change (E.card:ℝ)≤_
  rw [he,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun x hx => ?_
  let T := E.filter (fun z => z.1=x)
  have hi : Set.InjOn (fun z : ι × ι => z.2) ↑T := by
    intro a ha b hb h
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  have h1 := p.edge_row hk hl hd x hx (T.image Prod.snd) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    rwa [←he])
  rwa [card_image_of_injOn hi] at h1

end Patch

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- QuiltFee2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

def fee (P : Finset ι) (ν : ι → Code) (m : ℝ) :=
  (P.card:ℝ)*m+(residual P ν).card

def tariff (A R δ r : ℝ) := (10^10*A*δ)^2/r^2 + 10^40*A*δ^5/R^4

theorem fee_nn (P : Finset ι) (ν : ι → Code) {m : ℝ} (hm : 0≤ m) :
    0≤ fee P ν m := by unfold fee;positivity

theorem tariff_nn {A R δ r : ℝ} (ha : 1≤ A) (hδ : 0< δ) :
    0≤ tariff A R δ r := by unfold tariff;positivity

theorem fee_sum (P : Finset ι) (ν : ι → Code) (s : ι → ℝ) (δ : ℝ)
    {m : ℝ} (hm : 0≤ m) (T : Finset ℕ) :
    ∑ k ∈ T,fee (cup P s δ k) ν m ≤ fee P ν m := by
  unfold fee
  rw [sum_add_distrib,←sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (component_count ..) hm)
    (residual_count ..)

theorem swap_price (u v : Screen g) (P : Finset ι) (ν : ι → Code) (r : ℝ) :
    u.price v P ν r=v.price u P ν r := by
  unfold Screen.price
  have he : u.edge v P ν = v.edge u P ν := by
    classical
    ext p
    simp only [Screen.edge,mem_activeSet,and_comm]
  rw [he]

theorem factor_sum {G : ℕ → ℝ} {U V : Finset ℕ}
    (hg : ∀ k,0≤ G k) (hu : U.card≤ J) (hv : V.card≤ J) :
    (∑ k ∈ U,∑ l ∈ V,(G k+G l)) ≤ J*((∑ k ∈ U,G k)+∑ l ∈ V,G l) := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (sum_nonneg fun i _ => hg i))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sum_nonneg fun i _ => hg i))

namespace Patch
variable {q : Quilt g j N P ν s w A V ε} {e : Scale A V ε R δ r J} (p : Patch q e)

theorem price_bound (hk : k ∈ bins P s R δ i) (hl : l ∈ bins P s R δ i')
    (hd : R≤|p.angle k-p.angle l|) :
    (p.lens k).price (p.lens l) (cup P s δ k) ν r ≤
      fee (cup P s δ k) ν (tariff A R δ r) := by
  have hh := q.cap_bound e.positive (e.rows' q.thick) k
  have he := p.edge_cost hk hl hd
  have hw := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg r))
    (Nat.cast_nonneg (α:=ℝ) (cup P s δ k).card)
  rw [Screen.price,fee,tariff,pow_succ, mul_comm _ ((cup P s δ k).card:ℝ),mul_div_assoc]
  linarith only [he,hw]

theorem subpair (hc : (i,i')∈coupled n) (hk : k ∈ bins P s R δ i)
    (hl : l ∈ bins P s R δ i') :
    (∑ z ∈ g.P,‖(p.lens k).high (cup P s δ k) ν w r z *
      conj ((p.lens l).high (cup P s δ l) ν w r z)‖^2) ≤
      10^6*g.P.card*(fee (cup P s δ k) ν (tariff A R δ r) +
        fee (cup P s δ l) ν (tariff A R δ r)) := by
  have hp (a : ℕ) : ((cup P s δ a).card:ℝ) ≤ r^2 :=
    (q.cap_bound e.positive (e.rows' q.thick) a).trans e.volume
  have hw (a : ℕ) : ∀ x ∈ cup P s δ a,‖w x‖≤ 1 :=
    fun _ hx => q.unit _ (in_cup.mp hx).1
  have hd := ((p.sep hc).gap k hk l hl).1
  refine le_trans (Screen.high_energy _ _ e.threshold
    (q.valid (cup_sub ..)) (q.valid (cup_sub ..)) (hw k) (hw l) (hp k) (hp l))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine add_le_add (p.price_bound hk hl hd) ?_
  rw [swap_price]
  exact p.price_bound hl hk (by rwa [abs_sub_comm])

theorem broad (hc : (i,i')∈coupled n) :
    (∑ z ∈ g.P, ‖p.stack i z * conj (p.stack i' z)‖^2) ≤
      10^38*g.P.card*J*
        ((∑ k ∈ bins P s R δ i,fee (cup P s δ k) ν (tariff A R δ r))+
         ∑ k ∈ bins P s R δ i',fee (cup P s δ k) ν (tariff A R δ r)) := by
  let F := fun (b : ℕ × ℕ) (z : X) => (p.lens b.1).high (cup P s δ b.1) ν w r z *
      conj ((p.lens b.2).high (cup P s δ b.2) ν w r z)
  have he (z : X) : p.stack i z * conj (p.stack i' z) =
      ∑ b ∈ bins P s R δ i ×ˢ bins P s R δ i',F b z := by
    rw [stack,stack,map_sum,sum_mul_sum,sum_product]
  have hs := (p.sep hc).spread.energy (f:=F) (fun _ _ => Screen.high_band _ _)
  simp_rw [he]
  refine hs.trans ?_
  rw [sum_product]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun k hk => sum_le_sum (fun l hl => p.subpair hc hk hl))) (by norm_num)) ?_
  simp only [←mul_sum]
  have ht := tariff_nn (R:=R) (r:=r) q.area e.positive
  have h1 := factor_sum (G:=fun k => fee (cup P s δ k) ν (tariff A R δ r))
    (fun _ => fee_nn _ _ ht)
    (bins_card q.slope e.parent e.inside e.span i)
    (bins_card q.slope e.parent e.inside e.span i')
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) g.P.card)]

end Patch

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- QuiltLevel2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

theorem coupled_sum (v : ℕ → ℝ) (hv : ∀ i,0≤ v i) (n : ℕ) :
    ∑ ij ∈ coupled n,(v ij.1+v ij.2) ≤ 4 * ∑ i ∈ east (n+1),v i := by
  have left : ∀ p ∈ coupled n,p.1 ∈ east (n+1) :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have right : ∀ p ∈ coupled n,p.2 ∈ east (n+1) :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).2
  have h1 (i : ℕ) : ((coupled n).filter (fun p => p.1=i)).card ≤ 2 := by
    have he : (coupled n).filter (fun p => p.1=i) ⊆ {(i,i+2),(i,i+3)} := by
      rintro ⟨x,y⟩ h
      simp only [coupled,mem_filter,mem_insert,mem_singleton,Prod.mk.injEq] at h ⊢
      omega
    exact (card_le_card he).trans ((card_insert_le ..).trans (by simp))
  have h2 (i : ℕ) : ((coupled n).filter (fun p => p.2=i)).card ≤ 2 := by
    have he : (coupled n).filter (fun p => p.2=i) ⊆ {(i-2,i),(i-3,i)} := by
      rintro ⟨x,y⟩ h
      simp only [coupled,mem_filter,mem_insert,mem_singleton,Prod.mk.injEq] at h ⊢
      omega
    exact (card_le_card he).trans ((card_insert_le ..).trans (by simp))
  have hc (s : ℕ × ℕ → ℕ) (hs : ∀ p ∈ coupled n,s p ∈ east (n+1))
      (hf : ∀ i,((coupled n).filter (fun p => s p=i)).card ≤ 2) :
      ∑ p ∈ coupled n,v (s p) ≤ 2*∑ i ∈ east (n+1),v i := by
    rw [←sum_fiberwise_of_maps_to hs,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he : (∑ p ∈ (coupled n).filter (fun p => s p=i),v (s p)) =
        ∑ _ ∈ (coupled n).filter (fun p => s p=i),v i :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    rw [he,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf i) (hv i)
  rw [sum_add_distrib]
  exact (add_le_add (hc Prod.fst left h1) (hc Prod.snd right h2)).trans_eq (by ring)

def pool (P : Finset ι) (ν : ι → Code) (A r : ℝ) (J : ℕ) :=
  A^3/(J*r^2)+A^2/J^4+J*((residual P ν).card:ℝ)

theorem pool_nn (P : Finset ι) (ν : ι → Code) {A : ℝ} (ha : 1≤ A) (r : ℝ) (J : ℕ) :
    0≤ pool P ν A r J := by unfold pool;positivity

theorem pool_le (q : Quilt g j N P ν s w A V ε) (e : Scale A V ε R δ r J) :
    J*fee P ν (tariff A R δ r) ≤ 10^42*pool P ν A r J := by
  have hm := e.parent
  have hr := e.threshold
  have hJ := e.inside
  have ha := q.area
  have ht := tariff_nn (R:=R) (r:=r) q.area e.positive
  have h1 : (J:ℝ)*(4*A*tariff A R δ r) =
      (4*10^20*R^2)*(A^3/(J*r^2))+(4*10^40*R)*(A^2/J^4) := by
    rw [tariff,e.span]
    field_simp
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le e.upper 2)
    (show 0≤ A^3/(J*r^2) by positivity)
  have h3 := mul_le_mul_of_nonneg_right e.upper (show 0≤ A^2/J^4 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q.size ht) (Nat.cast_nonneg J)
  unfold fee pool
  linarith only [h1,h2,h3,h4,show 0≤ A^3/(J*r^2) by positivity,
    show 0≤ A^2/J^4 by positivity,show 0≤(J:ℝ)*(residual P ν).card by positivity]

theorem Patch.level {q : Quilt g j N P ν s w A V ε} {e : Scale A V ε R δ r J}
    (p : Patch q e) (n : ℕ) :
    (∑ ij ∈ coupled n,∑ z ∈ g.P,‖p.stack ij.1 z * conj (p.stack ij.2 z)‖^2) ≤
      10^81*g.P.card*pool P ν A r J := by
  let B := bins P s R δ
  let H := tariff A R δ r
  let F := fun k => fee (cup P s δ k) ν H
  let G := fun i => ∑ k ∈ B i, F k
  have ht : 0≤ H := tariff_nn q.area e.positive
  have hg (i) : 0≤ G i := sum_nonneg fun _ _ => fee_nn _ _ ht
  have hd : Set.PairwiseDisjoint (↑(east (n+1)) : Set ℕ) B := by
    refine pairwiseDisjoint_iff.mpr ?_
    intro i hi k hk h
    obtain ⟨l,hl⟩ := h
    obtain ⟨ha,hb⟩ := mem_inter.mp hl
    exact (bins_div q.slope e.parent e.inside e.span ha).symm.trans
      (bins_div q.slope e.parent e.inside e.span hb)
  have h1 : (∑ i ∈ east (n+1),G i) ≤ fee P ν H := by
    unfold G
    rw [←sum_biUnion hd]
    exact fee_sum P ν s δ ht _
  have h2 := coupled_sum G hg n
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤ 4))
  have h4 : J*fee P ν H ≤ 10^42*pool P ν A r J := pool_le q e
  have h5 := pool_nn P ν q.area r J
  have he (ij) (hij : ij ∈ coupled n) :
      (∑ z ∈ g.P,‖p.stack ij.1 z * conj (p.stack ij.2 z)‖^2) ≤
      10^38*g.P.card*J*(G ij.1+G ij.2) := p.broad hij
  refine le_trans (sum_le_sum he) ?_
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h3
    (show 0≤(g.P.card:ℝ)*J by positivity),
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) g.P.card),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) g.P.card) h5]

theorem Quilt.terminal (q : Quilt g j N P ν s w A V ε) (hr : 0< R) (hv : 1≤ V*R) (n : ℕ) :
    (∑ i ∈ east n,∑ z ∈ g.P,‖g.packet (cup P s R i) ν w z‖^4) ≤
    10^12*g.P.card*(A^2*R+(residual P ν).card) := by
  let H := 10^10*A*R
  have ha := q.area
  have hm : 0≤ H := by unfold H;positivity
  have hb (i : ℕ) (_ : i ∈ east n) :
      (∑ z ∈ g.P,‖g.packet (cup P s R i) ν w z‖^4) ≤
      4*g.P.card*fee (cup P s R i) ν H := by
    refine le_trans (Plane.raw_fourth (q.valid (cup_sub _ _ _ _))
      (fun _ hx => q.unit _ (in_cup.mp hx).1)) ?_
    rw [fee,sq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (q.cap_bound hr hv i) (by positivity)) le_rfl) (by positivity)
  refine le_trans (sum_le_sum hb) ?_
  rw [←mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (fee_sum _ _ _ _ hm _) (by positivity)) ?_
  unfold fee H
  linarith only [mul_le_mul_of_nonneg_right q.size (show 0≤(g.P.card:ℝ)*A*R by positivity),
    show 0≤(g.P.card:ℝ)*A^2*R by positivity,
    show 0≤(g.P.card:ℝ)*(residual P ν).card by positivity]


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- QuiltCapped2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

variable {K : ℕ}

theorem stepWidth_pos (n : ℕ) : 0< stepWidth n := by unfold stepWidth;positivity
theorem stepWidth_anti {n m : ℕ} (h : n≤ m) : stepWidth m ≤ stepWidth n :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

structure Cutoff (A V ε r : ℝ) (J K : ℕ) : Prop where
  tall : 0< r
  pieces : 0< J
  fine : ε*J^3 ≤ stepWidth K ^ 3
  rows : (J:ℝ)^3 ≤ V*stepWidth K
  area : 10^11*A ≤ J*r^2

theorem Cutoff.level (e : Cutoff A V ε r J K) (ha : 1≤ A) (hv : 1≤ V)
    (hn : n ∈ range K) :
    Scale A V ε (stepWidth (n+1)) (stepWidth (n+1)/J) r J := by
  have hJ := e.pieces
  have hw := stepWidth_pos (n+1)
  have hu : stepWidth (n+1)≤ 8 :=
    (stepWidth_anti (show 1≤ n+1 by omega)).trans (by norm_num [stepWidth])
  have hk := stepWidth_anti (show n+1≤ K from mem_range.mp hn)
  refine ⟨by positivity,hu,hJ,rfl,?_,?_,?_,e.tall⟩
  · rw [div_pow,le_div_iff₀ (by positivity)]
    exact e.fine.trans (pow_le_pow_left₀ (stepWidth_pos K).le hk _)
  · have hh := e.rows.trans (mul_le_mul_of_nonneg_left hk (by positivity))
    field_simp
    exact hh
  · field_simp
    linarith only [e.area,mul_le_mul_of_nonneg_left hu (show 0≤ A by positivity),ha]

def height (r : ℝ) (J K : ℕ) := 16*J*r*liftCost K
def pledge (P : Finset ι) (ν : ι → Code) (A r : ℝ) (J K : ℕ) :=
  A^2*stepWidth K+pool P ν A r J

theorem pledge_nn (P : Finset ι) (ν : ι → Code) (ha : 1≤ A) (r : ℝ) (J K : ℕ) :
    0≤ pledge P ν A r J K := add_nonneg (mul_nonneg (sq_nonneg _) (stepWidth_pos K).le) (pool_nn P ν ha r J)

theorem Quilt.restricted (q : Quilt g j N P ν s w A V ε)
    (e : Cutoff A V ε r J K) :
    (∑ z ∈ g.P,atHeight (height r J K) (g.packet P ν w z)) ≤
      10^86 * ((K:ℝ)+1)^5*g.P.card*pledge P ν A r J K := by
  have hg := pledge_nn P ν q.area r J K
  rcases P.eq_empty_or_nonempty with h|h
  · have hc := e.tall
    have hd := e.pieces
    have hz : 0< height r J K := by unfold height liftCost;positivity
    simp only [h,Plane.packet,sum_empty,atHeight,norm_zero,not_le.mpr hz,ite_false,sum_const_zero] at hg ⊢
    exact mul_nonneg (by positivity) hg
  let f := fun n i => g.packet (cup P s (stepWidth n) i) ν w
  let p := fun n (hn : n ∈ range K) => q.patch (e.level q.area q.thick hn) h
  let H := fun n => if hn : n ∈ range K then (p n hn).stack else (0 : ℕ → X → ℂ)
  have hf (z) (_ : z ∈ g.P) (n) (_ : n ∈ range K) (i) (_ : i ∈ east n) :
      f n i z=f (n+1) (2*i) z+f (n+1) (2*i+1) z :=
    cup_fork q.slope i n (fun x => w x*g.tone (ν x) z)
  have hh (z) (_ : z ∈ g.P) (n) (hn : n ∈ range K) (i) (_ : i ∈ east (n+1)) :
      ‖f (n+1) i z-H n i z‖≤ height r J K/liftCost K := by
    have hw : 0< liftCost K := by unfold liftCost;positivity
    rw [height,mul_div_cancel_right₀ _ hw.ne']
    simp only [H,dite_eq_left hn]
    exact (p n hn).low i z
  have h1 := high_sum (f:=f) (h:=H) K hf hh
  have h2 : f 0 0=g.packet P ν w := by unfold f; rw [cup_start q.bounds]
  rw [h2] at h1
  have h3 (n) (hn : n ∈ range K) :
      (∑ ij ∈ coupled n,∑ z ∈ g.P,‖H n ij.1 z * conj (H n ij.2 z)‖^2) ≤
      10^81*g.P.card*pool P ν A r J := by
    simp only [H,dite_eq_left hn]
    exact (p n hn).level n
  have h4 := sum_le_sum h3
  rw [sum_const,nsmul_eq_mul,card_range] at h4
  have hJ : (1:ℝ)≤ J := by exact_mod_cast e.pieces
  have h5 := q.terminal (stepWidth_pos K) ((one_le_pow₀ hJ).trans e.rows) K
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h5 h4) (by positivity)).trans ?_)
  have h6 : (residual P ν).card ≤ pool P ν A r J := by
    have ha := q.area
    exact (le_mul_of_one_le_left (by positivity) hJ).trans
      (le_add_of_nonneg_left (by positivity))
  have hb : 0≤ A^2*stepWidth K := mul_nonneg (sq_nonneg _) (stepWidth_pos K).le
  have h7 : A^2*stepWidth K + (residual P ν).card ≤ pledge P ν A r J K := add_le_add le_rfl h6
  have h8 : pool P ν A r J ≤ pledge P ν A r J K := le_add_of_nonneg_left hb
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h7 (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)))
      (by positivity)) ?_
  rw [liftCost]
  calc
    _ = (4^4*(10^12+K*10^81))*(((K:ℝ)+1)^4*g.P.card*pledge P ν A r J K) := by ring
    _ ≤ (10^86*((K:ℝ)+1))*(((K:ℝ)+1)^4*g.P.card*pledge P ν A r J K) :=
      mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) K]) (by positivity)
    _ = _ := by ring


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
