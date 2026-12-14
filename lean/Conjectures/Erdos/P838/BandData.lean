import Conjectures.Erdos.P838.BandSelect
import Conjectures.Erdos.P838.BandSeparate

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def bandTotal (P : Finset Pt) : ℝ := capTotal P + cupTotal P

def bandCount (P : Finset Pt) (step : ℝ) : ℕ := ⌈bandTotal P / step⌉₊

def breakAt (P : Finset Pt) (step : ℝ) (r : ℕ) : ℝ := min (r * step) (bandTotal P)

def thinningCount (P : Finset Pt) (ell : ℝ) : ℕ := ⌈(bandTotal P + 1) * Real.exp ell⌉₊

theorem bandTotal_nonneg {P : Finset Pt} (hP : P.Nonempty) : 0 ≤ bandTotal P := by
  obtain ⟨p, hp⟩ := hP
  exact add_nonneg ((capCoord_bounds hp 0).1.trans (capCoord_bounds hp 0).2)
    ((cupCoord_bounds hp 0).1.trans (cupCoord_bounds hp 0).2)

theorem breakAt_mono (P : Finset Pt) {step : ℝ} (hs : 0 ≤ step) : Monotone (breakAt P step) :=
  fun _ _ h => min_le_min_right _ (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs)

theorem breakAt_zero {P : Finset Pt} (hP : P.Nonempty) (step : ℝ) : breakAt P step 0 = 0 := by
  simp [breakAt, min_eq_left (bandTotal_nonneg hP)]

theorem breakAt_end (P : Finset Pt) {step : ℝ} (hs : 0 < step) :
    breakAt P step (bandCount P step) = bandTotal P := by
  apply min_eq_right
  exact (div_le_iff₀ hs).mp (Nat.le_ceil _)

theorem breakAt_incr_le (P : Finset Pt) {step : ℝ} (hs : 0 ≤ step) (r : ℕ) :
    breakAt P step (r+1) - breakAt P step r ≤ step := by
  unfold breakAt
  push_cast
  rw [sub_le_iff_le_add, add_comm step, ← min_add_add_right]
  apply min_le_min
  · ring_nf
    exact le_rfl
  · linarith

theorem coordSum_event_lt_total {P : Finset Pt} (hP : Regular P) {a b : Pt}
    (ha : a ∈ P) (hb : b ∈ P) (hab : x a < x b) :
    coordSum P a (time true a b) < bandTotal P := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg := gap_ge_log_two (cap := true) hP ha hb hab
  rw [cap_gap_eq_coord] at hg
  unfold coordSum bandTotal
  linarith [(capCoord_bounds hb (time true a b)).2, (cupCoord_bounds ha (time true a b)).2]

theorem unique_band_of_breaks {z : ℝ} (u : ℕ → ℝ) (hu : Monotone u) {q : ℕ}
    (hlo : u 0 ≤ z) (hhi : z < u q) :
    ∃! r, r < q ∧ u r ≤ z ∧ z < u (r+1) := by
  have he : ∃ r, r < q ∧ u r ≤ z ∧ z < u (r+1) := by
    induction q with
    | zero => exact (hhi.not_ge hlo).elim
    | succ q ih =>
      by_cases h : z < u q
      · obtain ⟨r, hr, h₁, h₂⟩ := ih h
        exact ⟨r, hr.trans (Nat.lt_succ_self _), h₁, h₂⟩
      · exact ⟨q, Nat.lt_succ_self _, le_of_not_gt h, hhi⟩
  obtain ⟨r, hr⟩ := he
  refine ⟨r, hr, fun s hs => ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · exact (hs.2.2.not_ge ((hu h).trans hr.2.1)).elim
  · exact h
  · exact (hr.2.2.not_ge ((hu h).trans hs.2.1)).elim

def CoherentCut.rank {S : Finset Pt} (C : CoherentCut S) (a : Pt) : ℝ :=
  (S.filter (fun b => C.before b a)).card

theorem CoherentCut.before_asymm {S : Finset Pt} (C : CoherentCut S) {a b : Pt}
    (hab : C.before a b) : ¬ C.before b a := fun h => hab.1.not_gt h.2

theorem CoherentCut.rank_iff {S : Finset Pt} (C : CoherentCut S) (hS : Regular S) {a b : Pt}
    (ha : a ∈ S) (hb : b ∈ S) : C.rank a < C.rank b ↔ C.before a b := by
  have aux : ∀ a ∈ S, ∀ b ∈ S, C.before a b → C.rank a < C.rank b := by
    intro a ha b hb hab
    unfold CoherentCut.rank
    apply Nat.cast_lt.mpr
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1,
        C.before_trans hS (mem_filter.mp hc).1 hb (mem_filter.mp hc).2 hab⟩
    · intro heq
      have hh : a ∈ S.filter (fun c => C.before c b) := mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at hh
      exact C.before_irrefl a (mem_filter.mp hh).2
  refine ⟨fun h => ?_, aux a ha b hb⟩
  have hn : a ≠ b := fun e => by subst b; exact (lt_irrefl _) h
  exact (C.before_total hS ha hb hn).resolve_right (fun hh => (aux b hb a ha hh).not_gt h)

structure BandData (P S : Finset Pt) (step ell w : ℝ) : Prop where
  sub : S ⊆ P
  nonempty : S.Nonempty
  regular : Regular P
  step_pos : 0 < step
  width_pos : 0 < w
  width_lt : w < ell
  thin : ∀ b ∈ S, ∑ a ∈ S.filter (fun a => x a < x b), edgeWeight P a b ≤ Real.exp (-ell)
  width : ∀ r ≤ bandCount P step, PathWidth P S (breakAt P step r) w
  size : P.card ≤ thinningCount P ell * (binCount step w)^(bandCount P step) * S.card

theorem exists_bandData {P : Finset Pt} (hP : Regular P) (hNE : P.Nonempty) {step ell w : ℝ}
    (hs : 0 < step) (hw : 0 < w) (hwe : w < ell) :
    ∃ S, BandData P S step ell w := by
  have hD := bandTotal_nonneg hNE
  have hx : 0 < (bandTotal P+1) * Real.exp ell := mul_pos (by linarith) (Real.exp_pos ell)
  have hk : 0 < thinningCount P ell := Nat.ceil_pos.mpr hx
  have hth : bandTotal P ≤ thinningCount P ell * Real.exp (-ell) := by
    have hceil : (bandTotal P+1) * Real.exp ell ≤ thinningCount P ell := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_right hceil (Real.exp_nonneg (-ell))
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
    linarith
  obtain ⟨T, hTP, hTsize, hTthin⟩ := exists_thin_subset hP ell hk hth
  have hTNE : T.Nonempty := by
    refine card_pos.mp (Nat.pos_of_ne_zero ?_)
    intro ht
    rw [ht, mul_zero] at hTsize
    exact (card_pos.mpr hNE).not_ge hTsize
  obtain ⟨S, hST, hSsize, hSwidth⟩ := exists_width_all hTP hTNE hw (breakAt P step)
    (breakAt_zero hNE _) (breakAt_mono _ hs.le) (breakAt_incr_le P hs.le) (bandCount P step)
  have hCard : P.card ≤ thinningCount P ell * (binCount step w)^(bandCount P step) * S.card := by
    rw [mul_assoc]
    exact hTsize.trans (Nat.mul_le_mul_left _ hSsize)
  have hSNE : S.Nonempty := by
    refine card_pos.mp (Nat.pos_of_ne_zero ?_)
    intro ht
    rw [ht, mul_zero] at hCard
    exact (card_pos.mpr hNE).not_ge hCard
  refine ⟨S, ⟨hST.trans hTP, hSNE, hP, hs, hw, hwe, ?_, hSwidth, hCard⟩⟩
  intro b hb
  refine le_trans ?_ (hTthin b (hST hb))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Real.exp_nonneg _)
  intro a ha
  exact mem_filter.mpr ⟨hST (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

theorem BandData.regularS {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) :
    Regular S :=
  ⟨fun _ ha _ hb h => d.regular.inj (d.sub ha) (d.sub hb) h,
    fun a ha b hb c hc => d.regular.neq a (d.sub ha) b (d.sub hb) c (d.sub hc)⟩

theorem BandData.gap_lower {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    ell ≤ minGap P a b :=
  thin_gap_lower d.thin ha hb hab

def BandData.cut {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : ℕ) (hr : r ≤ bandCount P step) : CoherentCut S :=
  pathCut d.sub (breakAt P step r) w (fun a ha b hb _ => d.width r hr a ha b hb)
    (fun _ ha _ hb hab => d.width_lt.trans_le (d.gap_lower ha hb hab))

def BandData.rank {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : ℕ) (a : Pt) : ℝ :=
  if hr : r ≤ bandCount P step then (d.cut r hr).rank a else 0

theorem BandData.rank_rev_iff {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {r : ℕ} (hr : r ≤ bandCount P step) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    d.rank r b < d.rank r a ↔ coordSum P a (time true a b) < breakAt P step r := by
  simp only [BandData.rank, dite_eq_left hr]
  rw [(d.cut r hr).rank_iff d.regularS hb ha]
  exact pathCut_reverses d.sub _ _ _ _ ha hb hab

theorem BandData.rank_forward_iff {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {r : ℕ} (hr : r ≤ bandCount P step) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    d.rank r a < d.rank r b ↔ breakAt P step r ≤ coordSum P a (time true a b) := by
  have h := d.rank_rev_iff hr ha hb hab
  have ht : d.rank r a < d.rank r b ∨ d.rank r b < d.rank r a := by
    simp only [BandData.rank, dite_eq_left hr]
    rcases (d.cut r hr).before_total d.regularS ha hb (ne_of_apply_ne x hab.ne) with ht | ht
    · exact Or.inl (((d.cut r hr).rank_iff d.regularS ha hb).mpr ht)
    · exact Or.inr (((d.cut r hr).rank_iff d.regularS hb ha).mpr ht)
  exact ⟨fun h' => le_of_not_gt fun ht' => h'.not_gt (h.mpr ht'),
    fun h' => ht.resolve_right fun ht' => h'.not_gt (h.mp ht')⟩

theorem BandData.event_iff_ranks {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {r : ℕ} (hr : r < bandCount P step) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    OnBand P (breakAt P step r) (breakAt P step (r+1)) a b ↔
      d.rank r a < d.rank r b ∧ d.rank (r+1) b < d.rank (r+1) a := by
  rw [d.rank_forward_iff hr.le ha hb hab, d.rank_rev_iff hr ha hb hab]
  exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩

theorem BandData.unique_band {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    ∃! r, r < bandCount P step ∧ OnBand P (breakAt P step r) (breakAt P step (r+1)) a b := by
  have hlo : breakAt P step 0 ≤ coordSum P a (time true a b) := by
    rw [breakAt_zero (d.nonempty.mono d.sub)]
    exact add_nonneg (capCoord_bounds (d.sub ha) _).1 (cupCoord_bounds (d.sub ha) _).1
  have hhi : coordSum P a (time true a b) < breakAt P step (bandCount P step) := by
    rw [breakAt_end P d.step_pos]
    exact coordSum_event_lt_total d.regular (d.sub ha) (d.sub hb) hab
  have he := unique_band_of_breaks (breakAt P step) (breakAt_mono P d.step_pos.le) hlo hhi
  simpa [OnBand, hab] using he

end Erdos838
