import Conjectures.Goldbach.KcTargetThm12Existence.StoreMarkScales
import Conjectures.Goldbach.KcTargetThm12Existence.ChangedInterval
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapFrame
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapMultiplicity

open Finset ChowlaRUON ChowlaRMC Classical
open KCSevenOverlap
open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

variable (P : MomentParams)

private theorem active_label_difference {a b : ℕ} (ha : a ∈ P.active) (hb : b ∈ P.active) :
    |(a : ℝ) - (b : ℝ)| ≤ 3 * P.Y := by
  have h₁ := mem_Icc.mp (mem_filter.mp ha).1
  have h₂ := mem_Icc.mp (mem_filter.mp hb).1
  have haLo : (P.Y : ℝ) ≤ a := by exact_mod_cast h₁.1
  have haHi : (a : ℝ) ≤ 4 * P.Y := by exact_mod_cast h₁.2
  have hbLo : (P.Y : ℝ) ≤ b := by exact_mod_cast h₂.1
  have hbHi : (b : ℝ) ≤ 4 * P.Y := by exact_mod_cast h₂.2
  rw [abs_le]
  constructor <;> linarith only [haLo, haHi, hbLo, hbHi]

private theorem live_store_det {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (hH : 4 ≤ P.H) (hlive : P.liveInBlock m n r v) :
    det r.1.1.val.1 v.val.1 = (r.2.val : ℤ) *
      ((incoming r.1.1.val v.val : ℤ) - (departing r.1.1.val v.val : ℤ)) := by
  have h := P.allowed_arithmetic hH r.1.1.property v.property hlive.2.1
  have hraw := hlive.2.2.1
  unfold rawDet at hraw
  change det r.1.1.val.1 v.val.1 = (v.val.2 : ℤ) - (r.1.1.val.2 : ℤ) at hraw
  have hcol : (v.val.2 : ℤ) =
      (incoming r.1.1.val v.val : ℤ) * (divisor r.1.1.val v.val : ℤ) := by exact_mod_cast h.2.2.2.1
  have hrow : (r.1.1.val.2 : ℤ) =
      (departing r.1.1.val v.val : ℤ) * (divisor r.1.1.val v.val : ℤ) := by exact_mod_cast h.2.2.2.2
  have hd : (r.2.val : ℤ) = (divisor r.1.1.val v.val : ℤ) := by exact_mod_cast hlive.1
  linear_combination hraw + hcol - hrow -
    ((incoming r.1.1.val v.val : ℤ) - (departing r.1.1.val v.val : ℤ)) * hd

private theorem live_store_strip (v : P.states) :
    1 ≤ P.s * tau P.r v.val.1 ∧ P.s * tau P.r v.val.1 ≤ 16 :=
  ⟨(mem_filter.mp (P.state_props v.property).2.2.1).2.2.1,
    (mem_filter.mp (P.state_props v.property).2.2.1).2.2.2.1⟩

/-- Coordinates of an actual overlap in the frame of the fixed first row. -/
theorem store_pair_frame_data {m : ℕ} {n : P.Memory} {r r' : P.StoreRow} {v : P.states}
    (hH : 4 ≤ P.H) (hs : 0 < P.s)
    (hr : P.liveInBlock m n r v) (hr' : P.liveInBlock m n r' v)
    (h : StorePairLabels.Split P (P.storePairLabels r r' v)) :
    let L := P.storePairLabels r r' v
    let w := r.1.1.val.1
    let z := r'.1.1.val.1
    let x := coord w v.val.1
    let j := coord w z
    let u := frameHeight w z (L.g : ℤ)
    let α := -(L.d : ℝ) * rrel P.r w
    |(L.b : ℝ) - (L.e' : ℝ) * (L.s : ℝ)| ≤ 3 * P.Y ∧
    ((1 / 16 : ℝ) ≤ (x : ℝ) + ((L.b : ℝ) - (L.e' : ℝ) * (L.s : ℝ)) * α ∧
      (x : ℝ) + ((L.b : ℝ) - (L.e' : ℝ) * (L.s : ℝ)) * α ≤ 16) ∧
    |(j : ℝ) + (u : ℝ) * (α / (L.e : ℝ))| ≤ 16 ∧ |(u : ℝ)| ≤ 144 * (L.e : ℝ) * P.Y ∧
    IsCoprime x ((L.e : ℤ) * ((L.b : ℤ) - (L.e' : ℤ) * (L.s : ℤ))) ∧
    j * (L.e : ℤ) * ((L.b : ℤ) - (L.e' : ℤ) * (L.s : ℤ)) - u * x =
      (L.e' : ℤ) * ((L.b' : ℤ) - (L.e : ℤ) * (L.s : ℤ)) := by
  dsimp only
  let L := P.storePairLabels r r' v
  let w := r.1.1.val.1
  let z := r'.1.1.val.1
  let x := coord w v.val.1
  let j := coord w z
  let u := frameHeight w z (L.g : ℤ)
  let α : ℝ := -(L.d : ℝ) * rrel P.r w
  have hw := (P.state_props r.1.1.property).1
  have hv := (P.state_props v.property).1
  have hz := (P.state_props r'.1.1.property).1
  have hwr := P.live_store_strip r.1.1
  have hvr := P.live_store_strip v
  have hzr := P.live_store_strip r'.1.1
  have hW : det w v.val.1 = (L.d : ℤ) * ((L.a : ℤ) - (L.b : ℤ)) := P.live_store_det hH hr
  have hZ : det z v.val.1 = (L.d' : ℤ) * ((L.a' : ℤ) - (L.b' : ℤ)) := P.live_store_det hH hr'
  have h₁ : det w v.val.1 = -(L.g : ℤ) * ((L.e : ℤ) * ((L.b : ℤ) - (L.e' : ℤ) * (L.s : ℤ))) := by
    rw [hW, h.d_eq, h.a_eq]
    push_cast
    ring
  have h₂ : det z v.val.1 = -(L.g : ℤ) * ((L.e' : ℤ) * ((L.b' : ℤ) - (L.e : ℤ) * (L.s : ℤ))) := by
    rw [hZ, h.d'_eq, h.a'_eq]
    push_cast
    ring
  have hgZ : (0 : ℤ) < (L.g : ℤ) := by exact_mod_cast h.g_pos
  obtain ⟨hu, _, hcop, hδ⟩ := changed_coordinates hw hv hz hgZ.ne' h₁ h₂
  change det w z = -(L.g : ℤ) * u at hu
  have h₁' : |(det w v.val.1 : ℝ)| ≤ 3 * (L.g : ℝ) * (L.e : ℝ) * P.Y := by
    rw [hW, Int.cast_mul, Int.cast_sub, abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (L.d : ℝ) * (3 * P.Y) :=
        mul_le_mul_of_nonneg_left (P.active_label_difference h.a_active h.b_active) (Nat.cast_nonneg _)
      _ = _ := by rw [h.d_eq, Nat.cast_mul]; ring
  have h₂' : |(det z v.val.1 : ℝ)| ≤ 3 * (L.g : ℝ) * (L.e' : ℝ) * P.Y := by
    rw [hZ, Int.cast_mul, Int.cast_sub, abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (L.d' : ℝ) * (3 * P.Y) :=
        mul_le_mul_of_nonneg_left (P.active_label_difference h.a'_active h.b'_active) (Nat.cast_nonneg _)
      _ = _ := by rw [h.d'_eq, Nat.cast_mul]; ring
  have hu' : |(u : ℝ)| ≤ 144 * (L.e : ℝ) * P.Y := by
    have hu₀ := overlap_det_bound (Nat.cast_nonneg P.Y) (Nat.cast_nonneg L.e)
      (Nat.cast_nonneg L.e') hgZ hwr.1 hwr.2 hvr.1 hzr.1 hzr.2 h₁' h₂' hu
    have he' : (L.e' : ℝ) ≤ 2 * (L.e : ℝ) := by exact_mod_cast h.e_upper.le
    refine hu₀.trans ?_
    calc
      _ ≤ 48 * (P.Y : ℝ) * (3 * (L.e : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [he']) (by positivity)
      _ = _ := by ring
  have hb : |(L.b : ℝ) - (L.e' : ℝ) * (L.s : ℝ)| ≤ 3 * P.Y := by
    rw [← Nat.cast_mul, ← h.a_eq]
    exact P.active_label_difference h.b_active h.a_active
  have hdR : (L.d : ℝ) = (L.g : ℝ) * (L.e : ℝ) := by exact_mod_cast h.d_eq
  have hτvEq :
      ((coord w v.val.1 : ℤ) : ℝ) + (det w v.val.1 : ℝ) * rrel P.r w =
        (x : ℝ) + ((L.b : ℝ) - (L.e' : ℝ) * (L.s : ℝ)) * α := by
    rw [h₁]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_natCast, α, x]
    rw [hdR]
    ring
  have hτv' := tau_ratio hw hs hwr.1 hwr.2 hvr.1 hvr.2
  rw [hτvEq] at hτv'
  have hτz := tau_ratio hw hs hwr.1 hwr.2 hzr.1 hzr.2
  have hePos : (0 : ℝ) < (L.e : ℝ) := by exact_mod_cast zero_lt_one.trans h.e_one_lt
  have hα : α / (L.e : ℝ) = -(L.g : ℝ) * rrel P.r w := by
    dsimp only [α]
    rw [hdR]
    field_simp
  have hτzEq :
      ((coord w z : ℤ) : ℝ) + (det w z : ℝ) * rrel P.r w =
        (j : ℝ) + (u : ℝ) * (α / (L.e : ℝ)) := by
    rw [hu, hα]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, j]
    ring
  rw [hτzEq] at hτz
  have hτz' : |(j : ℝ) + (u : ℝ) * (α / (L.e : ℝ))| ≤ 16 := by
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans hτz.1)]
    exact hτz.2
  exact ⟨hb, hτv', hτz', hu', Int.isCoprime_iff_gcd_eq_one.mpr hcop, hδ⟩

/-- The changed-top part of C.4 for the real store blocks, including the
multiplicity of the projection to triples. The two final frame inputs express
the strong test in the sign convention of the frame and its fixed memory line. -/
theorem exists_store_changed_top_bound :
    ∃ Y₀ C : ℝ, 1 ≤ Y₀ ∧ 0 < C ∧
    ∀ (P : MomentParams) (m : ℕ) (n : P.Memory) (r : P.StoreRow)
      (S : Finset (P.states × P.StoreRow)) (B E t : ℕ),
      Y₀ ≤ (P.Y : ℝ) → 4 ≤ P.H → 0 < P.s → 1 < E →
      P.Jp.erase t ⊆ range t → 0 ≤ P.lam 1 →
      (∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2)) →
      t ∈ P.storeChangedIndices E →
      (∀ a ∈ S, P.liveInBlock m n r a.1 ∧ P.liveInBlock m n a.2 a.1 ∧
        (P.storePairLabels r a.2 a.1).b' = B ∧ (P.storePairLabels r a.2 a.1).e = E) →
      (let α := -(r.2.val : ℝ) * rrel P.r r.1.1.val.1
       ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ (P.Y : ℝ) ^ (49 / 100 : ℝ) →
         (P.Y : ℝ) ^ (-51 / 100 : ℝ) < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) →
      (let p' := factors P.lam P.H P.Jp B t
       ∃ γ₁ γ₂ : ZMod p', (γ₁ ≠ 0 ∨ γ₂ ≠ 0) ∧ ∀ a ∈ S,
         γ₁ * (coord r.1.1.val.1 a.2.1.1.val.1 : ZMod p') +
           γ₂ * (frameHeight r.1.1.val.1 a.2.1.1.val.1 ((r.2.val / E : ℕ) : ℤ) : ZMod p') = 0) →
      (S.card : ℝ) ≤ C * (P.Y : ℝ) ^ (199 / 200 : ℝ) := by
  classical
  obtain ⟨Y₀, K, hY₀, hK, hChanged⟩ :=
    KcChangedInterval.exists_changed_interval_bound (ℤ × ℤ × ℤ)
  refine ⟨Y₀, 33 * K, hY₀, by positivity, ?_⟩
  intro P m n r S B E t hY hH hs hE hLower hLam hStep ht hS hStrong hLine
  obtain hEmpty | ⟨a₀, ha₀⟩ := S.eq_empty_or_nonempty
  · rw [hEmpty, card_empty, Nat.cast_zero]
    positivity
  let Pair := P.states × P.StoreRow
  let L (a : Pair) := P.storePairLabels r a.2 a.1
  let w := r.1.1.val.1
  let b := r.1.1.val.2 / r.2.val
  let g := r.2.val / E
  let pe := P.storeSelectedMark E t
  let p' := factors P.lam P.H P.Jp B t
  let α := -(r.2.val : ℝ) * rrel P.r w
  let triple (a : Pair) := (((L a).s : ℤ), ((L a).e' : ℤ), coord w a.1.val.1)
  let triples := S.image triple
  have hY₁ : 1 ≤ P.Y := by exact_mod_cast hY₀.trans hY
  have hEpos : 0 < E := zero_lt_one.trans hE
  have hEeq (a : Pair) (ha : a ∈ S) : (L a).e = E := (hS a ha).2.2.2
  have hBeq (a : Pair) (ha : a ∈ S) : (L a).b' = B := (hS a ha).2.2.1
  have hbeq (a : Pair) (ha : a ∈ S) : (L a).b = b := by
    change r.1.1.val.2 / divisor r.1.1.val a.1.val = r.1.1.val.2 / r.2.val
    rw [← (hS a ha).1.1]
  have hsplit (a : Pair) (ha : a ∈ S) : StorePairLabels.Split P (L a) := by
    obtain ⟨hLive, hLive', _, _⟩ := hS a ha
    unfold liveInBlock at hLive hLive'
    have hdpos : 0 < r.2.val := hLive.1.symm ▸
      Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (P.state_props r.1.1.property).2.1)
    have hne : r.2.val ≠ a.2.2.val := by
      intro heq
      have h1 : (L a).e = 1 := by
        change r.2.val / r.2.val.gcd a.2.2.val = 1
        rw [← heq, Nat.gcd_self, Nat.div_self hdpos]
      exact hE.ne' ((hEeq a ha).symm.trans h1)
    have hr : P.storeBlock m n r a.1 ≠ 0 := by
      rw [storeBlock, ite_eq_left hLive]
      exact one_ne_zero
    have hr' : P.storeBlock m n a.2 a.1 ≠ 0 := by
      rw [storeBlock, ite_eq_left hLive']
      exact one_ne_zero
    exact P.storePairLabels_split hH hne hr hr'
  have hgeq (a : Pair) (ha : a ∈ S) : (L a).g = g := by
    change (L a).g = (L a).d / E
    rw [(hsplit a ha).d_eq, hEeq a ha, Nat.mul_div_cancel _ hEpos]
  have htop := StorePairLabels.changed_top P (hsplit a₀ ha₀) hH t hLower hY₁ hLam hStep
    (by rw [hEeq a₀ ha₀]; exact ht)
  have hpeMark : inIntP P.lam P.H t pe := by simpa only [pe, hEeq a₀ ha₀] using htop.pe_mark
  have hp'Mark : inIntP P.lam P.H t p' := by
    simpa only [p', StorePairLabels.rightDepartureFactor, hBeq a₀ ha₀] using htop.p'_mark
  have hQsq : Squarefree (E * p') := by
    simpa only [p', hEeq a₀ ha₀, StorePairLabels.rightDepartureFactor, hBeq a₀ ha₀] using htop.modulus_squarefree
  have hframe (a : Pair) (ha : a ∈ S) := P.store_pair_frame_data hH hs (hS a ha).1 (hS a ha).2.1 (hsplit a ha)
  obtain ⟨γ₁, γ₂, hγ, hγLine⟩ := hLine
  let rep (z : ℤ × ℤ × ℤ) : Pair := if hz : z ∈ triples then (mem_image.mp hz).choose else a₀
  have hrep (z : ℤ × ℤ × ℤ) (hz : z ∈ triples) : rep z ∈ S ∧ triple (rep z) = z := by
    simpa only [rep, dite_eq_left hz] using (mem_image.mp hz).choose_spec
  have hrep₁ (z : ℤ × ℤ × ℤ) (hz : z ∈ triples) : ((L (rep z)).s : ℤ) = z.1 :=
    congrArg (fun z : ℤ × ℤ × ℤ => z.1) (hrep z hz).2
  have hrep₂ (z : ℤ × ℤ × ℤ) (hz : z ∈ triples) : ((L (rep z)).e' : ℤ) = z.2.1 :=
    congrArg (fun z : ℤ × ℤ × ℤ => z.2.1) (hrep z hz).2
  have hrep₃ (z : ℤ × ℤ × ℤ) (hz : z ∈ triples) : coord w (rep z).1.val.1 = z.2.2 :=
    congrArg (fun z : ℤ × ℤ × ℤ => z.2.2) (hrep z hz).2
  let F : KcChangedInterval.ChangedIntervalData (ℤ × ℤ × ℤ) := {
    points := triples
    s := fun z => z.1
    ep := fun z => z.2.1
    x := fun z => z.2.2
    j := fun z => coord w (rep z).2.1.1.val.1
    u := fun z => frameHeight w (rep z).2.1.1.val.1 (g : ℤ)
    Y := P.Y
    α := α
    e := E
    pe := pe
    p' := p'
    b := b
    b' := B
    γ₁ := γ₁
    γ₂ := γ₂
    he := hEpos
    hee := by simpa only [hEeq a₀ ha₀] using htop.e_upper
    hpp := by simpa only [p', StorePairLabels.rightDepartureFactor, hBeq a₀ ha₀] using htop.p'_upper
    hpe := hpeMark.1
    hp' := hp'Mark.1
    hpeLarge := by simpa only [pe, hEeq a₀ ha₀] using htop.pe_large
    hp'Large := by simpa only [p', StorePairLabels.rightDepartureFactor, hBeq a₀ ha₀] using htop.p'_large
    hped := by simpa only [pe, hEeq a₀ ha₀] using htop.pe_divides_e
    hp'd := by
      have hh : p' ∣ B := by
        simpa only [p', StorePairLabels.rightDepartureFactor, hBeq a₀ ha₀] using htop.p'_divides_b'
      exact_mod_cast hh
    hpeb := by
      have hh : ¬ pe ∣ B := by
        simpa only [pe, hEeq a₀ ha₀, hBeq a₀ ha₀] using htop.pe_not_divides_b'
      exact_mod_cast hh
    hp'e := by
      have hh : ¬ p' ∣ E := by
        simpa only [p', StorePairLabels.rightDepartureFactor, hEeq a₀ ha₀, hBeq a₀ ha₀] using htop.p'_not_divides_e
      exact_mod_cast hh
    hsq := hQsq
    hstrong := hStrong
    hγ := hγ
    hframe := fun z hz => hγLine (rep z) (hrep z hz).1
    hinj := fun _ _ _ _ heq => heq
    hs := by
      intro z hz
      have hz' := (hrep z hz).1
      have hpos : (1 : ℤ) ≤ ((L (rep z)).s : ℤ) := by
        exact_mod_cast (hsplit (rep z) hz').s_pos
      have hup := (hsplit (rep z) hz').s_upper
      rw [hEeq (rep z) hz'] at hup
      refine ⟨(hrep₁ z hz) ▸ hpos, ?_⟩
      rw [← hrep₁ z hz, Int.cast_natCast]
      exact hup
    hep := by
      intro z hz
      have hz' := (hrep z hz).1
      have hpos : (1 : ℤ) ≤ ((L (rep z)).e' : ℤ) := by
        exact_mod_cast (hsplit (rep z) hz').e'_pos
      have hup : (L (rep z)).e' ≤ 2 * E := by
        rw [← hEeq (rep z) hz']
        exact (hsplit (rep z) hz').e_upper.le
      refine ⟨(hrep₂ z hz) ▸ hpos, ?_⟩
      rw [← hrep₂ z hz, Int.cast_natCast]
      exact_mod_cast hup
    hbe := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hrep₁ z hz, ← hrep₂ z hz, Int.cast_natCast, Int.cast_natCast, ← hbeq (rep z) hz']
      exact (hframe (rep z) hz').1
    hv := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hrep₁ z hz, ← hrep₂ z hz, ← hrep₃ z hz, Int.cast_natCast, Int.cast_natCast, ← hbeq (rep z) hz']
      exact (hframe (rep z) hz').2.1
    hz := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hEeq (rep z) hz', ← hgeq (rep z) hz']
      exact (hframe (rep z) hz').2.2.1
    hu := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hEeq (rep z) hz', ← hgeq (rep z) hz']
      exact (hframe (rep z) hz').2.2.2.1
    hcop := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hrep₁ z hz, ← hrep₂ z hz, ← hrep₃ z hz, ← hbeq (rep z) hz', ← hEeq (rep z) hz']
      exact (hframe (rep z) hz').2.2.2.2.1
    hdet := by
      intro z hz
      have hz' := (hrep z hz).1
      rw [← hrep₁ z hz, ← hrep₂ z hz, ← hrep₃ z hz, ← hbeq (rep z) hz',
        ← hEeq (rep z) hz', ← hBeq (rep z) hz', ← hgeq (rep z) hz']
      exact (hframe (rep z) hz').2.2.2.2.2 }
  have hF : (triples.card : ℝ) ≤ K * (P.Y : ℝ) ^ (1 - 1 / 200 : ℝ) := hChanged F hY
  have hmult : S.card ≤ 33 * triples.card := by
    refine card_le_mul_card_image S 33 ?_
    intro z _
    let c₁ : ℕ := g * E * z.2.1.toNat * z.1.toNat
    let c₂ : ℕ := B * (g * z.2.1.toNat)
    apply P.coordinate_fiber_card n r hs _ c₁ c₂ z.2.2
    intro a ha
    obtain ⟨haS, haZ⟩ := mem_filter.mp ha
    obtain ⟨hlive, hlive', _, _⟩ := hS a haS
    have h₁ : (L a).s = z.1.toNat := by rw [← haZ]; simp [triple]
    have h₂ : (L a).e' = z.2.1.toNat := by rw [← haZ]; simp [triple]
    have h₃ : coord w a.1.val.1 = z.2.2 := congrArg (fun u : ℤ × ℤ × ℤ => u.2.2) haZ
    refine ⟨hlive, hlive', ?_, ?_, h₃⟩
    · change (L a).col = c₁
      rw [(hsplit a haS).col_eq, hgeq a haS, hEeq a haS, h₁, h₂]
    · have har := P.allowed_arithmetic hH a.2.1.1.property a.1.property hlive'.2.1
      have hc : a.2.1.1.val.2 = (L a).b' * (L a).d' := by
        change a.2.1.1.val.2 = departing a.2.1.1.val a.1.val * a.2.2.val
        rw [hlive'.1]
        exact har.2.2.2.2
      rw [hc, (hsplit a haS).d'_eq, hgeq a haS, hBeq a haS, h₂]
  calc
    (S.card : ℝ) ≤ 33 * (triples.card : ℝ) := by exact_mod_cast hmult
    _ ≤ 33 * (K * (P.Y : ℝ) ^ (1 - 1 / 200 : ℝ)) := mul_le_mul_of_nonneg_left hF (by norm_num)
    _ = _ := by rw [show (1 - 1 / 200 : ℝ) = 199 / 200 by norm_num]; ring


end

end KcThm26.CM.MomentParams
