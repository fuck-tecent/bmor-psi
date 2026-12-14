import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiEstimates
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISpinAlpha
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2g

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.Pod4

open scoped BigOperators Classical
open WeightedJacobi
noncomputable section

/-! Upper divisors in the fixed-z sum. The polar cells keep the radial and
angular restrictions in precisely the form needed by the alpha spin bound. -/

variable {X M J Q z₀ H : ℕ} {α : ℕ → ℝ} {x y w : GaussianInt}

def Radius (M : ℕ) := Nat.sqrt (2 * M) + 1

def Angle (w : GaussianInt) := Complex.arg (gToComplex w)

def RingIndex (M J : ℕ) (w : GaussianInt) :=
  ⌊‖gToComplex w‖ * J / (Radius M : ℝ)⌋₊

def Arc (J : ℕ) (w : GaussianInt) := ⌊(Angle w + 4) * J⌋₊

abbrev Label (Q : ℕ) := ℕ × ℕ × ZMod Q × ZMod Q

def Key (M J Q : ℕ) (w : GaussianInt) : Label Q :=
  (RingIndex M J w, Arc J w, w.re, w.im)

def Keys (J Q : ℕ) [NeZero Q] : Finset (Label Q) :=
  Finset.range J ×ˢ Finset.range (8 * J) ×ˢ Finset.univ ×ˢ Finset.univ

private lemma NormSquare (w : GaussianInt) :
    ‖gToComplex w‖ ^ 2 = (w.norm.natAbs : ℝ) := by
  have hn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
  rw [Nat.cast_natAbs, abs_of_nonneg hn, gnorm_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [gToComplex]
  push_cast
  ring

private lemma NormBounds (hw : w ∈ primaryPrimitiveSet M) :
    M ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ 2 * M := by
  obtain ⟨ha, hb, _⟩ := mem_primaryPrimitiveSet_iff.mp hw
  omega

private lemma NormRadius (hw : w ∈ primaryPrimitiveSet M) :
    ‖gToComplex w‖ < (Radius M : ℝ) := by
  have ht : w.norm.natAbs < Radius M ^ 2 :=
    lt_of_le_of_lt (NormBounds hw).2 (by rw [pow_two]; exact Nat.lt_succ_sqrt _)
  have h : ‖gToComplex w‖ ^ 2 < (Radius M : ℝ) ^ 2 := by
    rw [NormSquare]
    exact_mod_cast ht
  nlinarith [Nat.cast_nonneg (α := ℝ) (Radius M)]

private lemma AngleBounds (w : GaussianInt) : 0 < Angle w + 4 ∧ Angle w + 4 < 8 := by
  unfold Angle
  constructor <;> linarith [Real.pi_lt_four, Complex.neg_pi_lt_arg (gToComplex w),
    Complex.arg_le_pi (gToComplex w)]

private lemma KeyMem [NeZero Q] (hj : 1 ≤ J) (hw : w ∈ primaryPrimitiveSet M) :
    Key M J Q w ∈ Keys J Q := by
  have hj' : (0 : ℝ) < J := by exact_mod_cast hj
  have hl : (0 : ℝ) < Radius M := by unfold Radius; positivity
  simp only [Keys, Key, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_self,
    and_true, RingIndex, Arc]
  constructor
  · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hl, mul_comm (J : ℝ)]
    exact mul_lt_mul_of_pos_right (NormRadius hw) hj'
  · rw [Nat.floor_lt (mul_nonneg (AngleBounds w).1.le hj'.le)]
    push_cast
    exact mul_lt_mul_of_pos_right (AngleBounds w).2 hj'

private lemma BinClose {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < L)
    (hj : 1 ≤ J) (h : ⌊a * J / L⌋₊ = ⌊b * J / L⌋₊) :
    |a - b| ≤ L / J := by
  have h₁ := Nat.floor_le (show 0 ≤ a * J / L by positivity)
  have h₂ := Nat.lt_floor_add_one (a * J / L)
  rw [h] at h₁ h₂
  have h₃ := Nat.floor_le (show 0 ≤ b * J / L by positivity)
  have h₄ := Nat.lt_floor_add_one (b * J / L)
  have hj' : (0 : ℝ) < J := by exact_mod_cast hj
  rw [abs_le, ← neg_div, div_le_iff₀ hj', le_div_iff₀ hj']
  constructor <;> linarith only [(le_div_iff₀ hl).mp h₁, (div_lt_iff₀ hl).mp h₂,
    (le_div_iff₀ hl).mp h₃, (div_lt_iff₀ hl).mp h₄]

def Width (M J : ℕ) : ℝ := 2 * ((Radius M : ℝ) / J)

lemma CellClose (hj : 1 ≤ J) (hx : x ∈ primaryPrimitiveSet M)
    (he : Key M J Q x = Key M J Q y) :
    |(x.re : ℝ) - y.re| ≤ Width M J ∧ |(x.im : ℝ) - y.im| ≤ Width M J := by
  have hl : (0 : ℝ) < Radius M := by unfold Radius; positivity
  have hr := BinClose (norm_nonneg (gToComplex x)) (norm_nonneg (gToComplex y)) hl hj
    (congrArg Prod.fst he)
  have ha := BinClose (AngleBounds x).1.le (AngleBounds y).1.le zero_lt_one hj
    (by simpa only [div_one, Arc] using (show Arc J x = Arc J y from congrArg (·.2.1) he))
  rw [add_sub_add_right_eq_sub] at ha
  have h (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) (hf' : ∀ s t, |f s - f t| ≤ |s - t|) :
      |‖gToComplex x‖ * f (Angle x) - ‖gToComplex y‖ * f (Angle y)| ≤ Width M J := by
    rw [show ‖gToComplex x‖ * f (Angle x) - ‖gToComplex y‖ * f (Angle y) =
      ‖gToComplex x‖ * (f (Angle x) - f (Angle y)) +
        (‖gToComplex x‖ - ‖gToComplex y‖) * f (Angle y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    refine (add_le_add (mul_le_mul (NormRadius hx).le ((hf' _ _).trans ha)
      (abs_nonneg _) hl.le) (mul_le_mul hr (hf _) (abs_nonneg _) (by positivity))).trans_eq ?_
    unfold Width
    ring
  constructor
  · have hh := h Real.cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le
    simp only [Angle, Complex.norm_mul_cos_arg] at hh
    exact hh
  · have hh := h Real.sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le
    simp only [Angle, Complex.norm_mul_sin_arg] at hh
    exact hh


def SectorBound (M : ℕ) (α : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ {A B Q : ℕ} {a b : ℤ} {u v : ℝ}, M ≤ A → A ≤ B → B ≤ 2 * M → 1 ≤ Q →
    ‖∑ w ∈ (primaryPrimitiveSet M).filter (fun w => A ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ B),
        (α w.norm.natAbs : ℂ) * gSpinCS Q a b u v w‖ ≤
      C * (Q : ℝ) ^ 4 * M * (M : ℝ) ^ (-(1 : ℝ) / 5000)

theorem AlphaSectors :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 100000 ≤ X₀ ∧
      ∀ {X M : ℕ} {α : ℕ → ℝ}, X₀ ≤ X →
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
        TypeIIAlphaSpec X M α → SectorBound M α C := by
  obtain ⟨C, N, hc, hn, h⟩ := typeIIAlphaSpec_spin_congr_sector_bound
  exact ⟨C, N, hc, hn, by
    intro X M α hx hl hu hα A B Q a b u v ha hab hb hq
    exact h hx hl hu ha hab hb hq hα⟩

private lemma RingMono (h : x.norm.natAbs ≤ y.norm.natAbs) :
    RingIndex M J x ≤ RingIndex M J y := by
  have hs : ‖gToComplex x‖ ^ 2 ≤ ‖gToComplex y‖ ^ 2 := by
    rw [NormSquare, NormSquare]
    exact_mod_cast h
  have hn : ‖gToComplex x‖ ≤ ‖gToComplex y‖ := by nlinarith [norm_nonneg (gToComplex y)]
  unfold RingIndex
  apply Nat.floor_mono
  gcongr

private lemma ArcMono (h : Angle x ≤ Angle y) : Arc J x ≤ Arc J y := by
  unfold Arc
  apply Nat.floor_mono
  gcongr

def SpinTerm (α : ℕ → ℝ) (y : GaussianInt) : ℝ := α y.norm.natAbs * (gSpin y : ℝ)

def CellCost (M Q : ℕ) (C : ℝ) :=
  C * (Q : ℝ) ^ 4 * M * (M : ℝ) ^ (-(1 : ℝ) / 5000)

set_option maxHeartbeats 600000 in
lemma CellBound {C : ℝ} (hc : 0 < C) (h : SectorBound M α C) (hq : 1 ≤ Q)
    (k : Label Q) :
    |∑ w ∈ (primaryPrimitiveSet M).filter (fun w => Key M J Q w = k), SpinTerm α w| ≤
      CellCost M Q C := by
  let S := (primaryPrimitiveSet M).filter (fun w => Key M J Q w = k)
  change |∑ w ∈ S, SpinTerm α w| ≤ _
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, abs_zero]
    unfold CellCost
    positivity
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image S (fun w => w.norm.natAbs) hs
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image S (fun w => w.norm.natAbs) hs
  obtain ⟨u, hu, humin⟩ := Finset.exists_min_image S Angle hs
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image S Angle hs
  have hk {w} (hw : w ∈ S) := (Finset.mem_filter.mp hw).2
  have hi {w} (hw : w ∈ S) : RingIndex M J w = k.1 := congrArg Prod.fst (hk hw)
  have hj {w} (hw : w ∈ S) : Arc J w = k.2.1 := congrArg (·.2.1) (hk hw)
  have ht := h (a := a.re) (b := a.im) (u := Angle u) (v := Angle v)
    (NormBounds (Finset.mem_filter.mp ha).1).1 (hamin b hb)
    (NormBounds (Finset.mem_filter.mp hb).1).2 hq
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  let T := (primaryPrimitiveSet M).filter fun w =>
    a.norm.natAbs ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ b.norm.natAbs
  have he : S = T.filter (fun w =>
      (Q : ℤ) ∣ w.re - a.re ∧ (Q : ℤ) ∣ w.im - a.im ∧ Angle u ≤ Angle w ∧ Angle w ≤ Angle v) := by
    ext w
    constructor
    · intro hw
      have he' := (hk ha).trans (hk hw).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        hamin w hw, hbmax w hw⟩, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp
        (congrArg (·.2.2.1) he'), (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp
        (congrArg (·.2.2.2) he'), humin w hw, hvmax w hw⟩
    · intro hw
      obtain ⟨ht', hr, him, hlo, hhi⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw', hw₁, hw₂⟩ := Finset.mem_filter.mp ht'
      refine Finset.mem_filter.mpr ⟨hw', ?_⟩
      have hrw : RingIndex M J w = RingIndex M J a :=
        le_antisymm ((RingMono hw₂).trans_eq ((hi hb).trans (hi ha).symm)) (RingMono hw₁)
      have haw : Arc J w = Arc J a := le_antisymm
        ((ArcMono hhi).trans_eq ((hj hv).trans (hj ha).symm))
        (((hj ha).trans (hj hu).symm).trans_le (ArcMono hlo))
      refine Eq.trans ?_ (hk ha)
      unfold Key
      rw [hrw, haw, ← (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mpr hr,
        ← (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mpr him]
  rw [he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [SpinTerm, gSpinCS, Angle, Complex.ofReal_mul, Complex.ofReal_intCast]
  split <;> rename_i hw <;> simp only [hw, ↓reduceIte, mul_zero, and_self]


def Strip (M J : ℕ) (a b c : ℝ) :=
  (primaryPrimitiveSet M).filter fun w =>
    |a * w.re + b * w.im - c| ≤ (|a| + |b|) * Width M J

def Stride (M J : ℕ) := ⌊4 * Width M J⌋₊ + 1

def StripCost (M J : ℕ) := (2 * Nat.sqrt (2 * M) + 1) * Stride M J

private lemma CoordinateUnique {a b c : ℝ} (ha : 0 < |a|) (hb : |b| ≤ |a|)
    {i k l : ℤ} (hmod : (i : ZMod (Stride M J)) = k)
    (hi : |a * i + b * l - c| ≤ (|a| + |b|) * Width M J)
    (hk : |a * k + b * l - c| ≤ (|a| + |b|) * Width M J) : i = k := by
  have hw : 0 ≤ Width M J := by unfold Width; positivity
  have hd : |(k : ℝ) - i| ≤ 4 * Width M J := by
    apply le_of_mul_le_mul_left _ ha
    rw [← abs_mul, show a * ((k : ℝ) - i) =
      (a * k + b * l - c) - (a * i + b * l - c) by ring]
    exact (abs_sub _ _).trans (by linarith [mul_le_mul_of_nonneg_right hb hw])
  by_contra hne
  have hdv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
  have he : Stride M J ≤ (k - i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (Int.natCast_dvd.mp hdv)
  have ht : 4 * Width M J < ((k - i).natAbs : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by simpa [Stride] using Nat.cast_le (α := ℝ) |>.mpr he)
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at ht
  exact ht.not_ge hd

set_option maxHeartbeats 500000 in
lemma StripCard {a b c : ℝ} (hab : 0 < |a| + |b|) :
    (Strip M J a b c).card ≤ StripCost M J := by
  let L := Nat.sqrt (2 * M)
  let : NeZero (Stride M J) := ⟨by unfold Stride; omega⟩
  let S := Finset.Icc (-(L : ℤ)) L ×ˢ (Finset.univ : Finset (ZMod (Stride M J)))
  have hs : S.card = StripCost M J := by
    simp only [S, Finset.card_product, Int.card_Icc, Finset.card_univ, ZMod.card, StripCost]
    congr 1
    dsimp only [L]
    omega
  rw [← hs]
  rcases le_total |b| |a| with h | h
  · refine Finset.card_le_card_of_injOn (fun w => (w.im, (w.re : ZMod (Stride M J)))) ?_ ?_
    · intro w hw
      obtain ⟨_, _, h1, h2⟩ := primaryPrimitiveSet_coords_le (Finset.mem_filter.mp hw).1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_univ _⟩
    · intro v hv w hw he
      obtain ⟨hi, hr⟩ := Prod.mk.inj he
      have hv' := (Finset.mem_filter.mp hv).2
      rw [hi] at hv'
      exact Zsqrtd.ext (CoordinateUnique (by linarith) h hr hv' (Finset.mem_filter.mp hw).2) hi
  · refine Finset.card_le_card_of_injOn (fun w => (w.re, (w.im : ZMod (Stride M J)))) ?_ ?_
    · intro w hw
      obtain ⟨h1, h2, _⟩ := primaryPrimitiveSet_coords_le (Finset.mem_filter.mp hw).1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_univ _⟩
    · intro v hv w hw he
      obtain ⟨hr, hi⟩ := Prod.mk.inj he
      have hv' := (Finset.mem_filter.mp hv).2
      have hw' := (Finset.mem_filter.mp hw).2
      rw [hr, add_comm, add_comm |a|] at hv'
      rw [add_comm, add_comm |a|] at hw'
      exact Zsqrtd.ext hr (CoordinateUnique (by linarith) h hi hv' hw')


variable {z : ℝ × ℝ}

def Boundary (X H M J : ℕ) (z : ℝ × ℝ) :=
  Strip M J 1 0 0 ∪ Strip M J z.1 (-z.2) 2 ∪
    Strip M J z.1 (-z.2) (2 * boxK X) ∪ (Finset.range H).biUnion fun j =>
      Strip M J z.2 z.1 ((subLeft X H j : ℝ) ^ 2) ∪
        Strip M J z.2 z.1 ((subRight X H j : ℝ) ^ 2)

lemma BoundaryCard (hz : 0 < z.1 ^ 2 + z.2 ^ 2) :
    (Boundary X H M J z).card ≤ (3 + H * 2) * StripCost M J := by
  have hp : 0 < |z.1| + |z.2| := by
    by_cases h : z.1 = 0
    · have h₂ : z.2 ≠ 0 := by intro hh; simp [hh, h] at hz
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h₂)
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
  have hr : 0 < |z.1| + |-z.2| := by rwa [abs_neg]
  have hi : 0 < |z.2| + |z.1| := by rwa [add_comm]
  unfold Boundary
  rw [add_mul, mul_assoc]
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add ?_ ?_
  · apply (Finset.card_union_le _ _).trans
    rw [show 3 = 2 + 1 by rfl, add_mul, one_mul, two_mul (StripCost M J)]
    exact Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (StripCard (a := 1) (b := 0) (by norm_num)) (StripCard hr))) (StripCard hr)
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range H, 2 * StripCost M J := Finset.sum_le_sum fun _ _ =>
        (Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (StripCard hi) (StripCard hi))
      _ = _ := by simp

private lemma AvoidStrip {a b c : ℝ} (hj : 1 ≤ J) (hx : x ∈ primaryPrimitiveSet M)
    (he : Key M J Q x = Key M J Q y) (hn : x ∉ Strip M J a b c) :
    let u := a * x.re + b * x.im
    let v := a * y.re + b * y.im
    (c ≤ u ↔ c ≤ v) ∧ (c < u ↔ c < v) ∧ (u ≤ c ↔ v ≤ c) := by
  dsimp only
  obtain ⟨hr, hi⟩ := CellClose hj hx he
  have hu := lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩))
  have hd : |a * x.re + b * x.im - (a * y.re + b * y.im)| ≤ (|a| + |b|) * Width M J := by
    rw [show a * x.re + b * x.im - (a * y.re + b * y.im) =
      a * (x.re - (y.re : ℝ)) + b * (x.im - (y.im : ℝ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
  rw [abs_le] at hd
  rcases lt_abs.mp hu with h | h <;> (repeat' apply And.intro) <;>
    constructor <;> intro <;> linarith

lemma ConstantOffBoundary (hj : 1 ≤ J) (hx : x ∈ primaryPrimitiveSet M)
    (he : Key M J Q x = Key M J Q y) (hn : x ∉ Boundary X H M J z) :
    (0 < x.re ↔ 0 < y.re) ∧ boxDensityF X z₀ H x z = boxDensityF X z₀ H y z := by
  simp only [Boundary, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hn
  have h₀ := (AvoidStrip hj hx he hn.1.1.1).2.1
  have h₁ := (AvoidStrip hj hx he hn.1.1.2).1
  have h₂ := (AvoidStrip hj hx he hn.1.2).2.2
  simp only [neg_mul, ← sub_eq_add_neg, mul_comm z.1, mul_comm z.2] at h₁ h₂
  simp only [one_mul, zero_mul, add_zero] at h₀
  refine ⟨by exact_mod_cast h₀, ?_⟩
  unfold boxDensityF reProdR imProdR
  simp only [h₁, h₂]
  split
  case isFalse => rfl
  refine Finset.sum_congr rfl fun j hj' => ?_
  have h₃ := (AvoidStrip hj hx he (hn.2 j hj').1).2.1
  have h₄ := (AvoidStrip hj hx he (hn.2 j hj').2).2.2
  simp only [mul_comm z.1, mul_comm z.2] at h₃ h₄
  simp only [h₃, h₄]


def MeshCost (M H J Q : ℕ) (C : ℝ) :=
  (J : ℝ) * (8 * J * (Q * (Q : ℝ))) * CellCost M Q C +
    ((3 + H * 2 : ℕ) : ℝ) * StripCost M J

private lemma SpinLe (w : GaussianInt) : |(gSpin w : ℝ)| ≤ 1 :=
  abs_jacobiSym_le_one _ _

private lemma MulUnit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

/- A cell containing a point outside the boundary has constant coefficient
on the entire cell. All other cells are charged just once to the boundary. -/
set_option maxHeartbeats 600000 in
lemma MeshBound {C : ℝ} (hc : 0 < C) (h : SectorBound M α C) (hα : TypeIIAlphaSpec X M α)
    (hj : 1 ≤ J) (hq : 1 ≤ Q) (hz : 0 < z.1 ^ 2 + z.2 ^ 2)
    (f : GaussianInt → ℝ) (hf : ∀ w ∈ primaryPrimitiveSet M, |f w| ≤ 1)
    (he : ∀ u ∈ primaryPrimitiveSet M, ∀ v ∈ primaryPrimitiveSet M,
      Key M J Q u = Key M J Q v → u ∉ Boundary X H M J z → f u = f v) :
    |∑ w ∈ primaryPrimitiveSet M, f w * SpinTerm α w| ≤ MeshCost M H J Q C := by
  let : NeZero Q := ⟨by omega⟩
  let S := primaryPrimitiveSet M
  let T := Boundary X H M J z
  let E (w : GaussianInt) := if w ∈ T then (1 : ℝ) else 0
  have hm : ∀ w ∈ S, Key M J Q w ∈ Keys J Q := fun _ hw => KeyMem hj hw
  have hk (k : Label Q) :
      |∑ w ∈ S.filter (fun w => Key M J Q w = k), f w * SpinTerm α w| ≤
        CellCost M Q C + ∑ w ∈ S.filter (fun w => Key M J Q w = k), E w := by
    by_cases ha : ∃ u ∈ S, Key M J Q u = k ∧ u ∉ T
    · obtain ⟨u, hu, rfl, hn⟩ := ha
      refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg (fun _ _ => by unfold E; split <;> norm_num))
      have heq : (∑ w ∈ S.filter (fun w => Key M J Q w = Key M J Q u), f w * SpinTerm α w) =
          f u * ∑ w ∈ S.filter (fun w => Key M J Q w = Key M J Q u), SpinTerm α w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨hw', hwu⟩ := Finset.mem_filter.mp hw
        rw [he u hu w hw' hwu.symm hn]
      rw [heq, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf _ hu)).trans (CellBound hc h hq _)
    · refine le_add_of_nonneg_of_le (by unfold CellCost; positivity) ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      obtain ⟨hw', hkw⟩ := Finset.mem_filter.mp hw
      have ht : w ∈ T := Classical.byContradiction fun ht => ha ⟨w, hw', hkw, ht⟩
      simp only [E, ht, ↓reduceIte]
      exact MulUnit (hf _ hw') (MulUnit (typeIIAlphaSpec_abs_le_one hα _) (SpinLe _))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_fiberwise_of_maps_to hm E]
  apply add_le_add
  · simp [Keys, ZMod.card]
  · unfold E
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
    apply Nat.cast_le.mpr
    exact (Finset.card_le_card (show S.filter (· ∈ T) ⊆ T from
      fun _ hw => (Finset.mem_filter.mp hw).2)).trans (BoundaryCard hz)


variable {g r n : ℕ}

def Modulus (g n r : ℕ) := 8 * g * (n * r)

def Character (r : ℕ) (x y : GaussianInt) : ℝ :=
  let b := part x r
  let a := r / b
  (jacobiSym x.im b : ℝ) * jacobiSym y.im b * jacobiSym x.re a * jacobiSym y.re a

def RowWeight (X z₀ H g n r : ℕ) (z : ℝ × ℝ) (x y : GaussianInt) : ℝ :=
  if (x.re : ZMod 8) = (y.re : ZMod 8) ∧ x.im % 4 = y.im % 4 ∧
    (g : ℤ) ∣ detIm x y ∧ ((n * r : ℕ) : ℤ) ∣ detIm x y then
      normBoxF X z₀ H z y * (quadrantSpinSign x y : ℝ) * Character r x y
  else 0

lemma RowLe (hx : 100000 ≤ X) :
    |RowWeight X z₀ H g n r z x y| ≤ 1 := by
  unfold RowWeight
  split
  · apply MulUnit
    · apply MulUnit
      · rw [abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
        exact normBoxF_le_one hx _ _
      · unfold quadrantSpinSign
        split_ifs <;> norm_num
    · unfold Character
      dsimp only
      repeat' first | apply MulUnit | exact abs_jacobiSym_le_one _ _
  · norm_num

set_option maxHeartbeats 500000 in
lemma RowConstant {u v : GaussianInt} (hj : 1 ≤ J) (hu : u ∈ primaryPrimitiveSet M)
    (he : Key M J (Modulus g n r) u = Key M J (Modulus g n r) v)
    (hn : u ∉ Boundary X H M J z) :
    RowWeight X z₀ H g n r z x u = RowWeight X z₀ H g n r z x v := by
  obtain ⟨hs, hb⟩ := ConstantOffBoundary (z₀ := z₀) hj hu he hn
  have hr (d : ℕ) (hd : d ∣ Modulus g n r) : u.re ≡ v.re [ZMOD (d : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast hd : (d : ℤ) ∣ Modulus g n r)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg (·.2.2.1) he))
  have hi (d : ℕ) (hd : d ∣ Modulus g n r) : u.im ≡ v.im [ZMOD (d : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast hd : (d : ℤ) ∣ Modulus g n r)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg (·.2.2.2) he))
  have hd (d : ℕ) (hd : d ∣ Modulus g n r) :
      (d : ℤ) ∣ detIm x u ↔ (d : ℤ) ∣ detIm x v := by
    have h : detIm x u ≡ detIm x v [ZMOD (d : ℤ)] :=
      ((hr d hd).mul_left x.im).sub ((hi d hd).mul_left x.re)
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, show detIm x u % d = detIm x v % d from h]
  have h8 : 8 ∣ Modulus g n r := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hnr : n * r ∣ Modulus g n r := dvd_mul_left _ _
  have hrr : r ∣ Modulus g n r := dvd_trans (dvd_mul_left _ _) hnr
  have he8 := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (hr _ h8)
  have he4 : u.im % 4 = v.im % 4 := hi 4 (dvd_trans (by decide : 4 ∣ 8) h8)
  have hg : g ∣ Modulus g n r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : Character r x u = Character r x v := by
    unfold Character
    dsimp only
    rw [jacobiSym.mod_left' (hi (part x r) (dvd_trans (Nat.gcd_dvd_left _ _) hrr)),
      jacobiSym.mod_left' (hr (r / part x r)
        (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hrr))]
  simp only [RowWeight, he8, he4, hd g hg, hd _ hnr, normBoxF, hb, hc, quadrantSpinSign, hs]

def PairWeight (X z₀ H : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (x y : GaussianInt) :=
  ((boxP1 X : ℝ) * factor X z₀ H α z x) * ((boxP1 X : ℝ) * factor X z₀ H α z y) * dispC8 x y

def SpinPair (x y : GaussianInt) :=
  (quadrantSpinSign x y : ℝ) * (gSpin x : ℝ) * (gSpin y : ℝ)

def Flipped (n r : ℕ) (x y : GaussianInt) :=
  if n * r ∣ oddPart x y then (jacobiSym (canonicalLam2 x y : ℤ) r : ℝ) else 0

lemma RowIdentity (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hne : detIm x y ≠ 0) (hn : Odd n) (hr : 1 ≤ r) (ho : Odd r) (hs : Squarefree r) :
    (if (g : ℤ) ∣ detIm x y then PairWeight X z₀ H α z x y *
        (SpinPair x y * Flipped n r x y) else 0) =
      (4 * ((boxP1 X : ℝ) * factor X z₀ H α z x) * (gSpin x : ℝ)) *
        (RowWeight X z₀ H g n r z x y * SpinTerm α y) := by
  have h₈ := c8_count_primary (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
    (mem_primaryPrimitiveSet_iff.mp hy).2.2.1
  have hdiv : n * r ∣ oddPart x y ↔ ((n * r : ℕ) : ℤ) ∣ detIm x y :=
    ⟨fun h => Int.natCast_dvd.mpr (dvd_trans h (Nat.ordCompl_dvd _ _)),
      oddPart_dvd (hn.mul ho)⟩
  unfold PairWeight dispC8 RowWeight Flipped
  rw [h₈]
  by_cases h₁ : (g : ℤ) ∣ detIm x y
  · by_cases h₂ : n * r ∣ oddPart x y
    · have hj := jacobiSym_canonicalLam2_dvd_split hx hy hne hr ho hs
        (dvd_trans (dvd_mul_left r n) h₂)
      dsimp only at hj
      simp only [h₁, h₂, hdiv.mp h₂, and_true, ↓reduceIte, hj.2.2.2.2.2, Int.cast_mul,
        Character, part, SpinPair, normBoxF, SpinTerm, factor]
      split <;> ring
    · simp only [h₁, h₂, mt hdiv.mpr h₂, and_false, ↓reduceIte, mul_zero, zero_mul]
  · simp [h₁]


def Pairs (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (K : GaussianInt → GaussianInt → ℝ) :=
  ∑ x ∈ primaryPrimitiveSet M,
    ∑ y ∈ (primaryPrimitiveSet M).filter (fun y => detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y),
      PairWeight X z₀ H α z x y * K x y

def FlipCost (M H J g n r : ℕ) (C : ℝ) :=
  16 * (M : ℝ) * (4 * (MeshCost M H J (Modulus g n r) C + 1))

set_option maxHeartbeats 600000 in
theorem FlippedBound {C : ℝ} (hc : 0 < C) (h : SectorBound M α C)
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (hj : 1 ≤ J) (hg : 1 ≤ g) (hz : 0 < z.1 ^ 2 + z.2 ^ 2)
    (hn : Odd n) (hr : 1 ≤ r) (ho : Odd r) (hs : Squarefree r) :
    |Pairs X z₀ H M g α z (fun x y => SpinPair x y * Flipped n r x y)| ≤
      FlipCost M H J g n r C := by
  let S := primaryPrimitiveSet M
  let W := MeshCost M H J (Modulus g n r) C
  have hq : 1 ≤ Modulus g n r := by
    have hn' : 0 < n := hn.pos
    unfold Modulus
    exact Nat.succ_le_of_lt (by positivity)
  have hw : 0 ≤ W := by unfold W MeshCost CellCost; positivity
  have hi (x) (hx : x ∈ S) :
      |∑ y ∈ S.filter (fun y => detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y),
        PairWeight X z₀ H α z x y * (SpinPair x y * Flipped n r x y)| ≤ 4 * (W + 1) := by
    let f (y : GaussianInt) := RowWeight X z₀ H g n r z x y * SpinTerm α y
    let a := 4 * ((boxP1 X : ℝ) * factor X z₀ H α z x) * (gSpin x : ℝ)
    have hf : |∑ y ∈ S, f y| ≤ W := MeshBound hc h hα hj hq hz _ (fun _ _ => RowLe hX)
      (fun _ hu _ _ he hn => RowConstant hj hu he hn)
    have hd : |f x| ≤ 1 := MulUnit (RowLe hX)
      (MulUnit (typeIIAlphaSpec_abs_le_one hα _) (SpinLe x))
    have ha : |a| ≤ 4 := by
      unfold a
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_of_le_one_right (by norm_num) (MulUnit (factor_le hX hα z x) (SpinLe x))
    rw [Finset.sum_filter]
    have heq : (∑ y ∈ S, if detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y then
        PairWeight X z₀ H α z x y * (SpinPair x y * Flipped n r x y) else 0) =
        a * ((∑ y ∈ S, f y) - f x) := by
      rw [show (∑ y ∈ S, f y) - f x = ∑ y ∈ S, (f y - if x = y then f x else 0) by
        rw [Finset.sum_sub_distrib]; simp [hx], Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hxy : x = y
      · subst y
        simp [(detIm_eq_zero_iff_eq_of_primaryPrimitive hx hx).mpr rfl]
      have hne := mt (detIm_eq_zero_iff_eq_of_primaryPrimitive hx hy).mp hxy
      simp only [hne, ne_eq, not_false_eq_true, true_and, hxy, ↓reduceIte, sub_zero]
      exact RowIdentity hx hy hne hn hr ho hs
    rw [heq, abs_mul]
    exact mul_le_mul ha ((abs_sub _ _).trans (add_le_add hf hd)) (abs_nonneg _) (by norm_num)
  unfold Pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hi).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM :
    (S.card : ℝ) ≤ 16 * M) (show 0 ≤ 4 * (W + 1) by positivity)


variable {B R U E L : ℕ}

def Packet (n : ℕ) (A : Finset ℕ) (x y : GaussianInt) :=
  SpinPair x y * ∑ r ∈ A, Flipped n r x y

def Family (B : ℕ) (A : ℕ → Finset ℕ) (x y : GaussianInt) :=
  ∑ s ∈ oddIcc B, ∑ k ∈ oddSqf B,
    (ArithmeticFunction.moebius k : ℝ) * Packet (s ^ 2 * k ^ 2) (A s) x y

def Short (U : ℕ) (_s : ℕ) := oddSqf (U - 1)

def Middle (R U s : ℕ) := (oddSqf ((R - 1) / s ^ 2)).filter (fun r => U ≤ r)

def FamilyCost (B : ℕ) (W : ℕ → ℕ → ℝ) :=
  ∑ s ∈ oddIcc B, ∑ k ∈ oddSqf B, W s (s ^ 2 * k ^ 2)

lemma FamilyBound {A : ℕ → Finset ℕ} {W : ℕ → ℕ → ℝ}
    (h : ∀ s ∈ oddIcc B, ∀ k ∈ oddSqf B,
      |Pairs X z₀ H M g α z (Packet (s ^ 2 * k ^ 2) (A s))| ≤ W s (s ^ 2 * k ^ 2)) :
    |Pairs X z₀ H M g α z (Family B A)| ≤ FamilyCost B W := by
  have he : Pairs X z₀ H M g α z (Family B A) =
      ∑ s ∈ oddIcc B, ∑ k ∈ oddSqf B, (ArithmeticFunction.moebius k : ℝ) *
        Pairs X z₀ H M g α z (Packet (s ^ 2 * k ^ 2) (A s)) := by
    simp only [Pairs, Family, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext s; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (typeI_abs_moebius_le_one _)).trans (h s hs k hk)

def ShortCost (M H J g B U : ℕ) (C : ℝ) :=
  FamilyCost B fun s n => ∑ r ∈ Short U s, FlipCost M H J g n r C

theorem ShortBound {C : ℝ} (hc : 0 < C) (h : SectorBound M α C)
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (hj : 1 ≤ J) (hg : 1 ≤ g) (hz : 0 < z.1 ^ 2 + z.2 ^ 2) :
    |Pairs X z₀ H M g α z (Family B (Short U))| ≤ ShortCost M H J g B U C := by
  apply FamilyBound
  intro s hs k hk
  let n := s ^ 2 * k ^ 2
  have hn : Odd n := ((Finset.mem_filter.mp hs).2.pow).mul (mem_oddSqf_iff.mp hk).2.2.1.pow
  have he : Pairs X z₀ H M g α z (Packet n (Short U s)) =
      ∑ r ∈ Short U s, Pairs X z₀ H M g α z (fun x y => SpinPair x y * Flipped n r x y) := by
    simp only [Pairs, Packet, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  obtain ⟨hr', _, ho, hs'⟩ := mem_oddSqf_iff.mp hr
  exact FlippedBound hc h hX hM hα hj hg hz hn hr' ho hs'


def Upper (R : ℕ) (x y : GaussianInt) :=
  (admissible x y).filter fun d => oddPart x y < d * R

def Original (s : GaussianInt → GaussianInt → Finset ℕ) (x y : GaussianInt) :=
  ∑ d ∈ s x y, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)

def Tau (x y : GaussianInt) : ℝ := (oddPart x y).divisors.card

def TauControl (M : ℕ) (τ : ℝ) : Prop :=
  ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M, detIm x y ≠ 0 → Tau x y ≤ τ

lemma TauBound {η : ℝ} (hη : 0 < η) :
    ∃ Cτ > 0, ∀ {M L : ℕ}, Nat.sqrt (2 * M) ≤ L →
      TauControl M (Cτ * (2 * (L : ℝ) ^ 2) ^ η) := by
  obtain ⟨Cτ, hCτ, h⟩ := divisors_card_le_rpow hη
  refine ⟨Cτ, hCτ, ?_⟩
  intro M L hL x hx y hy hne
  have hpos : 1 ≤ oddPart x y := Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hne)
  have hmax := z2Det_natAbs_le_of_mem_boxPrimOdd (point_mem hL hx) (point_mem hL hy)
  rw [point_det, Int.natAbs_neg] at hmax
  have hle : oddPart x y ≤ 2 * L ^ 2 := (Nat.div_le_self _ _).trans hmax
  exact (h _ hpos).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hη.le) hCτ.le)

lemma SpinPairLe (x y : GaussianInt) : |SpinPair x y| ≤ 1 := by
  refine MulUnit (MulUnit ?_ (SpinLe _)) (SpinLe _)
  unfold quadrantSpinSign
  split_ifs <;> norm_num

lemma PacketTau (hne : detIm x y ≠ 0) (n : ℕ) (A : Finset ℕ) :
    |Packet n A x y| ≤ Tau x y := by
  have hq : oddPart x y ≠ 0 := (Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hne)).ne'
  unfold Packet
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (SpinPairLe _ _)).trans ?_
  unfold Flipped
  rw [← Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun _ _ => abs_jacobiSym_le_one _ _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_card fun r hr => Nat.mem_divisors.mpr
    ⟨dvd_trans (dvd_mul_left r n) (Finset.mem_filter.mp hr).2, hq⟩)

lemma FamilyTau (hne : detIm x y ≠ 0) (B : ℕ) (A : ℕ → Finset ℕ) :
    |Family B A x y| ≤ (B : ℝ) ^ 2 * Tau x y := by
  have h₁ : (oddIcc B).card ≤ B := (Finset.card_filter_le _ _).trans (by simp)
  have h₂ : (oddSqf B).card ≤ B := (Finset.card_le_card (show oddSqf B ⊆ Finset.Icc 1 B from
    fun _ h => Finset.mem_Icc.mpr ⟨(mem_oddSqf_iff.mp h).1, (mem_oddSqf_iff.mp h).2.1⟩)).trans (by simp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ oddIcc B, ∑ _k ∈ oddSqf B, Tau x y := by
      refine Finset.sum_le_sum fun s _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (typeI_abs_moebius_le_one _)).trans
        (PacketTau hne _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul h₁ h₂)
        (Nat.cast_nonneg _)

def BadSquare (B : ℕ) (x y : GaussianInt) := ∃ s, B < s ∧ s ^ 2 ∣ oddPart x y

lemma SquareError {τ : ℝ} (hne : detIm x y ≠ 0) (ht : Tau x y ≤ τ) (B : ℕ) :
    (if BadSquare B x y then Tau x y else 0) +
    (∑ k ∈ (Finset.Icc (B + 1) (oddPart x y)).filter (fun k => k ^ 2 ∣ oddPart x y),
      (((oddPart x y / k ^ 2).divisors.card : ℝ))) ≤
      (1 + τ) * (if BadSquare B x y then Tau x y else 0) := by
  have hq : oddPart x y ≠ 0 := (Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hne)).ne'
  let T := (Finset.Icc (B + 1) (oddPart x y)).filter fun k => k ^ 2 ∣ oddPart x y
  by_cases h : BadSquare B x y
  · rw [ite_eq_left h, add_mul, one_mul, mul_comm τ]
    refine add_le_add le_rfl ?_
    have hsub : T ⊆ (oddPart x y).divisors := fun k hk =>
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self k (by decide : 2 ≠ 0)) (Finset.mem_filter.mp hk).2, hq⟩
    have ht' : 0 ≤ τ := (Nat.cast_nonneg _).trans ht
    calc
      _ ≤ ∑ _k ∈ T, τ := Finset.sum_le_sum fun k hk =>
        (Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hq
          (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hk).2)))).trans ht
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) ht'
  · have he : T = ∅ := Finset.eq_empty_of_forall_notMem fun k hk =>
      h ⟨k, (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩
    unfold T at he
    simp only [h, ↓reduceIte, he, Finset.sum_empty, add_zero, mul_zero, le_refl]

def SwapDiff (B R U : ℕ) (x y : GaussianInt) :=
  Original (Upper R) x y - (Family B (Short U) x y + Family B (Middle R U) x y)

lemma Regroup (B : ℕ) (A : ℕ → Finset ℕ) (x y : GaussianInt) :
    Family B A x y =
    SpinPair x y * ∑ s ∈ oddIcc B, ∑ k ∈ oddSqf B,
      (ArithmeticFunction.moebius k : ℝ) * ∑ r ∈ A s, Flipped (s ^ 2 * k ^ 2) r x y := by
  simp only [Family, Packet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 600000 in
lemma SwapGood {τ : ℝ} (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hne : detIm x y ≠ 0) (hdot : 0 < dotRe x y) (hre : (x.re : ZMod 8) = y.re)
    (ht : Tau x y ≤ τ) (hb : 1 ≤ B) (hu : 1 ≤ U) (hr : 1 ≤ R) (hp : B ^ 2 * U ≤ R)
    (hq : R < oddPart x y) :
    |SwapDiff B R U x y| ≤ (1 + τ) * (if BadSquare B x y then Tau x y else 0) := by
  let e := 2 ^ ((detIm x y).natAbs.factorization 2)
  have he : 1 ≤ e := Nat.one_le_pow _ _ (by decide)
  have hgt : e * R < (detIm x y).natAbs :=
    (Nat.mul_lt_mul_of_pos_left hq he).trans_eq (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _))
  have h := swapped_divisor_decomp he hb hu hr hp hx hy hne hdot hre le_rfl hgt
  dsimp only at h
  unfold SwapDiff
  rw [Regroup, Regroup]
  refine le_trans ?_ (SquareError hne ht B)
  have heq : Upper R x y = (oddPart x y).divisors.filter
      (fun d => Squarefree d ∧ 2 ≤ d ∧ oddPart x y < d * R) := by
    ext d
    simp only [Upper, admissible, Finset.mem_filter, and_assoc]
  unfold Original
  rw [heq]
  exact h


lemma PairLe (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M) :
    |PairWeight X z₀ H α z x y| ≤ 4 := by
  unfold PairWeight
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (MulUnit (factor_le hX hα _ _) (factor_le hX hα _ _))).trans ?_
  unfold dispC8
  rw [c8_count_primary (mem_primaryPrimitiveSet_iff.mp hx).2.2.1 (mem_primaryPrimitiveSet_iff.mp hy).2.2.1]
  split <;> norm_num

lemma PairSupport (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hp : PairWeight X z₀ H α z x y ≠ 0) :
    0 < dotRe x y ∧ (x.re : ZMod 8) = y.re := by
  constructor
  · refine dotRe_pos_of_boxDensityF_pos (X := X) (z₀ := z₀) (H := H) (z := z) ?_ ?_
    · exact lt_of_le_of_ne (boxDensityF_nonneg _ _ _ _ _) (fun h =>
        hp (by simp [PairWeight, factor, h.symm]))
    · exact lt_of_le_of_ne (boxDensityF_nonneg _ _ _ _ _) (fun h =>
        hp (by simp [PairWeight, factor, h.symm]))
  · unfold PairWeight dispC8 at hp
    rw [c8_count_primary (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
      (mem_primaryPrimitiveSet_iff.mp hy).2.2.1] at hp
    split at hp
    · exact (by assumption : (x.re : ZMod 8) = y.re ∧ x.im % 4 = y.im % 4).1
    · simp at hp

lemma OriginalTau (R : ℕ) (x y : GaussianInt) : |Original (Upper R) x y| ≤ Tau x y := by
  unfold Original
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun _ _ => abs_jacobiSym_le_one _ _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_card (show Upper R x y ⊆ (oddPart x y).divisors from
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1))

def Charge (P : GaussianInt → GaussianInt → Prop) (x y : GaussianInt) :=
  if P x y then Tau x y else 0

def SmallDet (E R : ℕ) (x y : GaussianInt) :=
  0 < (detIm x y).natAbs ∧ (detIm x y).natAbs ≤ E * R

def HighTwo (E : ℕ) (x y : GaussianInt) :=
  detIm x y ≠ 0 ∧ E < 2 ^ (detIm x y).natAbs.factorization 2

def SquarePairs (B : ℕ) (x y : GaussianInt) := detIm x y ≠ 0 ∧ BadSquare B x y

def ErrorEnvelope (E B R : ℕ) (τ : ℝ) (x y : GaussianInt) :=
  4 * ((1 + 2 * (B : ℝ) ^ 2) * (Charge (SmallDet E R) x y + Charge (HighTwo E) x y) +
    (1 + τ) * Charge (SquarePairs B) x y)

private lemma ChargeNN (P : GaussianInt → GaussianInt → Prop) (x y : GaussianInt) :
    0 ≤ Charge P x y := by unfold Charge Tau; split <;> positivity

private lemma ErrorNN {τ : ℝ} (ht : 0 ≤ τ) (x y : GaussianInt) : 0 ≤ ErrorEnvelope E B R τ x y :=
  mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
    (add_nonneg (ChargeNN _ _ _) (ChargeNN _ _ _))) (mul_nonneg (by positivity) (ChargeNN _ _ _)))

set_option maxHeartbeats 500000 in
lemma PointError {τ : ℝ} (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hne : detIm x y ≠ 0) (ht : 0 ≤ τ) (hτ : Tau x y ≤ τ)
    (hb : 1 ≤ B) (hu : 1 ≤ U) (hr : 1 ≤ R) (hp : B ^ 2 * U ≤ R) :
    |PairWeight X z₀ H α z x y * SwapDiff B R U x y| ≤ ErrorEnvelope E B R τ x y := by
  by_cases hw : PairWeight X z₀ H α z x y = 0
  · rw [hw, zero_mul, abs_zero]
    exact ErrorNN ht _ _
  obtain ⟨hdot, hre⟩ := PairSupport hx hy hw
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (PairLe hX hα hx hy) (abs_nonneg _)).trans
  unfold ErrorEnvelope
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hq : R < oddPart x y
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (add_nonneg (ChargeNN _ _ _) (ChargeNN _ _ _))) ?_
    simpa only [Charge, SquarePairs, hne, ne_eq, not_false_eq_true, true_and] using
      SwapGood hx hy hne hdot hre hτ hb hu hr hp hq
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (ChargeNN _ _ _))
    have hbad : Tau x y ≤ Charge (SmallDet E R) x y + Charge (HighTwo E) x y := by
      by_cases hh : E < 2 ^ (detIm x y).natAbs.factorization 2
      · exact le_add_of_nonneg_of_le (ChargeNN _ _ _) (by rw [Charge, ite_eq_left
          (show HighTwo E x y from ⟨hne, hh⟩)])
      have hl : (detIm x y).natAbs ≤ E * R := by
        have h := Nat.mul_le_mul (le_of_not_gt hh) (le_of_not_gt hq)
        unfold oddPart at h
        rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)] at h
      exact le_add_of_le_of_nonneg (by rw [Charge, ite_eq_left
        (show SmallDet E R x y from ⟨Int.natAbs_pos.mpr hne, hl⟩)]) (ChargeNN _ _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbad (by positivity))
    exact (abs_sub _ _).trans ((add_le_add (OriginalTau _ _ _)
      ((abs_add_le _ _).trans (add_le_add (FamilyTau hne _ _) (FamilyTau hne _ _)))).trans_eq (by ring))

def ErrorCost (M E B R : ℕ) (τ : ℝ) :=
  4 * ((1 + 2 * (B : ℝ) ^ 2) *
    (288 * (M : ℝ) * ((E * R : ℕ) : ℝ) * (Real.log ((E * R : ℕ) : ℝ) + 1) ^ 2 +
     1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / E) +
    (1 + τ) * (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / B))

private lemma ChargeSum (P : GaussianInt → GaussianInt → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M, Charge P x y) =
    ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ (primaryPrimitiveSet M).filter (P x), Tau x y := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Charge
  split_ifs <;> rfl

set_option maxHeartbeats 600000 in
theorem SwapError {τ : ℝ} (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (he : 1 ≤ E) (hb : 1 ≤ B)
    (hu : 1 ≤ U) (hr : 1 ≤ R) (hp : B ^ 2 * U ≤ R) :
    |Pairs X z₀ H M g α z (SwapDiff B R U)| ≤ ErrorCost M E B R τ := by
  unfold Pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M, ErrorEnvelope E B R τ x y := by
      refine Finset.sum_le_sum fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun y hy => PointError (E := E) hX hα hx
        (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.1 ht
        (hτ x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.1) hb hu hr hp).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ErrorNN ht x y
    _ ≤ _ := by
      simp only [ErrorEnvelope, ← Finset.mul_sum, Finset.sum_add_distrib]
      unfold ErrorCost
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add ?_ ?_) (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
      · unfold SmallDet
        rw [ChargeSum]
        exact sum_pairs_small_detIm_tau_le hM (Nat.mul_pos he hr)
      · unfold HighTwo
        rw [ChargeSum]
        exact sum_pairs_two_pow_detIm_tau_le hM he
      · unfold SquarePairs BadSquare oddPart
        rw [ChargeSum]
        exact sum_pairs_sq_dvd_qOdd_tau_le hM hb


/- In the middle range the spin is a bounded twist. Polarization is needed
because the quadrant sign gives different coefficients in the two slots. -/

def Form (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (A : Finset ℕ)
    (a b : GaussianInt → ℝ) :=
  ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M,
    PairWeight X z₀ H α z x y * (a x * b y * detKernel g A (point x) (point y))

private lemma WeightSymm (x y : GaussianInt) :
    PairWeight X z₀ H α z x y = PairWeight X z₀ H α z y x := by
  have hd : dispC8 x y = dispC8 y x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold PairWeight
  rw [hd, mul_comm ((boxP1 X : ℝ) * factor X z₀ H α z x)]

private lemma KernelSymm (g : ℕ) (A : Finset ℕ) (x y : ℤ × ℤ) :
    detKernel g A x y = detKernel g A y x := by
  have he : z2Det x y = -z2Det y x := by unfold z2Det; ring
  simp only [detKernel, lineKernel, he, neg_ne_zero, dvd_neg, mul_comm x.1 y.1]

private lemma FormSymm (A : Finset ℕ) (a b : GaussianInt → ℝ) :
    Form X z₀ H M g α z A a b = Form X z₀ H M g α z A b a := by
  unfold Form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [WeightSymm y x, KernelSymm g A (point y) (point x), mul_comm (a y)]

lemma Polarize {A : Finset ℕ} {W : ℝ}
    (h : ∀ a : GaussianInt → ℝ, (∀ w, |a w| ≤ 1) → |Form X z₀ H M g α z A a a| ≤ W)
    (a b : GaussianInt → ℝ) (ha : ∀ w, |a w| ≤ 1) (hb : ∀ w, |b w| ≤ 1) :
    |Form X z₀ H M g α z A a b| ≤ 2 * W := by
  let p w := (a w + b w) / 2
  let m w := (a w - b w) / 2
  have hp := h p fun w => by
    unfold p
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (a w) (b w), ha w, hb w]
  have hm := h m fun w => by
    unfold m
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (a w) (b w), ha w, hb w]
  have he : Form X z₀ H M g α z A a b =
      Form X z₀ H M g α z A p p - Form X z₀ H M g α z A m m := by
    calc
      _ = (Form X z₀ H M g α z A a b + Form X z₀ H M g α z A b a) / 2 := by
        rw [FormSymm A b a]; ring
      _ = _ := by
        simp only [Form, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        unfold p m
        ring
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add hp hm)

lemma FormDiagonal {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (v : Block L) {A : Finset ℕ} (ha : A ⊆ v.A)
    (a : GaussianInt → ℝ) (hb : ∀ w, |a w| ≤ 1) :
    |Form X z₀ H M g α z A a a| ≤ z8EvenOdd.card * v.cost C ε := by
  have hsub := ha.trans v.hmod
  have h := v.method.energy hC hε hun hsub
  have hw := weighted_bound (z₀ := z₀) (H := H) hX hα hL (det_bound (fun _ hd =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (hsub hd)).1).1) h g) z a hb
  have hp : 0 < (boxP1 X : ℝ) := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  have he : Form X z₀ H M g α z A a a =
      weightedBlock X z₀ H M g α z a A * (boxP1 X : ℝ) ^ 2 := by
    simp only [Form, weightedBlock, Finset.sum_mul, PairWeight]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (boxP1 X : ℝ))]
  refine ((le_div_iff₀ (pow_pos hp 2)).mp hw).trans ?_
  unfold Block.cost
  gcongr

def Sign (w : GaussianInt) : ℝ := if 0 < w.re then 1 else -1

def WithSpin (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (b : ℕ) (A : Finset ℕ) :=
  ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M,
    PairWeight X z₀ H α z x y * (SpinPair x y *
      (twist b x * twist b y * detKernel g A (point x) (point y)))

lemma SpinBlockBound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (v : Block L) {A : Finset ℕ} (ha : A ⊆ v.A) :
    |WithSpin X z₀ H M g α z v.b A| ≤ 4 * (z8EvenOdd.card * v.cost C ε) := by
  let f (w : GaussianInt) := (gSpin w : ℝ) * twist v.b w
  let p (w : GaussianInt) := if 0 < w.im then f w else 0
  let t (w : GaussianInt) := Sign w * f w
  let m (w : GaussianInt) := if 0 < w.im then 0 else t w
  have hf w : |f w| ≤ 1 := MulUnit (SpinLe _) (twist_le _ _)
  have ht w : |t w| ≤ 1 := MulUnit (by unfold Sign; split <;> norm_num) (hf w)
  have hp w : |p w| ≤ 1 := by unfold p; split; exact hf w; norm_num
  have hm w : |m w| ≤ 1 := by unfold m; split; norm_num; exact ht w
  have hd := FormDiagonal (g := g) (z₀ := z₀) (H := H) (z := z) hC hε hun hX hα hL v ha
  have he : WithSpin X z₀ H M g α z v.b A =
      Form X z₀ H M g α z A p f + Form X z₀ H M g α z A m t := by
    simp only [WithSpin, Form, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [SpinPair, quadrantSpinSign_eq_ite, p, m, t, f, Sign]
    split_ifs <;> push_cast <;> ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (Polarize hd p f hp hf)
    (Polarize hd m t hm ht)).trans_eq (by ring))


lemma Multiplicity {q : ℕ} (hr : 0 < r) (hs : Squarefree r) :
    n * r ∣ q ↔ r ∣ q ∧ n * Nat.gcd n r ∣ q := by
  let c := Nat.gcd n r
  have hcr : c ∣ r := Nat.gcd_dvd_right _ _
  have hcn : c ∣ n := Nat.gcd_dvd_left _ _
  have hc : 0 < c := Nat.pos_of_dvd_of_pos hcr hr
  have h₁ : Nat.Coprime (n / c) (r / c) := Nat.coprime_div_gcd_div_gcd hc
  have h₂ : Nat.Coprime c (r / c) := Nat.coprime_of_squarefree_mul (by
    rw [Nat.mul_div_cancel' hcr]; exact hs)
  have h₃ : Nat.Coprime n (r / c) := by
    simpa only [Nat.mul_div_cancel' hcn] using h₂.mul_left h₁
  constructor
  · exact fun h => ⟨dvd_trans (dvd_mul_left _ _) h, dvd_trans (mul_dvd_mul_left n hcr) h⟩
  · rintro ⟨h, h'⟩
    have hd := (h₃.mul_left h₂).mul_dvd_of_dvd_of_dvd h' (dvd_trans (Nat.div_dvd_of_dvd hcr) h)
    rwa [mul_assoc, Nat.mul_div_cancel' hcr] at hd

def SliceA (n c : ℕ) (v : Block L) := v.A.filter fun a => Nat.gcd n (v.b * a) = c

def Piece (n : ℕ) (v : Block L) (x y : GaussianInt) :=
  SpinPair x y * ∑ r ∈ block v.b v.A x y, Flipped n r x y

private lemma SliceSum (v : Block L) (n : ℕ) (hn : Odd n)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hne : detIm x y ≠ 0) (c : ℕ) :
    (∑ r ∈ (block v.b v.A x y).filter (fun r => Nat.gcd n r = c), Flipped n r x y) =
    if ((n * c : ℕ) : ℤ) ∣ detIm x y then
      twist v.b x * twist v.b y * lineKernel (SliceA n c v) (point x) (point y) else 0 := by
  have he : (block v.b v.A x y).filter (fun r => Nat.gcd n r = c) =
      blockDivisors x y v.b (SliceA n c v) := by
    ext d
    simp only [block, blockDivisors, SliceA, Finset.mem_filter]
    have hd (hb : part x d = v.b) : v.b * (d / v.b) = d :=
      Nat.mul_div_cancel' (hb ▸ Nat.gcd_dvd_left d x.re.natAbs)
    constructor
    · rintro ⟨⟨ha, hb, hm⟩, hg⟩
      exact ⟨ha, hb, hm, by rw [hd hb, hg]⟩
    · rintro ⟨ha, hb, hm, hg⟩
      exact ⟨⟨ha, hb, hm⟩, by rwa [hd hb] at hg⟩
  rw [← block_pair hx hy hne v.hb (A := SliceA n c v)
    (fun _ ha => v.hA _ (Finset.mem_filter.mp ha).1), ← he]
  have hi (r) (hr : r ∈ (block v.b v.A x y).filter (fun r => Nat.gcd n r = c)) :
      n * r ∣ oddPart x y ↔ ((n * c : ℕ) : ℤ) ∣ detIm x y := by
    obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hr
    obtain ⟨hd, hs, ht⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hb).1
    have hrd := Nat.dvd_of_mem_divisors hd
    rw [Multiplicity (by omega : 0 < r) hs, hg, and_iff_right hrd]
    have ho : Odd c := hn.of_dvd_nat (hg ▸ Nat.gcd_dvd_left n r)
    exact ⟨fun h => Int.natCast_dvd.mpr (dvd_trans h (Nat.ordCompl_dvd _ _)),
      oddPart_dvd (hn.mul ho)⟩
  split
  · rename_i h
    exact Finset.sum_congr rfl fun r hr => ite_eq_left ((hi r hr).mpr h)
  · rename_i h
    exact Finset.sum_eq_zero fun r hr => ite_eq_right (mt (hi r hr).mp h)

set_option maxHeartbeats 600000 in
lemma PieceIdentity (v : Block L) (hn : Odd n) :
    Pairs X z₀ H M g α z (Piece n v) =
    ∑ c ∈ n.divisors, WithSpin X z₀ H M (Nat.lcm g (n * c)) α z v.b (SliceA n c v) := by
  unfold Pairs WithSpin
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hd (c : ℕ) : ((Nat.lcm g (n * c) : ℕ) : ℤ) ∣ detIm x y ↔
      (g : ℤ) ∣ detIm x y ∧ ((n * c : ℕ) : ℤ) ∣ detIm x y := by
    simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
  simp only [detKernel, point_det, neg_ne_zero, dvd_neg, hd]
  by_cases h : detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y
  · have hm (r) (_ : r ∈ block v.b v.A x y) : Nat.gcd n r ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn.pos.ne'⟩
    rw [ite_eq_left h, Piece, ← Finset.sum_fiberwise_of_maps_to hm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [SliceSum v n hn hx hy h.1 c]
    simp only [h.1, ne_eq, not_false_eq_true, h.2, true_and]
    split <;> simp
  · simp only [← and_assoc, h, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]

def PieceCost (n : ℕ) (v : Block L) (C ε : ℝ) :=
  (n.divisors.card : ℝ) * (4 * (z8EvenOdd.card * v.cost C ε))

lemma PieceBound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (v : Block L) (hn : Odd n) :
    |Pairs X z₀ H M g α z (Piece n v)| ≤ PieceCost n v C ε := by
  rw [PieceIdentity v hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => SpinBlockBound hC hε hun hX hα hL v
    (show SliceA n c v ⊆ v.A from Finset.filter_subset _ _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl


variable {V : ℕ}

structure Cover (L V : ℕ) (A : Finset ℕ) where
  blocks : Finset (Block L)
  disjoint : Separated blocks
  inside : ∀ v ∈ blocks, ∀ a ∈ v.A, v.b * a ∈ A
  covers : ∀ r ∈ A, ∀ b ∈ r.divisors, b ≤ V → ∃ v ∈ blocks, v.b = b ∧ r / b ∈ v.A

def Leftover (A : Finset ℕ) (s : Finset (Block L)) (x y : GaussianInt) :=
  (remaining s x y) ∩ A

variable {A : Finset ℕ}

lemma PacketSplit (c : Cover L V A) (n : ℕ) (ha : ∀ r ∈ A, Odd r ∧ Squarefree r ∧ 2 ≤ r)
    (hne : detIm x y ≠ 0) :
    Packet n A x y =
      Packet n (Leftover A c.blocks x y) x y + ∑ v ∈ c.blocks, Piece n v x y := by
  let f (v : Block L) := block v.b v.A x y
  have hsub : c.blocks.biUnion f ⊆ admissible x y ∩ A := by
    intro r hr
    obtain ⟨v, hv, hd⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨had, hb, hm⟩ := Finset.mem_filter.mp hd
    have he : v.b * (r / v.b) = r := Nat.mul_div_cancel' (hb ▸ Nat.gcd_dvd_left r x.re.natAbs)
    exact Finset.mem_inter.mpr ⟨had, he ▸ c.inside v hv _ hm⟩
  have hdis : Set.PairwiseDisjoint (↑c.blocks : Set (Block L)) f := by
    intro v hv w hw hne'
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, he', hm'⟩ := Finset.mem_filter.mp hr'
    have hbw := he.symm.trans he'
    exact Finset.disjoint_left.mp (c.disjoint v hv w hw hne' hbw) hm (by rw [hbw]; exact hm')
  have he : (admissible x y ∩ A) \ c.blocks.biUnion f = Leftover A c.blocks x y := by
    ext r
    simp only [Leftover, remaining, Finset.mem_inter, Finset.mem_sdiff, f]
    tauto
  have hsum := Finset.sum_sdiff hsub (f := fun r => Flipped n r x y)
  rw [he, Finset.sum_biUnion hdis] at hsum
  have hzero : (∑ r ∈ admissible x y ∩ A, Flipped n r x y) = ∑ r ∈ A, Flipped n r x y := by
    refine Finset.sum_subset Finset.inter_subset_right fun r hr hnot => ?_
    unfold Flipped
    refine ite_eq_right fun hd => ?_
    have hq : oddPart x y ≠ 0 := (Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hne)).ne'
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left r n) hd, hq⟩, (ha r hr).2⟩, hr⟩)
  rw [Packet, ← hzero, ← hsum, mul_add, Finset.mul_sum (s := c.blocks)]
  rfl

def LeftKernel (n : ℕ) (c : Cover L V A) (x y : GaussianInt) :=
  Packet n (Leftover A c.blocks x y) x y

lemma LeftBound {τ : ℝ} (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (hv : 1 ≤ V) (c : Cover L V A) (n : ℕ) :
    |Pairs X z₀ H M g α z (LeftKernel n c)| ≤ tailCost M V τ := by
  let S := primaryPrimitiveSet M
  let T := (S ×ˢ S).filter fun p => detIm p.1 p.2 ≠ 0 ∧ (g : ℤ) ∣ detIm p.1 p.2
  let F (p : GaussianInt × GaussianInt) := PairWeight X z₀ H α z p.1 p.2 * LeftKernel n c p.1 p.2
  have he : Pairs X z₀ H M g α z (LeftKernel n c) = ∑ p ∈ T, F p := by
    simp only [Pairs, T, Finset.sum_filter, Finset.sum_product, F, S]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ T, if p ∈ largePairs M V then 4 * τ else 0 := by
      refine Finset.sum_le_sum fun ⟨x,y⟩ hp => ?_
      obtain ⟨hxy, hne, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      split
      · dsimp only [F, LeftKernel]
        rw [abs_mul]
        exact mul_le_mul (PairLe hX hα hx hy) ((PacketTau hne _ _).trans (hτ x hx y hy hne))
          (abs_nonneg _) (by norm_num)
      · rename_i hnot
        have hem : Leftover A c.blocks x y = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
          obtain ⟨hd, ha⟩ := Finset.mem_inter.mp hr
          obtain ⟨had, hout⟩ := Finset.mem_sdiff.mp hd
          have hb : part x r ≤ V := le_of_not_gt fun h => hnot (mem_largePairs hx hy hne had h)
          have hr2 := (Finset.mem_filter.mp had).2.2
          obtain ⟨v, hv', he', hm⟩ := c.covers r ha (part x r)
            (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩) hb
          exact hout (Finset.mem_biUnion.mpr ⟨v, hv', Finset.mem_filter.mpr
            ⟨had, he'.symm, by rw [he']; exact hm⟩⟩)
        simp [F, LeftKernel, Packet, hem]
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
        (show T.filter (· ∈ largePairs M V) ⊆ largePairs M V from
          fun _ hp => (Finset.mem_filter.mp hp).2))).trans (largePairs_card hM hv)) (by positivity)

def PacketCost (M n : ℕ) (c : Cover L V A) (C ε τ : ℝ) :=
  tailCost M V τ + ∑ v ∈ c.blocks, PieceCost n v C ε

theorem PacketBound {C ε τ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (hv : 1 ≤ V) (c : Cover L V A) (hn : Odd n)
    (ha : ∀ r ∈ A, Odd r ∧ Squarefree r ∧ 2 ≤ r) :
    |Pairs X z₀ H M g α z (Packet n A)| ≤ PacketCost M n c C ε τ := by
  have he : Pairs X z₀ H M g α z (Packet n A) =
      Pairs X z₀ H M g α z (LeftKernel n c) + ∑ v ∈ c.blocks, Pairs X z₀ H M g α z (Piece n v) := by
    unfold Pairs
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [PacketSplit c n ha (Finset.mem_filter.mp hy).2.1, mul_add, Finset.mul_sum]
    rfl
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (LeftBound hX hM hα ht hτ hv c n)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ =>
      PieceBound hC hε hun hX hα hL v hn)))


abbrev Covers (L V R U : ℕ) := ∀ s, Cover L V (Middle R U s)

def MiddleCost (M B : ℕ) (c : Covers L V R U) (C ε τ : ℝ) :=
  FamilyCost B fun s n => PacketCost M n (c s) C ε τ

theorem MiddleBound {C ε τ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (hv : 1 ≤ V) (hu : 2 ≤ U) (c : Covers L V R U) :
    |Pairs X z₀ H M g α z (Family B (Middle R U))| ≤ MiddleCost M B c C ε τ := by
  apply FamilyBound
  intro s hs k hk
  have hn : Odd (s ^ 2 * k ^ 2) := (Finset.mem_filter.mp hs).2.pow.mul
    (mem_oddSqf_iff.mp hk).2.2.1.pow
  refine PacketBound hC hε hun hX hM hα hL ht hτ hv (c s) hn ?_
  intro r hr
  obtain ⟨hr', hu'⟩ := Finset.mem_filter.mp hr
  obtain ⟨_, _, ho, hsf⟩ := mem_oddSqf_iff.mp hr'
  exact ⟨ho, hsf, hu.trans hu'⟩

def UpperCost (M H J g E B : ℕ) (c : Covers L V R U) (D C ε τ : ℝ) :=
  ErrorCost M E B R τ + (ShortCost M H J g B U D + MiddleCost M B c C ε τ)

lemma Normalize (s : GaussianInt → GaussianInt → Finset ℕ) :
    Pairs X z₀ H M g α z (Original s) =
      selectedSum X z₀ H M g α z s * (boxP1 X : ℝ) ^ 2 := by
  simp only [Pairs, selectedSum, PairWeight, Original, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma SwapIdentity (B R U : ℕ) :
    Pairs X z₀ H M g α z (Original (Upper R)) =
    Pairs X z₀ H M g α z (SwapDiff B R U) +
      (Pairs X z₀ H M g α z (Family B (Short U)) + Pairs X z₀ H M g α z (Family B (Middle R U))) := by
  simp only [Pairs, ← Finset.sum_add_distrib, SwapDiff]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma ScalePositive (hX : 100000 ≤ X) : 0 < (boxP1 X : ℝ) ^ 2 := by
  have h : 0 < boxP1 X := by have := (box_params_ge hX).1; omega
  positivity

/-- Joint high-divisor estimate in the normalization of the original fixed-z sum.
The complementary cutoff is strict. In particular the small-d range retains equality. -/
theorem UpperBound {D C ε τ : ℝ} (hd : 0 < D) (hspin : SectorBound M α D)
    (hC : 0 < C) (hε : 0 < ε) (hun : JacobiSeamData.Uniform C ε)
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (hj : 1 ≤ J) (hg : 1 ≤ g) (hz : 0 < z.1 ^ 2 + z.2 ^ 2)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (he : 1 ≤ E) (hb : 1 ≤ B)
    (hu : 2 ≤ U) (hr : 1 ≤ R) (hp : B ^ 2 * U ≤ R) (hv : 1 ≤ V) (c : Covers L V R U) :
    |selectedSum X z₀ H M g α z (Upper R)| ≤ UpperCost M H J g E B c D C ε τ / (boxP1 X : ℝ) ^ 2 := by
  rw [le_div_iff₀ (ScalePositive hX), ← abs_of_nonneg (ScalePositive hX).le,
    ← abs_mul, ← Normalize, SwapIdentity B R U]
  exact (abs_add_le _ _).trans (add_le_add (SwapError hX hM hα ht hτ he hb (by omega) hr hp)
    ((abs_add_le _ _).trans (add_le_add (ShortBound hd hspin hX hM hα hj hg hz)
      (MiddleBound hC hε hun hX hM hα hL ht hτ hv hu c))))

def Lower (R : ℕ) (x y : GaussianInt) :=
  (admissible x y).filter fun d => d * R ≤ oddPart x y

lemma LowerRange (hL : Nat.sqrt (2 * M) ≤ L)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    {d : ℕ} (hd : d ∈ Lower R x y) : d * R ≤ 2 * L ^ 2 := by
  have hm := z2Det_natAbs_le_of_mem_boxPrimOdd (point_mem hL hx) (point_mem hL hy)
  rw [point_det, Int.natAbs_neg] at hm
  exact (Finset.mem_filter.mp hd).2.trans ((Nat.div_le_self _ _).trans hm)

lemma UpperRange {σ : ℝ} (hL : Nat.sqrt (2 * M) ≤ L)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hr : 2 * (L : ℝ) ^ 2 < (L : ℝ) ^ (1 + σ) * R)
    {d : ℕ} (hd : d ∈ admissible x y) (hd' : (L : ℝ) ^ (1 + σ) ≤ d) :
    d ∈ Upper R x y := by
  refine Finset.mem_filter.mpr ⟨hd, lt_of_not_ge fun h => ?_⟩
  have hm := LowerRange hL hx hy (R := R) (d := d) (Finset.mem_filter.mpr ⟨hd, h⟩)
  exact (hr.trans_le (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _))).not_ge (by exact_mod_cast hm)


open Filter

def Bin (R : ℕ) (A : Finset ℕ) (p : ℕ × ℕ) :=
  (Finset.Icc 1 R).filter fun a => p.1 * a ∈ A ∧ Nat.log 2 a = p.2

def Indices (R V : ℕ) (A : Finset ℕ) :=
  (Finset.Icc 1 V ×ˢ Finset.range (Nat.log 2 R + 1)).filter fun p => (Bin R A p).Nonempty

def Count (R V : ℕ) := V * (Nat.log 2 R + 1)

def Saving (L : ℕ) (σ : ℝ) := (L : ℝ) ^ 4 / (L : ℝ) ^ (3 * σ)

def GoodCover (c : Cover L V A) (R : ℕ) (C ε σ : ℝ) :=
  c.blocks.card ≤ Count R V ∧ ∀ v ∈ c.blocks, v.cost C ε ≤ Saving L σ

private lemma BinRange {p : ℕ × ℕ} {a : ℕ} (ha : a ∈ Bin R A p) :
    2 ^ p.2 ≤ a ∧ a < 2 * 2 ^ p.2 := by
  obtain ⟨h, _, hi⟩ := Finset.mem_filter.mp ha
  rw [← hi]
  exact ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (Finset.mem_Icc.mp h).1),
    by simpa only [pow_succ', Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) a⟩

private lemma BuildCover {C ε σ : ℝ} (hA : ∀ r ∈ A, 1 ≤ r ∧ r ≤ R)
    (hv : ∀ p ∈ Indices R V A, ∃ v : Block L, v.b = p.1 ∧ v.A = Bin R A p ∧
      v.cost C ε ≤ Saving L σ) :
    ∃ c : Cover L V A, GoodCover c R C ε σ := by
  let I := Indices R V A
  have h : ∀ p : ↥I, ∃ v : Block L, v.b = p.val.1 ∧ v.A = Bin R A p.val ∧
      v.cost C ε ≤ Saving L σ := fun p => hv _ p.property
  choose f hf using h
  let S := I.attach.image f
  have hsep : Separated S := by
    intro v h₁ w h₂ hne he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [(hf p).1, (hf q).1] at he
    rw [(hf p).2.1, (hf q).2.1]
    refine Finset.disjoint_left.mpr fun a ha ha' => hne (congrArg f (Subtype.ext ?_))
    exact Prod.ext he ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp ha').2.2)
  have hin : ∀ v ∈ S, ∀ a ∈ v.A, v.b * a ∈ A := by
    intro v hv a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    rw [(hf p).2.1] at ha
    rw [(hf p).1]
    exact (Finset.mem_filter.mp ha).2.1
  have hout : ∀ r ∈ A, ∀ b ∈ r.divisors, b ≤ V → ∃ v ∈ S, v.b = b ∧ r / b ∈ v.A := by
    intro r hr b hb hb'
    have hd := Nat.dvd_of_mem_divisors hb
    obtain ⟨hr₁, hr₂⟩ := hA r hr
    have hb₁ := Nat.pos_of_dvd_of_pos hd hr₁
    have ha₁ := Nat.div_pos (Nat.le_of_dvd hr₁ hd) hb₁
    have ha₂ := (Nat.div_le_self r b).trans hr₂
    let p := (b, Nat.log 2 (r / b))
    have ha : r / b ∈ Bin R A p := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, ha₂⟩,
      by dsimp only [p]; rwa [Nat.mul_div_cancel' hd], rfl⟩
    have hp : p ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb₁, hb'⟩, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.log_mono_right (b := 2) ha₂))⟩, _, ha⟩
    let i : ↥I := ⟨p, hp⟩
    exact ⟨f i, Finset.mem_image.mpr ⟨i, I.mem_attach i, rfl⟩, (hf i).1,
      by rw [(hf i).2.1]; exact ha⟩
  refine ⟨⟨S, hsep, hin, hout⟩, ?_, ?_⟩
  · change S.card ≤ Count R V
    apply Finset.card_image_le.trans
    rw [Finset.card_attach]
    unfold I Indices
    exact (Finset.card_filter_le _ _).trans (by simp [Count])
  · intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hf p).2.2


theorem EventuallyCovers {σ ε C : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000)
    (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ σ / 3) :
    ∀ᶠ L : ℕ in atTop, ∀ {V R U : ℕ}, 1 ≤ V → 2 ≤ U →
      (2 * (V : ℝ)) * (L : ℝ) ^ (16 * σ) ≤ U → (R : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) →
      ∃ c : Covers L V R U, ∀ s, GoodCover (c s) R C ε σ := by
  filter_upwards [eventually_direct_block hσ hσ' hC hε hε'] with L hdir
  intro V R U hv hu hlo hhi
  suffices h : ∀ s, ∃ c : Cover L V (Middle R U s), GoodCover c R C ε σ by
    choose c hc using h
    exact ⟨c, hc⟩
  intro s
  have ha (r) (hr : r ∈ Middle R U s) :
      (1 ≤ r ∧ r ≤ R) ∧ Odd r ∧ Squarefree r ∧ 2 ≤ r := by
    obtain ⟨hr', hr''⟩ := Finset.mem_filter.mp hr
    obtain ⟨h, h', ho, hs⟩ := mem_oddSqf_iff.mp hr'
    exact ⟨⟨h, h'.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))⟩, ho, hs, hu.trans hr''⟩
  apply BuildCover (fun r hr => (ha r hr).1)
  intro p hp
  obtain ⟨hp', a, hpa⟩ := Finset.mem_filter.mp hp
  obtain ⟨hb, hb'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp').1
  obtain ⟨hl, hh⟩ := BinRange hpa
  have hmem := (Finset.mem_filter.mp hpa).2.1
  have hlow : U ≤ V * (2 * 2 ^ p.2) :=
    (Finset.mem_filter.mp hmem).2.trans (Nat.mul_le_mul hb' hh.le)
  have hl' : (L : ℝ) ^ (16 * σ) ≤ ((2 ^ p.2 : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (V : ℝ) by positivity)
    refine hlo.trans ?_
    rw [mul_assoc, mul_left_comm]
    exact_mod_cast hlow
  have hh' : ((2 ^ p.2 : ℕ) : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) :=
    (Nat.cast_le.mpr (hl.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hpa).1).2)).trans hhi
  obtain ⟨v, hb'', he, _, hc⟩ := hdir (A := Bin R (Middle R U s) p) hl' hh' hb
    (fun a ha' => (ha _ (Finset.mem_filter.mp ha').2.1).2) (fun _ => BinRange)
  exact ⟨v, hb'', he, hc⟩

private lemma FamilyMax {Y : ℝ} (hy : 0 ≤ Y) {W : ℕ → ℕ → ℝ}
    (h : ∀ s ∈ oddIcc B, ∀ k ∈ oddSqf B, W s (s ^ 2 * k ^ 2) ≤ Y) :
    FamilyCost B W ≤ (B : ℝ) ^ 2 * Y := by
  have h₁ : (oddIcc B).card ≤ B := (Finset.card_filter_le _ _).trans (by simp)
  have h₂ : (oddSqf B).card ≤ B := (Finset.card_le_card (show oddSqf B ⊆ Finset.Icc 1 B from
    fun _ h => Finset.mem_Icc.mpr ⟨(mem_oddSqf_iff.mp h).1, (mem_oddSqf_iff.mp h).2.1⟩)).trans (by simp)
  refine (Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun k hk => h s hs k hk).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul h₁ h₂) hy

private lemma MaxN {s k : ℕ} (hs : s ∈ oddIcc B) (hk : k ∈ oddSqf B) :
    s ^ 2 * k ^ 2 ≤ B ^ 4 := by
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have h' := (mem_oddSqf_iff.mp hk).2.1
  rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring]
  gcongr

def MidMax (M L B R V : ℕ) (τ σ : ℝ) :=
  (B : ℝ) ^ 2 * (tailCost M V τ + (Count R V : ℝ) *
    ((B : ℝ) ^ 4 * (4 * (z8EvenOdd.card * Saving L σ))))

lemma MiddleMax {C ε τ σ : ℝ} (ht : 0 ≤ τ) (c : Covers L V R U)
    (hgood : ∀ s, GoodCover (c s) R C ε σ) :
    MiddleCost M B c C ε τ ≤ MidMax M L B R V τ σ := by
  have hS : 0 ≤ Saving L σ := by unfold Saving; positivity
  apply FamilyMax (by unfold tailCost; positivity)
  intro s hs k hk
  obtain ⟨hcard, hc⟩ := hgood s
  apply add_le_add le_rfl
  let n := s ^ 2 * k ^ 2
  have hd : n.divisors.card ≤ B ^ 4 := by
    have hsub : n.divisors ⊆ Finset.Icc 1 n := by
      intro d h
      obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp h
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
    exact (Finset.card_le_card hsub).trans (by simpa using MaxN hs hk)
  let W := (B : ℝ) ^ 4 * (4 * (z8EvenOdd.card * Saving L σ))
  calc
    _ ≤ ∑ _v ∈ (c s).blocks, W := by
      refine Finset.sum_le_sum fun v hv => ?_
      unfold PieceCost W
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc v hv) (Nat.cast_nonneg _)) (by norm_num))
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by unfold W; positivity)

def ShortMax (M H J g B U : ℕ) (D : ℝ) :=
  (B : ℝ) ^ 2 * (U * FlipCost M H J g (B ^ 4) U D)

lemma ShortMaximum {D : ℝ} (hd : 0 < D) : ShortCost M H J g B U D ≤ ShortMax M H J g B U D := by
  have hf : 0 ≤ FlipCost M H J g (B ^ 4) U D := by
    unfold FlipCost MeshCost CellCost
    positivity
  apply FamilyMax (by positivity)
  intro s hs k hk
  have hn := MaxN hs hk
  have hc : (Short U s).card ≤ U := by
    have hh : Short U s ⊆ Finset.Icc 1 U := fun r hr => Finset.mem_Icc.mpr
      ⟨(mem_oddSqf_iff.mp hr).1, (mem_oddSqf_iff.mp hr).2.1.trans (Nat.sub_le _ _)⟩
    exact (Finset.card_le_card hh).trans (by simp)
  calc
    _ ≤ ∑ _r ∈ Short U s, FlipCost M H J g (B ^ 4) U D := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hu : r ≤ U := (mem_oddSqf_iff.mp hr).2.1.trans (Nat.sub_le _ _)
      unfold FlipCost MeshCost CellCost Modulus
      gcongr
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hf


def JointCost (M H J g E B R U V L : ℕ) (D τ σ : ℝ) :=
  ErrorCost M E B R τ + (ShortMax M H J g B U D + MidMax M L B R V τ σ)

theorem JointBound {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000) :
    ∃ D > 0, ∃ N : ℕ, 100000 ≤ N ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {X z₀ H M g J E B R U V : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ} {τ : ℝ},
      N ≤ X → ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
      1 ≤ M → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
      1 ≤ J → 1 ≤ g → 0 < z.1 ^ 2 + z.2 ^ 2 → 0 ≤ τ → TauControl M τ →
      1 ≤ E → 1 ≤ B → 2 ≤ U → 1 ≤ R → B ^ 2 * U ≤ R → 1 ≤ V →
      (2 * (V : ℝ)) * (L : ℝ) ^ (16 * σ) ≤ U → (R : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) →
      |selectedSum X z₀ H M g α z (Upper R)| ≤
        JointCost M H J g E B R U V L D τ σ / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨D, N, hd, hn, hspin⟩ := AlphaSectors
  have hε : 0 < σ / 3 := by positivity
  obtain ⟨C, hc, hun⟩ := heath_brown_quad_large_sieve_uniform_box hε
  refine ⟨D, hd, N, hn, ?_⟩
  filter_upwards [EventuallyCovers hσ hσ' hc hε le_rfl] with L hcover
  intro X z₀ H M g J E B R U V α z τ hx hlo hhi hm hα hl hj hg hz ht hτ he hb hu hr hp hv h₁ h₂
  obtain ⟨c, hgood⟩ := hcover hv hu h₁ h₂
  exact (UpperBound hd (hspin hx hlo hhi hα) hc hε hun (hn.trans hx) hm hα hl hj hg hz ht hτ
    he hb hu hr hp hv c).trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (add_le_add (ShortMaximum hd) (MiddleMax ht c hgood))) (sq_nonneg _))

def LowerResidual (s : Finset (Block L)) (T R : ℕ) (x y : GaussianInt) :=
  (residual s T x y).filter fun d => d * R ≤ oddPart x y

def Below (s : Finset (Block L)) (M R : ℕ) :=
  ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M, detIm x y ≠ 0 →
    ∀ v ∈ s, ∀ d ∈ block v.b v.A x y, d * R ≤ oddPart x y

def Removed (T R : ℕ) (x y : GaussianInt) :=
  (Upper R x y).filter fun d => T < part x d

lemma ResidualSplit {s : Finset (Block L)} (hs : Below s M R) (T : ℕ) :
    selectedSum X z₀ H M g α z (residual s T) + selectedSum X z₀ H M g α z (Removed T R) =
    selectedSum X z₀ H M g α z (LowerResidual s T R) + selectedSum X z₀ H M g α z (Upper R) := by
  simp only [selectedSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hne, _⟩ := Finset.mem_filter.mp hy
  have he : (residual s T x y).filter (fun d => ¬ d * R ≤ oddPart x y) =
      (Upper R x y).filter (fun d => ¬ T < part x d) := by
    ext d
    simp only [WeightedJacobi.residual, Upper, remaining, Finset.mem_filter, Finset.mem_sdiff,
      not_le, not_lt, Finset.mem_biUnion]
    constructor
    · exact fun ⟨⟨⟨h, _⟩, hb⟩, hq⟩ => ⟨⟨h, hq⟩, hb⟩
    · rintro ⟨⟨h, hq⟩, hb⟩
      refine ⟨⟨⟨h, ?_⟩, hb⟩, hq⟩
      rintro ⟨v, hv, hd⟩
      exact hq.not_ge (hs x hx y hy hne v hv d hd)
  let f d := (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)
  have h1 := Finset.sum_filter_add_sum_filter_not (residual s T x y)
    (fun d => d * R ≤ oddPart x y) f
  have h2 := Finset.sum_filter_add_sum_filter_not (Upper R x y) (fun d => T < part x d) f
  rw [he] at h1
  unfold LowerResidual Removed
  rw [← mul_add, ← mul_add]
  congr 1
  dsimp only [f] at h1 h2
  rw [← h1, ← h2]
  ring

theorem ResidualBound {s : Finset (Block L)} {T : ℕ} {W F τ : ℝ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α)
    (ht : 0 ≤ τ) (hτ : TauControl M τ) (hT : 1 ≤ T) (hs : Below s M R)
    (hlo : |selectedSum X z₀ H M g α z (LowerResidual s T R)| ≤ F / (boxP1 X : ℝ) ^ 2)
    (hup : |selectedSum X z₀ H M g α z (Upper R)| ≤ W / (boxP1 X : ℝ) ^ 2) :
    |selectedSum X z₀ H M g α z (residual s T)| ≤ (F + W + tailCost M T τ) / (boxP1 X : ℝ) ^ 2 := by
  have h := large_part_bound (z₀ := z₀) (H := H) (g := g) hX hM hα hT ht hτ z
    (Removed T R) (fun _ _ _ hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1)
    (fun _ _ _ hd => (Finset.mem_filter.mp hd).2)
  rw [eq_sub_of_add_eq (ResidualSplit (X := X) (z₀ := z₀) (H := H) (g := g) (α := α)
    (z := z) hs T), add_div, add_div]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlo hup)) h)


/- Sufficient inequalities for a saving by a factor P. They keep the spin
loss, boundary loss, divisor tails and line estimates independently visible. -/

lemma StripSaving (hM : 1 ≤ M) (hj : 1 ≤ J) (hjr : J ≤ Radius M) :
    (StripCost M J : ℝ) ≤ 144 * M / J := by
  have hj' : (0 : ℝ) < J := by exact_mod_cast hj
  have h1 : 1 ≤ (Radius M : ℝ) / J := by
    rw [le_div_iff₀ hj', one_mul]; exact_mod_cast hjr
  have hs : (Stride M J : ℝ) ≤ 9 * (Radius M : ℝ) / J := by
    have h := Nat.floor_le (show 0 ≤ 4 * Width M J by unfold Width; positivity)
    unfold Stride
    rw [Nat.cast_add, Nat.cast_one]
    unfold Width at *
    rw [mul_div_assoc]
    linarith
  have hr : (Radius M : ℝ) ^ 2 ≤ 8 * M := by
    have hsq := Nat.sqrt_le (2 * M)
    have ht : 1 ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (show Radius M ^ 2 ≤ 8 * M by unfold Radius; nlinarith)
  have hL : ((2 * Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) ≤ 2 * Radius M := by
    exact_mod_cast (show 2 * Nat.sqrt (2 * M) + 1 ≤ 2 * Radius M by unfold Radius; omega)
  unfold StripCost
  rw [Nat.cast_mul]
  refine (mul_le_mul hL hs (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [le_div_iff₀ hj']
  field_simp
  linarith

variable {P D τ σ : ℝ}

def SpinLoss (g B U : ℕ) := Modulus g (B ^ 4) U

set_option maxHeartbeats 600000 in
lemma ShortSaving (hp : 0 < P) (hm : 1 ≤ M) (hj : 1 ≤ J) (hjr : J ≤ Radius M)
    (hmesh : ((3 + H * 2 : ℕ) : ℝ) * (B : ℝ) ^ 2 * U * P ≤ J)
    (hspin : (J : ℝ) ^ 2 * (SpinLoss g B U : ℝ) ^ 6 * D * (B : ℝ) ^ 2 * U * P ≤
      (M : ℝ) ^ ((1 : ℝ) / 5000)) :
    ShortMax M H J g B U D ≤ 10000 * (M : ℝ) ^ 2 / P := by
  let Q := SpinLoss g B U
  let F := ((3 + H * 2 : ℕ) : ℝ)
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hj' : (0 : ℝ) < J := by exact_mod_cast hj
  have hs : (B : ℝ) ^ 2 * U * P * ((J : ℝ) * (8 * J * (Q * (Q : ℝ))) * CellCost M Q D)
      ≤ 8 * (M : ℝ) := by
    unfold CellCost
    rw [neg_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ M)]
    calc
      _ = (8 * M) * ((J : ℝ) ^ 2 * (Q : ℝ) ^ 6 * D * (B : ℝ) ^ 2 * U * P) /
          (M : ℝ) ^ ((1 : ℝ) / 5000) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hspin (by positivity))
  have hb : (B : ℝ) ^ 2 * U * P * (F * StripCost M J) ≤ 144 * (M : ℝ) := by
    calc
      _ = (F * (B : ℝ) ^ 2 * U * P) * StripCost M J := by ring
      _ ≤ (J : ℝ) * (144 * M / J) := mul_le_mul hmesh (StripSaving hm hj hjr)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by field_simp
  have h1 : (B : ℝ) ^ 2 * U * P ≤ 2 * M := by
    have hF : 1 ≤ F := by unfold F; push_cast; linarith [Nat.cast_nonneg (α := ℝ) H]
    have hl : Radius M ≤ 2 * M := by
      have h₁ := Nat.sqrt_le (2 * M)
      have h₂ : 1 ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by omega)
      unfold Radius
      by_cases h₃ : Nat.sqrt (2 * M) = 1
      · omega
      · nlinarith
    exact (le_mul_of_one_le_left (by positivity) hF).trans ((le_of_eq (by ring)).trans
      (hmesh.trans (by exact_mod_cast hjr.trans hl)))
  rw [le_div_iff₀ hp]
  change (B : ℝ) ^ 2 * (U * (16 * (M : ℝ) * (4 *
    ((J : ℝ) * (8 * J * (Q * (Q : ℝ))) * CellCost M Q D + F * StripCost M J + 1)))) * P ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs hm'.le, mul_le_mul_of_nonneg_left hb hm'.le,
    mul_le_mul_of_nonneg_left h1 hm'.le, sq_nonneg (M : ℝ)]

lemma MidSaving (hp : 0 < P) (hv : 1 ≤ V) (hl : 1 ≤ L)
    (hsize : (L : ℝ) ^ 2 ≤ 2 * M)
    (hpart : (B : ℝ) ^ 2 * τ * P ≤ V)
    (hline : (B : ℝ) ^ 6 * Count R V * P ≤ (L : ℝ) ^ (3 * σ)) :
    MidMax M L B R V τ σ ≤ (2048 + 16 * (z8EvenOdd.card : ℝ)) * (M : ℝ) ^ 2 / P := by
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  have hl' : (0 : ℝ) < L := by exact_mod_cast hl
  have htail : (B : ℝ) ^ 2 * tailCost M V τ * P ≤ 2048 * (M : ℝ) ^ 2 := by
    unfold tailCost
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hpart (sq_nonneg (M : ℝ))]
  have hs := pow_le_pow_left₀ (sq_nonneg _) hsize 2
  have hblock : (B : ℝ) ^ 2 * ((Count R V : ℝ) *
      ((B : ℝ) ^ 4 * (4 * (z8EvenOdd.card * Saving L σ)))) * P ≤
      16 * (z8EvenOdd.card : ℝ) * (M : ℝ) ^ 2 := by
    unfold Saving
    field_simp
    have h := mul_le_mul hline hs (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) z8EvenOdd.card)]
  unfold MidMax
  rw [le_div_iff₀ hp]
  linarith only [htail, hblock]


def LogFactor (M : ℕ) := Real.log (2 * (M : ℝ)) + 1

def SmallFactor (E R : ℕ) := Real.log ((E * R : ℕ) : ℝ) + 1

def Loss (B : ℕ) := 1 + 2 * (B : ℝ) ^ 2

lemma ErrorSaving (hp : 0 < P) (he : 1 ≤ E) (hb : 1 ≤ B)
    (hs : Loss B * ((E * R : ℕ) : ℝ) * SmallFactor E R ^ 2 * P ≤ M)
    (htwo : Loss B * LogFactor M ^ 2 * P ≤ E)
    (hsq : (1 + τ) * LogFactor M ^ 10 * P ≤ B) :
    ErrorCost M E B R τ ≤ 14976 * (M : ℝ) ^ 2 / P := by
  have he' : (0 : ℝ) < E := by exact_mod_cast he
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have h₁ : Loss B * (288 * M * ((E * R : ℕ) : ℝ) * SmallFactor E R ^ 2) * P ≤
      288 * (M : ℝ) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) M)]
  have h₂ : Loss B * (1152 * (M : ℝ) ^ 2 * LogFactor M ^ 2 / E) * P ≤ 1152 * (M : ℝ) ^ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left htwo (sq_nonneg (M : ℝ))]
  have h₃ : (1 + τ) * (2304 * (M : ℝ) ^ 2 * LogFactor M ^ 10 / B) * P ≤ 2304 * (M : ℝ) ^ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (M : ℝ))]
  rw [le_div_iff₀ hp]
  unfold Loss SmallFactor LogFactor at *
  unfold ErrorCost
  linarith only [h₁, h₂, h₃]

def Constant := 27024 + 16 * (z8EvenOdd.card : ℝ)

structure Parameters (M H J g E B R U V L : ℕ) (D τ σ P : ℝ) : Prop where
  positive : 0 < P
  side : 1 ≤ L
  size : (L : ℝ) ^ 2 ≤ 2 * M
  mesh : 1 ≤ J
  radius : J ≤ Radius M
  two : 1 ≤ E
  square : 1 ≤ B
  short : 2 ≤ U
  cutoff : 1 ≤ R
  room : B ^ 2 * U ≤ R
  partLimit : 1 ≤ V
  lower : (2 * (V : ℝ)) * (L : ℝ) ^ (16 * σ) ≤ U
  upper : (R : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ)
  boundary : ((3 + H * 2 : ℕ) : ℝ) * (B : ℝ) ^ 2 * U * P ≤ J
  spin : (J : ℝ) ^ 2 * (SpinLoss g B U : ℝ) ^ 6 * D * (B : ℝ) ^ 2 * U * P ≤
    (M : ℝ) ^ ((1 : ℝ) / 5000)
  large : (B : ℝ) ^ 2 * τ * P ≤ V
  line : (B : ℝ) ^ 6 * Count R V * P ≤ (L : ℝ) ^ (3 * σ)
  small : Loss B * ((E * R : ℕ) : ℝ) * SmallFactor E R ^ 2 * P ≤ M
  even : Loss B * LogFactor M ^ 2 * P ≤ E
  sq : (1 + τ) * LogFactor M ^ 10 * P ≤ B

lemma JointSaving (hm : 1 ≤ M) (h : Parameters M H J g E B R U V L D τ σ P) :
    JointCost M H J g E B R U V L D τ σ ≤ Constant * (M : ℝ) ^ 2 / P := by
  refine (add_le_add (ErrorSaving h.positive h.two h.square h.small h.even h.sq)
    (add_le_add (ShortSaving h.positive hm h.mesh h.radius h.boundary h.spin)
      (MidSaving h.positive h.partLimit h.side h.size h.large h.line))).trans_eq ?_
  unfold Constant
  ring

theorem UpperSaving (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000) :
    ∃ D > 0, ∃ N : ℕ, 100000 ≤ N ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {X z₀ H M g J E B R U V : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ} {τ P : ℝ},
      N ≤ X → ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
      1 ≤ M → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
      1 ≤ g → 0 < z.1 ^ 2 + z.2 ^ 2 → 0 ≤ τ → TauControl M τ →
      Parameters M H J g E B R U V L D τ σ P →
      |selectedSum X z₀ H M g α z (Upper R)| ≤
        Constant * (M : ℝ) ^ 2 / P / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨D, hd, N, hn, h⟩ := JointBound hσ hσ'
  refine ⟨D, hd, N, hn, ?_⟩
  filter_upwards [h] with L hl
  intro X z₀ H M g J E B R U V α z τ P hx hlo hhi hm hα hL hg hz ht hτ p
  exact (hl hx hlo hhi hm hα hL p.mesh hg hz ht hτ p.two p.square p.short p.cutoff p.room
    p.partLimit p.lower p.upper).trans (div_le_div_of_nonneg_right (JointSaving hm p) (sq_nonneg _))


/- A common scale for the power savings. The large integer exponents allow
the H-dependent mesh to be chosen after the complementary divisor split. -/

variable {T : ℕ}

def Mesh (H T : ℕ) := (3 + H * 2) * T ^ 1670

structure Scale (M H g R L T : ℕ) (D σ : ℝ) : Prop where
  base : 3 ≤ T
  side : 1 ≤ L
  size : (L : ℝ) ^ 2 ≤ 2 * M
  modulus : g ≤ T
  coefficient : D ≤ T
  density : ((3 + H * 2 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 16000 ≤ (M : ℝ) ^ ((1 : ℝ) / 5000)
  room : T ^ 1668 ≤ R
  lower : (L : ℝ) ^ (16 * σ) ≤ (T : ℝ) ^ 1600
  upper : (R : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ)
  power : (T : ℝ) ^ 200 ≤ (L : ℝ) ^ (3 * σ)
  length : T ^ 100 * R ≤ M
  logM : LogFactor M ≤ T
  logR : Nat.log 2 R + 1 ≤ T

private lemma PowerLe {a b : ℕ} (h : 1 ≤ (T : ℝ)) (hab : a ≤ b) :
    (T : ℝ) ^ a ≤ (T : ℝ) ^ b := pow_le_pow_right₀ h hab

set_option maxHeartbeats 700000 in
private lemma MeshFits (hm : 1 ≤ M) (ht : 1 ≤ T)
    (hd : ((3 + H * 2 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 16000 ≤ (M : ℝ) ^ ((1 : ℝ) / 5000)) :
    Mesh H T ≤ Radius M := by
  have hs : (Mesh H T : ℝ) ^ 2 ≤ M := by
    have h : 1 ≤ (T : ℝ) := by exact_mod_cast ht
    calc
      _ = ((3 + H * 2 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 3340 := by
        unfold Mesh
        rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (PowerLe h (by decide : 3340 ≤ 16000))
        (sq_nonneg _)).trans (hd.trans ((Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hm : 1 ≤ (M : ℝ)) (by norm_num : (1 : ℝ) / 5000 ≤ 1)).trans_eq
          (Real.rpow_one _)))
  have h : Mesh H T ^ 2 ≤ M := by exact_mod_cast hs
  have hh : Mesh H T ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  exact hh.trans (Nat.le_succ _)

set_option maxHeartbeats 1200000 in
private lemma SpinFits (ht : 3 ≤ T) (hg : g ≤ T) (hc : D ≤ T)
    (hd : ((3 + H * 2 : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 16000 ≤ (M : ℝ) ^ ((1 : ℝ) / 5000)) :
    (Mesh H T : ℝ) ^ 2 * (SpinLoss g (T ^ 14) (T ^ 1640) : ℝ) ^ 6 * D *
      ((T ^ 14 : ℕ) : ℝ) ^ 2 * ((T ^ 1640 : ℕ) : ℝ) * T ≤ (M : ℝ) ^ ((1 : ℝ) / 5000) := by
  let t := (T : ℝ)
  let F := ((3 + H * 2 : ℕ) : ℝ)
  have h : 1 ≤ t := by unfold t; exact_mod_cast (show 1 ≤ T by omega)
  have h8 : 8 ≤ t ^ 2 := by
    have hh : 3 ≤ t := by unfold t; exact_mod_cast ht
    nlinarith only [hh]
  have hq : (SpinLoss g (T ^ 14) (T ^ 1640) : ℝ) ≤ t ^ 1699 := by
    unfold SpinLoss Modulus
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    calc
      _ ≤ t ^ 2 * t * ((t ^ 14) ^ 4 * t ^ 1640) := by
        rw [Nat.cast_ofNat]; gcongr; unfold t; exact_mod_cast hg
      _ = _ := by ring
  have ht' : 0 ≤ t := zero_le_one.trans h
  refine le_trans ?_ hd
  rw [Mesh, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  calc
    _ ≤ (F * t ^ 1670) ^ 2 * (t ^ 1699) ^ 6 * t * (t ^ 14) ^ 2 * t ^ 1640 * t := by
      apply mul_le_mul_of_nonneg_right _ ht'
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht' 1640)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 6))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 6) (sq_nonneg _)) ht'
    _ = F ^ 2 * t ^ 15204 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (PowerLe h (by decide : 15204 ≤ 16000)) (sq_nonneg _)

private lemma LogFactorMono (hm : 1 ≤ M) {m : ℕ} (h : 1 ≤ m) (h' : m ≤ M) :
    0 ≤ Real.log (m : ℝ) + 1 ∧ Real.log (m : ℝ) + 1 ≤ LogFactor M := by
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast h
  exact ⟨add_nonneg (Real.log_nonneg h1) zero_le_one,
    (add_le_add (Real.log_le_log (zero_lt_one.trans_le h1)
      (by exact_mod_cast (show m ≤ 2 * M by omega))) le_rfl)⟩

set_option maxHeartbeats 1400000 in
lemma ParametersOfScale (hm : 1 ≤ M) (h : Scale M H g R L T D σ) :
    Parameters M H (Mesh H T) g (T ^ 36) (T ^ 14) R (T ^ 1640) (T ^ 34) L D T σ T := by
  have ht := h.base
  have ht1 : 1 ≤ T := by omega
  have ht' : (3 : ℝ) ≤ T := by exact_mod_cast ht
  have h1 : (1 : ℝ) ≤ T := by linarith
  have hr : 1 ≤ R := (Nat.one_le_pow _ _ ht1).trans h.room
  have hℓ : 0 ≤ LogFactor M := add_nonneg (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2 * M by omega))) zero_le_one
  have h₀ : 1 ≤ T ^ 36 * R := Nat.mul_pos (Nat.one_le_pow _ _ ht1) hr
  have hs := LogFactorMono hm h₀ ((Nat.mul_le_mul_right R
    (Nat.pow_le_pow_right ht1 (by decide : 36 ≤ 100))).trans h.length)
  have hloss : Loss (T ^ 14) ≤ (T : ℝ) ^ 29 := by
    unfold Loss
    rw [Nat.cast_pow, ← pow_mul]
    change 1 + 2 * (T : ℝ) ^ 28 ≤ _
    rw [pow_succ (T : ℝ) 28]
    linarith only [one_le_pow₀ (n := 28) h1, mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (T : ℝ) ^ 28)]
  refine ⟨by positivity, h.side, h.size, by unfold Mesh; exact Nat.succ_le_of_lt (by positivity),
    MeshFits hm ht1 h.density, Nat.one_le_pow _ _ ht1, Nat.one_le_pow _ _ ht1, ?_, hr, ?_,
    Nat.one_le_pow _ _ ht1, ?_, h.upper, ?_, SpinFits ht h.modulus h.coefficient h.density,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 2 ≤ T by omega).trans (Nat.le_self_pow (show 1640 ≠ 0 by omega) T)
  · rw [← pow_mul, ← pow_add]
    exact h.room
  · rw [Nat.cast_pow, Nat.cast_pow]
    calc
      _ ≤ ((T : ℝ) * T ^ (34 : ℕ)) * (T : ℝ) ^ 1600 := by
        gcongr; linarith; exact h.lower
      _ = (T : ℝ) ^ 1635 := by ring
      _ ≤ _ := PowerLe h1 (by decide)
  · rw [Mesh, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    calc
      _ = ((3 + H * 2 : ℕ) : ℝ) * (T : ℝ) ^ 1669 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (PowerLe h1 (by decide)) (Nat.cast_nonneg _)
  · rw [Nat.cast_pow, Nat.cast_pow]
    exact le_trans (le_of_eq (show ((T : ℝ) ^ 14) ^ 2 * T * T = (T : ℝ) ^ 30 by ring))
      (PowerLe h1 (by decide))
  · unfold Count
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    calc
      _ ≤ ((T : ℝ) ^ 14) ^ 6 * ((T : ℝ) ^ 34 * T) * T := by gcongr; exact h.logR
      _ = (T : ℝ) ^ 120 := by ring
      _ ≤ _ := (PowerLe h1 (by decide : 120 ≤ 200)).trans h.power
  · have hsf : 0 ≤ SmallFactor (T ^ 36) R := hs.1
    have hsf' : SmallFactor (T ^ 36) R ≤ T := hs.2.trans h.logM
    calc
      _ ≤ (T : ℝ) ^ 29 * ((T ^ 36 * R : ℕ) : ℝ) * (T : ℝ) ^ 2 * T := by gcongr
      _ = (T : ℝ) ^ 68 * R := by push_cast; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (PowerLe h1 (by decide : 68 ≤ 100))
        (Nat.cast_nonneg R)).trans (by exact_mod_cast h.length)
  · rw [Nat.cast_pow]
    calc
      _ ≤ (T : ℝ) ^ 29 * (T : ℝ) ^ 2 * T := by gcongr; exact h.logM
      _ = (T : ℝ) ^ 32 := by ring
      _ ≤ _ := PowerLe h1 (by decide)
  · rw [Nat.cast_pow]
    have h' : 1 + (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    calc
      _ ≤ (T : ℝ) ^ 2 * (T : ℝ) ^ 10 * T := by gcongr; exact h.logM
      _ = (T : ℝ) ^ 13 := by ring
      _ ≤ _ := PowerLe h1 (by decide)


def Gain (L : ℕ) (σ : ℝ) := ⌈(L : ℝ) ^ (σ / 100)⌉₊

def Cutoff (L : ℕ) (σ : ℝ) := ⌊(L : ℝ) ^ (1 - 6 * σ)⌋₊

private lemma Grows {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, C ≤ (L : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma GainBounds (hs : 0 < σ) :
    ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ (σ / 100) ≤ Gain L σ ∧
      (Gain L σ : ℝ) ≤ (L : ℝ) ^ (σ / 80) := by
  filter_upwards [eventually_ge_atTop 1, Grows (by positivity : 0 < σ / 400) 2] with L hl hg
  have h : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hp := zero_lt_one.trans_le h
  refine ⟨Nat.le_ceil _, ?_⟩
  calc
    _ ≤ (L : ℝ) ^ (σ / 100) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (L : ℝ) ^ (σ / 100) * 2 := by linarith [Real.one_le_rpow h (by positivity : 0 ≤ σ / 100)]
    _ ≤ (L : ℝ) ^ (σ / 100) * (L : ℝ) ^ (σ / 400) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

private lemma SmallLogs (hs : 0 < σ) :
    ∀ᶠ L : ℕ in atTop, Nat.log 2 L + 1 ≤ Gain L σ := by
  obtain ⟨C, _, hlog⟩ := nat_log2_add_one_le_rpow (show 0 < σ / 200 by positivity)
  filter_upwards [Grows (by positivity : 0 < σ / 200) C, eventually_ge_atTop 1] with L hc hL
  have hn : 0 < (L : ℝ) := by exact_mod_cast hL
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add, Nat.cast_one]
  refine (hlog L hL).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [← Real.rpow_add hn, show σ / 200 + σ / 200 = σ / 100 by ring]
  exact Nat.le_ceil _

private lemma PowGain {k : ℕ} (hl : 1 ≤ L)
    (hg : (Gain L σ : ℝ) ≤ (L : ℝ) ^ (σ / 80)) {b : ℝ} (h : σ / 80 * k ≤ b) :
    (Gain L σ : ℝ) ^ k ≤ (L : ℝ) ^ b := by
  have hl' : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hg k).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (L : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hl' h

private lemma GainPow {k : ℕ} (hl : 1 ≤ L) {b : ℝ} (h : b ≤ σ / 100 * k) :
    (L : ℝ) ^ b ≤ (Gain L σ : ℝ) ^ k := by
  have hl' : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  refine (Real.rpow_le_rpow_of_exponent_le hl' h).trans ?_
  rw [Real.rpow_mul_natCast (by positivity : 0 ≤ (L : ℝ))]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

private lemma ScaleOfSide (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000) (hl : 1 ≤ L)
    (hsize : (L : ℝ) ^ 2 ≤ 2 * M) (hm : (L : ℝ) ^ ((3 : ℝ) / 2) ≤ M)
    (hg : g ≤ Gain L σ) (hd : D ≤ Gain L σ) (ht : 3 ≤ Gain L σ)
    (hh : ((3 + H * 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((11 : ℝ) / 100000))
    (hlog : LogFactor M ≤ Gain L σ) (hlog' : Nat.log 2 L + 1 ≤ Gain L σ)
    (hbound : (Gain L σ : ℝ) ≤ (L : ℝ) ^ (σ / 80)) :
    Scale M H g (Cutoff L σ) L (Gain L σ) D σ := by
  have hl' : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hl0 := zero_lt_one.trans_le hl'
  have hu : (Cutoff L σ : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) := Nat.floor_le (by positivity)
  have hcut : Cutoff L σ ≤ L := by
    have h := Real.rpow_le_rpow_of_exponent_le hl' (show 1 - 6 * σ ≤ 1 by linarith)
    rw [Real.rpow_one] at h
    exact_mod_cast hu.trans h
  refine ⟨ht, hl, hsize, hg, hd, ?_, ?_, GainPow hl (by norm_num; linarith), hu,
    PowGain hl hbound (by norm_num; linarith), ?_, hlog, (Nat.succ_le_succ (Nat.log_mono_right hcut)).trans hlog'⟩
  · have hpow := PowGain (k := 16000) hl hbound (b := 1 / 20000) (by norm_num; linarith)
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2) hpow
      (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 5000))
    rw [← Real.rpow_mul_natCast hl0.le, ← Real.rpow_add hl0, ← Real.rpow_mul hl0.le]
    exact Real.rpow_le_rpow_of_exponent_le hl' (by norm_num)
  · apply Nat.le_floor
    rw [Nat.cast_pow]
    exact PowGain hl hbound (by norm_num; linarith)
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul (PowGain (k := 100) hl hbound (b := 1 / 2) (by norm_num; linarith))
      (Nat.cast_le.mpr hcut) (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_add_one hl0.ne']
    rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]
    exact hm


private lemma EventuallyTau (hs : 0 < σ) :
    ∀ᶠ L : ℕ in atTop, ∀ {M : ℕ}, Nat.sqrt (2 * M) ≤ L → TauControl M (Gain L σ) := by
  obtain ⟨N, hn⟩ := eventually_atTop.1 (eventually_divisor_cover (show 0 < σ / 200 by positivity))
  filter_upwards [eventually_ge_atTop N] with L hl
  intro M hL x hx y hy hne
  have ht : N ≤ L ^ 2 := hl.trans (Nat.le_self_pow (by decide) L)
  have hpos : 1 ≤ oddPart x y := Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hne)
  have hmax := z2Det_natAbs_le_of_mem_boxPrimOdd (point_mem hL hx) (point_mem hL hy)
  rw [point_det, Int.natAbs_neg] at hmax
  have hle : oddPart x y ≤ 2 * L ^ 2 := (Nat.div_le_self _ _).trans hmax
  refine (Nat.cast_le.mpr (hn _ ht _ hpos hle)).trans ((Nat.floor_le (by positivity)).trans ?_)
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (L : ℝ)), Nat.cast_ofNat,
    show 2 * (σ / 200) = σ / 100 by ring]
  exact Nat.le_ceil _

def Side (M : ℕ) := Nat.sqrt (2 * M)

private lemma Height {δ : ℝ} (hδ : δ ≤ 1 / 1000) (hx : 1 ≤ (X : ℝ))
    (hx' : 5 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000))
    (hl : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L)
    (hh : H ≤ ⌊(X : ℝ) ^ (δ / 100)⌋₊) :
    ((3 + H * 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((11 : ℝ) / 100000) := by
  have hh' : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
    (Nat.cast_le.mpr hh).trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
  calc
    _ ≤ 5 * (X : ℝ) ^ ((1 : ℝ) / 100000) := by
      push_cast
      linarith [Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 100000)]
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) / 100000) :=
      mul_le_mul_of_nonneg_right hx' (by positivity)
    _ = ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((11 : ℝ) / 100000) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_add (zero_lt_one.trans_le hx)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hl (by norm_num)

private lemma SideSize (h : 4 ≤ Side M) : (Side M : ℝ) ^ ((3 : ℝ) / 2) ≤ M := by
  have h₁ : 4 ≤ (Side M : ℝ) := by exact_mod_cast h
  have h₂ : (Side M : ℝ) ^ 2 ≤ 2 * M := by
    exact_mod_cast (show Side M ^ 2 ≤ 2 * M by rw [sq]; exact Nat.sqrt_le _)
  have hh : 2 ≤ (Side M : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num; exact h)
  have he : (Side M : ℝ) ^ ((3 : ℝ) / 2) * (Side M : ℝ) ^ ((1 : ℝ) / 2) =
      (Side M : ℝ) ^ 2 := by
    rw [← Real.rpow_add (by linarith : 0 < (Side M : ℝ)), show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num,
      Real.rpow_two]
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Side M : ℝ) ^ ((3 : ℝ) / 2))]

private lemma GainLower (hs : 0 < σ) (hL : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L) :
    (X : ℝ) ^ (σ / 1000) ≤ Gain L σ := by
  rw [show σ / 1000 = (1 : ℝ) / 10 * (σ / 100) by ring, Real.rpow_mul (Nat.cast_nonneg _)]
  exact (Real.rpow_le_rpow (by positivity) hL (by positivity)).trans (Nat.le_ceil _)

private lemma SizeX (hx : 4 ≤ X) (hhi : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊) :
    2 * M ≤ X := by
  have hx' : 4 ≤ (X : ℝ) := by exact_mod_cast hx
  have h : (M : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
  have h₂ : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have he : 2 * (M : ℝ) ≤ X := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg X)]
  exact_mod_cast he

private lemma XToScale (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000)
    (D : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ {M H g : ℕ} {δ : ℝ},
      ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
      δ ≤ 1 / 1000 → H ≤ ⌊(X : ℝ) ^ (δ / 100)⌋₊ → g ≤ ⌊(Real.log X) ^ 28⌋₊ →
      Scale M H g (Cutoff (Side M) σ) (Side M) (Gain (Side M) σ) D σ := by
  obtain ⟨N, hn, hxlog⟩ := eventually_mul_log_add_one_pow_le_rpow 1 28 (show 0 < σ / 1000 by positivity)
  obtain ⟨L₀, hL⟩ := eventually_atTop.1 ((GainBounds hs).and ((SmallLogs hs).and (eventually_ge_atTop 4)))
  filter_upwards [eventually_ge_atTop N, eventually_side_lower,
    Grows (by positivity : 0 < σ / 1000) D, Grows (by positivity : 0 < σ / 1000) 3,
    Grows (by norm_num : (0 : ℝ) < 1 / 1000000) 5, Grows (by norm_num : (0 : ℝ) < 1 / 10) L₀]
    with X hx hside hd ht hh' hl
  intro M H g δ hlo hhi hδ hh hg
  have hx' : 4 ≤ X := by omega
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hlo
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num)
  have hsl : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ Side M :=
    hside (δ := 0) le_rfl (M := M) (by simpa only [add_zero] using hlo) le_rfl
  obtain ⟨hb, hlog, h4⟩ := hL (Side M) (by exact_mod_cast hl.trans hsl)
  have hgain := GainLower hs hsl
  have hlogx : (Real.log (X : ℝ) + 1) ^ 28 ≤ Gain (Side M) σ :=
    (by simpa only [one_mul] using hxlog X hx : (Real.log (X : ℝ) + 1) ^ 28 ≤
      (X : ℝ) ^ (σ / 1000)).trans hgain
  have hx0 := Real.log_nonneg hx1
  refine ScaleOfSide hs hs' (by omega) ?_ (SideSize h4) ?_ (hd.trans hgain)
    (by exact_mod_cast ht.trans hgain) (Height hδ hx1 hh' hsl hh) ?_ hlog hb.2
  · exact_mod_cast (show Side M ^ 2 ≤ 2 * M by rw [sq]; exact Nat.sqrt_le _)
  · apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.cast_le.mpr hg).trans ((Nat.floor_le (by positivity)).trans
      ((pow_le_pow_left₀ hx0 (by linarith : Real.log (X : ℝ) ≤ Real.log X + 1) 28).trans hlogx))
  · unfold LogFactor
    exact (add_le_add (Real.log_le_log (by positivity)
      (by exact_mod_cast SizeX hx' hhi : 2 * (M : ℝ) ≤ X)) le_rfl).trans
      ((le_self_pow₀ (by linarith : 1 ≤ Real.log (X : ℝ) + 1) (by decide : 28 ≠ 0)).trans hlogx)


def High (M : ℕ) (σ : ℝ) := Upper (Cutoff (Side M) σ)

/-- A power saving uniform in all the original box parameters. -/
theorem EventuallyUpper (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000) :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g : ℕ} {δ : ℝ} {α : ℕ → ℝ} {z : ℝ × ℝ},
      ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
      δ ≤ 1 / 1000 → H ≤ ⌊(X : ℝ) ^ (δ / 100)⌋₊ → TypeIIAlphaSpec X M α →
      g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊ → 0 < z.1 ^ 2 + z.2 ^ 2 →
      |selectedSum X z₀ H M g α z (High M σ)| ≤
        Constant * (M : ℝ) ^ 2 / (X : ℝ) ^ (σ / 1000) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨D, _, N, hn, hbound⟩ := UpperSaving hs (by linarith)
  obtain ⟨L₀, hl⟩ := eventually_atTop.1 (hbound.and (EventuallyTau hs))
  filter_upwards [eventually_ge_atTop N, XToScale hs hs' D, eventually_side_lower,
    Grows (by norm_num : (0 : ℝ) < 1 / 10) L₀] with X hx hscale hside hl'
  intro z₀ H M g δ α z hlo hhi hδ hh hα hg hz
  have hsl : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ Side M :=
    hside (δ := 0) le_rfl (M := M) (by simpa only [add_zero] using hlo) le_rfl
  obtain ⟨hup, ht⟩ := hl (Side M) (by exact_mod_cast hl'.trans hsl)
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hlo
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx' (by norm_num)
  obtain ⟨hg', hg'', _⟩ := mem_oddSqfUpTo_iff.mp hg
  have hp := ParametersOfScale hm (hscale hlo hhi hδ hh hg'')
  exact (hup hx hlo hhi hm hα le_rfl hg' hz (Nat.cast_nonneg _) (ht le_rfl) hp).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by unfold Constant; positivity)
      (by positivity) (GainLower hs hsl)) (sq_nonneg _))

theorem EventuallyUpperLog (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g : ℕ} {δ : ℝ} {α : ℕ → ℝ} {z : ℝ × ℝ},
      ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ →
      δ ≤ 1 / 1000 → H ≤ ⌊(X : ℝ) ^ (δ / 100)⌋₊ → TypeIIAlphaSpec X M α →
      g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊ → 0 < z.1 ^ 2 + z.2 ^ 2 →
      |selectedSum X z₀ H M g α z (High M σ)| ≤
        (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ k)) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨N, hn, hlog⟩ := eventually_mul_log_add_one_pow_le_rpow (8 * Constant) k
    (show 0 < σ / 1000 by positivity)
  filter_upwards [eventually_ge_atTop N, EventuallyUpper hs hs'] with X hx hup
  intro z₀ H M g δ α z hlo hhi hδ hh hα hg hz
  refine (hup hlo hhi hδ hh hα hg hz).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have hpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hle : 8 * Constant * (Real.log X) ^ k ≤ (X : ℝ) ^ (σ / 1000) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (by linarith :
      Real.log (X : ℝ) ≤ Real.log X + 1) k) (by unfold Constant; positivity)).trans (hlog X hx)
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (M : ℝ))]

/-- Membership only. The cancellation estimate is for the full complementary
range, so this inclusion does not impose a sharp lower endpoint inside the sum. -/
theorem HighContains {ρ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000) (hρ : 7 * σ ≤ ρ)
    (hL : 1 ≤ Side M) (hpow : 5 ≤ (Side M : ℝ) ^ σ)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    {d : ℕ} (hd : d ∈ admissible x y) (hd' : (Side M : ℝ) ^ (1 + ρ) ≤ d) :
    d ∈ High M σ x y := by
  apply UpperRange (R := Cutoff (Side M) σ) (L := Side M) le_rfl hx hy _ hd hd'
  let l := (Side M : ℝ)
  have hl : 1 ≤ l := by unfold l; exact_mod_cast hL
  have hl0 := zero_lt_one.trans_le hl
  have h₁ : 5 ≤ l ^ (1 - 6 * σ) :=
    hpow.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have h₂ : l ^ (1 - 6 * σ) ≤ 2 * Cutoff (Side M) σ := by
    change l ^ (1 - 6 * σ) ≤ 2 * (⌊l ^ (1 - 6 * σ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one (l ^ (1 - 6 * σ))]
  have h₃ : 5 * l ^ 2 ≤ l ^ (1 + ρ) * (2 * Cutoff (Side M) σ) := by
    calc
      _ ≤ l ^ σ * l ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ ≤ l ^ (1 + ρ) * l ^ (1 - 6 * σ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hl0, ← Real.rpow_add hl0]
        exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  change 2 * l ^ 2 < l ^ (1 + ρ) * Cutoff (Side M) σ
  linarith [sq_pos_of_pos hl0]


def Overlap (s : Finset (Block L)) (T R : ℕ) (x y : GaussianInt) :=
  ((Upper R x y).filter fun d => part x d ≤ T) ∩ s.biUnion fun v => block v.b v.A x y

lemma OverlapSplit (s : Finset (Block L)) (T R : ℕ) :
    selectedSum X z₀ H M g α z (residual s T) + selectedSum X z₀ H M g α z (Removed T R) +
      selectedSum X z₀ H M g α z (Overlap s T R) =
    selectedSum X z₀ H M g α z (LowerResidual s T R) + selectedSum X z₀ H M g α z (Upper R) := by
  simp only [selectedSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  let A := (Upper R x y).filter fun d => ¬ T < part x d
  let F := s.biUnion fun v => block v.b v.A x y
  let f d := (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)
  have h₁ := Finset.sum_filter_add_sum_filter_not (residual s T x y)
    (fun d => d * R ≤ oddPart x y) f
  have h₂ := Finset.sum_filter_add_sum_filter_not (Upper R x y) (fun d => T < part x d) f
  have h₃ := Finset.sum_filter_add_sum_filter_not A (fun d => d ∈ F) f
  have he : A.filter (fun d => d ∈ F) = Overlap s T R x y := by
    ext d
    simp only [A, F, Overlap, Finset.mem_inter, Finset.mem_filter, not_lt]
  have he' : A.filter (fun d => ¬ d ∈ F) =
      (residual s T x y).filter (fun d => ¬ d * R ≤ oddPart x y) := by
    ext d
    simp only [A, F, Upper, WeightedJacobi.residual, remaining, Finset.mem_filter, Finset.mem_sdiff,
      not_lt, not_le]
    tauto
  rw [he, he'] at h₃
  unfold A at h₃
  unfold LowerResidual Removed
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  dsimp only [f] at h₁ h₂ h₃
  rw [← h₁, ← h₂, ← h₃]
  ring

def CollisionCost (M E K : ℕ) :=
  4 * (288 * (M : ℝ) * ((E * K : ℕ) : ℝ) * SmallFactor E K ^ 2 +
    1152 * (M : ℝ) ^ 2 * LogFactor M ^ 2 / E)

lemma OverlapBound {s : Finset (Block L)} {K : ℕ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (he : 1 ≤ E) (hk : 1 ≤ K)
    (hmax : ∀ v ∈ s, ∀ a ∈ v.A, v.b * a * R ≤ K) (T : ℕ) :
    |selectedSum X z₀ H M g α z (Overlap s T R)| ≤ CollisionCost M E K / (boxP1 X : ℝ) ^ 2 := by
  rw [le_div_iff₀ (ScalePositive hX), ← abs_of_nonneg (ScalePositive hX).le,
    ← abs_mul, ← Normalize]
  unfold Pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M,
        4 * (Charge (SmallDet E K) x y + Charge (HighTwo E) x y) := by
      refine Finset.sum_le_sum fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun y hy => ?_
      have hn : 0 ≤ Charge (SmallDet E K) x y + Charge (HighTwo E) x y :=
        (add_nonneg (ChargeNN _ _ _) (ChargeNN _ _ _))
      split
      case isFalse => exact mul_nonneg (by norm_num) hn
      case isTrue h =>
        rw [abs_mul]
        refine mul_le_mul (PairLe hX hα hx hy) ?_ (abs_nonneg _) (by norm_num)
        rcases (Overlap s T R x y).eq_empty_or_nonempty with hem | ⟨d, hd⟩
        · simpa only [Original, hem, Finset.sum_empty, abs_zero] using hn
        obtain ⟨hu, hb⟩ := Finset.mem_inter.mp hd
        obtain ⟨v, hv, hd'⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨_, hp, ha⟩ := Finset.mem_filter.mp hd'
        have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hm := hmax v hv _ ha
        rw [Nat.mul_div_cancel' (show v.b ∣ d from hp ▸ Nat.gcd_dvd_left d x.re.natAbs)] at hm
        have hbound : |Original (Overlap s T R) x y| ≤ Tau x y := by
          unfold Original
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum (fun _ _ => abs_jacobiSym_le_one _ _)).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact Nat.cast_le.mpr (Finset.card_le_card (show Overlap s T R x y ⊆
            (oddPart x y).divisors from fun _ hd => (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).1).1).1))
        refine hbound.trans ?_
        by_cases hh : E < 2 ^ (detIm x y).natAbs.factorization 2
        · exact le_add_of_nonneg_of_le (ChargeNN _ _ _) (by rw [Charge, ite_eq_left
            (show HighTwo E x y from ⟨h.1, hh⟩)])
        have hl := Nat.mul_le_mul (le_of_not_gt hh) (hq.le.trans hm)
        unfold oddPart at hl
        rw [Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)] at hl
        exact le_add_of_le_of_nonneg (by rw [Charge, ite_eq_left
          (show SmallDet E K x y from ⟨Int.natAbs_pos.mpr h.1, hl⟩)]) (ChargeNN _ _ _)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold SmallDet HighTwo
      rw [ChargeSum, ChargeSum]
      exact add_le_add (sum_pairs_small_detIm_tau_le hM (Nat.mul_pos he hk))
        (sum_pairs_two_pow_detIm_tau_le hM he)


private lemma TauForBudget {η Cτ : ℝ} (hη : 0 < η) (hc : 0 < Cτ) :
    ∀ᶠ L : ℕ in atTop, ∀ {M : ℕ}, Nat.sqrt (2 * M) ≤ L →
      TauControl M (Cτ * (2 * (L : ℝ) ^ 2) ^ η) := by
  obtain ⟨c, _, h⟩ := TauBound (show 0 < η / 2 by positivity)
  filter_upwards [Grows hη (c / Cτ), eventually_ge_atTop 1] with L hl hL
  intro M hm x hx y hy hne
  have h₁ : c / Cτ ≤ (2 * (L : ℝ) ^ 2) ^ (η / 2) := by
    refine hl.trans ?_
    calc
      _ = ((L : ℝ) ^ 2) ^ (η / 2) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (L : ℝ)), Nat.cast_ofNat,
          show 2 * (η / 2) = η by ring]
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (by nlinarith [sq_nonneg (L : ℝ)]) (by positivity)
  refine (h hm x hx y hy hne).trans ?_
  have h₂ := (div_le_iff₀ hc).mp h₁
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (2 * (L : ℝ) ^ 2) ^ (η / 2))).trans_eq ?_
  rw [mul_comm _ Cτ, mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * (L : ℝ) ^ 2), add_halves]

def LowerBudget (σ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ ε > 0, ∃ η > 0, ∀ C > 0, ∀ Cτ > 0,
      ∀ᶠ X : ℕ in atTop,
        let z₀ := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
        let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
        let G₀ := ⌊(Real.log (X : ℝ)) ^ 28⌋₊
        ∀ (M : ℕ) (α : ℕ → ℝ),
          ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
          M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
          TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo G₀,
          ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
          let R := Cutoff (Side M) σ
          ∃ L : ℕ, ∃ s : Finset (Block L), ∃ F : ℝ, ∃ E K : ℕ,
            Nat.sqrt (2 * M) ≤ L ∧ Separated s ∧ 1 ≤ E ∧ 1 ≤ K ∧
            (∀ v ∈ s, ∀ a ∈ v.A, v.b * a * R ≤ K) ∧
            |selectedSum X z₀ H M g α z (LowerResidual s (tailCutoff X L Cτ η) R)| ≤
              F / (boxP1 X : ℝ) ^ 2 ∧
            F + CollisionCost M E K + z8EvenOdd.card * (∑ v ∈ s, v.cost C ε) ≤
              3 / 8 * ((M : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 16)

set_option maxHeartbeats 900000 in
theorem SmallPartOfLower (hs : 0 < σ) (hs' : σ ≤ 1 / 4000000) (h : LowerBudget σ) :
    SmallPartBudget := by
  intro δ hδ hδ'
  obtain ⟨ε, he, η, hn, h'⟩ := h δ hδ hδ'
  refine ⟨ε, he, η, hn, ?_⟩
  intro C hc Cτ hcτ
  obtain ⟨L₀, ht⟩ := eventually_atTop.1 (TauForBudget hn hcτ)
  have hall := (h' C hc Cτ hcτ).and ((EventuallyUpperLog hs hs' 16).and
    (eventually_side_lower.and ((Grows (by norm_num : (0 : ℝ) < 1 / 10) L₀).and
      (eventually_ge_atTop 100000))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨N, (hN N le_rfl).2.2.2.2, ?_⟩
  intro X hx
  dsimp only
  intro M α hlo hhi hα g hg z hz hz'
  obtain ⟨hlow, hhigh, hside, hgrow, hX⟩ := hN X hx
  obtain ⟨L, s, F, E, K, hL, hsep, hE, hK, hk, hf, hcost⟩ := hlow M α hlo hhi hα g hg z hz hz'
  have hxl : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hmlo : ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hxl
      (by linarith : (1 : ℝ) / 4 ≤ 1 / 4 + δ))).trans hlo
  have hmhi : M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊ :=
    hhi.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hxl (by linarith)))
  have hm : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hmlo
    rw [Nat.cast_one]
    exact Real.one_le_rpow hxl (by norm_num)
  let T := tailCutoff X L Cτ η
  let R := Cutoff (Side M) σ
  let Z := ⌊(Real.log (X : ℝ)) ^ 30⌋₊
  let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
  let τ := Cτ * (2 * (L : ℝ) ^ 2) ^ η
  let W := (M : ℝ) ^ 2 / (Real.log X) ^ 16
  have hu := hhigh (z₀ := Z) hmlo hmhi hδ' (H := H) le_rfl hα hg hz
  have ht' := ht L (by exact_mod_cast hgrow.trans (hside hδ.le hlo hL)) hL
  have hrem := large_part_bound (z₀ := Z) (H := H) (g := g) hX hm hα
    (show 1 ≤ T from le_max_left _ _) (by unfold τ; positivity : 0 ≤ τ) ht' z
    (Removed T R) (fun _ _ _ hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1)
    (fun _ _ _ hd => (Finset.mem_filter.mp hd).2)
  have hover := OverlapBound (z₀ := Z) (H := H) (g := g) (z := z) hX hm hα hE hK hk T
  refine ⟨L, s, F + 1 / 8 * W + CollisionCost M E K + tailCost M T τ, hL, hsep, ?_, ?_⟩
  · have heq := OverlapSplit (X := X) (M := M) (z₀ := Z) (H := H) (g := g) (α := α) (z := z) s T R
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq heq), add_div, add_div, add_div]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hf hu)) hover)) hrem)
  · have htail : tailCost M T τ ≤ 1 / 4 * W := tail_quarter hX
    unfold W at *
    linarith only [htail, hcost]

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.Pod4
