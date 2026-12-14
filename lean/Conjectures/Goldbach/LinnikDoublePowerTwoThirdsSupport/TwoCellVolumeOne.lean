import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.BinaryShiftOrderTail

/- TwoCellVolumeCount -/
section

/-! A product constraint on ordered tuples. We count the zeroth slot last,
and use the projected reciprocal masses for all the other slots. -/
namespace Lin2.Tag.Row
open Finset

theorem tuple_count {d : ℕ} (S : Finset (Fin (d+1) → ℕ)) {z F : ℝ}
    (hz : 0 ≤ z) (hF : 0 ≤ F) (w : Fin d → ℝ)
    (hp : ∀ p ∈ S, ∀ i, 0 < p i)
    (hprod : ∀ p ∈ S, (∏ i, (p i:ℝ)) ≤ z)
    (h0 : ∀ Y : ℝ, 0 ≤ Y → ∀ s : Finset ℕ,
      (∀ q ∈ s, q ∈ S.image (fun p => p 0) ∧ (q:ℝ) ≤ Y) → (s.card:ℝ) ≤ F * Y)
    (hw : ∀ i : Fin d, (∑ q ∈ S.image (fun p => p i.succ), 1 / ((q:ℕ):ℝ)) ≤ w i) :
    (S.card:ℝ) ≤ F * z * ∏ i, w i := by
  let U := fun i : Fin d => S.image (fun p => p i.succ)
  let g := fun p : Fin (d+1) → ℕ => fun i : Fin d => p i.succ
  have hm : ∀ p ∈ S, g p ∈ Fintype.piFinset U := fun p h =>
    Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ h
  have hmul : 0 ≤ F*z := mul_nonneg hF hz
  calc
    (S.card:ℝ) ≤ ∑ x ∈ Fintype.piFinset U, F*z * ∏ i, (1/(x i:ℝ)) := by
      rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
      apply sum_le_sum
      intro x hx
      let Sx := S.filter fun p => g p = x
      have hinj : Set.InjOn (fun p : Fin (d+1) → ℕ => p 0) Sx := by
        intro p h q h' he
        have heq : g p = g q := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
        funext i
        refine Fin.cases he (fun j => ?_) i
        exact congrFun heq j
      have hpos (i : Fin d) : 0 < (x i : ℝ) := by
        obtain ⟨p,hm',he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
        rw [← he]
        exact_mod_cast hp p hm' i.succ
      have he : 0 < ∏ i, (x i:ℝ) := prod_pos fun i _ => hpos i
      change (Sx.card:ℝ) ≤ _
      rw [← card_image_of_injOn hinj, prod_div_distrib, prod_const_one, mul_assoc,
        ← div_eq_mul_one_div]
      apply h0 _ (by positivity)
      intro q hq
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hq
      obtain ⟨h,hg⟩ := mem_filter.mp hp'
      refine ⟨mem_image_of_mem _ h,(le_div_iff₀ he).mpr ?_⟩
      rw [← hg]
      simpa only [Fin.prod_univ_succ, g] using hprod p h
    _ ≤ _ := by
      rw [← mul_sum, ← prod_univ_sum U (fun _ q => 1 / ((q:ℕ):ℝ))]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun i _ => hw i)) hmul

end Lin2.Tag.Row

end

/- TwoCellVolumeFine -/
section

/-! Subdividing a logarithmic prime bin into Q equal logarithmic intervals. -/
namespace Lin2.Tag.Row
open Finset Filter
noncomputable section

def finePos (R : Row) (N i p : ℕ) : ℝ :=
  (Q:ℝ) * ((R.K:ℝ)*(Real.log p / Real.log N) - ((R.A:ℝ)+i))

def fineWidth (R : Row) : ℝ := 1 / ((Q:ℝ) * R.K)

def coarseLo (R : Row) (i : ℕ) : ℝ := ((R.A:ℝ)+i)/R.K

def fineLo (R : Row) (i : ℕ) (b : Fin Q) : ℝ :=
  R.coarseLo i + b.val * R.fineWidth

def fine (R : Row) (N i p : ℕ) : Fin Q :=
  ⟨⌊R.finePos N i p⌋₊ % Q, Nat.mod_lt _ (by decide : 0 < Q)⟩

def fineBox (R : Row) {d : ℕ} (N : ℕ) (x p : Fin (d+1) → ℕ) : Fin d → Fin Q :=
  fun i => R.fine N (x i.succ) (p i.succ)

variable {R : Row} {N i p : ℕ}

theorem Q_large : 2 ≤ (Q:ℝ) := by exact_mod_cast (by decide : 2 ≤ Q)

theorem fineWidth_pos (hR : R.Valid) : 0 < R.fineWidth := by
  have hK := K_pos hR
  have hq : 0 < Q := by decide
  unfold fineWidth
  positivity

theorem coarseLo_pos (hR : R.Valid) (i : ℕ) : 0 < R.coarseLo i := by
  unfold coarseLo
  have hK := K_pos hR
  have hA := hR.1
  positivity

theorem fineLo_pos (hR : R.Valid) (i : ℕ) (b : Fin Q) : 0 < R.fineLo i b :=
  by exact add_pos_of_pos_of_nonneg (coarseLo_pos hR _) (mul_nonneg (Nat.cast_nonneg _)
    (fineWidth_pos hR).le)

theorem coarse_slot (hR : R.Valid) (hN : 2 ≤ N) (hp : 0 < p) (hi : R.inBin N i p) :
    R.coarseLo i ≤ Real.log p / Real.log N ∧ 0 ≤ R.finePos N i p ∧ R.finePos N i p < Q := by
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hK : 0 < (R.K:ℝ) := Nat.cast_pos.mpr (K_pos hR)
  have hq : 0 < (Q:ℝ) := by linarith only [Q_large]
  have hbin := ((inBin_iff hR hN hp).mp hi).2
  have ha : ((R.A:ℝ) + i) ≤ (R.K:ℝ) * (Real.log p / Real.log N) := by
    rw [← mul_div_assoc, ← Nat.cast_add, ← hbin]
    exact Nat.floor_le (by have := Real.log_natCast_nonneg p; positivity)
  have hb : (R.K:ℝ) * (Real.log p / Real.log N) < ((R.A:ℝ) + i) + 1 := by
    rw [← mul_div_assoc, ← Nat.cast_add, ← hbin]
    exact Nat.lt_floor_add_one _
  refine ⟨(div_le_iff₀' hK).mpr ha, mul_nonneg hq.le (sub_nonneg.mpr ha), ?_⟩
  exact mul_lt_of_lt_one_right hq (by linarith)

theorem fine_slot (hR : R.Valid) (hN : 2 ≤ N) (hp : 0 < p) (hi : R.inBin N i p) :
    ((R.fine N i p).val:ℝ) ≤ R.finePos N i p ∧
    R.finePos N i p < ((R.fine N i p).val:ℝ) + 1 := by
  obtain ⟨_,hl,hu⟩ := coarse_slot hR hN hp hi
  have hc : ⌊R.finePos N i p⌋₊ < Q := (Nat.floor_lt hl).mpr hu
  simp only [fine, Nat.mod_eq_of_lt hc]
  exact ⟨Nat.floor_le hl, Nat.lt_floor_add_one _⟩

theorem fine_bounds (hR : R.Valid) (hN : 2 ≤ N) (hp : 0 < p)
    (hi : R.inBin N i p) {b : Fin Q} (hb : R.fine N i p = b) :
    R.fineLo i b ≤ Real.log p / Real.log N ∧
    Real.log p / Real.log N < R.fineLo i b + R.fineWidth := by
  have hq : 0 < (Q:ℝ) := by linarith only [Q_large]
  have hK : 0 < (R.K:ℝ) := Nat.cast_pos.mpr (K_pos hR)
  have eq : Real.log p / Real.log N = R.coarseLo i + R.finePos N i p * R.fineWidth := by
    unfold coarseLo finePos fineWidth
    field_simp
    ring
  obtain ⟨hl,hu⟩ := fine_slot hR hN hp hi
  rw [hb] at hl hu
  rw [eq, fineLo, add_assoc]
  have hw := fineWidth_pos hR
  constructor
  · exact add_le_add_right (mul_le_mul_of_nonneg_right hl hw.le) _
  · linarith only [mul_lt_mul_of_pos_right hu hw]

theorem weight_lower (hR : R.Valid) (i : ℕ) : 1 / ((R.A:ℝ)+i) ≤ (R.w i:ℝ) / B := by
  have hA := hR.1
  have hB : 0 < B := by decide
  have h0 : B ≤ R.w i * (R.A + i) := by
    unfold w
    have h := Nat.lt_mul_div_succ (B + R.A + i - 1) (by omega : 0 < R.A+i)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (R.A+i)] at h
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h0

theorem fine_ratio (hR : R.Valid) (i : ℕ) (b : Fin Q) :
    R.fineWidth / R.fineLo i b ≤ ((R.w i:ℝ) / B) / Q := by
  have h := fineWidth_pos hR
  have hq : 0 < (Q:ℝ) := by linarith only [Q_large]
  have hK : 0 < (R.K:ℝ) := Nat.cast_pos.mpr (K_pos hR)
  calc
    _ ≤ R.fineWidth / R.coarseLo i := div_le_div_of_nonneg_left h.le
      (coarseLo_pos hR i) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.le))
    _ = (1 / ((R.A:ℝ)+i)) / Q := by
      have hA := hR.1
      unfold fineWidth coarseLo
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (weight_lower hR i) hq.le

end
end Lin2.Tag.Row

end

/- TwoCellVolumeGrid -/
section

/-! The possible subboxes of a tuple whose product is within a factor
N^(1/(KQ)) of N. All scores in the subbox count are integers. -/
namespace Lin2.Tag.Row
open Finset Filter
noncomputable section
variable {R : Row} {N d : ℕ} {x p : Fin (d+1) → ℕ} {u : ℝ}

def highProduct (R : Row) {h : ℕ} (N : ℕ) (p : Fin h → ℕ) : Prop :=
  (N:ℝ)^(1-R.fineWidth) ≤ ∏ i, (p i:ℝ)

def subboxes (d m : ℕ) : Finset (Fin d → Fin Q) :=
  univ.filter fun b =>
    ((m:ℤ)-1)*Q - (d+1:ℕ) ≤ (∑ i, ((b i).val:ℤ)) ∧
    (∑ i, ((b i).val:ℤ)) ≤ (m:ℤ)*Q+1

private theorem total_log (hN : 2 ≤ N) (hu : u ≤ (N:ℝ)^R.fineWidth)
    (hp : p ∈ R.cell N x u) (hhi : R.highProduct N p) :
    let y := ∑ i, Real.log (p i) / Real.log N
    1 - R.fineWidth ≤ y ∧ y ≤ 1 + R.fineWidth := by
  have hn : (0:ℝ) < N := by positivity
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hpos (i) : (0:ℝ) < p i := Nat.cast_pos.mpr ((mem_cell.mp hp).1 i).1.pos
  have hpm : 0 < ∏ i, (p i:ℝ) := prod_pos fun i _ => hpos i
  have hle : (∏ i, (p i:ℝ)) ≤ (N:ℝ)^(1+R.fineWidth) := by
    rw [Real.rpow_add hn, Real.rpow_one, mul_comm]
    exact (mem_cell.mp hp).2.trans (mul_le_mul_of_nonneg_right hu hn.le)
  have hlog : Real.log (∏ i, (p i:ℝ)) = ∑ i, Real.log (p i) :=
    Real.log_prod (fun i _ => (hpos i).ne')
  have h1 := Real.log_le_log (by positivity : 0 < (N:ℝ)^(1-R.fineWidth)) hhi
  have h2 := Real.log_le_log hpm hle
  rw [Real.log_rpow hn, hlog] at h1
  rw [Real.log_rpow hn, hlog] at h2
  dsimp only
  rw [← sum_div]
  exact ⟨(le_div_iff₀ hl).mpr h1,(div_le_iff₀ hl).mpr h2⟩

theorem fine_total (hR : R.Valid) (hN : 2 ≤ N) (hu : u ≤ (N:ℝ)^R.fineWidth)
    (hp : p ∈ R.cell N x u) (hhi : R.highProduct N p) :
    let z := ∑ i, R.finePos N (x i) (p i)
    let j : ℕ := (d+1)*R.A + ∑ i, x i
    (Q:ℝ) * R.K - 1 ≤ z + (Q:ℝ)*j ∧ z + (Q:ℝ)*j ≤ (Q:ℝ)*R.K + 1 := by
  have hq : 0 < (Q:ℝ) := by linarith only [Q_large]
  have hK : 0 < (R.K:ℝ) := Nat.cast_pos.mpr (K_pos hR)
  have he : ((Q:ℝ) * R.K) * R.fineWidth = 1 := by unfold fineWidth; field_simp
  obtain ⟨hl,hr⟩ := total_log hN hu hp hhi
  dsimp only
  simp only [finePos, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hq hK).le, he]
  · linarith only [mul_le_mul_of_nonneg_left hr (mul_pos hq hK).le, he]

theorem subbox_mem (hR : R.Valid) (hN : 2 ≤ N) (hu : u ≤ (N:ℝ)^R.fineWidth)
    (hp : p ∈ R.cell N x u) (hhi : R.highProduct N p) {m : ℕ}
    (hm : R.K = (d+1)*R.A + (∑ i, x i) + m) :
    R.fineBox N x p ∈ subboxes d m := by
  let b := R.fineBox N x p
  let v := fun i => R.finePos N (x i) (p i)
  have hs (i : Fin d) : ((b i).val:ℝ) ≤ v i.succ ∧ v i.succ < ((b i).val:ℝ)+1 := by
    obtain ⟨h1,h2⟩ := (mem_cell.mp hp).1 i.succ
    exact fine_slot hR hN h1.pos h2
  have hs1 := sum_le_sum (s:=univ) fun i _ => (hs i).1
  have hs2 := sum_le_sum (s:=univ) fun i _ => (hs i).2.le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hs2
  have hz : 0 ≤ v 0 ∧ v 0 < Q := by
    obtain ⟨h1,h2⟩ := (mem_cell.mp hp).1 0
    exact (coarse_slot hR hN h1.pos h2).2
  obtain ⟨hl,hr⟩ := fine_total hR hN hu hp hhi
  have hm' : (R.K:ℝ) = (((d+1)*R.A + ∑ i, x i : ℕ):ℝ) + m := by exact_mod_cast hm
  have he : ∑ i, R.finePos N (x i) (p i) = v 0 + ∑ i : Fin d, v i.succ :=
    Fin.sum_univ_succ v
  rw [he,hm'] at hl hr
  have hb : ((m:ℝ)-1)*Q - (d+1:ℕ) ≤ (∑ i, ((b i).val:ℝ)) ∧
      (∑ i, ((b i).val:ℝ)) ≤ (m:ℝ)*Q+1 := by
    rw [Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [hl,hs2,hz.2]
    · linarith only [hr,hs1,hz.1]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact_mod_cast hb

theorem subbox_absurd (hR : R.Valid) (hN : 2 ≤ N) (hu : u ≤ (N:ℝ)^R.fineWidth)
    (hp : p ∈ R.cell N x u) (hhi : R.highProduct N p)
    (hm : R.K < (d+1)*R.A + (∑ i, x i) ∨ (d+1)*R.A + (∑ i, x i) + (d+1) < R.K) :
    False := by
  let v := fun i => R.finePos N (x i) (p i)
  have hv (i) : 0 ≤ v i ∧ v i < Q := by
    obtain ⟨h1,h2⟩ := (mem_cell.mp hp).1 i
    exact (coarse_slot hR hN h1.pos h2).2
  have hq : 0 < (Q:ℝ) := by linarith only [Q_large]
  have hs1 : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (hv i).1
  have hs2 := sum_le_sum (s:=univ) fun i _ => (hv i).2.le
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hs2
  obtain ⟨hl,hr⟩ := fine_total hR hN hu hp hhi
  dsimp only [v] at hs1 hs2
  rcases hm with hm | hm
  · have he : (R.K:ℝ) + 1 ≤ (((d+1)*R.A + ∑ i, x i : ℕ):ℝ) := by exact_mod_cast hm
    linarith only [hr, hs1, Q_large, mul_le_mul_of_nonneg_left he hq.le]
  · have he : (((d+1)*R.A + ∑ i, x i : ℕ):ℝ) + (d+1:ℕ) + 1 ≤ R.K := by exact_mod_cast hm
    linarith only [hl, hs2, Q_large, mul_le_mul_of_nonneg_left he hq.le]

end
end Lin2.Tag.Row

end

/- TwoCellPrime -/
section

/-! Upper bounds for prime reciprocal sums and prime counts on logarithmic windows.
The reciprocal estimate uses `WeightedTorusJets.Mertens.prime_log_div_bounded_error`
from `Conjectures.Goldbach.BinaryShiftOrderTail` (adapted from PrimeNumberTheoremAnd,
`IEANTN/Mertens.lean`) following the subtractive window difference in `TwoSmooth.lean`.
The prime counting estimate uses `Chebyshev.theta_eq_sum_primesLE` and the weak prime
number theorem `Chebyshev.tendsto_theta_div_atTop` from
`Mathlib.NumberTheory.LSeries.WeakPNT` (PrimeNumberTheoremAnd contributors). -/

namespace Lin2.Tag.Row

open Finset Filter
open scoped Topology

theorem recip_window {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N < b) →
      (∑ p ∈ S, 1 / (p:ℝ)) ≤ (1+δ) * (b-a) / a := by
  obtain ⟨C, _, hfirst⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdba : 0 < δ * (b - a) := mul_pos hd hba
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogs := Real.tendsto_log_atTop.comp hn
  have hpows := (tendsto_rpow_atTop ha).comp hn
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hpows.eventually (eventually_ge_atTop 2),
    hlogs.eventually (eventually_ge_atTop ((2 * C + Real.log 2) / (δ * (b - a))))]
    with N hN hNa hE
  have hy : (1 : ℝ) < N := by exact_mod_cast hN
  have hy0 : (0 : ℝ) < N := zero_lt_one.trans hy
  have hL : 0 < Real.log N := Real.log_pos hy
  change 2 ≤ (N : ℝ) ^ a at hNa
  change (2 * C + Real.log 2) / (δ * (b - a)) ≤ Real.log N at hE
  let x₁ : ℝ := (N : ℝ) ^ a / 2
  let x₂ : ℝ := (N : ℝ) ^ b
  have hx₁ : 1 ≤ x₁ := by
    dsimp [x₁]
    linarith
  have hab' : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    (Real.rpow_lt_rpow_of_exponent_lt hy hab).le
  have hx₁₂ : x₁ ≤ x₂ := by
    dsimp [x₁, x₂]
    linarith
  have hx₂ : 1 ≤ x₂ := hx₁.trans hx₁₂
  let T₁ : Finset ℕ := Nat.primesLE ⌊x₁⌋₊
  let T₂ : Finset ℕ := Nat.primesLE ⌊x₂⌋₊
  have hT : T₁ ⊆ T₂ := Nat.primesLE_mono (Nat.floor_mono hx₁₂)
  intro S hS
  have hsub : S ⊆ T₂ \ T₁ := by
    intro p hpS
    obtain ⟨hp, hlo, hhi⟩ := hS p hpS
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hNa0 : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hy0 a
    have hNb0 : 0 < (N : ℝ) ^ b := Real.rpow_pos_of_pos hy0 b
    have hplo : (N : ℝ) ^ a ≤ p := by
      rw [← Real.log_le_log_iff hNa0 hp0, Real.log_rpow hy0]
      exact (le_div_iff₀ hL).mp hlo
    have hphi : (p : ℝ) < (N : ℝ) ^ b := by
      rw [← Real.log_lt_log_iff hp0 hNb0, Real.log_rpow hy0]
      exact (div_lt_iff₀ hL).mp hhi
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hphi.le, hp⟩, fun hp1 => ?_⟩
    have hle1 : (p : ℝ) ≤ x₁ :=
      (show (p : ℝ) ≤ ⌊x₁⌋₊ by exact_mod_cast (Nat.mem_primesLE.mp hp1).1).trans
        (Nat.floor_le (zero_le_one.trans hx₁))
    dsimp [x₁] at hle1
    linarith
  have hsum : (a * Real.log N) * (∑ p ∈ S, 1 / (p : ℝ)) ≤
      ∑ p ∈ T₂ \ T₁, Real.log p / (p : ℝ) := by
    rw [mul_sum]
    refine (sum_le_sum fun p hpS => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
        div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))
    have hlo : a * Real.log N ≤ Real.log p := (le_div_iff₀ hL).mp (hS p hpS).2.1
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ 1 / (p : ℝ))
  have hm1 := (abs_le.mp (hfirst x₁ hx₁)).1
  have hm2 := (abs_le.mp (hfirst x₂ hx₂)).2
  have hlog1 : Real.log x₁ = a * Real.log N - Real.log 2 := by
    dsimp [x₁]
    rw [Real.log_div (Real.rpow_pos_of_pos hy0 a).ne' (by norm_num), Real.log_rpow hy0]
  have hlog2 : Real.log x₂ = b * Real.log N := by
    dsimp [x₂]
    exact Real.log_rpow hy0 b
  rw [hlog1] at hm1
  rw [hlog2] at hm2
  have hdiff : ∑ p ∈ T₂ \ T₁, Real.log p / (p : ℝ) ≤
      (b - a) * Real.log N + 2 * C + Real.log 2 := by
    rw [sum_sdiff_eq_sub hT]
    dsimp [T₁, T₂]
    linarith
  have herr : 2 * C + Real.log 2 ≤ Real.log N * (δ * (b - a)) :=
    (div_le_iff₀ hdba).mp hE
  have htot : (a * Real.log N) * (∑ p ∈ S, 1 / (p : ℝ)) ≤
      (1 + δ) * (b - a) * Real.log N := by
    nlinarith [hsum.trans hdiff, herr]
  rw [le_div_iff₀ ha]
  exact le_of_mul_le_mul_right
    (show (∑ p ∈ S, 1 / (p : ℝ)) * a * Real.log N ≤ (1 + δ) * (b - a) * Real.log N by
      linarith) hL

theorem prime_window {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ, 0 ≤ Y → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a ≤ Real.log p / Real.log N ∧ (p:ℝ) ≤ Y) →
      (S.card:ℝ) ≤ (1+δ) * Y / (a * Real.log N) := by
  have hθ : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x / x ≤ 1 + δ :=
    Chebyshev.tendsto_theta_div_atTop.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpows := (tendsto_rpow_atTop ha).comp hn
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hpows.eventually (eventually_ge_atTop (max X 1))] with N hN hNX
  have hy : (1 : ℝ) < N := by exact_mod_cast hN
  have hy0 : (0 : ℝ) < N := zero_lt_one.trans hy
  have hL : 0 < Real.log N := Real.log_pos hy
  have haL : 0 < a * Real.log N := mul_pos ha hL
  change max X 1 ≤ (N : ℝ) ^ a at hNX
  intro Y hY S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨hp₀_pr, hp₀_lo, hp₀_hi⟩ := hS p₀ hp₀
    have hp₀_pos : (0 : ℝ) < p₀ := by exact_mod_cast hp₀_pr.pos
    have hNa_le : (N : ℝ) ^ a ≤ p₀ := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hy0 a) hp₀_pos, Real.log_rpow hy0]
      exact (le_div_iff₀ hL).mp hp₀_lo
    have hXY : max X 1 ≤ Y := (hNX.trans hNa_le).trans hp₀_hi
    have hY_pos : 0 < Y := zero_lt_one.trans_le ((le_max_right X 1).trans hXY)
    have hθY : Chebyshev.theta Y ≤ (1 + δ) * Y :=
      (div_le_iff₀ hY_pos).mp (hX Y ((le_max_left X 1).trans hXY))
    rw [le_div_iff₀ haL]
    have hsub : S ⊆ Nat.primesLE ⌊Y⌋₊ := fun p hpS =>
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (hS p hpS).2.2, (hS p hpS).1⟩
    calc
      (S.card : ℝ) * (a * Real.log N) = ∑ _p ∈ S, a * Real.log N := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log p :=
        sum_le_sum fun p hpS => (le_div_iff₀ hL).mp (hS p hpS).2.1
      _ ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log p :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => Real.log_natCast_nonneg q
      _ = Chebyshev.theta Y := (Chebyshev.theta_eq_sum_primesLE Y).symm
      _ ≤ (1 + δ) * Y := hθY

end Lin2.Tag.Row

end

/- TwoCellVolumeOne -/
section

/-! The uniform estimate for a single subbox and sums over subboxes.
We retain the exact finite-grid denominator Q but weaken the prime
denominator to the left endpoint of the coarse bin. -/
namespace Lin2.Tag.Row
open Finset Filter
noncomputable section
variable {R : Row} {d : ℕ}

def volumeFactor (R : Row) {h : ℕ} (x : Fin h → ℕ) : ℝ :=
  (∏ i, (R.w (x i):ℝ)) / (B:ℝ)^h

private theorem tail_window (hR : R.Valid) (i : ℕ) (b : Fin Q)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ R.inBin N i p ∧ R.fine N i p = b) →
      (∑ p ∈ S, 1 / (p:ℝ)) ≤ (1+δ) * (((R.w i : ℝ) / B)/Q) := by
  filter_upwards [eventually_ge_atTop (2:ℕ), recip_window (fineLo_pos hR i b)
    (lt_add_of_pos_right _ (fineWidth_pos hR)) hd] with N hN hr S hs
  have hh := hr S (fun p hp => ⟨(hs p hp).1, fine_bounds hR hN (hs p hp).1.pos
    (hs p hp).2.1 (hs p hp).2.2⟩)
  rw [add_sub_cancel_left, mul_div_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (fine_ratio hR i b) (by positivity))

private theorem first_window (hR : R.Valid) (i : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ, 0 ≤ Y → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ R.inBin N i p ∧ (p:ℝ) ≤ Y) →
      (s.card:ℝ) ≤ ((1+δ) * R.K / Real.log N * ((R.w i : ℝ) / B)) * Y := by
  filter_upwards [eventually_ge_atTop (2:ℕ), prime_window (coarseLo_pos hR i) hd]
    with N hN hr Y hY s hs
  have hh := hr Y hY s (fun p hp => ⟨(hs p hp).1,
    (coarse_slot hR hN (hs p hp).1.pos (hs p hp).2.1).1, (hs p hp).2.2⟩)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hk := K_pos hR
  have ha := hR.1
  refine hh.trans ?_
  calc
    _ = ((1+δ) * R.K / Real.log N * (1 / ((R.A:ℝ)+i))) * Y := by
      unfold coarseLo
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_lower hR i) (by positivity)) hY

theorem volume_one (hR : R.Valid) (x : Fin (d+1) → ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Fin d → Fin Q, ∀ y : ℝ, 0 ≤ y →
      ∀ S : Finset (Fin (d+1) → ℕ),
        (∀ p ∈ S, p ∈ R.cell N x y ∧ R.fineBox N x p = b) →
      (S.card:ℝ) * Real.log N / N ≤
        (1+δ)^(d+1) * y * R.K / (Q:ℝ)^d * R.volumeFactor x := by
  refine eventually_all.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (2:ℕ), first_window hR (x 0) hd,
    eventually_all.mpr (fun i : Fin d => tail_window hR (x i.succ) (b i) hd)]
    with N hN h0 ht y hy S hs
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hn : (0:ℝ) < N := by positivity
  have hslot (p) (hp : p ∈ S) := (mem_cell.mp (hs p hp).1).1
  have hh : (S.card:ℝ) ≤ ((1+δ) * R.K / Real.log N * ((R.w (x 0) : ℝ) / B)) *
      (y*N) * ∏ i : Fin d, (1+δ) * (((R.w (x i.succ) : ℝ) / B)/Q) := by
    refine tuple_count S (by positivity) (by positivity) _ (fun p hp i => (hslot p hp i).1.pos)
      (fun p hp => (mem_cell.mp (hs p hp).1).2) ?_ ?_
    · intro Y hY s hs'
      apply h0 Y hY s
      intro q hq
      obtain ⟨⟨p,hp,rfl⟩,hle⟩ := And.imp_left mem_image.mp (hs' q hq)
      exact ⟨(hslot p hp 0).1,(hslot p hp 0).2,hle⟩
    · intro i
      apply ht i
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact ⟨(hslot p hp i.succ).1, (hslot p hp i.succ).2, congrFun (hs p hp).2 i⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hl.le) hn.le).trans_eq ?_
  rw [prod_mul_distrib, prod_div_distrib, prod_div_distrib, prod_const, prod_const,
    prod_const, card_univ, Fintype.card_fin, volumeFactor, Fin.prod_univ_succ]
  have hB : 0 < (B:ℝ) := by exact_mod_cast (by decide : 0 < B)
  have hQ : 0 < (Q:ℝ) := by linarith only [Q_large]
  rw [pow_succ, pow_succ]
  field_simp

theorem volume_many (hR : R.Valid) (x : Fin (d+1) → ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Finset (Fin d → Fin Q), ∀ y : ℝ, 0 ≤ y →
      ∀ S : Finset (Fin (d+1) → ℕ),
        (∀ p ∈ S, p ∈ R.cell N x y ∧ R.fineBox N x p ∈ b) →
      (S.card:ℝ) * Real.log N / N ≤
        (1+δ)^(d+1) * (y * R.K * (b.card:ℝ) / (Q:ℝ)^d * R.volumeFactor x) := by
  filter_upwards [volume_one hR x hd] with N hN b y hy S hs
  have hi : ∀ p ∈ S, R.fineBox N x p ∈ b := fun p hp => (hs p hp).2
  rw [card_eq_sum_card_fiberwise hi, Nat.cast_sum, sum_mul, sum_div]
  refine (sum_le_sum (s:=b) (fun q _ => hN q y hy
    (S.filter fun p => R.fineBox N x p = q)
    (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end
end Lin2.Tag.Row

end
