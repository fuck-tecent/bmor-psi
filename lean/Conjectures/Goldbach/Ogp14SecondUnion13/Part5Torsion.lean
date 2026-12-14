import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Split
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Defs
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry

-- If l² divides the order and l divides p-1, write p = 1 + l² k + l b.
-- Hasse bounds b uniformly over all l above the threshold Y.
def traceBox (X : ℕ) (Y : ℝ) (l : ℕ) : Finset ℕ :=
  let B := ⌊4 * √(X : ℝ) / Y⌋₊
  ((Icc 1 ⌊4 * (X : ℝ) / (l : ℝ)^2⌋₊) ×ˢ
    Icc (-(B:ℤ)) (B:ℤ)).image
    (fun z : ℕ × ℤ => (1 + (l : ℤ)^2 * z.1 + l * z.2).toNat)

def traceUnion (X : ℕ) (Y : ℝ) : Finset ℕ :=
  (Ioo ⌊Y⌋₊ X).biUnion (traceBox X Y)

lemma traceBox_card {X : ℕ} {Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ √(X:ℝ)) (l : ℕ) :
    ((traceBox X Y l).card : ℝ) ≤
      (36 * (X : ℝ) * √(X : ℝ) / Y) * ((l:ℝ)^2)⁻¹ := by
  let B := ⌊4 * √(X : ℝ) / Y⌋₊
  have hb : (B:ℝ) ≤ 4 * √(X : ℝ) / Y := Nat.floor_le (by positivity)
  have hw : (1 : ℝ) ≤ √(X:ℝ) / Y := (one_le_div hY).mpr hYX
  have hc : ((Icc (-(B:ℤ)) (B:ℤ)).card : ℝ) ≤ 9 * √(X:ℝ) / Y := by
    rw [Int.card_Icc, show ((B:ℤ) + 1 - -(B:ℤ)).toNat = 2*B + 1 by omega]
    push_cast
    rw [mul_div_assoc] at hb ⊢
    linarith only [hb,hw]
  unfold traceBox
  dsimp only
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul,Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ ≤ (4 * (X:ℝ) / (l : ℝ)^2) * (9 * √(X:ℝ) / Y) :=
      mul_le_mul (Nat.floor_le (by positivity)) hc (by positivity) (by positivity)
    _ = _ := by ring

lemma traceUnion_card {X : ℕ} {Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ √(X:ℝ)) :
    ((traceUnion X Y).card : ℝ) ≤ 72 * X * √(X:ℝ) / Y^2 := by
  unfold traceUnion
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun l _ => traceBox_card hY hYX l).trans ?_
  rw [← mul_sum]
  have hs : (∑ i ∈ Ioo ⌊Y⌋₊ X, ((i:ℝ)^2)⁻¹) ≤ 2 / Y :=
    (sum_Ioo_inv_sq_le _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) hY (Nat.lt_floor_add_one _).le)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  ring

-- The trace estimate follows the Hasse bound used in Ogp14Tight.
lemma trace_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hd : (red p).Δ ≠ 0) :
    ((p:ℝ) + 1 - Nat.card (Pt p))^2 ≤ 4 * p := by
  let E := W.map (Int.castRingHom (ZMod p))
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp e))
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp e))
  have hs := RamanujanPetersson.traceFrob_sq_le h2 h3 E
  rw [RamanujanPetersson.traceFrob,ZMod.card] at hs
  change ((p:ℝ) + 1 - Nat.card E.toAffine.Point)^2 ≤ _
  exact_mod_cast hs

set_option maxHeartbeats 800000 in
lemma trace_mem {p l X N : ℕ} {Y : ℝ}
    (hp : 5 ≤ p) (hpX : p ≤ X) (hY : 0 < Y) (hl : Y < l)
    (hN : 0 < N) (hdiv : l ^ 2 ∣ N) (hmod : l ∣ p - 1)
    (ht : ((p:ℝ) + 1 - N)^2 ≤ 4 * p) : p ∈ traceUnion X Y := by
  have hlX := (Nat.le_of_dvd (by omega) hmod)
  refine mem_biUnion.mpr ⟨l,mem_Ioo.mpr ⟨Nat.floor_lt hY.le |>.mpr hl, by omega⟩,?_⟩
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hpX' : (p:ℝ) ≤ X := by exact_mod_cast hpX
  have hl' : (0:ℝ) < l := hY.trans hl
  have hN' : (N:ℝ) ≤ 4 * X := by
    by_contra! h
    nlinarith [mul_pos (show 0 < (N:ℝ) - p - 1 - p by linarith)
      (show 0 < (N:ℝ) - p - 1 + p by linarith)]
  have htr : |(p:ℝ) + 1 - N| ≤ 2 * √(X:ℝ) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [ht, hpX', sq_sqrt (Nat.cast_nonneg X)]
  have hs : 1 ≤ √(X:ℝ) := by
    exact Real.one_le_sqrt.mpr (by linarith)
  obtain ⟨k,hk⟩ := hdiv
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
  have hk2 : k ≤ ⌊4 * (X:ℝ) / (l:ℝ)^2⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, ← hk]
    exact hN'
  have hb : (l:ℤ) ∣ (p:ℤ) - 1 - N := by
    apply dvd_sub
    · rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ p)]
      exact_mod_cast hmod
    · exact_mod_cast (show l ∣ N by rw [hk, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨b,hb⟩ := hb
  have hb' : (p:ℝ) - 1 - N = (l:ℝ) * b := by exact_mod_cast hb
  have hbB : |(b:ℝ)| ≤ 4 * √(X:ℝ) / Y := by
    rw [le_div_iff₀ hY]
    calc
      _ ≤ |(b:ℝ)| * l := mul_le_mul_of_nonneg_left hl.le (abs_nonneg _)
      _ = |(p:ℝ) - 1 - N| := by rw [hb',abs_mul,abs_of_pos hl',mul_comm]
      _ ≤ _ := by
        rw [abs_le] at htr ⊢
        constructor <;> linarith
  have habs : b.natAbs ≤ ⌊4 * √(X:ℝ) / Y⌋₊ := Nat.le_floor (by simpa using hbB)
  refine mem_image.mpr ⟨(k,b), mem_product.mpr ⟨mem_Icc.mpr ⟨hk1,hk2⟩,mem_Icc.mpr ?_⟩,?_⟩
  · dsimp only
    omega
  · dsimp only
    have ek : (N:ℤ) = (l:ℤ)^2 * k := by exact_mod_cast hk
    rw [← ek,← hb]
    omega

def traceCovered (X : ℕ) (Y : ℝ) (p : ℕ) : Prop := p ∈ traceUnion X Y

lemma trace_mass (H δ : ℝ) (hH : 0 < H) (hδ : 0 < δ) (hδ' : δ < 1/12) :
    ∀ᶠ X : ℕ in atTop,
      mass H X (traceCovered X ((X:ℝ) ^ ((1:ℝ)/4 + δ))) ≤ 0.00025 * H := by
  have ht := ((isLittleO_log_rpow_atTop (show 0 < 2 * δ by positivity)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (72 * exp H)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 0.00025 * H))] with X hX h
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  let Y := (X:ℝ)^((1:ℝ)/4 + δ)
  have hY : 0 < Y := by unfold Y; positivity
  have hYX : Y ≤ √(X:ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hsq : Y^2 = √(X:ℝ) * (X:ℝ)^(2*δ) := by
    unfold Y
    rw [← rpow_mul_natCast hx0.le,sqrt_eq_rpow,← rpow_add hx0]
    congr 1
    push_cast
    ring
  have hw : 0 ≤ exp H * log X / X := by
    have := log_pos hx
    positivity
  refine (weight_count H X hX _).trans (le_trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ (traceUnion_card hY hYX)) hw) ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    rw [mem_filter] at hp
    exact hp.2
  change 72 * exp H * (log (X:ℝ) / (X:ℝ)^(2 * δ)) < 0.00025 * H at h
  refine le_trans (le_of_eq ?_) h.le
  rw [hsq]
  field_simp


lemma combine_torsion (H δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, mass H X (torsion X) ≤ mass H X (smallTorsion δ X) +
      mass H X (traceCovered X ((X:ℝ) ^ ((1:ℝ)/4 + δ))) := by
  have hq := tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H)
  have hy := (tendsto_rpow_atTop (show 0 < 1/4 + δ by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hq.eventually (eventually_ge_atTop 5),
    hy.eventually (eventually_ge_atTop 3)] with X hx hY
  simp only [Function.comp_apply] at hY
  simp only [mass,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hpos := wpos hp
  have hcov : torsion X p → ¬ smallTorsion δ X p →
      traceCovered X ((X:ℝ) ^ ((1:ℝ)/4 + δ)) p := by
    rintro ⟨pr,hd,l,hl,hn⟩ hsmall
    let : Fact p.Prime := ⟨pr⟩
    have hp5 : 5 ≤ p := by exact_mod_cast (hx.trans (mem_filter.mp hp).2.le)
    have hpX := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have hlt : (X:ℝ) ^ ((1:ℝ)/4 + δ) < l :=
      lt_of_not_ge fun h => hsmall ⟨pr,hd,l,hl,h,hn⟩
    have hl3 : 3 ≤ l := by exact_mod_cast (hY.trans hlt.le)
    obtain ⟨hpr,hdv,hne⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hl).1
    obtain ⟨h1,h2⟩ := chart_dvd hp5 hd hpr hl3 hdv hn
    exact trace_mem hp5 hpX (by linarith only [hY]) hlt (Nat.pos_of_ne_zero hne) h1 h2
      (trace_bound hp5 hd)
  split_ifs <;> first | linarith | tauto

theorem torsion_bound (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, mass H X (torsion X) ≤ 0.0005 * H := by
  obtain ⟨δ,hδ,hδ',hsmall⟩ := small_torsion_bound H hH
  filter_upwards [combine_torsion H δ hδ,hsmall,trace_mass H δ hH hδ hδ'] with X hu hs ht
  linarith only [hu,hs,ht]

end SecondUnion.Geometry
end
