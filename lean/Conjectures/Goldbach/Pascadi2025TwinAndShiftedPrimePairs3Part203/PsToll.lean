import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPeel
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsChoices

section PsGridDefsScope

noncomputable section
namespace PS.DP
open Finset WuChen.Mesh

def expense (t : Table) (o : Bool) (θ v : ℝ) :=
  if 7 ≤ v then 4 * 1814 / (4:ℝ)^(⌊v⌋₊-7)
  else (inc t o ⌊40*v⌋₊ (col θ) : ℝ) * ((⌊40*v⌋₊:ℝ)-40)
def bins (n : ℕ) (R z l u : ℝ) :=
  (cells (ix n) h z).filter fun i => l ≤ R / top (ix n) i ∧ R / top (ix n) i < u
def den (n : ℕ) (R : ℝ) (i : ℕ) := wt (ix n) i * (R / (R-top (ix n) i))
def toll (n : ℕ) (t : Table) (o : Bool) (R θ : ℝ) (i : ℕ) :=
  den n R i * expense t o θ (R/top (ix n) i)
def fine (n : ℕ) (R z : ℝ) := (cells (ix n) h z).filter fun i => R/top (ix n) i < 7
def coarse (n : ℕ) (R z : ℝ) := (cells (ix n) h z).filter fun i => 7 ≤ R/top (ix n) i
def group (n i : ℕ) : ℕ := ⌈50*(16*top (ix n) i/ξ)⌉₊ - 1
def grp (n X : ℕ) := (cells (ix n) h a).filter fun i => group n i = X
def startCost (n : ℕ) (t : Table) (i j : ℕ) :=
  rho (top (ix n) i) * (wt (ix n) i * wt (ix n) j) *
    price t (top (ix n) i) (top (ix n) j)

end PS.DP
end

end PsGridDefsScope

section PsBinsCardScope

namespace PS.DP
open Finset Filter WuChen.Mesh

theorem card_top {m : ℕ} {S : Finset ℕ} {l u : ℝ}
    (hlu : l ≤ u) (hs : ∀ i ∈ S, l ≤ top m i ∧ top m i ≤ u) :
    (S.card:ℝ) * step m ≤ u-l+step m := by
  have hp := step_pos m
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    linarith
  have hsub : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hd : S.card + S.min' h ≤ S.max' h + 1 := by
    have := S.min'_le _ (S.max'_mem h)
    omega
  have he : (S.card:ℝ) + S.min' h ≤ (S.max' h:ℝ) + 1 := by exact_mod_cast hd
  have hmin := (hs _ (S.min'_mem h)).1
  have hmax := (hs _ (S.max'_mem h)).2
  unfold top at hmin hmax
  linarith [mul_le_mul_of_nonneg_right he hp.le]

end PS.DP

end PsBinsCardScope

section PsBinsScope

namespace PS.DP
open Finset Filter WuChen.Mesh
open scoped Topology

private theorem mass_bin_single {n i : ℕ} {R z l u : ℝ}
    (hl : 2 ≤ l) (hlu : l ≤ u) (hr : h ≤ R) (hi : i ∈ bins n R z l u) :
    R/u ≤ top (ix n) i ∧ top (ix n) i ≤ R/l ∧
      den n R i ≤ step (ix n) * (u/R * (l/(l-1)) * (1 + step (ix n)/h)) := by
  have hp : 0 < h := by norm_num [h]
  have hR := hp.trans_le hr
  have hlp : 0 < l := by linarith
  have h1 : 0 < l - 1 := by linarith
  have hup := hlp.trans_le hlu
  obtain ⟨hi, hlo, hhi⟩ := mem_filter.mp hi
  have hb := bot_ge (PS.edge_h n) hi
  have hbp := hp.trans_le hb
  have ht := hbp.trans (bot_lt _ _)
  have hstep := step_pos (ix n)
  have hlt := (le_div_iff₀ ht).mp hlo
  have hut := (div_lt_iff₀ ht).mp hhi
  refine ⟨(div_le_iff₀ hup).mpr (by linarith), (le_div_iff₀ hlp).mpr (by linarith), ?_⟩
  have hd : 0 < R-top (ix n) i := by nlinarith
  have hrat : R / (R-top (ix n) i) ≤ l/(l-1) := by
    rw [div_le_div_iff₀ hd h1]
    linarith
  have htop : 1 / top (ix n) i ≤ u/R := by
    rw [div_le_div_iff₀ ht hR]
    linarith
  have hbot : top (ix n) i / bot (ix n) i ≤ 1 + step (ix n)/h := by
    calc
      _ = 1 + step (ix n)/bot (ix n) i := by
        rw [div_eq_iff hbp.ne', add_mul, div_mul_cancel₀ _ hbp.ne']
        unfold bot
        ring
      _ ≤ _ := by gcongr
  calc
    den n R i ≤ step (ix n) / bot (ix n) i * (l/(l-1)) :=
      mul_le_mul (wt_le hbp) hrat (by positivity) (by positivity)
    _ = step (ix n) * ((1/top (ix n) i) * (l/(l-1)) *
        (top (ix n) i / bot (ix n) i)) := by field_simp
    _ ≤ _ := by gcongr

theorem mass_bins {ε l u : ℝ} (he : 0 < ε) (hl : 2 ≤ l) (hlu : l ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ R z : ℝ, h ≤ R → R ≤ 1 →
      ∑ i ∈ bins n R z l u, den n R i ≤ (u-l)/(l-1)+ε := by
  have hp : 0 < h := by norm_num [h]
  have hlp : 0 < l := by linarith
  have h1 : 0 < l - 1 := by linarith
  have hup := hlp.trans_le hlu
  have hst : Tendsto (fun n => step (ix n)) atTop (𝓝 0) := step_zero.comp ix_tendsto
  have hh : Tendsto (fun n => ((u-l)/(l-1) + step (ix n) * (u/h) * (l/(l-1))) *
      (1 + step (ix n)/h)) atTop (𝓝 ((u-l)/(l-1))) := by
    simpa using (((hst.mul_const (u/h)).mul_const (l/(l-1))).const_add ((u-l)/(l-1))).mul
      ((hst.div_const h).const_add 1)
  filter_upwards [hh.eventually (gt_mem_nhds (lt_add_of_pos_right ((u-l)/(l-1)) he))]
    with n hn
  intro R z hr _
  have hR := hp.trans_le hr
  have hstep := step_pos (ix n)
  have hc := card_top (m := ix n) (S := bins n R z l u)
    (div_le_div_of_nonneg_left hR.le hlp hlu)
    (fun i hi => ⟨(mass_bin_single hl hlu hr hi).1, (mass_bin_single hl hlu hr hi).2.1⟩)
  have hu : u/R ≤ u/h := div_le_div_of_nonneg_left hup.le hp hr
  calc
    _ ≤ ∑ _i ∈ bins n R z l u, step (ix n) * (u/R * (l/(l-1)) *
        (1 + step (ix n)/h)) := sum_le_sum fun _ hi => (mass_bin_single hl hlu hr hi).2.2
    _ ≤ (R/l - R/u + step (ix n)) * (u/R * (l/(l-1)) * (1 + step (ix n)/h)) := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((u-l)/(l-1) + step (ix n) * (u/R) * (l/(l-1))) * (1 + step (ix n)/h) := by
      rw [← mul_assoc]
      congr 1
      field_simp
    _ ≤ ((u-l)/(l-1) + step (ix n) * (u/h) * (l/(l-1))) *
        (1 + step (ix n)/h) := by gcongr
    _ ≤ _ := le_of_lt hn

end PS.DP

end PsBinsScope

section PsCoarseScope

/-! Group the coarse mesh into unit intervals of the reciprocal coordinate.
The cost of one interval is bounded by a difference of consecutive tail values.
-/
noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh

private def coarseIndex (n : ℕ) (R : ℝ) (i : ℕ) : ℕ := ⌊R / top (ix n) i⌋₊ - 7

private def tailValue (j : ℕ) : ℝ := 1814 / (4:ℝ)^j

private theorem index_bound {R z : ℝ} (hu : R ≤ 1) (hz : h ≤ z) :
    ⌊R/z⌋₊ - 7 < 20000 := by
  have hp := (show 0 < h by norm_num [h]).trans_le hz
  have hb : R/z ≤ ((20000:ℕ):ℝ) := by
    rw [div_le_iff₀ hp]
    refine hu.trans ?_
    push_cast
    unfold h at hz
    linarith only [hz]
  have hl := (Nat.floor_mono hb).trans_eq (Nat.floor_natCast _)
  omega

private theorem coarseIndex_mem {n i : ℕ} {R z : ℝ} (hl : h ≤ R) (hu : R ≤ 1)
    (hi : i ∈ coarse n R z) : coarseIndex n R i ∈ Ico (⌊R/z⌋₊ - 7) 20000 := by
  have hp : 0 < h := by norm_num [h]
  obtain ⟨_,_,hlo,hhi⟩ := mem_cells.mp (mem_filter.mp hi).1
  have hd := div_le_div_of_nonneg_left (hp.le.trans hl) (hp.trans hlo) hhi
  exact mem_Ico.mpr ⟨Nat.sub_le_sub_right (Nat.floor_mono hd) 7, index_bound hu hlo.le⟩

private theorem coarse_fiber (n : ℕ) (R z : ℝ) (j : ℕ) :
    ((coarse n R z).filter fun i => coarseIndex n R i = j) =
      bins n R z ((j:ℝ)+7) ((j:ℝ)+8) := by
  ext i
  rw [Finset.mem_filter, coarse, Finset.mem_filter, bins, Finset.mem_filter, coarseIndex]
  set v := R / top (ix n) i
  have he (hv : 7 ≤ v) : ⌊v⌋₊ - 7 = j ↔ (j:ℝ)+7 ≤ v ∧ v < (j:ℝ)+8 := by
    have hj : 7 ≤ ⌊v⌋₊ := Nat.le_floor (by simpa using hv)
    rw [show (⌊v⌋₊ - 7 = j) = (⌊v⌋₊ = j+7) by apply propext; omega,
      Nat.floor_eq_iff (by linarith only [hv] : 0 ≤ v)]
    push_cast
    rw [add_assoc, show (7:ℝ)+1 = 8 by norm_num]
  constructor
  · rintro ⟨⟨hm,hv⟩,ht⟩
    exact ⟨hm,(he hv).mp ht⟩
  · rintro ⟨hm,hj⟩
    have hv : 7 ≤ v := (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans hj.1
    exact ⟨⟨hm,hv⟩,(he hv).mpr hj⟩

private theorem coarse_toll (n : ℕ) (t : Table) (o : Bool) (R z θ : ℝ) (j : ℕ) :
    (∑ i ∈ (coarse n R z).filter (fun i => coarseIndex n R i = j), toll n t o R θ i) =
      (∑ i ∈ bins n R z ((j:ℝ)+7) ((j:ℝ)+8), den n R i) * (4 * tailValue j) := by
  rw [← coarse_fiber, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  have hv := (mem_filter.mp hi).2
  unfold coarseIndex at hj
  rw [toll, expense, ite_eq_left hv, hj, tailValue, mul_div_assoc]

private theorem tail_step (j : ℕ) :
    3/16 * (4 * tailValue j) = -tailValue (j+1) - -tailValue j := by
  unfold tailValue
  rw [pow_succ]
  ring

private theorem telescope (l u : ℕ) (hlu : l ≤ u) :
    (∑ j ∈ Ico l u, 3/16 * (4 * tailValue j)) ≤ tailValue l := by
  simp only [tail_step]
  rw [sum_Ico_sub (fun j => -tailValue j) hlu]
  have hu : 0 ≤ tailValue u := by unfold tailValue; positivity
  linarith only [hu]

private theorem coarse_mass :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ range 20000, ∀ R z : ℝ, h ≤ R → R ≤ 1 →
      (∑ i ∈ bins n R z ((j:ℝ)+7) ((j:ℝ)+8), den n R i) ≤ 3/16 := by
  refine (eventually_all_finset _).mpr fun j _ => ?_
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hl : 2 ≤ (j:ℝ)+7 := by linarith only [hj]
  have hlu : (j:ℝ)+7 ≤ (j:ℝ)+8 := by linarith
  filter_upwards [mass_bins (by norm_num : (0:ℝ) < 1/100) hl hlu] with n hn R z hR hu
  refine (hn R z hR hu).trans ?_
  rw [show (j:ℝ)+8-((j:ℝ)+7) = 1 by ring]
  have hm := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6)
    (show 6 ≤ (j:ℝ)+7-1 by linarith only [hj])
  linarith only [hm]

theorem coarse_sum :
    ∀ᶠ n : ℕ in atTop, ∀ (t : Table) (o : Bool) (R s z : ℝ), h ≤ R → R ≤ 1 → h ≤ z →
      ∑ i ∈ coarse n R z, toll n t o R (s/R) i ≤ 1814 / (4:ℝ)^(⌊R/z⌋₊-7) := by
  filter_upwards [coarse_mass] with n hn t o R s z hR hu hz
  have hm (i : ℕ) (hi : i ∈ coarse n R z) :
      coarseIndex n R i ∈ Ico (⌊R/z⌋₊ - 7) 20000 := coarseIndex_mem hR hu hi
  rw [← sum_fiberwise_of_maps_to hm (toll n t o R (s/R))]
  refine le_trans ?_ (telescope _ _ (index_bound hu hz).le)
  refine sum_le_sum fun j hj => ?_
  rw [coarse_toll]
  exact mul_le_mul_of_nonneg_right (hn j (mem_range.mpr (mem_Ico.mp hj).2) R z hR hu)
    (by unfold tailValue; positivity)

end PS.DP
end

end PsCoarseScope

section PsFineScope

noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh

private def fineIndex (n : ℕ) (R : ℝ) (i : ℕ) : ℕ :=
  ⌊40*(R/top (ix n) i)⌋₊

private lemma fine_index_mem {n i : ℕ} {R z : ℝ} {o : Bool}
    (hR : h ≤ R) (hz : h ≤ z) (hz2 : 2*z ≤ R) (hz3 : o = true → 3*z ≤ R)
    (hi : i ∈ fine n R z) :
    fineIndex n R i ∈ Ico (min 280 (row o (R/z))) 280 := by
  obtain ⟨hc,hu⟩ := mem_filter.mp hi
  obtain ⟨_,_,hl,ht⟩ := mem_cells.mp hc
  have hh : 0 < h := by norm_num [h]
  have hpos := hh.trans hl
  have hz0 := hh.trans_le hz
  have hv : R/z ≤ R/top (ix n) i :=
    div_le_div_of_nonneg_left (hh.le.trans hR) hpos ht
  have hlow : first o ≤ ⌊40*(R/z)⌋₊ := by
    apply Nat.le_floor
    cases o
    · have h2 : 2 ≤ R/z := (le_div_iff₀ hz0).mpr hz2
      norm_num [first]
      linarith only [h2]
    · have h3 : 3 ≤ R/z := (le_div_iff₀ hz0).mpr (hz3 rfl)
      norm_num [first]
      linarith only [h3]
  rw [mem_Ico, row, max_eq_right hlow]
  refine ⟨(min_le_right _ _).trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 40))), ?_⟩
  have h0 : 0 ≤ R := hh.le.trans hR
  unfold fineIndex
  rw [Nat.floor_lt (by positivity)]
  push_cast
  linarith only [hu]

private lemma fine_fiber {n k : ℕ} {R z : ℝ} (hR : h ≤ R) (hk : k < 280) :
    (fine n R z).filter (fun i => fineIndex n R i = k) =
      bins n R z ((k:ℝ)/40) (((k:ℝ)+1)/40) := by
  have hk' : (k:ℝ)+1 ≤ 280 := by exact_mod_cast (show k+1 ≤ 280 by omega)
  have hu : ((k:ℝ)+1)/40 ≤ 7 := by linarith only [hk']
  have h0 : 0 ≤ R := (by norm_num [h] : 0 ≤ h).trans hR
  ext i
  have ht := top_nonneg (ix n) i
  have he : fineIndex n R i = k ↔
      (k:ℝ)/40 ≤ R/top (ix n) i ∧ R/top (ix n) i < ((k:ℝ)+1)/40 := by
    rw [fineIndex, Nat.floor_eq_iff (by positivity), div_le_iff₀ (by norm_num : (0:ℝ) < 40),
      lt_div_iff₀ (by norm_num : (0:ℝ) < 40), mul_comm (40:ℝ)]
  rw [mem_filter, fine, mem_filter, bins, mem_filter, he]
  exact ⟨fun ⟨⟨hc,_⟩,hx⟩ => ⟨hc,hx⟩, fun ⟨hc,hx⟩ => ⟨⟨hc,hx.2.trans_le hu⟩,hx⟩⟩

private lemma toll_by_fiber {n k : ℕ} {R z : ℝ} (t : Table) (o : Bool) (θ : ℝ)
    (hR : h ≤ R) (hk : k < 280) :
    (∑ i ∈ fine n R z with fineIndex n R i = k, toll n t o R θ i) =
      (∑ i ∈ bins n R z ((k:ℝ)/40) (((k:ℝ)+1)/40), den n R i) *
        ((inc t o k (col θ):ℝ) * ((k:ℝ)-40)) := by
  rw [← fine_fiber hR hk, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hc,hk'⟩ := mem_filter.mp hi
  have hu : R/top (ix n) i < 7 := (mem_filter.mp hc).2
  unfold fineIndex at hk'
  rw [toll, expense, ite_eq_right hu.not_ge, hk']

private lemma telescope_fine {t : Table} (ht : Checked t) (o : Bool)
    {y j : ℕ} (hy : first o ≤ y) (hy' : y ≤ 280) (hj : j < 144)
    {ε : ℝ} (he : 0 < ε) :
    (∑ k ∈ Ico y 280, ((inc t o k j:ℝ) + ε/280)) ≤ (t o y j:ℝ) - 1814 + ε := by
  rw [sum_add_distrib]
  apply add_le_add
  · have hsum := sum_Ico_sub (fun k => -(t o k j:ℝ)) hy'
    simp only [neg_sub_neg, ht.endrow o j hj, Nat.cast_ofNat] at hsum
    rw [← hsum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    have hstep : (t o (k+1) j:ℝ) + inc t o k j ≤ t o k j := by
      exact_mod_cast ht.step o k j (hy.trans h1) h2 hj
    linarith only [hstep]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hc : ((280-y:ℕ):ℝ) ≤ 280 := by exact_mod_cast Nat.sub_le 280 y
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ε/280)).trans_eq (by ring)

private lemma fine_pay (t : Table) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ o : Bool, ∀ k ∈ Ico (80:ℕ) 280, ∀ j ∈ range 144,
      ∀ R z : ℝ, h ≤ R → R ≤ 1 →
      (∑ i ∈ bins n R z ((k:ℝ)/40) (((k:ℝ)+1)/40), den n R i) *
        ((inc t o k j:ℝ) * ((k:ℝ)-40)) ≤ (inc t o k j:ℝ) + ε/280 := by
  refine eventually_all.mpr fun o => (eventually_all_finset _).mpr fun k hk =>
    (eventually_all_finset _).mpr fun j _ => ?_
  have hk' : (80:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hl : 2 ≤ (k:ℝ)/40 := by linarith only [hk']
  have hlu : (k:ℝ)/40 ≤ ((k:ℝ)+1)/40 := by linarith
  let E := (inc t o k j:ℝ) * ((k:ℝ)-40)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hk'])
  let δ := ε/280 / (E+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hdE : δ * E ≤ ε/280 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : E+1 ≠ 0)
  have hcost : ((((k:ℝ)+1)/40 - k/40)/(k/40-1)) * E = (inc t o k j:ℝ) := by
    have hne : (k:ℝ)/40-1 ≠ 0 := by linarith only [hl]
    unfold E
    rw [div_mul_eq_mul_div, div_eq_iff hne]
    ring
  filter_upwards [mass_bins hd hl hlu] with n hn
  intro R z hR hR1
  refine (mul_le_mul_of_nonneg_right (hn R z hR hR1) hE).trans ?_
  rw [add_mul, hcost]
  exact add_le_add le_rfl hdE

theorem fine_sum {t : Table} {ε : ℝ} (ht : Checked t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (o : Bool) (R s z : ℝ), h ≤ R → R ≤ 1 → h ≤ z → 2*z ≤ R →
      (o = true → 3*z ≤ R) →
      ∑ i ∈ fine n R z, toll n t o R (s/R) i ≤
        (t o (min 280 (row o (R/z))) (col (s/R)):ℝ) - 1814 + ε := by
  filter_upwards [fine_pay t he] with n hn
  intro o R s z hR hR1 hz hz2 hz3
  let y := min 280 (row o (R/z))
  have hy : first o ≤ y := le_min (by cases o <;> decide) (le_max_left _ _)
  have h80 : 80 ≤ y := le_trans (by cases o <;> decide : 80 ≤ first o) hy
  have hj : col (s/R) < 144 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  have hmap : ∀ i ∈ fine n R z, fineIndex n R i ∈ Ico y 280 :=
    fun _ hi => fine_index_mem hR hz hz2 hz3 hi
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans (sum_le_sum ?_) (telescope_fine ht o hy (min_le_left _ _) hj he)
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  rw [toll_by_fiber t o (s/R) hR hu]
  exact hn o k (mem_Ico.mpr ⟨h80.trans hl,hu⟩) _ (mem_range.mpr hj) R z hR hR1

end PS.DP
end

end PsFineScope

section PsTollScope

/-! A choice at each feasible grid point and its total cost over the mesh. -/

noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh

variable {t : Table} {ε : ℝ} {o : Bool} {n i : ℕ} {R z : ℝ}

private theorem cap_le (o : Bool) (R z : ℝ) : cap o R z ≤ z := by
  unfold cap
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem cap_three (ho : o = true) (R z : ℝ) : 3*cap o R z ≤ R := by
  rw [cap, ite_eq_left ho]
  linarith only [min_le_right z (R/3)]

theorem expense_choice (ht : Checked t) {xs : List ℕ} {s : ℝ} (p : Node n xs o R s z)
    (hi : i ∈ cells (ix n) h (cap o R z)) :
    let v := R/top (ix n) i
    0 ≤ expense t o (s/R) v ∧ OptionCost t o (s/R) v (expense t o (s/R) v) := by
  intro v
  have hh : 0 < h := by norm_num [h]
  have hr := hh.trans_le p.room
  have hθ := div_nonneg p.pos.sp hr.le
  have hθ1 := (div_le_one hr).mpr p.pos.left
  by_cases hv : 7 ≤ v
  · rw [expense, ite_eq_left hv]
    refine ⟨by positivity, tail_choice ht hθ hθ1 ?_⟩
    have h7 : 7 ≤ ⌊v⌋₊ := Nat.le_floor (by simpa using hv)
    rw [Nat.cast_sub h7, Nat.cast_ofNat, add_sub_cancel]
    exact Nat.floor_le (by linarith)
  obtain ⟨_,_,hl,hu⟩ := mem_cells.mp hi
  have hx := hh.trans hl
  have hxz := hu.trans (cap_le o R z)
  have hk : first o ≤ ⌊40*v⌋₊ := by
    apply Nat.le_floor
    cases o
    · have hv₂ : 2 ≤ v := (le_div_iff₀ hx).mpr (by linarith [(p.valid rfl).1])
      norm_num [first]
      linarith
    · have hv₃ : 3 ≤ v := (le_div_iff₀ hx).mpr (by linarith [cap_three rfl R z])
      norm_num [first]
      linarith
  have hp : 0 ≤ v := div_nonneg hr.le hx.le
  have hk' := Nat.floor_le (by positivity : 0 ≤ 40*v)
  have hu' : ⌊40*v⌋₊ < 280 := by
    have : (⌊40*v⌋₊:ℝ) < 280 := by linarith
    exact_mod_cast this
  rw [expense, ite_eq_right hv]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ?_),
    finite_choice ht hθ hθ1 rfl hk hu' hk' (Nat.lt_floor_add_one _) ?_⟩
  · have hf : 40 ≤ first o := by cases o <;> decide
    exact_mod_cast hf.trans hk
  · intro ho
    have he : s/R*v = s/top (ix n) i := by unfold v; field_simp
    rcases (p.valid ho).2 with hs | hs
    · left
      rw [he, one_le_div hx]
      exact hxz.trans hs
    · right
      rw [sub_mul, he]
      unfold v
      rw [← mul_div_assoc, ← sub_div, le_div_iff₀ hx]
      linarith

private theorem split_pot (ht : Checked t) (o : Bool) (θ u : ℝ) :
    (t o (min 280 (row o u)) (col θ):ℝ) - 1814 + 1814 / (4:ℝ)^(⌊u⌋₊-7) =
      pot t o θ u := by
  by_cases hu : 7 ≤ u
  · have hr : 280 ≤ row o u := by
      apply le_max_of_le_right
      exact Nat.le_floor (by push_cast; linarith only [hu])
    have hc : col θ < 144 := lt_of_le_of_lt (min_le_left _ _) (by decide)
    rw [pot, ite_eq_left hu, min_eq_left hr, ht.endrow o _ hc, Nat.cast_ofNat,
      sub_self, zero_add]
  · have hr : row o u ≤ 280 := by
      refine max_le ?_ ?_
      · cases o <;> decide
      · exact ((Nat.floor_lt' (by decide : 280 ≠ 0)).mpr
          (by push_cast; linarith only [hu] : 40*u < ((280:ℕ):ℝ))).le
    have hf : ⌊u⌋₊ < 7 := (Nat.floor_lt' (by decide)).mpr (by simpa using lt_of_not_ge hu)
    rw [pot, ite_eq_right hu, min_eq_right hr, Nat.sub_eq_zero_of_le hf.le, pow_zero,
      div_one, sub_add_cancel]

private theorem split_toll (n : ℕ) (t : Table) (o : Bool) (R θ z : ℝ) :
    (∑ i ∈ cells (ix n) h z, toll n t o R θ i) =
      (∑ i ∈ fine n R z, toll n t o R θ i) + ∑ i ∈ coarse n R z, toll n t o R θ i := by
  simpa only [fine,coarse,not_lt] using
    (sum_filter_add_sum_filter_not (cells (ix n) h z)
      (fun i => R/top (ix n) i < 7) (toll n t o R θ)).symm

theorem toll_sum (ht : Checked t) (he : 0 < ε) :
  ∀ᶠ n : ℕ in atTop, ∀ (o : Bool) (R s z : ℝ), h ≤ R → R ≤ 1 → h ≤ z →
    (o = true → 3*h ≤ R) → (o = false → 2*z ≤ R) →
    ∑ i ∈ cells (ix n) h (cap o R z), toll n t o R (s/R) i ≤ pot t o (s/R) (R/z) + ε := by
  filter_upwards [fine_sum ht he, coarse_sum] with n hf hc o R s z hr hr1 hz h3 h2
  have hh : 0 < h := by norm_num [h]
  have hcap : h ≤ cap o R z := by
    unfold cap
    split
    · rename_i ho
      exact le_min hz (by linarith only [h3 ho])
    · exact hz
  have hc2 : 2*cap o R z ≤ R := by
    cases o
    · exact h2 rfl
    · linarith only [hh,hcap,cap_three rfl R z]
  have hmon := pot_anti ht o (s/R)
    (div_le_div_of_nonneg_left (hh.trans_le hr).le (hh.trans_le hcap) (cap_le o R z))
  have hfin := hf o R s _ hr hr1 hcap hc2 (fun ho => cap_three ho R z)
  have hcoarse := hc t o R s _ hr hr1 hcap
  rw [split_toll]
  refine (add_le_add hfin hcoarse).trans ?_
  rw [add_right_comm, split_pot ht]
  exact add_le_add_left hmon ε

end PS.DP
end

end PsTollScope
