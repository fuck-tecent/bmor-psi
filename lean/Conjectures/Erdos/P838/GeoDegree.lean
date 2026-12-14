import Conjectures.Erdos.P838.GeoWalks
import Conjectures.Erdos.P838.Growth

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def laterWithin (T : Finset Pt) (d : Pt → Pt → ℝ) (a : Pt) (h : ℝ) : Finset Pt :=
  (successors T a).filter fun b => d a b ≤ h

@[simp] theorem mem_laterWithin {T : Finset Pt} {d : Pt → Pt → ℝ} {a b : Pt} {h : ℝ} :
    b ∈ laterWithin T d a h ↔ b ∈ T ∧ x a < x b ∧ d a b ≤ h := by
  simp [laterWithin, successors, and_assoc]

theorem geometric_finset_le_two {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 2) (I : Finset ℕ) :
    ∑ i ∈ I, q ^ i ≤ 2 := by
  let n := I.sup id + 1
  have hsub : I ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have h₁ : q < 1 := hq.trans_lt (by norm_num)
  calc
    _ ≤ ∑ i ∈ range n, q ^ i := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hq₀ i)
    _ = (1 - q ^ n) / (1 - q) := (eq_div_iff (sub_pos.mpr h₁).ne').mpr (geom_sum_mul_neg q n)
    _ ≤ 2 := (div_le_iff₀ (sub_pos.mpr h₁)).mpr (by linarith [pow_nonneg hq₀ n])

theorem exp_neg_log_two_le_half {r : ℝ} (hr : Real.log 2 ≤ r) :
    Real.exp (-r) ≤ 1 / 2 := by
  calc
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hr)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem row_le_of_degree_bound {T : Finset Pt} {d : Pt → Pt → ℝ} {a : Pt}
    {M ε δ step rate : ℝ} (hδ : 0 ≤ δ) (hstep : 0 < step) (hrate : 0 ≤ rate)
    (hmin : ∀ b ∈ successors T a, δ ≤ d a b)
    (hdeg : ∀ h ≥ 0, ((laterWithin T d a h).card : ℝ) ≤ Real.exp ((h + ε) * M))
    (hgap : (ε + step) * M + 2 * Real.log 2 ≤ (rate - M) * δ)
    (hdecay : Real.log 2 ≤ (rate - M) * step) :
    ∑ b ∈ successors T a, Real.exp (-rate * d a b) ≤ 1 / 2 := by
  let A := successors T a
  let index (b : Pt) := ⌊(d a b - δ) / step⌋₊
  let I := A.image index
  let q := Real.exp (-((rate - M) * step))
  let C := Real.exp ((ε + step) * M - (rate - M) * δ)
  have hq : q ≤ 1 / 2 := exp_neg_log_two_le_half hdecay
  have hC : C ≤ 1 / 4 := by
    have hc : (ε + step) * M - (rate - M) * δ ≤ -(Real.log 2 + Real.log 2) := by linarith
    calc
      C ≤ Real.exp (-(Real.log 2 + Real.log 2)) := Real.exp_le_exp.mpr hc
      _ = _ := by rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  have binEstimate (k : ℕ) :
      ∑ b ∈ A with index b = k, Real.exp (-rate * d a b) ≤ C * q ^ k := by
    let F := A.filter fun b => index b = k
    let lo := δ + (k : ℝ) * step
    let hi := δ + ((k : ℝ) + 1) * step
    have hbounds (b : Pt) (hb : b ∈ F) : lo ≤ d a b ∧ d a b ≤ hi := by
      obtain ⟨hA, hindex⟩ := mem_filter.mp hb
      have hf₁ := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hmin b hA)) hstep.le)
      have hf₂ := Nat.lt_floor_add_one ((d a b - δ) / step)
      change (index b : ℝ) ≤ (d a b - δ) / step at hf₁
      change (d a b - δ) / step < (index b : ℝ) + 1 at hf₂
      rw [hindex] at hf₁ hf₂
      have h₁ := (le_div_iff₀ hstep).mp hf₁
      have h₂ := (div_lt_iff₀ hstep).mp hf₂
      exact ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
    have hsub : F ⊆ laterWithin T d a hi := fun b hb =>
      mem_filter.mpr ⟨(mem_filter.mp hb).1, (hbounds b hb).2⟩
    have hcard : (F.card : ℝ) ≤ Real.exp ((hi + ε) * M) := by
      have hhi : 0 ≤ hi := by dsimp [hi]; positivity
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hdeg hi hhi)
    calc
      _ ≤ ∑ _b ∈ F, Real.exp (-rate * lo) := sum_le_sum (fun b hb =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbounds b hb).1 (neg_nonpos.mpr hrate)))
      _ = (F.card : ℝ) * Real.exp (-rate * lo) := by simp
      _ ≤ Real.exp ((hi + ε) * M) * Real.exp (-rate * lo) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = _ := by
        dsimp [C, q, hi, lo]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hmap : ∀ b ∈ A, index b ∈ I := fun b hb => mem_image_of_mem index hb
  calc
    _ = ∑ k ∈ I, ∑ b ∈ A with index b = k, Real.exp (-rate * d a b) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ I, C * q ^ k := sum_le_sum (fun k _ => binEstimate k)
    _ = C * ∑ k ∈ I, q ^ k := by rw [mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (geometric_finset_le_two (Real.exp_pos _).le hq I)
      (Real.exp_pos _).le
    _ ≤ _ := by linarith

theorem surviving_chains_log_le {T : Finset Pt} {d : Pt → Pt → ℝ}
    {M ε δ step rate Uc Uu : ℝ}
    (hT : T.Nonempty) (hinj : Set.InjOn x (T : Set Pt))
    (hδ : 0 ≤ δ) (hstep : 0 < step) (hrate : 0 ≤ rate)
    (hmin : ∀ a ∈ T, ∀ b ∈ successors T a, δ ≤ d a b)
    (hdeg : ∀ a ∈ T, ∀ h ≥ 0, ((laterWithin T d a h).card : ℝ) ≤ Real.exp ((h + ε) * M))
    (hgap : (ε + step) * M + 2 * Real.log 2 ≤ (rate - M) * δ)
    (hdecay : Real.log 2 ≤ (rate - M) * step)
    (hcap : ∀ S ∈ chains true T, walkCost d (sortedVertices S) ≤ Uc)
    (hcup : ∀ S ∈ chains false T, walkCost d (sortedVertices S) ≤ Uu) :
    Real.log (prodCount T : ℝ) ≤
      2 * Real.log (T.card : ℝ) + rate * (Uc + Uu) + 2 * Real.log 2 := by
  have hrow (a : Pt) (ha : a ∈ T) :=
    row_le_of_degree_bound hδ hstep hrate (hmin a ha) (hdeg a ha) hgap hdecay
  have h₁ := chain_count_of_row_le hinj hrate hrow hcap
  have h₂ := chain_count_of_row_le hinj hrate hrow hcup
  have hN : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hT)
  have hprod : 0 < (prodCount T : ℝ) := Nat.cast_pos.mpr (prodCount_pos hT)
  have hh : (prodCount T : ℝ) ≤
      ((2 * T.card) * Real.exp (rate * Uc)) * ((2 * T.card) * Real.exp (rate * Uu)) := by
    rw [prodCount, Nat.cast_mul]
    exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have hk := Real.log_le_log hprod hh
  have hp : 0 < (2 : ℝ) * T.card := by positivity
  rw [Real.log_mul (mul_pos hp (Real.exp_pos _)).ne' (mul_pos hp (Real.exp_pos _)).ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN.ne'] at hk
  linarith only [hk]

theorem surviving_chains_log_le_of_scale {T : Finset Pt} {d : Pt → Pt → ℝ}
    {M ε δ Uc Uu : ℝ}
    (hT : T.Nonempty) (hinj : Set.InjOn x (T : Set Pt))
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hmin : ∀ a ∈ T, ∀ b ∈ successors T a, δ ≤ d a b)
    (hdeg : ∀ a ∈ T, ∀ h ≥ 0, ((laterWithin T d a h).card : ℝ) ≤ Real.exp ((h + ε) * M))
    (hlarge : Real.log 2 ≤ ε * M) (hlarge' : Real.log 2 ≤ 4 * ε ^ 2 * M / δ)
    (hcap : ∀ S ∈ chains true T, walkCost d (sortedVertices S) ≤ Uc)
    (hcup : ∀ S ∈ chains false T, walkCost d (sortedVertices S) ≤ Uu) :
    Real.log (prodCount T : ℝ) ≤
      2 * Real.log (T.card : ℝ) + (1 + 4 * ε / δ) * M * (Uc + Uu) + 2 * Real.log 2 := by
  let rate := (1 + 4 * ε / δ) * M
  have heq : (rate - M) * δ = 4 * ε * M := by
    dsimp [rate]
    field_simp [hδ.ne']
    ring
  have heq' : (rate - M) * ε = 4 * ε ^ 2 * M / δ := by
    dsimp [rate]
    ring
  have hgap : (ε + ε) * M + 2 * Real.log 2 ≤ (rate - M) * δ := by
    rw [heq]
    linarith only [hlarge]
  have hdecay : Real.log 2 ≤ (rate - M) * ε := by rwa [heq']
  exact surviving_chains_log_le hT hinj hδ.le hε (show 0 ≤ rate by dsimp [rate]; positivity)
    hmin hdeg hgap hdecay hcap hcup

end Erdos838
