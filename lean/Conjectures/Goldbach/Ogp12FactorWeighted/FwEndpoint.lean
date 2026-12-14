import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FactorWeighted.FwMesh

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open ArithmeticFunction

lemma fwRetained_size {X β : ℝ} {q c : ℕ} {z : ℕ × ℤ} (hx : 1 ≤ X) (hb' : β ≤ 7/16)
    (hz : z ∈ fwRetained X q c) : fwSmallCut X β < normSq z := by
  obtain ⟨_, hp, hz'⟩ := mem_filter.mp hz
  have hx0 : 0 < X := by linarith
  have he : X ^ (β) ≤ X ^ (7 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hl : fwSmallCut X β < z.1 := (Nat.floor_lt (by positivity : 0 ≤ X ^ (β))).mpr (he.trans_lt hz')
  rw [normSq_eq]; nlinarith [hp.two_le]

theorem fwPrimitive_split {X α β : ℝ} (hx : 1 ≤ X) (hb' : β ≤ 7/16) (ha : 0 ≤ α) (hb : 0 ≤ β) (q c : ℕ) :
    ∑ z ∈ fwPrimitivePairs X q c, weight z = fwFirstSum X α β q c + fwSecondSum X α β q c := by
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx hb)
  have hv : 1 ≤ fwLargeCut X α := Nat.le_floor (by simpa using Real.one_le_rpow hx ha)
  rw [fwFirstSum, fwSecondSum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hr := (mem_filter.mp hz).1
  rw [weight, vonMangoldt_apply_prime (mem_filter.mp hr).2.1,
    vaughan hu hv (fwRetained_size hx hb' hr), mul_add]
theorem fwPrimitive_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |fwTrimmed X q c - ∑ z ∈ fwPrimitivePairs X q c, weight z| ≤
      16 * Real.log X ^ 3 * Real.sqrt X := by
  have hs : fwPrimitivePairs X q c ⊆ fwRetained X q c := filter_subset _ _
  have hm : ∀ z ∈ (fwRetained X q c \ fwPrimitivePairs X q c).filter (fun z => weight z ≠ 0),
      normSq z ∈ powers ⌊X⌋₊ := by
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    obtain ⟨hr, hnot⟩ := mem_sdiff.mp hz
    obtain ⟨hz, hp, _⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨norm_mem hz, (powers_of_weight hw).2, fun hn =>
      hnot (mem_filter.mpr ⟨hr, prime_primitive hp hn⟩)⟩
  have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
    (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
  rw [fwTrimmed, ← sum_sdiff_eq_sub hs, abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z),
    support_mass]
  refine (mass_on_norms (by linarith : 1 ≤ X) (filter_subset _ _) hm).trans ?_
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 8 * Real.log X ^ 2)).trans_eq (by ring)

def fwLoss (X : ℝ) := 24 * Real.log X ^ 3 * Real.sqrt X

lemma fw_nonunit {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : θ ≤ 1 / 2)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : ¬ c.Coprime q) : err X q c ≤ fwLoss X := by
  have hx1 : 1 ≤ X := by linarith
  have hq' := (mem_moduli hx1).mp hq
  have hqx : (q : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hq'.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 hθ)
  rw [err, mainTerm, density, ite_eq_right hc, zero_mul, sub_zero, abs_of_nonneg (mass_nonneg _ _ _)]
  exact nonunit_mass hx hl hq'.1 hqx hc

lemma fw_loss_negligible {θ : ℝ} (hθ : θ < 1 / 2) (j : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∑ _q ∈ moduli X θ, fwLoss X ≤ X / Real.log X ^ j := by
  filter_upwards [eventually_gt_atTop 1, power_saving (show 1 / 2 + θ < 1 by linarith) 24 3 j]
    with X hx h
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  rw [sum_const, nsmul_eq_mul, moduli, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Real.rpow_add hx0, ← mul_assoc, mul_comm _ (X ^ θ)] at h
  unfold fwLoss
  rw [Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X ^ θ))
    (by positivity)).trans h

def fwUnits (X θ σ : ℝ) (c : ℕ) := (fwModuli X θ σ).filter fun q => c.Coprime q

def FwTypeII (θ σ α β : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ,
  ∑ q ∈ fwUnits X θ σ c, |fwSecondSum X α β q c| ≤ X / Real.log X ^ j

def FwTrim (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
  ∑ q ∈ moduli X θ, |mass X q (c q) - fwTrimmed X q (c q)| ≤ X / Real.log X ^ j

theorem fw_budget {X θ σ α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : θ ≤ 1 / 2) (ha : 0 ≤ α) (hb : 0 ≤ β) (hb' : β ≤ 7/16) (c : ℕ) :
    ∑ q ∈ fwModuli X θ σ, err X q c ≤
      ((∑ q ∈ moduli X θ, |mass X q c - fwTrimmed X q c|) +
        ∑ _q ∈ moduli X θ, fwLoss X) +
      ((∑ q ∈ unitModuli X θ (fun _ => c), |fwFirstSum X α β q c - mainTerm X q c|) +
        ∑ q ∈ fwUnits X θ σ c, |fwSecondSum X α β q c|) := by
  have hx' : 1 ≤ X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hL : 0 ≤ fwLoss X := by unfold fwLoss; positivity
  have hs : fwModuli X θ σ ⊆ moduli X θ := fw_all hx'
  have hsu : fwUnits X θ σ c ⊆ unitModuli X θ (fun _ => c) :=
    fun _ hq => mem_filter.mpr ⟨hs (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  refine le_trans ?_ (add_le_add (add_le_add (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => abs_nonneg _)) (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hL)))
    (add_le_add (sum_le_sum_of_subset_of_nonneg hsu (fun _ _ _ => abs_nonneg _)) le_rfl))
  rw [← sum_add_distrib, ← sum_add_distrib, fwUnits, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  split
  next =>
    have hh : |fwTrimmed X q c - (fwFirstSum X α β q c + fwSecondSum X α β q c)| ≤ fwLoss X := by
      rw [← fwPrimitive_split hx' hb' ha hb q c]
      refine (fwPrimitive_error hx hl q c).trans ?_
      unfold fwLoss
      gcongr
      norm_num
    rw [err]
    refine (abs_sub_le _ (fwFirstSum X α β q c + fwSecondSum X α β q c) _).trans
      (add_le_add ((abs_sub_le _ (fwTrimmed X q c) _).trans (add_le_add le_rfl hh)) ?_)
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  next hc =>
    rw [add_zero]
    exact le_add_of_nonneg_of_le (abs_nonneg _) (fw_nonunit hx hl hθ (hs hq) hc)

theorem fw_endpoint {θ σ α β : ℝ} (h : Region θ σ)
    (ha : 9/16 < α) (hb : 0 < β) (hb' : θ + β < 7/48)
    (ht : FwTrim θ) (hi : UnitEstimate θ fun X q c => fwFirstSum X α β q c - mainTerm X q c)
    (hii : FwTypeII θ σ α β) : FwEndpoint θ σ := by
  have hθ : θ < 1/2 := by linarith [h.right]
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 4, fw_loss_negligible hθ (j + 1),
    ht (j + 1), hi (j + 1), hii (j + 1)] with X hx hl he ht' hi' hii'
  intro c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  refine (fw_budget hx (by linarith) hθ.le (show 0 ≤ α by linarith) hb.le
    (by linarith [h.left]) c).trans ((add_le_add (add_le_add (ht' (fun _ => c)) he)
    (add_le_add (hi' (fun _ => c)) (hii' c))).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
