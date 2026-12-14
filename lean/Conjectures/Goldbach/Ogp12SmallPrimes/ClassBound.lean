import Conjectures.Goldbach.Ogp12SmallPrimes.FormBridge
import Conjectures.Goldbach.Ogp12SmallPrimes.EnergyBudget

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open scoped Classical
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (unitModuli log_large)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (directionsQ energyQ KernelQ)
noncomputable section

variable {S : ℕ → Prop} {θ E X : ℝ} {b T : ℕ} {F : Form} {W : Finset Point} {c : ℕ → ℕ}

lemma energy_subset (hx : 1 ≤ X) (hb : 1 ≤ b) (hf : F.Reduced b)
    (hd : W ⊆ directionsQ 1 b F.system X θ) (p : ℕ → Point → ℤ → ℂ)
    (hp : ∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ 1 b F.system X θ,
      KernelQ b F.system X q w (p q w)) :
    ∑ w ∈ W, ∑ q ∈ unitModuli X θ c, energy b F X w q (c q) (p q w) ≤
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ 1 b F.system X θ,
      energyQ 1 b F.system X q (c q) w (p q w) := by
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  have hq' : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
  refine (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => tsum_nonneg fun _ => sq_nonneg _)).trans_eq ?_
  exact sum_congr rfl fun w hw => energy_eq hb hx hf hq' _ hw (hp q hq w hw)

theorem class_saving (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (he : FamilyEnergy θ E S) :
    ClassSaving θ E S := by
  intro j
  let k := 5 + j * 2
  filter_upwards [eventually_gt_atTop 1, log_large 1024, small_bound E, he k] with X hx hl hbX hsave
  intro b hb hbx hS c T _ _ F hf W hw
  have hb' : 1 ≤ b := by omega
  have hl' : 1 ≤ Real.log X := by linarith
  have hl₀ : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  let V := W.filter fun w => usable b X θ (F.size w)
  have ha (w : Point) (h : w ∈ V) : shell F T w ∧ usable b X θ (F.size w) :=
    ⟨hw w (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hcost : ∑ w ∈ W, classCost b X θ c F w = ∑ w ∈ V, classCost b X θ c F w := by
    refine (sum_subset (filter_subset _ _) fun w h hn => ?_).symm
    have hnot : ¬usable b X θ (F.size w) := fun hu => hn (mem_filter.mpr ⟨h, hu⟩)
    simp [classCost, inactive_row hb' hx.le (hbX b hbx) hf hnot]
  rw [hcost]
  rcases V.eq_empty_or_nonempty with rfl' | ⟨v, hv⟩
  · rw [rfl', sum_empty, mul_zero]; exact sq_nonneg _
  have hprim := hf.isPrimitive (ha v hv).2
  obtain ⟨p, hp, hen⟩ := hsave b hb hbx hS F.system hf.isReduced hprim hf.isReduced hf.compatible c
  have hd : V ⊆ directionsQ 1 b F.system X θ := fun w h => direction_mem hx.le hf (ha w h).1 (ha w h).2
  have htotal := (energy_subset hx.le hb' hf hd p (c := c) hp).trans hen
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left htotal
    (by positivity : 0 ≤ 1024 * X * Real.log X ^ 4)) ?_)
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun w h => class_cauchy hb' hx.le hl' hθ hθ' (hbX b hbx) hf
      (ha w h).2 (ha w h).1 c (fun q => p q w) (fun q hq => ?_)
    exact fits_of_kernel hf (hp q hq w (hd h))
  · calc
      _ = 1024 / Real.log X * (X / Real.log X ^ j) ^ 2 := by
        rw [show k = 5 + j * 2 from rfl, pow_add, pow_mul]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hl₀).mpr hl)

theorem typeII_estimate (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hd : DiskFamily S) (E : ℝ) :
    SecondSaving θ E S :=
  second_estimate (row_saving (class_saving hθ hθ' (family_energy hθ hθ' hd E)))

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
