import Conjectures.Goldbach.Ogp12FactorWeighted.FwBlock

/- Variant of the Ogp12FiWeighted sheet argument.  A sparsity test is made
   after restricting the direction norm, before grouping the frequencies. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical
variable {X R Y T D U E F Z V ρ θ K L : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {keep : ℝ × ℝ → Prop}
  {t : ℝ × ℝ} {S : Finset (ℕ × ℕ)}

def SparseSheet (q a : ℕ) (Y D Z : ℝ) (W : Finset (ℤ × ℤ)) (t : ℝ × ℝ) :=
  ∀ i ∈ grid q, (resonant q a W D t i).card * (q : ℝ) ≤ Y / Z

def FwCaptured (Y D U E Z V ρ : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ)
    (W : Finset (ℤ × ℤ)) (keep : ℝ × ℝ → Prop) :=
  ∀ q ∈ Q, ∀ t, SparseSheet q (c q) Y D Z W t ∨
    Grouping Y U E Z V ρ q t (wings q W D t) (selections q keep t)

lemma fw_sheet_charge (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hq : q ∈ Q)
    (hs : S ⊆ grid q) (hg : SparseSheet q (c q) Y D Z W t ∨
      Grouping Y U E Z V ρ q t (wings q W D t) S) (A : ℕ × ℕ → ℂ)
    (ha : ∀ j ∈ grid q, j ∉ S → A j = 0) :
    ∑ i ∈ grid q, sheetWeight q (c q) W (bandKernel X D) t i * ‖sheetDFT q A i‖ ^ 2 ≤
      (q : ℝ) ^ 2 * ∑ j ∈ grid q, freqWeight X R Y T U E Z V ρ W q (t + point q j) * ‖A j‖ ^ 2 := by
  rcases hg with hg|hg
  case inr => exact sheet_charge p hz hq hs hg A ha
  have hq' := p.pos q hq
  have hr := p.radius
  have hy := p.norm
  have ht : 1 ≤ T := (one_le_tau hq').trans (p.moduli q hq).2.2
  let l := 2 * T ^ 4 / R * (Y / Z) + W.card * (1 / X ^ 16) ^ 2
  have hle (i : ℕ × ℕ) (hi : i ∈ grid q) :
      sheetWeight q (c q) W (bandKernel X D) t i ≤ l := by
    refine (weight_near p.size p.width q (c q) (p.normal q hq) t i).trans
      (add_le_add_left ?_ _)
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    have h₁ : (resonant q (c q) W D t i).card * R ≤ 2 * (Y / Z) := by
      linarith only [hg i hi,mul_le_mul_of_nonneg_left (p.moduli q hq).1.1
        (Nat.cast_nonneg (resonant q (c q) W D t i).card : (0 : ℝ) ≤ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ht)) (by positivity))
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg _)).trans ?_
  rw [← mul_sum, sheet_parseval hq', mul_left_comm]
  conv_lhs => arg 2; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_
    (sq_nonneg _)) (sq_nonneg _)
  unfold l freqWeight charge
  exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (surcharge_nonneg p.norm q))) (by positivity)) _

lemma fw_sheet_cut (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hq : q ∈ Q)
    (hg : FwCaptured Y D U E Z V ρ Q c W keep) (t : ℝ × ℝ) :
    ∑ j ∈ grid q, maskCost q (c q) W (bandKernel X D) f (t + point q j) ≤
    (∑ j ∈ grid q, freqWeight X R Y T U E Z V ρ W q (t + point q j) * ‖sample f (t + point q j)‖ ^ 2) +
      2 * ∑ j ∈ grid q, crossCost q (c q) W (bandKernel X D) f (removed keep f) (t + point q j) := by
  have hq' := p.pos q hq
  have hf := (disc X).finite_toSet.subset p.support
  let A := sheet q t f
  let B := fun j => removed keep f (t + point q j)
  let L := sheetWeight q (c q) W (bandKernel X D) t
  have ha (j : ℕ × ℕ) (hj : j ∈ grid q) (hn : j ∉ selections q keep t) : (A - B) j = 0 := by
    have hh : ¬ keep (t + point q j) := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
    simp [A, B, sheet, removed, hh]
  have he := fw_sheet_charge p hz hq (filter_subset _ _) (hg q hq t) _ ha
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp
  rw [maskCost_sheet hq' _ _ _ hf, mul_add, mul_left_comm _ 2, crossCost_sheet hq' _ _ _ hf]
  calc
    _ ≤ ∑ i ∈ grid q, L i * (‖sheetDFT q (A - B) i‖ ^ 2 +
        2 * bracket (sheetDFT q B i) (sheetDFT q A i)) := by
      refine sum_le_sum fun i _ => ?_
      have hl : 0 ≤ L i := by
        unfold L sheetWeight
        exact sum_nonneg fun w _ => by split <;> simp [response]
      rw [sheet_sub]; exact mul_le_mul_of_nonneg_left (bracket_cost _ _) hl
    _ ≤ _ := by
      simp only [mul_add, mul_left_comm (L _) 2, sum_add_distrib, ← mul_sum]
      refine add_le_add (he.trans ?_) le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg p hz)
      simp only [A, B, Pi.sub_apply, sheet, removed]; split <;> simp

lemma fw_cut_grid (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hg : FwCaptured Y D U E Z V ρ Q c W keep)
    {m q : ℕ} (hm : 2 * ⌊4 * X⌋₊ < m) (hq : q ∈ Q) (hd : q ∣ m) :
    (m : ℝ) ^ 2 * ∑ w ∈ W, packetEnergy q (c q) w (bandKernel X D) f ≤
      (∑ j ∈ grid m, freqWeight X R Y T U E Z V ρ W q (point m j) * ‖sample f (point m j)‖ ^ 2) +
      2 * ∑ j ∈ grid m, crossCost q (c q) W (bandKernel X D) f (removed keep f) (point m j) := by
  have hq' := p.pos q hq
  have hm' : 0 < m := by omega
  calc
    _ = ∑ j ∈ grid m, maskCost q (c q) W (bandKernel X D) f (point m j) := by
      unfold maskCost; rw [mul_sum, sum_comm (s := grid m)]
      exact sum_congr rfl fun w hw => packet_samples hq' (c q) (p.norms w hw).1 (p.normal q hq w hw)
        (p.maskBound q hq w hw) hm
    _ ≤ _ := by
      rw [grid_partition hm' hq' hd, grid_partition hm' hq' hd
        (fun t => freqWeight X R Y T U E Z V ρ W q t * ‖sample f t‖ ^ 2),
        grid_partition hm' hq' hd (crossCost _ _ _ _ _ _), mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => fw_sheet_cut p hz hq hg _

theorem fw_cut_energy (p : FwBlock X θ R Y T D Q c W f) (b : Crowd R U E F Z)
    (hg : FwCaptured Y D U E Z V ρ Q c W keep) (hl : 0 < L) (hk : 0 ≤ K) (hs : scarce K D Q W keep)
    (hv : 1 ≤ V) (hρ : 0 < ρ) {M A : ℝ} (hdisk : diskSaving V ρ M f)
    (ha : (∑' z, ‖f z‖ ^ 2) ≤ A) :
    totalEnergy Q c W (bandKernel X D) f ≤
      blockMinor X R Y T U E F Z K L W * A + 8 * T ^ 5 * Y * (36 * V ^ 3 * ρ ^ 2 * M ^ 2) + physLoss X / L := by
  obtain ⟨m, hm, hmd, hdiv⟩ := grid_exists Q p.pos (10 * X) hρ
  have hm' : 0 < m := by omega
  have hmX := grid_mono hm (by linarith [p.size] : X ≤ 10 * X)
  have hm4 := grid_mono hm (by linarith [p.size] : 4 * X ≤ 10 * X)
  have ht := p.cutoff
  have hy := p.norm
  have hr := p.radius
  have hn := freqMinor_nonneg p.toPacket b
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp
  rw [totalEnergy, mul_sum]
  refine (sum_le_sum fun q hq => fw_cut_grid p.toPacket b.saving hg hm4 hq (hdiv q hq)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_comm (s := Q)]
  simp only [← sum_mul, residual_eq p.toPacket]
  have hr' := fw_residual_cost p hl hk hs hm
  refine (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (freq_sum (V := V) (ρ := ρ)
    p.toPacket b p.upper (point m j)) (sq_nonneg (‖sample f (point m j)‖))) hr').trans ?_
  rw [show (∑ j ∈ grid m, (freqMinor X R Y T U E F Z W +
      (if point m j ∈ diskCover V ρ then 8 * T ^ 5 * Y else 0)) * ‖sample f (point m j)‖ ^ 2) =
      freqMinor X R Y T U E F Z W * ((m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2) +
      8 * T ^ 5 * Y * ∑ j ∈ majorSites m V ρ, ‖sample f (point m j)‖ ^ 2 by
        simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum,
          sample_parseval hmX p.support, majorSites]]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (sq_nonneg _)) hn) (mul_le_mul_of_nonneg_left (sampled_major hm' hv hρ hmd hdisk) (by positivity :
    0 ≤ 8 * T ^ 5 * Y))) (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2)) (physLoss X / L))
    (sq_nonneg (m : ℝ)))).trans_eq ?_
  unfold blockMinor; ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
