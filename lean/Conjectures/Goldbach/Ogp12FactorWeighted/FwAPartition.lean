import Conjectures.Goldbach.Ogp12FactorWeighted.FwALine
import Conjectures.Goldbach.Ogp12FactorWeighted.FwEndpoint

/- Adapted from Energy in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def FwEnergySaving (θ σ α β : ℝ) : Prop :=
  ∃ t : ℕ, ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ) (η : ℕ → ℂ), (∀ q, ‖η q‖ ≤ 1) →
    ∃ (ι : Type) (I : Finset ι) (Q : ι → ℤ × ℤ → Finset ℕ) (R : ι → ℤ × ℤ → ℕ → ℕ)
      (p : ι → ℕ → ℤ × ℤ → ℤ → ℂ),
      (I.card : ℝ) ≤ Real.log X ^ t ∧
      (∀ i ∈ I, ∀ w ∈ fwDirections X α β, Q i w ⊆ fwUnits X θ σ c) ∧
      (∀ w ∈ fwDirections X α β, ∀ q ∈ fwUnits X θ σ c, ∃! i, i ∈ I ∧ q ∈ Q i w) ∧
      (∀ i ∈ I, ∀ w ∈ fwDirections X α β, ∀ q ∈ Q i w, 1 ≤ R i w q ∧ R i w q ∣ q) ∧
      (∀ i ∈ I, ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β,
        Kernel X r w (p i r w)) ∧
      ∑ i ∈ I, ∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p i r w) (fwGrouped X α (Q i w) c η (R i) r w) ≤ X / Real.log X ^ j

def fwPairing (X β : ℝ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) :=
  ∑' z, fwCoefficient X β w z * f z

lemma fwPartition_sum {ι : Type} (I : Finset ι) {S : Finset ℕ} (Q : ι → Finset ℕ)
    (hs : ∀ i ∈ I, Q i ⊆ S) (hu : ∀ q ∈ S, ∃! i, i ∈ I ∧ q ∈ Q i)
    (F : ℕ → ℂ) :
    ∑ q ∈ S, F q = ∑ i ∈ I, ∑ q ∈ Q i, F q := by
  classical
  calc
    _ = ∑ q ∈ S, ∑ i ∈ I, if q ∈ Q i then F q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨i, ⟨hi, hqi⟩, hi'⟩ := hu q hq
      rw [sum_eq_single_of_mem i hi, ite_eq_left hqi]
      exact fun j hj hne => ite_eq_right fun h => hne (hi' j ⟨hj, h⟩)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have he : S.filter (fun q => q ∈ Q i) = Q i := by
        ext q
        rw [mem_filter, and_iff_right_iff_imp]
        exact fun h => hs i hi h
      rw [← sum_filter, he]

lemma fwGroup_sum {X θ σ α β : ℝ} {Q : Finset ℕ} {c : ℕ} (η : ℕ → ℂ)
    {R : ℤ × ℤ → ℕ → ℕ} {w : ℤ × ℤ} (hx : 1 ≤ X) (hw : 0 < rad w)
    (hs : Q ⊆ fwUnits X θ σ c) (hR : ∀ q ∈ Q, 1 ≤ R w q ∧ R w q ∣ q) :
    ∑ q ∈ Q, η q * fwPairing X β w (mask q c w (fwAmplitude X α w)) =
    ∑ r ∈ unitModuli X θ (fun _ => c), fwPairing X β w (fwGrouped X α Q c η R r w) := by
  have hm : ∀ q ∈ Q, R w q ∈ unitModuli X θ (fun _ => c) := by
    intro q hq
    obtain ⟨hr, hd⟩ := hR q hq
    obtain ⟨hq, hc⟩ := mem_filter.mp (hs hq)
    obtain ⟨hq, hu⟩ := mem_Icc.mp (fw_all hx hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, (Nat.le_of_dvd hq hd).trans hu⟩,
      hc.of_dvd_right hd⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun r _ => ?_
  have hs' : ∀ q ∈ Q.filter (fun q => R w q = r),
      Summable (fun z => η q * (fwCoefficient X β w z * mask q c w (fwAmplitude X α w) z)) := by
    intro q _
    apply Summable.mul_left
    refine fwLine_summable q c hw ?_
    intro z hz
    obtain ⟨hm, hn⟩ := mask_ne hz
    exact ⟨(fwAmplitude_bound hn).2.2.1, hm⟩
  unfold fwPairing fwGrouped
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs']
  refine tsum_congr fun z => ?_
  rw [mul_sum]
  exact sum_congr rfl fun q _ => mul_left_comm _ _ _

theorem fwBilinear_bound {X θ σ α β T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) (hθ : 0 ≤ θ)
    (hθ' : θ < 3 / 22) (c : ℕ) (η : ℕ → ℂ) (Q : ℤ × ℤ → Finset ℕ)
    (R : ℤ × ℤ → ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hs : ∀ w ∈ fwDirections X α β, Q w ⊆ fwUnits X θ σ c)
    (hR : ∀ w ∈ fwDirections X α β, ∀ q ∈ Q w, 1 ≤ R w q ∧ R w q ∣ q)
    (hp : ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p r w)) :
    ‖∑ w ∈ fwDirections X α β, ∑ q ∈ Q w,
      η q * fwPairing X β w (mask q c w (fwAmplitude X α w))‖ ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T) +
      T * (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p r w) (fwGrouped X α (Q w) c η R r w)) := by
  rw [sum_congr rfl (fun w hw => fwGroup_sum (α := α) (β := β) η hx
    (fwDirection_size hw).1 (hs w hw) (hR w hw)), sum_comm]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (fwWindow_count hx hθ hθ' (fun _ => c) (fwDirections X α β))
    (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
  exact fwLine_cost hx ht (mem_Icc.mp (mem_filter.mp hr).1).1 c hw
    (fwGrouped_support (hR w hw)) (hp r hr w hw)

def fwPhase (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

lemma fwPhase_bound (x : ℝ) : ‖fwPhase x‖ ≤ 1 := by
  unfold fwPhase
  split <;> simp

lemma fwPhase_mul (x : ℝ) : fwPhase x * (x : ℂ) = (|x| : ℝ) := by
  unfold fwPhase
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]

theorem fwPartition_bound {X θ σ α β T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) (hθ : 0 ≤ θ)
    (hθ' : θ < 3 / 22) (hα : 9 / 16 < α) (c : ℕ) (η : ℕ → ℂ)
    (hη : ∀ q, η q = fwPhase (fwBilinear X α β q c))
    {ι : Type} (I : Finset ι) (Q : ι → ℤ × ℤ → Finset ℕ) (R : ι → ℤ × ℤ → ℕ → ℕ)
    (p : ι → ℕ → ℤ × ℤ → ℤ → ℂ)
    (hs : ∀ i ∈ I, ∀ w ∈ fwDirections X α β, Q i w ⊆ fwUnits X θ σ c)
    (hu : ∀ w ∈ fwDirections X α β, ∀ q ∈ fwUnits X θ σ c, ∃! i, i ∈ I ∧ q ∈ Q i w)
    (hR : ∀ i ∈ I, ∀ w ∈ fwDirections X α β, ∀ q ∈ Q i w, 1 ≤ R i w q ∧ R i w q ∣ q)
    (hp : ∀ i ∈ I, ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β,
      Kernel X r w (p i r w)) :
    ∑ q ∈ fwUnits X θ σ c, |fwSecondSum X α β q c| ≤
      I.card * (192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T)) +
      T * (∑ i ∈ I, ∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p i r w) (fwGrouped X α (Q i w) c η (R i) r w)) := by
  let F := fun (w : ℤ × ℤ) (q : ℕ) =>
    η q * fwPairing X β w (mask q c w (fwAmplitude X α w))
  have he (q : ℕ) : ((|fwSecondSum X α β q c| : ℝ) : ℂ) =
      ∑ w ∈ fwDirections X α β, F w q := by
    rw [fwSecondSum_eq_bilinear hx hα, ← fwPhase_mul, ← hη q, fwBilinear_eq_lines hx hα, mul_sum]
    rfl
  calc
    _ = ‖∑ q ∈ fwUnits X θ σ c, ((|fwSecondSum X α β q c| : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun q _ => abs_nonneg _)]
    _ = ‖∑ i ∈ I, ∑ w ∈ fwDirections X α β, ∑ q ∈ Q i w, F w q‖ := by
      simp_rw [he]
      rw [sum_comm]
      congr 1
      rw [sum_comm (s := I)]
      exact sum_congr rfl fun w hw =>
        fwPartition_sum I (fun i => Q i w) (fun i hi => hs i hi w hw) (hu w hw) (F w)
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        fwBilinear_bound hx ht hθ hθ' c η (Q i) (R i) (p i) (hs i hi) (hR i hi) (hp i hi))

theorem fw_second_estimate {θ σ α β : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22)
    (hα : 9 / 16 < α) (h : FwEnergySaving θ σ α β) :
    FwTypeII θ σ α β := by
  obtain ⟨t, h⟩ := h
  intro j
  let m := t + 68 + (j + 1)
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large (192 * 2 ^ 64 + 1), h (m + (j + 1))] with X hx hl hl' he
  intro c
  let η := fun q => fwPhase (fwBilinear X α β q c)
  obtain ⟨ι, I, Q, R, p, hi, hs, hu, hR, hp, he⟩ := he c η (fun q => fwPhase_bound _)
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  have hv : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hv' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  refine (fwPartition_bound hx.le (by positivity : 0 < Real.log X ^ m) hθ hθ' hα c η
    (fun _ => rfl) I Q R p hs hu hR hp).trans ?_
  calc
    _ ≤ Real.log X ^ t * (192 * X * (2 * Real.log X) ^ 64 * (Real.log X ^ 4 / Real.log X ^ m)) +
        Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by gcongr
    _ = (192 * 2 ^ 64 + 1) * (X / Real.log X ^ (j + 1)) := by
      rw [pow_add _ m, show Real.log X ^ m = Real.log X ^ (t + 68) * Real.log X ^ (j + 1)
        from pow_add _ _ _, pow_add _ t, mul_pow]
      field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
