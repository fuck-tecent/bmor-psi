import Conjectures.Goldbach.Anon07Local.Tail333A
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333

/- Uses the prime count truncation and Mertens input of
OurGoldbachProofs/anon-manuscript (aeb26a667, Apache-2.0), as ported in
Ogp00Joint. The estimate below also removes the primes dividing h. -/

/- The budget adapts ge5_primeMass_close_to_U in Joint2DDyadicHelpers
(OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0). Apply
Mertens before flooring the cutoff, and also at log X to absorb p ∣ h. -/
private theorem gap333 (D : ℝ) :
    ∀ᶠ u : ℝ in atTop, 2 * log u + D ≤ u ^ (1/32 : ℝ) := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)
  have hi := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ht.eventually_ge_atTop (2*D), hi, eventually_ge_atTop 1] with u h h' hu
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ u) _)] at h'
  linarith

private theorem log_cost333 {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 0 < v X)
    (hz : 1 < cut X) : log (2*(X:ℝ)) / log (cut X) ≤ 4 * (v X)^2 := by
  have hz' : (2:ℝ) ≤ cut X := by exact_mod_cast hz
  have hpos : (0:ℝ) < X := by linarith
  have hcz : 0 < log (cut X) := Real.log_pos (by linarith)
  have hf : (X:ℝ) ^ (1/(v X)^2 : ℝ) ≤ (cut X:ℝ)^2 := by
    have h : (X:ℝ) ^ (1/(v X)^2 : ℝ) < (cut X:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have he := Real.log_le_log (rpow_pos_of_pos hpos _) hf
  rw [Real.log_rpow hpos, Real.log_pow, one_div, inv_mul_eq_div] at he
  norm_num only [Nat.cast_ofNat] at he
  rw [div_le_iff₀ (by positivity : 0 < (v X)^2)] at he
  rw [div_le_iff₀ hcz, Real.log_mul (by norm_num) hpos.ne']
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx]

set_option maxHeartbeats 700000 in
private theorem input333 :
    ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) ∧ 1 < cut X ∧
      log (2*(X:ℝ)) / log (cut X) ≤ 4 * (v X)^2 ∧
      (v X)^2 ≤ (U X) ^ (1/8 : ℝ) ∧ (v X)^2 ≤ U X / 2 ∧
      |primeMass (cut X).primesLE - U X| + primeMass (primesTo (log X)) +
        1 / log 2 + primeMass (primesTo 4) ≤ (v X)^2 := by
  obtain ⟨M, B, hB, hM⟩ := proved_mertens_input.estimate
  have near : ∀ᶠ t : ℝ in atTop, |primeMass (primesTo t) - log (log t)| ≤ 1 + |M| := by
    filter_upwards [hM, Real.tendsto_log_atTop.eventually_ge_atTop B] with t ht hBt
    have he := ht.trans ((div_le_one (hB.trans_le hBt)).mpr hBt)
    have e := abs_sub_le (primeMass (primesTo t) - log (log t)) M 0
    rw [sub_zero, sub_zero] at e
    exact e.trans (add_le_add he le_rfl)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu : Tendsto U atTop atTop := Real.tendsto_log_atTop.comp hl
  let Z (X : ℕ) := Real.exp (Real.exp (U X) / (U X) ^ (1/32:ℝ))
  have hz : Tendsto Z atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_exp_div_rpow_atTop (1/32)).comp hu)
  filter_upwards [hl.eventually near, hz.eventually near, hz.eventually_ge_atTop 2,
    hu.eventually_ge_atTop 16, eventually_ge_atTop 2,
    hu.eventually (gap333 (2*(1+|M|) + 1/log 2 + primeMass (primesTo 4)))]
    with X hsmall hlarge hz2 hu16 hx hbudget
  change |primeMass (primesTo (log X)) - log (U X)| ≤ 1+|M| at hsmall
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hx1 : (1:ℝ) < X := by linarith
  have hu0 : 0 < U X := by linarith
  have hv0 : 0 < v X := rpow_pos_of_pos hu0 _
  have hs : (v X)^2 = (U X)^(1/32:ℝ) := by
    unfold v
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have he : cut X = ⌊Z X⌋₊ := by
    unfold cut Z
    rw [hs, Real.rpow_def_of_pos hx0, ← mul_div_assoc, mul_one]
    rw [show exp (U X) = log (X:ℝ) from exp_log (Real.log_pos hx1)]
  have hz1 : 1 < cut X := by
    rw [he]
    exact (Nat.le_floor (by simpa using hz2 : ((2:ℕ):ℝ) ≤ Z X) : 2 ≤ _)
  refine ⟨hx1, hz1, log_cost333 hx2 hv0 hz1, ?_, ?_, ?_⟩
  · rw [hs]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · rw [hs]
    have h1 : (U X)^(1/32:ℝ) ≤ Real.sqrt (U X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : 4 ≤ Real.sqrt (U X) := by
      rw [Real.le_sqrt (by norm_num) hu0.le]
      norm_num
      exact hu16
    nlinarith [Real.sq_sqrt hu0.le]
  · have hll : log (log (Z X)) = U X - (1/32:ℝ) * log (U X) := by
      unfold Z
      rw [Real.log_exp, Real.log_div (Real.exp_pos _).ne' (rpow_pos_of_pos hu0 _).ne',
        Real.log_exp, Real.log_rpow hu0]
    rw [hll, abs_le] at hlarge
    rw [hs, he]
    change |primeMass (primesTo (Z X)) - U X| + _ + _ + _ ≤ _
    have hlogu : 0 ≤ log (U X) := Real.log_nonneg (by linarith)
    have hsmall' := (abs_le.mp hsmall).2
    rcases le_total (U X) (primeMass (primesTo (Z X))) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hlarge.2, hlogu, hsmall', hbudget]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hlarge.1, hlogu, hsmall', hbudget]

private theorem band_split333 (X h : ℕ) :
    primeMass (cut X).primesLE =
      primeMass ((band X h).filter (5 ≤ ·)) + primeMass ((band X h).filter (fun p => ¬ 5 ≤ p)) +
        primeMass (omitted333 X h) := by
  unfold primeMass
  rw [sum_filter_add_sum_filter_not, add_comm]
  exact (sum_filter_add_sum_filter_not (cut X).primesLE (fun p => p ∣ h)
    (fun p => (p:ℝ)⁻¹)).symm

theorem tail :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ X →
    let V := ∑ p ∈ (band X h).filter (5 ≤ ·), ((p : ℝ))⁻¹
    U X / 2 ≤ V ∧ |V - U X| ≤ (U X) ^ (1/8 : ℝ) ∧
    (∑ n ∈ Icc 1 (2*X), |(val n : ℝ) - (subval X h n : ℝ)|) ≤ K * X * (v X)^2 := by
  refine ⟨12, by norm_num, ?_⟩
  filter_upwards [input333] with X hx h hh hhX
  obtain ⟨hx1,hz,hcost,hexp,hhf,hbudget⟩ := hx
  intro V
  have hpos (T : Finset ℕ) : 0 ≤ primeMass T := sum_nonneg fun _ _ => by positivity
  have hbad := omitted333_mass hh hhX hx1
  have hbad0 := hpos (omitted333 X h)
  have h4 := hpos (primesTo 4)
  have hs : primeMass (omitted333 X h) ≤ (v X)^2 := by
    linarith only [hbad, h4, hbudget, abs_nonneg (primeMass (cut X).primesLE - U X)]
  let T := (band X h).filter (fun p => ¬ 5 ≤ p)
  have ht : primeMass T ≤ primeMass (primesTo 4) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
    intro p hp
    obtain ⟨hb, h5⟩ := mem_filter.mp hp
    exact mem_primesTo.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hb).1,
      by exact_mod_cast (show p ≤ 4 by omega)⟩
  have hfull : primeMass (cut X).primesLE = V + primeMass T + primeMass (omitted333 X h) :=
    band_split333 X h
  have hgap : |V - U X| ≤ (v X)^2 := by
    have he := abs_le.mp (le_refl |primeMass (cut X).primesLE - U X|)
    rw [abs_le]
    constructor <;> linarith only [he.1, he.2, hfull, hpos T, hbad, ht, hbad0, hbudget]
  exact ⟨by linarith only [(abs_le.mp hgap).1, hhf], hgap.trans hexp, val_loss333 hh hz hcost hs⟩

end Sq333
end
