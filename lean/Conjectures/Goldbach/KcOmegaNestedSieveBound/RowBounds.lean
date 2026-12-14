import Conjectures.Goldbach.KcOmegaNestedSieveBound.MassTails
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedMain

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

def coarseCoeff (r : ℕ) : ℝ := 20 * ((r : ℝ) + 1) ^ 2

def mainCoeff : ℝ := 39979 / 10000

lemma row_majorant {b : ℤ} {d : ℕ} {a c t x X Y : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hx : 0 < Real.log x) (hY : 0 ≤ Y)
    (hlog : t * Real.log x ≤ Real.log X) (hX : X ≤ Y / (d : ℝ))
    (ha : 0 ≤ a) (hac : a ≤ c * t ^ 2) :
    a * singular b * rho d * X / Real.log X ^ 2 ≤
      c * (singular b * Y / Real.log x ^ 2) * (rho d / (d : ℝ)) := by
  have hL : 0 < Real.log X := (mul_pos ht hx).trans_le hlog
  have hp := pow_le_pow_left₀ (mul_nonneg ht.le hx.le) hlog 2
  rw [mul_pow] at hp
  have hratio : a / Real.log X ^ 2 ≤ c / Real.log x ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) (sq_pos_of_pos hx)).mpr
    calc
      _ ≤ (c * t ^ 2) * Real.log x ^ 2 := mul_le_mul_of_nonneg_right hac (sq_nonneg _)
      _ = c * (t ^ 2 * Real.log x ^ 2) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hc
  have hS := (singular_pos b).le
  have hρ := rho_nonneg d
  calc
    _ ≤ a * singular b * rho d * (Y / (d : ℝ)) / Real.log X ^ 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (sq_nonneg _)
    _ = (a / Real.log X ^ 2) * (singular b * rho d * (Y / (d : ℝ))) := by ring
    _ ≤ (c / Real.log x ^ 2) * (singular b * rho d * (Y / (d : ℝ))) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

lemma coarse_row_bound (b : ℤ) (r : ℕ) {η : ℝ} (hη : 0 < η) (hb : b ≠ 0) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y : ℝ) (d : ℕ), η * x ≤ Y →
      valid b d → ArithmeticFunction.cardFactors d = r →
      ((countingFiber b 1 d Y).card : ℝ) ≤ coarseCoeff r *
        (singular b * Y / Real.log x ^ 2) * (rho d / (d : ℝ)) := by
  obtain ⟨Z, hZ⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 (by norm_num)
  let A := max 2 Z
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (max 2 (A ^ (r + 1) / η)),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * |Real.log η| + 1)] with x hx hlogx
  intro Y d hY hd hcf
  have hx' : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans hx)
  have hL := Real.log_pos hx'
  have hYp : 0 < Y := (mul_pos hη (by linarith)).trans_le hY
  have hdiam : Real.log x / 2 ≤ Real.log Y := by
    have h := Real.log_le_log (mul_pos hη (by linarith : 0 < x)) hY
    rw [Real.log_mul hη.ne' (by linarith)] at h
    linarith [neg_abs_le (Real.log η)]
  by_cases hn : (countingFiber b 1 d Y).Nonempty
  · let X := Y / (d : ℝ)
    have hXp : 0 < X := div_pos hYp (Nat.cast_pos.mpr hd.1)
    have hpow : Y ≤ X ^ (r + 1) := countingFiber_power_bound hd.1 hcf hn
    have hXin : A ≤ X := by
      by_contra! hAX
      have hlt := pow_lt_pow_left₀ hAX hXp.le (show r + 1 ≠ 0 by omega)
      have hlow : A ^ (r + 1) ≤ η * x := by
        simpa only [mul_comm η] using
          (div_le_iff₀ hη).mp ((le_max_right _ _).trans hx)
      exact (not_lt_of_ge (hlow.trans (hY.trans hpow))) hlt
    have hlog := Real.log_le_log hYp hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have ht : 0 < (2 * ((r : ℝ) + 1))⁻¹ := by positivity
    have hLbound : (2 * ((r : ℝ) + 1))⁻¹ * Real.log x ≤ Real.log X := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * ((r : ℝ) + 1))]
      linarith only [hdiam, hlog]
    have hc := hZ X ((le_max_right 2 Z).trans hXin) d b 1 hd.1 hb hd.2.1 hd.2.2 (Or.inl rfl)
    have hpair : pairCount b 1 d X ≤ 5 * singular b * rho d * X / Real.log X ^ 2 := by
      change pairCount b 1 d X ≤ (4 + (1 : ℝ)) * singular b * rho d * X / Real.log X ^ 2 at hc
      norm_num at hc
      exact hc
    refine (countingFiber_le_pairCount b 1 hd.1 Y).trans (hpair.trans ?_)
    apply row_majorant (t := (2 * ((r : ℝ) + 1))⁻¹) (by unfold coarseCoeff; positivity)
      ht hL hYp.le hLbound le_rfl (by norm_num)
    unfold coarseCoeff
    have hden : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring_nf
    <;> norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    unfold coarseCoeff
    have hSs := (singular_pos b).le
    have hρ := rho_nonneg d
    positivity

lemma short_floor_bounds {η : ℝ} (hη : 0 < η) (Z : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y : ℝ) (d : ℕ), η * x ≤ Y → 0 < d →
      (d : ℝ) ≤ (3 * x) ^ shortExponent →
      let N := ⌊Y / (d : ℝ)⌋₊
      Z ≤ N ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 50000 : ℝ) ∧
      (9999 / 10000 : ℝ) * Real.log x ≤ Real.log (N : ℝ) := by
  let A := |Real.log η| + |Real.log 2| + |Real.log 3| + |Real.log ((Z : ℝ) + 2)| + 2
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (200000 * A)] with x hx hL
  intro Y d hY hd hdshort N
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hYpos : 0 < Y := (mul_pos hη hxpos).trans_le hY
  let X := Y / (d : ℝ)
  have hXp : 0 < X := div_pos hYpos hdpos
  have hlogd := Real.log_le_log hdpos hdshort
  rw [Real.log_rpow (by linarith : 0 < 3 * x), Real.log_mul (by norm_num) hxpos.ne'] at hlogd
  have hlogY := Real.log_le_log (mul_pos hη hxpos) hY
  rw [Real.log_mul hη.ne' hxpos.ne'] at hlogY
  have hlogX : Real.log X ≥ Real.log x + Real.log η - (Real.log 3 + Real.log x) * shortExponent := by
    dsimp only [X]
    rw [Real.log_div hYpos.ne' hdpos.ne']
    linarith only [hlogY, hlogd]
  have hAη := le_abs_self (Real.log η)
  have hAη' := neg_abs_le (Real.log η)
  have hA2 := le_abs_self (Real.log 2)
  have hA3 := le_abs_self (Real.log 3)
  have hAZ := le_abs_self (Real.log ((Z : ℝ) + 2))
  have hconst : 200000 * (|Real.log η| + |Real.log 2| + |Real.log 3| +
      |Real.log ((Z : ℝ) + 2)| + 2) ≤ Real.log x := hL
  unfold shortExponent at hlogX hlogd
  have hXtwo : 2 ≤ X := by
    have hlog2 : Real.log 2 ≤ Real.log X := by
      linarith only [hlogX, hconst, hAη', hA2, hA3, abs_nonneg (Real.log ((Z : ℝ) + 2)),
        abs_nonneg (Real.log 2), abs_nonneg (Real.log 3), abs_nonneg (Real.log η)]
    exact (Real.log_le_log_iff (by norm_num) hXp).mp hlog2
  have hfloor : X / 2 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one X
    change X < (N : ℝ) + 1 at h
    linarith
  have hNp : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hfloor
  have hlogN := Real.log_le_log (by positivity : 0 < X / 2) hfloor
  rw [Real.log_div hXp.ne' (by norm_num)] at hlogN
  have hfinal : (9999 / 10000 : ℝ) * Real.log x ≤ Real.log (N : ℝ) := by
    linarith only [hlogN, hlogX, hconst, hAη', hA2, hA3,
      abs_nonneg (Real.log ((Z : ℝ) + 2)), abs_nonneg (Real.log 2),
      abs_nonneg (Real.log 3), abs_nonneg (Real.log η)]
  refine ⟨?_, ?_, hfinal⟩
  · have h := (Real.log_le_log_iff (by positivity : 0 < (Z : ℝ) + 2) hNp).mp
      (show Real.log ((Z : ℝ) + 2) ≤ Real.log (N : ℝ) by
        linarith only [hfinal, hconst, hAZ, abs_nonneg (Real.log 2),
          abs_nonneg (Real.log 3), abs_nonneg (Real.log η), abs_nonneg (Real.log ((Z : ℝ) + 2))])
    exact_mod_cast (show (Z : ℝ) ≤ (N : ℝ) by linarith)
  · apply (Real.log_le_log_iff hdpos (Real.rpow_pos_of_pos hNp _)).mp
    rw [Real.log_rpow hNp]
    linarith only [hfinal, hlogd, hconst, hA3, abs_nonneg (Real.log ((Z : ℝ) + 2)),
      abs_nonneg (Real.log 2), abs_nonneg (Real.log η), abs_nonneg (Real.log 3)]

lemma sharp_row_bound (b : ℤ) {η : ℝ} (hη : 0 < η)
    (hsharp : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
      valid b d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 50000 : ℝ) →
      pairCount b 1 d (N : ℝ) ≤
        (3997 / 1000 : ℝ) * singular b * rho d * (N : ℝ) / Real.log (N : ℝ) ^ 2) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y : ℝ) (d : ℕ), η * x ≤ Y →
      valid b d → (d : ℝ) ≤ (3 * x) ^ shortExponent →
      ((countingFiber b 1 d Y).card : ℝ) ≤
        mainCoeff * (singular b * Y / Real.log x ^ 2) * (rho d / (d : ℝ)) := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hsharp
  filter_upwards [short_floor_bounds hη Z, eventually_ge_atTop (2 : ℝ)] with x hx hx'
  intro Y d hY hd hcut
  let X := Y / (d : ℝ)
  let N := ⌊X⌋₊
  obtain ⟨hN, hdN, hLN⟩ := hx Y d hY hd.1 hcut
  have hYpos : 0 < Y := (mul_pos hη (by linarith : 0 < x)).trans_le hY
  have hX : 0 ≤ X := div_nonneg hYpos.le (Nat.cast_nonneg _)
  have hfloor : (N : ℝ) ≤ X := Nat.floor_le hX
  have heq : pairCount b 1 d X = pairCount b 1 d (N : ℝ) := by
    simp only [pairCount, Nat.floor_natCast, N]
  calc
    _ ≤ pairCount b 1 d X := countingFiber_le_pairCount b 1 hd.1 Y
    _ ≤ (3997 / 1000 : ℝ) * singular b * rho d * (N : ℝ) / Real.log (N : ℝ) ^ 2 :=
      heq ▸ hZ N hN d hd hdN
    _ ≤ _ := row_majorant (by norm_num [mainCoeff]) (by norm_num)
      (Real.log_pos (by linarith)) hYpos.le hLN hfloor (by norm_num) (by norm_num [mainCoeff])

end
end KcNestedSieve
