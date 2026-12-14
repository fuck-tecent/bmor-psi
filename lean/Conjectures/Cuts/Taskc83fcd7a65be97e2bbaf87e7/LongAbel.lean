import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongDefs
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
Shifted Abel summation for the even wheel.  We use the counting identities
of wanyank in Task0ad539d62a93ecfbfe274a9d (be18a54a4), with the change
of residue of 1t1b5i7 in Taskdb224990207d55f40b279c8c (97e63d23f) and the
endpoint refinement of Taska27ac046d59fdce26986bd25, all Apache-2.0.
As in the power-of-two estimate, changing the summand at zero shifts all
the cumulative sums and leaves the logarithmic sum above the cut unchanged.
-/

noncomputable section

namespace QuadAP
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long QuadAP.Words
open PrimePowerAP.WheelCertificate
open scoped ArithmeticFunction.Moebius

namespace LongAbel

private def shifted (q r : ℕ) (O : ℝ) (n : ℕ) : ℝ :=
  (if n.Coprime wheel ∧ Nat.mod n q = r then 1 else 0) - (if n = 0 then O else 0)

private theorem shifted_count (q r : ℕ) (O t : ℝ) :
    LogAbel.count (shifted q r O) t = (Density.count q wheel r t : ℝ) - O := by
  have sets : ((Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime wheel ∧ Nat.mod n q = r)) =
      (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime wheel ∧ Nat.mod n q = r) := by
    ext n
    simp only [mem_filter, mem_Icc]
    by_cases h : n = 0
    · subst n
      simp [show wheel ≠ 1 by decide]
    · omega
  unfold LogAbel.count shifted Density.count Density.points
  rw [sum_sub_distrib, Finset.sum_boole, sets]
  simp

private theorem weighted {q r : ℕ} {ρ E E₀ O b u L : ℝ}
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b)
    (hc : ∀ t ∈ Set.Icc b u, |(Density.count q wheel r t : ℝ) - ρ * t - O| ≤ E)
    (he : |(Density.count q wheel r b : ℝ) - ρ * b - O| ≤ E₀) :
    |(∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * shifted q r O k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤
      2 * E * (L + Real.log u) - (E - E₀) * (L + Real.log b) := by
  have hu' : 0 ≤ L + Real.log u := hL.trans (add_le_add le_rfl (Real.log_le_log hb hu))
  have h := LogAbel.weighted (shifted q r O) hb hu hu' (ρ := ρ) (E := E) (fun t ht => by
    rw [shifted_count, sub_right_comm]
    exact hc t ht)
  rw [shifted_count, Real.log_div (hb.trans_le hu).ne' hb.ne'] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL]⟩

private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) :
    Density.Invertible q d := by
  let : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  change Nat.mod (d * (u : ZMod q).val) q = a.val
  rw [← (show ((d * (u : ZMod q).val : ℕ) : ZMod q).val = Nat.mod (d * (u : ZMod q).val) q
    from ZMod.val_natCast q _), Nat.cast_mul, ZMod.natCast_zmod_val, eu, ZMod.val_natCast_of_lt a.isLt]

private theorem row {q r a d x : ℕ} {ρ O E E₀ : ℝ} (hd : d ∈ divs Words.cap x)
    (hr : ∀ m : ℕ, Nat.mod (d * m) q = a ↔ Nat.mod m q = r)
    (hc : ∀ t ∈ Set.Icc (Words.cap : ℝ) ((x : ℝ) / d),
      |(Density.count q wheel r t : ℝ) - ρ * t - O| ≤ E)
    (he : |(Density.count q wheel r Words.cap : ℝ) - ρ * Words.cap - O| ≤ E₀) :
    |(∑ m ∈ mults q Words.cap x d a, Real.log (d * m : ℕ)) - ρ * mainTerm Words.cap x d| ≤
      2 * E * Real.log x - (E - E₀) * Real.log ((d : ℝ) * Words.cap) := by
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have hB : 0 < Words.cap := by decide
  have bp : (0 : ℝ) < Words.cap := by exact_mod_cast hB
  have bound : (Words.cap : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : Words.cap * d ≤ x)
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (Words.cap : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weighted bp bound (add_nonneg logd logB) hc he
  have hx : (0 : ℝ) < x := (div_pos_iff_of_pos_right dp).mp (bp.trans_le bound)
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']
    ring
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [logX, ← Real.log_mul dp.ne' bp.ne', Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm Words.cap x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := lt_trans hB (mem_Ioc.mp hm).1
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ Nat.mod m q = r <;>
    simp [shifted, hr m, hgood, hmp.ne']

private theorem log_ratio {x d : ℕ} (hp : 0 < x) (hu : x ≤ Words.top) (hd : 1 ≤ d) :
    2 * Real.log (x : ℝ) ≤ 3 * Real.log ((d : ℝ) * Words.cap) ∧
    (43 ≤ d → 7 * Real.log (x : ℝ) ≤ 8 * Real.log ((d : ℝ) * Words.cap)) := by
  have xp : (0 : ℝ) < x := by exact_mod_cast hp
  constructor
  · have h : (x : ℝ)^2 ≤ ((d : ℝ) * Words.cap)^3 := by
      exact_mod_cast (Nat.pow_le_pow_left hu 2).trans
        ((by decide : Words.top ^ 2 ≤ (1 * Words.cap)^3).trans
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hd) _))
    have h' := Real.log_le_log (pow_pos xp 2) h
    rw [Real.log_pow, Real.log_pow] at h'
    norm_num only [Nat.cast_ofNat] at h'
    exact h'
  · intro h43
    have h : (x : ℝ)^7 ≤ ((d : ℝ) * Words.cap)^8 := by
      exact_mod_cast (Nat.pow_le_pow_left hu 7).trans
        ((by decide : Words.top ^ 7 ≤ (43 * Words.cap)^8).trans
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h43) _))
    have h' := Real.log_le_log (pow_pos xp 7) h
    rw [Real.log_pow, Real.log_pow] at h'
    norm_num only [Nat.cast_ofNat] at h'
    exact h'


private def Global (q r : ℕ) : Prop :=
  ∃ O E E₀ : ℝ, 0 ≤ E₀ ∧ E₀ ≤ E ∧ 4 * E + 2 * E₀ ≤ 1500 ∧
    |(Density.count q wheel r Words.cap : ℝ) - Rank.rho q * Words.cap - O| ≤ E₀ ∧
    ∀ t : ℝ, 0 ≤ t → |(Density.count q wheel r t : ℝ) - Rank.rho q * t - O| ≤ E

private def Local (q r : ℕ) : Prop :=
  ∀ t : ℝ, (Words.cap : ℝ) ≤ t → t * cutoff q ≤ Words.top →
    |(Density.count q wheel r t : ℝ) - Density.count q wheel r Words.cap -
      Rank.rho q * (t - Words.cap)| ≤ (level q : ℝ) + 17

private def extra (q d : ℕ) : ℝ :=
  if d < cutoff q then 500 - (D q : ℝ) else 0

private theorem row_budget {q x a d r : ℕ} (hp : 0 < x) (hu : x ≤ Words.top)
    (hd : d ∈ divs Words.cap x)
    (hr : ∀ m : ℕ, Nat.mod (d * m) q = a ↔ Nat.mod m q = r)
    (hg : Global q r) (hs : Local q r) :
    |(∑ m ∈ mults q Words.cap x d a, Real.log (d * m : ℕ)) - Rank.rho q * mainTerm Words.cap x d| ≤
      ((D q : ℝ) + extra q d) * Real.log x := by
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have ratio := log_ratio hp hu hd1
  unfold extra
  by_cases small : d < cutoff q
  · rw [ite_eq_left small]
    obtain ⟨O, E, E₀, _, hE, hB, he, hc⟩ := hg
    have h0 : (0 : ℝ) ≤ Words.cap := Nat.cast_nonneg _
    have bound := row hd hr (fun t ht => hc t (h0.trans ht.1)) he
    refine bound.trans ?_
    linarith only [mul_le_mul_of_nonneg_left ratio.1 (sub_nonneg.mpr hE),
      mul_le_mul_of_nonneg_right hB hlog]
  · rw [ite_eq_right small, add_zero]
    have hcut := le_of_not_gt small
    have h43 : 43 ≤ cutoff q := by unfold cutoff; split <;> decide
    have hD : 9 * ((level q : ℝ) + 17) ≤ 8 * D q := by
      unfold D level
      split <;> norm_num
    let O := (Density.count q wheel r Words.cap : ℝ) - Rank.rho q * Words.cap
    have hc (t : ℝ) (ht : t ∈ Set.Icc (Words.cap : ℝ) ((x : ℝ) / d)) :
        |(Density.count q wheel r t : ℝ) - Rank.rho q * t - O| ≤ (level q : ℝ) + 17 := by
      have hdp : 0 < (d : ℝ) := by exact_mod_cast hd1
      have htop : t * cutoff q ≤ Words.top := calc
        _ ≤ t * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hcut)
          ((Nat.cast_nonneg Words.cap).trans ht.1)
        _ ≤ x := (le_div_iff₀ hdp).mp ht.2
        _ ≤ Words.top := by exact_mod_cast hu
      convert hs t ht.1 htop using 2
      dsimp only [O]
      ring
    have he : |(Density.count q wheel r Words.cap : ℝ) - Rank.rho q * Words.cap - O| ≤ 0 := by
      simp only [O, sub_self, abs_zero, le_refl]
    refine (row hd hr hc he).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (ratio.2 (h43.trans hcut))
      (show 0 ≤ (level q : ℝ) + 17 by positivity), mul_le_mul_of_nonneg_right hD hlog]

private theorem extra_sum (q x : ℕ) :
    ∑ d ∈ nonzeroDivs Words.cap x, extra q d ≤ (K q : ℝ) := by
  let S := (nonzeroDivs Words.cap x).filter fun d => d < cutoff q
  have hsub : S ⊆ (Ico 1 (cutoff q)).filter fun d => d.Coprime wheel := by
    intro d hd
    obtain ⟨hn, hlt⟩ := mem_filter.mp hd
    obtain ⟨hi, hc⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩, hc⟩
  have he : ∑ d ∈ nonzeroDivs Words.cap x, extra q d = (S.card : ℝ) * (500 - (D q : ℝ)) := by
    unfold extra
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [he]
  have hcard := card_le_card hsub
  by_cases h : q = 24 ∨ q = 48
  · rw [cutoff, ite_eq_left h] at hcard
    have h1 : S.card ≤ 1 := hcard.trans (by decide +kernel)
    have h1' : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [D, K, ite_eq_left h, ite_eq_left h]
    norm_num
    linarith only [h1']
  · rw [cutoff, ite_eq_right h] at hcard
    have h6 : S.card ≤ 6 := hcard.trans (by decide +kernel)
    have h6' : (S.card : ℝ) ≤ 6 := by exact_mod_cast h6
    rw [D, K, ite_eq_right h, ite_eq_right h]
    norm_num
    linarith only [h6']

private theorem modulus_dvd_wheel {q : ℕ} (hm : Even4AP.Good q) : q ∣ wheel ^ 5 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem single_bound {q x a d : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hp : 0 < x) (hu : x ≤ Words.top)
    (hg : ∀ r < q, r.Coprime q → Global q r) (hs : ∀ r < q, r.Coprime q → Local q r)
    (hd : d ∈ divs Words.cap x) :
    |(μ d : ℝ) * (∑ m ∈ mults q Words.cap x d a, Real.log (d * m : ℕ)) -
      Rank.rho q * ((μ d : ℝ) * mainTerm Words.cap x d)| ≤
        ((D q : ℝ) + extra q d) * Real.log x := by
  have hq : 0 < q := (Nat.zero_le a).trans_lt ha
  have dc := ((mem_filter.mp hd).2.pow_right 5).coprime_dvd_right (modulus_dvd_wheel hm)
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : Nat.mod (d * m) q = a ↔ Nat.mod m q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change Nat.mod (d * m) q = Nat.mod (d * r.val) q ↔ Nat.mod m q = Nat.mod r.val q at h
    simpa only [hmod, mod_of_lt r.isLt] using h
  have bound := row_budget hp hu hd congruence (hg r.val r.isLt hr) (hs r.val r.isLt hr)
  rw [mul_left_comm (Rank.rho q) (μ d : ℝ), ← mul_sub, abs_mul]
  have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans bound

end LongAbel

open LongAbel

theorem long_bound_of_shift {q a x : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hl : 99900000000 ≤ x) (hu : x ≤ 1000999999999)
    (hglobal : ∀ r < q, r.Coprime q → ∃ O E E₀ : ℝ,
      0 ≤ E₀ ∧ E₀ ≤ E ∧ 4 * E + 2 * E₀ ≤ 1500 ∧
      |(Density.count q wheel r Words.cap : ℝ) - Rank.rho q * Words.cap - O| ≤ E₀ ∧
      ∀ t : ℝ, 0 ≤ t → |(Density.count q wheel r t : ℝ) - Rank.rho q * t - O| ≤ E)
    (hshift : ∀ r < q, r.Coprime q → ∀ t : ℝ, (Words.cap : ℝ) ≤ t → t * cutoff q ≤ Words.top →
      |(Density.count q wheel r t : ℝ) - Density.count q wheel r Words.cap -
        Rank.rho q * (t - Words.cap)| ≤ (level q : ℝ) + 17) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long 1000000000 n) -
      Rank.rho q * ∑ d ∈ divs 1000000000 x, (μ d : ℝ) * mainTerm 1000000000 x d| ≤
      (((nonzeroDivs 1000000000 x).card : ℝ) * D q + K q) * Real.log x := by
  have hp : 0 < x := lt_of_lt_of_le (by decide) hl
  have hx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  rw [sum_eq q Words.cap a x (by decide), Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ divs Words.cap x, |(μ d : ℝ) *
          (∑ m ∈ mults q Words.cap x d a, Real.log (d * m : ℕ)) -
          Rank.rho q * ((μ d : ℝ) * mainTerm Words.cap x d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs Words.cap x,
          (if μ d ≠ 0 then ((D q : ℝ) + extra q d) * Real.log x else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · rw [ite_eq_left hz]
        exact single_bound hm ha hc hp hu hglobal hshift hd
    _ = (((nonzeroDivs Words.cap x).card : ℝ) * D q +
          ∑ d ∈ nonzeroDivs Words.cap x, extra q d) * Real.log x := by
      rw [← sum_filter, ← Finset.sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl (extra_sum q x)) hx

end QuadAP
end
