import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Wheel
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge

noncomputable section
namespace Even4AP.WheelExt

open Finset PrimePowerAP PrimePowerAP.LogSplit PrimePowerAP.LogShort
open PrimePowerAP.WheelCertificate PrimePowerAP.Long PrimePowerAP.Density
open PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem coprime_wheel_lt47 {b : ℕ} (hb : b.Coprime wheel) (h1 : 1 < b) (h47 : b < 47) :
    b = 43 := by
  have small : ∀ k : Fin 47, k.val.Coprime wheel → k.val = 1 ∨ k.val = 43 := by decide +kernel
  rcases small ⟨b, h47⟩ hb with h | h <;> dsimp at h <;> omega

private theorem atoms_pow_above (B : ℕ) (hB : 1 ≤ B) (k : ℕ) :
    above (atoms B ^ k) (43 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih (atoms_above B hB)

private theorem atoms_apply_lt47 {B n : ℕ} (hB : 1 ≤ B) (hn : n < 47) :
    atoms B n = if n = 43 ∧ 43 ≤ B then 1 else 0 := by
  by_cases h43 : n = 43
  · subst h43
    have hcop : (43 : ℕ).Coprime wheel := by decide
    change shortFactors (rough wheel ζ) B 43 - (1 : AF) 43 = _
    by_cases hle : 43 ≤ B <;>
      simp [shortFactors, rough, hB, hle, hcop,
        ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · by_cases hlt43 : n < 43
    · rw [atoms_above B hB n hlt43]
      simp [h43]
    · have hn_gt1 : 1 < n := by omega
      have hn_ne1 : n ≠ 1 := by omega
      have hnc : ¬n.Coprime wheel := fun hc => h43 (coprime_wheel_lt47 hc hn_gt1 hn)
      have hone : (1 : AF) n = 0 := by simp [ArithmeticFunction.one_apply, hn_ne1]
      have hsf : shortFactors (rough wheel ζ) B n = 0 := by
        simp [shortFactors, rough, hnc]
      change shortFactors (rough wheel ζ) B n - (1 : AF) n = _
      rw [hsf, hone, sub_zero, if_neg (by tauto)]

private theorem atoms_pow_support (B : ℕ) (hB : 1 ≤ B) (k : ℕ) :
    ∀ n < 43 ^ k * 47,
      (atoms B ^ (k + 1)) n = if n = 43 ^ (k + 1) ∧ 43 ≤ B then 1 else 0 := by
  induction k with
  | zero =>
    intro n hn
    simp only [zero_add, pow_zero, one_mul, pow_one] at hn ⊢
    exact atoms_apply_lt47 hB hn
  | succ k ih =>
    intro n hn
    rw [pow_succ _ (k + 1), ArithmeticFunction.mul_apply]
    by_cases htarget : n = 43 ^ (k + 2) ∧ 43 ≤ B
    · rcases htarget with ⟨rfl, h43B⟩
      rw [if_pos ⟨rfl, h43B⟩]
      have hmem : (43 ^ (k + 1), 43) ∈ (43 ^ (k + 2)).divisorsAntidiagonal := by
        rw [Nat.mem_divisorsAntidiagonal, pow_succ]
        exact ⟨rfl, pow_ne_zero (k + 2) (by decide)⟩
      rw [Finset.sum_eq_single (43 ^ (k + 1), 43)]
      · have hlt_a : 43 ^ (k + 1) < 43 ^ k * 47 := by
          rw [pow_succ]; nlinarith [pow_pos (by decide : 0 < 43) k]
        have ha := ih (43 ^ (k + 1)) hlt_a
        rw [if_pos ⟨rfl, h43B⟩] at ha
        have hb := atoms_apply_lt47 hB (by decide : 43 < 47)
        rw [if_pos ⟨rfl, h43B⟩] at hb
        rw [ha, hb, mul_one]
      · rintro ⟨a, b⟩ hab hne
        obtain ⟨hab_eq, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
        by_cases ha : a < 43 ^ (k + 1)
        · rw [atoms_pow_above B hB (k + 1) a ha, zero_mul]
        · have hb47 : b < 47 := by
            by_contra! hb_ge
            have hle : 43 ^ (k + 1) * 47 ≤ a * b := Nat.mul_le_mul (not_lt.mp ha) hb_ge
            have hlt : 43 ^ (k + 2) < 43 ^ (k + 1) * 47 := by
              rw [pow_succ]; nlinarith [pow_pos (by decide : 0 < 43) (k + 1)]
            linarith only [hle, hlt, hab_eq]
          rw [atoms_apply_lt47 hB hb47]
          by_cases hb43 : b = 43
          · subst hb43
            have : a = 43 ^ (k + 1) :=
              Nat.eq_of_mul_eq_mul_right (by decide : 0 < 43) (hab_eq.trans (pow_succ _ _))
            subst this
            exact (hne rfl).elim
          · simp [hb43]
      · intro hnot
        exact (hnot hmem).elim
    · rw [if_neg htarget]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      obtain ⟨rfl, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      by_cases ha : a < 43 ^ (k + 1)
      · rw [atoms_pow_above B hB (k + 1) a ha, zero_mul]
      · have hb47 : b < 47 := by
          by_contra! hb_ge
          have hle : 43 ^ (k + 1) * 47 ≤ a * b := Nat.mul_le_mul (not_lt.mp ha) hb_ge
          linarith only [hle, hn]
        rw [atoms_apply_lt47 hB hb47]
        by_cases hb43 : b = 43 ∧ 43 ≤ B
        · rcases hb43 with ⟨rfl, h43B⟩
          have ha_lt : a < 43 ^ k * 47 := by
            have hpow : 43 ^ (k + 1) = 43 ^ k * 43 := pow_succ 43 k
            nlinarith only [hn, hpow]
          rw [ih a ha_lt]
          have ha_ne : a ≠ 43 ^ (k + 1) := by
            intro ha_eq
            apply htarget
            exact ⟨by rw [ha_eq]; exact (pow_succ 43 (k + 1)).symm, h43B⟩
          simp [ha_ne]
        · simp [hb43]

theorem full_mass_bounds_k8 (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx : x < 43 ^ 7 * 47) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt n
    mass B q a x - Real.log x ≤ ψ ∧ ψ ≤ mass B q a x + 13 * Real.log x := by
  intro ψ
  let F := (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q)
  obtain ⟨V, hV, hs⟩ := rough_vonMangoldt_split wheel B hB
  have hx9 : x < 43 ^ (8 + 1) := lt_of_lt_of_le hx (by decide)
  have hmass_diff :
      (∑ n ∈ F, if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0) =
        mass B q a x - (1 / 8 : ℝ) * ∑ n ∈ F, Real.log (n : ℝ) * (atoms B ^ 8) n := by
    have hpt : ∀ n ∈ F,
        (if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0) =
          (short B n + long B n) - (1 / 8 : ℝ) * (Real.log (n : ℝ) * (atoms B ^ 8) n) := by
      intro n hn
      have hn' : n ≤ x := by
        have := mem_range.mp (mem_filter.mp hn).1
        omega
      have h0 := hs n (lt_of_le_of_lt hn' ht)
      have h8 := short_expansion 8 B hB V hV n (lt_of_le_of_lt hn' hx9)
      rw [Finset.sum_range_succ] at h8
      have h7 :
          (∑ k ∈ range 7, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log (n : ℝ) * (atoms B ^ (k + 1)) n) =
            short B n := rfl
      rw [h7] at h8
      change (if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0) =
        (D (shortFactors (rough wheel ζ) B) * V) n + long B n at h0
      rw [h0, h8]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.mul_sum]
    rfl
  have hterm_nn : ∀ n : ℕ, n < 43 ^ 7 * 47 →
      0 ≤ Real.log (n : ℝ) * (atoms B ^ 8) n := by
    intro n hn
    rw [atoms_pow_support B hB 7 n hn]
    split_ifs
    · simpa only [mul_one] using Real.log_natCast_nonneg n
    · simp
  have hcorr_nn : 0 ≤ (1 / 8 : ℝ) * ∑ n ∈ F, Real.log (n : ℝ) * (atoms B ^ 8) n := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro n hn
    have hn' : n ≤ x := by
      have := mem_range.mp (mem_filter.mp hn).1
      omega
    exact hterm_nn n (lt_of_le_of_lt hn' hx)
  have hcorr_ub : (1 / 8 : ℝ) * ∑ n ∈ F, Real.log (n : ℝ) * (atoms B ^ 8) n ≤ Real.log x := by
    have hsub_sum :
        ∑ n ∈ F, Real.log (n : ℝ) * (atoms B ^ 8) n ≤
          ∑ n ∈ range (x + 1), Real.log (n : ℝ) * (atoms B ^ 8) n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn _
      have hn' : n ≤ x := by have := mem_range.mp hn; omega
      exact hterm_nn n (lt_of_le_of_lt hn' hx)
    have hbox_sum :
        (1 / 8 : ℝ) * ∑ n ∈ range (x + 1), Real.log (n : ℝ) * (atoms B ^ 8) n ≤ Real.log x := by
      have hterm_eq : ∀ n ∈ range (x + 1),
          Real.log (n : ℝ) * (atoms B ^ 8) n =
            if n = 43 ^ 8 ∧ 43 ≤ B then Real.log ((43 ^ 8 : ℕ) : ℝ) else 0 := by
        intro n hn
        have hn' : n ≤ x := by have := mem_range.mp hn; omega
        rw [atoms_pow_support B hB 7 n (lt_of_le_of_lt hn' hx)]
        split_ifs with h
        · rw [h.1, mul_one]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm_eq]
      by_cases hmem : 43 ^ 8 ∈ range (x + 1) ∧ 43 ≤ B
      · have heq : (∑ n ∈ range (x + 1),
            if n = 43 ^ 8 ∧ 43 ≤ B then Real.log ((43 ^ 8 : ℕ) : ℝ) else 0) =
              Real.log ((43 ^ 8 : ℕ) : ℝ) := by
          rw [Finset.sum_eq_single (43 ^ 8)]
          · rw [if_pos ⟨rfl, hmem.2⟩]
          · intro b _ hb
            rw [if_neg (fun h => hb h.1)]
          · intro hnot
            exact (hnot hmem.1).elim
        rw [heq]
        have h43_pow : (43 ^ 8 : ℕ) ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hmem.1)
        have h43_le_x : (43 : ℝ) ≤ (x : ℝ) := by
          have : 43 ≤ 43 ^ 8 := by decide
          exact_mod_cast this.trans h43_pow
        have hlog_eq : (1 / 8 : ℝ) * Real.log ((43 ^ 8 : ℕ) : ℝ) = Real.log (43 : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          push_cast
          ring
        rw [hlog_eq]
        exact Real.log_le_log (by norm_num) h43_le_x
      · have hzero : (∑ n ∈ range (x + 1),
            if n = 43 ^ 8 ∧ 43 ≤ B then Real.log ((43 ^ 8 : ℕ) : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          have : ¬(n = 43 ^ 8 ∧ 43 ≤ B) := by
            rintro ⟨rfl, hB43⟩
            exact hmem ⟨hn, hB43⟩
          rw [if_neg this]
        rw [hzero, mul_zero]
        exact Real.log_natCast_nonneg x
    calc (1 / 8 : ℝ) * ∑ n ∈ F, Real.log (n : ℝ) * (atoms B ^ 8) n
        ≤ (1 / 8 : ℝ) * ∑ n ∈ range (x + 1), Real.log (n : ℝ) * (atoms B ^ 8) n :=
          mul_le_mul_of_nonneg_left hsub_sum (by norm_num)
      _ ≤ Real.log x := hbox_sum
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  have hsplit : ψ = (∑ n ∈ F, if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0) +
      ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [hbad, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime wheel <;> simp [h])
  have hnonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hsub : bad ⊆ (range (x + 1)).filter (fun n => ¬n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hc⟩
  have hsup := Finset.sum_le_sum_of_subset_of_nonneg (f := ArithmeticFunction.vonMangoldt) hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hfin := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [wheel_prime_factors] at hfin
  push_cast at hfin
  rw [hmass_diff] at hsplit
  exact ⟨by linarith only [hsplit, hnonneg, hcorr_ub], by linarith only [hsplit, hsup, hfin, hcorr_nn]⟩

private theorem inverse_even (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) :
    PrimePowerAP.Density.Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  change Nat.mod (d * (u : ZMod q).val) q = a.val
  have hcast : ((d * (u : ZMod q).val : ℕ) : ZMod q).val = Nat.mod (d * (u : ZMod q).val) q :=
    ZMod.val_natCast q (d * (u : ZMod q).val)
  rw [← hcast, Nat.cast_mul, ZMod.natCast_zmod_val, eu, ZMod.val_natCast_of_lt a.isLt]

private def indicatorEven (q w a m : ℕ) : ℝ :=
  if m.Coprime w ∧ Nat.mod m q = a then 1 else 0

private theorem count_indicatorEven {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    PrimePowerAP.LogAbel.count (indicatorEven q w a) t = (PrimePowerAP.Density.count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ Nat.mod n q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ Nat.mod n q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold PrimePowerAP.LogAbel.count indicatorEven PrimePowerAP.Density.count PrimePowerAP.Density.points
  rw [Finset.sum_boole, sets]

private theorem weight_even {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : PrimePowerAP.SharpLong.AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 3 * Real.log (u / b) ≤ L + Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicatorEven q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := PrimePowerAP.LogAbel.weighted (indicatorEven q w a) hb hu lu (ρ := ρ) (E := E) (fun t ht => by
    rw [count_indicatorEven hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicatorEven hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp (ep a ha hc)
  have budget : E * (L + Real.log u + Real.log (u / b)) + E₀ * (L + Real.log b) ≤ D * (L + Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE, mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL, budget],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL, budget]⟩

theorem total_pow5 {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv5 : q ∣ wheel ^ 5)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : PrimePowerAP.SharpLong.AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card : ℝ) * (D * Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D * Real.log x := mul_nonneg (by linarith only [he, hE, hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D * Real.log x) else 0) := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · obtain ⟨hI, hcW⟩ := Finset.mem_filter.mp hd
        obtain ⟨hdp, hdX⟩ := Finset.mem_Icc.mp hI
        have dp : (0 : ℝ) < d := by exact_mod_cast hdp
        have bp : (0 : ℝ) < B := by exact_mod_cast hB
        have bound : (B : ℝ) ≤ (x : ℝ) / d := by
          apply (le_div_iff₀ dp).mpr
          exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
        have dc : d.Coprime q := (hcW.pow_right 5).coprime_dvd_right hdiv5
        obtain ⟨r, hr, hmod⟩ := inverse_even q d hq dc ⟨a, ha⟩ hc
        have congruence (m : ℕ) : Nat.mod (d * m) q = a ↔ Nat.mod m q = r.val := by
          have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
            ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
          change Nat.mod (d * m) q = Nat.mod (d * r.val) q ↔ Nat.mod m q = Nat.mod r.val q at h
          have hmr : Nat.mod r.val q = r.val := Nat.mod_eq_of_lt r.isLt
          simpa only [hmod, hmr] using h
        have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
        have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
        have hrow_pre := weight_even (by decide : 1 < wheel) r.isLt hr den ep hE he hD bp bound
          (add_nonneg logd logB) (PrimePowerAP.SharpLong.ratio_small hB hdp hx power)
        have hxR : (0 : ℝ) < x := by exact_mod_cast hx
        have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
          rw [Real.log_div hxR.ne' dp.ne']; ring
        rw [logX, ← Real.log_mul dp.ne' bp.ne'] at hrow_pre
        have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
        rw [Nat.floor_natCast, floorEq] at hrow_pre
        have hrow : |(∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
          convert hrow_pre using 2
          apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
          unfold mults
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro m hm
          have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
          rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
          by_cases hgood : m.Coprime wheel ∧ Nat.mod m q = r.val <;> simp [indicatorEven, congruence m, hgood]
        rw [if_pos hz, show (μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) = (μ d : ℝ) * ((∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hrow
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

theorem sharp_bounds_k8 {R : ℕ+} {q B x a j : ℕ} {ρ E E₀ D : ℝ}
    (hq : 0 < q) (hdiv5 : q ∣ wheel ^ 5)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : PrimePowerAP.SharpLong.AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) (hprod : x < (B + 1) * (B + 1))
    (hcap : x < 43 ^ 7 * 47)
    {bin : ℕ → ℕ} (good : PrimePowerAP.BinTransfer.binGood R B bin)
    (jl : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x)
    (jh : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let center := ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs B x).card : ℝ) * (D * Real.log x)
    PrimePowerAP.ShortMass.bound R false q B bin a j + center - err - Real.log x ≤
        PrimePowerAP.FiniteBand.psi q a x ∧
      PrimePowerAP.FiniteBand.psi q a x ≤
        PrimePowerAP.ShortMass.bound R true q B bin a j + center + err + 13 * Real.log x := by
  intro center err
  have hb := PrimePowerAP.ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => Nat.mod n q = a)
  have hm := full_mass_bounds_k8 B q a x hB hx hprod hcap
  have hmu := total_pow5 hq hdiv5 ha hc den hB hx hE ep he hD power
  have hma : Nat.mod a q = a := Nat.mod_eq_of_lt ha
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [hma, Finset.sum_add_distrib]
  change mass B q a x - Real.log x ≤ PrimePowerAP.FiniteBand.psi q a x ∧
    PrimePowerAP.FiniteBand.psi q a x ≤ mass B q a x + 13 * Real.log x at hm
  rw [heq] at hm
  rw [hma] at hb
  change PrimePowerAP.ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ PrimePowerAP.ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end Even4AP.WheelExt
end
