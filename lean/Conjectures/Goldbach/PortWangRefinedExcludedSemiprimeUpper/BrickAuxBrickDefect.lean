import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickSieve

/- BrickAuxBrickDefect -/
section

/-! A bad modulus shares a large prime with the product of the marked primes.
Use the harmonic common-divisor estimate from Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.DualZeroBase and the simultaneous
logarithm and divisor bound in SelSlow. -/

open Finset Filter BB.Second BB.Spectrum.Sel
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight Small)

namespace EXBrick.Brick

private lemma cost_le {w : Weight} (hw : Small 1 w) {Q : ℝ} {d : ℕ} (hd : 0 < d)
    (ht : (d.divisors.card : ℝ) ≤ Q) : |w d| / (d.totient : ℝ) ≤ Q^2 / (d:ℝ) := by
  have hw' := hw d
  rw [pow_one] at hw'
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (d:ℝ) ≤ (d.totient:ℝ) * d.divisors.card := by
    exact_mod_cast (fouvryTau_two d ▸ le_totient_mul_fouvryTau_two d)
  rw [div_le_div_iff₀ hφ hd']
  calc
    _ ≤ (d.divisors.card:ℝ) * ((d.totient:ℝ) * d.divisors.card) :=
      mul_le_mul hw' hc hd'.le (by positivity)
    _ = (d.divisors.card:ℝ)^2 * d.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hφ.le

private lemma large_common {r L H d : ℕ} {b : Brick r} (hb : b.Valid H)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) (hv : 0 < val q) (h : ¬(val q).Coprime d) :
    (H:ℝ)^(0.08:ℝ) ≤ ramCap 1 (val q) d := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  obtain ⟨j,hj⟩ : ∃ j, q j ∣ d := by
    by_contra! hh
    exact h (Nat.Coprime.prod_left fun j _ => (hp j).2.1.coprime_iff_not_dvd.mpr (hh j))
  have hmem : q j ∈ (val q).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem q (mem_univ j), hv.ne'⟩
  unfold ramCap
  refine le_trans ?_ (single_le_sum (f := fun l => if l ∣ 1 * d then (l:ℝ) else 0)
    (fun i _ => by split <;> positivity) hmem)
  rw [one_mul, ite_eq_left hj]
  exact (hb.ge j).trans (by exact_mod_cast (mem_Ioc.mp (hp j).1).1.le)

private lemma defect_bound {r H L : ℕ} {Q : ℝ} (hH : 0 < H)
    (hQ : Budget (H^10) Q) (hpow : Q^8 = (H:ℝ)^(0.08:ℝ))
    {b : Brick r} (hb : b.Valid H) {w : Weight} (hw : Small 1 w)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    defectSum H (val q) w * Q^8 ≤ Q^4 := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  have hv : 0 < val q := prod_pos fun j _ => (hp j).2.1.pos
  have hu : val q ≤ 2 * H :=
    le_trans (prod_le_prod fun j _ => (mem_Ioc.mp (hp j).1).2) hb.size
  have hu' : 2*H ≤ 4 * (H^10)^2 :=
    Nat.mul_le_mul (by decide) ((Nat.le_self_pow (by decide : 10 ≠ 0) H).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ.const
  have hh : (∑ d ∈ Ioc 0 H, ramCap 1 (val q) d / d) ≤ Q*Q := by
    have ht := ramCap_harm 1 H hv
    rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at ht
    have h1 : 1 + Real.log H ≤ Q := by
      have hle : H ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
      exact le_trans (add_le_add_right (Real.log_le_log
        (by exact_mod_cast hH) (by exact_mod_cast hle)) 1) hQ.log
    exact ht.trans (mul_le_mul (hQ.tau _ (hu.trans hu')) h1
      (add_nonneg zero_le_one (Real.log_natCast_nonneg H)) hpos.le)
  calc
    _ ≤ ∑ d ∈ Icc 1 H with ¬(val q).Coprime d, Q^2 * (ramCap 1 (val q) d / d) := by
      rw [defectSum,sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      have ht := cost_le hw hd₁ (hQ.tau d ((show d ≤ 2*H by omega).trans hu'))
      rw [hpow]
      exact (mul_le_mul ht (large_common hb hq hv hd') (by positivity) (by positivity)).trans_eq
        (by ring)
    _ ≤ ∑ d ∈ Ioc 0 H, Q^2 * (ramCap 1 (val q) d / d) :=
      sum_le_sum_of_subset_of_nonneg
        (fun d hd => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hd).1))
        (fun d _ _ => mul_nonneg (sq_nonneg _) (div_nonneg (ramCap_nonneg _ _ _) (by positivity)))
    _ ≤ Q^2 * (Q*Q) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

private lemma absorb {H L : ℕ} {Q : ℝ} (hL : 1 < L) (hu : L ≤ H)
    (hQ : Budget (H^10) Q) (hbig : 32 ≤ Q) {z : ℝ} (hz : z * Q^8 ≤ Q^4) :
    z ≤ 0.0001 * brPrice L := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hL'
  have hl : Real.log L ≤ Q := by
    have hle : L ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
    have ht := Real.log_le_log (zero_lt_one.trans hL') (show (L:ℝ) ≤ (2*H^10:ℕ) by
      exact_mod_cast hle)
    linarith only [ht,hQ.log]
  have hp : 0 < Q := by linarith
  have hpow : 1 ≤ 0.0001 * WangSieve.sing L * Q^3 := by
    have h1 := mul_le_mul_of_nonneg_left (WangSieve.sing_half L) (by norm_num : (0:ℝ) ≤ 0.0001)
    exact le_trans (by norm_num : (1:ℝ) ≤ 0.0001*(1/2)*32^3)
      (mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) hbig 3) (by norm_num)
        (le_trans (by norm_num) h1))
  rw [brPrice, ← mul_div_assoc, le_div_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (show 0 < Q^8 by positivity)
  calc
    _ = z * Q^8 * Real.log L := by ring
    _ ≤ Q^4 * Q := mul_le_mul hz hl hlog.le (by positivity)
    _ = 1 * Q^5 := by ring
    _ ≤ (0.0001 * WangSieve.sing L * Q^3) * Q^5 :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

theorem defect_le : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid (2^k) →
    ∀ w : Wang2.Pack.Weight, Wang2.Pack.Small 1 w → ∀ q ∈ b.points L,
    defectSum (2^k) (val q) w ≤ 0.0001 * brPrice L := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.1/10)).comp BB.Blocks.casting
  filter_upwards [BB.Blocks.dyadic.eventually (budget_eventually 0.1 (by norm_num)),
    ht.eventually_ge_atTop 32] with k hd hbig L s r _ b hb w hw q hq
  have hL : 1 < L := by have := s.big; omega
  apply absorb hL s.high hd hbig
  apply defect_bound (by positivity) hd _ hb hw hq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end EXBrick.Brick

end
