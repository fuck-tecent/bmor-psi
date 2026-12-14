import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomConv
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.PrincipalSmoothShortMeanPositivePart

noncomputable section
namespace OrdinaryPairInput
open Finset

def D (X t Y : ℝ) := ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, G X t d / d

private lemma kill {q d : ℕ} {X : ℝ} (t : ℝ) (hd : 0 < d) (hq : 0 < q)
    (hq' : Real.log (q:ℝ) ≤ Real.sqrt (Real.log X)) (h : ¬ d.Coprime q) :
    G X t d = 0 := by
  obtain ⟨p,hp,hpd,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hw : wt X p = 0 := by
    have hle : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hpq
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    simp [wt, not_lt.mpr ((Real.log_le_log hp' hle).trans hq')]
  unfold G
  split
  · exact Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩) (by simp [hw])
  · rfl

private lemma mask_conv (X t : ℝ) (q L : ℕ) (hq : 0 < q)
    (hq' : Real.log (q:ℝ) ≤ Real.sqrt (Real.log X)) :
    (∑ n ∈ Icc 1 L, (if n.Coprime q then F X t n else 0)) =
      ∑ d ∈ Icc 1 L, G X t d * ∑ k ∈ Ioc 0 (L/d), Principal.mask q k := by
  have inner (n : ℕ) (hn : n ∈ Icc 1 L) :
      (if n.Coprime q then F X t n else 0) =
      ∑ d ∈ Icc 1 L, if d ∣ n then G X t d * Principal.mask q n else 0 := by
    obtain ⟨hn',hl⟩ := mem_Icc.mp hn
    have eq : (Icc 1 L).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      rw [mem_filter, Nat.mem_divisors, mem_Icc]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn', (Nat.le_of_dvd hn' h.1).trans hl⟩,h.1⟩⟩
    rw [← sum_filter, eq, ← sum_mul, F_conv X t n hn']
    by_cases hc : n.Coprime q <;> simp [Principal.mask,hc]
  rw [sum_congr rfl inner, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun k _ => k*d) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk',hkl⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk' hd',
      (Nat.le_div_iff_mul_le hd').mp hkl⟩, dvd_mul_left _ _⟩
  · intro k _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hd' eq
  · intro n hn
    obtain ⟨hni,hdn⟩ := mem_filter.mp hn
    obtain ⟨hn',hnl⟩ := mem_Icc.mp hni
    have eq := Nat.div_mul_cancel hdn
    exact ⟨n/d, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn' hdn) hd',
      Nat.div_le_div_right hnl⟩, eq⟩
  · intro k _
    by_cases hc : d.Coprime q
    · have hiff : (k*d).Coprime q ↔ k.Coprime q := Nat.coprime_mul_iff_left.trans (and_iff_left hc)
      simp only [Principal.mask, hiff]
    · simp [kill t hd' hq hq' hc]

theorem prefix_est (X t Y : ℝ) (q : ℕ) (hy : 1 ≤ Y) (hq : 0 < q)
    (hq' : Real.log (q:ℝ) ≤ Real.sqrt (Real.log X)) :
    |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (if n.Coprime q then F X t n else 0)) -
      D X t Y * Principal.dens q * Y| ≤
      (2*(q:ℝ)+2) * (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, |G X t d|) := by
  unfold D
  rw [mask_conv X t q _ hq hq', sum_mul, sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  have hy' : 0 ≤ Y := by linarith
  have h := Principal.mask_floor hq (a := Y/d) (by positivity)
  rw [Nat.floor_div_natCast] at h
  rw [show G X t d / d * Principal.dens q * Y =
      G X t d * (Principal.dens q * (Y/d)) by ring, ← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (by linarith)) (abs_nonneg _)

end OrdinaryPairInput
