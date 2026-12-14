import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Fees

/-! Adapted from the Goldbach-Proofs contributors' accepted #3110 proof,
PortWangSieveSbbSameBandPairLowerPremise.FeePriceStop (now FeePriceSum),
and WeakChenLi2026S2SieveLower.CutStopCore, Apache-2.0.
Here the two stopping boundaries vary with the cell. -/

open Finset Filter WangSieve Dyadic2k.RI Wang2 Wang2.Cut
open scoped Classical
noncomputable section
namespace PM.Fee

open private BB.Fee.pair_rate BB.Fee.legal_gap BB.Fee.pair_min from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum

private theorem rejected_pair {c : Cell} {k : ℕ} {F : Finset ℕ} (h : ¬ Sort.allow k c.pass F) :
    ∃ p q, F = {p,q} ∧ q < p ∧ c.bad (Sort.bin k p) (Sort.bin k q) := by
  unfold Sort.allow Cell.pass at h
  push Not at h
  obtain ⟨x,y,hle,he,hb⟩ := h
  have hc := congrArg Multiset.card he
  rw [Multiset.card_map, Multiset.card_pair] at hc
  obtain ⟨p,q,hpq,hf⟩ := card_eq_two.mp (show F.card = 2 from hc)
  have ordered : ∃ p q, F = {p,q} ∧ q < p := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨q,p,hf.trans (pair_comm _ _),h⟩
    · exact ⟨p,q,hf,h⟩
  obtain ⟨r,l,rfl,hlr⟩ := ordered
  have hm (a : ℝ) : a = x ∨ a = y ↔ Sort.bin k r = a ∨ Sort.bin k l = a := by
    have hh := Multiset.mem_map (b := a) (s := ({r,l}:Finset ℕ).val) (f := Sort.bin k)
    rw [he] at hh
    simpa [← Finset.mem_def] using hh
  have hmono : Sort.bin k l ≤ Sort.bin k r := JointTenth.Sort.bin_mono k hlr.le
  have ex : Sort.bin k r = x := by
    apply le_antisymm
    · rcases (hm _).mpr (.inl rfl) with e | e <;> linarith
    · rcases (hm x).mp (.inl rfl) with e | e <;> linarith
  have ey : Sort.bin k l = y := by
    apply le_antisymm
    · rcases (hm y).mp (.inr rfl) with e | e <;> linarith
    · rcases (hm _).mpr (.inr rfl) with e | e <;> linarith
  exact ⟨r,l,rfl,hlr,by rw [ex,ey]; exact hb⟩

theorem stopped_bad {c : Cell} (hc : c.Valid) (ho : c.feeOK) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ η : ℝ, η ≤ 1/10^10 → ∀ F ∈ stops c k N η,
        Bad c (band η (9/100) N) (fun p : ℕ => Real.log p / Real.log N)
          phiWeight (BB.Fee.rawFee N η c.d) F := by
  obtain ⟨N₀, hfee⟩ := eventually_atTop.mp BB.Fee.pair_rate
  filter_upwards [eventually_ge_atTop (2*N₀), eventually_ge_atTop (10^6)]
    with k hk₀ hk N hN hl hu η hη F hF
  have hk' : 0 < k := by omega
  have hn : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  obtain ⟨hsub,hfirst⟩ := mem_filter.mp hF
  replace hsub := mem_powerset.mp hsub
  obtain ⟨p,q,rfl,hpq,hb⟩ := rejected_pair hfirst.bad
  have hp := hsub (show p ∈ ({p,q}:Finset ℕ) by simp)
  have hq := hsub (show q ∈ ({p,q}:Finset ℕ) by simp)
  have hclose (i : ℕ) (hi : i ∈ band η (9/100) N) :
      |Sort.bin k i - Real.log i / Real.log N| ≤ 1/10^6 :=
    (Tail.bin_close_band hk' hN hl hu (by norm_num) hi).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  obtain ⟨ht,hlo,hh⟩ := hb
  have hlow : c.low ≤ Real.log q / Real.log N := by
    unfold Cell.low
    linarith only [hlo, (abs_le.mp (hclose q hq)).2]
  have hΔc : c.d - Real.log p / Real.log N - 3*(Real.log q / Real.log N) ≤ c.h - c.s := by
    have hr : c.R = c.d + 0.00005 := by unfold Cell.R Cell.d; ring
    linarith only [hh,hr,(abs_le.mp (hclose p hp)).2,(abs_le.mp (hclose q hq)).2]
  have hpq' : Real.log q / Real.log N ≤ Real.log p / Real.log N :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (band_gt hq).1.pos) (by exact_mod_cast hpq.le))
      (Real.log_natCast_nonneg _)
  have hgap := BB.Fee.legal_gap (d := c.d) hN (fun _ h => (band_gt h).1) hsub hfirst
  rw [BB.Fee.pair_min hpq, sum_insert (by simpa using hpq.ne' : p ∉ ({q} : Finset ℕ)),
    sum_singleton] at hgap
  have hΔ : 0 ≤ c.d - Real.log p / Real.log N - 3*(Real.log q / Real.log N) := by
    linarith only [hgap]
  have hhigh : Real.log q / Real.log N ≤ c.high := by
    apply le_min
    · exact (price_log_le (by exact_mod_cast hN) hq).trans (by norm_num)
    · linarith only [hpq',hΔ]
  have hd : c.d ≤ 0.582 := by
    unfold Cell.d
    linarith only [hc.hhi,hc.slo,hc.sS,hc.st,hc.tT]
  unfold Cell.low at hlow
  have hy : 0.01 ≤ Real.log q / Real.log N := by linarith only [hlow,hc.shi]
  have hΔ' : c.d - Real.log p / Real.log N - 3*(Real.log q / Real.log N) ≤
      0.6*(Real.log q / Real.log N) := by linarith only [ho ht,hΔc,hlow]
  exact ⟨hsub,ht,p,q,rfl,hpq,hlow,hhigh,hpq',hΔ,hΔc,hfee N hn hη hd hsub hpq hy hΔ hΔ'⟩

end PM.Fee
end
