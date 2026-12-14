import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutTail
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBinCore

/-! From a rejected multiset test to a bound for the remaining level.
The logarithmic estimates use the labels of RoughSemiprimeJointTenth/RosserAllocation.lean,
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace Wang2.Cut
variable {F : Finset ℕ} {P : Layer} {k N p : ℕ} {η : ℝ}

/-- Distinct small integers contribute a bounded number of rounding errors.
The large ones draw on the logarithm of the product. -/
private theorem uniform_card (C : ℕ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ F : Finset ℕ, (∀ p ∈ F, 0 < p) →
      (∏ p ∈ F, p) ≤ 2^k → ((F.card:ℝ)+2) * (1/(k:ℝ)) ≤ 2/C := by
  filter_upwards [eventually_ge_atTop (C*(2^C+2)), eventually_gt_atTop 0] with k hk hk0
  intro F hF hp
  let T := F.filter (fun p => 2^C ≤ p)
  have ht : (2:ℕ)^(C*T.card) ≤ 2^k := by
    rw [pow_mul, ← prod_const]
    exact (prod_le_prod (fun p (h : p ∈ T) => (mem_filter.mp h).2)).trans
      ((prod_le_prod_of_subset_of_one_le (filter_subset _ F) (fun p h _ => hF p h)).trans hp)
  have hct := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
  have hsmall : (F.filter (fun p => ¬ 2^C ≤ p)).card ≤ 2^C := by
    apply le_trans _ (card_range (2^C)).le
    exact card_le_card fun p hp => mem_range.mpr (not_le.mp (mem_filter.mp hp).2)
  have hcc : F.card ≤ T.card + 2^C := by
    have hs := card_filter_add_card_filter_not (s:=F) (fun p => 2^C ≤ p)
    exact hs.symm.le.trans (Nat.add_le_add_left hsmall _)
  have hbound : (F.card+2)*C ≤ 2*k := by
    calc
      _ ≤ (T.card + 2^C + 2)*C := Nat.mul_le_mul_right C (Nat.add_le_add_right hcc _)
      _ = C*T.card + C*(2^C+2) := by ring
      _ ≤ k+k := Nat.add_le_add hct hk
      _ = 2*k := (two_mul _).symm
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hbound

theorem failed_guard (P : Layer) (k : ℕ) (hF : F.Nonempty)
    (hbad : ¬ Sort.allow k (Sort.guard P.Θ) F) :
    let t := Sort.bin k (F.min' hF)
    let Δ := P.Θ+2/100000-(∑ q ∈ F, Sort.bin k q)-2*t
    2*Δ < t - ((249745/100000-4*P.Θ)-(2*P.Θ-1+2/10000)) ∧
      ∃ ν : ℝ, 24/1000 ≤ ν ∧ ν ≤ 4175/10000 ∧
        ¬Sort.fits (t ::ₘ F.val.map (Sort.bin k)) (ν-3/100000)
          (P.Θ+2/100000-(ν-3/100000)) (2*P.Θ-1+2/10000) (249745/100000-4*P.Θ) := by
  intro t Δ
  unfold Sort.allow Sort.guard at hbad
  push Not at hbad
  obtain ⟨x,hx,hmin,hx',ν,hl,hu,hν⟩ := hbad
  have ht : t ∈ F.val.map (Sort.bin k) :=
    Multiset.mem_map.mpr ⟨_,mem_def.mp (min'_mem F hF),rfl⟩
  have he : x = t := by
    refine le_antisymm (hmin _ ht) ?_
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hx
    exact JointTenth.Sort.bin_mono k (min'_le _ _ (mem_def.mpr hq))
  rw [he] at hx' hν
  exact ⟨hx',ν,hl,hu,hν⟩

theorem true_gap (hN : 2 ≤ N) (hsub : F ⊆ P.primes η N)
    {a : Finset ℕ → Prop} (hf : First a (P.D false N) F) :
    0 ≤ P.Θ - (∑ q ∈ F, Real.log q / Real.log N) - 2*(Real.log (F.min' hf.nonempty) / Real.log N) := by
  let p := F.min' hf.nonempty
  have hm : p ∈ F := min'_mem _ _
  have hpr (q : ℕ) (hq : q ∈ F) : 0 < q := (band_info (hsub hq)).1.pos
  have he : F.filter (p ≤ ·) = F := filter_eq_self.mpr fun q hq => min'_le F q hq
  have hleg := hf.legal p hm (by rw [he]; exact hf.even)
  rw [he] at hleg
  have hpos : 0 < (∏ q ∈ F, q) * p^2 := Nat.mul_pos (prod_pos hpr) (pow_pos (hpr p hm) _)
  have hN' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hL := Real.log_pos hN'
  have hle : (((∏ q ∈ F, q) * p^2:ℕ):ℝ) ≤ (N:ℝ)^P.Θ :=
    (Nat.cast_le.mpr hleg.le).trans (Nat.floor_le (by positivity))
  have h := Real.log_le_log (by exact_mod_cast hpos) hle
  have hp := hpr p hm
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (prod_ne_zero_iff.mpr fun q hq => by exact_mod_cast (hpr q hq).ne') (by positivity),
    Real.log_prod (fun q hq => by exact_mod_cast (hpr q hq).ne'),Real.log_pow,
    Real.log_rpow (by linarith : (0 : ℝ) < N)] at h
  push_cast at h
  rw [← sum_div, ← mul_div_assoc, sub_sub, ← add_div, sub_nonneg, div_le_iff₀ hL]
  exact h


theorem gap_approx (P : Layer) :
    ∀ᶠ k : ℕ in atTop, ∀ {N : ℕ}, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η : ℝ} {F : Finset ℕ}, F ⊆ P.primes η N → (∏ q ∈ F, q) < P.D false N →
      ∀ p ∈ F,
      P.Θ - (∑ q ∈ F, Real.log q / Real.log N) - 2*(Real.log p / Real.log N) ≤
        P.Θ+2/100000-(∑ q ∈ F, Sort.bin k q)-2*Sort.bin k p := by
  filter_upwards [uniform_card 100000 (by decide), eventually_gt_atTop 0] with k hc hk
  intro N hN hl hu η F hsub hD p hp
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd : (P.D false N : ℝ) ≤ N := by
    change (⌊(N:ℝ)^P.Θ⌋₊ : ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hN' (by linarith [P.θhi] : P.Θ ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hcard := hc F (fun q hq => (band_info (hsub hq)).1.pos)
    (hD.le.trans ((Nat.cast_le.mp hd).trans hu))
  have hb (q : ℕ) (hq : q ∈ F) : Sort.bin k q - Real.log q / Real.log N ≤ 1/(k:ℝ) :=
    (abs_le.mp (Tail.bin_close_band hk hN hl hu (by linarith [P.zhi]) (hsub hq))).2
  have hs := sum_le_sum hb
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  push_cast at hcard
  linarith only [hs,hcard,hb p hp]

theorem price_round {x y a b : ℝ} (hx : 0.01 ≤ x) (hy : 0.01 ≤ y)
    (hxy : y ≤ x + 1/1000000) (ha : 0 ≤ a) (hab : a ≤ b) :
    (4.009*(a/x)+0.008)/(2*x) ≤ (4.01*(b/y)+0.009)/(2*y) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hz : y ≤ 1.0001*x := by linarith
  have h₁ : a/x ≤ 1.0001*(b/y) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hx' hy']
    have := mul_le_mul_of_nonneg_left hz ha
    nlinarith [mul_le_mul_of_nonneg_right hab hx'.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : 0 ≤ b/y := div_nonneg (ha.trans hab) hy'.le
  have h₂ : (4.009*(a/x)+0.008)*1.0001 ≤ (4.01*(b/y)+0.009) := by
    linarith only [h₁,hb]
  calc
    _ ≤ (4.009*(a/x)+0.008)*(2*(1.0001*x)) := by gcongr
    _ = ((4.009*(a/x)+0.008)*1.0001)*(2*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

end Wang2.Cut
end
