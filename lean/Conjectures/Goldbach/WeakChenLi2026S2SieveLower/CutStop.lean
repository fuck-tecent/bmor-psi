import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutStopCore
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LossPrice

/-! Charge the mass of a stopped branch using only the dyadic labels.
The label convention is that of RoughSemiprimeJointTenth/RosserAllocation.lean,
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
noncomputable section
namespace Wang2.Cut

theorem stop (P : Layer) (hθ : P.Θ ≤ 0.58) :
    ∀ᶠ k : ℕ in atTop, ∀ {N : ℕ}, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η : ℝ}, 0 < η → η ≤ 1/10^10 → ∀ {F : Finset ℕ}, F ⊆ P.primes η N →
      ∀ hf : First (Sort.allow k (Sort.guard P.Θ)) (P.D false N) F,
      let p := F.min' hf.nonempty
      let t := Sort.bin k p
      let Δ := P.Θ+2/100000-(∑ q ∈ F, Sort.bin k q)-2*t
      0.01 ≤ t ∧ 0 ≤ Δ ∧ 2*Δ ≤ t - ((249745/100000-4*P.Θ)-(2*P.Θ-1+2/10000)) ∧
      (∃ ν : ℝ, 24/1000 ≤ ν ∧ ν ≤ 4175/10000 ∧
        ¬Sort.fits (t ::ₘ F.val.map (Sort.bin k)) (ν-3/100000)
          (P.Θ+2/100000-(ν-3/100000)) (2*P.Θ-1+2/10000) (249745/100000-4*P.Θ)) ∧
      lost (P.primes η N) (P.D false N) F * densityLimit P.z ≤
        rosserDensityProduct (P.primes η N) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.01*(Δ/t)+0.009)/(2*t))) := by
  obtain ⟨N₀,hprice⟩ := eventually_atTop.1 lost_price_tight
  filter_upwards [gap_approx P, eventually_ge_atTop (2*N₀), eventually_ge_atTop 1000000]
    with k hgap hk₀ hk N hN hl hu η _ hη F hsub hf p t Δ
  have hk' : 0 < k := by omega
  have hp : p ∈ F := F.min'_mem hf.nonempty
  have hn : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  let x := Real.log p / Real.log N
  let a := P.Θ - (∑ q ∈ F, Real.log q / Real.log N) - 2*x
  have ha : 0 ≤ a := true_gap hN hsub hf
  have hle : a ≤ Δ := hgap hN hl hu hsub hf.small p hp
  have hd := ha.trans hle
  obtain ⟨hd',hν⟩ := failed_guard P k hf.nonempty hf.bad
  have hsmall : 2*Δ < t - ((249745/100000-4*P.Θ)-(2*P.Θ-1+2/10000)) := hd'
  have ht : 0.01 ≤ t := by linarith only [hd,hsmall,hθ]
  refine ⟨ht,hd,hsmall.le,hν,?_⟩
  have hclose : t ≤ x + 1/1000000 := by
    have h := (abs_le.mp (Tail.bin_close_band hk' hN hl hu (by linarith [P.zhi]) (hsub hp))).2
    have h' : 1/(k:ℝ) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hk
    exact sub_le_iff_le_add'.mp (h.trans h')
  have hx : 0.01 ≤ x := by linarith only [hclose,hd,hsmall,hθ]
  have hax : a ≤ x/2 := by linarith only [hclose,hle,hsmall,hθ]
  have hden := rosserDensityProduct_nonneg (P.primes η N) (fun q hq => (band_gt hq).2)
  have hw : 0 ≤ ∏ q ∈ F, 1 / ((q:ℝ)-1) :=
    prod_nonneg (fun q hq => (phiWeight_bounds (band_gt (hsub hq)).2).1)
  have hbd := hprice N hn (η:=η) (z:=P.z) (θ:=P.Θ) hη (by linarith [P.zhi])
    (by linarith) hsub hf.nonempty hx ha hax
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_round hx ht hclose ha hle) hw) hden)

end Wang2.Cut
end
