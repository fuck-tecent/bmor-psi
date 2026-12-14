import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolScalar
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrimeHarmonicBlock

/-!
SPDX-License-Identifier: Apache-2.0
Mertens' first theorem in log coordinates on moving half-open prime intervals.
Original proof by Tazocin with Codex assistance. The endpoint argument adapts
ChenPrimeHarmonicBlock, Goldbach-Proofs, Apache-2.0, revision
c6a5a42cd0b842eec733443a0beacaa839792dba and Tazocin's #533 adaptation.
-/
noncomputable section
namespace WuChen.Pool
open Finset Filter ChenP3 ErdosStraus.PrimeEstimates.Mertens
open scoped Topology

def xp (N p : ℕ) : ℝ := Real.log p / Real.log N
def wp (N p : ℕ) : ℝ := xp N p / p
def avg (N : ℕ) (l u : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primeBlock N l u, wp N p * f (xp N p)

theorem xp_nonneg {N p : ℕ} (hN : 1 < (N:ℝ)) (hp : 0 < p) : 0 ≤ xp N p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (Real.log_pos hN).le

theorem wp_nonneg {N p : ℕ} (hN : 1 < (N:ℝ)) (hp : 0 < p) : 0 ≤ wp N p :=
  div_nonneg (xp_nonneg hN hp) (by positivity)

theorem le_xp {N p : ℕ} (hN : 1 < (N:ℝ)) (hp : 0 < p) {l : ℝ} :
    l ≤ xp N p ↔ (N:ℝ)^l ≤ p := by
  have hn := zero_lt_one.trans hN
  rw [xp,le_div_iff₀ (Real.log_pos hN),← Real.log_rpow hn,
    Real.log_le_log_iff (by positivity) (by positivity)]

theorem xp_lt {N p : ℕ} (hN : 1 < (N:ℝ)) (hp : 0 < p) {l : ℝ} :
    xp N p < l ↔ (p:ℝ) < (N:ℝ)^l := by
  exact lt_iff_lt_of_le_iff_le (le_xp hN hp)

theorem mem_block {N p : ℕ} (hN : 1 < (N:ℝ)) {l u : ℝ} :
    p ∈ primeBlock N l u ↔ p.Prime ∧ l ≤ xp N p ∧ xp N p < u := by
  rw [mem_primeBlock]
  constructor
  · rintro ⟨hp,h₀,h₁⟩
    exact ⟨hp,(le_xp hN hp.pos).mpr h₀,(xp_lt hN hp.pos).mpr h₁⟩
  · rintro ⟨hp,h₀,h₁⟩
    exact ⟨hp,(le_xp hN hp.pos).mp h₀,(xp_lt hN hp.pos).mp h₁⟩

private theorem log_endpoint {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ primesUpTo ⌊x⌋₊, Real.log p / p) -
       ∑ p ∈ strictPrimes x, Real.log p / p| ≤ 1 := by
  let S := primesUpTo ⌊x⌋₊
  let T := strictPrimes x
  have sub : T ⊆ S := filter_subset _ _
  have diff := eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => Real.log p / p) sub)
  have hx' : 0 < x := by linarith
  have hval : ∀ p ∈ S \ T, (p:ℝ) = x := by
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp,hle⟩ := mem_primesUpTo.mp hs
    exact le_antisymm ((Nat.le_floor_iff hx'.le).mp hle)
      (le_of_not_gt (fun hlt => ht (mem_strictPrimes.mpr ⟨hp,hlt⟩)))
  have hc : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact_mod_cast (hval i hi).trans (hval j hj).symm
  have he : (∑ p ∈ S \ T, Real.log p / p) = ∑ _p ∈ S \ T, Real.log x / x :=
    sum_congr rfl (fun p hp => by rw [hval p hp])
  rw [← diff,he,sum_const,nsmul_eq_mul]
  have hg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)).trans
    ((div_le_iff₀ hx').mpr (by linarith [Real.log_le_sub_one_of_pos hx']))

private theorem mertens_strict :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ strictPrimes x, Real.log p / p) - Real.log x| ≤ C := by
  obtain ⟨C,hC,hm⟩ := mertensFirst
  refine ⟨C+1,by linarith, fun x hx => ?_⟩
  have hs := log_endpoint hx
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans ((add_le_add hs (hm x hx)).trans_eq (add_comm _ _))

private theorem moving_mass {C : ℝ}
    (hm : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ strictPrimes x, Real.log p / p) - Real.log x| ≤ C)
    {N : ℕ} (hN : 1 < (N:ℝ)) (hL : 2 ≤ (N:ℝ)^b)
    {l u : ℝ} (hl : b ≤ l) (hlu : l ≤ u) :
    |avg N l u (fun _ => 1) - (u-l)| ≤ (C+C) / Real.log N := by
  have hn := zero_lt_one.trans hN
  have hlo := hL.trans (Real.rpow_le_rpow_of_exponent_le hN.le hl)
  have hsub := Real.rpow_le_rpow_of_exponent_le hN.le hlu
  have hs : strictPrimes ((N:ℝ)^l) ⊆ strictPrimes ((N:ℝ)^u) := by
    intro p hp
    rw [mem_strictPrimes] at hp ⊢
    exact ⟨hp.1,hp.2.trans_le hsub⟩
  have hd := eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => Real.log p / p) hs)
  have ha := abs_sub ( (∑ p ∈ strictPrimes ((N:ℝ)^u), Real.log p / p) -
      Real.log ((N:ℝ)^u)) ((∑ p ∈ strictPrimes ((N:ℝ)^l), Real.log p / p) -
      Real.log ((N:ℝ)^l))
  have hi := ha.trans (add_le_add (hm _ (hlo.trans hsub)) (hm _ hlo))
  rw [Real.log_rpow hn,Real.log_rpow hn] at hi
  have hlog := Real.log_pos hN
  have hav : avg N l u (fun _ => 1) =
      (∑ p ∈ primeBlock N l u, Real.log p / p) / Real.log N := by
    rw [avg,Finset.sum_div]
    exact sum_congr rfl fun p _ => by unfold wp xp; rw [mul_one,div_right_comm]
  rw [hav,primeBlock,hd,div_sub' hlog.ne',abs_div,abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  convert hi using 2
  ring

theorem mass_close {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ l u : ℝ, b ≤ l → l ≤ u →
      |avg N l u (fun _ => 1) - (u-l)| ≤ δ := by
  obtain ⟨C,_,hm⟩ := mertens_strict
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop b_pos).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (C+C) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ),hpow.eventually_ge_atTop 2,
    hlim.eventually_lt_const hδ] with N hN hp he l u hl hu
  exact (moving_mass hm (by exact_mod_cast hN : 1 < (N:ℝ)) hp hl hu).trans he.le

end WuChen.Pool
end
