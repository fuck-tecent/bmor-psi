import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedErrors
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedPP.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus Finset Filter

private theorem artin_pp_total {J H P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hs : R4Scale H (r4X H N) Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    artinPPcost H M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [artinPPcost,HBFixedSieve.r5Sum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime 30) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime 30) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem artin_pp_bound : FixedBound artinPPcost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r5_energy_ranges,ht.eventually r4_zero_scales,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₂ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro M N B A hp Q D R hs _ ell hℓ
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  obtain ⟨hu,hrH⟩ := h₂ N Q D R (by have := hp.short; omega) hp.exponent hs
  refine (artin_pp_total hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

end HBFixedSieve
