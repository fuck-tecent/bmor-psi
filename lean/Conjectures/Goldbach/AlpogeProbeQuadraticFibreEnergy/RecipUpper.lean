import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Euler

noncomputable section
open Finset Filter Real
namespace ProbeSieve

private theorem recip_sub_one {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, 1 / (p:ℝ)) ≤ ∑ p ∈ S, 1 / ((p:ℝ)-1) := by
  refine sum_le_sum fun p hp => ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem recip_from_log {S : Finset ℕ} {X : ℕ} (hX : 2 ≤ X)
    (hs : S ⊆ Nat.primesLE X) {L : ℝ} (hL : 1 ≤ L) (hlog : Real.log X ≤ L) :
    (∑ p ∈ S, 1 / (p:ℝ)) ≤ 10 * (2 + Real.log L) := by
  have hp : (2:ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have hn := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hn
  have hq : ((1 + Nat.log 2 X : ℕ):ℝ) ≤ 3*L := by
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
  refine (recip_sub_one (fun p hp => (Nat.mem_primesLE.mp (hs hp)).2)).trans
    ((FixedCluster.prime_reciprocals_le hX hs).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Real.log_le_log (by positivity) hq).trans ?_
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]

private theorem recip_small {N : ℕ} (hlog : 4 ≤ Real.log (N:ℝ))
    (hll : 4 ≤ Real.log (Real.log (N:ℝ))) {S : Finset ℕ}
    (hs : S ⊆ Nat.primesLE ⌊(Real.log (N:ℝ))^2⌋₊) :
    (∑ p ∈ S, 1 / (p:ℝ)) ≤ 10 * (2 + 2 * Real.log (Real.log (Real.log (N:ℝ)))) := by
  have hx : 2 ≤ ⌊(Real.log (N:ℝ))^2⌋₊ := Nat.le_floor (by norm_num; nlinarith)
  have hy : (0:ℝ) < ⌊(Real.log (N:ℝ))^2⌋₊ := by
    exact_mod_cast show 0 < ⌊(Real.log (N:ℝ))^2⌋₊ by omega
  have hz := Real.log_le_log hy (Nat.floor_le (sq_nonneg (Real.log (N:ℝ))))
  rw [Real.log_pow, Nat.cast_ofNat] at hz
  have h := recip_from_log hx hs (L := (Real.log (Real.log (N:ℝ)))^2)
    (by nlinarith) (by nlinarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

theorem recip_del : ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ N^100 →
    (∑ p ∈ Nat.primesLE ⌊cut N⌋₊, 1 / (p:ℝ)) ≤ (∑ p ∈ ps N D, 1 / (p:ℝ)) +
      100 * (1 + Real.log (Real.log (Real.log (N:ℝ)))) ∧
    (∑ p ∈ ps N D, 1 / (p:ℝ)) ≤ 25 * Real.log (Real.log (N:ℝ)) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 4),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 4),
    FixedCluster.prime_divisor_tail 100 (ε := 1) (by norm_num)] with N hN hlog hll ht'
  change 4 ≤ Real.log (N:ℝ) at hlog
  change 4 ≤ Real.log (Real.log (N:ℝ)) at hll
  intro D hD hDN
  let T := Nat.primesLE ⌊cut N⌋₊
  have hsub : ps N D ⊆ T := filter_subset _ _
  constructor
  · let A := T \ ps N D
    let large (p : ℕ) := (Real.log (N:ℝ))^2 < (p:ℝ)
    let S := A.filter large
    have hs (p : ℕ) (hp : p ∈ S) :
        Nat.Prime p ∧ ⌊Real.log (N:ℝ) / 100000⌋₊ < p ∧ p ∣ D := by
      obtain ⟨ha,hp'⟩ := mem_filter.mp hp
      obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
      have hpr := (Nat.mem_primesLE.mp hm).2
      refine ⟨hpr, (Nat.floor_lt' hpr.ne_zero).mpr ?_, ?_⟩
      · unfold large at hp'
        nlinarith
      · by_contra hd
        exact hn (mem_filter.mpr ⟨hm,hp',hd⟩)
    have hbig := (recip_sub_one (fun p hp => (hs p hp).1)).trans (ht' D hD.ne' hDN S hs)
    have hsmall : A.filter (fun p => ¬large p) ⊆
        Nat.primesLE ⌊(Real.log (N:ℝ))^2⌋₊ := by
      intro p hp
      obtain ⟨ha,hp'⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_lt.mp hp'),
        (Nat.mem_primesLE.mp (mem_sdiff.mp ha).1).2⟩
    have hsm := recip_small hlog hll hsmall
    have hll' := Real.log_nonneg (show 1 ≤ Real.log (Real.log (N:ℝ)) by linarith)
    rw [← sum_sdiff hsub, ← sum_filter_add_sum_filter_not A large]
    unfold S at hbig
    linarith
  · have hcut : cut N ≤ N := by
      unfold cut
      refine (Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le (by linarith)
        (show (99/100:ℝ) ≤ 1 by norm_num))).trans_eq ?_
      exact Real.exp_log (by exact_mod_cast show 0 < N by omega)
    have h := recip_from_log hN (hsub.trans (Nat.primesLE_mono (Nat.floor_le_of_le hcut)))
      (by linarith : 1 ≤ Real.log (N:ℝ)) le_rfl
    linarith

end ProbeSieve
