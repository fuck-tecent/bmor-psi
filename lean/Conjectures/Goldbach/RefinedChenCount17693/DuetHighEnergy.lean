import Conjectures.Goldbach.RefinedChenCount17693.DuetHighPhysical
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighEnergy

/-!
SPDX-License-Identifier: Apache-2.0

The single-prime side has the same energy and small-character bounds
used to prove the switched three-prime estimate. This is the direct
two-prime instance of the argument of ChenHighEnergy, which follows
nnzphy and qswsw (Goldbach-Proofs, Apache-2.0).
Upstream modules by nnzphy and qswsw
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
-/
noncomputable section
namespace DuetBox.Box
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
variable {k L : ℕ} (B : Box k L)

theorem short_energy (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) (d r : ℕ) :
    ∑ n ∈ Ioc B.minor.D (2*B.minor.D),
      ‖hbMasked r (hbMasked d (fun n => (B.minor.coeff n : ℂ))) n‖^2 ≤
      (B.minor.D:ℝ) * Real.log ((2^k:ℕ):ℝ)^527 := by
  calc
    _ ≤ ∑ _n ∈ Ioc B.minor.D (2*B.minor.D), (2:ℝ)^2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h := B.minor.bound n
      unfold hbMasked
      split_ifs <;> simp [h]
    _ = (B.minor.D:ℝ)*2^2 := by
      rw [sum_const,Nat.card_Ioc,show 2*B.minor.D-B.minor.D=B.minor.D by omega,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) hl 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide))

theorem bdh (h : DirichletGRH) (K J A : ℕ) (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, ∀ d : ℕ, 0 < d → d ≤ 2^k →
      R4BDHAt (2^k) B.minor.D K J A η (hbMasked d (fun n => (B.minor.coeff n : ℂ))) := by
  let T := r4BdhCut J A
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [physical, short_at h T T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K:ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with k hphys hsw hl hk hc hk' ht'
  intro L B d hd hd'
  have hp := hphys L B
  have hn : 0 < B.minor.D := lt_of_lt_of_le (by decide) hp.short
  have hn' : B.minor.D ≤ 2^k :=
    (Nat.le_mul_of_pos_left _ (hn.trans_le hp.order)).trans hp.upper
  exact (ChenBox.Box.bdh_mask (hsw L B) hd hd').bdh hn hn' hK (B.short_energy hl d)
    hl hk hc hk' (by rw [one_mul] at ht'; exact ht')


end DuetBox.Box
end
