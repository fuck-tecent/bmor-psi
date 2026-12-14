import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighPhysical

/-!
Short-sequence variance for moving boxes. The reduction to R4ShortAt.bdh
uses the masked-character argument in PortWangSieveS1BaseCountLowerPremise,
MotionEstimates and WeakChenLi2026S1SieveLower, Distribution.Progressions,
Goldbach-Proofs (Apache-2.0). The energy estimate here uses the multiplicity
of a product of two primes directly. The logarithmic budget follows the
dyadic argument of logtrusoul's Dyadic2kLitHighModulusGhClosure, Part011.
Upstream modules by nnzphy and qswsw
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
-/
noncomputable section
namespace ChenBox.Box
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
variable {k L : ℕ} (B : Box k L)

theorem short_energy (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) (d r : ℕ) :
    ∑ n ∈ Ioc B.shorter (2*B.shorter),
      ‖hbMasked r (hbMasked d (fun n => (B.aShort n : ℂ))) n‖^2 ≤
      (B.shorter:ℝ) * Real.log ((2^k:ℕ):ℝ)^527 := by
  calc
    _ ≤ ∑ _n ∈ Ioc B.shorter (2*B.shorter), (2:ℝ)^2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h := B.short_bound n
      unfold hbMasked
      split_ifs <;> simp [h]
    _ = (B.shorter:ℝ)*2^2 := by
      rw [sum_const,Nat.card_Ioc,show 2*B.shorter-B.shorter=B.shorter by omega,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) hl 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide))

theorem bdh_mask {H N u J d : ℕ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N u 3 J a) (hd : 0 < d) (hd' : d ≤ H) :
    R4ShortAt H N u 2 J (hbMasked d a) := by
  intro q _ χ hχ hq b A X hb hb'
  rw [hb_mask_twist]
  refine ha q χ hχ hq (b*d) A X (Nat.mul_pos hb hd) ?_
  rw [Nat.cast_mul, show 3 = 2+1 by decide, pow_succ]
  exact mul_le_mul hb' (Nat.cast_le.mpr hd') (by positivity) (by positivity)

theorem bdh (h : DirichletGRH) (K J A : ℕ) (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, ∀ d : ℕ, 0 < d → d ≤ 2^k →
      R4BDHAt (2^k) B.shorter K J A η (hbMasked d (fun n => (B.aShort n : ℂ))) := by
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
  have hn : 0 < B.shorter := lt_of_lt_of_le (by decide) hp.short
  have hn' : B.shorter ≤ 2^k :=
    (Nat.le_mul_of_pos_left _ (hn.trans_le hp.order)).trans hp.upper
  exact (bdh_mask (hsw L B) hd hd').bdh hn hn' hK (B.short_energy hl d)
    hl hk hc hk' (by rw [one_mul] at ht'; exact ht')


/-- Any fixed logarithmic saving survives the cost of the Rosser split. -/
theorem split_budget (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, (1+(k:ℝ))^J * (budget k (A+J+1)/2) ≤ budget k A := by
  let d := 1 + (Real.log 2)⁻¹
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (d^J)] with k h₁ h₂
  let H := radius k
  let t := Real.log H
  have hH : 0 < H := radius_pos k
  have h₀ : 1 ≤ t := h₁
  have hl := zero_lt_one.trans_le h₀
  have h₂' : d^J ≤ t := h₂
  have hn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : t = k * Real.log 2 := by simp [t,H,radius,Real.log_pow]
  have hk : 1+(k:ℝ) ≤ d*t := by
    have hu : (Real.log 2)⁻¹ * t = k := by rw [he]; field_simp
    unfold d
    rw [add_mul,one_mul,hu]
    linarith
  change (1+(k:ℝ))^J * (H/t^(A+J+1)/2) ≤ H/t^A
  calc
    _ ≤ (d*t)^J * (H/t^(A+J+1)/2) := by gcongr
    _ = (d^J/t) * (H/t^A/2) := by rw [pow_succ,pow_add,mul_pow]; field_simp
    _ ≤ H/t^A/2 := mul_le_of_le_one_left (by positivity) ((div_le_one hl).mpr h₂')
    _ ≤ _ := half_le_self (by positivity)

end ChenBox.Box
end
