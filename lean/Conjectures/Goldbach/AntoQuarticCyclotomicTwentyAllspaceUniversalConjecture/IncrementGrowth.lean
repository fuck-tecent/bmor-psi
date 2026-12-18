import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StartStop
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.HitPiece

/-!
A lower bound at the actual pair of cutoffs used by the longer Selberg test.
The normalization is the one from the adaptation of @zhengjieji's seventh
cyclotomic proof, Part024 (108bb05fa). Apache License 2.0,
https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven Filter Real Finset NumberField CMGold
open scoped Classical

namespace Twenty.Cut
open Twenty.ConeSelection Twenty.WedgeGrid
noncomputable section

variable (cut : Cut)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem increment_levels :
    ∀ᶠ t : ℝ in atTop, (scaleT t)^2 ≤ cut.start t ∧ cut.start t ≤ cut.stop t ∧
      2 ≤ cut.d/32 * log (cut.stop t) ∧
      log (cut.start t) + cut.d/32 * log (cut.stop t) ≤ log (cut.stop t) := by
  have hu := cut.drop
  filter_upwards [((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop hu).eventually
      (eventually_ge_atTop 1000), scaleT_log] with t h ht
  change 1000 ≤ cut.d*t^100 at h
  have hu' := mul_le_mul_of_nonneg_right cut.drop_le_one (by positivity : 0 ≤ t^100)
  have hlo : exp ((2+cut.d/4)*t^100 - 1) ≤ (cut.stop t:ℝ) :=
    slide_floor (by linarith) (by linarith)
  have hstart : (scaleT t)^2 ≤ cut.start t := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) 2).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have hle : cut.start t ≤ cut.stop t :=
    Nat.floor_mono (exp_le_exp.mpr (by linarith : (2+cut.d/8)*t^100 ≤ (2+cut.d/4)*t^100))
  have hs₀ : 0 < (cut.start t:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos ht.1 _) hstart)
  have he₀ := (exp_pos _).trans_le hlo
  have h₁ : (2+cut.d/4)*t^100 - 1 ≤ log (cut.stop t) :=
    (le_log_iff_exp_le he₀).mpr hlo
  have h₂ : log (cut.start t) ≤ (2+cut.d/8)*t^100 :=
    (log_le_iff_le_exp hs₀).mpr (Nat.floor_le (exp_pos _).le)
  have h₃ : log (cut.stop t) ≤ (2+cut.d/4)*t^100 :=
    (log_le_iff_le_exp he₀).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ := mul_le_mul_of_nonneg_left (show t^100 ≤ log (cut.stop t) by linarith) hu.le
  have h₅ := mul_le_mul_of_nonneg_left (show log (cut.stop t) ≤ 3*t^100 by linarith) hu.le
  exact ⟨hstart,hle,by linarith only [h₄,h],by linarith only [h₁,h₂,h₅,h]⟩

private lemma small_reciprocal (D A : ℕ) :
    ∀ᶠ t : ℝ in atTop, cutoff D A t ≤ scaleT t ∧
      (primeDensity (selPrimes (cutoff D A t)))⁻¹ ≤ t^4 := by
  filter_upwards [prime_reciprocal_le,eventually_ge_atTop (1:ℝ),
    (tendsto_exp_div_pow_atTop (power D A)).eventually (eventually_ge_atTop 1)] with t hp ht h
  have h₀ := zero_lt_one.trans_le ht
  have hu : t^power D A ≤ exp t := by
    have hh := (le_div_iff₀ (by positivity : 0 < t^power D A)).mp h
    rwa [one_mul] at hh
  refine ⟨Nat.floor_mono (hu.trans (exp_le_exp.mpr (le_self_pow₀ ht (by decide)))),
    selDensity_inv_pow (selPrimes_prime _) h₀ (hp _ (selPrimes_prime _) ?_)⟩
  exact fun P hP => (Nat.cast_le.mpr (selPrimes_mem.mp hP).2).trans
    ((Nat.floor_le (by positivity : 0 ≤ t ^ power D A)).trans hu)

private lemma growth_amount {κ ρ X L d t w : ℝ} (hk : 0 < κ) (hp : 0 < ρ) (hd : 0 < d)
    (ht : 0 < t) (hX : X ≤ 10*t^100) (hL : t^100/2 ≤ L)
    (hg : d/32/8 * (ρ * (κ/2*L)) ≤ w) (hρ : ρ⁻¹ ≤ t^4)
    (hbig : 1024 ≤ (d*κ) * t^96) :
    1 ≤ w ∧ d/100000 * (κ*X*ρ) ≤ w := by
  have h : d*κ*ρ*t^100 / 1024 ≤ w := by
    linarith only [hg,mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ d*κ*ρ)]
  constructor
  · have hle : 1 ≤ t^4*ρ := (inv_le_iff_one_le_mul₀ hp).mp hρ
    have hlarge := mul_le_mul hbig hle zero_le_one (by positivity)
    rw [mul_one,mul_assoc,← mul_assoc (t^96),← pow_add,show 96+4=100 by rfl] at hlarge
    linarith only [hlarge,h]
  · linarith only [h,mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ d*κ*ρ),
      show 0 ≤ d*κ*ρ*t^100 by positivity]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem increment_growth {m D : ℕ} (p : Plan m D selWalkPower) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε δ c C} (q : FiberShell m z ε δ c C t),
      let M := cutoff D p.A t
      let A := selUpper M (cut.stop t)
      let Λ := selG A (cut.stop t) - selG A (cut.start t)
      1 ≤ Λ ∧ cut.d/100000 * primeDensity (q.selSmall M) ≤ q.density * Λ := by
  let κ := dedekindZeta_residue K
  have hk : 0 < κ := dedekindZeta_residue_pos K
  have hu := cut.drop
  filter_upwards [cut.increment_levels,small_reciprocal D p.A,
    slot_level p.A D m z p.long_int,scaleT_log,selLog_bounds,eventually_gt_atTop (0:ℝ),
    scaleT_atTop.eventually (selG_growth_log (half_pos hk) (half_lt_self hk)),
    ((tendsto_pow_atTop (by decide : 96 ≠ 0)).const_mul_atTop
      (show 0 < cut.d*κ by positivity)).eventually (eventually_ge_atTop 1024)]
    with t hlevels hsmall hslots ht hlog ht₀ hsel hlarge ε δ c C q
  let M := cutoff D p.A t
  let A := selUpper M (cut.stop t)
  let Λ := selG A (cut.stop t) - selG A (cut.start t)
  have hg := hsel _ _ hlevels.1 hlevels.2.1 (cut.d/32) hlevels.2.2.1 hlevels.2.2.2
    A (selPrimes M) (selUpper_prime _ _) (selPrimes_prime _) (selUpper_disjoint _ _)
    (fun P hP => (selPrimes_mem.mp hP).2.trans hsmall.1) (selUpper_cover M le_rfl)
  have hρ := primeDensity_pos (selPrimes_prime M)
  have hlog' : 0 < selLog t := lt_of_lt_of_le (by positivity) hlog.1
  obtain ⟨hΛ,hg'⟩ := growth_amount (X:=selLog t) hk hρ hu ht₀
    (by linarith only [hlog.2.1,show 0 ≤ t^100 by positivity]) ht.2.1 hg hsmall.2 hlarge
  refine ⟨hΛ,?_⟩
  rw [← q.selSmall_normalization hslots.1 hslots.2.1]
  change cut.d/100000 * primeDensity (q.selSmall M) ≤
    primeDensity (q.selSmall M) / (κ * selLog t * primeDensity (selPrimes M)) * Λ
  have hJ : 0 < primeDensity (q.selSmall M) := primeDensity_pos fun _ h => (q.selSmall_mem h).1
  rw [div_mul_eq_mul_div (primeDensity (q.selSmall M)),le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg' hJ.le)

end
end Twenty.Cut
