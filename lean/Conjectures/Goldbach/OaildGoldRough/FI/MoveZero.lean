import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveZero.lean, Apache-2.0. -/

/-!
# Short sequence variance with a moving coprimality condition

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011–012,
in particular r4_short_sw and r4_short_bdh (Apache-2.0). The twist
estimate with auxiliary parameter up to H cubed absorbs the extra
factor L. Combining the two masks preserves the original energy bound.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def shortBudget (J a : ℕ) : R4Condition := fun H N A =>
  ∀ L : ℕ, 0 < L → L ≤ H →
    R4BDHAt H N 8 (2 * J + 2) (r4ZeroBudget J a) (1 / 1000000)
      (fun n => (trim L A n : ℂ))

private theorem trim_mask (L : ℕ) (A : ℕ → ℝ) :
    (fun n => (trim L A n : ℂ)) = hbMasked L (fun n => (A n : ℂ)) := by
  funext n
  simp only [trim, hbMasked, Nat.coprime_comm (m := L)]
  split <;> simp

private theorem mask_pair (r L : ℕ) (a : ℕ → ℂ) :
    hbMasked r (hbMasked L a) = hbMasked (r * L) a := by
  funext n
  simp only [hbMasked, Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all

private theorem short_mask {H N u J L : ℕ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N u 3 J a) (hL : 0 < L) (hLH : L ≤ H) :
    R4ShortAt H N u 2 J (hbMasked L a) := by
  intro q _ χ hχ hq b A X hb hb'
  rw [hb_mask_twist]
  refine ha q χ hχ hq (b * L) A X (Nat.mul_pos hb hL) ?_
  rw [Nat.cast_mul, show 3 = 2 + 1 by decide, pow_succ]
  exact mul_le_mul hb' (Nat.cast_le.mpr hLH) (by positivity) (by positivity)

private theorem short_bdh (h : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    R4Available (fun H N a => ∀ L : ℕ, 0 < L → L ≤ H →
      R4BDHAt H N K B A η (fun n => (trim L a n : ℂ))) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw.{0} h T 3 T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K : ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro d P p t j hg g hf L hL hLH
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  have hkind : ∀ i ∈ t, R4Kind (g i) := fun i _ => hf i
  have hw := short_mask (hsw (Fin d) P univ t p j hg g hkind) hL hLH
  rw [trim_mask]
  refine hw.bdh (by omega) (by omega) hK ?_ hl hk hc hk' (by simpa only [one_mul] using ht')
  intro r
  rw [mask_pair]
  exact hg.short_energy hl hkind (r * L)

theorem short_available (h : DirichletGRH) (J a : ℕ) : R4Available (shortBudget J a) :=
  short_bdh h 8 (2 * J + 2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 1000000)

end FIGold
