import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SignedWing

open Finset Filter

namespace BilateralAnchor

theorem mixed_blocks :
    ∀ᶠ N : ℕ in atTop, ∃ (L : ℕ) (_ : Fact L.Prime), 25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ S ⊆ range (N / H N + 1), (1 / 12 : ℝ) * N ≤ (S.card : ℝ) * H N ∧
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) := by
  filter_upwards [eventually_height] with N hN
  obtain ⟨hn, _, hh⟩ := hN
  obtain ⟨L, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (25 * H N) (by omega)
  let q := N / H N
  let S := Ioc (2 * q / 5) (3 * q / 5)
  have hq : 36 ≤ q := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have hq₀ : q * H N ≤ N := Nat.div_mul_le_self _ _
  have hq₁ : N < (q + 1) * H N := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self q)
  refine ⟨L, ⟨hp⟩, hl, by omega, S, ?_, ?_, ?_⟩
  · intro t ht
    change t ∈ range (q + 1)
    obtain ⟨_, h⟩ := mem_Ioc.mp ht
    exact mem_range.mpr (by omega)
  · have hc : q + 1 ≤ 12 * S.card := by unfold S; rw [Nat.card_Ioc]; omega
    have h : (N : ℝ) ≤ 12 * ((S.card : ℝ) * H N) := by
      exact_mod_cast hq₁.le.trans ((Nat.mul_le_mul_right (H N) hc).trans_eq (mul_assoc _ _ _))
    linarith only [h]
  · intro t ht
    obtain ⟨ha, hb⟩ := mem_Ioc.mp ht
    have ha' := Nat.mul_le_mul_right (H N) (show 2 * q ≤ 5 * t by omega)
    have hb' := Nat.mul_le_mul_right (H N) (show 5 * t ≤ 3 * q by omega)
    rw [mul_assoc, mul_assoc] at ha' hb'
    rw [add_mul, one_mul] at hq₁
    rw [add_mul, one_mul]
    omega

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- Keep the central prime, the step prime, and the right prime.
Only the left endpoint is still sifted. -/
theorem three_prime_sifted {C : ℝ} (hc : 0 < C) (hms : WindowMS C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1/1536 : ℝ) * N * H N ≤ boxSum N w w (roughWeight (expCut N)) w := by
  have hc' : (0:ℝ) < 1/12 := by norm_num
  filter_upwards [mixed_blocks, wing_mass hc hms hc', mixed_lower hc hms hc',
    cap_expCut, expCut_three, mixed_pass (1/1536) (by norm_num)]
    with N hblocks hm hl hcap hR hpass
  intro he
  obtain ⟨L, hprime, hL, hU, S, hs, hcard, hr⟩ := hblocks
  obtain ⟨a,ha,ha',hmass⟩ := hm he L hL hU S hs hcard hr
  let g := roughWeight (expCut N)
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have hg : ∀ x ≤ N, |g x| ≤ Real.log N := by
    intro x _
    rw [abs_of_nonneg (roughWeight_nonneg hR _)]
    unfold roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact Real.log_natCast_nonneg _
  have haX : ∀ x ≤ N, |a x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (ha x).1]
    exact (ha x).2.trans ((le_abs_self _).trans (hw x hx))
  have hmain : (1/12:ℝ) / 64 * N * H N ≤ boxSum N g a g w :=
    hl L hL hU a (fun u h => ⟨(ha u).1,(le_abs_self _).trans (haX u h)⟩)
      (fun u h hne => (ha' u h hne).2) hmass
  have hle : boxSum N w a g w ≤ boxSum N w w g w := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha u).2 (w_nonneg v))
      (roughWeight_nonneg hR _)) (w_nonneg _)
  have hstep := (abs_le.mp (hpass a g w haX hg hw).1).1
  unfold g at hmain hle hstep
  linarith only [hmain,hle,hstep]

end BilateralAnchor
