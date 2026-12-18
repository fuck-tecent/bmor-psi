import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FctCube25.PSum
import Conjectures.Goldbach.FctCube25.PEnvelope
import Conjectures.Goldbach.FctCube25.PArch

/- Apply the cyclic inequality simultaneously to all eight signed square roots.
   Small heights are handled separately by the Edwards tables. -/

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
namespace CubeTwentyFive.Price

variable {x y z : ℤ}

def M (y z : ℤ) := max (y.natAbs^3) (z.natAbs^25)

lemma M_pos (h : Core x y z) : 1 ≤ (M y z : ℝ) := by
  have t : 1 < y.natAbs := h.2.1
  have t' := Nat.one_lt_pow (by decide : (3:ℕ) ≠ 0) t
  have hle : 1 ≤ M y z := t'.le.trans (le_max_left ..)
  exact_mod_cast hle

lemma toReal (a : ℤ) : ‖(a:ℂ)‖ = (a.natAbs:ℝ) := by
  rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma map_arch (h : Core x y z) (r : Cover y z) (i : Fin 4 × Bool)
    (σ : Qbar →+* ℂ) :
    log (‖σ (r.aa i)‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ (r.bb i)‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      archCost (log (M y z)) := by
  have hi : (r.aa i)^2 = (r.a i.1)^2 := by
    unfold Cover.aa
    split <;> simp
  have h6 : (r.aa i)^6 = (r.a i.1)^6 := by
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hi]
  have C : (σ (r.aa i))^6 * (σ (r.bb i))^2 = (z:ℂ)^25 := by
    rw [← map_pow, ← map_pow, ← map_mul, h6, Cover.bb, r.scale, map_pow, map_intCast]
  have A : ((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3 = -64*(y:ℂ)^3 := by
    have e := congrArg σ (r.scaled h i.1)
    rw [← map_pow, hi]
    simpa only [Cover.bb, map_mul, map_pow, map_sub, map_intCast, map_ofNat, map_neg] using e
  have hc : ‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ ≤ (M y z:ℝ) := by
    rw [C, norm_pow, toReal]
    exact_mod_cast (show z.natAbs^25 ≤ M y z from le_max_right _ _)
  have ha : ‖((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3‖ ≤ 64*(M y z:ℝ) := by
    rw [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, toReal]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (show y.natAbs^3 ≤ M y z from le_max_left _ _)
  refine arch (M_pos h) hc ha ?_
  have ident (a b : ℂ) : (a^4 + 18*a^2*b^2 - 27*b^4)^2 =
      (a^2-b^2)*(a^2-9*b^2)^3 + 64*(a^6*b^2) := by ring
  rw [ident]
  apply (norm_add_le _ _).trans
  rw [norm_mul (64:ℂ), Complex.norm_ofNat]
  linarith only [ha,hc]

def LocalInput (y z : ℤ) : Prop :=
  ∀ (p : Nat.Primes) (a b : PadicAlgCl p.val), b ≠ 0 →
      a^6*b^2 = (z : PadicAlgCl p.val)^25 →
      (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3 → PairBound y p a b

theorem log_height (h : Core x y z) (ha : M y z ≤ 2*y.natAbs^3)
    (hl : LocalInput y z) : log (M y z) ≤ 734 * log 2 := by
  by_cases big : 110 ≤ log (M y z)
  · obtain ⟨r⟩ := cover_exists h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope h w
    have inside (i : Fin 4 × Bool) : r.aa i / r.bb i ∈ R := by
      apply mem i.1
      unfold Cover.aa Cover.bb
      split <;> simp [neg_div]
    have cap : 9 + primeSum fee ≤ archCost (log (M y z)) := by
      rw [sum_fee.eq]
      exact archCap big
    have hi := global_of_spectral @Spectral.inequality localBridge
      Shape.hex w R r.aa r.bb 4 (archCost (log (M y z))) (gain y) fee hw
      stable avoid inside (by norm_num) (sum_gain y).fin sum_fee.fin
      (map_arch h r) (r.atFinite h hl) cap
    rw [(sum_gain y).eq] at hi
    have hy : 1 < y.natAbs := h.2.1
    have hy' : 0 < (y.natAbs:ℝ) := by exact_mod_cast (show 0 < y.natAbs by omega)
    have l := log_le_log (lt_of_lt_of_le zero_lt_one (M_pos h))
      (show (M y z : ℝ) ≤ 2*(y.natAbs:ℝ)^3 by exact_mod_cast ha)
    rw [log_mul (by norm_num) (by positivity), log_pow] at l
    rw [Nat.cast_ofNat] at l
    apply closeCost card
    exact le_trans (by linarith only [l]) hi
  · linarith only [big, log_two_gt_d9]

theorem large_y (h : Core x y z) (ha : M y z ≤ 2*y.natAbs^3)
    (hl : LocalInput y z) : M y z ≤ 2^734 := by
  have hlog := log_height h ha hl
  have ht : log (M y z) ≤ log ((2:ℝ)^734) := by
    rw [log_pow]
    norm_num
    exact hlog
  have hle := (log_le_log_iff (lt_of_lt_of_le zero_lt_one (M_pos h))
    (by positivity : (0:ℝ) < 2^734)).mp ht
  exact_mod_cast hle

end CubeTwentyFive.Price
