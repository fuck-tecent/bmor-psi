import Conjectures.Goldbach.Ogp12ErdosDistinct.LatticeSum
import Conjectures.QuadraticPrimes.FiLineAveragingCommutation

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def shift (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) := z + (k * (q : ℤ)) • turn w

def Kernel (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : Prop :=
  (Function.support p).Finite ∧ (∑' k, p k) = 1 ∧
  ∀ k, p k ≠ 0 → ((k : ℝ) * q * rad w) ^ 2 ≤ X

def average (X : ℝ) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (z : ℤ × ℤ) :=
  ∑' k, p k * mask q c w (amplitude X w) (shift q w k z)

lemma shift_invariants {q : ℕ} (hq : 1 ≤ q) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) :
    proj w (shift q w k z) = proj w z ∧ Nat.ModEq q (rad (shift q w k z)) (rad z) := by
  have hi := (Conjectures.QuadraticPrimes.FiLineAveragingCommutation q 0 w (fun _ => 0)
    (by exact_mod_cast hq) (by simp [Function.support])).1 z k 0 0 0
  refine ⟨hi.1, Int.natCast_modEq_iff.mp ?_⟩
  rw [rad_int, rad_int, sq, sq, sq, sq]
  exact hi.2.1

lemma shift_size (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) :
    (rad z : ℝ) ≤ 2 * rad (shift q w k z) + 2 * ((k : ℝ) * q) ^ 2 * rad w := by
  simp only [rad_real, shift, turn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  nlinarith only [sq_nonneg ((z.1 : ℝ) - 2 * k * q * w.2),
    sq_nonneg ((z.2 : ℝ) + 2 * k * q * w.1)]

lemma average_support {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    {p : ℤ → ℂ} (hp : Kernel X q w p) {z : ℤ × ℤ} (hz : average X q c w p z ≠ 0) :
    rad w * rad z ≤ ⌊4 * X⌋₊ ∧ rad w * rad z % q = c % q := by
  have hex : ∃ k : ℤ, p k * mask q c w (amplitude X w) (shift q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [average, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hm⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨hmod, ha⟩ := mask_ne hm
  have hn := (amplitude_bound ha).2.2.1
  have hn' : (rad w : ℝ) * rad (shift q w k z) ≤ X := by
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by linarith))
  refine ⟨Nat.le_floor ?_, ?_⟩
  · rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (shift_size q w k z) (Nat.cast_nonneg (α := ℝ) (rad w)),
      hp.2.2 k hpk, hn']
  · exact ((shift_invariants hq w k z).2.symm.mul_left (rad w)).trans hmod

lemma coefficient_pos_norm {X θ : ℝ} {w z : ℤ × ℤ} (hc : coefficient X θ w z ≠ 0) :
    0 < rad z := by
  classical
  by_contra! h
  have hn : (rad z : ℤ) = 0 := by omega
  rw [rad_int] at hn
  have h₁ : z.1 = 0 := by nlinarith [sq_nonneg z.2]
  have h₂ : z.2 = 0 := by nlinarith [sq_nonneg z.1]
  exact hc (by simp [coefficient, proj, h₁, h₂, activeAxis, Nat.not_prime_zero])

lemma average_summable {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    Summable fun z => ‖average X q c w p z‖ ^ 2 := by
  apply summable_of_ne_finset_zero (s := disc (4 * X))
  intro z hz
  have h : average X q c w p z = 0 := by
    by_contra hne
    exact hz (mem_disc.mpr ((Nat.le_mul_of_pos_left _ hw).trans (average_support hx hq c hp hne).1))
  simp [h]

lemma line_summable {X θ : ℝ} (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w) :
    Summable fun z => coefficient X θ w z * mask q c w (amplitude X w) z := by
  refine summable_of_ne_finset_zero (s := disc X) fun z hz => ?_
  exact of_not_not fun h => hz (amplitude_support hw (mask_ne (mul_ne_zero_iff.mp h).2).2)

theorem average_pairing {X θ : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    (∑' z, coefficient X θ w z * average X q c w p z) =
      ∑' z, coefficient X θ w z * mask q c w (amplitude X w) z := by
  let F := fun z => coefficient X θ w z * mask q c w (amplitude X w) z
  let K := hp.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
  have he (z : ℤ × ℤ) : coefficient X θ w z * average X q c w p z =
      ∑ k ∈ K, p k * F (shift q w k z) := by
    rw [average, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff : coefficient X θ w (shift q w k z) = coefficient X θ w z := by
      unfold coefficient; rw [(shift_invariants hq w k z).1]
    unfold F; rw [hcoeff, mul_left_comm]
  have hfin : ∀ k ∈ K, Summable fun z => p k * F (shift q w k z) := by
    intro k _
    have hs : Summable F := line_summable q c hw
    exact (hs.comp_injective (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective).mul_left (p k)
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, F z) := by
      refine sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turn w)).tsum_eq F)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

theorem average_window {X θ : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : 0 < rad w) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    (∑' z, coefficient X θ w z * mask q c w (amplitude X w) z) =
      ∑ z ∈ window (4 * X) q c w, coefficient X θ w z * average X q c w p z := by
  rw [← average_pairing hq c hw hp]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, ha⟩ := mul_ne_zero_iff.mp h
  exact hz (mem_window.mpr ⟨Nat.mul_pos hw (coefficient_pos_norm hc), average_support hx hq c hp ha⟩)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
