import Conjectures.Goldbach.Ogp12ErdosDistinct.Progressions
import Conjectures.Goldbach.Ogp12ErdosDistinct.Factors

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset JacobiTwoSquaresPort
open GaussianChen (gnorm gnorm_eq_int gnorm_eq_real gBall mem_gBall)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def lattice : GaussianInt ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rad (z : ℤ × ℤ) := gnorm (lattice.symm z)

def turn (w : ℤ × ℤ) := (-w.2, w.1)

def proj (w z : ℤ × ℤ) := z.1 * w.1 + z.2 * w.2

def disc (Y : ℝ) := (gBall ⌊Y⌋₊).map lattice.toEmbedding

lemma mem_disc {Y : ℝ} {z : ℤ × ℤ} : z ∈ disc Y ↔ rad z ≤ ⌊Y⌋₊ := by
  rw [disc, mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact mem_gBall.mp hv
  · exact fun h => ⟨lattice.symm z, mem_gBall.mpr h, rfl⟩

lemma rad_int (z : ℤ × ℤ) : (rad z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := gnorm_eq_int _

lemma rad_real (z : ℤ × ℤ) : (rad z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := gnorm_eq_real _

lemma rad_turn (z : ℤ × ℤ) : rad (turn z) = rad z := by
  apply Int.natCast_inj.mp; rw [rad_int, rad_int]; simp [turn, add_comm]

lemma mem_circle {z : ℤ × ℤ} {n : ℕ} : z ∈ repTwoSquaresFinset n ↔ rad z = n := by
  rw [mem_repTwoSquaresFinset, ← rad_int, Int.natCast_inj]

def pairNorm (t : (ℤ × ℤ) × (ℤ × ℤ)) := rad t.1 * rad t.2

lemma pair_bound (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) {n : ℕ} (hn : 1 ≤ n) :
    (S.filter fun t => pairNorm t = n).card ≤ 16 * n.divisors.card ^ 3 := by
  let block (d : ℕ) := repTwoSquaresFinset d ×ˢ repTwoSquaresFinset (n / d)
  have hs : (S.filter fun t => pairNorm t = n) ⊆ n.divisors.biUnion block := by
    intro t ht
    have he : rad t.1 * rad t.2 = n := (mem_filter.mp ht).2
    have hp : 0 < rad t.1 := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
    refine mem_biUnion.mpr ⟨rad t.1, Nat.mem_divisors.mpr ⟨⟨rad t.2, he.symm⟩, by omega⟩,
      mem_product.mpr ⟨mem_circle.mpr rfl, mem_circle.mpr ?_⟩⟩
    rw [← he, Nat.mul_div_cancel_left _ hp]
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, (4 * n.divisors.card) * (4 * n.divisors.card) := by
      refine sum_le_sum fun d hd => ?_
      have hcard {r : ℕ} (hr : r ∣ n) := (rep_bound (Nat.pos_of_dvd_of_pos hr hn)).trans
        (Nat.mul_le_mul_left 4 (card_le_card (Nat.divisors_subset_of_dvd (by omega : n ≠ 0) hr)))
      have hd' := Nat.dvd_of_mem_divisors hd
      rw [show block d = _ ×ˢ _ from rfl, card_product]
      exact Nat.mul_le_mul (hcard hd') (hcard (Nat.div_dvd_of_dvd hd'))
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

def window (Y : ℝ) (q c : ℕ) (w : ℤ × ℤ) := (disc Y).filter fun z =>
  1 ≤ rad w * rad z ∧ rad w * rad z ≤ ⌊Y⌋₊ ∧ rad w * rad z % q = c % q

lemma mem_window {Y : ℝ} {q c : ℕ} {w z : ℤ × ℤ} : z ∈ window Y q c w ↔
    1 ≤ rad w * rad z ∧ rad w * rad z ≤ ⌊Y⌋₊ ∧ rad w * rad z % q = c % q := by
  rw [window, mem_filter, mem_disc, and_iff_right_iff_imp]
  rintro ⟨hpos, hle, _⟩
  exact (Nat.le_of_dvd hpos (dvd_mul_left _ _)).trans hle

theorem windows_per_modulus (Y : ℝ) (q c : ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ w ∈ W, ((window Y q c w).card : ℝ) ≤
      16 * ∑ n ∈ Icc 1 ⌊Y⌋₊ with n % q = c % q, tau n ^ 3 := by
  let S := (W ×ˢ disc Y).filter fun t =>
    1 ≤ pairNorm t ∧ pairNorm t ≤ ⌊Y⌋₊ ∧ pairNorm t % q = c % q
  let T := (Icc 1 ⌊Y⌋₊).filter fun n => n % q = c % q
  have hm : ∀ t ∈ S, pairNorm t ∈ T := by
    intro t ht
    obtain ⟨_, hp, hu, he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hu⟩, he⟩
  calc
    _ = ∑ _t ∈ S, (1 : ℝ) := by
      unfold S; rw [sum_filter, sum_product]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    _ ≤ 16 * ∑ n ∈ T, tau n ^ 3 := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, mul_one, tau]
      exact_mod_cast pair_bound S (mem_Icc.mp (mem_filter.mp hn).1).1

theorem window_count {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ W, ((window (4 * X) q (c q) w).card : ℝ) ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, _⟩ := modulus_range hx hθ (by linarith)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ 4 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => windows_per_modulus (4 * X) q (c q) W)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
    (by ring)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
