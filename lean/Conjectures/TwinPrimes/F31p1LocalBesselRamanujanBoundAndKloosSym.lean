import Mathlib

namespace BesP
open Finset
noncomputable section

private def L : ℕ → ℂ → ℂ := fun Δ z =>
    if Δ = 2 then (1 / 4 : ℂ)
    else if Δ = 3 then -(1 / 2 : ℂ) * (z + z⁻¹)
    else
      (Finset.range (Δ - 3)).sum (fun j => z ^ (Δ - 4 - j) * (z⁻¹) ^ j) -
        (1 / 2 : ℂ) * (z ^ (Δ - 2) + (z⁻¹) ^ (Δ - 2))

private lemma kloos : (∀ (R : Type) [CommRing R] [Fintype Rˣ] (psi : R → ℂ) (a b : R) (v : Rˣ),
  (∀ x : R, star (psi x) = psi (-x)) →
  let K : R → R → ℂ := fun x y =>
    (Finset.univ : Finset Rˣ).sum (fun u => psi (x * (u : R) + y * ((u⁻¹ : Rˣ) : R)));
  K a b = K b a ∧
  K a (-b) = K (-a) b ∧
  K (-a) (-b) = K a b ∧
  star (K a b) = K a b ∧
  K (a * (v : R)) (b * ((v⁻¹ : Rˣ) : R)) = K a b) := by
  intro R _ _ psi a b v hs K
  have hn (x y : R) : K (-x) (-y) = K x y := by
    unfold K
    refine Fintype.sum_equiv (Equiv.neg Rˣ) _ _ ?_
    intro u
    change psi (-x * (u:R) + -y * ((u⁻¹ : Rˣ):R)) =
      psi (x * (-(u:R)) + y * (-((u⁻¹ : Rˣ):R)))
    simp only [neg_mul, mul_neg]
  refine ⟨?_, ?_, hn a b, ?_, ?_⟩
  · unfold K
    refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ ?_
    intro u
    rw [Equiv.inv_apply, inv_inv, add_comm]
  · simpa only [neg_neg] using hn (-a) b
  · refine Eq.trans ?_ (hn a b)
    unfold K
    rw [star_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [hs, neg_mul, neg_mul, neg_add]
  · unfold K
    refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ ?_
    intro u
    change psi (a * (v:R) * (u:R) + b * ((v⁻¹ : Rˣ):R) * ((u⁻¹ : Rˣ):R)) =
      psi (a * ((v*u:Rˣ):R) + b * (((v*u)⁻¹ : Rˣ):R))
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    congr 1
    ring

private lemma syComm (n : ℕ) (x y : ℂ) :
    (∑ j ∈ range n, x ^ (n-1-j) * y ^ j) = ∑ j ∈ range n, y ^ (n-1-j) * x ^ j := by
  calc
    _ = ∑ j ∈ range n, y ^ j * x ^ (n-1-j) := sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ j ∈ range n, x ^ j * y ^ (n-1-j) := geom_sum₂_comm y x n
    _ = _ := sum_congr rfl fun _ _ => mul_comm _ _

private lemma sym : ∀ (Δ : ℕ) (z : ℂ), 2 ≤ Δ → z ≠ 0 → L Δ z⁻¹ = L Δ z := by
  intro Δ z _ _
  by_cases h₂ : Δ = 2
  · simp [L, h₂]
  by_cases h₃ : Δ = 3
  · simp [L, h₃, add_comm]
  simp only [L, ite_eq_right h₂, ite_eq_right h₃, inv_inv]
  have hs := syComm (Δ-3) z⁻¹ z
  rw [show Δ-3-1 = Δ-4 by omega] at hs
  rw [hs, add_comm ((z⁻¹)^(Δ-2))]

private lemma syEnd (x y a b : ℂ) (h : x*y = 1) :
    a-b-(x-y)*((1/2:ℂ)*(a*x+b*y)) =
      -(1/2:ℂ)*(x^2-3)*a + (1/2:ℂ)*(y^2-3)*b := by
  linear_combination ((a-b)/2) * h

private lemma tele : ∀ (k : ℕ) (z : ℂ), z ≠ 0 →
    (z - z⁻¹) * L (k + 4) z =
      -(1 / 2 : ℂ) * (z ^ 2 - 3) * z ^ (k + 1) +
        (1 / 2 : ℂ) * ((z⁻¹) ^ 2 - 3) * (z⁻¹) ^ (k + 1) := by
  intro k z hz
  have hg : (z-z⁻¹)*(∑ j ∈ range (k+1), z^(k-j)*(z⁻¹)^j) =
      z^(k+1)-(z⁻¹)^(k+1) := by
    have h := (Commute.all z⁻¹ z).mul_neg_geom_sum₂ (k+1)
    rw [Nat.add_sub_cancel] at h
    refine Eq.trans ?_ h
    exact congrArg ((z-z⁻¹)*·) (sum_congr rfl fun _ _ => mul_comm _ _)
  rw [L, ite_eq_right (show k+4 ≠ 2 by omega), ite_eq_right (show k+4 ≠ 3 by omega),
    show k+4-3 = k+1 by omega, show k+4-4 = k by omega,
    show k+4-2 = k+1+1 by omega, mul_sub, hg, pow_succ z (k+1), pow_succ (z⁻¹) (k+1)]
  exact syEnd _ _ _ _ (mul_inv_cancel₀ hz)

private lemma bounds : ∀ (Δ : ℕ) (z : ℂ), 2 ≤ Δ → ‖z‖ = 1 →
    ‖L Δ z‖ ≤ (Δ : ℝ) - 1 ∧
    ∀ (eps_twist b_ram : ℂ),
      ‖eps_twist‖ = 1 →
      (3 ≤ Δ → b_ram = 0) →
      (Δ = 2 → ‖b_ram‖ ≤ 3 / 2) →
      ‖L Δ z + (eps_twist / 2) * b_ram‖ ≤ (Δ : ℝ) := by
  intro Δ z hd hz
  have hi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have half (j : ℕ) : ‖(1/2 : ℂ) * (z^j + (z⁻¹)^j)‖ ≤ 1 := by
    have he := norm_add_le (z^j) ((z⁻¹)^j)
    rw [norm_pow, norm_pow, hz, hi, one_pow] at he
    rw [norm_mul, norm_div, norm_one, Complex.norm_two]
    linarith only [he]
  have main : ‖L Δ z‖ ≤ (Δ:ℝ)-1 := by
    unfold L
    by_cases he : Δ = 2
    · rw [ite_eq_left he, he, norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    rw [ite_eq_right he]
    by_cases ht : Δ = 3
    · rw [ite_eq_left ht, ht, neg_mul, norm_neg]
      have hb := half 1
      rw [pow_one, pow_one] at hb
      exact hb.trans (by norm_num)
    rw [ite_eq_right ht]
    have h3 : 3 ≤ Δ := by omega
    have hsum : ‖∑ j ∈ Finset.range (Δ-3), z^(Δ-4-j)*(z⁻¹)^j‖ ≤ ((Δ-3:ℕ):ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_pow, hz, hi, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, le_refl]
    refine (norm_sub_le _ _).trans ((add_le_add hsum (half (Δ-2))).trans ?_)
    rw [Nat.cast_sub h3, Nat.cast_ofNat]
    linarith
  refine ⟨main, ?_⟩
  intro e b he h3 h2
  have hb : ‖b‖ ≤ 3/2 := by
    by_cases ht : Δ = 2
    · exact h2 ht
    rw [h3 (by omega), norm_zero]
    norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_div, he, Complex.norm_two]
  linarith only [main, hb]

private lemma spec (z : ℂ) (hz : z ^ 2 = 3) :
    L 3 z = -(2 / 3 : ℂ) * z ∧
    ∀ k : ℕ, L (k + 4) z = -(2 / 3 : ℂ) * (z⁻¹) ^ k := by
  have nz : z ≠ 0 := by
    intro he
    rw [he] at hz
    norm_num at hz
  have hi : z⁻¹ = z / 3 := by
    rw [← hz]
    field_simp
  have hd : z - z⁻¹ = 2*z⁻¹ := by rw [hi]; ring
  have hd0 : z - z⁻¹ ≠ 0 := by rw [hd]; exact mul_ne_zero (by norm_num) (inv_ne_zero nz)
  have hs : (z⁻¹)^2 = (1:ℂ)/3 := by rw [inv_pow, hz, one_div]
  constructor
  · norm_num [L, hi]
    ring
  · intro k
    apply mul_left_cancel₀ hd0
    rw [tele k z nz, hz, hs, hd, pow_succ (z⁻¹) k]
    ring

end
end BesP



theorem Conjectures.TwinPrimes.F31p1LocalBesselRamanujanBoundAndKloosSym : ((∀ (R : Type) [CommRing R] [Fintype Rˣ] (psi : R → ℂ) (a b : R) (v : Rˣ),
  (∀ x : R, star (psi x) = psi (-x)) →
  let K : R → R → ℂ := fun x y =>
    (Finset.univ : Finset Rˣ).sum (fun u => psi (x * (u : R) + y * ((u⁻¹ : Rˣ) : R)));
  K a b = K b a ∧
  K a (-b) = K (-a) b ∧
  K (-a) (-b) = K a b ∧
  star (K a b) = K a b ∧
  K (a * (v : R)) (b * ((v⁻¹ : Rˣ) : R)) = K a b) ∧
(let L : ℕ → ℂ → ℂ := fun Δ z =>
    if Δ = 2 then (1 / 4 : ℂ)
    else if Δ = 3 then -(1 / 2 : ℂ) * (z + z⁻¹)
    else
      (Finset.range (Δ - 3)).sum (fun j => z ^ (Δ - 4 - j) * (z⁻¹) ^ j) -
        (1 / 2 : ℂ) * (z ^ (Δ - 2) + (z⁻¹) ^ (Δ - 2));
 (∀ (Δ : ℕ) (z : ℂ), 2 ≤ Δ → z ≠ 0 → L Δ z⁻¹ = L Δ z) ∧
 (∀ (k : ℕ) (z : ℂ), z ≠ 0 →
    (z - z⁻¹) * L (k + 4) z =
      -(1 / 2 : ℂ) * (z ^ 2 - 3) * z ^ (k + 1) +
        (1 / 2 : ℂ) * ((z⁻¹) ^ 2 - 3) * (z⁻¹) ^ (k + 1)) ∧
 (∀ (z : ℂ), z ^ 2 = 3 →
    L 3 z = -(2 / 3 : ℂ) * z ∧
    ∀ k : ℕ, L (k + 4) z = -(2 / 3 : ℂ) * (z⁻¹) ^ k) ∧
 (∀ (Δ : ℕ) (z : ℂ), 2 ≤ Δ → ‖z‖ = 1 →
    ‖L Δ z‖ ≤ (Δ : ℝ) - 1 ∧
    ∀ (eps_twist b_ram : ℂ),
      ‖eps_twist‖ = 1 →
      (3 ≤ Δ → b_ram = 0) →
      (Δ = 2 → ‖b_ram‖ ≤ 3 / 2) →
      ‖L Δ z + (eps_twist / 2) * b_ram‖ ≤ (Δ : ℝ)))) := by
  refine ⟨BesP.kloos, ?_⟩
  intro L
  exact ⟨BesP.sym, BesP.tele, BesP.spec, BesP.bounds⟩
