import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace Conjectures.Goldbach.AlpogeResearchRadicalPrimitiveLayerAux

def rad (n : ℕ) := n.primeFactors.prod id

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) : rad (n^k) = rad n := by
  unfold rad
  rw [Nat.primeFactors_pow n hk]

lemma rad_mul_le (m n : ℕ) : rad (m*n) ≤ rad m * rad n := by
  have h : rad (m.gcd n) * rad (m*n) = rad m * rad n :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id
  rw [← h]
  exact Nat.le_mul_of_pos_left _ (rad_pos _)

lemma pairwise {x y z : ℕ} (h : x.Coprime y) (hs : x+y=z) :
    ({x,y,z} : Set ℕ).Pairwise Nat.Coprime := by
  subst z
  have hx := Nat.coprime_self_add_right.mpr h
  have hy := Nat.coprime_add_self_right.mpr h.symm
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact h | exact h.symm | exact hx | exact hx.symm |
      exact hy | exact hy.symm

open Filter

/-- If a triple has height at least a constant times N^(d+k), the part
of its radical remaining after a loss of order N^d has exponent at least k. -/
lemma lower
    (abc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ({x,y,z} : Set ℕ).Pairwise Nat.Coprime → x+y=z →
      (z:ℝ) < K * (rad (x*y*z):ℝ) ^ (1+δ))
    (d k C D : ℕ) (hk : 0 < k) (hC : 0 < C) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x y z R : ℕ, 0 < x → 0 < y →
      x.Coprime y → x+y=z → N^(d+k) ≤ C*z → rad (x*y*z) ≤ D*N^d*R →
      (N:ℝ)^k ≤ (R:ℝ)^(1+ε) := by
  let t := (d:ℝ) + (k:ℝ)/(1+ε)
  have ht : 0 < t := by unfold t; positivity
  have hgap : t < ((d+k:ℕ):ℝ) := by
    unfold t
    rw [Nat.cast_add]
    exact add_lt_add_right (div_lt_self (by positivity) (by linarith)) _
  let δ := (((d+k:ℕ):ℝ) - t) / (2*t)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hexp : 0 < ((d+k:ℕ):ℝ) - t*(1+δ) := by
    have he : 2*t*δ = ((d+k:ℕ):ℝ) - t := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K, hK⟩ := abc δ hδ
  have hlim := (tendsto_rpow_atTop hexp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_ge_atTop ((C:ℝ) * K * (D:ℝ)^(1+δ))))
  refine ⟨max N₀ 1, ?_⟩
  intro N hN x y z R hx hy hxy hs hh hr
  have hN' : (0:ℝ) < N := by exact_mod_cast (le_trans (le_max_right N₀ 1) hN : 1 ≤ N)
  have hz : 0 < z := by omega
  have hub := hK x y z hx hy hz (pairwise hxy hs) hs
  have hKpos : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr hz).trans hub) (by positivity)
  by_contra! hsmall
  have hR : (R:ℝ) ≤ (N:ℝ)^((k:ℝ)/(1+ε)) := by
    rw [div_eq_mul_inv, Real.rpow_natCast_mul hN'.le]
    exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by linarith)).mpr hsmall.le
  have hu : (rad (x*y*z):ℝ) ≤ D*(N:ℝ)^t := by
    unfold t
    rw [Real.rpow_add hN', Real.rpow_natCast, ← mul_assoc]
    exact le_trans (show (rad (x*y*z):ℝ) ≤ D*(N:ℝ)^d*R by exact_mod_cast hr)
      (mul_le_mul_of_nonneg_left hR (by positivity))
  have hconst : (C:ℝ)*K*(D:ℝ)^(1+δ) ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  apply lt_irrefl ((N:ℝ)^(d+k))
  calc
    (N:ℝ)^(d+k) ≤ C*(z:ℝ) := by exact_mod_cast hh
    _ < C*(K * (rad (x*y*z):ℝ) ^ (1+δ)) := mul_lt_mul_of_pos_left hub (by positivity)
    _ ≤ C*(K * ((D:ℝ)*(N:ℝ)^t) ^ (1+δ)) := by
      gcongr
    _ = (C:ℝ)*K*(D:ℝ)^(1+δ) * (N:ℝ)^(t*(1+δ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hN'.le]
      ring
    _ ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) * (N:ℝ)^(t*(1+δ)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (N:ℝ)^(d+k) := by rw [← Real.rpow_add hN', sub_add_cancel, Real.rpow_natCast]

end Conjectures.Goldbach.AlpogeResearchRadicalPrimitiveLayerAux

open Conjectures.Goldbach.AlpogeResearchRadicalPrimitiveLayerAux

theorem Conjectures.Goldbach.AlpogeResearchRadicalPrimitiveLayer : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    ∀ a b : ℕ, 0 < a → 0 < b → a+b=N → a.Coprime b →
    let z := a^2 + b^2
    let U := ∏ p ∈ ((a*b*z).primeFactors.filter fun p => ¬ p ∣ N), p
    (N:ℝ)^2 ≤ (U:ℝ)^(1+ε)) := by
  have abc := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := lower abc 0 2 2 2 (by decide) (by decide) (by decide) ε hε
  refine ⟨N₀, ?_⟩
  intro N hN _ R L a b ha hb hs hab z U
  have hz : 0 < z := by unfold z; positivity
  have hn : N.Coprime (a*b) := by
    rw [← hs]
    exact (Nat.coprime_self_add_right.mpr hab).symm.mul_right
      (Nat.coprime_add_self_right.mpr hab.symm).symm
  have hsum : z + 2*(a*b) = N^2 := by rw [← hs]; unfold z; ring
  have hh : N^2 ≤ 2*z := by
    rw [← hs]
    unfold z
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have hsub : ((a*b*z).primeFactors.filter fun p => p ∣ N) ⊆ ({2} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpm,hpN⟩ := Finset.mem_filter.mp hp
    have hpab := hn.of_dvd_left hpN
    have hpz := hpab.dvd_of_dvd_mul_left (Nat.dvd_of_mem_primeFactors hpm)
    have hp2 : p ∣ 2 := by
      apply hpab.dvd_of_dvd_mul_right
      rw [Nat.dvd_add_iff_right hpz, hsum]
      exact dvd_pow hpN (by decide)
    exact Finset.mem_singleton.mpr ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left
      (Nat.prime_of_mem_primeFactors hpm).ne_one)
  have hprod : (∏ p ∈ (a*b*z).primeFactors.filter (fun p => p ∣ N), p) ≤ 2 := by
    refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_) ?_
    · intro p hp _
      rw [Finset.mem_singleton.mp hp]
      decide
    · simp only [Finset.prod_singleton, le_refl]
  have hr : rad (a^2*b^2*z) ≤ 2*N^0*U := by
    unfold rad
    rw [← mul_pow, Nat.primeFactors_mul (by positivity) hz.ne', Nat.primeFactors_pow _ (by decide),
      ← Nat.primeFactors_mul (by positivity) hz.ne', pow_zero, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p ∣ N) id]
    exact Nat.mul_le_mul_right U hprod
  exact hN₀ N hN (a^2) (b^2) z U (by positivity) (by positivity)
    ((hab.pow_left 2).pow_right 2) rfl hh hr
