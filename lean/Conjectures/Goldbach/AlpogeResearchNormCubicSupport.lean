import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux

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

end Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux

open Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux

theorem Conjectures.Goldbach.AlpogeResearchNormCubicSupport : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    ∀ a b : ℕ, 0 < a → 0 < b → a+b=N → a.Coprime b →
    (N:ℝ) ≤ (R (a^3+2*b^3))^(1+ε)) := by
  have abc := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := lower abc 2 1 8 2 (by decide) (by decide) (by decide) ε hε
  refine ⟨N₀, ?_⟩
  intro N hN he R L a b ha hb hs hab
  have ha2 : a.Coprime 2 :=
    (Nat.coprime_self_add_right.mpr hab).of_dvd_right (hs.symm ▸ even_iff_two_dvd.mp he)
  have hcop : (a^3).Coprime (2*b^3) := (ha2.mul_right (hab.pow_right 3)).pow_left 3
  let z := a^3 + 2*b^3
  have hh : N^3 ≤ 8*z := by
    unfold z
    rcases le_total a b with h | h
    · calc
        N^3 ≤ (2*b)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := by rw [mul_pow]; omega
    · calc
        N^3 ≤ (2*a)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := by rw [mul_pow]; omega
  have hr : rad (a^3 * (2*b^3) * z) ≤ 2*N^2*rad z := by
    apply (rad_mul_le _ _).trans
    apply Nat.mul_le_mul_right
    apply (rad_mul_le _ _).trans
    refine (Nat.mul_le_mul_left _ (rad_mul_le _ _)).trans ?_
    rw [rad_pow a (by decide : 3 ≠ 0), rad_pow b (by decide : 3 ≠ 0)]
    calc
      rad a * (rad 2 * rad b) ≤ N*(2*N) :=
        Nat.mul_le_mul ((rad_le ha).trans (by omega))
          (Nat.mul_le_mul (rad_le (by decide)) ((rad_le hb).trans (by omega)))
      _ = _ := by ring
  change (N:ℝ) ≤ (rad z:ℝ)^(1+ε)
  simpa only [pow_one] using
    hN₀ N hN (a^3) (2*b^3) z (rad z) (by positivity) (by positivity) hcop rfl hh hr
