import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace Conjectures.Goldbach.AlpogeResearchCyclotomicFibreAux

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

end Conjectures.Goldbach.AlpogeResearchCyclotomicFibreAux

open Conjectures.Goldbach.AlpogeResearchCyclotomicFibreAux

theorem Conjectures.Goldbach.AlpogeResearchCyclotomicFibre : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    ∀ a b : ℕ, 0 < a → 0 < b → a+b=N → a.Coprime b →
    (N:ℝ)^2 ≤ R (a^4+a^3*b+a^2*b^2+a*b^3+b^4)^(1+ε)) := by
  have abc := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := lower abc 3 2 32 1 (by decide) (by decide) (by decide) ε hε
  refine ⟨max N₀ 3, ?_⟩
  intro N hN _ R L a b ha hb hs hab
  let F (u v : ℕ) := u^4 + u^3*v + u^2*v^2 + u*v^3 + v^4
  have main : ∀ u v : ℕ, 0 < u → u < v → u+v=N → u.Coprime v →
      (N:ℝ)^2 ≤ (rad (F u v):ℝ)^(1+ε) := by
    intro u v hu huv hsum hcop
    have hv := hu.trans huv
    have hF : 0 < F u v := by unfold F; positivity
    have hdiff : 0 < v-u := Nat.sub_pos_of_lt huv
    have heq : u^5 + (v-u)*F u v = v^5 := by
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le huv.le
      rw [Nat.add_sub_cancel_left]
      unfold F
      ring
    have hcop' : (u^5).Coprime ((v-u)*F u v) :=
      Nat.coprime_self_add_right.mp (heq.symm ▸ ((hcop.pow_left 5).pow_right 5))
    have hh : N^5 ≤ 32*v^5 := by
      calc
        N^5 ≤ (2*v)^5 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    have hr : rad (u^5 * ((v-u)*F u v) * v^5) ≤ 1*N^3*rad (F u v) := by
      refine (rad_mul_le _ _).trans ?_
      refine (Nat.mul_le_mul_right _ (rad_mul_le _ _)).trans ?_
      rw [rad_pow u (by decide : 5 ≠ 0), rad_pow v (by decide : 5 ≠ 0)]
      have hm : rad ((v-u)*F u v) ≤ N*rad (F u v) :=
        (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ ((rad_le hdiff).trans (by omega)))
      calc
        rad u * rad ((v-u)*F u v) * rad v ≤ N*(N*rad (F u v))*N :=
          Nat.mul_le_mul (Nat.mul_le_mul ((rad_le hu).trans (by omega)) hm)
            ((rad_le hv).trans (by omega))
        _ = _ := by ring
    exact hN₀ N (le_trans (le_max_left _ _) hN) _ _ _ _ (by positivity)
      (mul_pos hdiff hF) hcop' heq hh hr
  change (N:ℝ)^2 ≤ (rad (F a b):ℝ)^(1+ε)
  rcases lt_trichotomy a b with h | h | h
  · exact main a b ha h hs hab
  · subst b
    have ha1 : a = 1 := by simpa only [Nat.gcd_self] using hab.gcd_eq_one
    omega
  · rw [show F a b = F b a by unfold F; ring]
    exact main b a hb h ((add_comm _ _).trans hs) hab.symm
