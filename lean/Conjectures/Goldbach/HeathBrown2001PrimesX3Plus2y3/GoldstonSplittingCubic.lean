import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIBilinearCubic

/-!
# Goldston Splitting, Short-Box Decomposition, and 3D Projective-Line Fourier Identity
(Heath-Brown 2001, Sections 8-13)

This module proves three core analytic tools for Heath-Brown (2001) Sections 8-13:
1. **3D Projective-Line / Cross-Product Fourier Identity (`sum_cross3_dvd_prime_eq_fourier`)**:
   For any prime `p` and vector `u1` with `p` not dividing all coordinates of `u1`,
   `∑_{a ∈ [0, p)^3, p | a · u1} e((a · u2) / p) = p^2` if `p | (u1 × u2)` and `0` otherwise.
   Summing over `I × I` yields the exact projective-line excess variance identity in terms of
   `primModTriples p` and `trigPoly3 I c (a / p)`.
2. **Goldston-Style Splitting (`goldston_splitting_sq_identity`, `goldston_bilinear_split_le`)**:
   Exact `L^2` expansion for `d_S = e_S + f_S` with divisor-sum approximation `e_S(n) = ∑_{d ∈ D, d | n} lam d`,
   separating the Type I main part `e_S` from the oscillating remainder `f_S`.
3. **3D Short-Box Partition & Lipschitz Separation (`shortBox3_partition`, `shortBox3_lipschitz_approx`)**:
   Disjoint decomposition of a 3D lattice box `[-G, G]^3` into `K^3` short sub-boxes of width `<= h`,
   bounding the approximation error of replacing a Lipschitz weight `W(u1, u2)` by its box-center value.
-/

namespace HeathBrown2001

noncomputable section

/-! ### 1. 3D Projective-Line Fourier Identity Modulo a Prime `p` -/

/-- A 3-vector `v : Vec3Z` is divisible by `d : ℤ` if `d` divides all three coordinates. -/
def vec3Dvd (d : ℤ) (v : Vec3Z) : Prop :=
  d ∣ v.1 ∧ d ∣ v.2.1 ∧ d ∣ v.2.2

instance (d : ℤ) (v : Vec3Z) : Decidable (vec3Dvd d v) := by
  unfold vec3Dvd; infer_instance

/-- 1D additive character orthogonality modulo `q >= 1`. -/
lemma sum_eChar_mod_eq_ite {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ a ∈ Finset.range q, eChar (((a : ℝ) / (q : ℝ)) * (m : ℝ)) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  by_cases hm : (q : ℤ) ∣ m
  · rw [ite_eq_left hm]
    obtain ⟨k, rfl⟩ := hm
    have h1 : ∀ a ∈ Finset.range q,
        eChar (((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ)) = 1 := by
      intro a _
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have harg : ((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        field_simp [hq_ne]
      rw [harg, eChar_int]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hm]
    set r : ℂ := eChar ((m : ℝ) / (q : ℝ))
    have hr_ne : r ≠ 1 := by
      intro hr1
      apply hm
      unfold r eChar at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨k, hk⟩ := hr1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num)
          exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hcast : 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) =
          (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [hcast] at hk
      have hratio : (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hk
      have hratioR : (m : ℝ) / (q : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hratio
        simpa using this
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hmq : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
        field_simp [hq_ne] at hratioR
        linarith
      have hmqZ : m = (q : ℤ) * k := by exact_mod_cast hmq
      exact ⟨k, hmqZ⟩
    have hpow : ∀ a : ℕ,
        eChar (((a : ℝ) / (q : ℝ)) * (m : ℝ)) = r ^ a := by
      intro a
      dsimp only [r]
      induction a with
      | zero =>
        simp only [Nat.cast_zero, zero_div, zero_mul, pow_zero]
        unfold eChar; simp
      | succ n ih =>
        have hstep : (((n + 1 : ℕ) : ℝ) / (q : ℝ)) * (m : ℝ) =
            ((n : ℝ) / (q : ℝ)) * (m : ℝ) + (m : ℝ) / (q : ℝ) := by
          push_cast; ring
        rw [hstep, eChar_add, ih, pow_succ]
    rw [Finset.sum_congr rfl fun a _ => hpow a]
    have hgeom := mul_geom_sum r q
    have hrq : r ^ q = 1 := by
      dsimp only [r]
      have hqpow : ∀ k : ℕ,
          (eChar ((m : ℝ) / (q : ℝ))) ^ k = eChar ((k : ℝ) * ((m : ℝ) / (q : ℝ))) := by
        intro k
        induction k with
        | zero => simp [eChar]
        | succ n ih =>
          rw [pow_succ, ih, ← eChar_add]
          congr 1; push_cast; ring
      rw [hqpow q]
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have harg : (q : ℝ) * ((m : ℝ) / (q : ℝ)) = (m : ℝ) := by field_simp [hq_ne]
      rw [harg, eChar_int]
    rw [hrq, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_left (sub_ne_zero.mpr hr_ne)

/-- For a prime `p` and `u1, u2 : Vec3Z` with `¬ vec3Dvd p u1`,
    the sum of `eChar((a · u2) / p)` over `a ∈ [0, p)^3` satisfying `p | a · u1`
    equals `p^2` if `vec3Dvd p (cross3 u1 u2)` and `0` otherwise. -/
theorem sum_orthog_eChar_mod_prime {p : ℕ} (hp : p.Prime) (u1 u2 : Vec3Z)
    (hu1 : ¬ vec3Dvd (p : ℤ) u1) :
    ∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
      (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
        eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
               ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
               ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
      else 0) =
    if vec3Dvd (p : ℤ) (cross3 u1 u2) then ((p : ℂ) ^ 2) else 0 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Helper: given a coordinate `c` not divisible by `p`, there exists `inv : ℤ` with `p | c * inv - 1`.
  have hex_inv : ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∃ inv : ℤ, (p : ℤ) ∣ (c * inv - 1) := by
    intro c hc
    have hcop : IsCoprime (p : ℤ) c := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact hpZ.coprime_iff_not_dvd.mpr hc
    obtain ⟨x, y, hxy⟩ := hcop
    refine ⟨y, ⟨-x, ?_⟩⟩
    linarith
  -- Helper for evaluating a 2D sum when a coordinate `k` is solved uniquely mod `p`.
  have hsolve_1d : ∀ (c r : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∃! a ∈ Finset.range p, (p : ℤ) ∣ (c * (a : ℤ) + r) := by
    intro c r hc
    obtain ⟨inv, k, hk⟩ := hex_inv c hc
    have hcinv : c * inv = 1 + (p : ℤ) * k := by linarith
    set a0 : ℕ := ((-inv * r) % (p : ℤ)).toNat
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmod_nn : 0 ≤ (-inv * r) % (p : ℤ) := Int.emod_nonneg _ hpZ_pos.ne'
    have hmod_lt : (-inv * r) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ_pos
    have ha0_cast : (a0 : ℤ) = (-inv * r) % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
    have ha0_mem : a0 ∈ Finset.range p := by
      rw [Finset.mem_range]; omega
    have ha0_dvd : (p : ℤ) ∣ (c * (a0 : ℤ) + r) := by
      have hdiv := Int.emod_add_mul_ediv (-inv * r) (p : ℤ)
      rw [← ha0_cast] at hdiv
      refine ⟨-k * r - c * ((-inv * r) / (p : ℤ)), ?_⟩
      have h1 : (a0 : ℤ) = -inv * r - (p : ℤ) * ((-inv * r) / (p : ℤ)) := by linarith
      rw [h1]
      linear_combination -r * hcinv
    refine ⟨a0, ⟨ha0_mem, ha0_dvd⟩, ?_⟩
    intro a ⟨ha_mem, ha_dvd⟩
    have hdiff : (p : ℤ) ∣ c * ((a : ℤ) - (a0 : ℤ)) := by
      have hsub := dvd_sub ha_dvd ha0_dvd
      have heq : c * (a : ℤ) + r - (c * (a0 : ℤ) + r) = c * ((a : ℤ) - (a0 : ℤ)) := by ring
      rwa [heq] at hsub
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_diff : (p : ℤ) ∣ ((a : ℤ) - (a0 : ℤ)) :=
      (hpZ.dvd_or_dvd hdiff).resolve_left hc
    obtain ⟨m, hm⟩ := hdvd_diff
    rw [Finset.mem_range] at ha_mem ha0_mem
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · nlinarith
      · nlinarith
    have hdiff_zero : (a : ℤ) - (a0 : ℤ) = 0 := by rw [hm, hm0, mul_zero]
    omega
  -- Helper: `eChar` depends only on the residue mod `p`.
  have heChar_mod : ∀ (x y : ℤ), (p : ℤ) ∣ (x - y) →
      eChar ((x : ℝ) / (p : ℝ)) = eChar ((y : ℝ) / (p : ℝ)) := by
    intro x y ⟨k, hk⟩
    have hxy : (x : ℝ) = (y : ℝ) + (p : ℝ) * (k : ℝ) := by
      have : x = y + (p : ℤ) * k := by linarith
      exact_mod_cast this
    have harg : (x : ℝ) / (p : ℝ) = (y : ℝ) / (p : ℝ) + (k : ℝ) := by
      rw [hxy]; field_simp [hp_ne]
    rw [harg, eChar_periodic]
  -- Case split on which coordinate of `u1` is not divisible by `p`.
  by_cases h1 : ¬ ((p : ℤ) ∣ u1.1)
  · obtain ⟨inv, k, hk⟩ := hex_inv u1.1 h1
    have hcinv : u1.1 * inv = 1 + (p : ℤ) * k := by linarith
    -- Swap sums so `a1` is innermost.
    have hswap :
        (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
          if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
          else 0) =
        ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p, ∑ a1 ∈ Finset.range p,
          if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
    rw [hswap]
    -- For each `(a2, a3)`, the inner `a1`-sum picks out the unique solution `a1 ≡ -inv * (a2*u1.2.1 + a3*u1.2.2) (mod p)`.
    set c2 : ℤ := u2.2.1 - inv * u1.2.1 * u2.1
    set c3 : ℤ := u2.2.2 - inv * u1.2.2 * u2.1
    have hinner : ∀ a2 ∈ Finset.range p, ∀ a3 ∈ Finset.range p,
        (∑ a1 ∈ Finset.range p,
          if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
          else 0) =
        eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ)) * eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ)) := by
      intro a2 _ a3 _
      obtain ⟨a0, ⟨ha0_mem, ha0_dvd⟩, ha0_uniq⟩ :=
        hsolve_1d u1.1 ((a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2) h1
      have hdot_iff : ∀ a1 : ℕ,
          ((p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1) ↔
          ((p : ℤ) ∣ (u1.1 * (a1 : ℤ) + ((a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2))) := by
        intro a1
        unfold dot3
        have : (a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2 =
            u1.1 * (a1 : ℤ) + ((a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2) := by ring
        rw [this]
      rw [Finset.sum_eq_single a0]
      · rw [ite_eq_left ((hdot_iff a0).mpr ha0_dvd), ← eChar_add]
        have hcong : (p : ℤ) ∣ ((a0 : ℤ) * u2.1 + (a2 : ℤ) * u2.2.1 + (a3 : ℤ) * u2.2.2 -
            ((a2 : ℤ) * c2 + (a3 : ℤ) * c3)) := by
          obtain ⟨m, hm⟩ := ha0_dvd
          refine ⟨inv * u2.1 * m - k * (a0 : ℤ) * u2.1, ?_⟩
          dsimp only [c2, c3]
          linear_combination inv * u2.1 * hm - (a0 : ℤ) * u2.1 * hcinv
        have heq := heChar_mod _ _ hcong
        have harg1 : ((a0 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) + ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
            ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ) =
            ((((a0 : ℤ) * u2.1 + (a2 : ℤ) * u2.2.1 + (a3 : ℤ) * u2.2.2 : ℤ) : ℝ) / (p : ℝ)) := by
          push_cast; ring
        have harg2 : ((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ) + ((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ) =
            ((((a2 : ℤ) * c2 + (a3 : ℤ) * c3 : ℤ) : ℝ) / (p : ℝ)) := by
          push_cast; ring
        rw [harg1, harg2]
        exact heq
      · intro a1 ha1 hne
        exact ite_eq_right (fun hdvd => hne (ha0_uniq a1 ⟨ha1, (hdot_iff a1).mp hdvd⟩))
      · intro hnot; exact absurd ha0_mem hnot
    have hprod :
        (∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
          eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ)) * eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) =
        (∑ a2 ∈ Finset.range p, eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ))) *
        (∑ a3 ∈ Finset.range p, eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 _ => (Finset.mul_sum _ _ _).symm
    have hrew : (∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p, ∑ a1 ∈ Finset.range p,
          if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
          else 0) =
        (∑ a2 ∈ Finset.range p, eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ))) *
        (∑ a3 ∈ Finset.range p, eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) := by
      rw [← hprod]
      exact Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a3 ha3 => hinner a2 ha2 a3 ha3
    rw [hrew, sum_eChar_mod_eq_ite hp1 c2, sum_eChar_mod_eq_ite hp1 c3]
    -- Show `p | c2 ∧ p | c3 ↔ vec3Dvd p (cross3 u1 u2)`.
    have hiff : ((p : ℤ) ∣ c2 ∧ (p : ℤ) ∣ c3) ↔ vec3Dvd (p : ℤ) (cross3 u1 u2) := by
      unfold vec3Dvd cross3
      have hu1c2 : u1.1 * c2 = (u1.1 * u2.2.1 - u1.2.1 * u2.1) - (p : ℤ) * (k * u1.2.1 * u2.1) := by
        dsimp only [c2]; linear_combination -u1.2.1 * u2.1 * hcinv
      have hu1c3 : u1.1 * c3 = (u1.1 * u2.2.2 - u1.2.2 * u2.1) - (p : ℤ) * (k * u1.2.2 * u2.1) := by
        dsimp only [c3]; linear_combination -u1.2.2 * u2.1 * hcinv
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      constructor
      · rintro ⟨⟨m2, hm2⟩, ⟨m3, hm3⟩⟩
        have hcross3 : (p : ℤ) ∣ (u1.1 * u2.2.1 - u1.2.1 * u2.1) :=
          ⟨u1.1 * m2 + k * u1.2.1 * u2.1, by linear_combination -hu1c2 + u1.1 * hm2⟩
        have hcross2 : (p : ℤ) ∣ (u1.2.2 * u2.1 - u1.1 * u2.2.2) :=
          ⟨-(u1.1 * m3 + k * u1.2.2 * u2.1), by linear_combination hu1c3 - u1.1 * hm3⟩
        have hcross1 : (p : ℤ) ∣ (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) := by
          have hid : u1.1 * (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) =
              u1.2.1 * (u1.1 * u2.2.2 - u1.2.2 * u2.1) - u1.2.2 * (u1.1 * u2.2.1 - u1.2.1 * u2.1) := by ring
          have hdvd_mul : (p : ℤ) ∣ u1.1 * (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) := by
            rw [hid]
            have h2' : (p : ℤ) ∣ (u1.1 * u2.2.2 - u1.2.2 * u2.1) := by
              obtain ⟨t, ht⟩ := hcross2; exact ⟨-t, by linarith⟩
            exact dvd_sub (dvd_mul_of_dvd_right h2' _) (dvd_mul_of_dvd_right hcross3 _)
          exact (hpZ.dvd_or_dvd hdvd_mul).resolve_left h1
        exact ⟨hcross1, hcross2, hcross3⟩
      · rintro ⟨_, ⟨t2, ht2⟩, ⟨t3, ht3⟩⟩
        have hdvd2 : (p : ℤ) ∣ u1.1 * c2 :=
          ⟨t3 - k * u1.2.1 * u2.1, by linear_combination hu1c2 + ht3⟩
        have hdvd3 : (p : ℤ) ∣ u1.1 * c3 :=
          ⟨-t2 - k * u1.2.2 * u2.1, by linear_combination hu1c3 - ht2⟩
        exact ⟨(hpZ.dvd_or_dvd hdvd2).resolve_left h1, (hpZ.dvd_or_dvd hdvd3).resolve_left h1⟩
    by_cases hdv : vec3Dvd (p : ℤ) (cross3 u1 u2)
    · obtain ⟨hd2, hd3⟩ := hiff.mpr hdv
      rw [ite_eq_left hd2, ite_eq_left hd3, ite_eq_left hdv, sq]
    · rw [ite_eq_right hdv]
      by_cases hd2 : (p : ℤ) ∣ c2
      · have hd3 : ¬ ((p : ℤ) ∣ c3) := fun h3 => hdv (hiff.mp ⟨hd2, h3⟩)
        rw [ite_eq_left hd2, ite_eq_right hd3, mul_zero]
      · rw [ite_eq_right hd2, zero_mul]
  · push Not at h1
    by_cases h2 : ¬ ((p : ℤ) ∣ u1.2.1)
    · obtain ⟨inv, k, hk⟩ := hex_inv u1.2.1 h2
      have hcinv : u1.2.1 * inv = 1 + (p : ℤ) * k := by linarith
      have hswap :
          (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0) =
          ∑ a1 ∈ Finset.range p, ∑ a3 ∈ Finset.range p, ∑ a2 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0 := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
      rw [hswap]
      set c1 : ℤ := u2.1 - inv * u1.1 * u2.2.1
      set c3 : ℤ := u2.2.2 - inv * u1.2.2 * u2.2.1
      have hinner : ∀ a1 ∈ Finset.range p, ∀ a3 ∈ Finset.range p,
          (∑ a2 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0) =
          eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ)) * eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ)) := by
        intro a1 _ a3 _
        obtain ⟨a0, ⟨ha0_mem, ha0_dvd⟩, ha0_uniq⟩ :=
          hsolve_1d u1.2.1 ((a1 : ℤ) * u1.1 + (a3 : ℤ) * u1.2.2) h2
        have hdot_iff : ∀ a2 : ℕ,
            ((p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1) ↔
            ((p : ℤ) ∣ (u1.2.1 * (a2 : ℤ) + ((a1 : ℤ) * u1.1 + (a3 : ℤ) * u1.2.2))) := by
          intro a2
          unfold dot3
          have : (a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2 =
              u1.2.1 * (a2 : ℤ) + ((a1 : ℤ) * u1.1 + (a3 : ℤ) * u1.2.2) := by ring
          rw [this]
        rw [Finset.sum_eq_single a0]
        · rw [ite_eq_left ((hdot_iff a0).mpr ha0_dvd), ← eChar_add]
          have hcong : (p : ℤ) ∣ ((a1 : ℤ) * u2.1 + (a0 : ℤ) * u2.2.1 + (a3 : ℤ) * u2.2.2 -
              ((a1 : ℤ) * c1 + (a3 : ℤ) * c3)) := by
            obtain ⟨m, hm⟩ := ha0_dvd
            refine ⟨inv * u2.2.1 * m - k * (a0 : ℤ) * u2.2.1, ?_⟩
            dsimp only [c1, c3]
            linear_combination inv * u2.2.1 * hm - (a0 : ℤ) * u2.2.1 * hcinv
          have heq := heChar_mod _ _ hcong
          have harg1 : ((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) + ((a0 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
              ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ) =
              ((((a1 : ℤ) * u2.1 + (a0 : ℤ) * u2.2.1 + (a3 : ℤ) * u2.2.2 : ℤ) : ℝ) / (p : ℝ)) := by
            push_cast; ring
          have harg2 : ((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ) + ((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ) =
              ((((a1 : ℤ) * c1 + (a3 : ℤ) * c3 : ℤ) : ℝ) / (p : ℝ)) := by
            push_cast; ring
          rw [harg1, harg2]
          exact heq
        · intro a2 ha2 hne
          exact ite_eq_right (fun hdvd => hne (ha0_uniq a2 ⟨ha2, (hdot_iff a2).mp hdvd⟩))
        · intro hnot; exact absurd ha0_mem hnot
      have hprod :
          (∑ a1 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
            eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ)) * eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) =
          (∑ a1 ∈ Finset.range p, eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ))) *
          (∑ a3 ∈ Finset.range p, eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => (Finset.mul_sum _ _ _).symm
      have hrew : (∑ a1 ∈ Finset.range p, ∑ a3 ∈ Finset.range p, ∑ a2 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0) =
          (∑ a1 ∈ Finset.range p, eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ))) *
          (∑ a3 ∈ Finset.range p, eChar (((a3 : ℝ) / (p : ℝ)) * (c3 : ℝ))) := by
        rw [← hprod]
        exact Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a3 ha3 => hinner a1 ha1 a3 ha3
      rw [hrew, sum_eChar_mod_eq_ite hp1 c1, sum_eChar_mod_eq_ite hp1 c3]
      have hiff : ((p : ℤ) ∣ c1 ∧ (p : ℤ) ∣ c3) ↔ vec3Dvd (p : ℤ) (cross3 u1 u2) := by
        unfold vec3Dvd cross3
        have hu1c1 : u1.2.1 * c1 = (u1.2.1 * u2.1 - u1.1 * u2.2.1) - (p : ℤ) * (k * u1.1 * u2.2.1) := by
          dsimp only [c1]; linear_combination -u1.1 * u2.2.1 * hcinv
        have hu1c3 : u1.2.1 * c3 = (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) - (p : ℤ) * (k * u1.2.2 * u2.2.1) := by
          dsimp only [c3]; linear_combination -u1.2.2 * u2.2.1 * hcinv
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        constructor
        · rintro ⟨⟨m1, hm1⟩, ⟨m3, hm3⟩⟩
          have hcross3 : (p : ℤ) ∣ (u1.1 * u2.2.1 - u1.2.1 * u2.1) :=
            ⟨-(u1.2.1 * m1 + k * u1.1 * u2.2.1), by linear_combination hu1c1 - u1.2.1 * hm1⟩
          have hcross1 : (p : ℤ) ∣ (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) :=
            ⟨u1.2.1 * m3 + k * u1.2.2 * u2.2.1, by linear_combination -hu1c3 + u1.2.1 * hm3⟩
          have hcross2 : (p : ℤ) ∣ (u1.2.2 * u2.1 - u1.1 * u2.2.2) := by
            have hid : u1.2.1 * (u1.2.2 * u2.1 - u1.1 * u2.2.2) =
                -u1.1 * (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) - u1.2.2 * (u1.1 * u2.2.1 - u1.2.1 * u2.1) := by ring
            have hdvd_mul : (p : ℤ) ∣ u1.2.1 * (u1.2.2 * u2.1 - u1.1 * u2.2.2) := by
              rw [hid]
              exact dvd_sub (dvd_mul_of_dvd_right hcross1 _) (dvd_mul_of_dvd_right hcross3 _)
            exact (hpZ.dvd_or_dvd hdvd_mul).resolve_left h2
          exact ⟨hcross1, hcross2, hcross3⟩
        · rintro ⟨⟨t1, ht1⟩, _, ⟨t3, ht3⟩⟩
          have hdvd1 : (p : ℤ) ∣ u1.2.1 * c1 :=
            ⟨-t3 - k * u1.1 * u2.2.1, by linear_combination hu1c1 - ht3⟩
          have hdvd3 : (p : ℤ) ∣ u1.2.1 * c3 :=
            ⟨t1 - k * u1.2.2 * u2.2.1, by linear_combination hu1c3 + ht1⟩
          exact ⟨(hpZ.dvd_or_dvd hdvd1).resolve_left h2, (hpZ.dvd_or_dvd hdvd3).resolve_left h2⟩
      by_cases hdv : vec3Dvd (p : ℤ) (cross3 u1 u2)
      · obtain ⟨hd1, hd3⟩ := hiff.mpr hdv
        rw [ite_eq_left hd1, ite_eq_left hd3, ite_eq_left hdv, sq]
      · rw [ite_eq_right hdv]
        by_cases hd1 : (p : ℤ) ∣ c1
        · have hd3 : ¬ ((p : ℤ) ∣ c3) := fun h3 => hdv (hiff.mp ⟨hd1, h3⟩)
          rw [ite_eq_left hd1, ite_eq_right hd3, mul_zero]
        · rw [ite_eq_right hd1, zero_mul]
    · push Not at h2
      have h3 : ¬ ((p : ℤ) ∣ u1.2.2) := fun h3 => hu1 ⟨h1, h2, h3⟩
      obtain ⟨inv, k, hk⟩ := hex_inv u1.2.2 h3
      have hcinv : u1.2.2 * inv = 1 + (p : ℤ) * k := by linarith
      set c1 : ℤ := u2.1 - inv * u1.1 * u2.2.2
      set c2 : ℤ := u2.2.1 - inv * u1.2.1 * u2.2.2
      have hinner : ∀ a1 ∈ Finset.range p, ∀ a2 ∈ Finset.range p,
          (∑ a3 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0) =
          eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ)) * eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ)) := by
        intro a1 _ a2 _
        obtain ⟨a0, ⟨ha0_mem, ha0_dvd⟩, ha0_uniq⟩ :=
          hsolve_1d u1.2.2 ((a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1) h3
        have hdot_iff : ∀ a3 : ℕ,
            ((p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1) ↔
            ((p : ℤ) ∣ (u1.2.2 * (a3 : ℤ) + ((a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1))) := by
          intro a3
          unfold dot3
          have : (a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1 + (a3 : ℤ) * u1.2.2 =
              u1.2.2 * (a3 : ℤ) + ((a1 : ℤ) * u1.1 + (a2 : ℤ) * u1.2.1) := by ring
          rw [this]
        rw [Finset.sum_eq_single a0]
        · rw [ite_eq_left ((hdot_iff a0).mpr ha0_dvd), ← eChar_add]
          have hcong : (p : ℤ) ∣ ((a1 : ℤ) * u2.1 + (a2 : ℤ) * u2.2.1 + (a0 : ℤ) * u2.2.2 -
              ((a1 : ℤ) * c1 + (a2 : ℤ) * c2)) := by
            obtain ⟨m, hm⟩ := ha0_dvd
            refine ⟨inv * u2.2.2 * m - k * (a0 : ℤ) * u2.2.2, ?_⟩
            dsimp only [c1, c2]
            linear_combination inv * u2.2.2 * hm - (a0 : ℤ) * u2.2.2 * hcinv
          have heq := heChar_mod _ _ hcong
          have harg1 : ((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) + ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
              ((a0 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ) =
              ((((a1 : ℤ) * u2.1 + (a2 : ℤ) * u2.2.1 + (a0 : ℤ) * u2.2.2 : ℤ) : ℝ) / (p : ℝ)) := by
            push_cast; ring
          have harg2 : ((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ) + ((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ) =
              ((((a1 : ℤ) * c1 + (a2 : ℤ) * c2 : ℤ) : ℝ) / (p : ℝ)) := by
            push_cast; ring
          rw [harg1, harg2]
          exact heq
        · intro a3 ha3 hne
          exact ite_eq_right (fun hdvd => hne (ha0_uniq a3 ⟨ha3, (hdot_iff a3).mp hdvd⟩))
        · intro hnot; exact absurd ha0_mem hnot
      have hprod :
          (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p,
            eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ)) * eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ))) =
          (∑ a1 ∈ Finset.range p, eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ))) *
          (∑ a2 ∈ Finset.range p, eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => (Finset.mul_sum _ _ _).symm
      have hrew : (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
            if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
              eChar (((a1 : ℝ) / (p : ℝ)) * (u2.1 : ℝ) +
                     ((a2 : ℝ) / (p : ℝ)) * (u2.2.1 : ℝ) +
                     ((a3 : ℝ) / (p : ℝ)) * (u2.2.2 : ℝ))
            else 0) =
          (∑ a1 ∈ Finset.range p, eChar (((a1 : ℝ) / (p : ℝ)) * (c1 : ℝ))) *
          (∑ a2 ∈ Finset.range p, eChar (((a2 : ℝ) / (p : ℝ)) * (c2 : ℝ))) := by
        rw [← hprod]
        exact Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 => hinner a1 ha1 a2 ha2
      rw [hrew, sum_eChar_mod_eq_ite hp1 c1, sum_eChar_mod_eq_ite hp1 c2]
      have hiff : ((p : ℤ) ∣ c1 ∧ (p : ℤ) ∣ c2) ↔ vec3Dvd (p : ℤ) (cross3 u1 u2) := by
        unfold vec3Dvd cross3
        have hu1c1 : u1.2.2 * c1 = (u1.2.2 * u2.1 - u1.1 * u2.2.2) - (p : ℤ) * (k * u1.1 * u2.2.2) := by
          dsimp only [c1]; linear_combination -u1.1 * u2.2.2 * hcinv
        have hu1c2 : u1.2.2 * c2 = (u1.2.2 * u2.2.1 - u1.2.1 * u2.2.2) - (p : ℤ) * (k * u1.2.1 * u2.2.2) := by
          dsimp only [c2]; linear_combination -u1.2.1 * u2.2.2 * hcinv
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        constructor
        · rintro ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
          have hcross2 : (p : ℤ) ∣ (u1.2.2 * u2.1 - u1.1 * u2.2.2) :=
            ⟨u1.2.2 * m1 + k * u1.1 * u2.2.2, by linear_combination -hu1c1 + u1.2.2 * hm1⟩
          have hcross1 : (p : ℤ) ∣ (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) :=
            ⟨-(u1.2.2 * m2 + k * u1.2.1 * u2.2.2), by linear_combination hu1c2 - u1.2.2 * hm2⟩
          have hcross3 : (p : ℤ) ∣ (u1.1 * u2.2.1 - u1.2.1 * u2.1) := by
            have hid : u1.2.2 * (u1.1 * u2.2.1 - u1.2.1 * u2.1) =
                -u1.1 * (u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) - u1.2.1 * (u1.2.2 * u2.1 - u1.1 * u2.2.2) := by ring
            have hdvd_mul : (p : ℤ) ∣ u1.2.2 * (u1.1 * u2.2.1 - u1.2.1 * u2.1) := by
              rw [hid]
              exact dvd_sub (dvd_mul_of_dvd_right hcross1 _) (dvd_mul_of_dvd_right hcross2 _)
            exact (hpZ.dvd_or_dvd hdvd_mul).resolve_left h3
          exact ⟨hcross1, hcross2, hcross3⟩
        · rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩, _⟩
          have hdvd1 : (p : ℤ) ∣ u1.2.2 * c1 :=
            ⟨t2 - k * u1.1 * u2.2.2, by linear_combination hu1c1 + ht2⟩
          have hdvd2 : (p : ℤ) ∣ u1.2.2 * c2 :=
            ⟨-t1 - k * u1.2.1 * u2.2.2, by linear_combination hu1c2 - ht1⟩
          exact ⟨(hpZ.dvd_or_dvd hdvd1).resolve_left h3, (hpZ.dvd_or_dvd hdvd2).resolve_left h3⟩
      by_cases hdv : vec3Dvd (p : ℤ) (cross3 u1 u2)
      · obtain ⟨hd1, hd2⟩ := hiff.mpr hdv
        rw [ite_eq_left hd1, ite_eq_left hd2, ite_eq_left hdv, sq]
      · rw [ite_eq_right hdv]
        by_cases hd1 : (p : ℤ) ∣ c1
        · have hd2 : ¬ ((p : ℤ) ∣ c2) := fun h2' => hdv (hiff.mp ⟨hd1, h2'⟩)
          rw [ite_eq_left hd1, ite_eq_right hd2, mul_zero]
        · rw [ite_eq_right hd1, zero_mul]

/-- **3D Projective-Line Fourier Identity Modulo a Prime `p`**:
    For any prime `p`, finite set `I : Finset Vec3Z` with no element divisible by `p`, and weights
    `c : Vec3Z -> C`,
    `p^2 * ∑_{u1, u2 ∈ I, p | (u1 × u2)} c u1 * conj(c u2)
      = ∑_{a ∈ [0, p)^3} (∑_{u1 ∈ I, p | a · u1} c u1) * conj(trigPoly3 I c (a / p))`. -/
theorem sum_cross3_dvd_prime_eq_fourier {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) (c : Vec3Z → ℂ) :
    ((p : ℂ) ^ 2) *
        (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
          c u1 * starRingEnd ℂ (c u2)) =
      ∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
        (∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1), c u1) *
          starRingEnd ℂ (trigPoly3 I c ((a1 : ℝ) / (p : ℝ), (a2 : ℝ) / (p : ℝ), (a3 : ℝ) / (p : ℝ))) := by
  -- Expand the RHS and interchange sums to expose `sum_orthog_eChar_mod_prime` (with `-u2`).
  have hrhs_expand : ∀ a1 a2 a3 : ℕ,
      (∑ u1 ∈ I.filter (fun u1 => (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1), c u1) *
        starRingEnd ℂ (trigPoly3 I c ((a1 : ℝ) / (p : ℝ), (a2 : ℝ) / (p : ℝ), (a3 : ℝ) / (p : ℝ))) =
      ∑ u1 ∈ I, ∑ u2 ∈ I,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0) := by
    intro a1 a2 a3
    unfold trigPoly3
    rw [map_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    by_cases h1 : (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1
    · rw [ite_eq_left h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u2 _ => ?_
      rw [ite_eq_left h1, map_mul, ← eChar_neg]
      have harg : -((a1 : ℝ) / (p : ℝ) * (u2.1 : ℝ) + (a2 : ℝ) / (p : ℝ) * (u2.2.1 : ℝ) +
            (a3 : ℝ) / (p : ℝ) * (u2.2.2 : ℝ)) =
          ((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
          ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
          ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ) := by
        push_cast; ring
      rw [harg]; ring
    · rw [ite_eq_right h1]
      symm
      exact Finset.sum_eq_zero fun u2 _ => by rw [ite_eq_right h1, mul_zero]
  simp_rw [hrhs_expand]
  -- Swap `(a1, a2, a3)` inside `(u1, u2)`.
  have hswap_inner : ∀ a1 a2 : ℕ,
      (∑ a3 ∈ Finset.range p, ∑ u1 ∈ I, ∑ u2 ∈ I,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0)) =
      ∑ u1 ∈ I, ∑ u2 ∈ I, ∑ a3 ∈ Finset.range p,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0) := by
    intro a1 a2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
  simp_rw [hswap_inner]
  have hswap2 : ∀ a1 : ℕ,
      (∑ a2 ∈ Finset.range p, ∑ u1 ∈ I, ∑ u2 ∈ I, ∑ a3 ∈ Finset.range p,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0)) =
      ∑ u1 ∈ I, ∑ u2 ∈ I, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0) := by
    intro a1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
  simp_rw [hswap2]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u1 hu1 => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u2 _ => ?_
  have hpull :
      (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
        (c u1 * starRingEnd ℂ (c u2)) *
          (if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0)) =
      (c u1 * starRingEnd ℂ (c u2)) *
        (∑ a1 ∈ Finset.range p, ∑ a2 ∈ Finset.range p, ∑ a3 ∈ Finset.range p,
          if (p : ℤ) ∣ dot3 ((a1 : ℤ), (a2 : ℤ), (a3 : ℤ)) u1 then
            eChar (((a1 : ℝ) / (p : ℝ)) * ((-u2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (p : ℝ)) * ((-u2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (p : ℝ)) * ((-u2.2.2 : ℤ) : ℝ))
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => (Finset.mul_sum _ _ _).symm
  rw [hpull]
  have horth := sum_orthog_eChar_mod_prime hp u1 (-u2.1, -u2.2.1, -u2.2.2) (hI u1 hu1)
  have hneg_iff : vec3Dvd (p : ℤ) (cross3 u1 (-u2.1, -u2.2.1, -u2.2.2)) ↔ vec3Dvd (p : ℤ) (cross3 u1 u2) := by
    unfold vec3Dvd cross3
    have h1 : u1.2.1 * -u2.2.2 - u1.2.2 * -u2.2.1 = -(u1.2.1 * u2.2.2 - u1.2.2 * u2.2.1) := by ring
    have h2 : u1.2.2 * -u2.1 - u1.1 * -u2.2.2 = -(u1.2.2 * u2.1 - u1.1 * u2.2.2) := by ring
    have h3 : u1.1 * -u2.2.1 - u1.2.1 * -u2.1 = -(u1.1 * u2.2.1 - u1.2.1 * u2.1) := by ring
    rw [h1, h2, h3, dvd_neg, dvd_neg, dvd_neg]
  rw [horth]
  by_cases hdv : vec3Dvd (p : ℤ) (cross3 u1 u2)
  · rw [ite_eq_left hdv, ite_eq_left (hneg_iff.mpr hdv)]; ring
  · rw [ite_eq_right hdv, ite_eq_right (mt hneg_iff.mp hdv)]; ring

/-! ### 2. Goldston-Heath-Brown Splitting `d_S = e_S + f_S` (Section 8) -/

/-- Truncated divisor-sum approximation `e_D(n) = ∑_{d ∈ D, d | n} lam d` (Heath-Brown Section 8). -/
def goldstonApprox (D : Finset ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ D.filter (fun d => d ∣ n), lam d

/-- **Goldston-Heath-Brown `L^2` Splitting Identity (Section 8, Lemma 8.1)**:
    For any finite index set `I`, weight `a : ℕ -> ℝ`, target function `dS : ℕ -> ℝ`,
    and divisor-sum approximation `eS = goldstonApprox D lam`, letting `fS n = dS n - eS n`,
    the weighted second moment of `fS` expands exactly as:
    `∑_{n ∈ I} a n * (fS n)^2
      = ∑_{n ∈ I} a n * (dS n)^2
        - 2 * ∑_{d ∈ D} lam d * (∑_{n ∈ I, d | n} a n * dS n)
        + ∑_{d1 ∈ D} ∑_{d2 ∈ D} lam d1 * lam d2 * (∑_{n ∈ I, lcm d1 d2 | n} a n)`. -/
theorem goldston_splitting_sq_identity (I D : Finset ℕ) (a dS lam : ℕ → ℝ) :
    ∑ n ∈ I, a n * (dS n - goldstonApprox D lam n) ^ 2 =
      (∑ n ∈ I, a n * (dS n) ^ 2) -
      2 * (∑ d ∈ D, lam d * ∑ n ∈ I.filter (fun n => d ∣ n), a n * dS n) +
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        ∑ n ∈ I.filter (fun n => Nat.lcm d1 d2 ∣ n), a n := by
  have hexp : ∀ n ∈ I, a n * (dS n - goldstonApprox D lam n) ^ 2 =
      a n * (dS n) ^ 2 - 2 * (a n * dS n * goldstonApprox D lam n) +
      a n * (goldstonApprox D lam n) ^ 2 := fun n _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Evaluate the cross term.
  have hcross : ∑ n ∈ I, a n * dS n * goldstonApprox D lam n =
      ∑ d ∈ D, lam d * ∑ n ∈ I.filter (fun n => d ∣ n), a n * dS n := by
    have h1 : ∀ n ∈ I, a n * dS n * goldstonApprox D lam n =
        ∑ d ∈ D, if d ∣ n then lam d * (a n * dS n) else 0 := by
      intro n _
      unfold goldstonApprox
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  -- Evaluate the quadratic term.
  have hquad : ∑ n ∈ I, a n * (goldstonApprox D lam n) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        ∑ n ∈ I.filter (fun n => Nat.lcm d1 d2 ∣ n), a n := by
    have h1 : ∀ n ∈ I, a n * (goldstonApprox D lam n) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 * a n else 0 := by
      intro n _
      unfold goldstonApprox
      rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      by_cases h1d : d1 ∣ n
      · rw [ite_eq_left h1d, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h2d : d2 ∣ n
        · rw [ite_eq_left h2d, ite_eq_left (Nat.lcm_dvd h1d h2d)]; ring
        · have hnot : ¬ (Nat.lcm d1 d2 ∣ n) := fun h => h2d (dvd_trans (Nat.dvd_lcm_right d1 d2) h)
          rw [ite_eq_right h2d, ite_eq_right hnot]
      · rw [ite_eq_right h1d]
        symm
        exact Finset.sum_eq_zero fun d2 _ =>
          ite_eq_right (fun h => h1d (dvd_trans (Nat.dvd_lcm_left d1 d2) h))
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hcross, hquad]

/-- **Goldston Bilinear Splitting Bound**:
    Splitting `b k = e k + (b k - e k)` separates a general bilinear sum into a Type I part
    (weighted by `e`) and an oscillating remainder (weighted by `b - e`). -/
lemma goldston_bilinear_split_le {α β : Type*} (A : Finset α) (B : Finset β)
    (w : α → β → ℝ) (a : α → ℝ) (b e : β → ℝ) :
    |∑ m ∈ A, ∑ k ∈ B, a m * b k * w m k| ≤
      |∑ m ∈ A, ∑ k ∈ B, a m * e k * w m k| +
      |∑ m ∈ A, ∑ k ∈ B, a m * (b k - e k) * w m k| := by
  have heq : (∑ m ∈ A, ∑ k ∈ B, a m * b k * w m k) =
      (∑ m ∈ A, ∑ k ∈ B, a m * e k * w m k) +
      (∑ m ∈ A, ∑ k ∈ B, a m * (b k - e k) * w m k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact abs_add_le _ _

/-! ### 3. 3D Short-Box Decomposition & Lipschitz Weight Separation (Sections 9-10) -/

/-- 1D short interval `[a0 + i * h, min (a0 + (i + 1) * h - 1) b0]` for grid index `i`. -/
def shortInterval1 (a0 b0 : ℤ) (h : ℕ) (i : ℕ) : Finset ℤ :=
  Finset.Icc (a0 + (i : ℤ) * (h : ℤ)) (min (a0 + ((i + 1 : ℕ) : ℤ) * (h : ℤ) - 1) b0)

/-- Pairwise disjointness of 1D short intervals for `h >= 1`. -/
lemma shortInterval1_pairwiseDisjoint (a0 b0 : ℤ) {h : ℕ} (hh : 1 ≤ h) (K : ℕ) :
    Set.PairwiseDisjoint (Finset.range K : Set ℕ) (shortInterval1 a0 b0 h) := by
  intro i _ j _ hij
  simp only [Function.onFun, Finset.disjoint_left, shortInterval1, Finset.mem_Icc]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : ((i + 1 : ℕ) : ℤ) ≤ (j : ℤ) := by exact_mod_cast hlt
    have hmul : ((i + 1 : ℕ) : ℤ) * (h : ℤ) ≤ (j : ℤ) * (h : ℤ) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    have hmin : min (a0 + ((i + 1 : ℕ) : ℤ) * (h : ℤ) - 1) b0 ≤
        a0 + ((i + 1 : ℕ) : ℤ) * (h : ℤ) - 1 := min_le_left _ _
    omega
  · have hstep : ((j + 1 : ℕ) : ℤ) ≤ (i : ℤ) := by exact_mod_cast hgt
    have hmul : ((j + 1 : ℕ) : ℤ) * (h : ℤ) ≤ (i : ℤ) * (h : ℤ) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    have hmin : min (a0 + ((j + 1 : ℕ) : ℤ) * (h : ℤ) - 1) b0 ≤
        a0 + ((j + 1 : ℕ) : ℤ) * (h : ℤ) - 1 := min_le_left _ _
    omega

/-- Exact partition of `Icc a0 b0` into `K` short intervals of width `h` when `b0 < a0 + K * h`. -/
lemma Icc_eq_biUnion_shortInterval1 (a0 b0 : ℤ) {h K : ℕ} (hh : 1 ≤ h)
    (hcover : b0 < a0 + (K : ℤ) * (h : ℤ)) :
    Finset.Icc a0 b0 = (Finset.range K).biUnion (shortInterval1 a0 b0 h) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, shortInterval1]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiff_nn : 0 ≤ x - a0 := by linarith
    have hhZ : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    set i : ℕ := ((x - a0) / (h : ℤ)).toNat
    have hi_cast : (i : ℤ) = (x - a0) / (h : ℤ) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg hdiff_nn hhZ.le)
    have hdiv := Int.emod_add_mul_ediv (x - a0) (h : ℤ)
    have hmod_nn := Int.emod_nonneg (x - a0) hhZ.ne'
    have hmod_lt := Int.emod_lt_of_pos (x - a0) hhZ
    have hmul_le : (i : ℤ) * (h : ℤ) ≤ x - a0 := by
      rw [hi_cast]; nlinarith
    have hmul_lt : x - a0 < ((i + 1 : ℕ) : ℤ) * (h : ℤ) := by
      push_cast; rw [hi_cast]; nlinarith
    have hiK : i < K := by
      by_contra hge
      push Not at hge
      have hgeZ : (K : ℤ) ≤ (i : ℤ) := by exact_mod_cast hge
      have : (K : ℤ) * (h : ℤ) ≤ (i : ℤ) * (h : ℤ) :=
        mul_le_mul_of_nonneg_right hgeZ hhZ.le
      linarith
    refine ⟨i, hiK, by linarith, le_min (by linarith) hhi⟩
  · rintro ⟨i, _, hlo, hhi⟩
    have hih : (0 : ℤ) ≤ (i : ℤ) * (h : ℤ) := by positivity
    exact ⟨by linarith, le_trans hhi (min_le_right _ _)⟩

/-- 3D short box in `[-G, G]^3` indexed by `(i1, i2, i3) ∈ [0, K)^3`. -/
def shortBox3 (G h : ℕ) (idx : ℕ × ℕ × ℕ) : Finset Vec3Z :=
  let I1 := shortInterval1 (-(G : ℤ)) (G : ℤ) h idx.1
  let I2 := shortInterval1 (-(G : ℤ)) (G : ℤ) h idx.2.1
  let I3 := shortInterval1 (-(G : ℤ)) (G : ℤ) h idx.2.2
  ((I1 ×ˢ I2) ×ˢ I3).image fun t => (t.1.1, t.1.2, t.2)

/-- Every two points in the same `shortBox3 G h idx` have `L^∞` distance at most `h`. -/
lemma shortBox3_diam_le {G h : ℕ} {idx : ℕ × ℕ × ℕ} {u v : Vec3Z}
    (hu : u ∈ shortBox3 G h idx) (hv : v ∈ shortBox3 G h idx) :
    |(u.1 : ℝ) - (v.1 : ℝ)| ≤ (h : ℝ) ∧
    |(u.2.1 : ℝ) - (v.2.1 : ℝ)| ≤ (h : ℝ) ∧
    |(u.2.2 : ℝ) - (v.2.2 : ℝ)| ≤ (h : ℝ) := by
  have h1d : ∀ (i : ℕ) (x y : ℤ),
      x ∈ shortInterval1 (-(G : ℤ)) (G : ℤ) h i →
      y ∈ shortInterval1 (-(G : ℤ)) (G : ℤ) h i →
      |(x : ℝ) - (y : ℝ)| ≤ (h : ℝ) := by
    intro i x y hx hy
    simp only [shortInterval1, Finset.mem_Icc] at hx hy
    have hx_hi : x ≤ -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) - 1 := le_trans hx.2 (min_le_left _ _)
    have hy_hi : y ≤ -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) - 1 := le_trans hy.2 (min_le_left _ _)
    have hdiff1 : x - y ≤ (h : ℤ) := by push_cast at hx_hi; linarith [hx_hi, hy.1]
    have hdiff2 : y - x ≤ (h : ℤ) := by push_cast at hy_hi; linarith [hy_hi, hx.1]
    rw [abs_le]
    exact ⟨by exact_mod_cast (show -(h : ℤ) ≤ x - y by omega),
           by exact_mod_cast hdiff1⟩
  unfold shortBox3 at hu hv
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, hy, rfl⟩ := Finset.mem_image.mp hv
  simp only [Finset.mem_product] at hx hy
  exact ⟨h1d idx.1 x1 y1 hx.1.1 hy.1.1,
         h1d idx.2.1 x2 y2 hx.1.2 hy.1.2,
         h1d idx.2.2 x3 y3 hx.2 hy.2⟩

/-- **Lipschitz Weight Separation on a Product of Short Boxes (Sections 9-10)**:
    If `W : Vec3Z -> Vec3Z -> ℝ` is `L`-Lipschitz in the `L^∞` metric on `B1 × B2` and
    `u0 ∈ B1, v0 ∈ B2` are box representatives, then replacing `W u v` by the constant `W u0 v0`
    in a bilinear sum `∑_{u ∈ B1} ∑_{v ∈ B2} W u v * c u * conj(c v)` incurs error at most
    `L * h * (∑_{u ∈ B1} ||c u||) * (∑_{v ∈ B2} ||c v||)`. -/
theorem shortBox3_lipschitz_approx {G h : ℕ} {idx1 idx2 : ℕ × ℕ × ℕ}
    (B1 B2 : Finset Vec3Z)
    (hB1 : ∀ u ∈ B1, u ∈ shortBox3 G h idx1)
    (hB2 : ∀ v ∈ B2, v ∈ shortBox3 G h idx2)
    (u0 v0 : Vec3Z) (hu0 : u0 ∈ shortBox3 G h idx1) (hv0 : v0 ∈ shortBox3 G h idx2)
    (W : Vec3Z → Vec3Z → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ B1, ∀ v ∈ B2,
      |W u v - W u0 v0| ≤ L * max
        (max |(u.1 : ℝ) - (u0.1 : ℝ)| (max |(u.2.1 : ℝ) - (u0.2.1 : ℝ)| |(u.2.2 : ℝ) - (u0.2.2 : ℝ)|))
        (max |(v.1 : ℝ) - (v0.1 : ℝ)| (max |(v.2.1 : ℝ) - (v0.2.1 : ℝ)| |(v.2.2 : ℝ) - (v0.2.2 : ℝ)|)))
    (c : Vec3Z → ℂ) :
    ‖(∑ u ∈ B1, ∑ v ∈ B2, ((W u v : ℝ) : ℂ) * c u * starRingEnd ℂ (c v)) -
      ((W u0 v0 : ℝ) : ℂ) * (∑ u ∈ B1, c u) * starRingEnd ℂ (∑ v ∈ B2, c v)‖ ≤
    L * (h : ℝ) * (∑ u ∈ B1, ‖c u‖) * (∑ v ∈ B2, ‖c v‖) := by
  have hmain : ((W u0 v0 : ℝ) : ℂ) * (∑ u ∈ B1, c u) * starRingEnd ℂ (∑ v ∈ B2, c v) =
      ∑ u ∈ B1, ∑ v ∈ B2, ((W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v) := by
    rw [map_sum, Finset.mul_sum (s := B1), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hmain, ← Finset.sum_sub_distrib]
  have hrew : ∀ u ∈ B1,
      (∑ v ∈ B2, ((W u v : ℝ) : ℂ) * c u * starRingEnd ℂ (c v)) -
      (∑ v ∈ B2, ((W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v)) =
      ∑ v ∈ B2, (((W u v - W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v)) := by
    intro u _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by push_cast; ring
  rw [Finset.sum_congr rfl hrew]
  calc ‖∑ u ∈ B1, ∑ v ∈ B2, (((W u v - W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v))‖
      ≤ ∑ u ∈ B1, ‖∑ v ∈ B2, (((W u v - W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ u ∈ B1, ∑ v ∈ B2, ‖(((W u v - W u0 v0 : ℝ) : ℂ) * c u * starRingEnd ℂ (c v))‖ :=
        Finset.sum_le_sum fun u _ => norm_sum_le _ _
    _ ≤ ∑ u ∈ B1, ∑ v ∈ B2, (L * (h : ℝ)) * (‖c u‖ * ‖c v‖) := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hu_d := shortBox3_diam_le (hB1 u hu) hu0
        have hv_d := shortBox3_diam_le (hB2 v hv) hv0
        have hmax_le : max
            (max |(u.1 : ℝ) - (u0.1 : ℝ)| (max |(u.2.1 : ℝ) - (u0.2.1 : ℝ)| |(u.2.2 : ℝ) - (u0.2.2 : ℝ)|))
            (max |(v.1 : ℝ) - (v0.1 : ℝ)| (max |(v.2.1 : ℝ) - (v0.2.1 : ℝ)| |(v.2.2 : ℝ) - (v0.2.2 : ℝ)|)) ≤
            (h : ℝ) :=
          max_le (max_le hu_d.1 (max_le hu_d.2.1 hu_d.2.2))
            (max_le hv_d.1 (max_le hv_d.2.1 hv_d.2.2))
        exact (hLip u hu v hv).trans (mul_le_mul_of_nonneg_left hmax_le hL)
    _ = L * (h : ℝ) * (∑ u ∈ B1, ‖c u‖) * (∑ v ∈ B2, ‖c v‖) := by
        have h1 : ∀ u ∈ B1, ∑ v ∈ B2, (L * (h : ℝ)) * (‖c u‖ * ‖c v‖) =
            L * (h : ℝ) * ‖c u‖ * ∑ v ∈ B2, ‖c v‖ := by
          intro u _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]

end

end HeathBrown2001
