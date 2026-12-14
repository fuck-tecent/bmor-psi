import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LargeSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod

/-!
# Finite Gauss Sums, Parseval mod `d`, Direct 2D Lattice Jacobi Bound, and Fejér Row-Sums

This module builds the purely finite-sum analytic harmonic engine powering both the
Dispersion Type I extension (`D ≤ X^(74/100)`) and the Spin Type II bilinear bounds:

1. **Finite Gauss Sum for Odd Squarefree Moduli (`gaussSumJacobi`)**:
   - `sum_jacobi_eExp_eq_mul_gaussSum`:
     `∑_{x < d} (x / d) e(h x / d) = (h / d) * gaussSumJacobi d` for all `h : ℤ`.
   - `norm_sq_gaussSumJacobi`: `‖gaussSumJacobi d‖ ^ 2 = (d : ℝ)`.
   - `jacobiSym_eq_gaussSum_expansion`: exact finite Fourier inversion of `(a / d)`.
   - `parseval_jacobi_shift`:
     `∑_{r < d} ‖∑_{t < d} c t * ((r + k t) / d)‖² ≤ d * gcd(k, d) * ∑_{t < d} ‖c t‖²`.

2. **Direct 2D Lattice Jacobi Sum Bound (`direct_jacobi_line_sum_le`)**:
   For any odd squarefree `d ≥ 1`, any `t : ℕ`, any arithmetic progression step `q₀` coprime
   to `d`, and any box lengths `L_a, L_b`:
   `‖∑_{i < L_a} ∑_{j < L_b} [d ∣ (b₀ + q₀ j - t (a₀ + q₀ i))] (a₀ + q₀ i / d)‖`
   `≤ (L_a + d (log d + 2)) * (L_b + d (log d + 2)) / d^(3/2)`.

3. **1D and 2D Fejér Kernel Row-Sum Bounds (`sum_fejerKernel_zmod_le`, `sum_fejerKernel_zmod_offdiag_le`)**:
   Reusing `fejerKernel` from `LargeSieve.lean`, establishes sharp explicit row-sum bounds
   over rational fractions `r / d` and `k / d` for `d ∈ [D, 2 D)`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section FiniteGaussSum

/-- Finite Gauss sum `τ(d) = ∑_{x < d} (x / d) * e(x / d)` for odd squarefree `d`. -/
noncomputable def gaussSumJacobi (d : ℕ) : ℂ :=
  ∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp ((x : ℝ) / (d : ℝ))

private lemma eExp_div_mod_congr {d : ℕ} (hd : d ≠ 0) {u v : ℤ} (h : (d : ℤ) ∣ (u - v)) :
    eExp ((u : ℝ) / (d : ℝ)) = eExp ((v : ℝ) / (d : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdiff : (u : ℝ) / (d : ℝ) = (v : ℝ) / (d : ℝ) + (k : ℝ) := by
    have hkz : (u : ℝ) - (v : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hdR]; linarith
  rw [hdiff, eExp_add_int]

private lemma jacobiSym_mod_congr_int {d : ℕ} {u v : ℤ} (h : (d : ℤ) ∣ (u - v)) :
    jacobiSym u d = jacobiSym v d := by
  apply jacobiSym.mod_left'
  rcases h with ⟨k, hk⟩
  have : u = v + (d : ℤ) * k := by linarith
  rw [this, Int.add_mul_emod_self_left]

/-- Finite orthogonality of additive characters mod `d`:
`∑_{h < d} e(h * a / d) = d` if `d ∣ a`, else `0`. -/
lemma sum_eExp_div_eq_ite_int {d : ℕ} (hd : 1 ≤ d) (a : ℤ) :
    (∑ h ∈ Finset.range d, eExp (((h : ℤ) * a : ℤ) / (d : ℝ))) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  by_cases hda : (d : ℤ) ∣ a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hda h)]
    have hall : ∀ h ∈ Finset.range d, eExp (((h : ℤ) * a : ℤ) / (d : ℝ)) = 1 := by
      intro h _
      rcases hda with ⟨k, hk⟩
      have heq : (((h : ℤ) * a : ℤ) : ℝ) / (d : ℝ) = (((h : ℤ) * k : ℤ) : ℝ) := by
        have : ((h : ℤ) * a : ℤ) = (d : ℤ) * ((h : ℤ) * k) := by rw [hk]; ring
        have hR : (((h : ℤ) * a : ℤ) : ℝ) = (d : ℝ) * (((h : ℤ) * k : ℤ) : ℝ) := by exact_mod_cast this
        rw [hR]; field_simp [hd_ne]
      rw [heq, eExp_int]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hda)]
    set r : ℂ := eExp ((a : ℝ) / (d : ℝ))
    have hpow : ∀ h : ℕ, eExp (((h : ℤ) * a : ℤ) / (d : ℝ)) = r ^ h := by
      intro h
      have heq : (((h : ℤ) * a : ℤ) : ℝ) / (d : ℝ) = (h : ℝ) * ((a : ℝ) / (d : ℝ)) := by
        push_cast; ring
      rw [heq, eExp_mul_nat]
    have hr_ne : r ≠ 1 := by
      intro hr1
      have hdist : distInt ((a : ℝ) / (d : ℝ)) = 0 := by
        have hge := norm_eExp_sub_one_ge ((a : ℝ) / (d : ℝ))
        have hnn := distInt_nonneg ((a : ℝ) / (d : ℝ))
        change 4 * distInt ((a : ℝ) / (d : ℝ)) ≤ ‖r - 1‖ at hge
        rw [hr1, sub_self, norm_zero] at hge
        linarith
      unfold distInt at hdist
      have heq : (a : ℝ) / (d : ℝ) = (round ((a : ℝ) / (d : ℝ)) : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hdist)
      have hmul : (a : ℝ) = (d : ℝ) * (round ((a : ℝ) / (d : ℝ)) : ℝ) := by
        have := congrArg (· * (d : ℝ)) heq
        field_simp [hd_ne] at this; linarith
      have hmulZ : a = (d : ℤ) * round ((a : ℝ) / (d : ℝ)) := by exact_mod_cast hmul
      exact hda ⟨round ((a : ℝ) / (d : ℝ)), hmulZ⟩
    have hrd : r ^ d = 1 := by
      dsimp only [r]; rw [← eExp_mul_nat]
      have : (d : ℝ) * ((a : ℝ) / (d : ℝ)) = (a : ℝ) := by field_simp [hd_ne]
      rw [this, eExp_int]
    simp_rw [hpow]
    rw [geom_sum_eq hr_ne, hrd, sub_self, zero_div]

private lemma exists_jacobi_neg_one_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    ∃ a : ℕ, a < p ∧ jacobiSym (a : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by rcases hp_odd with ⟨k, hk⟩; omega
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp_ne2)
  refine ⟨u.val, u.val_lt, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) ((u.val : ℤ) : ZMod p) = -1
  simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hu

/-- For an odd prime `p`, `∑_{x < p} (x / p) = 0`. -/
lemma sum_jacobi_prime_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ)) = 0 := by
  obtain ⟨a, ha_lt, ha_neg⟩ := exists_jacobi_neg_one_prime hp hp_odd
  have ha_ne0 : a ≠ 0 := by
    intro h0; rw [h0] at ha_neg
    have hp1 : p ≠ 1 := hp.ne_one
    simp [jacobiSym.zero_left (by omega : 1 < p)] at ha_neg
  have hcop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne0) ha_lt)).symm
  have : NeZero p := ⟨hp.ne_zero⟩
  set S : ℂ := ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ)
  have hS_shift : S = ∑ x ∈ Finset.range p, (jacobiSym (((a * x : ℕ) : ℤ)) p : ℂ) := by
    dsimp only [S]
    symm
    refine Finset.sum_bij (fun x _ => (a * x) % p)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 : Nat.ModEq p (a * x₁) (a * x₂) := heq
        have h2 : Nat.ModEq p x₁ x₂ := h1.cancel_left_of_coprime hcop.symm
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx₁),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hx₂)] at h2
        exact h2)
      (fun y hy => by
        have : Fact p.Prime := ⟨hp⟩
        have ha_z : (a : ZMod p) ≠ 0 := fun h0 => ha_ne0 (by
          have := (ZMod.natCast_eq_zero_iff a p).mp h0
          exact absurd this (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne0) ha_lt))
        set x := ((y : ZMod p) * (a : ZMod p)⁻¹).val
        refine ⟨x, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        have hmod : ((a * x : ℕ) : ZMod p) = (y : ZMod p) := by
          push_cast; dsimp only [x]; rw [ZMod.natCast_zmod_val, mul_comm (a : ZMod p), mul_assoc,
            inv_mul_cancel₀ ha_z, mul_one]
        have hval := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at hval)
      (fun x _ => by
        congr 1; apply jacobiSym_mod_congr_int
        exact ⟨((a * x) / p : ℕ), by have := Nat.div_add_mod (a * x) p; omega⟩)
  have hS_neg : S = -S := by
    calc S = ∑ x ∈ Finset.range p, (jacobiSym (((a * x : ℕ) : ℤ)) p : ℂ) := hS_shift
      _ = ∑ x ∈ Finset.range p, (jacobiSym (a : ℤ) p : ℂ) * (jacobiSym (x : ℤ) p : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      _ = (jacobiSym (a : ℤ) p : ℂ) * S := (Finset.mul_sum _ _ _).symm
      _ = -S := by rw [ha_neg]; norm_num
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hS_neg
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

private lemma sum_jacobi_eExp_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (h : ℤ) :
    (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) =
      (jacobiSym h p : ℂ) * gaussSumJacobi p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hph : (p : ℤ) ∣ h
  · have hj0 : jacobiSym h p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, ?_⟩
      have hd : p ∣ Int.gcd h p := Nat.dvd_gcd (Int.natCast_dvd.mp hph) dvd_rfl
      intro h1; rw [h1] at hd; exact hp.not_dvd_one hd
    rw [hj0, Int.cast_zero, zero_mul]
    have hall : ∀ x ∈ Finset.range p,
        (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        (jacobiSym (x : ℤ) p : ℂ) := by
      intro x _
      rcases hph with ⟨k, hk⟩
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have harg : (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ)) = ((k * (x : ℤ) : ℤ) : ℝ) := by
        have hZ : h * (x : ℤ) = (p : ℤ) * (k * (x : ℤ)) := by rw [hk]; ring
        have hR : ((h * (x : ℤ) : ℤ) : ℝ) = (p : ℝ) * ((k * (x : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
        rw [hR]; field_simp [hpR]
      rw [harg, eExp_int, mul_one]
    rw [Finset.sum_congr rfl hall, sum_jacobi_prime_eq_zero hp hp_odd]
  · set h₀ := (h : ZMod p).val
    have hh0_lt : h₀ < p := ZMod.val_lt _
    have hh0_ne0 : h₀ ≠ 0 := by
      intro h0
      have hz : (h : ZMod p) = 0 := by
        rw [← ZMod.natCast_zmod_val (h : ZMod p)]; change (h₀ : ZMod p) = 0; rw [h0]; simp
      exact hph ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hz)
    have hmod_h : (p : ℤ) ∣ (h - (h₀ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h₀]
    have hcop : Nat.Coprime h₀ p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hh0_ne0) hh0_lt)).symm
    have hsq : jacobiSym (h₀ : ℤ) p ^ 2 = 1 := by
      apply jacobiSym.sq_one; rw [Int.gcd_natCast_natCast]; exact hcop
    have hj_eq : jacobiSym h p = jacobiSym (h₀ : ℤ) p := jacobiSym_mod_congr_int hmod_h
    rw [hj_eq]
    -- Multiply LHS by (h₀ / p) and substitute y = (h₀ * x) % p
    have hmul : (jacobiSym (h₀ : ℤ) p : ℂ) *
        (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) =
        gaussSumJacobi p := by
      rw [Finset.mul_sum]
      unfold gaussSumJacobi
      refine Finset.sum_bij (fun x _ => (h₀ * x) % p)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have h1 : Nat.ModEq p (h₀ * x₁) (h₀ * x₂) := heq
          have h2 : Nat.ModEq p x₁ x₂ := h1.cancel_left_of_coprime hcop.symm
          rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx₁),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hx₂)] at h2
          exact h2)
        (fun y hy => by
          have hh_z : (h₀ : ZMod p) ≠ 0 := by
            intro h0; exact hh0_ne0 (by have := congrArg ZMod.val h0; simpa [ZMod.val_natCast_of_lt hh0_lt] using this)
          set x := ((y : ZMod p) * (h₀ : ZMod p)⁻¹).val
          refine ⟨x, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          have hmod : ((h₀ * x : ℕ) : ZMod p) = (y : ZMod p) := by
            have hx_cast : (x : ZMod p) = (y : ZMod p) * (h₀ : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
            rw [Nat.cast_mul, hx_cast]
            calc (h₀ : ZMod p) * ((y : ZMod p) * (h₀ : ZMod p)⁻¹)
                = (y : ZMod p) * ((h₀ : ZMod p) * (h₀ : ZMod p)⁻¹) := by ring
              _ = (y : ZMod p) := by rw [mul_inv_cancel₀ hh_z, mul_one]
          have hval := congrArg ZMod.val hmod
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at hval)
        (fun x _ => by
          rw [← mul_assoc, ← Int.cast_mul, ← jacobiSym.mul_left]
          have hd_hx : (p : ℤ) ∣ ((h₀ : ℤ) * (x : ℤ) - (((h₀ * x) % p : ℕ) : ℤ)) :=
            ⟨((h₀ * x) / p : ℕ), by have := Nat.div_add_mod (h₀ * x) p; omega⟩
          have hd_hh : (p : ℤ) ∣ (h * (x : ℤ) - (((h₀ * x) % p : ℕ) : ℤ)) := by
            have : h * (x : ℤ) - (((h₀ * x) % p : ℕ) : ℤ) =
                (h - (h₀ : ℤ)) * (x : ℤ) + ((h₀ : ℤ) * (x : ℤ) - (((h₀ * x) % p : ℕ) : ℤ)) := by ring
            rw [this]; exact dvd_add (dvd_mul_of_dvd_left hmod_h _) hd_hx
          rw [jacobiSym_mod_congr_int hd_hx]
          congr 1
          have he := eExp_div_mod_congr hp.ne_zero hd_hh
          simpa only [Int.cast_natCast] using he)
    have hsqC : ((jacobiSym (h₀ : ℤ) p : ℂ)) ^ 2 = 1 := by exact_mod_cast hsq
    calc (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))
        = (jacobiSym (h₀ : ℤ) p : ℂ) ^ 2 *
            (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
            rw [hsqC, one_mul]
      _ = (jacobiSym (h₀ : ℤ) p : ℂ) * ((jacobiSym (h₀ : ℤ) p : ℂ) *
            (∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) := by ring
      _ = (jacobiSym (h₀ : ℤ) p : ℂ) * gaussSumJacobi p := by rw [hmul]

/-- **Exact Gauss sum identity for all odd squarefree `d ≥ 1` and all `h : ℤ`**:
`∑_{x < d} (x / d) * e(h * x / d) = (h / d) * gaussSumJacobi d`. -/
theorem sum_jacobi_eExp_eq_mul_gaussSum {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    (h : ℤ) :
    (∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp (((h * (x : ℤ) : ℤ) : ℝ) / (d : ℝ))) =
      (jacobiSym h d : ℂ) * gaussSumJacobi d := by
  suffices hgen : ∀ (n : ℕ), 1 ≤ n → Odd n → Squarefree n →
      ∀ (k : ℤ),
        (∑ x ∈ Finset.range n, (jacobiSym (x : ℤ) n : ℂ) * eExp (((k * (x : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
          (jacobiSym k n : ℂ) * gaussSumJacobi n by
    exact hgen d hd hodd hsqf h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hodd_n hsqf_n k
    by_cases hn1 : n = 1
    · subst hn1; simp [gaussSumJacobi, eExp_zero]
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set m := n / p
      have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      have hodd_p : Odd p := hodd_n.of_dvd_nat hpn
      have hodd_m : Odd m := hodd_n.of_dvd_nat ⟨p, by rw [mul_comm]; exact hnm⟩
      have hnot_pm : ¬ p ∣ m := fun h => hp.not_isUnit (hsqf_n p (by rw [hnm]; exact mul_dvd_mul_left p h))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hsqf_m : Squarefree m := hsqf_n.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hnm⟩
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = n := hnm.symm
      -- Key multiplicative decomposition via CRT bijection x = (m * x₁ + p * x₂) % (p * m)
      have hcrt : ∀ (l : ℤ),
          (∑ x ∈ Finset.range (p * m),
              (jacobiSym (x : ℤ) (p * m) : ℂ) * eExp (((l * (x : ℤ) : ℤ) : ℝ) / ((p * m : ℕ) : ℝ))) =
            (jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
            (∑ x₁ ∈ Finset.range p, (jacobiSym (x₁ : ℤ) p : ℂ) * eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ))) *
            (∑ x₂ ∈ Finset.range m, (jacobiSym (x₂ : ℤ) m : ℂ) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ))) := by
        intro l
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m := ⟨by omega⟩
        have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero (by omega)⟩
        -- Bijection Finset.range p × Finset.range m → Finset.range (p * m) via (m * x₁ + p * x₂) % (p * m)
        have hbij : (∑ x ∈ Finset.range (p * m),
              (jacobiSym (x : ℤ) (p * m) : ℂ) * eExp (((l * (x : ℤ) : ℤ) : ℝ) / ((p * m : ℕ) : ℝ))) =
            ∑ x₁ ∈ Finset.range p, ∑ x₂ ∈ Finset.range m,
              (jacobiSym (((m * x₁ + p * x₂ : ℕ) : ℤ)) (p * m) : ℂ) *
                eExp (((l * ((m * x₁ + p * x₂ : ℕ) : ℤ) : ℤ) : ℝ) / ((p * m : ℕ) : ℝ)) := by
          symm
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun x _ => (m * x.1 + p * x.2) % (p * m))
            (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos (by omega))))
            (fun a ha b hb heq => by
              simp only [Finset.mem_product, Finset.mem_range] at ha hb
              have hmod : Nat.ModEq (p * m) (m * a.1 + p * a.2) (m * b.1 + p * b.2) := heq
              have hmp : Nat.ModEq p (m * a.1) (m * b.1) := by
                have h1 := hmod.of_dvd (dvd_mul_right p m)
                have h2 : Nat.ModEq p (m * a.1 + p * a.2) (m * a.1) := by
                  rw [Nat.ModEq, Nat.add_mul_mod_self_left]
                have h3 : Nat.ModEq p (m * b.1 + p * b.2) (m * b.1) := by
                  rw [Nat.ModEq, Nat.add_mul_mod_self_left]
                exact h2.symm.trans (h1.trans h3)
              have hmm : Nat.ModEq m (p * a.2) (p * b.2) := by
                have h1 := hmod.of_dvd (dvd_mul_left m p)
                have h2 : Nat.ModEq m (m * a.1 + p * a.2) (p * a.2) := by
                  rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_left]
                have h3 : Nat.ModEq m (m * b.1 + p * b.2) (p * b.2) := by
                  rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_left]
                exact h2.symm.trans (h1.trans h3)
              have ha1 : a.1 = b.1 := by
                have h2 := hmp.cancel_left_of_coprime hcop
                rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2; exact h2
              have ha2 : a.2 = b.2 := by
                have h2 := hmm.cancel_left_of_coprime hcop.symm
                rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at h2; exact h2
              exact Prod.ext ha1 ha2)
            (fun y hy => by
              have hylt : y < p * m := Finset.mem_range.mp hy
              -- Find (x₁, x₂) via ZMod units!
              have hm_u : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime m p).mpr hcop.symm
              have hp_u : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr hcop
              rcases hm_u with ⟨um, hum⟩
              rcases hp_u with ⟨up, hup⟩
              set x₁ : ℕ := ((y : ZMod p) * (um⁻¹ : (ZMod p)ˣ)).val
              set x₂ : ℕ := ((y : ZMod m) * (up⁻¹ : (ZMod m)ˣ)).val
              refine ⟨(x₁, x₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
                Finset.mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩
              have hmodp : ((m * x₁ + p * x₂ : ℕ) : ZMod p) = (y : ZMod p) := by
                push_cast; simp only [ZMod.natCast_self, zero_mul, add_zero]
                dsimp only [x₁]; rw [ZMod.natCast_zmod_val, ← hum]
                rw [mul_comm (um : ZMod p), mul_assoc, Units.inv_mul, mul_one]
              have hmodm : ((m * x₁ + p * x₂ : ℕ) : ZMod m) = (y : ZMod m) := by
                push_cast; simp only [ZMod.natCast_self, zero_mul, zero_add]
                dsimp only [x₂]; rw [ZMod.natCast_zmod_val, ← hup]
                rw [mul_comm (up : ZMod m), mul_assoc, Units.inv_mul, mul_one]
              have hdp : Nat.ModEq p (m * x₁ + p * x₂) y := by
                change (m * x₁ + p * x₂) % p = y % p
                rw [← ZMod.val_natCast, hmodp, ZMod.val_natCast]
              have hdm : Nat.ModEq m (m * x₁ + p * x₂) y := by
                change (m * x₁ + p * x₂) % m = y % m
                rw [← ZMod.val_natCast, hmodm, ZMod.val_natCast]
              have hboth : Nat.ModEq (p * m) (m * x₁ + p * x₂) y := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hdp, hdm⟩
              rwa [Nat.ModEq, Nat.mod_eq_of_lt hylt] at hboth)
            (fun x _ => by
              have hd : ((p * m : ℕ) : ℤ) ∣ (((m * x.1 + p * x.2 : ℕ) : ℤ) - (((m * x.1 + p * x.2) % (p * m) : ℕ) : ℤ)) :=
                ⟨((m * x.1 + p * x.2) / (p * m) : ℕ), by have := Nat.div_add_mod (m * x.1 + p * x.2) (p * m); omega⟩
              rw [jacobiSym_mod_congr_int hd]
              congr 1
              have hdl : ((p * m : ℕ) : ℤ) ∣ (l * ((m * x.1 + p * x.2 : ℕ) : ℤ) - l * (((m * x.1 + p * x.2) % (p * m) : ℕ) : ℤ)) := by
                have : l * ((m * x.1 + p * x.2 : ℕ) : ℤ) - l * (((m * x.1 + p * x.2) % (p * m) : ℕ) : ℤ) =
                    l * (((m * x.1 + p * x.2 : ℕ) : ℤ) - (((m * x.1 + p * x.2) % (p * m) : ℕ) : ℤ)) := by ring
                rw [this]; exact dvd_mul_of_dvd_right hd _
              exact eExp_div_mod_congr (mul_ne_zero hp.ne_zero (by omega)) hdl)
        rw [hbij]
        have hterm : ∀ x₁ x₂ : ℕ,
            (jacobiSym (((m * x₁ + p * x₂ : ℕ) : ℤ)) (p * m) : ℂ) *
              eExp (((l * ((m * x₁ + p * x₂ : ℕ) : ℤ) : ℤ) : ℝ) / ((p * m : ℕ) : ℝ)) =
            (jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
              ((jacobiSym (x₁ : ℤ) p : ℂ) * eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ))) *
              ((jacobiSym (x₂ : ℤ) m : ℂ) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ))) := by
          intro x₁ x₂
          rw [jacobiSym.mul_right' _ hp.ne_zero (by omega)]
          have hj1 : jacobiSym (((m * x₁ + p * x₂ : ℕ) : ℤ)) p = jacobiSym (m : ℤ) p * jacobiSym (x₁ : ℤ) p := by
            rw [← jacobiSym.mul_left]
            exact jacobiSym_mod_congr_int ⟨(x₂ : ℤ), by push_cast; ring⟩
          have hj2 : jacobiSym (((m * x₁ + p * x₂ : ℕ) : ℤ)) m = jacobiSym (p : ℤ) m * jacobiSym (x₂ : ℤ) m := by
            rw [← jacobiSym.mul_left]
            exact jacobiSym_mod_congr_int ⟨(x₁ : ℤ), by push_cast; ring⟩
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have he : eExp (((l * ((m * x₁ + p * x₂ : ℕ) : ℤ) : ℤ) : ℝ) / ((p * m : ℕ) : ℝ)) =
              eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ)) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by
            rw [← eExp_add]; congr 1; push_cast; field_simp [hpR, hmR]
          rw [hj1, hj2, he]; push_cast; ring
        simp_rw [hterm]
        calc (∑ x₁ ∈ Finset.range p, ∑ x₂ ∈ Finset.range m,
              (jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
                ((jacobiSym (x₁ : ℤ) p : ℂ) * eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ))) *
                ((jacobiSym (x₂ : ℤ) m : ℂ) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ))))
            = ∑ x₁ ∈ Finset.range p,
                ((jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
                  ((jacobiSym (x₁ : ℤ) p : ℂ) * eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ)))) *
                (∑ x₂ ∈ Finset.range m,
                  (jacobiSym (x₂ : ℤ) m : ℂ) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ))) :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ x₁ ∈ Finset.range p,
                (jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
                  ((jacobiSym (x₁ : ℤ) p : ℂ) * eExp (((l * (x₁ : ℤ) : ℤ) : ℝ) / (p : ℝ)))) *
                (∑ x₂ ∈ Finset.range m,
                  (jacobiSym (x₂ : ℤ) m : ℂ) * eExp (((l * (x₂ : ℤ) : ℤ) : ℝ) / (m : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← Finset.mul_sum]
      rw [hnm]
      have h1 := hcrt 1
      have hk := hcrt k
      have hgauss : gaussSumJacobi (p * m) =
          (jacobiSym (m : ℤ) p : ℂ) * (jacobiSym (p : ℤ) m : ℂ) *
            gaussSumJacobi p * gaussSumJacobi m := by
        unfold gaussSumJacobi
        convert h1 using 1 <;> simp
      rw [hk, sum_jacobi_eExp_prime hp hodd_p k, ih m hm_lt hm_pos hodd_m hsqf_m k,
        hgauss, jacobiSym.mul_right' _ hp.ne_zero (by omega), Int.cast_mul]
      ring

/-- Exact norm-squared of the finite Gauss sum `‖gaussSumJacobi d‖² = d` for odd squarefree `d ≥ 1`. -/
theorem norm_sq_gaussSumJacobi {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d) :
    ‖gaussSumJacobi d‖ ^ 2 = (d : ℝ) := by
  -- Evaluate S = ∑_{h < d} ‖∑_{x < d} (x/d) e(h x / d)‖² in two ways!
  set S : ℝ := ∑ h ∈ Finset.range d,
    ‖∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp (((h * x : ℤ) : ℝ) / (d : ℝ))‖ ^ 2
  have hphi_eq : (∑ x ∈ Finset.range d, ‖(jacobiSym (x : ℤ) d : ℂ)‖ ^ 2) = (Nat.totient d : ℝ) := by
    have hterm : ∀ x ∈ Finset.range d, ‖(jacobiSym (x : ℤ) d : ℂ)‖ ^ 2 =
        if Nat.Coprime x d then (1 : ℝ) else 0 := by
      intro x _
      by_cases hc : Nat.Coprime x d
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        have hsq : jacobiSym (x : ℤ) d ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd_natCast_natCast] using hc)
        have h1 : jacobiSym (x : ℤ) d = 1 ∨ jacobiSym (x : ℤ) d = -1 := sq_eq_one_iff.mp hsq
        rcases h1 with h | h <;> simp [h]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        have h0 : jacobiSym (x : ℤ) d = 0 := by
          rw [jacobiSym.eq_zero_iff]
          refine ⟨by omega, ?_⟩
          rwa [Int.gcd_natCast_natCast]
        simp [h0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext x; simp [Nat.coprime_comm]
  have hLHS : S = ‖gaussSumJacobi d‖ ^ 2 * (Nat.totient d : ℝ) := by
    dsimp only [S]
    have hterm : ∀ h ∈ Finset.range d,
        ‖∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp (((h * x : ℤ) : ℝ) / (d : ℝ))‖ ^ 2 =
        ‖gaussSumJacobi d‖ ^ 2 * ‖(jacobiSym (h : ℤ) d : ℂ)‖ ^ 2 := by
      intro h _
      have heq := sum_jacobi_eExp_eq_mul_gaussSum hd hodd hsqf (h : ℤ)
      have heq' : (∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp (((h * x : ℤ) : ℝ) / (d : ℝ))) =
          (jacobiSym (h : ℤ) d : ℂ) * gaussSumJacobi d := by
        simpa using heq
      rw [heq', norm_mul, mul_pow, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hphi_eq]
  have hRHS : (S : ℂ) = (d : ℂ) * (Nat.totient d : ℂ) := by
    dsimp only [S]
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    have hexp : ∀ h ∈ Finset.range d,
        (∑ x ∈ Finset.range d, (jacobiSym (x : ℤ) d : ℂ) * eExp (((h * x : ℤ) : ℝ) / (d : ℝ))) *
          starRingEnd ℂ (∑ y ∈ Finset.range d, (jacobiSym (y : ℤ) d : ℂ) * eExp (((h * y : ℤ) : ℝ) / (d : ℝ))) =
        ∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
          ((jacobiSym (x : ℤ) d : ℂ) * starRingEnd ℂ (jacobiSym (y : ℤ) d : ℂ)) *
            eExp (((h : ℤ) * ((x : ℤ) - (y : ℤ)) : ℤ) / (d : ℝ)) := by
      intro h _
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, ← eExp_neg]
      have he : eExp (((h * x : ℤ) : ℝ) / (d : ℝ)) * eExp (-(((h * y : ℤ) : ℝ) / (d : ℝ))) =
          eExp (((h : ℤ) * ((x : ℤ) - (y : ℤ)) : ℤ) / (d : ℝ)) := by
        rw [← eExp_add]; congr 1; push_cast; ring
      calc _ = ((jacobiSym (x : ℤ) d : ℂ) * starRingEnd ℂ (jacobiSym (y : ℤ) d : ℂ)) *
                (eExp (((h * x : ℤ) : ℝ) / (d : ℝ)) * eExp (-(((h * y : ℤ) : ℝ) / (d : ℝ)))) := by ring
        _ = _ := by rw [he]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∀ x ∈ Finset.range d,
        (∑ h ∈ Finset.range d, ∑ y ∈ Finset.range d,
          ((jacobiSym (x : ℤ) d : ℂ) * starRingEnd ℂ (jacobiSym (y : ℤ) d : ℂ)) *
            eExp (((h : ℤ) * ((x : ℤ) - (y : ℤ)) : ℤ) / (d : ℝ))) =
        (d : ℂ) * ((‖(jacobiSym (x : ℤ) d : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      intro x hx
      rw [Finset.sum_comm]
      have hinner : ∀ y ∈ Finset.range d,
          (∑ h ∈ Finset.range d,
            ((jacobiSym (x : ℤ) d : ℂ) * starRingEnd ℂ (jacobiSym (y : ℤ) d : ℂ)) *
              eExp (((h : ℤ) * ((x : ℤ) - (y : ℤ)) : ℤ) / (d : ℝ))) =
          if y = x then (d : ℂ) * ((‖(jacobiSym (x : ℤ) d : ℂ)‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro y hy
        rw [← Finset.mul_sum, sum_eExp_div_eq_ite_int hd ((x : ℤ) - (y : ℤ))]
        have hxlt : x < d := Finset.mem_range.mp hx
        have hylt : y < d := Finset.mem_range.mp hy
        have hiff : ((d : ℤ) ∣ ((x : ℤ) - (y : ℤ))) ↔ y = x := by
          constructor
          · rintro ⟨k, hk⟩
            have hk0 : k = 0 := by
              by_contra hne
              have h1 : (d : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := by
                rw [hk, abs_mul, abs_of_nonneg (by positivity)]
                have : 1 ≤ |k| := Int.one_le_abs hne; nlinarith
              have h2 : |(x : ℤ) - (y : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
              omega
            rw [hk0, mul_zero] at hk; omega
          · rintro rfl; simp
        by_cases hyx : y = x
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hyx) h),
            ite_eq_left_iff.mpr (fun h => absurd hyx h), hyx, hnorm, mul_comm]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hyx),
            ite_eq_right_iff.mpr (fun h => absurd h hyx), mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hx h)]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
    congr 1
    exact_mod_cast hphi_eq
  have hRHS_R : S = (d : ℝ) * (Nat.totient d : ℝ) := by exact_mod_cast hRHS
  have hphi_ne : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hEq : ‖gaussSumJacobi d‖ ^ 2 * (Nat.totient d : ℝ) = (d : ℝ) * (Nat.totient d : ℝ) :=
    hLHS.symm.trans hRHS_R
  exact mul_right_cancel₀ hphi_ne hEq

lemma gaussSumJacobi_ne_zero {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d) :
    gaussSumJacobi d ≠ 0 := by
  intro h0
  have h := norm_sq_gaussSumJacobi hd hodd hsqf
  rw [h0, norm_zero, zero_pow (by norm_num)] at h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  linarith

/-- Exact finite Gauss sum Fourier inversion of `(a / d)` for odd squarefree `d ≥ 1`. -/
theorem jacobiSym_eq_gaussSum_expansion {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    (a : ℤ) :
    (jacobiSym a d : ℂ) =
      (1 / gaussSumJacobi d) *
        ∑ h ∈ Finset.range d, (jacobiSym (h : ℤ) d : ℂ) * eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)) := by
  have hne := gaussSumJacobi_ne_zero hd hodd hsqf
  rw [sum_jacobi_eExp_eq_mul_gaussSum hd hodd hsqf a]
  field_simp [hne]

/-- **Finite Parseval bound for shifted Jacobi sums mod `d`**:
for any odd squarefree `d ≥ 1`, any `k : ℕ`, and any `c : ℕ → ℂ`:
`∑_{r < d} ‖∑_{t < d} c t * ((r + k t) / d)‖² ≤ d * gcd(k, d) * ∑_{t < d} ‖c t‖²`. -/
theorem parseval_jacobi_shift {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    (k : ℕ) (c : ℕ → ℂ) :
    (∑ r ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)‖ ^ 2) ≤
      (d : ℝ) * (Nat.gcd k d : ℝ) * ∑ t ∈ Finset.range d, ‖c t‖ ^ 2 := by
  -- Expand ((r + k * t) / d) via jacobiSym_eq_gaussSum_expansion, then apply finite Parseval in r!
  set τ := gaussSumJacobi d
  have hτ_sq : ‖τ‖ ^ 2 = (d : ℝ) := norm_sq_gaussSumJacobi hd hodd hsqf
  have hτ_ne : τ ≠ 0 := gaussSumJacobi_ne_zero hd hodd hsqf
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set B : ℕ → ℂ := fun m =>
    (jacobiSym (m : ℤ) d : ℂ) * ∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))
  have hrew : ∀ r : ℕ,
      (∑ t ∈ Finset.range d, c t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)) =
      (1 / τ) * ∑ m ∈ Finset.range d, B m * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) := by
    intro r
    have h1 : ∀ t ∈ Finset.range d,
        c t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ) =
        (1 / τ) * ∑ m ∈ Finset.range d,
          (jacobiSym (m : ℤ) d : ℂ) * (c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))) *
            eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) := by
      intro t _
      rw [jacobiSym_eq_gaussSum_expansion hd hodd hsqf ((r + k * t : ℕ) : ℤ),
        ← mul_assoc, mul_comm (c t) (1 / τ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : eExp ((((r + k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) =
          eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) := by
        rw [← eExp_add]; congr 1; push_cast; ring
      rw [he]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [B]
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Finite Parseval on ∑_{r < d} ‖∑_{m < d} B m * e(r m / d)‖² = d * ∑_{m < d} ‖B m‖²
  have hparseval : (∑ r ∈ Finset.range d, ‖∑ m ∈ Finset.range d, B m * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2) =
      (d : ℝ) * ∑ m ∈ Finset.range d, ‖B m‖ ^ 2 := by
    have hC : ((∑ r ∈ Finset.range d, ‖∑ m ∈ Finset.range d, B m * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ((d : ℝ) * ∑ m ∈ Finset.range d, ‖B m‖ ^ 2 : ℂ) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
      simp_rw [hnorm]
      have hexp : ∀ r ∈ Finset.range d,
          (∑ m ∈ Finset.range d, B m * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))) *
            starRingEnd ℂ (∑ n ∈ Finset.range d, B n * eExp (((r : ℤ) * (n : ℤ) : ℤ) / (d : ℝ))) =
          ∑ m ∈ Finset.range d, ∑ n ∈ Finset.range d,
            (B m * starRingEnd ℂ (B n)) * eExp (((r : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (d : ℝ)) := by
        intro r _
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, ← eExp_neg]
        have he : eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) * eExp (-(((r : ℤ) * (n : ℤ) : ℤ) / (d : ℝ))) =
            eExp (((r : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (d : ℝ)) := by
          rw [← eExp_add]; congr 1; push_cast; ring
        calc _ = (B m * starRingEnd ℂ (B n)) *
                  (eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) * eExp (-(((r : ℤ) * (n : ℤ) : ℤ) / (d : ℝ)))) := by ring
          _ = _ := by rw [he]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hswap : ∀ m ∈ Finset.range d,
          (∑ r ∈ Finset.range d, ∑ n ∈ Finset.range d,
            (B m * starRingEnd ℂ (B n)) * eExp (((r : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (d : ℝ))) =
          (d : ℂ) * (B m * starRingEnd ℂ (B m)) := by
        intro m hm
        rw [Finset.sum_comm]
        have hinner : ∀ n ∈ Finset.range d,
            (∑ r ∈ Finset.range d,
              (B m * starRingEnd ℂ (B n)) * eExp (((r : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (d : ℝ))) =
            if n = m then (d : ℂ) * (B m * starRingEnd ℂ (B m)) else 0 := by
          intro n hn
          rw [← Finset.mul_sum, sum_eExp_div_eq_ite_int hd ((m : ℤ) - (n : ℤ))]
          have hmlt : m < d := Finset.mem_range.mp hm
          have hnlt : n < d := Finset.mem_range.mp hn
          have hiff : ((d : ℤ) ∣ ((m : ℤ) - (n : ℤ))) ↔ n = m := by
            constructor
            · rintro ⟨q, hq⟩
              have hq0 : q = 0 := by
                by_contra hne
                have h1 : (d : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := by
                  rw [hq, abs_mul, abs_of_nonneg (by positivity)]
                  have : 1 ≤ |q| := Int.one_le_abs hne; nlinarith
                have h2 : |(m : ℤ) - (n : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
                omega
              rw [hq0, mul_zero] at hq; omega
            · rintro rfl; simp
          by_cases hnm : n = m
          · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hnm) h),
              ite_eq_left_iff.mpr (fun h => absurd hnm h), hnm, mul_comm]
          · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hnm),
              ite_eq_right_iff.mpr (fun h => absurd h hnm), mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hm h)]
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
    exact_mod_cast hC
  -- Step 1: Drop |(m / d)| ≤ 1 from B m
  have hstep1 : (∑ r ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)‖ ^ 2) =
      ∑ m ∈ Finset.range d, ‖B m‖ ^ 2 := by
    have h1 : ∀ r ∈ Finset.range d,
        ‖∑ t ∈ Finset.range d, c t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)‖ ^ 2 =
        (1 / ‖τ‖ ^ 2) * ‖∑ m ∈ Finset.range d, B m * eExp (((r : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2 := by
      intro r _
      rw [hrew r, norm_mul, norm_div, norm_one, mul_pow, one_div, inv_pow, one_div]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hparseval, hτ_sq]
    field_simp [hd_pos.ne']
  have hdrop : (∑ m ∈ Finset.range d, ‖B m‖ ^ 2) ≤
      ∑ m ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp only [B]
    rw [norm_mul, mul_pow]
    have hj_le : ‖(jacobiSym (m : ℤ) d : ℂ)‖ ^ 2 ≤ 1 := by
      rcases jacobiSym.trichotomy (m : ℤ) d with h | h | h <;> simp [h]
    calc _ ≤ 1 * ‖∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hj_le (sq_nonneg _)
      _ = _ := one_mul _
  -- Step 2: Evaluate ∑_{m < d} ‖∑_{t < d} c t * e(k t m / d)‖² = d * ∑_{t₁, t₂ : d | k (t₁ - t₂)} c(t₁) \overline{c(t₂)}
  -- ≤ d * gcd(k, d) * ∑_{t < d} ‖c t‖² by Cauchy-Schwarz on the fibers of t mod (d / g)!
  set g := Nat.gcd k d
  set d' := d / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right k (by omega)
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k d)).symm
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k d)) (by omega)
  have hstep2 : (∑ m ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2) ≤
      (d : ℝ) * (g : ℝ) * ∑ t ∈ Finset.range d, ‖c t‖ ^ 2 := by
    have hfib : (∑ m ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2) =
        (d : ℝ) * ∑ r₀ ∈ Finset.range d', ‖∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), c t‖ ^ 2 := by
      have hC : ((∑ m ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c t * eExp ((((k * t : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ((d : ℝ) * ∑ r₀ ∈ Finset.range d', ‖∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), c t‖ ^ 2 : ℂ) := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
        simp_rw [hnorm]
        have hexp : ∀ m ∈ Finset.range d,
            (∑ t₁ ∈ Finset.range d, c t₁ * eExp ((((k * t₁ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))) *
              starRingEnd ℂ (∑ t₂ ∈ Finset.range d, c t₂ * eExp ((((k * t₂ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))) =
            ∑ t₁ ∈ Finset.range d, ∑ t₂ ∈ Finset.range d,
              (c t₁ * starRingEnd ℂ (c t₂)) * eExp (((m : ℤ) * ((k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) : ℤ) / (d : ℝ)) := by
          intro m _
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          rw [map_mul, ← eExp_neg]
          have he : eExp ((((k * t₁ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) *
              eExp (-((((k * t₂ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ))) =
              eExp (((m : ℤ) * ((k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) : ℤ) / (d : ℝ)) := by
            rw [← eExp_add]; congr 1; push_cast; ring
          calc _ = (c t₁ * starRingEnd ℂ (c t₂)) *
                    (eExp ((((k * t₁ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)) *
                      eExp (-((((k * t₂ : ℕ) : ℤ) * (m : ℤ) : ℤ) / (d : ℝ)))) := by ring
            _ = _ := by rw [he]
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        have hswap : ∀ t₁ ∈ Finset.range d,
            (∑ m ∈ Finset.range d, ∑ t₂ ∈ Finset.range d,
              (c t₁ * starRingEnd ℂ (c t₂)) * eExp (((m : ℤ) * ((k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) : ℤ) / (d : ℝ))) =
            (d : ℂ) * ∑ t₂ ∈ (Finset.range d).filter (fun t₂ => t₂ % d' = t₁ % d'),
              c t₁ * starRingEnd ℂ (c t₂) := by
          intro t₁ _
          rw [Finset.sum_comm]
          have hiff : ∀ t₂ : ℕ, ((d : ℤ) ∣ (k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) ↔ t₂ % d' = t₁ % d' := by
            intro t₂
            set k' := k / g
            have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k d)).symm
            have hcop_kd' : Nat.Coprime k' d' := by
              have h1 : g * Nat.gcd k' d' = g * 1 := by
                rw [← Nat.gcd_mul_left, ← hk_eq, ← hd_eq, mul_one]
              exact Nat.eq_of_mul_eq_mul_left (by omega) h1
            have hstep : ((d : ℤ) ∣ (k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) ↔ ((d' : ℤ) ∣ (k' : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) := by
              rw [hd_eq, hk_eq, Nat.cast_mul, Nat.cast_mul, mul_assoc]
              exact mul_dvd_mul_iff_left (by exact_mod_cast (by omega : g ≠ 0))
            rw [hstep]
            have hstep2 : ((d' : ℤ) ∣ (k' : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) ↔ ((d' : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ))) := by
              constructor
              · intro h
                exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_kd'.symm)).dvd_of_dvd_mul_left h
              · intro h; exact dvd_mul_of_dvd_right h _
            rw [hstep2]
            constructor
            · intro h
              have h0 : ((t₁ : ℤ) - (t₂ : ℤ)) % (d' : ℤ) = 0 := Int.emod_eq_zero_of_dvd h
              have h1 : (t₁ : ℤ) % (d' : ℤ) = (t₂ : ℤ) % (d' : ℤ) :=
                Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
              have h2 : ((t₁ % d' : ℕ) : ℤ) = ((t₂ % d' : ℕ) : ℤ) := by
                rwa [Int.natCast_emod, Int.natCast_emod]
              exact (Nat.cast_inj.mp h2).symm
            · intro heq
              refine Int.dvd_of_emod_eq_zero ?_
              have h1 : (t₁ : ℤ) % (d' : ℤ) = (t₂ : ℤ) % (d' : ℤ) := by
                rw [← Int.natCast_emod, ← Int.natCast_emod, heq]
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
          have hinner : ∀ t₂ ∈ Finset.range d,
              (∑ m ∈ Finset.range d,
                (c t₁ * starRingEnd ℂ (c t₂)) * eExp (((m : ℤ) * ((k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ))) : ℤ) / (d : ℝ))) =
              if t₂ % d' = t₁ % d' then (d : ℂ) * (c t₁ * starRingEnd ℂ (c t₂)) else 0 := by
            intro t₂ _
            rw [← Finset.mul_sum, sum_eExp_div_eq_ite_int hd ((k : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)))]
            by_cases hmod : t₂ % d' = t₁ % d'
            · rw [ite_eq_left_iff.mpr (fun h => absurd ((hiff t₂).mpr hmod) h),
                ite_eq_left_iff.mpr (fun h => absurd hmod h), mul_comm]
            · rw [ite_eq_right_iff.mpr (fun h => absurd ((hiff t₂).mp h) hmod),
                ite_eq_right_iff.mpr (fun h => absurd h hmod), mul_zero]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
        congr 1
        -- Group t₁ ∈ range d by fiber r₀ = t₁ % d' ∈ range d'
        have hpart : (∑ t₁ ∈ Finset.range d, ∑ t₂ ∈ (Finset.range d).filter (fun t₂ => t₂ % d' = t₁ % d'),
            c t₁ * starRingEnd ℂ (c t₂)) =
            ∑ r₀ ∈ Finset.range d',
              (∑ t₁ ∈ (Finset.range d).filter (fun t₁ => t₁ % d' = r₀), c t₁) *
                starRingEnd ℂ (∑ t₂ ∈ (Finset.range d).filter (fun t₂ => t₂ % d' = r₀), c t₂) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t % d') (t := Finset.range d')
            (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega)))]
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
          have hr1 : t₁ % d' = r₀ := (Finset.mem_filter.mp ht₁).2
          rw [hr1]
        exact hpart
      exact_mod_cast hC
    rw [hfib]
    have hcs : ∀ r₀ ∈ Finset.range d',
        ‖∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), c t‖ ^ 2 ≤
        (g : ℝ) * ∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), ‖c t‖ ^ 2 := by
      intro r₀ hr₀
      set F := (Finset.range d).filter (fun t => t % d' = r₀)
      have hcard_F : F.card ≤ g := by
        have hsub : F ⊆ (Finset.range g).image (fun q => q * d' + r₀) := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht_r, ht_m⟩
          have ht_lt : t < g * d' := hd_eq ▸ Finset.mem_range.mp ht_r
          refine Finset.mem_image.mpr ⟨t / d', Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), ?_⟩
          have := Nat.div_add_mod t d'
          rw [ht_m] at this; linarith
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      calc ‖∑ t ∈ F, c t‖ ^ 2
          ≤ (∑ t ∈ F, ‖c t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F c) 2
        _ = (∑ t ∈ F, (1 : ℝ) * ‖c t‖) ^ 2 := by simp
        _ ≤ (∑ _t ∈ F, (1 : ℝ) ^ 2) * (∑ t ∈ F, ‖c t‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq F _ _
        _ = (F.card : ℝ) * ∑ t ∈ F, ‖c t‖ ^ 2 := by simp
        _ ≤ (g : ℝ) * ∑ t ∈ F, ‖c t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (d : ℝ) * ∑ r₀ ∈ Finset.range d', ‖∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), c t‖ ^ 2
        ≤ (d : ℝ) * ∑ r₀ ∈ Finset.range d', (g : ℝ) * ∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), ‖c t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs) hd_pos.le
      _ = (d : ℝ) * (g : ℝ) * ∑ r₀ ∈ Finset.range d', ∑ t ∈ (Finset.range d).filter (fun t => t % d' = r₀), ‖c t‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = (d : ℝ) * (g : ℝ) * ∑ t ∈ Finset.range d, ‖c t‖ ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (g := fun t => t % d') (t := Finset.range d')
            (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega))) _
  linarith [hstep1, hdrop, hstep2]

end FiniteGaussSum

section DirectLatticeBound

/-- Reindexing a sum over `Finset.range d` by integer translation `h ↦ ((h - s) % d).toNat`. -/
private lemma sum_range_shift_int {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 1 ≤ d) (s : ℤ)
    (f : ℕ → α) :
    (∑ h ∈ Finset.range d, f ((((h : ℤ) - s) % (d : ℤ)).toNat)) = ∑ r ∈ Finset.range d, f r := by
  refine Finset.sum_bij (fun h _ => (((h : ℤ) - s) % (d : ℤ)).toNat)
    (fun h _ => Finset.mem_range.mpr (by
      have h1 := Int.emod_lt_of_pos ((h : ℤ) - s) (by omega : (0 : ℤ) < d)
      have h2 := Int.emod_nonneg ((h : ℤ) - s) (by omega : (d : ℤ) ≠ 0)
      omega))
    (fun h₁ hh₁ h₂ hh₂ heq => by
      have h1lt : h₁ < d := Finset.mem_range.mp hh₁
      have h2lt : h₂ < d := Finset.mem_range.mp hh₂
      have hz : ((h₁ : ℤ) - s) % (d : ℤ) = ((h₂ : ℤ) - s) % (d : ℤ) := by
        have hto : ((((h₁ : ℤ) - s) % (d : ℤ)).toNat : ℤ) =
            ((((h₂ : ℤ) - s) % (d : ℤ)).toNat : ℤ) := by exact_mod_cast heq
        rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at hto
      have hdiff : ((h₁ : ℤ) - (h₂ : ℤ)) % (d : ℤ) = 0 := by
        have hsub : ((h₁ : ℤ) - s) - ((h₂ : ℤ) - s) = (h₁ : ℤ) - (h₂ : ℤ) := by ring
        rw [← hsub]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
      rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        have ha : (d : ℤ) ≤ |(h₁ : ℤ) - (h₂ : ℤ)| := by
          rw [hq, abs_mul, abs_of_nonneg (by positivity)]
          have : 1 ≤ |q| := Int.one_le_abs hne; nlinarith
        have hb : |(h₁ : ℤ) - (h₂ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hq0, mul_zero] at hq; omega)
    (fun r hr => by
      have hrlt : r < d := Finset.mem_range.mp hr
      set h := (((r : ℤ) + s) % (d : ℤ)).toNat
      have hhlt : h < d := by
        have h1 := Int.emod_lt_of_pos ((r : ℤ) + s) (by omega : (0 : ℤ) < d)
        have h2 := Int.emod_nonneg ((r : ℤ) + s) (by omega : (d : ℤ) ≠ 0)
        omega
      refine ⟨h, Finset.mem_range.mpr hhlt, ?_⟩
      have hto : (h : ℤ) = ((r : ℤ) + s) % (d : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hdiv : (d : ℤ) ∣ (((h : ℤ) - s) - (r : ℤ)) := by
        rw [hto]
        refine ⟨-(((r : ℤ) + s) / (d : ℤ)), ?_⟩
        have := Int.mul_ediv_add_emod ((r : ℤ) + s) (d : ℤ); linarith
      rcases hdiv with ⟨q, hq⟩
      have heq : (h : ℤ) - s = (r : ℤ) + (d : ℤ) * q := by linarith
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast r)
    (fun _ _ => rfl)

/-- 1D geometric series sum bound over `Finset.range d` for a coprime step `q₀`:
`∑_{r < d} ‖∑_{i < L} e(q₀ * r * i / d)‖ ≤ L + d * (log d + 2)`. -/
lemma sum_geom_eExp_range_le {d q₀ : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime q₀ d) (L : ℕ) :
    (∑ r ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) ≤
      (L : ℝ) + (d : ℝ) * (Real.log (d : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  -- Reindex u = (q₀ * r) % d (bijection on Finset.range d)
  have hbij : (∑ r ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) =
      ∑ u ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((u : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖ := by
    have : NeZero d := ⟨by omega⟩
    refine Finset.sum_bij (fun r _ => (q₀ * r) % d)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (fun r₁ hr₁ r₂ hr₂ heq => by
        have h1 : Nat.ModEq d (q₀ * r₁) (q₀ * r₂) := heq
        have h2 : Nat.ModEq d r₁ r₂ := h1.cancel_left_of_coprime hcop.symm
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at h2
        exact h2)
      (fun y hy => by
        have hqu : IsUnit (q₀ : ZMod d) := (ZMod.isUnit_iff_coprime q₀ d).mpr hcop
        rcases hqu with ⟨u, hu⟩
        set r := ((y : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val
        refine ⟨r, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        have hmod : ((q₀ * r : ℕ) : ZMod d) = (y : ZMod d) := by
          push_cast; dsimp only [r]; rw [ZMod.natCast_zmod_val, ← hu, mul_comm (u : ZMod d),
            mul_assoc, Units.inv_mul, mul_one]
        have hval := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at hval)
      (fun r _ => by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hd_mul : (d : ℤ) ∣ ((q₀ : ℤ) * (r : ℤ) * (i : ℤ) - (((q₀ * r) % d : ℕ) : ℤ) * (i : ℤ)) := by
          have h0 : (d : ℤ) ∣ ((q₀ : ℤ) * (r : ℤ) - (((q₀ * r) % d : ℕ) : ℤ)) :=
            ⟨((q₀ * r) / d : ℕ), by have := Nat.div_add_mod (q₀ * r) d; omega⟩
          have : (q₀ : ℤ) * (r : ℤ) * (i : ℤ) - (((q₀ * r) % d : ℕ) : ℤ) * (i : ℤ) =
              ((q₀ : ℤ) * (r : ℤ) - (((q₀ * r) % d : ℕ) : ℤ)) * (i : ℤ) := by ring
          rw [this]; exact dvd_mul_of_dvd_left h0 _
        exact eExp_div_mod_congr (by omega) hd_mul)
  rw [hbij]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Int.cast_zero,
      zero_div, eExp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast, Nat.cast_one, Real.log_one, zero_add]
    linarith
  have hd2 : 2 ≤ d := by omega
  have hsplit : (∑ u ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((u : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) =
      (L : ℝ) + ∑ u ∈ Finset.Ico 1 d, ‖∑ i ∈ Finset.range L, eExp (((u : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖ := by
    have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    simp [eExp_zero]
  rw [hsplit]
  have hterm : ∀ u ∈ Finset.Ico 1 d,
      ‖∑ i ∈ Finset.range L, eExp (((u : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖ ≤
      (d : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ)) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
    have hu2 : u < d := (Finset.mem_Ico.mp hu).2
    set θ : ℝ := (u : ℝ) / (d : ℝ)
    have hdist_ge : ((min u (d - u) : ℕ) : ℝ) / (d : ℝ) ≤ distInt θ := by
      unfold distInt
      set m : ℤ := round θ
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hu2)
      by_cases hm0 : m ≤ 0
      · have hm0R : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        calc ((min u (d - u) : ℕ) : ℝ) / (d : ℝ)
            ≤ (u : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast min_le_left u (d - u)) hd_pos.le
          _ ≤ θ - (m : ℝ) := by linarith
          _ ≤ |θ - (m : ℝ)| := le_abs_self _
      · have hm1 : 1 ≤ m := by omega
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hdu : ((d - u : ℕ) : ℝ) / (d : ℝ) = 1 - θ := by
          dsimp only [θ]; rw [Nat.cast_sub hu2.le]; field_simp [hd_pos.ne']
        calc ((min u (d - u) : ℕ) : ℝ) / (d : ℝ)
            ≤ ((d - u : ℕ) : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast min_le_right u (d - u)) hd_pos.le
          _ = 1 - θ := hdu
          _ ≤ (m : ℝ) - θ := by linarith
          _ = -(θ - (m : ℝ)) := by ring
          _ ≤ |θ - (m : ℝ)| := neg_le_abs _
    have hmin_pos : (0 : ℝ) < ((min u (d - u) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < min u (d - u))
    have hdist_pos : 0 < distInt θ := lt_of_lt_of_le (div_pos hmin_pos hd_pos) hdist_ge
    have hnorm_sub : 4 * distInt θ ≤ ‖eExp θ - 1‖ := norm_eExp_sub_one_ge θ
    have hr_ne : eExp θ ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at hnorm_sub; linarith
    have hpow : ∀ i : ℕ, eExp (((u : ℤ) * (i : ℤ) : ℤ) / (d : ℝ)) = (eExp θ) ^ i := by
      intro i; rw [← eExp_mul_nat]; congr 1; dsimp only [θ]; push_cast; ring
    simp_rw [hpow]
    rw [geom_sum_eq hr_ne, norm_div]
    have hnum : ‖(eExp θ) ^ L - 1‖ ≤ 2 := by
      calc ‖(eExp θ) ^ L - 1‖ ≤ ‖(eExp θ) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖eExp θ‖ ^ L + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [eExp_norm, one_pow]; norm_num
    calc ‖(eExp θ) ^ L - 1‖ / ‖eExp θ - 1‖
        ≤ 2 / (4 * distInt θ) := div_le_div₀ (by norm_num) hnum (by positivity) hnorm_sub
      _ ≤ 2 / (4 * (((min u (d - u) : ℕ) : ℝ) / (d : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hdist_ge (by norm_num))
      _ = (d : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ)) := by field_simp [hd_pos.ne', hmin_pos.ne']; ring
  have hsum_inv := sum_inv_two_min_le hd2
  have hbound : (∑ u ∈ Finset.Ico 1 d, (d : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ))) ≤
      (d : ℝ) * (Real.log (d : ℝ) + 2) := by
    have heq : (∑ u ∈ Finset.Ico 1 d, (d : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ))) =
        (d : ℝ) * ∑ u ∈ Finset.Ico 1 d, (1 : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hle : (∑ u ∈ Finset.Ico 1 d, (1 : ℝ) / (2 * ((min u (d - u) : ℕ) : ℝ))) ≤ Real.log (d : ℝ) + 2 := by
      have hIco : Finset.Ico 1 d = Finset.Icc 1 (d - 1) := by ext u; simp; omega
      rw [hIco]
      linarith [hsum_inv]
    exact mul_le_mul_of_nonneg_left hle hd_pos.le
  linarith [Finset.sum_le_sum hterm, hbound]

/-- Nonzero-frequency 1D geometric series sum bound over `Finset.Ico 1 d` for a coprime step `q₀`:
`∑_{r ∈ Ico 1 d} ‖∑_{i < L} e(q₀ * r * i / d)‖ ≤ d * (log d + 2)`. -/
lemma sum_geom_eExp_Ico_le {d q₀ : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime q₀ d) (L : ℕ) :
    (∑ r ∈ Finset.Ico 1 d, ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) ≤
      (d : ℝ) * (Real.log (d : ℝ) + 2) := by
  have hfull := sum_geom_eExp_range_le hd hcop L
  have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hfull
  simp only [Nat.cast_zero, mul_zero, zero_mul, Int.cast_zero, zero_div, eExp_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast] at hfull
  linarith

private lemma sum4_swap {α : Type*} [AddCommMonoid α] {ι₁ ι₂ ι₃ ι₄ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃) (s₄ : Finset ι₄)
    (F : ι₁ → ι₂ → ι₃ → ι₄ → α) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ h ∈ s₄, F i j k h) =
      ∑ k ∈ s₃, ∑ h ∈ s₄, ∑ i ∈ s₁, ∑ j ∈ s₂, F i j k h := by
  calc (∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ h ∈ s₄, F i j k h)
      = ∑ i ∈ s₁, ∑ k ∈ s₃, ∑ h ∈ s₄, ∑ j ∈ s₂, F i j k h := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ s₃, ∑ i ∈ s₁, ∑ h ∈ s₄, ∑ j ∈ s₂, F i j k h := Finset.sum_comm
    _ = ∑ k ∈ s₃, ∑ h ∈ s₄, ∑ i ∈ s₁, ∑ j ∈ s₂, F i j k h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Exact finite Fourier expansion** of the 2D lattice Jacobi sum mod `d`. -/
lemma direct_jacobi_line_sum_eq {d q₀ : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    (t : ℕ) (a₀ b₀ : ℤ) (L_a L_b : ℕ) :
    (∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
        if (d : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ)))
        then (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d : ℂ) else 0) =
      (1 / ((d : ℂ) * gaussSumJacobi d)) *
        ∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d,
          (jacobiSym (h : ℤ) d : ℂ) *
            eExp (((k : ℤ) * (b₀ - (t : ℤ) * a₀) + (h : ℤ) * a₀ : ℤ) / (d : ℝ)) *
            (∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ))) *
            (∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))) := by
  have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set τ := gaussSumJacobi d
  let F : ℕ → ℕ → ℕ → ℕ → ℂ := fun i j k h =>
    (jacobiSym (h : ℤ) d : ℂ) *
      eExp (((k : ℤ) * (b₀ - (t : ℤ) * a₀) + (h : ℤ) * a₀ : ℤ) / (d : ℝ)) *
      eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ)) *
      eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))
  have hterm : ∀ i ∈ Finset.range L_a, ∀ j ∈ Finset.range L_b,
      (if (d : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ)))
        then (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d : ℂ) else 0) =
      (1 / ((d : ℂ) * τ)) * ∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d, F i j k h := by
    intro i _ j _
    set A : ℤ := a₀ + (q₀ : ℤ) * (i : ℤ)
    set D : ℤ := (b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * A
    have h1 : (if (d : ℤ) ∣ D then (jacobiSym A d : ℂ) else 0) =
        ((1 / (d : ℂ)) * ∑ k ∈ Finset.range d, eExp (((k : ℤ) * D : ℤ) / (d : ℝ))) *
          ((1 / τ) * ∑ h ∈ Finset.range d, (jacobiSym (h : ℤ) d : ℂ) * eExp (((A * (h : ℤ) : ℤ) : ℝ) / (d : ℝ))) := by
      rw [sum_eExp_div_eq_ite_int hd D, ← jacobiSym_eq_gaussSum_expansion hd hodd hsqf A]
      by_cases hD : (d : ℤ) ∣ D
      · rw [ite_eq_left_iff.mpr (fun h => absurd hD h), ite_eq_left_iff.mpr (fun h => absurd hD h)]
        field_simp [hdC_ne]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hD), ite_eq_right_iff.mpr (fun h => absurd h hD)]
        simp
    rw [h1]
    have hsum_p := Finset.sum_mul_sum (Finset.range d) (Finset.range d)
      (fun k => eExp (((k : ℤ) * D : ℤ) / (d : ℝ)))
      (fun h => (jacobiSym (h : ℤ) d : ℂ) * eExp (((A * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)))
    calc _ = (1 / ((d : ℂ) * τ)) * ((∑ k ∈ Finset.range d, eExp (((k : ℤ) * D : ℤ) / (d : ℝ))) *
              (∑ h ∈ Finset.range d, (jacobiSym (h : ℤ) d : ℂ) * eExp (((A * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)))) := by ring
      _ = (1 / ((d : ℂ) * τ)) * ∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d,
            eExp (((k : ℤ) * D : ℤ) / (d : ℝ)) *
              ((jacobiSym (h : ℤ) d : ℂ) * eExp (((A * (h : ℤ) : ℤ) : ℝ) / (d : ℝ))) := by rw [hsum_p]
      _ = (1 / ((d : ℂ) * τ)) * ∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d, F i j k h := by
            congr 1; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
            have he : eExp (((k : ℤ) * D : ℤ) / (d : ℝ)) * eExp (((A * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)) =
                eExp (((k : ℤ) * (b₀ - (t : ℤ) * a₀) + (h : ℤ) * a₀ : ℤ) / (d : ℝ)) *
                  eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ)) *
                  eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ)) := by
              rw [← eExp_add, ← eExp_add, ← eExp_add]; congr 1
              dsimp only [A, D]; push_cast; ring
            dsimp only [F]; linear_combination (jacobiSym (h : ℤ) d : ℂ) * he
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  dsimp only [F]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]

private lemma sum_shift_geom_eExp_eq {d q₀ : ℕ} (hd : 1 ≤ d) (L : ℕ) (s : ℤ) :
    (∑ h ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * ((h : ℤ) - s) * (i : ℤ) : ℤ) / (d : ℝ))‖) =
      ∑ r ∈ Finset.range d, ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖ := by
  let g : ℕ → ℝ := fun r => ‖∑ i ∈ Finset.range L, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖
  change _ = ∑ r ∈ Finset.range d, g r
  rw [← sum_range_shift_int hd s g]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only [g]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hto : ((((h : ℤ) - s) % (d : ℤ)).toNat : ℤ) = ((h : ℤ) - s) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hd0 : (d : ℤ) ∣ (((h : ℤ) - s) - ((((h : ℤ) - s) % (d : ℤ)).toNat : ℤ)) := by
    rw [hto]; refine ⟨((h : ℤ) - s) / (d : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod ((h : ℤ) - s) (d : ℤ); linarith
  have hd_i : (d : ℤ) ∣ ((q₀ : ℤ) * ((h : ℤ) - s) * (i : ℤ) -
      (q₀ : ℤ) * ((((h : ℤ) - s) % (d : ℤ)).toNat : ℤ) * (i : ℤ)) := by
    have : (q₀ : ℤ) * ((h : ℤ) - s) * (i : ℤ) -
        (q₀ : ℤ) * ((((h : ℤ) - s) % (d : ℤ)).toNat : ℤ) * (i : ℤ) =
        (q₀ : ℤ) * (i : ℤ) * (((h : ℤ) - s) - ((((h : ℤ) - s) % (d : ℤ)).toNat : ℤ)) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hd0 _
  exact eExp_div_mod_congr (by omega) hd_i

/-- **Sharp Direct 2D Lattice Jacobi Sum Bound for `d ≥ 2`** (dropping the vanishing `h = 0` term
when `k = 0`): for any odd squarefree `d ≥ 2`, `Nat.Coprime q₀ d`, `t : ℕ`, `a₀ b₀ : ℤ`, `L_a L_b : ℕ`:
`‖∑_{i < L_a} ∑_{j < L_b} [d ∣ (b₀ + q₀ j - t (a₀ + q₀ i))] (a₀ + q₀ i / d)‖`
`≤ ((L_a + L_b) * (log d + 2)) / √d + √d * (log d + 2)²`. -/
theorem direct_jacobi_line_sum_ge2_le {d q₀ : ℕ} (hd : 2 ≤ d) (hodd : Odd d) (hsqf : Squarefree d)
    (hcop : Nat.Coprime q₀ d) (t : ℕ) (a₀ b₀ : ℤ) (L_a L_b : ℕ) :
    ‖∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
        if (d : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ)))
        then (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d : ℂ) else 0‖ ≤
      ((L_a : ℝ) + (L_b : ℝ)) * (Real.log (d : ℝ) + 2) / Real.sqrt (d : ℝ) +
        Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hτ_norm : ‖gaussSumJacobi d‖ = Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_gaussSumJacobi hd1 hodd hsqf]
  rw [direct_jacobi_line_sum_eq hd1 hodd hsqf t a₀ b₀ L_a L_b,
    norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, hτ_norm, one_div, inv_mul_eq_div]
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  set S_inner : ℕ → ℕ → ℂ := fun k h =>
    (jacobiSym (h : ℤ) d : ℂ) *
      eExp (((k : ℤ) * (b₀ - (t : ℤ) * a₀) + (h : ℤ) * a₀ : ℤ) / (d : ℝ)) *
      (∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ))) *
      (∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ)))
  have hnorm_term : ∀ k h : ℕ,
      ‖S_inner k h‖ ≤
        ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ))‖ *
        ‖∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))‖ := by
    intro k h
    dsimp only [S_inner]
    rw [norm_mul, norm_mul, norm_mul, eExp_norm, mul_one]
    have hj1 : ‖(jacobiSym (h : ℤ) d : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (h : ℤ) d with hj | hj | hj <;> simp [hj]
    calc _ ≤ 1 * ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * ((h : ℤ) - (k : ℤ) * (t : ℤ)) * (i : ℤ) : ℤ) / (d : ℝ))‖ *
            ‖∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))‖ := by gcongr
      _ = _ := by ring
  -- Split outer sum k ∈ range d into k = 0 and k ∈ Ico 1 d
  have hk0 : ‖∑ h ∈ Finset.range d, S_inner 0 h‖ ≤ (L_b : ℝ) * ((d : ℝ) * (Real.log (d : ℝ) + 2)) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    have h00 : S_inner 0 0 = 0 := by
      dsimp only [S_inner]
      rw [Nat.cast_zero, jacobiSym.zero_left (by omega : 1 < d), Int.cast_zero, zero_mul, zero_mul, zero_mul]
    rw [h00, zero_add]
    calc ‖∑ h ∈ Finset.Ico 1 d, S_inner 0 h‖
        ≤ ∑ h ∈ Finset.Ico 1 d, ‖S_inner 0 h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Ico 1 d,
            ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * (h : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖ * (L_b : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have h1 := hnorm_term 0 h
          simpa [eExp_zero] using h1
      _ = (∑ h ∈ Finset.Ico 1 d,
            ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * (h : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) * (L_b : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((d : ℝ) * (Real.log (d : ℝ) + 2)) * (L_b : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_geom_eExp_Ico_le hd1 hcop L_a) (by positivity)
      _ = _ := mul_comm _ _
  have hk_pos : ‖∑ k ∈ Finset.Ico 1 d, ∑ h ∈ Finset.range d, S_inner k h‖ ≤
      ((L_a : ℝ) + (d : ℝ) * (Real.log (d : ℝ) + 2)) * ((d : ℝ) * (Real.log (d : ℝ) + 2)) := by
    calc ‖∑ k ∈ Finset.Ico 1 d, ∑ h ∈ Finset.range d, S_inner k h‖
        ≤ ∑ k ∈ Finset.Ico 1 d, ∑ h ∈ Finset.range d, ‖S_inner k h‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ k ∈ Finset.Ico 1 d,
            (∑ r ∈ Finset.range d, ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) *
            ‖∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sum_shift_geom_eExp_eq hd1 L_a ((k : ℤ) * (t : ℤ)), Finset.sum_mul]
          exact Finset.sum_le_sum fun h _ => hnorm_term k h
      _ = (∑ r ∈ Finset.range d, ‖∑ i ∈ Finset.range L_a, eExp (((q₀ : ℤ) * (r : ℤ) * (i : ℤ) : ℤ) / (d : ℝ))‖) *
            (∑ k ∈ Finset.Ico 1 d, ‖∑ j ∈ Finset.range L_b, eExp (((q₀ : ℤ) * (k : ℤ) * (j : ℤ) : ℤ) / (d : ℝ))‖) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((L_a : ℝ) + (d : ℝ) * (Real.log (d : ℝ) + 2)) * ((d : ℝ) * (Real.log (d : ℝ) + 2)) :=
          mul_le_mul (sum_geom_eExp_range_le hd1 hcop L_a) (sum_geom_eExp_Ico_le hd1 hcop L_b)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hnum : ‖∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d, S_inner k h‖ ≤
      ((L_a : ℝ) + (L_b : ℝ)) * ((d : ℝ) * (Real.log (d : ℝ) + 2)) +
        ((d : ℝ) * (Real.log (d : ℝ) + 2)) ^ 2 := by
    have hsplit_outer : (∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d, S_inner k h) =
        (∑ h ∈ Finset.range d, S_inner 0 h) + ∑ k ∈ Finset.Ico 1 d, ∑ h ∈ Finset.range d, S_inner k h := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < d))]
      congr 1; congr 1
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit_outer]
    have htri := norm_add_le (∑ h ∈ Finset.range d, S_inner 0 h)
      (∑ k ∈ Finset.Ico 1 d, ∑ h ∈ Finset.range d, S_inner k h)
    linarith [htri, hk0, hk_pos]
  calc ‖∑ k ∈ Finset.range d, ∑ h ∈ Finset.range d, S_inner k h‖ / ((d : ℝ) * Real.sqrt (d : ℝ))
      ≤ (((L_a : ℝ) + (L_b : ℝ)) * ((d : ℝ) * (Real.log (d : ℝ) + 2)) +
            ((d : ℝ) * (Real.log (d : ℝ) + 2)) ^ 2) / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((L_a : ℝ) + (L_b : ℝ)) * (Real.log (d : ℝ) + 2) / Real.sqrt (d : ℝ) +
          Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
        have hsq_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        field_simp [hd_pos.ne', hsq_pos.ne']
        nlinarith [hsq_sq]

end DirectLatticeBound

section FejerRowSums

/-- Pointwise upper bound `fejerKernel L θ ≤ L` for all `L ≥ 1` and all `θ : ℝ`. -/
lemma fejerKernel_le_self {L : ℕ} (hL : 0 < L) (θ : ℝ) : fejerKernel L θ ≤ (L : ℝ) := by
  unfold fejerKernel
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : ‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)‖ ≤ (L : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.range L, ‖eExp ((k : ℝ) * θ)‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [eExp_norm]
  calc ‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)‖ ^ 2 / (L : ℝ)
      ≤ (L : ℝ) ^ 2 / (L : ℝ) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) hLpos.le
    _ = (L : ℝ) := by field_simp [hLpos.ne']

/-- Elementary sum bound: for any `A ≥ 0`, `L > 0`, `N : ℕ`,
`∑_{m ∈ Icc 1 N} min L (A² / (L * m²)) ≤ 3 * A`. -/
lemma sum_min_sq_div_le {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, min L (A ^ 2 / (L * (m : ℝ) ^ 2))) ≤ 3 * A := by
  set K := Nat.floor (A / L)
  have hpart : (∑ m ∈ Finset.Icc 1 N, min L (A ^ 2 / (L * (m : ℝ) ^ 2))) =
      (∑ m ∈ (Finset.Icc 1 N).filter (· ≤ K), min L (A ^ 2 / (L * (m : ℝ) ^ 2))) +
      (∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K), min L (A ^ 2 / (L * (m : ℝ) ^ 2))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hpart]
  by_cases hK0 : K = 0
  · have hAL : A < L := by
      have h1 : A / L < (K : ℝ) + 1 := Nat.lt_floor_add_one (A / L)
      rw [hK0, Nat.cast_zero, zero_add] at h1
      exact (div_lt_one hL).mp h1
    have hsm0 : (Finset.Icc 1 N).filter (· ≤ K) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hsm0, Finset.sum_empty, zero_add]
    have hsum2 : (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 := by
      have h := sum_inv_sq_le_two N
      simpa using h
    calc (∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K), min L (A ^ 2 / (L * (m : ℝ) ^ 2)))
        ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K), A ^ 2 / (L * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, A ^ 2 / (L * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (A ^ 2 / L) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (A ^ 2 / L) * 2 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ ≤ A * 2 := by
          have h1 : A ^ 2 / L ≤ A := by
            rw [div_le_iff₀ hL]; nlinarith
          linarith
      _ ≤ 3 * A := by linarith
  · have hK_pos : 1 ≤ K := by omega
    have hsmall : (∑ m ∈ (Finset.Icc 1 N).filter (· ≤ K), min L (A ^ 2 / (L * (m : ℝ) ^ 2))) ≤ A := by
      calc _ ≤ ∑ _m ∈ (Finset.Icc 1 N).filter (· ≤ K), L := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = (((Finset.Icc 1 N).filter (· ≤ K)).card : ℝ) * L := by simp
        _ ≤ (K : ℝ) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hL.le
            have hsub : (Finset.Icc 1 N).filter (· ≤ K) ⊆ Finset.Icc 1 K := fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
            exact_mod_cast (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 K).card ≤ K)
        _ ≤ (A / L) * L := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hL.le
        _ = A := div_mul_cancel₀ A hL.ne'
    have htele : (∑ m ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hstep : ∀ m ∈ Finset.Icc (K + 1) N,
          (1 : ℝ) / ((m : ℝ) ^ 2) ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have heq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [div_sub_div _ _ hm1R.ne' hmR.ne', heq, one_mul, mul_one]
        have hnum : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
        rw [hnum]
        refine div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
      refine (Finset.sum_le_sum hstep).trans ?_
      by_cases hKN : K + 1 ≤ N
      · have htel_eq : ∀ M : ℕ, K + 1 ≤ M → (∑ m ∈ Finset.Icc (K + 1) M,
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ))) = 1 / (K : ℝ) - 1 / (M : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ j hj ihj =>
            have hs : Finset.Icc (K + 1) (j + 1) = insert (j + 1) (Finset.Icc (K + 1) j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j + 1 ∉ Finset.Icc (K + 1) j := by simp only [Finset.mem_Icc]; omega
            rw [hs, Finset.sum_insert hnot, ihj, Nat.add_sub_cancel]; ring
        rw [htel_eq N hKN]
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hK_ge : A / (2 * L) ≤ (K : ℝ) := by
      have h1 : A / L < (K : ℝ) + 1 := Nat.lt_floor_add_one (A / L)
      have h2 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have h3 : A / L ≤ 2 * (K : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h4 := (div_le_iff₀ hL).mp h3
      linarith
    have hA_pos : 0 < A := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have h2 : (K : ℝ) ≤ A / L := Nat.floor_le (by positivity)
      have h3 : 1 ≤ A / L := le_trans h1 h2
      have h4 := (le_div_iff₀ hL).mp h3
      linarith
    have hlarge : (∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K),
        min L (A ^ 2 / (L * (m : ℝ) ^ 2))) ≤ 2 * A := by
      have hsub : (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K) ⊆ Finset.Icc (K + 1) N := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
      calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m ≤ K), A ^ 2 / (L * (m : ℝ) ^ 2) :=
              Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ ≤ ∑ m ∈ Finset.Icc (K + 1) N, A ^ 2 / (L * (m : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (A ^ 2 / L) * ∑ m ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (A ^ 2 / L) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left htele (by positivity)
        _ ≤ (A ^ 2 / L) * (1 / (A / (2 * L))) := by gcongr
        _ = 2 * A := by field_simp [hA_pos.ne', hL.ne']
    linarith

/-- 1D Fejér row-sum bound omitting the nearest residue `r₀ = (round (d * θ) % d).toNat`:
`∑_{r ∈ (range d).erase r₀} fejerKernel L (θ - r / d) ≤ 6 * d`. -/
lemma sum_fejerKernel_zmod_erase_le {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (θ : ℝ) :
    let r₀ : ℕ := ((round ((d : ℝ) * θ)) % (d : ℤ)).toNat
    (∑ r ∈ (Finset.range d).erase r₀, fejerKernel L (θ - (r : ℝ) / (d : ℝ))) ≤ 6 * (d : ℝ) := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set m₀ : ℤ := round ((d : ℝ) * θ)
  set r₀ : ℕ := (m₀ % (d : ℤ)).toNat
  have hr₀_lt : r₀ < d := by
    have h1 := Int.emod_lt_of_pos m₀ (by omega : (0 : ℤ) < d)
    have h2 := Int.emod_nonneg m₀ (by omega : (d : ℤ) ≠ 0)
    omega
  have hbij : (∑ r ∈ (Finset.range d).erase r₀, fejerKernel L (θ - (r : ℝ) / (d : ℝ))) ≤
      ∑ u ∈ Finset.Ico 1 d, min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2)) := by
    have hterm : ∀ r ∈ (Finset.range d).erase r₀,
        fejerKernel L (θ - (r : ℝ) / (d : ℝ)) ≤
          let u := (((r : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat
          min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2)) := by
      intro r hr
      dsimp only
      have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
      set u : ℕ := (((r : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat
      have hu_pos : 1 ≤ u := by
        have hnn := Int.emod_nonneg ((r : ℤ) - (r₀ : ℤ)) (by omega : (d : ℤ) ≠ 0)
        have hne0 : ((r : ℤ) - (r₀ : ℤ)) % (d : ℤ) ≠ 0 := by
          intro h0
          rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have h1 : (d : ℤ) ≤ |(r : ℤ) - (r₀ : ℤ)| := by
              rw [hq, abs_mul, abs_of_nonneg (by positivity)]
              have : 1 ≤ |q| := Int.one_le_abs hqne; nlinarith
            have h2 : |(r : ℤ) - (r₀ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
            omega
          rw [hq0, mul_zero] at hq; omega
        omega
      have hu_lt : u < d := by
        have h1 := Int.emod_lt_of_pos ((r : ℤ) - (r₀ : ℤ)) (by omega : (0 : ℤ) < d)
        have h2 := Int.emod_nonneg ((r : ℤ) - (r₀ : ℤ)) (by omega : (d : ℤ) ≠ 0)
        omega
      have hmin_pos : (0 : ℝ) < ((min u (d - u) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < min u (d - u))
      apply le_min (fejerKernel_le_self (by omega) _)
      have hdist : ((min u (d - u) : ℕ) : ℝ) / (2 * (d : ℝ)) ≤ distInt (θ - (r : ℝ) / (d : ℝ)) := by
        unfold distInt
        set k : ℤ := round (θ - (r : ℝ) / (d : ℝ))
        have hm0_bd : |(d : ℝ) * θ - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hint_ge : ((min u (d - u) : ℕ) : ℝ) ≤ |((m₀ - (r : ℤ) - (d : ℤ) * k : ℤ) : ℝ)| := by
          set z : ℤ := m₀ - (r : ℤ) - (d : ℤ) * k
          have hz_mod : (d : ℤ) ∣ (z + (u : ℤ)) := by
            have hto_r0 : (r₀ : ℤ) = m₀ % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
            have hto_u : (u : ℤ) = ((r : ℤ) - (r₀ : ℤ)) % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
            have h1 : (d : ℤ) ∣ (m₀ - (r₀ : ℤ)) := by
              rw [hto_r0]; refine ⟨m₀ / (d : ℤ), ?_⟩; have := Int.mul_ediv_add_emod m₀ (d : ℤ); linarith
            have h2 : (d : ℤ) ∣ (((r : ℤ) - (r₀ : ℤ)) - (u : ℤ)) := by
              rw [hto_u]; refine ⟨((r : ℤ) - (r₀ : ℤ)) / (d : ℤ), ?_⟩
              have := Int.mul_ediv_add_emod ((r : ℤ) - (r₀ : ℤ)) (d : ℤ); linarith
            have : z + (u : ℤ) = (m₀ - (r₀ : ℤ)) - (((r : ℤ) - (r₀ : ℤ)) - (u : ℤ)) - (d : ℤ) * k := by
              dsimp only [z]; ring
            rw [this]; exact dvd_sub (dvd_sub h1 h2) (dvd_mul_right _ _)
          rcases hz_mod with ⟨q, hq⟩
          have hz_eq : z = (d : ℤ) * q - (u : ℤ) := by linarith
          have habs_z : ((min u (d - u) : ℕ) : ℤ) ≤ |z| := by
            rw [hz_eq]
            by_cases hq0 : q ≤ 0
            · have : (d : ℤ) * q - (u : ℤ) ≤ -(u : ℤ) := by nlinarith
              have hmin_le : ((min u (d - u) : ℕ) : ℤ) ≤ (u : ℤ) := by exact_mod_cast min_le_left u (d - u)
              have hneg := neg_le_abs ((d : ℤ) * q - (u : ℤ))
              linarith
            · have hq1 : 1 ≤ q := by omega
              have : (d : ℤ) - (u : ℤ) ≤ (d : ℤ) * q - (u : ℤ) := by nlinarith
              have hmin_le : ((min u (d - u) : ℕ) : ℤ) ≤ (d : ℤ) - (u : ℤ) := by
                have h1 : min u (d - u) ≤ d - u := min_le_right u (d - u)
                omega
              have hpos := le_abs_self ((d : ℤ) * q - (u : ℤ))
              linarith
          exact_mod_cast habs_z
        have htri : ((min u (d - u) : ℕ) : ℝ) - 1 / 2 ≤ (d : ℝ) * |θ - (r : ℝ) / (d : ℝ) - (k : ℝ)| := by
          have heq : ((m₀ - (r : ℤ) - (d : ℤ) * k : ℤ) : ℝ) =
              (d : ℝ) * (θ - (r : ℝ) / (d : ℝ) - (k : ℝ)) - ((d : ℝ) * θ - (m₀ : ℝ)) := by
            push_cast; field_simp [hd_pos.ne']; ring
          have h1 : |((m₀ - (r : ℤ) - (d : ℤ) * k : ℤ) : ℝ)| ≤
              |(d : ℝ) * (θ - (r : ℝ) / (d : ℝ) - (k : ℝ))| + |(d : ℝ) * θ - (m₀ : ℝ)| := by
            rw [heq]; exact abs_sub _ _
          rw [abs_mul, abs_of_pos hd_pos] at h1
          linarith
        have hhalf : ((min u (d - u) : ℕ) : ℝ) / 2 ≤ ((min u (d - u) : ℕ) : ℝ) - 1 / 2 := by
          have hge1 : (1 : ℝ) ≤ ((min u (d - u) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ min u (d - u))
          linarith
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hdist_pos : 0 < distInt (θ - (r : ℝ) / (d : ℝ)) := lt_of_lt_of_le (by positivity) hdist
      calc fejerKernel L (θ - (r : ℝ) / (d : ℝ))
          ≤ 1 / (4 * (L : ℝ) * (distInt (θ - (r : ℝ) / (d : ℝ))) ^ 2) := fejerKernel_bound (by omega) hdist_pos
        _ ≤ 1 / (4 * (L : ℝ) * (((min u (d - u) : ℕ) : ℝ) / (2 * (d : ℝ))) ^ 2) := by gcongr
        _ = (d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2) := by
            field_simp [hd_pos.ne', hL_pos.ne', hmin_pos.ne']; ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    refine Finset.sum_bij (fun r _ => (((r : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat)
      (fun r hr => Finset.mem_Ico.mpr (by
        have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
        have h1 := Int.emod_lt_of_pos ((r : ℤ) - (r₀ : ℤ)) (by omega : (0 : ℤ) < d)
        have h2 := Int.emod_nonneg ((r : ℤ) - (r₀ : ℤ)) (by omega : (d : ℤ) ≠ 0)
        have hne0 : ((r : ℤ) - (r₀ : ℤ)) % (d : ℤ) ≠ 0 := by
          intro h0
          rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have ha : (d : ℤ) ≤ |(r : ℤ) - (r₀ : ℤ)| := by
              rw [hq, abs_mul, abs_of_nonneg (by positivity)]
              have : 1 ≤ |q| := Int.one_le_abs hqne; nlinarith
            have hb : |(r : ℤ) - (r₀ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
            omega
          rw [hq0, mul_zero] at hq; omega
        omega))
      (fun r₁ hr₁ r₂ hr₂ heq => by
        have h1lt : r₁ < d := Finset.mem_range.mp (Finset.mem_erase.mp hr₁).2
        have h2lt : r₂ < d := Finset.mem_range.mp (Finset.mem_erase.mp hr₂).2
        have hz : ((r₁ : ℤ) - (r₀ : ℤ)) % (d : ℤ) = ((r₂ : ℤ) - (r₀ : ℤ)) % (d : ℤ) := by
          have h1 : ((((r₁ : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat : ℤ) = ((r₁ : ℤ) - (r₀ : ℤ)) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have h2 : ((((r₂ : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat : ℤ) = ((r₂ : ℤ) - (r₀ : ℤ)) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hto : ((((r₁ : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat : ℤ) =
              ((((r₂ : ℤ) - (r₀ : ℤ)) % (d : ℤ)).toNat : ℤ) := by exact_mod_cast heq
          linarith
        have hdiff : ((r₁ : ℤ) - (r₂ : ℤ)) % (d : ℤ) = 0 := by
          have hsub : ((r₁ : ℤ) - (r₀ : ℤ)) - ((r₂ : ℤ) - (r₀ : ℤ)) = (r₁ : ℤ) - (r₂ : ℤ) := by ring
          rw [← hsub]
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
        rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have ha : (d : ℤ) ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (by positivity)]
            have : 1 ≤ |q| := Int.one_le_abs hqne; nlinarith
          have hb : |(r₁ : ℤ) - (r₂ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
          omega
        rw [hq0, mul_zero] at hq; omega)
      (fun u hu => by
        have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
        have hu2 : u < d := (Finset.mem_Ico.mp hu).2
        refine ⟨(r₀ + u) % d, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, ?_⟩
        · intro hEq
          have hmod_r : (r₀ + u) % d = r₀ % d := by rw [hEq, Nat.mod_eq_of_lt hr₀_lt]
          have hdiv : (d : ℤ) ∣ (u : ℤ) := by
            have hz : ((r₀ + u : ℕ) : ℤ) % (d : ℤ) = (r₀ : ℤ) % (d : ℤ) := by
              rw [← Int.natCast_emod, ← Int.natCast_emod, hmod_r]
            have h0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
            have hsub : ((r₀ + u : ℕ) : ℤ) - (r₀ : ℤ) = (u : ℤ) := by push_cast; ring
            rw [hsub] at h0
            exact Int.dvd_of_emod_eq_zero h0
          have hdivN : d ∣ u := Int.natCast_dvd_natCast.mp hdiv
          have := Nat.le_of_dvd (by omega) hdivN; omega
        · have hmod : ((((r₀ + u) % d : ℕ) : ℤ) - (r₀ : ℤ)) % (d : ℤ) = (u : ℤ) := by
            have hdiv : (d : ℤ) ∣ ((((r₀ + u) % d : ℕ) : ℤ) - (r₀ : ℤ) - (u : ℤ)) := by
              refine ⟨-(((r₀ + u) / d : ℕ) : ℤ), ?_⟩
              have := Nat.div_add_mod (r₀ + u) d
              have hZ : (d : ℤ) * (((r₀ + u) / d : ℕ) : ℤ) + (((r₀ + u) % d : ℕ) : ℤ) = (r₀ : ℤ) + (u : ℤ) := by
                exact_mod_cast this
              linarith
            rcases hdiv with ⟨q, hq⟩
            have : (((r₀ + u) % d : ℕ) : ℤ) - (r₀ : ℤ) = (u : ℤ) + (d : ℤ) * q := by linarith
            rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]; exact Int.toNat_natCast u)
      (fun _ _ => rfl)
  refine hbij.trans ?_
  have hfold : (∑ u ∈ Finset.Ico 1 d, min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2))) ≤
      2 * ∑ m ∈ Finset.Icc 1 (d / 2), min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
    have hsplit2 : Finset.Ico 1 d = Finset.Icc 1 (d / 2) ∪ Finset.Ico (d / 2 + 1) d := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (d / 2)) (Finset.Ico (d / 2 + 1) d) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit2, Finset.sum_union hdisj2]
    have hleft : (∑ u ∈ Finset.Icc 1 (d / 2), min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2))) =
        ∑ m ∈ Finset.Icc 1 (d / 2), min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hm : min u (d - u) = u := min_eq_left (by have := (Finset.mem_Icc.mp hu).2; omega)
      rw [hm]
    have hright : (∑ u ∈ Finset.Ico (d / 2 + 1) d, min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2))) ≤
        ∑ m ∈ Finset.Icc 1 (d / 2), min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
      have himg : (∑ u ∈ Finset.Ico (d / 2 + 1) d, min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * ((min u (d - u) : ℕ) : ℝ) ^ 2))) =
          ∑ m ∈ (Finset.Ico (d / 2 + 1) d).image (fun u => d - u),
            min (L : ℝ) ((d : ℝ) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
        rw [Finset.sum_image (fun a ha b hb h => by
          have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_Ico.mp hu
        have hm : min u (d - u) = d - u := min_eq_right (by omega)
        rw [hm]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => le_min hL_pos.le (by positivity))
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_Ico.mp hu
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    linarith
  have h3 := sum_min_sq_div_le hd_pos.le hL_pos (d / 2)
  linarith

/-- 1D Fejér row-sum bound for any real shift `θ` and denominator `d ≥ 1`:
`∑_{r < d} fejerKernel L (θ - r / d) ≤ L + 6 * d`. -/
theorem sum_fejerKernel_zmod_le {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (θ : ℝ) :
    (∑ r ∈ Finset.range d, fejerKernel L (θ - (r : ℝ) / (d : ℝ))) ≤ (L : ℝ) + 6 * (d : ℝ) := by
  set r₀ : ℕ := ((round ((d : ℝ) * θ)) % (d : ℤ)).toNat
  have hr₀_lt : r₀ < d := by
    have h1 := Int.emod_lt_of_pos (round ((d : ℝ) * θ)) (by omega : (0 : ℤ) < d)
    have h2 := Int.emod_nonneg (round ((d : ℝ) * θ)) (by omega : (d : ℤ) ≠ 0)
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr₀_lt)]
  linarith [fejerKernel_le_self (by omega : 0 < L) (θ - (r₀ : ℝ) / (d : ℝ)),
    sum_fejerKernel_zmod_erase_le hL hd θ]

/-- Off-diagonal Fejér row-sum bound across dyadic denominators `d₂ ∈ [D, 2 D)`:
for `d₁ ∈ [D, 2 D)`, `1 ≤ k₁ < d₁`, `g₁ = gcd(k₁, d₁)`:
`∑_{d₂ ∈ [D, 2 D)} ∑_{k₂ < d₂} fejerKernel L (k₁ / d₁ - k₂ / d₂) ≤ 2 * g₁ * (L + 12 * D) + 48 * D²`. -/
theorem sum_fejerKernel_zmod_dyadic_le {L D d₁ k₁ : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hd₁ : d₁ ∈ Finset.Ico D (2 * D)) (hk₁ : 1 ≤ k₁) (hk₁_lt : k₁ < d₁) :
    let g₁ := Nat.gcd k₁ d₁
    (∑ d₂ ∈ Finset.Ico D (2 * D), ∑ k₂ ∈ Finset.range d₂,
        fejerKernel L ((k₁ : ℝ) / (d₁ : ℝ) - (k₂ : ℝ) / (d₂ : ℝ))) ≤
      2 * (g₁ : ℝ) * ((L : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2 := by
  dsimp only
  set g₁ := Nat.gcd k₁ d₁
  set d₁' := d₁ / g₁
  set k₁' := k₁ / g₁
  have hd₁_lo : D ≤ d₁ := (Finset.mem_Ico.mp hd₁).1
  have hd₁_hi : d₁ < 2 * D := (Finset.mem_Ico.mp hd₁).2
  have hg₁_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right k₁ (by omega)
  have hd₁_eq : d₁ = g₁ * d₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ d₁)).symm
  have hk₁_eq : k₁ = g₁ * k₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ d₁)).symm
  have hd₁'_ge2 : 2 ≤ d₁' := by
    have h1 : g₁ ≤ k₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k₁ d₁)
    nlinarith
  have hcop' : Nat.Coprime k₁' d₁' := by
    have h1 : g₁ * Nat.gcd k₁' d₁' = g₁ * 1 := by
      rw [← Nat.gcd_mul_left, ← hk₁_eq, ← hd₁_eq, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hfrac_eq : (k₁ : ℝ) / (d₁ : ℝ) = (k₁' : ℝ) / (d₁' : ℝ) := by
    rw [hk₁_eq, hd₁_eq]; push_cast
    have hg_ne : (g₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : g₁ ≠ 0)
    have hd'_ne : (d₁' : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁' ≠ 0)
    field_simp [hg_ne, hd'_ne]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico D (2 * D)) (fun d₂ => d₁' ∣ d₂)]
  have hpart1 : (∑ d₂ ∈ (Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂),
      ∑ k₂ ∈ Finset.range d₂, fejerKernel L ((k₁ : ℝ) / (d₁ : ℝ) - (k₂ : ℝ) / (d₂ : ℝ))) ≤
      2 * (g₁ : ℝ) * ((L : ℝ) + 12 * (D : ℝ)) := by
    have hcard : ((Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂)).card ≤ 2 * g₁ := by
      have hsub : (Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂) ⊆
          (Finset.range (2 * g₁)).image (fun m => m * d₁') := by
        intro d₂ hd₂
        rcases Finset.mem_filter.mp hd₂ with ⟨hI, m, rfl⟩
        have hlt : d₁' * m < 2 * D := (Finset.mem_Ico.mp hI).2
        have hm_lt : m < 2 * g₁ := by nlinarith
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, by ring⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hterm : ∀ d₂ ∈ (Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂),
        (∑ k₂ ∈ Finset.range d₂, fejerKernel L ((k₁ : ℝ) / (d₁ : ℝ) - (k₂ : ℝ) / (d₂ : ℝ))) ≤
        (L : ℝ) + 12 * (D : ℝ) := by
      intro d₂ hd₂
      have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₂).1
      have h1 := sum_fejerKernel_zmod_le hL (by omega : 1 ≤ d₂) ((k₁ : ℝ) / (d₁ : ℝ))
      have hd2_le : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hI.2.le
      linarith
    calc _ ≤ ∑ _d₂ ∈ (Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂), ((L : ℝ) + 12 * (D : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = (((Finset.Ico D (2 * D)).filter (fun d₂ => d₁' ∣ d₂)).card : ℝ) * ((L : ℝ) + 12 * (D : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (g₁ : ℝ)) * ((L : ℝ) + 12 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hpart2 : (∑ d₂ ∈ (Finset.Ico D (2 * D)).filter (fun d₂ => ¬ d₁' ∣ d₂),
      ∑ k₂ ∈ Finset.range d₂, fejerKernel L ((k₁ : ℝ) / (d₁ : ℝ) - (k₂ : ℝ) / (d₂ : ℝ))) ≤
      48 * (D : ℝ) ^ 2 := by
    set S₂ := (Finset.Ico D (2 * D)).filter (fun d₂ => ¬ d₁' ∣ d₂)
    have hper_d2 : ∀ d₂ ∈ S₂,
        (∑ k₂ ∈ Finset.range d₂, fejerKernel L ((k₁ : ℝ) / (d₁ : ℝ) - (k₂ : ℝ) / (d₂ : ℝ))) ≤
          let u := min ((k₁' * d₂) % d₁') (d₁' - (k₁' * d₂) % d₁')
          min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (u : ℝ) ^ 2)) + 12 * (D : ℝ) := by
      intro d₂ hd₂
      dsimp only
      have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₂).1
      have hndvd : ¬ d₁' ∣ d₂ := (Finset.mem_filter.mp hd₂).2
      have hndvd_prod : ¬ d₁' ∣ k₁' * d₂ := fun h => hndvd (hcop'.symm.dvd_of_dvd_mul_left h)
      set r := (k₁' * d₂) % d₁'
      have hr_pos : 1 ≤ r := by
        have : r ≠ 0 := fun h0 => hndvd_prod (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hr_lt : r < d₁' := Nat.mod_lt _ (by omega)
      set u := min r (d₁' - r)
      have hu_pos : 1 ≤ u := by omega
      set θ : ℝ := (k₁ : ℝ) / (d₁ : ℝ)
      set m₀ : ℤ := round ((d₂ : ℝ) * θ)
      set k₀ : ℕ := (m₀ % (d₂ : ℤ)).toNat
      have hk₀_lt : k₀ < d₂ := by
        have h1 := Int.emod_lt_of_pos m₀ (by omega : (0 : ℤ) < d₂)
        have h2 := Int.emod_nonneg m₀ (by omega : (d₂ : ℤ) ≠ 0)
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk₀_lt)]
      have hk0_le : fejerKernel L (θ - (k₀ : ℝ) / (d₂ : ℝ)) ≤
          min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (u : ℝ) ^ 2)) := by
        apply le_min (fejerKernel_le_self (by omega) _)
        have hdist : (u : ℝ) / ((d₁' : ℝ) * (d₂ : ℝ)) ≤ distInt (θ - (k₀ : ℝ) / (d₂ : ℝ)) := by
          unfold distInt
          set q : ℤ := round (θ - (k₀ : ℝ) / (d₂ : ℝ))
          have hd1'R : (0 : ℝ) < (d₁' : ℝ) := by exact_mod_cast (by omega : 0 < d₁')
          have hd2R : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
          have heq : θ - (k₀ : ℝ) / (d₂ : ℝ) - (q : ℝ) =
              (((k₁' : ℤ) * (d₂ : ℤ) - (d₁' : ℤ) * ((k₀ : ℤ) + (d₂ : ℤ) * q) : ℤ) : ℝ) / ((d₁' : ℝ) * (d₂ : ℝ)) := by
            rw [hfrac_eq]; push_cast; field_simp [hd1'R.ne', hd2R.ne']; ring
          rw [heq, abs_div, abs_of_pos (mul_pos hd1'R hd2R)]
          refine div_le_div_of_nonneg_right ?_ (mul_pos hd1'R hd2R).le
          set z : ℤ := (k₁' : ℤ) * (d₂ : ℤ) - (d₁' : ℤ) * ((k₀ : ℤ) + (d₂ : ℤ) * q)
          have hz_ge : (u : ℤ) ≤ |z| := by
            set t : ℤ := ((k₁' * d₂) / d₁' : ℕ) - ((k₀ : ℤ) + (d₂ : ℤ) * q)
            have hz_eq : z = (r : ℤ) + (d₁' : ℤ) * t := by
              have hdm := Nat.div_add_mod (k₁' * d₂) d₁'
              have hdmZ : (d₁' : ℤ) * (((k₁' * d₂) / d₁' : ℕ) : ℤ) + (r : ℤ) = (k₁' : ℤ) * (d₂ : ℤ) := by
                exact_mod_cast hdm
              dsimp only [z, t]; linarith
            rw [hz_eq]
            by_cases ht0 : 0 ≤ t
            · have : (r : ℤ) ≤ (r : ℤ) + (d₁' : ℤ) * t := by nlinarith
              have hu_le : (u : ℤ) ≤ (r : ℤ) := by exact_mod_cast min_le_left r (d₁' - r)
              linarith [le_abs_self ((r : ℤ) + (d₁' : ℤ) * t)]
            · have ht1 : t ≤ -1 := by omega
              have : (r : ℤ) + (d₁' : ℤ) * t ≤ -((d₁' - r : ℕ) : ℤ) := by
                rw [Nat.cast_sub hr_lt.le]; nlinarith
              have hu_le : (u : ℤ) ≤ ((d₁' - r : ℕ) : ℤ) := by exact_mod_cast min_le_right r (d₁' - r)
              linarith [neg_le_abs ((r : ℤ) + (d₁' : ℤ) * t)]
          exact_mod_cast hz_ge
        have hd1'R : (0 : ℝ) < (d₁' : ℝ) := by exact_mod_cast (by omega : 0 < d₁')
        have hd2R : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
        have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hdist2 : (u : ℝ) / (2 * (d₁' : ℝ) * (D : ℝ)) ≤ distInt (θ - (k₀ : ℝ) / (d₂ : ℝ)) := by
          refine le_trans ?_ hdist
          have hd2_le : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hI.2.le
          refine div_le_div_of_nonneg_left huR.le (mul_pos hd1'R hd2R) (by nlinarith)
        have hdist_pos : 0 < distInt (θ - (k₀ : ℝ) / (d₂ : ℝ)) := lt_of_lt_of_le (by positivity) hdist2
        calc fejerKernel L (θ - (k₀ : ℝ) / (d₂ : ℝ))
            ≤ 1 / (4 * (L : ℝ) * (distInt (θ - (k₀ : ℝ) / (d₂ : ℝ))) ^ 2) := fejerKernel_bound (by omega) hdist_pos
          _ ≤ 1 / (4 * (L : ℝ) * ((u : ℝ) / (2 * (d₁' : ℝ) * (D : ℝ))) ^ 2) := by gcongr
          _ = ((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (u : ℝ) ^ 2) := by
              field_simp [hL_pos.ne', huR.ne', hd1'R.ne', hD_pos.ne']; ring
      have hrem_le : (∑ k₂ ∈ (Finset.range d₂).erase k₀, fejerKernel L (θ - (k₂ : ℝ) / (d₂ : ℝ))) ≤ 12 * (D : ℝ) := by
        have h1 := sum_fejerKernel_zmod_erase_le hL (by omega : 1 ≤ d₂) θ
        have hd2_le : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hI.2.le
        linarith
      linarith
    refine (Finset.sum_le_sum hper_d2).trans ?_
    rw [Finset.sum_add_distrib]
    have h12 : (∑ _d₂ ∈ S₂, 12 * (D : ℝ)) ≤ 12 * (D : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : S₂.card ≤ D := by
        have h1 : S₂.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Finset.Ico D (2 * D)).card = D := by rw [Nat.card_Ico]; omega
        omega
      have hcardR : (S₂.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard
      nlinarith
    -- Group first sum by residue r = (k₁' * d₂) % d₁' ∈ Ico 1 d₁': each residue hits ≤ 2 * g₁ values of d₂!
    have hfirst : (∑ d₂ ∈ S₂,
        min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min ((k₁' * d₂) % d₁') (d₁' - (k₁' * d₂) % d₁') : ℕ) : ℝ) ^ 2))) ≤
        36 * (D : ℝ) ^ 2 := by
      have hfib : (∑ d₂ ∈ S₂,
          min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min ((k₁' * d₂) % d₁') (d₁' - (k₁' * d₂) % d₁') : ℕ) : ℝ) ^ 2))) =
          ∑ r ∈ Finset.Ico 1 d₁', ∑ d₂ ∈ S₂.filter (fun d₂ => (k₁' * d₂) % d₁' = r),
            min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d₂ => (k₁' * d₂) % d₁') (t := Finset.Ico 1 d₁') (fun d₂ hd₂ => by
          have hndvd : ¬ d₁' ∣ d₂ := (Finset.mem_filter.mp hd₂).2
          have hndvd_p : ¬ d₁' ∣ k₁' * d₂ := fun h => hndvd (hcop'.symm.dvd_of_dvd_mul_left h)
          have hne0 : (k₁' * d₂) % d₁' ≠ 0 := fun h0 => hndvd_p (Nat.dvd_of_mod_eq_zero h0)
          exact Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ (by omega)⟩)]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d₂ hd₂ => by
          rw [(Finset.mem_filter.mp hd₂).2]
      rw [hfib]
      -- Each fiber S₂.filter ((k₁' * d₂) % d₁' = r) has card ≤ 2 * g₁ (unique residue class mod d₁' in [D, 2 D)!)
      have hfib_card : ∀ r ∈ Finset.Ico 1 d₁', (S₂.filter (fun d₂ => (k₁' * d₂) % d₁' = r)).card ≤ 2 * g₁ := by
        intro r _
        have : NeZero d₁' := ⟨by omega⟩
        have hku : IsUnit (k₁' : ZMod d₁') := (ZMod.isUnit_iff_coprime k₁' d₁').mpr hcop'
        rcases hku with ⟨u, hu⟩
        set d₀ : ℕ := ((r : ZMod d₁') * (u⁻¹ : (ZMod d₁')ˣ)).val
        have hsub : S₂.filter (fun d₂ => (k₁' * d₂) % d₁' = r) ⊆
            (Finset.range (2 * g₁)).image (fun m => d₀ + m * d₁') := by
          intro d₂ hd₂
          rcases Finset.mem_filter.mp hd₂ with ⟨hd2S, hrm⟩
          have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hd2S).1
          have hd2_mod : d₂ % d₁' = d₀ := by
            have h1 : (k₁' : ZMod d₁') * (d₂ : ZMod d₁') = (r : ZMod d₁') := by
              rw [← Nat.cast_mul, ← ZMod.natCast_mod (k₁' * d₂) d₁', hrm]
            have h2 : (d₂ : ZMod d₁') = (r : ZMod d₁') * (u⁻¹ : (ZMod d₁')ˣ) := by
              rw [← hu] at h1
              calc (d₂ : ZMod d₁') = (u⁻¹ : (ZMod d₁')ˣ) * ((u : ZMod d₁') * (d₂ : ZMod d₁')) := by
                      rw [← mul_assoc, Units.inv_mul, one_mul]
                _ = (u⁻¹ : (ZMod d₁')ˣ) * (r : ZMod d₁') := by rw [h1]
                _ = (r : ZMod d₁') * (u⁻¹ : (ZMod d₁')ˣ) := mul_comm _ _
            have hval := congrArg ZMod.val h2
            simpa [d₀, ZMod.val_natCast] using hval
          have hm_lt : d₂ / d₁' < 2 * g₁ := by
            have hlt : d₂ < 2 * (g₁ * d₁') := by nlinarith
            exact Nat.div_lt_of_lt_mul (by linarith)
          refine Finset.mem_image.mpr ⟨d₂ / d₁', Finset.mem_range.mpr hm_lt, ?_⟩
          have := Nat.div_add_mod d₂ d₁'
          rw [hd2_mod] at this; linarith
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hstep1 : (∑ r ∈ Finset.Ico 1 d₁', ∑ _d₂ ∈ S₂.filter (fun d₂ => (k₁' * d₂) % d₁' = r),
          min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2))) ≤
          (2 * (g₁ : ℝ)) * ∑ r ∈ Finset.Ico 1 d₁',
            min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card r hr) (le_min hL_pos.le (by positivity))
      -- Fold r ∈ Ico 1 d₁' into 2 * ∑_{m ∈ Icc 1 (d₁'/2)} and apply sum_min_sq_div_le!
      have hfold : (∑ r ∈ Finset.Ico 1 d₁',
          min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2))) ≤
          2 * ∑ m ∈ Finset.Icc 1 (d₁' / 2),
            min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
        have hsp : Finset.Ico 1 d₁' = Finset.Icc 1 (d₁' / 2) ∪ Finset.Ico (d₁' / 2 + 1) d₁' := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
        have hdj : Disjoint (Finset.Icc 1 (d₁' / 2)) (Finset.Ico (d₁' / 2 + 1) d₁') := by
          rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]
        have hL1 : (∑ r ∈ Finset.Icc 1 (d₁' / 2),
            min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2))) =
            ∑ m ∈ Finset.Icc 1 (d₁' / 2),
              min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hm : min r (d₁' - r) = r := min_eq_left (by have := (Finset.mem_Icc.mp hr).2; omega)
          rw [hm]
        have hR1 : (∑ r ∈ Finset.Ico (d₁' / 2 + 1) d₁',
            min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2))) ≤
            ∑ m ∈ Finset.Icc 1 (d₁' / 2),
              min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
          have himg : (∑ r ∈ Finset.Ico (d₁' / 2 + 1) d₁',
              min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * ((min r (d₁' - r) : ℕ) : ℝ) ^ 2))) =
              ∑ m ∈ (Finset.Ico (d₁' / 2 + 1) d₁').image (fun r => d₁' - r),
                min (L : ℝ) (((d₁' : ℝ) * (D : ℝ)) ^ 2 / ((L : ℝ) * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_image (fun a ha b hb h => by
              have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hm : min r (d₁' - r) = d₁' - r := min_eq_right (by have := Finset.mem_Ico.mp hr; omega)
            rw [hm]
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => le_min hL_pos.le (by positivity))
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
          have hr' := Finset.mem_Ico.mp hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        linarith
      have h3 := sum_min_sq_div_le (by positivity : (0 : ℝ) ≤ (d₁' : ℝ) * (D : ℝ)) hL_pos (d₁' / 2)
      have hprod_le : (g₁ : ℝ) * (d₁' : ℝ) ≤ 2 * (D : ℝ) := by
        have : g₁ * d₁' ≤ 2 * D := by rw [← hd₁_eq]; exact hd₁_hi.le
        exact_mod_cast this
      calc _ ≤ (2 * (g₁ : ℝ)) * (2 * (3 * ((d₁' : ℝ) * (D : ℝ)))) :=
              hstep1.trans (mul_le_mul_of_nonneg_left (hfold.trans (by linarith)) (by positivity))
        _ = 12 * ((g₁ : ℝ) * (d₁' : ℝ)) * (D : ℝ) := by ring
        _ ≤ 12 * (2 * (D : ℝ)) * (D : ℝ) := by nlinarith
        _ ≤ 36 * (D : ℝ) ^ 2 := by nlinarith
    linarith
  linarith

end FejerRowSums

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

