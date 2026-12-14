import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralTiling

/-!
# Exact Discrete Dispersion Model `dispModelE`, `L²` & Cross Cancellation, and Norm Fiber Approximation

Builds on `RoughFIExactIntegralAux` (continuous density `boxDensityF` and Theorem 1
`boxDensityF_integral_sub_pairInteriorSum_le`) and `RoughFIExactIntegralTiling` to prove:
1. `dispModelE_sq_sum_sub_main_le`: exact evaluation of `∑ z ∈ zBox X M, (dispModelE X z₀ H M G₀ z) ^ 2`
   against `dispMainTerm X z₀ H M G₀` via `c8_count_primary`, `psiMod_orthogonality_lcm`, 2D block
   tiling, and Theorem 1.
2. `dispModelE_cross_sum_sub_main_le`: exact evaluation of the cross sum
   `∑ z ∈ zBox X M, dispModelE X z₀ H M G₀ z * (∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z)`
   against the EXACT SAME `dispMainTerm X z₀ H M G₀` for `z₀ > G₀` via `c8_count_primary` and
   `psiMod_cross_avg`.
3. `dispModelE_pointwise_approx`, `dispModelE_norm_fiber_sum_approx`, and `integral_boxDensityUnit_eq`:
   exact Möbius-inversion evaluation of `dispModelE` on each primitive `z` and over fixed odd
   squarefree norm fibers `z.norm.natAbs = d` in terms of `annulusBoxIntegral` and `boxRoughMainTerm`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section DispModelDefs

/-- Discrete dispersion model approximating `∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z`. -/
noncomputable def dispModelE (X z₀ H M G₀ : ℕ) (z : GaussianInt) : ℝ :=
  if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im then
    8 * ∑ w ∈ primaryPrimitiveSet M,
      if ((w * z).im : ZMod 8) = 1 then
        boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
          ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
      else 0
  else 0

/-- Exact mod-8 overlap count `c8(w₁, w₂) ∈ {0, 4}` for primary Gaussian integers. -/
noncomputable def dispC8 (w₁ w₂ : GaussianInt) : ℝ :=
  ∑ z₈ ∈ z8EvenOdd,
    (if imMod8Pred w₁ z₈ then (1 : ℝ) else 0) * (if imMod8Pred w₂ z₈ then (1 : ℝ) else 0)

/-- Shared off-diagonal dispersion main term for both `dispModelE^2` and `dispModelE * gaussPosWeight`. -/
noncomputable def dispMainTerm (X z₀ H M G₀ : ℕ) : ℝ :=
  ∑ w₁ ∈ primaryPrimitiveSet M,
    ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      dispC8 w₁ w₂ *
        (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))

/-- Continuous annulus box integral in `(u₁, u₂) = (Re(w*z), Im(w*z))` coordinates for norm `d`. -/
noncomputable def annulusBoxIntegral (X z₀ H M d : ℕ) : ℝ :=
  ∫ u : ℝ × ℝ,
    if (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ) then
      boxDensityUnit X z₀ H u
    else 0

lemma dispC8_eq_sqRoots {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    dispC8 w₁ w₂ = ((sqRoots (2 ^ (q.factorization 2 + 1)) (canonicalLam2 w₁ w₂)).card : ℝ) :=
  (sqRoots_two_pow_card_eq_c8 hw₁ hw₂ hdet).symm

lemma dispC8_nonneg (w₁ w₂ : GaussianInt) : 0 ≤ dispC8 w₁ w₂ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

lemma dispC8_le_four {w₁ w₂ : GaussianInt} (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂) :
    dispC8 w₁ w₂ ≤ 4 := by
  unfold dispC8; rw [c8_count_primary hpri₁ hpri₂]; split_ifs <;> norm_num

lemma dispModelE_eq_zero_of_notMem_zBox {X z₀ H M G₀ : ℕ} {z : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M) (hz : z ∉ zBox X M) :
    dispModelE X z₀ H M G₀ z = 0 := by
  unfold dispModelE
  split_ifs with hpar
  · suffices h0 : (∑ w ∈ primaryPrimitiveSet M,
        if ((w * z).im : ZMod 8) = 1 then
          boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
            ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ) else 0) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hbd0 : boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) = 0 := by
      by_contra hne; exact hz (boxDensityF_mem_zBox hX hH hM hw hne)
    rw [hbd0, zero_mul, ite_self]
  · rfl

end DispModelDefs

section DispL2

lemma sum_range_eq_zmod_local {N : ℕ} [NeZero N] (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range N, f x) = ∑ x : ZMod N, f x.val := by
  refine Finset.sum_bij (fun x _ => (x : ZMod N)) (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    (fun y _ => ⟨y.val, Finset.mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩)
    (fun x hx => by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)])
  have h1 := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₂)] at h1

lemma sum_zmod_crt_local {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (f : ZMod (a * b) → ℝ) :
    (∑ x : ZMod (a * b), f x) =
      ∑ x₁ : ZMod a, ∑ x₂ : ZMod b, f ((ZMod.chineseRemainder hcop).symm (x₁, x₂)) := by
  rw [← Finset.sum_product']
  exact Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv f
    (fun p => f ((ZMod.chineseRemainder hcop).symm p)) (fun x => by simp)

lemma crt_symm_dvd_left {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (x₁ : ZMod a) (x₂ : ZMod b) :
    (a : ℤ) ∣ ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℤ) - (x₁.val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  set z := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hz : (ZMod.chineseRemainder hcop) z = (x₁, x₂) := (ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂)
  have h1 : (z.val : ZMod a) = x₁ := by
    have hnat : (ZMod.chineseRemainder hcop) (z.val : ZMod (a * b)) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val, hz] at hnat; exact (Prod.mk.inj hnat).1.symm
  rw [h1, ZMod.natCast_zmod_val, sub_self]

lemma crt_symm_dvd_right {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    (x₁ : ZMod a) (x₂ : ZMod b) :
    (b : ℤ) ∣ ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℤ) - (x₂.val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  set z := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hz : (ZMod.chineseRemainder hcop) z = (x₁, x₂) := (ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂)
  have h2 : (z.val : ZMod b) = x₂ := by
    have hnat : (ZMod.chineseRemainder hcop) (z.val : ZMod (a * b)) = ((z.val : ZMod a), (z.val : ZMod b)) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val, hz] at hnat; exact (Prod.mk.inj hnat).2.symm
  rw [h2, ZMod.natCast_zmod_val, sub_self]

/-- Exact average of the `8 * lcm(g₁, g₂)`-periodic `L²` arithmetic weight over `[0, 8L)²`. -/
private lemma mod8_lcm_psiMod_avg {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hodd₁ : Odd g₁) (hodd₂ : Odd g₂) (hsq₁ : Squarefree g₁) (hsq₂ : Squarefree g₂)
    {w₁ w₂ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    let L := Nat.lcm g₁ g₂
    let P := 8 * L
    (1 / (P : ℝ) ^ 2) *
      (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
        if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
           (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
           (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
          64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
               (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ))
        else 0) =
    if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0 := by
  dsimp only
  set L := Nat.lcm g₁ g₂; set P := 8 * L
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hL_odd : Odd L := by
    have hnot2 : ¬ 2 ∣ L := by
      intro h2
      rcases Nat.prime_two.dvd_mul.mp (dvd_trans h2 (Nat.lcm_dvd_mul g₁ g₂)) with h | h
      · have h1 := Nat.odd_iff.mp hodd₁; have h2' := Nat.dvd_iff_mod_eq_zero.mp h; omega
      · have h1 := Nat.odd_iff.mp hodd₂; have h2' := Nat.dvd_iff_mod_eq_zero.mp h; omega
    rw [Nat.odd_iff]; omega
  have hcop8L : Nat.Coprime 8 L := by
    have : Nat.Coprime 2 L := Nat.coprime_two_left.mpr hL_odd
    simpa using this.pow_left 3
  have : NeZero 8 := ⟨by norm_num⟩
  have : NeZero L := ⟨by omega⟩
  have : NeZero (8 * L) := ⟨by omega⟩
  have hrew : (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
      if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
         (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
         (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
        64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
             (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ)) else 0) =
      64 * (∑ x₈ : ZMod 8, ∑ y₈ : ZMod 8,
            if x₈.val % 2 = 0 ∧ y₈.val % 2 = 1 ∧ imMod8Pred w₁ (x₈, y₈) ∧ imMod8Pred w₂ (x₈, y₈) then (1 : ℝ) else 0) *
           (∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
            (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
            (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
    dsimp only [P]
    rw [sum_range_eq_zmod_local (N := 8 * L)]
    simp_rw [sum_range_eq_zmod_local (N := 8 * L)]
    rw [sum_zmod_crt_local hcop8L]; simp_rw [sum_zmod_crt_local hcop8L]
    have hfac : ∀ (x₁ y₁ : ZMod 8) (x₂ y₂ : ZMod L),
        (let rx := ((ZMod.chineseRemainder hcop8L).symm (x₁, x₂)).val
         let ry := ((ZMod.chineseRemainder hcop8L).symm (y₁, y₂)).val
         if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
            (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
            (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
           64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
                (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ)) else 0) =
        64 * (if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
             ((psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
              (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
      intro x₁ y₁ x₂ y₂; dsimp only
      set rx := ((ZMod.chineseRemainder hcop8L).symm (x₁, x₂)).val
      set ry := ((ZMod.chineseRemainder hcop8L).symm (y₁, y₂)).val
      have hx8 := crt_symm_dvd_left hcop8L x₁ x₂
      have hy8 := crt_symm_dvd_left hcop8L y₁ y₂
      have hxL := crt_symm_dvd_right hcop8L x₁ x₂
      have hyL := crt_symm_dvd_right hcop8L y₁ y₂
      have hrx_z8 : (rx : ZMod 8) = x₁ := by
        have h0 : (((rx : ℤ) - (x₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hx8
        push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
      have hry_z8 : (ry : ZMod 8) = y₁ := by
        have h0 : (((ry : ℤ) - (y₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hy8
        push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
      have h2x : (2 : ℤ) ∣ (rx : ℤ) ↔ x₁.val % 2 = 0 := by
        rcases hx8 with ⟨t, ht⟩; constructor
        · rintro ⟨s, hs⟩; omega
        · intro h0; exact ⟨((rx : ℤ) / 2), by omega⟩
      have h2y : ¬ (2 : ℤ) ∣ (ry : ℤ) ↔ y₁.val % 2 = 1 := by
        rcases hy8 with ⟨t, ht⟩; constructor
        · intro hnd; by_contra hne; apply hnd; exact ⟨((ry : ℤ) / 2), by omega⟩
        · rintro h1 ⟨s, hs⟩; omega
      have him_eq : ∀ w : GaussianInt, (((w * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ↔
          imMod8Pred w (x₁, y₁) := fun w => by
        unfold imMod8Pred; rw [gmul_im]; push_cast [hrx_z8, hry_z8]; rw [add_comm]
      rw [psiMod_mod_congr (z₁ := ⟨(rx : ℤ), (ry : ℤ)⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left g₁ g₂)) hxL)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left g₁ g₂)) hyL),
          psiMod_mod_congr (z₁ := ⟨(rx : ℤ), (ry : ℤ)⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right g₁ g₂)) hxL)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right g₁ g₂)) hyL)]
      have hcond_iff : ((2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
            (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
            (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1)) ↔
          (x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁)) := by
        rw [h2x, h2y, him_eq w₁, him_eq w₂]
      by_cases hc : x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁)
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]; ring
      · rw [ite_eq_right (fun h => hc (hcond_iff.mp h)), ite_eq_right hc]; ring
    simp_rw [hfac]
    calc _ = ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8, ∑ x₂ : ZMod L, ∑ y₂ : ZMod L,
              64 * (if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
              ((psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
               (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (64 * ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8,
            if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
          (∑ x₂ : ZMod L, ∑ y₂ : ZMod L,
            (psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
            (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; simp_rw [← Finset.mul_sum]
      _ = _ := by
            congr 1
            symm; rw [sum_range_eq_zmod_local (N := L)]
            exact Finset.sum_congr rfl fun _ _ => sum_range_eq_zmod_local (N := L) _
  have hc8_eq : (∑ x₈ : ZMod 8, ∑ y₈ : ZMod 8,
      if x₈.val % 2 = 0 ∧ y₈.val % 2 = 1 ∧ imMod8Pred w₁ (x₈, y₈) ∧ imMod8Pred w₂ (x₈, y₈) then (1 : ℝ) else 0) =
      dispC8 w₁ w₂ := by
    unfold dispC8 z8EvenOdd
    rw [Finset.sum_filter, ← Finset.sum_product']
    have huniv : (Finset.univ : Finset (ZMod 8)) ×ˢ (Finset.univ : Finset (ZMod 8)) = Finset.univ := by ext p; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h1 : z.1.val % 2 = 0 ∧ z.2.val % 2 = 1 <;>
    by_cases h2 : imMod8Pred w₁ z <;> by_cases h3 : imMod8Pred w₂ z <;> simp [h1, h2, h3]
  have horth := psiMod_orthogonality_lcm hg₁ hg₂ hsq₁ hsq₂ hprim₁ hprim₂
  dsimp only at horth
  rw [hrew, hc8_eq]
  have hP_eq : (P : ℝ) ^ 2 = 64 * (L : ℝ) ^ 2 := by dsimp only [P]; push_cast; ring
  have h1 : (1 / (P : ℝ) ^ 2) * (64 * dispC8 w₁ w₂ *
      ∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
        (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) =
      dispC8 w₁ w₂ * ((1 / (L : ℝ) ^ 2) *
        ∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
          (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
          (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
    rw [hP_eq]; ring
  rw [h1, horth]; split_ifs <;> ring

/-- At most `24 * (2 * N + 1)` tiles in `[-N, N]^2` cross the 8-line boundary of `pairSubBoxSet`. -/
private lemma card_tiles_cross_pairSubBoxSet_le {X H P N : ℕ} {w₁ w₂ : GaussianInt}
    (hP : 1 ≤ P) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (j₁ j₂ : ℕ) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun ab => tileCrossesSet P (pairSubBoxSet X H w₁ w₂ j₁ j₂) ab.1 ab.2)).card ≤
    24 * (2 * N + 1) := by
  set G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hne1 : (w₁.re : ℝ) ≠ 0 ∨ -(w₁.im : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    exact hw₁ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.1) (by simp; exact Int.cast_eq_zero.mp (neg_eq_zero.mp h.2)))
  have hne1' : (w₁.im : ℝ) ≠ 0 ∨ (w₁.re : ℝ) ≠ 0 := by
    by_contra h; push Not at h; exact hw₁ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.2) (by simp; exact Int.cast_eq_zero.mp h.1))
  have hne2 : (w₂.re : ℝ) ≠ 0 ∨ -(w₂.im : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    exact hw₂ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.1) (by simp; exact Int.cast_eq_zero.mp (neg_eq_zero.mp h.2)))
  have hne2' : (w₂.im : ℝ) ≠ 0 ∨ (w₂.re : ℝ) ≠ 0 := by
    by_contra h; push Not at h; exact hw₂ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.2) (by simp; exact Int.cast_eq_zero.mp h.1))
  set L1 := G.filter (fun ab => tileCrossesLine P (w₁.re : ℝ) (-(w₁.im : ℝ)) 2 ab.1 ab.2)
  set L2 := G.filter (fun ab => tileCrossesLine P (w₁.re : ℝ) (-(w₁.im : ℝ)) (2 * (boxK X : ℝ)) ab.1 ab.2)
  set L3 := G.filter (fun ab => tileCrossesLine P (w₂.re : ℝ) (-(w₂.im : ℝ)) 2 ab.1 ab.2)
  set L4 := G.filter (fun ab => tileCrossesLine P (w₂.re : ℝ) (-(w₂.im : ℝ)) (2 * (boxK X : ℝ)) ab.1 ab.2)
  set L5 := G.filter (fun ab => tileCrossesLine P (w₁.im : ℝ) (w₁.re : ℝ) ((subLeft X H j₁ : ℝ) ^ 2) ab.1 ab.2)
  set L6 := G.filter (fun ab => tileCrossesLine P (w₁.im : ℝ) (w₁.re : ℝ) ((subRight X H j₁ : ℝ) ^ 2) ab.1 ab.2)
  set L7 := G.filter (fun ab => tileCrossesLine P (w₂.im : ℝ) (w₂.re : ℝ) ((subLeft X H j₂ : ℝ) ^ 2) ab.1 ab.2)
  set L8 := G.filter (fun ab => tileCrossesLine P (w₂.im : ℝ) (w₂.re : ℝ) ((subRight X H j₂ : ℝ) ^ 2) ab.1 ab.2)
  have hsub : G.filter (fun ab => tileCrossesSet P (pairSubBoxSet X H w₁ w₂ j₁ j₂) ab.1 ab.2) ⊆
      (((L1 ∪ L2) ∪ (L3 ∪ L4)) ∪ ((L5 ∪ L6) ∪ (L7 ∪ L8))) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hG, ⟨z₁, hz₁, hin⟩, ⟨z₂, hz₂, hout⟩⟩
    have hz1c := tileBox_subset_closed P ab.1 ab.2 hz₁
    have hz2c := tileBox_subset_closed P ab.1 ab.2 hz₂
    rcases hin with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hre : ∀ w z, (w.re : ℝ) * z.1 + (-(w.im : ℝ)) * z.2 = reProdR w z := fun w z => by unfold reProdR; ring
    have him : ∀ w z, (w.im : ℝ) * z.1 + (w.re : ℝ) * z.2 = imProdR w z := fun w z => by unfold imProdR; ring
    by_cases f1 : (2 : ℝ) ≤ reProdR w₁ z₂
    · by_cases f2 : reProdR w₁ z₂ ≤ 2 * (boxK X : ℝ)
      · by_cases f3 : (2 : ℝ) ≤ reProdR w₂ z₂
        · by_cases f4 : reProdR w₂ z₂ ≤ 2 * (boxK X : ℝ)
          · by_cases f5 : (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ z₂
            · by_cases f6 : imProdR w₁ z₂ ≤ (subRight X H j₁ : ℝ) ^ 2
              · by_cases f7 : (subLeft X H j₂ : ℝ) ^ 2 < imProdR w₂ z₂
                · have f8 : (subRight X H j₂ : ℝ) ^ 2 < imProdR w₂ z₂ := by
                    by_contra hle; push Not at hle; exact hout ⟨f1, f2, f3, f4, f5, f6, f7, hle⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [him]; exact h8⟩, ⟨z₂, hz2c, by rw [him]; exact f8.le⟩⟩)))
                · push Not at f7
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [him]; exact f7⟩, ⟨z₁, hz1c, by rw [him]; exact h7.le⟩⟩)))
              · push Not at f6
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [him]; exact h6⟩, ⟨z₂, hz2c, by rw [him]; exact f6.le⟩⟩)))
            · push Not at f5
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [him]; exact f5⟩, ⟨z₁, hz1c, by rw [him]; exact h5.le⟩⟩)))
          · push Not at f4
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [hre]; exact h4⟩, ⟨z₂, hz2c, by rw [hre]; exact f4.le⟩⟩)))
        · push Not at f3
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [hre]; exact f3.le⟩, ⟨z₁, hz1c, by rw [hre]; exact h3⟩⟩)))
      · push Not at f2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [hre]; exact h2⟩, ⟨z₂, hz2c, by rw [hre]; exact f2.le⟩⟩)))
    · push Not at f1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [hre]; exact f1.le⟩, ⟨z₁, hz1c, by rw [hre]; exact h1⟩⟩)))
  have c1 : L1.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1
  have c2 : L2.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1
  have c3 : L3.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2
  have c4 : L4.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2
  have c5 : L5.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1'
  have c6 : L6.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1'
  have c7 : L7.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2'
  have c8 : L8.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2'
  have h0 := Finset.card_le_card hsub
  have u1 := Finset.card_union_le ((L1 ∪ L2) ∪ (L3 ∪ L4)) ((L5 ∪ L6) ∪ (L7 ∪ L8))
  have u2 := Finset.card_union_le (L1 ∪ L2) (L3 ∪ L4)
  have u3 := Finset.card_union_le (L5 ∪ L6) (L7 ∪ L8)
  have u4 := Finset.card_union_le L1 L2; have u5 := Finset.card_union_le L3 L4
  have u6 := Finset.card_union_le L5 L6; have u7 := Finset.card_union_le L7 L8
  omega

/-- Per-quadruple `(g₁, g₂, j₁, j₂)` periodic lattice-to-integral bound for `dispModelE²`. -/
private lemma dispL2_per_4_bound {X z₀ H M G₀ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    {g₁ g₂ j₁ j₂ : ℕ} (hg₁ : g₁ ∈ oddSqfUpTo G₀) (hg₂ : g₂ ∈ oddSqfUpTo G₀)
    (hj₁ : j₁ ∈ Finset.range H) (_hj₂ : j₂ ∈ Finset.range H) :
    |((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
      (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
      ((∑ z ∈ zBox X M,
        if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
          (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
            64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0) else 0) -
       (if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0) *
        (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal)| ≤
    600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 := by
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hw₁_ne : w₁ ≠ 0 := fun h0 => by rw [h0] at hpp1; simp [Zsqrtd.norm] at hpp1; omega
  have hw₂_ne : w₂ ≠ 0 := fun h0 => by rw [h0] at hpp2; simp [Zsqrtd.norm] at hpp2; omega
  have hg₁' := mem_oddSqfUpTo_iff.mp hg₁; have hg₂' := mem_oddSqfUpTo_iff.mp hg₂
  set L := Nat.lcm g₁ g₂; set P := 8 * L
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hP_pos : 1 ≤ P := by omega
  have hL_le : L ≤ G₀ ^ 2 :=
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul g₁ g₂)).trans
      (by rw [sq]; exact Nat.mul_le_mul hg₁'.2.1 hg₂'.2.1)
  have hP_le : (P : ℝ) ≤ 8 * (G₀ : ℝ) ^ 2 := by exact_mod_cast (show P ≤ 8 * G₀ ^ 2 by omega)
  set N : ℕ := Nat.sqrt (X / M) / P + 1
  let A : ℤ × ℤ → ℝ := fun xy =>
    let z : GaussianInt := ⟨xy.1, xy.2⟩
    if (2 : ℤ) ∣ xy.1 ∧ ¬ (2 : ℤ) ∣ xy.2 ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
      64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0
  have hA_per : ∀ x y dx dy : ℤ, A (x + dx * (P : ℤ), y + dy * (P : ℤ)) = A (x, y) := by
    intro x y dx dy; dsimp only [A]
    have hP8 : (8 : ℤ) ∣ (P : ℤ) := ⟨(L : ℤ), by dsimp only [P]; push_cast; ring⟩
    have h2x : (2 : ℤ) ∣ (x + dx * (P : ℤ)) ↔ (2 : ℤ) ∣ x :=
      dvd_add_left (dvd_mul_of_dvd_right (dvd_trans ⟨4, by norm_num⟩ hP8) _)
    have h2y : ¬ (2 : ℤ) ∣ (y + dy * (P : ℤ)) ↔ ¬ (2 : ℤ) ∣ y :=
      not_congr (dvd_add_left (dvd_mul_of_dvd_right (dvd_trans ⟨4, by norm_num⟩ hP8) _))
    have hP8z : (P : ZMod 8) = 0 := by
      rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hP8
    have h8x : ((x + dx * (P : ℤ) : ℤ) : ZMod 8) = (x : ZMod 8) := by
      push_cast; rw [hP8z]; ring
    have h8y : ((y + dy * (P : ℤ) : ℤ) : ZMod 8) = (y : ZMod 8) := by
      push_cast; rw [hP8z]; ring
    have him8 : ∀ w : GaussianInt,
        (((w * (⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ↔
        (((w * (⟨x, y⟩ : GaussianInt)).im : ZMod 8) = 1) := fun w => by
      rw [gmul_im, gmul_im]; push_cast [h8x, h8y]; rfl
    have hpg1 : (g₁ : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_left g₁ g₂) ⟨8, by dsimp only [P]; ring⟩)
    have hpg2 : (g₂ : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_right g₁ g₂) ⟨8, by dsimp only [P]; ring⟩)
    rw [psiMod_mod_congr (z₁ := ⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩) (z₂ := ⟨x, y⟩)
          (by simpa using dvd_mul_of_dvd_right hpg1 dx) (by simpa using dvd_mul_of_dvd_right hpg1 dy),
        psiMod_mod_congr (z₁ := ⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩) (z₂ := ⟨x, y⟩)
          (by simpa using dvd_mul_of_dvd_right hpg2 dx) (by simpa using dvd_mul_of_dvd_right hpg2 dy)]
    simp only [h2x, h2y, him8 w₁, him8 w₂]
  have hA_bd : ∀ x y : ℤ, |A (x, y)| ≤ 64 := fun x y => by
    dsimp only [A]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      have b1 := abs_psiMod_div_totient_le_one hg₁'.1 hg₁'.2.2.2 w₁ ⟨x, y⟩
      have b2 := abs_psiMod_div_totient_le_one hg₂'.1 hg₂'.2.2.2 w₂ ⟨x, y⟩
      nlinarith [abs_nonneg (psiMod g₁ w₁ ⟨x, y⟩ / (Nat.totient g₁ : ℝ)),
                 abs_nonneg (psiMod g₂ w₂ ⟨x, y⟩ / (Nat.totient g₂ : ℝ))]
    · rw [abs_zero]; norm_num
  have hS_sub : pairSubBoxSet X H w₁ w₂ j₁ j₂ ⊆
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) := by
    intro z hz
    have hz_norm : z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) := by
      have hR_le : (subRight X H j₁ : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast subRight_le_boxP2 hX hH (Finset.mem_range.mp hj₁)
      have him_le : imProdR w₁ z ≤ (boxP2 X : ℝ) ^ 2 :=
        hz.2.2.2.2.2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
      have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + ((boxP2 X : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) := by
        have hcast : (((2 * boxK X) ^ 2 + (boxP2 X) ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast box_sum_le (X := X) (k := boxK X) (b := boxP2 X) le_rfl le_rfl
        push_cast at hcast; linarith
      have hwn_ge : (M : ℝ) ≤ (w₁.norm : ℝ) := by exact_mod_cast hpp1.1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hre_sq : (reProdR w₁ z) ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith [hz.1]) hz.2.1 2
      have him_sq : (imProdR w₁ z) ^ 2 ≤ ((boxP2 X : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (le_trans (sq_nonneg _) hz.2.2.2.2.1.le) him_le 2
      have hnorm_eq := reProdR_sq_add_imProdR_sq w₁ z
      rw [le_div_iff₀ hM_pos]
      have h1 : (M : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ≤ (w₁.norm : ℝ) * (z.1 ^ 2 + z.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hwn_ge (by positivity)
      linarith
    have hNP : Real.sqrt ((X : ℝ) / (M : ℝ)) < (N : ℝ) * (P : ℝ) := by
      have hsq : Real.sqrt ((X : ℝ) / (M : ℝ)) < (Nat.sqrt (X / M) : ℝ) + 1 := by
        have h1 : (X : ℝ) / (M : ℝ) < ((Nat.sqrt (X / M) : ℝ) + 1) ^ 2 := by
          have hdiv : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            rw [div_lt_iff₀ hM_pos]
            have hlt : X < (X / M + 1) * M := by rw [mul_comm]; exact Nat.lt_mul_div_succ X (by omega)
            have hltR : (X : ℝ) < (((X / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
            linarith
          have hsq' : ((X / M : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt (X / M) : ℝ) + 1) ^ 2 := by
            have hlt := Nat.lt_succ_sqrt (X / M)
            have hnat : X / M + 1 ≤ (Nat.sqrt (X / M) + 1) ^ 2 := by
              rw [sq]; exact Nat.succ_le_of_lt (by simpa [Nat.succ_eq_add_one] using hlt)
            exact_mod_cast hnat
          linarith
        exact (Real.sqrt_lt' (by positivity)).mpr h1
      have hNP_nat : Nat.sqrt (X / M) + 1 ≤ N * P := by
        dsimp only [N]; have := Nat.lt_mul_div_succ (Nat.sqrt (X / M)) (by omega : 0 < P)
        rw [mul_comm] at this; omega
      have hNP_R : (Nat.sqrt (X / M) : ℝ) + 1 ≤ (N : ℝ) * (P : ℝ) := by exact_mod_cast hNP_nat
      linarith
    have hx_abs : |z.1| ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hz_norm, sq_nonneg z.2])
    have hy_abs : |z.2| ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hz_norm, sq_nonneg z.1])
    have hP_R : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [abs_le] at hx_abs hy_abs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; linarith)
  -- Match zBox sum with boxInt sum
  set boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
  have hz_eq_box : (∑ z ∈ zBox X M, if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then A (z.re, z.im) else 0) =
      ∑ x ∈ boxInt, ∑ y ∈ boxInt, if ((x : ℝ), (y : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then A (x, y) else 0 := by
    rw [← Finset.sum_product']
    have hsub_z : (zBox X M).filter (fun z => ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂) =
        ((boxInt ×ˢ boxInt).filter (fun xy => ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂)).image
          (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, boxInt, Finset.mem_Ico]
      constructor
      · rintro ⟨_, hzS⟩
        have hzb := hS_sub hzS
        have hx1 : -(N : ℤ) * (P : ℤ) ≤ z.re := by
          have h1 := hzb.1.1; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((-(N : ℤ) * (P : ℤ) : ℤ) : ℝ) ≤ (z.re : ℝ))
        have hx2 : z.re < ((N : ℤ) + 1) * (P : ℤ) := by
          have h1 := hzb.1.2; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : (z.re : ℝ) < ((((N : ℤ) + 1) * (P : ℤ) : ℤ) : ℝ))
        have hy1 : -(N : ℤ) * (P : ℤ) ≤ z.im := by
          have h1 := hzb.2.1; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((-(N : ℤ) * (P : ℤ) : ℤ) : ℝ) ≤ (z.im : ℝ))
        have hy2 : z.im < ((N : ℤ) + 1) * (P : ℤ) := by
          have h1 := hzb.2.2; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : (z.im : ℝ) < ((((N : ℤ) + 1) * (P : ℤ) : ℤ) : ℝ))
        exact ⟨(z.re, z.im), ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hzS⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨_, hzS⟩, rfl⟩
        have hR_le : (subRight X H j₁ : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast subRight_le_boxP2 hX hH (Finset.mem_range.mp hj₁)
        have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + ((boxP2 X : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) := by
          have hcast : (((2 * boxK X) ^ 2 + (boxP2 X) ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast box_sum_le (X := X) (k := boxK X) (b := boxP2 X) le_rfl le_rfl
          push_cast at hcast; linarith
        have him_le : imProdR w₁ ((x : ℝ), (y : ℝ)) ≤ (boxP2 X : ℝ) ^ 2 :=
          hzS.2.2.2.2.2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
        have hre_sq : (reProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hzS.1]) hzS.2.1 2
        have him_sq : (imProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 ≤ ((boxP2 X : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (le_trans (sq_nonneg _) hzS.2.2.2.2.1.le) him_le 2
        have hnorm_eq := reProdR_sq_add_imProdR_sq w₁ ((x : ℝ), (y : ℝ))
        have hwn_ge : (M : ℝ) ≤ (w₁.norm : ℝ) := by exact_mod_cast hpp1.1
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hz_norm_R : ((⟨x, y⟩ : GaussianInt).norm : ℝ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by rw [gnorm_eq]; push_cast; ring
        have hzn_pos : (1 : ℤ) ≤ (⟨x, y⟩ : GaussianInt).norm := by
          have h4 : (4 : ℝ) ≤ (reProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hzS.1 2; linarith
          have hprod_pos : (0 : ℝ) < (w₁.norm : ℝ) * ((⟨x, y⟩ : GaussianInt).norm : ℝ) := by
            rw [hz_norm_R]; linarith [hnorm_eq, sq_nonneg (imProdR w₁ ((x : ℝ), (y : ℝ)))]
          have hwn_pos : (0 : ℝ) < (w₁.norm : ℝ) := by linarith
          have hzn_rpos : (0 : ℝ) < ((⟨x, y⟩ : GaussianInt).norm : ℝ) := pos_of_mul_pos_right hprod_pos hwn_pos.le
          have : (0 : ℤ) < (⟨x, y⟩ : GaussianInt).norm := by exact_mod_cast hzn_rpos
          omega
        have hzn_le : (⟨x, y⟩ : GaussianInt).norm ≤ (X / M : ℤ) := by
          have hmul : (M : ℤ) * (⟨x, y⟩ : GaussianInt).norm ≤ (X : ℤ) := by
            have hmulR : (M : ℝ) * ((⟨x, y⟩ : GaussianInt).norm : ℝ) ≤ (X : ℝ) := by
              rw [hz_norm_R]
              have h1 : (M : ℝ) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤ (w₁.norm : ℝ) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hwn_ge (by positivity)
              linarith
            exact_mod_cast hmulR
          have hnat : (⟨x, y⟩ : GaussianInt).norm.natAbs ≤ X / M := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
            have h1 : ((M * (⟨x, y⟩ : GaussianInt).norm.natAbs : ℕ) : ℤ) ≤ (X : ℤ) := by
              rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ (⟨x, y⟩ : GaussianInt).norm)]; exact hmul
            rw [mul_comm] at h1; exact_mod_cast h1
          have : ((⟨x, y⟩ : GaussianInt).norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hnat
          rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ (⟨x, y⟩ : GaussianInt).norm)] at this
        exact ⟨mem_zBox_iff.mpr ⟨hzn_pos, hzn_le⟩, hzS⟩
    rw [← Finset.sum_filter (s := zBox X M), ← Finset.sum_filter (s := boxInt ×ˢ boxInt), hsub_z,
      Finset.sum_image (fun a _ b _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h))]
  have htiling := abs_periodic_sum_sub_integral_le (N := N) hP_pos A 64 (by norm_num) hA_per hA_bd
    (pairSubBoxSet X H w₁ w₂ j₁ j₂) (measurableSet_pairSubBoxSet hdet j₁ j₂) hS_sub (24 * (2 * N + 1))
    (card_tiles_cross_pairSubBoxSet_le hP_pos hw₁_ne hw₂_ne j₁ j₂)
  dsimp only at htiling
  have havg_eq := mod8_lcm_psiMod_avg hg₁'.1 hg₂'.1 hg₁'.2.2.1 hg₂'.2.2.1 hg₁'.2.2.2 hg₂'.2.2.2 hpp1.2.2.2 hpp2.2.2.2
  dsimp only at havg_eq
  rw [havg_eq] at htiling
  rw [hz_eq_box, abs_mul]
  have hc1_nn : 0 ≤ ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ :=
    div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j₁)
  have hc2_nn : 0 ≤ ((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂ :=
    div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j₂)
  have hc1_le : ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ ≤ 1 / (boxP1 X : ℝ) :=
    subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j₁) hH hH4; omega)
  have hc2_le : ((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂ ≤ 1 / (boxP1 X : ℝ) :=
    subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j₂) hH hH4; omega)
  rw [abs_of_nonneg (mul_nonneg hc1_nn hc2_nn)]
  have hNP_bd : (P : ℝ) ^ 2 * ((24 * (2 * N + 1) : ℕ) : ℝ) ≤
      24 * (16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + 192 * (G₀ : ℝ) ^ 4) := by
    have hN_le : (N : ℝ) * (P : ℝ) ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) + (P : ℝ) := by
      have h1 : (Nat.sqrt (X / M) / P : ℕ) * P ≤ Nat.sqrt (X / M) := Nat.div_mul_le_self _ _
      have h2 : (Nat.sqrt (X / M) : ℝ) ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        have h3 : ((Nat.sqrt (X / M) ^ 2 : ℕ) : ℝ) ≤ ((X / M : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le (X / M))
        have h4 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
        push_cast at h3; linarith
      have h1R : ((Nat.sqrt (X / M) / P : ℕ) : ℝ) * (P : ℝ) ≤ (Nat.sqrt (X / M) : ℝ) := by exact_mod_cast h1
      dsimp only [N]; push_cast; linarith
    have hP2_le : (P : ℝ) ^ 2 ≤ 64 * (G₀ : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg P) hP_le 2; linarith
    push_cast
    have h1 : (P : ℝ) ^ 2 * (24 * (2 * (N : ℝ) + 1)) = 24 * (2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) + (P : ℝ) ^ 2) := by ring
    rw [h1]
    have h2 : 2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) ≤ 2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 2 * (P : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ 2 * (P : ℝ) by positivity)
      linarith [show 2 * (P : ℝ) * (Real.sqrt ((X : ℝ) / (M : ℝ)) + (P : ℝ)) =
        2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 2 * (P : ℝ) ^ 2 by ring]
    have h3 : 2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) ≤ 16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  calc _ ≤ ((1 / (boxP1 X : ℝ)) * (1 / (boxP1 X : ℝ))) * (2 * 64 * (P : ℝ) ^ 2 * ((24 * (2 * N + 1) : ℕ) : ℝ)) :=
        mul_le_mul (mul_le_mul hc1_le hc2_le hc2_nn (by positivity)) htiling (abs_nonneg _) (by positivity)
    _ ≤ (1 / (boxP1 X : ℝ) ^ 2) * (128 * (24 * (16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + 192 * (G₀ : ℝ) ^ 4))) := by
        have h1 : (1 / (boxP1 X : ℝ)) * (1 / (boxP1 X : ℝ)) = 1 / (boxP1 X : ℝ) ^ 2 := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ ≤ 600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 := by
        rw [one_div, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hnn1 : 0 ≤ (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) := by positivity
        have hnn2 : 0 ≤ (G₀ : ℝ) ^ 4 := by positivity
        linarith

/-- **Theorem 2a**: Exact `L²` identity for `dispModelE X z₀ H M G₀` against `dispMainTerm X z₀ H M G₀`. -/
theorem dispModelE_sq_sum_sub_main_le {X z₀ H M G₀ : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hXM : M ≤ X) (hG₀ : 1 ≤ G₀) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∑ z ∈ zBox X M, (dispModelE X z₀ H M G₀ z) ^ 2) - dispMainTerm X z₀ H M G₀| ≤
      10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 +
      200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 +
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Pset := primaryPrimitiveSet M
  set Gset := oddSqfUpTo G₀
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hGset_card : (Gset.card : ℝ) ≤ (G₀ : ℝ) := by
    have : Gset.card ≤ (Finset.Icc 1 G₀).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Gset.card ≤ G₀)
  -- Expand (dispModelE z)^2 into diagonal (w₁ = w₂) + off-diagonal (detIm w₁ w₂ ≠ 0)
  let termW : GaussianInt → GaussianInt → ℝ := fun w z =>
    if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)
    else 0
  have hdisp_eq : ∀ z, dispModelE X z₀ H M G₀ z = ∑ w ∈ Pset, termW w z := by
    intro z; unfold dispModelE
    by_cases hpar : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im
    · rw [ite_eq_left hpar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [termW]
      by_cases him : ((w * z).im : ZMod 8) = 1
      · rw [ite_eq_left him, ite_eq_left ⟨hpar.1, hpar.2, him⟩]; ring
      · rw [ite_eq_right him, ite_eq_right (fun h => him h.2.2), mul_zero]
    · rw [ite_eq_right hpar]; symm
      exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => hpar ⟨h.1, h.2.1⟩)
  have hsq_split : (∑ z ∈ zBox X M, (dispModelE X z₀ H M G₀ z) ^ 2) =
      (∑ z ∈ zBox X M, ∑ w ∈ Pset, (termW w z) ^ 2) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        ∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) := by
    have h1 : ∀ z ∈ zBox X M, (dispModelE X z₀ H M G₀ z) ^ 2 =
        (∑ w ∈ Pset, (termW w z) ^ 2) +
        ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), termW w₁ z * termW w₂ z := by
      intro z _; rw [hdisp_eq z, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      have hsplit2 : (∑ w₂ ∈ Pset, termW w₁ z * termW w₂ z) =
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ = 0), termW w₁ z * termW w₂ z) +
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), termW w₁ z * termW w₂ z) := by
        simpa only [ne_eq] using (Finset.sum_filter_add_sum_filter_not Pset (fun w₂ => detIm w₁ w₂ = 0) _).symm
      rw [hsplit2]; congr 1
      have hfilt_eq : Pset.filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
        ext w₂; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hw₂, hd⟩ => ((detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₂).mp hd).symm,
               fun h => h.symm ▸ ⟨hw₁, (detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₁).mpr rfl⟩⟩
      rw [hfilt_eq, Finset.sum_singleton, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Diagonal bound: ≤ 10368 * G₀^2 * X / P₁^2
  have hdiag : |∑ z ∈ zBox X M, ∑ w ∈ Pset, (termW w z) ^ 2| ≤
      10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt : ∀ w z, (termW w z) ^ 2 ≤ 64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2 := by
      intro w z; dsimp only [termW]; split_ifs
      · have hbd_nn := boxDensityF_nonneg X z₀ H w ((z.re : ℝ), (z.im : ℝ))
        have hbd_le := boxDensityF_le (z₀ := z₀) (H := H) hX w ((z.re : ℝ), (z.im : ℝ))
        have hpsi : |∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ (G₀ : ℝ) := by
          calc _ ≤ ∑ g ∈ Gset, |psiMod g w z / (Nat.totient g : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _g ∈ Gset, (1 : ℝ) := Finset.sum_le_sum fun g hg => by
                have hg' := mem_oddSqfUpTo_iff.mp hg
                exact abs_psiMod_div_totient_le_one hg'.1 hg'.2.2.2 w z
            _ = (Gset.card : ℝ) := by simp
            _ ≤ (G₀ : ℝ) := hGset_card
        have habs : |8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
            ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_of_nonneg hbd_nn]
          calc _ ≤ 8 * (1 / (boxP1 X : ℝ)) * (G₀ : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hbd_le (by norm_num)) hpsi (abs_nonneg _) (by positivity)
            _ = 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by ring
        calc _ = |8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
                  ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2 := by ring
      · rw [zero_pow (by norm_num)]; positivity
    have hcardZ : ((zBox X M).card : ℝ) ≤ 9 * ((X : ℝ) / (M : ℝ)) := by
      have h1 : (zBox X M).card ≤ 9 * (X / M) := card_zBox_le (Nat.div_pos hXM (by omega))
      have h2 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h3 : ((zBox X M).card : ℝ) ≤ 9 * ((X / M : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hcardP : (Pset.card : ℝ) ≤ 18 * (M : ℝ) := by exact_mod_cast card_primaryPrimitiveSet_le hM
    calc _ ≤ ∑ _z ∈ zBox X M, ∑ _w ∈ Pset, (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hpt w z
      _ = ((zBox X M).card : ℝ) * (Pset.card : ℝ) * (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (9 * ((X : ℝ) / (M : ℝ))) * (18 * (M : ℝ)) * (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcardZ hcardP (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 := by
          have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp [hM_ne]; ring
  -- Off-diagonal: lattice sum vs continuous integral for each (w₁, w₂)
  have hoff_lattice : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      |(∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) -
        dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)| ≤
      600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by
    intro w₁ hw₁ w₂ hw₂; dsimp only
    have hw₂P : w₂ ∈ Pset := (Finset.mem_filter.mp hw₂).1
    have hdet : detIm w₁ w₂ ≠ 0 := (Finset.mem_filter.mp hw₂).2
    have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁; have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂P
    have hw₁_ne : w₁ ≠ 0 := fun h0 => by rw [h0] at hpp1; simp [Zsqrtd.norm] at hpp1; omega
    have hw₂_ne : w₂ ≠ 0 := fun h0 => by rw [h0] at hpp2; simp [Zsqrtd.norm] at hpp2; omega
    -- Expand z-sum over g₁, g₂ ∈ Gset and j₁, j₂ ∈ range H
    have hLHS_exp : (∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) =
        ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ∑ z ∈ zBox X M,
            if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧
                  (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
                64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0)
            else 0 := by
      have h1 : ∀ z ∈ zBox X M, termW w₁ z * termW w₂ z =
          ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
            (if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧
                  (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
                64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0) else 0) := by
        intro z _
        have hprod := boxDensityF_mul_eq_sum_indicators (X := X) (z₀ := z₀) (H := H) w₁ w₂ ((z.re : ℝ), (z.im : ℝ))
        dsimp only [termW]
        by_cases hc : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1)
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1⟩, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.2⟩]
          have hfact : (8 * boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₁ z / (Nat.totient g : ℝ)) *
              (8 * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₂ z / (Nat.totient g : ℝ)) =
              (boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ))) *
              (∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, 64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) := by
            have h64 : (∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, 64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) =
                64 * ((∑ g₁ ∈ Gset, psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (∑ g₂ ∈ Gset, psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) := by
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₂ _ => by ring
            rw [h64]; ring
          rw [hfact, hprod, Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          calc _ = ∑ j₁ ∈ Finset.range H, ∑ g₁ ∈ Gset, ∑ j₂ ∈ Finset.range H, ∑ g₂ ∈ Gset,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ g₂ ∈ Gset,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ g₂ ∈ Gset, ∑ j₂ ∈ Finset.range H,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ =>
                  Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
                  rw [ite_eq_left hc]; by_cases hm : ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂
                  · rw [Set.indicator_of_mem hm, ite_eq_left hm]
                  · rw [Set.indicator_of_notMem hm, ite_eq_right hm, zero_mul, mul_zero]
        · have hlhs0 : (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) then
              8 * boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₁ z / (Nat.totient g : ℝ) else 0) *
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₂ * z).im : ZMod 8) = 1) then
              8 * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₂ z / (Nat.totient g : ℝ) else 0) = 0 := by
            by_cases h1 : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1)
            · have h2 : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₂ * z).im : ZMod 8) = 1)) := fun h => hc ⟨h1.1, h1.2.1, h1.2.2, h.2.2⟩
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
          rw [hlhs0]; symm
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hc, ite_self, mul_zero]
      rw [Finset.sum_congr rfl h1]
      calc _ = ∑ g₁ ∈ Gset, ∑ z ∈ zBox X M, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, _ := Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ z ∈ zBox X M, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ z ∈ zBox X M, ∑ j₂ ∈ Finset.range H, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ z ∈ zBox X M, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by simp_rw [← Finset.mul_sum]
    -- Expand RHS integral over g₁, g₂ ∈ Gset and j₁, j₂ ∈ range H
    have hRHS_exp : dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
          (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
        ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ((if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0) *
           (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal) := by
      have hint_exp : (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
          ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
            (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal := by
        rw [funext (boxDensityF_mul_eq_sum_indicators w₁ w₂),
          integral_finsetSum _ (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [integral_finsetSum _ (fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [integral_indicator_const _ (measurableSet_pairSubBoxSet hdet j₁ j₂), smul_eq_mul, mul_comm]; rfl
      have hdiag_g : dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
            (1 : ℝ) / (Nat.totient g : ℝ)) =
          ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
        have hodd₁ := (mem_oddSqfUpTo_iff.mp hg₁).2.2.1
        have hiff := odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) hodd₁
        dsimp only at hiff
        rw [Finset.sum_eq_single g₁]
        · by_cases hd : (g₁ : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left (hiff.mpr hd), ite_eq_left ⟨rfl, hd⟩]
          · rw [ite_eq_right (fun h => hd (hiff.mp h)), mul_zero, ite_eq_right (fun h => hd h.2)]
        · intro g₂ _ hne; exact ite_eq_right (fun h => hne h.1.symm)
        · intro hnot; exact absurd hg₁ hnot
      rw [hdiag_g, hint_exp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hLHS_exp, hRHS_exp]
    -- Sum dispL2_per_4_bound over g₁, g₂ ∈ Gset and j₁, j₂ ∈ range H
    have h4sum : |(∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ∑ z ∈ zBox X M, if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
            (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
              64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0) else 0) -
        ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ((if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0) *
           (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal)| ≤
        600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      calc _ ≤ ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 :=
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g₂ hg₂ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ hj₁ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ hj₂ =>
                    dispL2_per_4_bound (z₀ := z₀) hX hH hH4 hM hG₀ hw₁ hw₂P hdet hg₁ hg₂ hj₁ hj₂)))))
        _ = (Gset.card : ℝ) ^ 2 * (H : ℝ) ^ 2 *
              (600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (G₀ : ℝ) ^ 2 * (H : ℝ) ^ 2 *
              (600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hGset_card 2) (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    exact h4sum
  -- Combine diagonal + off-diagonal lattice-to-integral + Theorem 1 integral-to-pairInteriorSum
  rw [hsq_split]
  set S_off := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), ∑ z ∈ zBox X M, termW w₁ z * termW w₂ z
  set S_int := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
    dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
  have h1 : |S_off - S_int| ≤
      200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by
    dsimp only [S_off, S_int]; simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ _w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => hoff_lattice w₁ hw₁ w₂ hw₂))
      _ ≤ ∑ _w₁ ∈ Pset, ∑ _w₂ ∈ Pset,
            600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (Pset.card : ℝ) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (18 * (M : ℝ)) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_primaryPrimitiveSet_le hM) 2) (by positivity)
      _ ≤ _ := by
            have hnn : 0 ≤ (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by positivity
            have heq1 : (18 * (M : ℝ)) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) =
              194400000 * ((M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by ring
            have heq2 : 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 =
              200000000 * ((M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by ring
            linarith
  have h2 : |S_int - dispMainTerm X z₀ H M G₀| ≤
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by
    dsimp only [S_int]; unfold dispMainTerm; dsimp only [Pset, Gset]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (64 * (H : ℝ) * (W : ℝ) ^ 2) *
                ((∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => ?_))
            have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
            have hpp2 := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1
            have hdet := (Finset.mem_filter.mp hw₂).2
            rw [abs_mul, abs_mul, abs_of_nonneg (dispC8_nonneg w₁ w₂),
              abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
            have hthm1 := boxDensityF_integral_sub_pairInteriorSum_le_pure (z₀ := z₀) hX hH hH4 hdet
            dsimp only at hthm1
            calc _ ≤ 4 * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                      (1 : ℝ) / (Nat.totient g : ℝ)) * ((16 * (H : ℝ) * (W : ℝ) ^ 2) / ((detIm w₁ w₂).natAbs : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (dispC8_le_four hpp1.2.2.1 hpp2.2.2.1)
                    (Finset.sum_nonneg fun _ _ => by positivity)) hthm1 (abs_nonneg _) (by positivity)
              _ = _ := by ring
      _ = (64 * (H : ℝ) * (W : ℝ) ^ 2) * ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
              (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) := by simp_rw [← Finset.mul_sum]
      _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_detIm_div_totient_le hM hG₀) (by positivity)
      _ = _ := by ring
  have hid : (∑ z ∈ zBox X M, ∑ w ∈ Pset, (termW w z) ^ 2) + S_off - dispMainTerm X z₀ H M G₀ =
      (∑ z ∈ zBox X M, ∑ w ∈ Pset, (termW w z) ^ 2) + ((S_off - S_int) + (S_int - dispMainTerm X z₀ H M G₀)) := by ring
  rw [hid]
  have t1 := abs_add_le (∑ z ∈ zBox X M, ∑ w ∈ Pset, (termW w z) ^ 2) ((S_off - S_int) + (S_int - dispMainTerm X z₀ H M G₀))
  have t2 := abs_add_le (S_off - S_int) (S_int - dispMainTerm X z₀ H M G₀)
  linarith

end DispL2


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
