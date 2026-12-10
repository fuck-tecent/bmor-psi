import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229

namespace AlpogeCubic229

open Polynomial NumberField Ideal
open scoped BigOperators

noncomputable section

/-! ### Norm surjectivity `N : (OK229 / q OK229)ˣ → (ZMod q)ˣ` for every `q ≥ 1` -/

/-- `ℤ`-basis `1, α229, α229^2` of `OK229` indexed explicitly by `Fin 3`. -/
def basisZ : Module.Basis (Fin 3) ℤ OK229 := pbZ.basis

theorem basisZ_apply (i : Fin 3) : basisZ i = α229 ^ (i : ℕ) :=
  pbZ.basis_eq_pow i

/-- Reconstruct an element of `OK229` from its `ℤ`-coordinates `(c 0, c 1, c 2)`. -/
def fromCoordsZ (c : Fin 3 → ℤ) : OK229 :=
  (c 0 : OK229) + (c 1 : OK229) * α229 + (c 2 : OK229) * α229 ^ 2

@[simp] theorem fromCoordsZ_coordsZ (x : OK229) : fromCoordsZ (coordsZ x) = x :=
  (eq_sum_coordsZ x).symm

theorem coordsZ_fromCoordsZ (c : Fin 3 → ℤ) : coordsZ (fromCoordsZ c) = c := by
  ext i
  have h1 : fromCoordsZ c = ∑ j : Fin 3, c j • basisZ j := by
    rw [Fin.sum_univ_three]
    simp only [basisZ_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      fromCoordsZ, zsmul_eq_mul, mul_one]
  change basisZ.repr (fromCoordsZ c) i = c i
  rw [h1, Fin.sum_univ_three]
  simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  fin_cases i <;> simp

/-- Explicit matrix of left multiplication by `x = c0 + c1 α + c2 α^2` in basis `1, α, α^2`,
and congruence of `Algebra.norm ℤ` modulo `q`. -/
theorem norm_mod_eq_of_coords_mod {q : ℕ} (x y : OK229)
    (h : ∀ i : Fin 3, (coordsZ x i : ZMod q) = (coordsZ y i : ZMod q)) :
    (Algebra.norm ℤ x : ZMod q) = (Algebra.norm ℤ y : ZMod q) := by
  have hdiff : ∃ z : OK229, x - y = (q : OK229) * z := by
    have hdvd : ∀ i : Fin 3, (q : ℤ) ∣ (coordsZ x i - coordsZ y i) := fun i => by
      have h0 : ((coordsZ x i - coordsZ y i : ℤ) : ZMod q) = 0 := by
        rw [Int.cast_sub, h i, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    choose k hk using hdvd
    refine ⟨fromCoordsZ k, ?_⟩
    have hx := eq_sum_coordsZ x
    have hy := eq_sum_coordsZ y
    rw [hx, hy]
    have h0 : ((coordsZ x 0 : OK229) - (coordsZ y 0 : OK229)) = (q : OK229) * (k 0 : OK229) := by
      have := congrArg (Int.cast (R := OK229)) (hk 0); push_cast at this; exact this
    have h1 : ((coordsZ x 1 : OK229) - (coordsZ y 1 : OK229)) = (q : OK229) * (k 1 : OK229) := by
      have := congrArg (Int.cast (R := OK229)) (hk 1); push_cast at this; exact this
    have h2 : ((coordsZ x 2 : OK229) - (coordsZ y 2 : OK229)) = (q : OK229) * (k 2 : OK229) := by
      have := congrArg (Int.cast (R := OK229)) (hk 2); push_cast at this; exact this
    unfold fromCoordsZ
    linear_combination h0 + h1 * α229 + h2 * α229 ^ 2
  obtain ⟨z, hz⟩ := hdiff
  have hmat : ∀ i j : Fin 3,
      ((Algebra.leftMulMatrix basisZ x i j : ℤ) : ZMod q) =
      ((Algebra.leftMulMatrix basisZ y i j : ℤ) : ZMod q) := by
    intro i j
    have hsub : Algebra.leftMulMatrix basisZ x i j - Algebra.leftMulMatrix basisZ y i j =
        (q : ℤ) * Algebra.leftMulMatrix basisZ z i j := by
      simp only [Algebra.leftMulMatrix_eq_repr_mul]
      have hxy : x * basisZ j - y * basisZ j = (q : ℤ) • (z * basisZ j) := by
        rw [← sub_mul, hz, zsmul_eq_mul, Int.cast_natCast, mul_assoc]
      have hrepr := congrArg (fun t => basisZ.repr t i) hxy
      rw [map_sub, map_zsmul] at hrepr
      simpa [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hrepr
    have h0 := congrArg (Int.cast (R := ZMod q)) hsub
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at h0
    exact sub_eq_zero.mp h0
  rw [Algebra.norm_eq_matrix_det basisZ, Algebra.norm_eq_matrix_det basisZ]
  change (Int.castRingHom (ZMod q)) (Algebra.leftMulMatrix basisZ x).det =
    (Int.castRingHom (ZMod q)) (Algebra.leftMulMatrix basisZ y).det
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact hmat i j

/-- Explicit norm identity for `1 + t * (α^2 + r α + r^2 - 4)`:
`N(1 + t (α^2 + r α + r^2 - 4)) = 1 + t (3 r^2 - 4) + 3 r t^2 (r^3 - 4 r + 1) + t^3 (r^3 - 4 r + 1)^2`. -/
theorem norm_one_add_mul_quad (r t : ℤ) :
    Algebra.norm ℤ (1 + (t : OK229) * (α229 ^ 2 + (r : OK229) * α229 + ((r ^ 2 - 4 : ℤ) : OK229))) =
      1 + t * (3 * r ^ 2 - 4) + 3 * r * t ^ 2 * (r ^ 3 - 4 * r + 1) +
        t ^ 3 * (r ^ 3 - 4 * r + 1) ^ 2 := by
  let x : OK229 := 1 + (t : OK229) * (α229 ^ 2 + (r : OK229) * α229 + ((r ^ 2 - 4 : ℤ) : OK229))
  have hR : ((Algebra.norm ℤ x : ℤ) : ℝ) =
      ((1 + t * (3 * r ^ 2 - 4) + 3 * r * t ^ 2 * (r ^ 3 - 4 * r + 1) +
        t ^ 3 * (r ^ 3 - 4 * r + 1) ^ 2 : ℤ) : ℝ) := by
    have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K229) :=
      Algebra.coe_norm_int (K := K229) x
    have h2 := norm_eq_prod_realEmb (x : K229)
    rw [← h1] at h2
    have hcoe : (x : K229) = 1 + (t : K229) * (αK ^ 2 + (r : K229) * αK + ((r ^ 2 - 4 : ℤ) : K229)) := by
      dsimp [x]; push_cast; rfl
    rw [hcoe] at h2
    have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) =
        (1 + (t : ℝ) * (r1 ^ 2 + (r : ℝ) * r1 + ((r : ℝ) ^ 2 - 4))) *
        (1 + (t : ℝ) * (r2 ^ 2 + (r : ℝ) * r2 + ((r : ℝ) ^ 2 - 4))) *
        (1 + (t : ℝ) * (r3 ^ 2 + (r : ℝ) * r3 + ((r : ℝ) ^ 2 - 4))) := by
      simpa [realEmb_αK_0, realEmb_αK_1, realEmb_αK_2, map_ofNat] using h2
    rw [hcast]
    obtain ⟨hsum, hpair, hprod⟩ := vieta_roots
    have hs2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 8 := by
      linear_combination (r1 + r2 + r3) * hsum - 2 * hpair
    have hp2 : r1 ^ 2 * r2 ^ 2 + r1 ^ 2 * r3 ^ 2 + r2 ^ 2 * r3 ^ 2 = 16 := by
      linear_combination (r1 * r2 + r1 * r3 + r2 * r3 - 4) * hpair - 2 * r1 * r2 * r3 * hsum
    have hsym21 : r1 ^ 2 * r2 + r1 ^ 2 * r3 + r2 ^ 2 * r1 + r2 ^ 2 * r3 + r3 ^ 2 * r1 + r3 ^ 2 * r2 = 3 := by
      linear_combination (r1 * r2 + r1 * r3 + r2 * r3) * hsum - 3 * hprod
    have hsym221 : r1 ^ 2 * r2 ^ 2 * r3 + r1 ^ 2 * r3 ^ 2 * r2 + r2 ^ 2 * r3 ^ 2 * r1 = 4 := by
      linear_combination r1 * r2 * r3 * hpair + (-4) * hprod
    have hsym211 : r1 ^ 2 * r2 * r3 + r2 ^ 2 * r1 * r3 + r3 ^ 2 * r1 * r2 = 0 := by
      linear_combination r1 * r2 * r3 * hsum
    push_cast
    linear_combination
      (t : ℝ) * (hs2 + (r : ℝ) * hsum) +
      (t : ℝ) ^ 2 * (hp2 + (r : ℝ) * hsym21 + ((r : ℝ) ^ 2 - 4) * (2 * hs2 + 2 * (r : ℝ) * hsum) +
        (r : ℝ) ^ 2 * hpair) +
      (t : ℝ) ^ 3 * (hprod * (r1 * r2 * r3 - 1) + (r : ℝ) * hsym221 +
        ((r : ℝ) ^ 2 - 4) * (hp2 + (r : ℝ) * hsym21) +
        (r : ℝ) ^ 2 * hsym211 + (r : ℝ) * ((r : ℝ) ^ 2 - 4) * (r : ℝ) * hpair +
        ((r : ℝ) ^ 2 - 4) ^ 2 * (hs2 + (r : ℝ) * hsum) +
        (r : ℝ) ^ 3 * hprod)
  exact_mod_cast hR

/-- Explicit norm identity for `1 + u * α^2`: `N(1 + u α^2) = 1 + 8 u + 16 u^2 + u^3`. -/
theorem norm_one_add_mul_sq (u : ℤ) :
    Algebra.norm ℤ (1 + (u : OK229) * α229 ^ 2) = 1 + 8 * u + 16 * u ^ 2 + u ^ 3 := by
  let x : OK229 := 1 + (u : OK229) * α229 ^ 2
  have hR : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((1 + 8 * u + 16 * u ^ 2 + u ^ 3 : ℤ) : ℝ) := by
    have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K229) :=
      Algebra.coe_norm_int (K := K229) x
    have h2 := norm_eq_prod_realEmb (x : K229)
    rw [← h1] at h2
    have hcoe : (x : K229) = 1 + (u : K229) * αK ^ 2 := by dsimp [x]; push_cast; rfl
    rw [hcoe] at h2
    have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) =
        (1 + (u : ℝ) * r1 ^ 2) * (1 + (u : ℝ) * r2 ^ 2) * (1 + (u : ℝ) * r3 ^ 2) := by
      simpa [realEmb_αK_0, realEmb_αK_1, realEmb_αK_2] using h2
    rw [hcast]
    obtain ⟨hsum, hpair, hprod⟩ := vieta_roots
    have hs2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 8 := by
      linear_combination (r1 + r2 + r3) * hsum - 2 * hpair
    have hp2 : r1 ^ 2 * r2 ^ 2 + r1 ^ 2 * r3 ^ 2 + r2 ^ 2 * r3 ^ 2 = 16 := by
      linear_combination (r1 * r2 + r1 * r3 + r2 * r3 - 4) * hpair - 2 * r1 * r2 * r3 * hsum
    push_cast
    linear_combination (u : ℝ) * hs2 + (u : ℝ) ^ 2 * hp2 + (u : ℝ) ^ 3 * (r1 * r2 * r3 - 1) * hprod
  exact_mod_cast hR

/-- Explicit norm identity for an integer scalar `c : ℤ`: `N(c) = c^3`. -/
theorem norm_intCast_OK229 (c : ℤ) : Algebra.norm ℤ (c : OK229) = c ^ 3 := by
  have hR : ((Algebra.norm ℤ (c : OK229) : ℤ) : ℝ) = ((c ^ 3 : ℤ) : ℝ) := by
    have h1 : ((Algebra.norm ℤ (c : OK229) : ℤ) : ℚ) = Algebra.norm ℚ (c : K229) := by
      have := Algebra.coe_norm_int (K := K229) (c : OK229)
      have hcoe : (((c : OK229) : K229)) = (c : K229) := by simp
      rwa [hcoe] at this
    have h2 := norm_eq_prod_realEmb (c : K229)
    rw [← h1] at h2
    have hcast : ((Algebra.norm ℤ (c : OK229) : ℤ) : ℝ) = (c : ℝ) * (c : ℝ) * (c : ℝ) := by
      simpa using h2
    rw [hcast]; push_cast; ring
  exact_mod_cast hR

private theorem zmod229_simple_root :
    (171 : ZMod 229) ^ 3 - 4 * 171 + 1 = 0 ∧ 3 * (171 : ZMod 229) ^ 2 - 4 ≠ 0 := by
  decide

/-- Base case: norm surjectivity modulo any prime `p`. -/
theorem norm_mod_prime_surjective (p : ℕ) (hp : p.Prime) (a : (ZMod p)ˣ) :
    ∃ x : OK229, (Algebra.norm ℤ x : ZMod p) = a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hroot : ∃ r : ZMod p, r ^ 3 - 4 * r + 1 = 0
  · -- f229 has a root mod p. Check if it has a SIMPLE root (3r^2 - 4 ≠ 0).
    have hsimple : ∃ r : ZMod p, r ^ 3 - 4 * r + 1 = 0 ∧ 3 * r ^ 2 - 4 ≠ 0 := by
      by_cases hp229 : p = 229
      · subst hp229
        exact ⟨171, zmod229_simple_root.1, zmod229_simple_root.2⟩
      · obtain ⟨r, hr⟩ := hroot
        refine ⟨r, hr, ?_⟩
        intro hd
        -- Resultant identity: (4(3r^2 - 4) + 27*...) gives 229 = 0 in ZMod p!
        -- Explicitly: (3r^2 - 4) = 0 and r^3 - 4r + 1 = 0 => 3(r^3 - 4r + 1) - r(3r^2 - 4) = -8r + 3 = 0,
        -- then 64(3r^2 - 4) = 3(8r)^2 - 256 = 3*9 - 256 = -229 = 0!
        have h8r : 8 * r = 3 := by linear_combination -3 * hr + r * hd
        have h229 : (229 : ZMod p) = 0 := by
          linear_combination -64 * hd + 3 * (8 * r + 3) * h8r
        have hdvd : p ∣ 229 := (ZMod.natCast_eq_zero_iff 229 p).mp h229
        have hp229' : p = 229 := ((Nat.dvd_prime (by norm_num : Nat.Prime 229)).mp hdvd).resolve_left hp.ne_one
        exact hp229 hp229'
    obtain ⟨r0, hr0, hd0⟩ := hsimple
    let rZ : ℤ := r0.val
    let t0 : ZMod p := ((a : ZMod p) - 1) * (3 * r0 ^ 2 - 4)⁻¹
    let tZ : ℤ := t0.val
    refine ⟨1 + (tZ : OK229) * (α229 ^ 2 + (rZ : OK229) * α229 + ((rZ ^ 2 - 4 : ℤ) : OK229)), ?_⟩
    rw [norm_one_add_mul_quad]
    have hrZ : (rZ : ZMod p) = r0 := by simp [rZ]
    have htZ : (tZ : ZMod p) = t0 := by simp [tZ]
    push_cast
    rw [hrZ, htZ, hr0]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    dsimp [t0]
    rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_sub_cancel]
  · -- f229 has NO root mod p, so f229 mod p is irreducible over ZMod p!
    push Not at hroot
    let fp : (ZMod p)[X] := f229Z.map (Int.castRingHom (ZMod p))
    have hfp_monic : fp.Monic := f229Z_monic.map _
    have hfp_deg : fp.natDegree = 3 := by
      rw [f229Z_monic.natDegree_map, f229Z_natDegree]
    have hfp_irr : Irreducible fp := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hfp_deg]; decide) ?_
      intro r hr
      apply hroot r
      rw [Polynomial.IsRoot.def] at hr
      simpa [fp, f229Z] using hr
    have : Fact (Irreducible fp) := ⟨hfp_irr⟩
    let F3 := AdjoinRoot fp
    let bF : Module.Basis (Fin 3) (ZMod p) F3 :=
      (AdjoinRoot.powerBasis hfp_monic.ne_zero).basis.reindex
        (finCongr (by rw [AdjoinRoot.powerBasis_dim, hfp_deg]))
    have : Finite F3 := Finite.of_equiv (Fin 3 → ZMod p) bF.equivFun.symm
    -- By FiniteField.norm_surjective, there exists y ∈ F3 with Algebra.norm (ZMod p) F3 y = a
    obtain ⟨y, hy⟩ := FiniteField.norm_surjective (ZMod p) F3 (a : ZMod p)
    -- Lift y along the surjective ring hom OK229 →+* F3
    let φA : OK229 →ₐ[ℤ] F3 := pbZ.lift (AdjoinRoot.root fp) (by
      rw [pbZ_gen, minpoly_α229]
      have h := AdjoinRoot.eval₂_root fp
      have hev : Polynomial.aeval (AdjoinRoot.root fp) f229Z =
          eval₂ (AdjoinRoot.of fp) (AdjoinRoot.root fp) fp := by
        simp [fp, Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [hev]; exact h)
    have hbF_apply : ∀ i : Fin 3, bF i = (AdjoinRoot.root fp) ^ (i : ℕ) := fun i => by
      dsimp [bF]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      rfl
    let c : Fin 3 → ℤ := fun i => (bF.repr y i).val
    let x : OK229 := fromCoordsZ c
    have hφx : φA x = y := by
      have hy_sum := (bF.sum_repr y).symm
      rw [Fin.sum_univ_three] at hy_sum
      have hx_eq : x = (c 0 : OK229) + (c 1 : OK229) * α229 + (c 2 : OK229) * α229 ^ 2 := rfl
      rw [hx_eq, map_add, map_add, map_mul, map_mul, map_pow]
      have hgen : φA α229 = AdjoinRoot.root fp := by
        change φA pbZ.gen = _; exact PowerBasis.lift_gen _ _ _
      rw [hgen]
      have hcast : ∀ i : Fin 3, φA (c i : OK229) = algebraMap (ZMod p) F3 (bF.repr y i) := fun i => by
        rw [map_intCast]
        dsimp [c]
        rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod p) F3), ZMod.natCast_zmod_val]
      rw [hcast 0, hcast 1, hcast 2]
      calc algebraMap (ZMod p) F3 (bF.repr y 0) +
            algebraMap (ZMod p) F3 (bF.repr y 1) * AdjoinRoot.root fp +
            algebraMap (ZMod p) F3 (bF.repr y 2) * AdjoinRoot.root fp ^ 2
          = (bF.repr y 0) • bF 0 + (bF.repr y 1) • bF 1 + (bF.repr y 2) • bF 2 := by
            simp only [hbF_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
              Algebra.smul_def, mul_one]
        _ = y := hy_sum.symm
    refine ⟨x, ?_⟩
    rw [← hy, ← hφx]
    -- Show (Algebra.norm ℤ x : ZMod p) = Algebra.norm (ZMod p) F3 (φA x) via left multiplication matrices
    rw [Algebra.norm_eq_matrix_det basisZ, Algebra.norm_eq_matrix_det bF]
    change (Int.castRingHom (ZMod p)) (Algebra.leftMulMatrix basisZ x).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    have hxb : x * basisZ j = ∑ k : Fin 3, (basisZ.repr (x * basisZ j) k) • basisZ k :=
      (basisZ.sum_repr _).symm
    have hφb : ∀ k : Fin 3, φA (basisZ k) = bF k := fun k => by
      rw [basisZ_apply, map_pow, hbF_apply]
      congr 1
      change φA pbZ.gen = _; exact PowerBasis.lift_gen _ _ _
    have hmul : φA x * bF j =
        ∑ k : Fin 3, ((basisZ.repr (x * basisZ j) k : ℤ) : ZMod p) • bF k := by
      calc φA x * bF j = φA (x * basisZ j) := by rw [← hφb j, map_mul]
        _ = φA (∑ k : Fin 3, (basisZ.repr (x * basisZ j) k) • basisZ k) := congrArg φA hxb
        _ = ∑ k : Fin 3, φA ((basisZ.repr (x * basisZ j) k) • basisZ k) := map_sum _ _ _
        _ = ∑ k : Fin 3, ((basisZ.repr (x * basisZ j) k : ℤ) : ZMod p) • bF k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [zsmul_eq_mul, map_mul, map_intCast, hφb k, Algebra.smul_def,
            map_intCast (algebraMap (ZMod p) F3)]
    have hrepr := congrArg (fun t => bF.repr t i) hmul
    rw [Fin.sum_univ_three] at hrepr
    fin_cases i <;> simpa [Module.Basis.repr_self] using hrepr.symm

/-- Lifting norm surjectivity from `p^k` to `p^{k+1}` for all primes `p` and `k ≥ 1`. -/
theorem norm_mod_prime_pow_surjective (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, 1 ≤ e → ∀ a : (ZMod (p ^ e))ˣ, ∃ x : OK229, (Algebra.norm ℤ x : ZMod (p ^ e)) = a := by
  intro e he
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
      exact norm_mod_prime_surjective p hp
    | succ m =>
      intro a
      have hm : 1 ≤ m + 1 := by omega
      have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero (m + 2) hp.ne_zero⟩
      let proj : ZMod (p ^ (m + 2)) →+* ZMod (p ^ (m + 1)) :=
        ZMod.castHom (pow_dvd_pow p (by omega)) (ZMod (p ^ (m + 1)))
      let a' : (ZMod (p ^ (m + 1)))ˣ := Units.map proj.toMonoidHom a
      obtain ⟨x0, hx0⟩ := ih hm a'
      have hN0_unit : IsUnit (Algebra.norm ℤ x0 : ZMod (p ^ (m + 2))) := by
        have hcop_p : ¬ (p ∣ (Algebra.norm ℤ x0).natAbs) := by
          intro hdvd
          have h0 : (Algebra.norm ℤ x0 : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdvd)
          have hproj_p : ZMod.castHom (dvd_pow_self p (by omega : m + 1 ≠ 0)) (ZMod p)
              (Algebra.norm ℤ x0 : ZMod (p ^ (m + 1))) = 0 := by
            simpa using h0
          rw [hx0] at hproj_p
          have hu : IsUnit (ZMod.castHom (dvd_pow_self p (by omega : m + 1 ≠ 0)) (ZMod p) (a' : ZMod (p ^ (m + 1)))) :=
            a'.isUnit.map _
          rw [hproj_p] at hu
          have : Fact p.Prime := ⟨hp⟩
          exact not_isUnit_zero hu
        have hcop_pow : Nat.Coprime (Algebra.norm ℤ x0).natAbs (p ^ (m + 2)) :=
          (hp.coprime_iff_not_dvd.mpr hcop_p).symm.pow_right (m + 2)
        have hcop_z : IsCoprime (Algebra.norm ℤ x0) (p ^ (m + 2) : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.gcd] using hcop_pow
        obtain ⟨u, v, huv⟩ := hcop_z
        rw [isUnit_iff_exists_inv]
        refine ⟨(u : ZMod (p ^ (m + 2))), ?_⟩
        have hcast := congrArg (Int.cast (R := ZMod (p ^ (m + 2)))) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at hcast
        rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero] at hcast
        rw [mul_comm]; exact hcast
      let u0 := hN0_unit.unit
      let ratio : ZMod (p ^ (m + 2)) := (a : ZMod (p ^ (m + 2))) * (u0⁻¹ : (ZMod (p ^ (m + 2)))ˣ)
      have hratio_proj : proj ratio = 1 := by
        dsimp [ratio]
        rw [map_mul]
        have hu0 : proj (u0 : ZMod (p ^ (m + 2))) = (a' : ZMod (p ^ (m + 1))) := by
          change proj (Algebra.norm ℤ x0 : ZMod (p ^ (m + 2))) = _
          simpa [proj] using hx0
        change (a' : ZMod (p ^ (m + 1))) * proj _ = 1
        rw [← hu0, ← map_mul, u0.mul_inv, map_one]
      have hdiff_dvd : (p ^ (m + 1) : ℤ) ∣ ((ratio.val : ℤ) - 1) := by
        have h0 : (((ratio.val : ℤ) - 1 : ℤ) : ZMod (p ^ (m + 1))) = 0 := by
          have h1 : proj ratio = ((ratio.val : ℕ) : ZMod (p ^ (m + 1))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val ratio]
            rw [map_natCast]
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, ← h1, hratio_proj, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨c, hc⟩ := hdiff_dvd
      have hratio_eq : ratio = 1 + (p ^ (m + 1) : ZMod (p ^ (m + 2))) * (c : ZMod (p ^ (m + 2))) := by
        have h1 := congrArg (Int.cast (R := ZMod (p ^ (m + 2)))) hc
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_mul, Int.cast_pow] at h1
        rw [ZMod.natCast_zmod_val] at h1
        linear_combination h1
      have hsq0 : ((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by omega)
      have hy : ∃ y : OK229, (Algebra.norm ℤ y : ZMod (p ^ (m + 2))) = ratio := by
        by_cases hp3 : p = 3
        · let d : ℤ := 2 * c
          let uZ : ℤ := (p : ℤ) ^ (m + 1) * d
          refine ⟨1 + (uZ : OK229) * α229 ^ 2, ?_⟩
          rw [norm_one_add_mul_sq, hratio_eq]
          dsimp [uZ, d]
          push_cast
          have hsqZ : ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 2 = 0 := by simpa using hsq0
          have hcubZ : ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 3 = 0 := by
            calc ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 3
                = ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 2 * ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) := by ring
              _ = 0 := by rw [hsqZ, zero_mul]
          have h15 : (p : ZMod (p ^ (m + 2))) ^ (m + 1) * (15 : ZMod (p ^ (m + 2))) = 0 := by
            have h15_eq : (15 : ZMod (p ^ (m + 2))) = (p : ZMod (p ^ (m + 2))) * 5 := by
              subst hp3; norm_num
            rw [h15_eq, ← mul_assoc, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
          linear_combination
            16 * (2 * (c : ZMod (p ^ (m + 2)))) ^ 2 * hsqZ +
            (2 * (c : ZMod (p ^ (m + 2)))) ^ 3 * hcubZ +
            (c : ZMod (p ^ (m + 2))) * h15
        · have : Fact p.Prime := ⟨hp⟩
          have h3ne : (3 : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
            exact hp3 (((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd).resolve_left hp.ne_one)
          let d0 : ZMod p := (3 : ZMod p)⁻¹ * (c : ZMod p)
          let d : ℤ := d0.val
          have h3d : (p : ℤ) ∣ (3 * d - c) := by
            have h0 : ((3 * d - c : ℤ) : ZMod p) = 0 := by
              push_cast
              have hdZ : (d : ZMod p) = d0 := by simp [d]
              rw [hdZ]
              dsimp [d0]
              rw [← mul_assoc, mul_inv_cancel₀ h3ne, one_mul, sub_self]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
          obtain ⟨w, hw⟩ := h3d
          let vZ : ℤ := 1 + (p : ℤ) ^ (m + 1) * d
          refine ⟨(vZ : OK229), ?_⟩
          rw [norm_intCast_OK229, hratio_eq]
          dsimp [vZ]
          push_cast
          have hsqZ : ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 2 = 0 := by simpa using hsq0
          have hcubZ : ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 3 = 0 := by
            calc ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 3
                = ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) ^ 2 * ((p : ZMod (p ^ (m + 2))) ^ (m + 1)) := by ring
              _ = 0 := by rw [hsqZ, zero_mul]
          have h3dZ : (3 : ZMod (p ^ (m + 2))) * (d : ZMod (p ^ (m + 2))) - (c : ZMod (p ^ (m + 2))) =
              (p : ZMod (p ^ (m + 2))) * (w : ZMod (p ^ (m + 2))) := by
            have := congrArg (Int.cast (R := ZMod (p ^ (m + 2)))) hw
            simpa using this
          have hp_pow : (p : ZMod (p ^ (m + 2))) ^ (m + 1) * (p : ZMod (p ^ (m + 2))) = 0 := by
            rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
          linear_combination
            (p : ZMod (p ^ (m + 2))) ^ (m + 1) * h3dZ +
            (w : ZMod (p ^ (m + 2))) * hp_pow +
            3 * (d : ZMod (p ^ (m + 2))) ^ 2 * hsqZ +
            (d : ZMod (p ^ (m + 2))) ^ 3 * hcubZ
      obtain ⟨y, hy⟩ := hy
      refine ⟨x0 * y, ?_⟩
      rw [map_mul, Int.cast_mul, hy]
      change (u0 : ZMod (p ^ (m + 2))) * ((a : ZMod (p ^ (m + 2))) * (u0⁻¹ : (ZMod (p ^ (m + 2)))ˣ)) = _
      rw [mul_left_comm, u0.mul_inv, mul_one]

/-- Norm surjectivity for EVERY modulus `q ≥ 1` via Chinese Remainder Theorem on `ℤ^3`. -/
theorem norm_mod_q_surjective (q : ℕ) [hq_ne : NeZero q] (a : (ZMod q)ˣ) :
    ∃ x : OK229, (Algebra.norm ℤ x : ZMod q) = a := by
  revert hq_ne a
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq_ne a
    by_cases hq1 : q = 1
    · subst hq1
      exact ⟨1, Subsingleton.elim _ _⟩
    · have hq_gt1 : 1 < q := by have := NeZero.pos q; omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let e := q.factorization p
      have he_pos : 1 ≤ e := by
        have : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne q) hp_dvd
        omega
      let q1 := p ^ e
      let q2 := q / q1
      have hq1_dvd : q1 ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q1 * q2 := (Nat.mul_div_cancel' hq1_dvd).symm
      have hcop : Nat.Coprime q1 q2 := (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left e
      have hq1_ne : q1 ≠ 0 := pow_ne_zero e hp.ne_zero
      have hq2_ne : q2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq_eq; exact NeZero.ne q hq_eq
      have : NeZero q1 := ⟨hq1_ne⟩
      have : NeZero q2 := ⟨hq2_ne⟩
      let proj1 : ZMod q →+* ZMod q1 := ZMod.castHom hq1_dvd (ZMod q1)
      let proj2 : ZMod q →+* ZMod q2 := ZMod.castHom ⟨q1, by rw [mul_comm]; exact hq_eq⟩ (ZMod q2)
      obtain ⟨x1, hx1⟩ := norm_mod_prime_pow_surjective p hp e he_pos (Units.map proj1.toMonoidHom a)
      have hx2_ex : ∃ x2 : OK229, (Algebra.norm ℤ x2 : ZMod q2) = (Units.map proj2.toMonoidHom a : ZMod q2) := by
        by_cases hq2_1 : q2 = 1
        · refine ⟨1, ?_⟩
          have : Subsingleton (ZMod q2) := by rw [hq2_1]; infer_instance
          exact Subsingleton.elim _ _
        · have hq2_lt : q2 < q := by
            have hq1_gt1 : 1 < q1 := one_lt_pow₀ hp.one_lt (by omega)
            have hq2_pos : 0 < q2 := Nat.pos_of_ne_zero hq2_ne
            nlinarith
          exact ih q2 hq2_lt (Units.map proj2.toMonoidHom a)
      obtain ⟨x2, hx2⟩ := hx2_ex
      -- Combine x1 (mod q1) and x2 (mod q2) coordinate-wise using Nat.chineseRemainder!
      have hcrt : ∀ i : Fin 3, ∃ c : ℤ,
          (c : ZMod q1) = (coordsZ x1 i : ZMod q1) ∧ (c : ZMod q2) = (coordsZ x2 i : ZMod q2) := fun i => by
        let cr := Nat.chineseRemainder hcop (coordsZ x1 i : ZMod q1).val (coordsZ x2 i : ZMod q2).val
        refine ⟨(cr.val : ℤ), ?_, ?_⟩
        · have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.property.1
          rw [Int.cast_natCast, h1, ZMod.natCast_zmod_val]
        · have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.property.2
          rw [Int.cast_natCast, h2, ZMod.natCast_zmod_val]
      choose c hc1 hc2 using hcrt
      let x := fromCoordsZ c
      refine ⟨x, ?_⟩
      have hN1 : (Algebra.norm ℤ x : ZMod q1) = proj1 (a : ZMod q) := by
        have hx1' : (Algebra.norm ℤ x1 : ZMod q1) = proj1 (a : ZMod q) := hx1
        rw [← hx1']
        exact norm_mod_eq_of_coords_mod x x1 (fun i => by rw [coordsZ_fromCoordsZ]; exact hc1 i)
      have hN2 : (Algebra.norm ℤ x : ZMod q2) = proj2 (a : ZMod q) := by
        have hx2' : (Algebra.norm ℤ x2 : ZMod q2) = proj2 (a : ZMod q) := hx2
        rw [← hx2']
        exact norm_mod_eq_of_coords_mod x x2 (fun i => by rw [coordsZ_fromCoordsZ]; exact hc2 i)
      -- Both q1 and q2 divide (Algebra.norm ℤ x - (a : ZMod q).val), hence q = q1 * q2 divides it!
      have hd1 : (q1 : ℤ) ∣ (Algebra.norm ℤ x - ((a : ZMod q).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub, hN1, Int.cast_natCast]
        have ha1 : proj1 (a : ZMod q) = ((a : ZMod q).val : ZMod q1) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod q)]
          rw [map_natCast]
        rw [ha1, sub_self]
      have hd2 : (q2 : ℤ) ∣ (Algebra.norm ℤ x - ((a : ZMod q).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub, hN2, Int.cast_natCast]
        have ha2 : proj2 (a : ZMod q) = ((a : ZMod q).val : ZMod q2) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod q)]
          rw [map_natCast]
        rw [ha2, sub_self]
      have hdq : (q : ℤ) ∣ (Algebra.norm ℤ x - ((a : ZMod q).val : ℤ)) := by
        have hq_int : (q : ℤ) = (q1 : ℤ) * (q2 : ℤ) := by exact_mod_cast hq_eq
        rw [hq_int]
        exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)).mul_dvd hd1 hd2
      have h0 : ((Algebra.norm ℤ x - ((a : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdq
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at h0
      exact h0

/-- Norm modulo `q` as a function of residue class `v0 : Fin 3 → ZMod q`. -/
def normMod (q : ℕ) (v0 : Fin 3 → ZMod q) : ZMod q :=
  (Algebra.norm ℤ (fromCoordsZ (fun i => (v0 i).val)) : ZMod q)

theorem normMod_eq_of_coords {q : ℕ} [NeZero q] (x : OK229) :
    normMod q (fun i => (coordsZ x i : ZMod q)) = (Algebra.norm ℤ x : ZMod q) := by
  unfold normMod
  apply norm_mod_eq_of_coords_mod
  intro i
  rw [coordsZ_fromCoordsZ, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Orthogonality of `χ ∘ N` over `(Fin 3 → ZMod q)`: vanishes for every non-principal `χ`. -/
theorem sum_chi_normMod_eq_zero {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) :
    ∑ v0 : Fin 3 → ZMod q, chi (normMod q v0) = 0 := by
  have hex : ∃ a : (ZMod q)ˣ, chi (a : ZMod q) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hchi
    ext u
    simpa [MulChar.one_apply_coe] using hall u
  obtain ⟨a, ha⟩ := hex
  obtain ⟨u, hu⟩ := norm_mod_q_surjective q a
  let M : Matrix (Fin 3) (Fin 3) (ZMod q) :=
    (Algebra.leftMulMatrix basisZ u).map (Int.castRingHom (ZMod q))
  have hMdet : IsUnit M.det := by
    have hdet : M.det = (a : ZMod q) := by
      change ((Int.castRingHom (ZMod q)).mapMatrix (Algebra.leftMulMatrix basisZ u)).det = _
      rw [← RingHom.map_det, ← Algebra.norm_eq_matrix_det basisZ]
      exact hu
    rw [hdet]
    exact a.isUnit
  let T : (Fin 3 → ZMod q) ≃ (Fin 3 → ZMod q) :=
    { toFun := fun v => M.mulVec v
      invFun := fun v => M⁻¹.mulVec v
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec] }
  have hT_norm : ∀ v0 : Fin 3 → ZMod q, normMod q (T v0) = (a : ZMod q) * normMod q v0 := by
    intro v0
    let x := fromCoordsZ (fun i => (v0 i).val)
    have hTcoords : T v0 = fun i => (coordsZ (u * x) i : ZMod q) := by
      ext i
      change (M.mulVec v0) i = (basisZ.repr (u * x) i : ZMod q)
      have hx_sum : x = ∑ j : Fin 3, ((v0 j).val : ℤ) • basisZ j := by
        have := (basisZ.sum_repr x).symm
        change x = ∑ j : Fin 3, coordsZ x j • basisZ j at this
        rw [this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coordsZ_fromCoordsZ]
      have hux : basisZ.repr (u * x) i =
          ∑ j : Fin 3, Algebra.leftMulMatrix basisZ u i j * ((v0 j).val : ℤ) := by
        rw [hx_sum, Fin.sum_univ_three, Fin.sum_univ_three, mul_add, mul_add, map_add, map_add]
        simp only [Finsupp.coe_add, Pi.add_apply, mul_smul_comm, map_zsmul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
      rw [hux]
      simp [M, Matrix.mulVec, dotProduct]
    rw [hTcoords, normMod_eq_of_coords, map_mul, Int.cast_mul, hu]
    rfl
  let S : ℂ := ∑ v0 : Fin 3 → ZMod q, chi (normMod q v0)
  have hmul : chi (a : ZMod q) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    calc ∑ v0 : Fin 3 → ZMod q, chi (a : ZMod q) * chi (normMod q v0)
        = ∑ v0 : Fin 3 → ZMod q, chi (normMod q (T v0)) := by
          refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [hT_norm, map_mul]
      _ = ∑ v0 : Fin 3 → ZMod q, chi (normMod q v0) :=
          Equiv.sum_comp T (fun v0 => chi (normMod q v0))
  have hzero : (chi (a : ZMod q) - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

end

end AlpogeCubic229
