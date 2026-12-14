import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Connections
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixDisk
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DiskDouble

/-!
Two-step reduction of the rank-six Laurent connection.
Adapted from FriedlanderIwaniec1985Tau3Ap58over115/SixMatrices.lean,
SixDisk.lean and SixReduction.lean (Apache-2.0).

Write w = u⁻¹ and z = v/u for the two parameters of norm less than one.
The extra terms in the last column give zw t and z² t in the first
normalized matrix. Their contribution to the second reduction vanishes.
-/

noncomputable section
namespace Dwork.FKM
open Dwork.Birch hiding G6
namespace RankSix

section Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

private def correction (t z w : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, -t^4;
     4, 0, 0, 0, 0, 0;
     0, 4, 0, 0, 0, 0;
     0, 0, -4*t, 0, 0, w*t;
     0, 0, 0, 1, 0, z*t;
     0, 0, 0, 0, 1, 0]

private def first (t z w : R) : Matrix (Fin 6) (Fin 6) R :=
  Six.first t 0 + z • correction t z w

private def second (t z w : R) : Matrix (Fin 6) (Fin 6) R :=
  first t z w * correction t z w + correction t z w * Six.first t 0

private theorem map_correction (f : R →+* S) (t z w : R) :
    (correction t z w).map f = correction (f t) (f z) (f w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [correction, map_ofNat]

private theorem map_first (f : R →+* S) (t z w : R) :
    (first t z w).map f = first (f t) (f z) (f w) := by
  rw [first, Matrix.map_add f (map_add f), Matrix.map_smul' f _ _ (map_mul f),
    Six.map_first, map_zero, map_correction, first]

private theorem map_second (f : R →+* S) (t z w : R) :
    (second t z w).map f = second (f t) (f z) (f w) := by
  rw [second, Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul,
    map_first, map_correction, Six.map_first, map_zero, second]

private theorem first_zero (t : R) : first t 0 0 = Six.first t 0 := by
  simp [first]

private theorem square_identity (t z w : R) :
    first t z w * first t z w - (9*t^3) • (1 : Matrix (Fin 6) (Fin 6) R) =
      z • second t z w := by
  rw [← Six.first_sq, sq, second, smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul]
  have hz : z • correction t z w = first t z w - Six.first t 0 := by
    simp [first]
  rw [hz, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]

set_option maxHeartbeats 1800000 in
private theorem second_zero (t : R) : second t 0 0 = Six.second t 0 := by
  rw [second, first_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Six.first, correction, Six.second] <;> ring

private theorem weight_identity (u z w t : R) (hw : u * w = 1) (i j : Fin 6) :
    Six.weight u z j * (u * first t z w i j) =
    Six.weight u z i * G6 (u^2*t^3) (-(u^2*z^3)*t) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Six.weight, first, correction, Six.first, G6] <;> try ring1
  linear_combination u^3 * z^3 * t * hw

end Matrix
section Algebra
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem shear {u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (t : A) (i j : Fin 6) :
    (u • first t (algebraMap K A z) (algebraMap K A u⁻¹)) i j =
    (Six.weight u z i / Six.weight u z j) • G6 (u^2 • t^3) (-(u^2*z^3) • t) i j := by
  apply smul_right_injective A (Six.weight_ne_zero hu hz j)
  dsimp only
  rw [smul_smul, mul_comm (Six.weight u z j), div_mul_cancel₀ _ (Six.weight_ne_zero hu hz j),
    Matrix.smul_apply]
  simp only [Algebra.smul_def, Six.map_weight, map_neg, map_pow, map_mul]
  exact weight_identity _ _ _ _ (by rw [← map_mul, mul_inv_cancel₀ hu, map_one]) i j

private theorem square {u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (t : A) :
    let H := u • first t (algebraMap K A z) (algebraMap K A u⁻¹)
    (u * (u*z))⁻¹ • (H*H + (-(9 * (u^2 • t^3))) • (1 : Matrix (Fin 6) (Fin 6) A)) =
      second t (algebraMap K A z) (algebraMap K A u⁻¹) := by
  let M := first t (algebraMap K A z) (algebraMap K A u⁻¹)
  have hx : (9 * (u^2 • t^3)) • (1 : Matrix (Fin 6) (Fin 6) A) =
      u^2 • ((9*t^3) • (1 : Matrix (Fin 6) (Fin 6) A)) := by
    ext i j
    simp only [Matrix.smul_apply]
    simp only [smul_eq_mul, Algebra.smul_def, map_pow]
    ring
  have hs (B : Matrix (Fin 6) (Fin 6) A) : (algebraMap K A z) • B = z • B := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
  change (u * (u*z))⁻¹ • ((u • M) * (u • M) + _) = _
  rw [neg_smul, hx, smul_mul_smul_comm, ← sq u, ← sub_eq_add_neg, ← smul_sub]
  unfold M
  rw [square_identity, hs, smul_smul (u^2), sq u, mul_assoc, inv_smul_smul₀
    (mul_ne_zero hu (mul_ne_zero hu hz))]

end Algebra


variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private lemma lift_disk {γ : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1)
    (C : Matrix (Fin 6) (Fin 6) (tateUnitBall p r)) :
    DiskRed γ hγ (C.map (tateUnitBall p r).subtype)
      (C.map ((algebraMap (Polynomial (PadicResField p)) (Six.Coeff (PadicResField p))).comp
        (redPoly γ hγ))) := by
  intro i j
  exact ⟨(C i j).property, rfl⟩

private theorem disk_red {γ z w : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    DiskRed γ hγ (first (γ • TateDisk.T)
      (algebraMap ℂ_[p] (TateDisk p r) z) (algebraMap ℂ_[p] (TateDisk p r) w))
      (Six.first (Six.coord (PadicResField p)) 0) ∧
    DiskRed γ hγ (second (γ • TateDisk.T)
      (algebraMap ℂ_[p] (TateDisk p r) z) (algebraMap ℂ_[p] (TateDisk p r) w))
      (Six.second (Six.coord (PadicResField p)) 0) := by
  have hlift (x : ℂ_[p]) (hx : ‖x‖ < 1) : ‖algebraMap ℂ_[p] (TateDisk p r) x‖ < 1 := by
    rwa [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  let t₀ : tateUnitBall p r := ⟨γ • TateDisk.T, by
    rw [mem_tateUnitBall, norm_smul, TateDisk.norm_T, hγ]⟩
  let z₀ : tateUnitBall p r := ⟨algebraMap ℂ_[p] (TateDisk p r) z, (hlift z hz).le⟩
  let w₀ : tateUnitBall p r := ⟨algebraMap ℂ_[p] (TateDisk p r) w, (hlift w hw).le⟩
  have hzred : redPoly γ hγ z₀ = 0 := (redPoly_eq_zero_iff hγ z₀).mpr (hlift z hz)
  have hwred : redPoly γ hγ w₀ = 0 := (redPoly_eq_zero_iff hγ w₀).mpr (hlift w hw)
  have htred : redPoly γ hγ t₀ = Polynomial.X := redPoly_alpha_T hγ
  have hm := lift_disk hγ (first t₀ z₀ w₀)
  have hn := lift_disk hγ (second t₀ z₀ w₀)
  rw [map_first, map_first, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    hzred, hwred, htred, map_zero, first_zero] at hm
  rw [map_second, map_second, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    hzred, hwred, htred, map_zero, second_zero] at hn
  exact ⟨hm, hn⟩

end RankSix

theorem noStable_G6 {p : ℕ} [Fact p.Prime] (hp : 101 < p)
    {a l : ℂ_[p]} (ha : ‖a‖ = 1) (hl : ‖l‖ = 1) :
    NoStable (G6 (xVar (rb p) a) (yVar (rb p) l)) := by
  obtain ⟨γ,u,z,hγ,hu,hv,hz,hx,hy⟩ := Six.exists_scales hp
    ((norm_neg a).trans ha) ((norm_neg l).trans hl)
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hz₀ : z ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.mp (zero_lt_one.trans hv))
  rw [show xVar (rb p) (-a) = -xVar (rb p) a by rw [xVar, xVar, mul_neg, neg_smul],
    neg_smul, neg_inj] at hx
  rw [show yVar (rb p) (-l) = -yVar (rb p) l by rw [yVar, yVar, mul_neg, neg_smul],
    neg_eq_iff_eq_neg, ← neg_smul] at hy
  let t : TateDisk p (rb p) := γ • TateDisk.T
  let M := RankSix.first t (algebraMap ℂ_[p] (TateDisk p (rb p)) z)
    (algebraMap ℂ_[p] (TateDisk p (rb p)) u⁻¹)
  have hw : ‖u⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu
  obtain ⟨hm,hn⟩ := RankSix.disk_red hγ hz hw
  refine noStable_of_double_red _ (u • M) (Six.weight u z) (Six.weight_ne_zero hu₀ hz₀)
    ?_ u (u*z) γ hu hv hγ (-(9 * xVar (rb p) a)) _ _ ?_ ?_ (Six.reductions_irred hp)
  · rw [hx, hy]
    exact RankSix.shear hu₀ hz₀ t
  · rw [inv_smul_smul₀ hu₀]
    exact hm
  · rw [hx]
    rw [RankSix.square hu₀ hz₀ t]
    exact hn

end Dwork.FKM
