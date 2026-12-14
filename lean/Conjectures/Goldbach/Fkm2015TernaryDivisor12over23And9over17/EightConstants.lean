import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred

/-!
# Simultaneous lifts for the degree-eight reduction

We use the public reduction maps on the Gauss unit ball and its fraction
field. The normalized coordinate and the constant of norm one lift to
units. The small scaling parameter is nonzero but has zero reduction.
-/

noncomputable section
namespace Dwork.FKM.Reduction

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private def liftDisk (a : tateUnitBall p r) : tateFracValSubring p r :=
  ⟨algebraMap (TateDisk p r) _ a.1, ⟨a.1, 1, one_ne_zero, by simp, by
    rw [norm_one]; exact a.2⟩⟩

private theorem liftDisk_unit {a : tateUnitBall p r} (ha : ‖a.1‖ = 1) :
    IsUnit (liftDisk a) := by
  have hn : a.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hn' : algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) a.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn
  let b : tateFracValSubring p r :=
    ⟨algebraMap (TateDisk p r) _ 1 / algebraMap (TateDisk p r) _ a.1,
      (mem_tateFracValSubring_div_iff hn).mpr (by rw [norm_one,ha])⟩
  refine isUnit_iff_exists_inv.mpr ⟨b,Subtype.ext ?_⟩
  change algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) a.1 *
    (algebraMap (TateDisk p r) _ 1 / algebraMap (TateDisk p r) _ a.1) = 1
  rw [map_one, one_div, mul_inv_cancel₀ hn']

private theorem liftDisk_red {γ : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1) (a : tateUnitBall p r) :
    redFrac γ hγ (liftDisk a) =
      algebraMap (Polynomial (PadicResField p)) (FractionRing (Polynomial (PadicResField p)))
        (redPoly γ hγ a) := redFrac_of_tateUnitBall hγ a

private theorem reduce_const {γ l : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1)
    (hl : ‖l‖ ≤ 1) (hm : ‖algebraMap ℂ_[p] (TateDisk p r) l‖ ≤ 1) :
    redPoly γ hγ ⟨algebraMap ℂ_[p] (TateDisk p r) l, hm⟩ =
      Polynomial.C (resMk p ⟨l,hl⟩) := by
  ext i
  rw [coeff_redPoly, Polynomial.coeff_C]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    apply congrArg (resMk p)
    apply Subtype.ext
    simp [TateDisk.coeff_algebraMap,hi]
  · rw [ite_eq_right hi, ← map_zero (resMk p)]
    apply congrArg (resMk p)
    apply Subtype.ext
    simp [TateDisk.coeff_algebraMap,hi]

theorem disk_constants {γ d l : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1)
    (hd : ‖d‖ < 1) (hd0 : d ≠ 0) (hl : ‖l‖ = 1) (hl' : ‖1-l‖ = 1) :
    ∃ (t L z : tateFracValSubring p r) (c : PadicResField p),
      (tateFracValSubring p r).subtype t =
        algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) (γ • TateDisk.T) ∧
      (tateFracValSubring p r).subtype L =
        algebraMap ℂ_[p] (FractionRing (TateDisk p r)) l ∧
      (tateFracValSubring p r).subtype z =
        algebraMap ℂ_[p] (FractionRing (TateDisk p r)) d ∧
      redFrac γ hγ t = algebraMap (Polynomial (PadicResField p))
        (FractionRing (Polynomial (PadicResField p))) Polynomial.X ∧
      redFrac γ hγ L = algebraMap (Polynomial (PadicResField p))
        (FractionRing (Polynomial (PadicResField p))) (Polynomial.C c) ∧
      c ≠ 0 ∧ c ≠ 1 ∧ z ≠ 0 ∧ redFrac γ hγ z = 0 ∧ IsUnit t ∧ IsUnit L := by
  have ht : ‖γ • (TateDisk.T : TateDisk p r)‖ = 1 := by
    rw [norm_smul, TateDisk.norm_T, hγ]
  have hL : ‖algebraMap ℂ_[p] (TateDisk p r) l‖ = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, hl, norm_one, one_mul]
  have hz : ‖algebraMap ℂ_[p] (TateDisk p r) d‖ < 1 := by
    rwa [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  let t : tateUnitBall p r := ⟨γ • TateDisk.T,ht.le⟩
  let L : tateUnitBall p r := ⟨algebraMap ℂ_[p] (TateDisk p r) l,hL.le⟩
  let z : tateUnitBall p r := ⟨algebraMap ℂ_[p] (TateDisk p r) d,hz.le⟩
  let l₀ : padicIntSubring p := ⟨l,hl.le⟩
  refine ⟨liftDisk t, liftDisk L, liftDisk z, resMk p l₀, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    liftDisk_unit ht, liftDisk_unit hL⟩
  · exact (IsScalarTower.algebraMap_apply ℂ_[p] (TateDisk p r) _ l).symm
  · exact (IsScalarTower.algebraMap_apply ℂ_[p] (TateDisk p r) _ d).symm
  · have ht' : redPoly γ hγ t = Polynomial.X := redPoly_alpha_T hγ
    rw [liftDisk_red, ht']
  · have hL' : redPoly γ hγ L = Polynomial.C (resMk p l₀) := reduce_const hγ hl.le hL.le
    rw [liftDisk_red, hL']
  · intro hc
    exact hl.not_lt ((resMk_eq_zero_iff _).mp hc)
  · intro hc
    have h0 : resMk p (1-l₀) = 0 := by rw [map_sub, map_one, hc, sub_self]
    exact hl'.not_lt ((resMk_eq_zero_iff _).mp h0)
  · have hzd : z.1 ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ_[p] (TateDisk p r)).injective).mpr hd0
    intro h0
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (TateDisk p r)
      (FractionRing (TateDisk p r)))).mpr hzd) (congrArg Subtype.val h0)
  · rw [liftDisk_red, (redPoly_eq_zero_iff hγ z).mpr hz, map_zero]

end Dwork.FKM.Reduction
