import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixEisenstein
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixScales

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixDisk.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The diagonal basis change, the normalized square and their integral lifts
on the disk. Both reductions are evaluated by ring homomorphisms. -/

noncomputable section
namespace Dwork.Birch.Six

section Algebraic

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem shear {u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (t : A) (i j : Fin 6) :
    (u • first t (algebraMap K A z)) i j =
      (weight u z i / weight u z j) • G6 (-(u^2) • t^3) ((u^2*z^3) • t) i j := by
  apply smul_right_injective A (weight_ne_zero hu hz j)
  dsimp only
  rw [smul_smul, mul_comm (weight u z j), div_mul_cancel₀ _ (weight_ne_zero hu hz j),
    Matrix.smul_apply]
  simp only [Algebra.smul_def, map_weight, map_neg, map_pow, map_mul]
  exact weight_identity _ _ _ _ _

theorem square {u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (t : A) :
    let H := u • first t (algebraMap K A z)
    (u * (u*z))⁻¹ • (H*H + (9 * (-(u^2) • t^3)) • (1 : Matrix (Fin 6) (Fin 6) A)) =
      second t (algebraMap K A z) := by
  let M := first t (algebraMap K A z)
  have hx : (9 * (-(u^2) • t^3)) • (1 : Matrix (Fin 6) (Fin 6) A) =
      -(u^2 • ((9*t^3) • (1 : Matrix (Fin 6) (Fin 6) A))) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply]
    simp only [smul_eq_mul, Algebra.smul_def,
      map_neg, map_pow]
    ring
  have hs : (algebraMap K A z) • second t (algebraMap K A z) =
      z • second t (algebraMap K A z) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
  change (u * (u*z))⁻¹ • ((u • M) * (u • M) + _) = _
  rw [hx, smul_mul_smul_comm, ← sq u, ← sub_eq_add_neg, ← smul_sub]
  unfold M
  rw [square_identity, hs, smul_smul (u^2), sq u, mul_assoc, inv_smul_smul₀
    (mul_ne_zero hu (mul_ne_zero hu hz))]

end Algebraic

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

theorem res_unit (hp : 64 < p) : (675 : PadicResField p) ≠ 0 := by
  have hp₀ := (Fact.out : p.Prime)
  have hcop : p.Coprime 675 := by
    have h₃ : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    have h₅ : ¬ p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
    rw [show 675 = 3^3*5^2 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(hp₀.coprime_iff_not_dvd.mpr h₃).pow_right _,
      (hp₀.coprime_iff_not_dvd.mpr h₅).pow_right _⟩
  have hnorm : ‖((675 : ℕ) : ℂ_[p])‖ = 1 := by
    have aux := norm_ratCast_padicComplex (p := p) ((675 : ℕ) : ℚ)
    rw [Rat.cast_natCast, Rat.cast_natCast] at aux
    rw [aux, Padic.norm_natCast_eq_one_iff]
    exact hcop
  have hres : resMk p ((675 : ℕ) : padicIntSubring p) ≠ 0 := by
    rw [Ne, resMk_eq_zero_iff]
    simpa only [Subring.coe_natCast, hnorm] using lt_irrefl (1 : ℝ)
  simpa only [map_ofNat, Nat.cast_ofNat] using hres

private lemma in_coeff {k : Type*} [Field k] (h : (675 : k) ≠ 0) :
    (675 : Coeff k) ≠ 0 := by
  have h' := (algebraMap k (Coeff k)).injective.ne h
  simpa only [map_ofNat, map_zero] using h'

theorem reductions_irred (hp : 64 < p) :
    NoCommonStable (first (coord (PadicResField p)) 0) (second (coord (PadicResField p)) 0) :=
  no_common (in_coeff (res_unit hp))


/-- Evaluate over the subring once, then apply inclusion and reduction. -/
private lemma lift_disk {γ : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1)
    (C : Matrix (Fin 6) (Fin 6) (tateUnitBall p r)) :
    DiskRed γ hγ (C.map (tateUnitBall p r).subtype)
      (C.map ((algebraMap (Polynomial (PadicResField p)) (Coeff (PadicResField p))).comp
        (redPoly γ hγ))) := by
  intro i j
  exact ⟨(C i j).property, rfl⟩

theorem disk_red {γ z : ℂ_[p]} (hγ : ‖γ‖ * r.1 = 1) (hz : ‖z‖ < 1) :
    DiskRed γ hγ (first (γ • TateDisk.T) (algebraMap ℂ_[p] (TateDisk p r) z))
      (first (coord (PadicResField p)) 0) ∧
    DiskRed γ hγ (second (γ • TateDisk.T) (algebraMap ℂ_[p] (TateDisk p r) z))
      (second (coord (PadicResField p)) 0) := by
  have hz' : ‖algebraMap ℂ_[p] (TateDisk p r) z‖ < 1 := by
    rwa [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  let t₀ : tateUnitBall p r := ⟨γ • TateDisk.T, by
    rw [mem_tateUnitBall, norm_smul, TateDisk.norm_T, hγ]⟩
  let z₀ : tateUnitBall p r := ⟨algebraMap ℂ_[p] (TateDisk p r) z, hz'.le⟩
  have hzred : redPoly γ hγ z₀ = 0 := (redPoly_eq_zero_iff hγ z₀).mpr hz'
  have htred : redPoly γ hγ t₀ = Polynomial.X := redPoly_alpha_T hγ
  have hm := lift_disk hγ (first t₀ z₀)
  have hn := lift_disk hγ (second t₀ z₀)
  rw [map_first, map_first, RingHom.comp_apply, RingHom.comp_apply, hzred, htred, map_zero] at hm
  rw [map_second, map_second, RingHom.comp_apply, RingHom.comp_apply, hzred, htred, map_zero] at hn
  exact ⟨hm, hn⟩

end Dwork.Birch.Six
