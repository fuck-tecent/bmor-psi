import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixDisk
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DiskDouble

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixReduction.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The two reductions of the rank-six disk connection have no nontrivial
simultaneous invariant subspace, hence the connection is irreducible. -/

noncomputable section
namespace Dwork.Birch

theorem noStable_G6 {p : ℕ} [Fact p.Prime] (hp : 64 < p)
    {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    NoStable (G6 (xVar (rb p) a) (yVar (rb p) b)) := by
  obtain ⟨γ,u,z,hγ,hu,hv,hz,hx,hy⟩ := Six.exists_scales hp ha hb
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hz₀ : z ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.mp (zero_lt_one.trans hv))
  let t : TateDisk p (rb p) := γ • TateDisk.T
  let M := Six.first t (algebraMap ℂ_[p] (TateDisk p (rb p)) z)
  obtain ⟨hm,hn⟩ := Six.disk_red hγ hz
  refine noStable_of_double_red _ (u • M) (Six.weight u z) (Six.weight_ne_zero hu₀ hz₀)
    ?_ u (u*z) γ hu hv hγ (9 * xVar (rb p) a) _ _ ?_ ?_ (Six.reductions_irred hp)
  · rw [hx, hy]
    exact Six.shear hu₀ hz₀ t
  · rw [inv_smul_smul₀ hu₀]
    exact hm
  · rw [hx]
    rw [Six.square hu₀ hz₀ t]
    exact hn

end Dwork.Birch
