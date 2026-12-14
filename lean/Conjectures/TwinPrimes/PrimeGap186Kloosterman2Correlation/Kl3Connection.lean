import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Change
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Kl3Connection.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! On the gauged monomial basis the connection has the exact companion form. -/

noncomputable section
namespace Dwork.Birch
open scoped Matrix

namespace Kl3

variable {p : ℕ} [Fact p.Prime]

def conn (p : ℕ) [Fact p.Prime] (r : PosReal) : Mat p r :=
  nil3 + ((dworkGamma p) ^ 3 • (TateDisk.T : TateDisk p r)) • top3

def old (p : ℕ) [Fact p.Prime] : Mat p (rad p) :=
  dworkConnMatrix le_rfl dworkB_le_p_mul_dworkC 1

def Gauge (h : Space p) : Prop :=
  ∀ (i : Fin 3) (v : Space p),
    DworkSpace.twistedOp (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt)
      1 i (h * v) = h * (DworkSpace.eulerOp i v + dworkGamma p • (DworkSpace.var i * v))

private abbrev op (p : ℕ) [Fact p.Prime] (i : Fin 3) : Space p →L[ℂ_[p]] Space p :=
  DworkSpace.twistedOp (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt) 1 i

private abbrev coord (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Space p →L[ℂ_[p]] TateDisk p (rad p) :=
  cyclicCoord le_rfl dworkB_le_p_mul_dworkC 1 i

private abbrev proj (p : ℕ) [Fact p.Prime] : Space p →L[ℂ_[p]] Space p :=
  koszulProj le_rfl dworkB_le_p_mul_dworkC 1

private lemma coord_proj (i : Fin 3) (v : Space p) :
    coord p i (proj p v) = coord p i v := by
  unfold coord proj
  rw [koszulProj_eq_sum_cyclicBasis, cyclicCoord_sum_cyclicBasis]

/-- The last twisted operator in cyclic coordinates. -/
private lemma coord_op (i j : Fin 3) (v : Space p) :
    TateDisk.D (coord p i v) + ∑ k, old p i k * coord p k v =
      coord p i (op p j v) := by
  have hh : proj p (op p (Fin.last 2) (proj p v)) = proj p (op p j v) :=
    (koszulProj_twistedOp_koszulProj le_rfl dworkB_le_p_mul_dworkC 1 (Fin.last 2) v).trans
      (koszulProj_twistedOp_eq le_rfl dworkB_le_p_mul_dworkC 1 j v)
  rw [← coord_proj i (op p j v), ← hh, coord_proj]
  unfold proj coord op old
  rw [koszulProj_eq_sum_cyclicBasis, map_sum, map_sum]
  simp only [DworkSpace.twistedOp_mul_ofTateDisk, map_add, cyclicCoord_mul_ofTateDisk,
    cyclicCoord_cyclicBasis, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma op_vec {h : Space p} (hh : Gauge h) (j : Fin 3) :
    op p j (h * vec p j) = h * (dworkGamma p ^ (j.val + 1) •
      DworkSpace.monomial (Pi.single j 1 + expVec j) 1) := by
  rw [op, hh, vec, map_smul, DworkSpace.eulerOp_monomial]
  have he : expVec j j = 0 := by simp [expVec]
  rw [he, Nat.cast_zero, zero_smul, smul_zero, zero_add, mul_smul_comm _ (DworkSpace.var j), smul_smul,
    DworkSpace.var, DworkSpace.monomial_mul_monomial, mul_one, pow_succ']

private lemma step_zero {h : Space p} (hh : Gauge h) :
    op p 0 (h * vec p 0) = h * vec p 1 := by
  have he : (Pi.single (0 : Fin 3) (1 : ℕ) + expVec 0) = expVec 1 := by
    funext i
    fin_cases i <;> norm_num [expVec, Pi.single_apply]
  rw [op_vec hh, he]
  rfl

private lemma step_one {h : Space p} (hh : Gauge h) :
    op p 1 (h * vec p 1) = h * vec p 2 := by
  have he : (Pi.single (1 : Fin 3) (1 : ℕ) + expVec 1) = expVec 2 := by
    funext i
    fin_cases i <;> norm_num [expVec, Pi.single_apply]
  rw [op_vec hh, he]
  rfl

private lemma step_two {h : Space p} (hh : Gauge h) :
    op p 2 (h * vec p 2) =
      DworkSpace.ofTateDisk (dworkGamma p ^ 3 • (TateDisk.T : TateDisk p (rad p))) *
        (h * vec p 0) := by
  have he : (Pi.single (2 : Fin 3) (1 : ℕ) + expVec 2) = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num [expVec, Pi.single_apply]
  have hv : vec p 0 = 1 := by
    have he₀ : expVec 0 = Pi.single (Fin.last 2) 0 := by
      funext i
      simp [expVec]
    rw [vec, he₀, Fin.val_zero, pow_zero, one_smul]
    exact (monoBasis_eq_monomial (0 : Fin 3)).symm.trans monoBasis_zero
  rw [op_vec hh, he, hv, mul_one, map_smul, DworkSpace.ofTateDisk_T, mul_comm h]
  rfl

theorem H_ode {h : Space p} (hh : Gauge h) (i j : Fin 3) :
    TateDisk.D (H h i j) + ∑ k, old p i k * H h k j =
      ∑ k, H h i k * conn p (rad p) k j := by
  change TateDisk.D (coord p i (h * vec p j)) +
    ∑ k, old p i k * coord p k (h * vec p j) = _
  rw [coord_op i j]
  fin_cases j
  · erw [step_zero hh]
    norm_num [conn, Fin.sum_univ_three, nil3, top3]
    rfl
  · erw [step_one hh]
    norm_num [conn, Fin.sum_univ_three, nil3, top3]
    rfl
  · erw [step_two hh]
    norm_num [conn, Fin.sum_univ_three, nil3, top3]
    rw [coord, ← DworkSpace.ofTateDisk_T, cyclicCoord_mul_ofTateDisk, mul_comm]
    rfl

end Kl3

def G3 (p : ℕ) [Fact p.Prime] : Kl3.Mat p (PosReal.pow (rk p) p) :=
  Kl3.conn p (PosReal.pow (rk p) p)

end Dwork.Birch
