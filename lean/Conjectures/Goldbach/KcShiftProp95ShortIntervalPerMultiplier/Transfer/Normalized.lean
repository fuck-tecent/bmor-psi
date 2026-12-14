import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Concrete
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.MinorSum
namespace KcShift95.Transfer
open scoped BigOperators
open Finset Classical
noncomputable section

def weightedBlock (P : PrmW) (ζ : ℝ) (a b c d : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ((Vp P^2/(P.D:ℝ) : ℝ):ℂ) *
  KcShift95.Reduction.pairTDw (P.H:ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι
    (KcSec10.W.cellTW P.U P.T) P.M P.N₀ a b c d P.Y α β P.D
def weightedGood (P : PrmW) (ζ : ℝ) (a b c d : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ((Vp P^2/(P.D:ℝ) : ℝ):ℂ) *
  pairing P (KcShiftTII.fD (P.H:ℝ) ζ a b c d (fun m => star (α m)) β)
def blockBase (P : PrmW) : ℝ := Vp P^2 * ((P.M:ℝ)*P.N₀) * (P.Y:ℝ)
def specConst (k : ℕ) (ϱ C₂ C₄ : ℝ) : ℝ :=
  9*(2^23*2*Real.exp (9*(k:ℝ))*((C₂+15*C₄)+1)*Real.exp (2/ϱ))

lemma blockBase_nonneg (P : PrmW) : 0 ≤ blockBase P := by unfold blockBase; positivity

theorem normalized_rows (P : PrmW) (hP : HypW P) (h : SameMarks P)
    (hprod : ∀ I : Finset (Fin P.k), ∀ n : ℕ, isProdOn P I n → n ≤ P.H)
    (hg1 : P.g₁ = 1/5) (hg2 : P.g₂ = 7/10) (hψ : ∀ r, P.ψ (-r)=P.ψ r)
    {C E ζ ζβ Cb : ℝ} {a b c d : ℕ} {α β : ℕ → ℂ}
    (hCo : KcShiftTII.Coeffs (P.H:ℝ) P.N C ζ ζβ a b c d α β)
    (hG : KcShift95.Reduction.badRowSum (P.H:ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι C
      P.M P.N₀ a b c d P.Y P.D ≤ (P.D:ℝ)*P.Y*P.M*P.N₀*(Lg P)^(-E))
    (hE : 2*((Lg P)^C*(Lg P)^C)^2*rowMass P (eWeight P) ≤
      Cb*(P.D:ℝ)*P.Y*P.M*P.N₀*(Lg P)^(-E)) :
    ‖weightedBlock P ζ a b c d α β-weightedGood P ζ a b c d α β‖ ≤
      (1+Cb)*blockBase P*(Lg P)^(-E) := by
  have hd : 0 < (P.D:ℝ) := by exact_mod_cast (by have := hP.hD1; omega : 0 < P.D)
  have hz : 0 ≤ Vp P^2/(P.D:ℝ) := by positivity
  have hn := excision_rows P hP h hprod hg1 hg2 hψ hCo hG hE
  unfold weightedBlock weightedGood
  rw [← mul_sub,KcShift95.Reduction.pos_norm_scale _ _ hz]
  refine (mul_le_mul_of_nonneg_left hn hz).trans_eq ?_
  unfold blockBase
  field_simp [hd.ne']

lemma weightedBlock_eq (P : PrmW) (h : SameMarks P) (ζ : ℝ) (a b c d : ℕ) (α β : ℕ → ℂ) :
    weightedBlock P ζ a b c d α β =
      ((KcShiftTII.Vmass (P.H:ℝ) P.N P.k P.lam^2/(P.D:ℝ):ℝ):ℂ) *
      KcShift95.Reduction.pairTDw (P.H:ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι
        (KcSec10.W.cellTW P.U P.T) P.M P.N₀ a b c d P.Y α β P.D := by
  unfold weightedBlock
  rw [mass_eq P h]

end
end KcShift95.Transfer
