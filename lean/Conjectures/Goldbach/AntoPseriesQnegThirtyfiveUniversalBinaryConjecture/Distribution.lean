import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Theta

/-! Distribution in generator residue classes. The Fourier inversion follows
MAYRayGeneratorUniform.generator_vm_saving. The main term retains the exact
whole-class mass so a class prime theorem error is never summed unscaled. -/
open NumberField CMGold MaynardFiniteRay MaynardClassOrbit Finset Filter
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

def classOf (J : Idl⁰) (I : Idl) : Prop := idealClass I = (ClassGroup.mk0 J)⁻¹
def psiWeight (X : ℕ) (P : Idl → Prop) := ∑ I ∈ (idealBall K X).filter P, vm I
def thetaWeight (X : ℕ) (P : Idl → Prop) :=
  ∑ I ∈ thetaSet X P, Real.log (I.absNorm:ℝ)
def rayIndex (d : Idl) : ℝ := Nat.card (Residues d)

theorem rayIndex_one {d : Idl} (hd : d ≠ 0) : 1 ≤ rayIndex d := by
  let := red_finite hd
  unfold rayIndex
  exact_mod_cast (show 1 ≤ Nat.card (Residues d) from Nat.card_pos)

theorem generator_psi {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : Idl, d ≠ 0 → d.absNorm ≤ X →
      ∀ J : Idl⁰, IsCoprime J.val d → ∀ a : (O ⧸ d)ˣ,
      |psiWeight X (generatorResidue J a) - psiWeight X (classOf J) / rayIndex d| ≤
        (X:ℝ)^(1/2+ε) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ray_class_psi 1 hε, eventually_ge_atTop 2,
    ss_absorb (a:=0) (b:=1/2+ε) (1/Real.log 2) 2 (by linarith)] with X hx hx2 hx'
  intro d hd hdX J hc a
  have hp : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog := Real.log_nonneg hp
  let := red_finite hd
  let := Fintype.ofFinite (O ⧸ d)
  choose η hη using fun T => exists_realizing (residueCharacter d T) (residueCharacter_unit d T)
  let F (T : Residues d) := η T J.val * ∑ I ∈ idealBall K X with
    idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I:ℂ)*η T I
  let w (T : Residues d) := residueCharacter d T (↑(a⁻¹))
  have hw : w 1 = 1 := by unfold w; rw [residueCharacter_one,MulChar.one_apply_coe]
  have hwu (T : Residues d) : ‖w T‖ = 1 := by
    unfold w
    rw [residueCharacter_apply]
    exact ((residueDual d T).isOfFinOrder
      (isOfFinOrder_of_finite (QuotientGroup.mk' (unitImage d) a⁻¹))).norm_eq_one
  have hp' : Realizes (1 : MulChar (O ⧸ d) ℂ) (η 1) := by
    simpa only [residueCharacter_one] using hη 1
  let G := ∑ I ∈ idealBall K X with idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I:ℂ)
  have hprincipal : ‖F 1 - G‖ ≤ (X:ℝ)^(1/2+ε) := by
    rw [norm_sub_rev]
    refine (principal_ray_vm_error hd hp' J hc X hx2).trans ?_
    rw [Real.rpow_zero,mul_one] at hx'
    have hl : Real.log (d.absNorm:ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast norm_pos hd) (by exact_mod_cast hdX)
    exact (mul_le_mul_of_nonneg_left hl (div_nonneg hlog h2.le)).trans
      ((by ring : Real.log X / Real.log 2 * Real.log X = 1/Real.log 2 * (Real.log X)^2).le.trans hx')
  have hne (T : Residues d) (hT : T≠1) : ‖F T‖ ≤ (X:ℝ)^(1/2+ε) := by
    unfold F
    rw [norm_mul,(hη T).norm_of_coprime hd J hc,one_mul]
    exact hx d hd (by rw [pow_one];exact_mod_cast hdX) _ (residueCharacter_ne_one d hT) _ (hη T) _
  have hu := average_projection_bound hwu hw (residue_fourier_vm η hη J a X) hprincipal hne
  rw [psiWeight,psiWeight,rayIndex,Nat.card_eq_fintype_card,← Real.norm_eq_abs,← Complex.norm_real,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_sum,Complex.ofReal_natCast]
  exact hu

def discrepancy (X : ℕ) (d : Idl) (J : Idl⁰) (a : (O ⧸ d)ˣ) : ℝ :=
  |thetaWeight X (generatorResidue J a) - thetaWeight X (classOf J) / rayIndex d|

theorem generator_theta {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : Idl, d ≠ 0 → d.absNorm ≤ X →
      ∀ J : Idl⁰, IsCoprime J.val d → ∀ a : (O ⧸ d)ˣ,
      discrepancy X d J a ≤ 3 * (X:ℝ)^(1/2+ε) := by
  filter_upwards [generator_psi hε, eventually_ge_atTop 1,
    ss_absorb (a:=1/2) (b:=1/2+ε) 4 1 (by linarith)] with X hx hx1 hx'
  rw [pow_one] at hx'
  intro d hd hdX J hc a
  let P := generatorResidue J a
  let Q := classOf J
  have hp : |psiWeight X P - thetaWeight X P| ≤ (X:ℝ)^(1/2+ε) :=
    (simple_theta_diff P X hx1).trans hx'
  have hq : |psiWeight X Q / rayIndex d - thetaWeight X Q / rayIndex d| ≤ (X:ℝ)^(1/2+ε) := by
    have hi := rayIndex_one hd
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hi)]
    exact (div_le_self (abs_nonneg _) hi).trans ((simple_theta_diff Q X hx1).trans hx')
  have hh : |psiWeight X P - psiWeight X Q / rayIndex d| ≤ (X:ℝ)^(1/2+ε) := hx d hd hdX J hc a
  change |thetaWeight X P - thetaWeight X Q / rayIndex d| ≤ _
  rw [abs_le] at hp hq hh ⊢
  constructor <;> linarith

end Disc35
end
