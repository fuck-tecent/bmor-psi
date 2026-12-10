import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGramBoxes
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleEvenInput

namespace LiouvilleGramSingle
open Polynomial Finset Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part29a Char2Chowla.Part29b
open LiouvilleMaskedPeriod LiouvilleUniformDual LiouvilleUniformDualBox LiouvilleFibreQuotient LiouvilleDilatedGauge
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def coord (c : K) (base : K[X]) (x : K[X] × K[X]) : K[X] × K[X] :=
  tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c base false) x

noncomputable def modulus (d G : K[X]) (c : K) : K[X] := (C c⁻¹*G) /ₘ effective d G

def SignOn (d G base v : K[X]) (c : K) (ε : ℤ) (x : K[X] × K[X]) : Prop :=
  let e := effective d G
  let M := modulus d G c
  let p := frobNormMapK (coord c base x) + tdualShiftK c false v
  let A := p /ₘ e
  e ∣ p → ∀ W, IsCoprime A M → M^2 ∣ A*W-1 →
    muK (A^2+X*M^2) = ε * signZ2 (trK (phiDFK M A W))

noncomputable def amp (d G base v R : K[X]) (c : K) (ε : ℤ) (x : K[X] × K[X]) : ℤ :=
  -(guard d G base v x) * (ε * quotientMask (effective d G) (tdualShiftK c false v)
    (badFactors (modulus d G c) R) (coord c base x))

theorem amp_abs (d G base v R : K[X]) (c : K) {ε : ℤ} (hε : |ε| ≤ 1) (x : K[X] × K[X]) :
    |amp d G base v R c ε x| ≤ 1 := by
  unfold amp
  rw [abs_mul,abs_neg,abs_mul]
  calc
    _ ≤ 1 * (1*1) := mul_le_mul (abs_guard _ _ _ _ _) (mul_le_mul hε
      (quotientMask_abs_le_one (abs_badFactors _ _) _) (abs_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = _ := by decide

theorem amp_period {d G base v R D S : K[X]} (hd : d.Monic) (he : effective d G ∣ D)
    (hdS : d ∣ S) (hstep : D*R ∣ S) (c : K) (ε : ℤ)
    (hh : sqfullPartK (modulus d G c) ∣ R) : periodic S (amp d G base v R c ε) := by
  have hq := quotientMask_periodic (effective_monic hd) he (tdualShiftK c false v)
    (badFactors_periodic hh)
  have ht := periodic_tdual hq (sqrtK c⁻¹) false (tdualCaffK c base false)
  obtain ⟨z,hz⟩ := hstep
  intro x a b
  unfold amp
  rw [guard_periodic hdS G base v x a b]
  have hh1 (y : K[X]) : S*y = (D*R)*(z*y) := by rw [hz]; ring
  rw [hh1 a, hh1 b]
  exact congrArg (fun n : ℤ => -(guard d G base v x)*(ε*n)) (ht x (z*a) (z*b))

omit [Fintype K] [CharP K 2] in
theorem modulus_monic {d G : K[X]} {c : K} (hd : d.Monic) (hg : d ∣ G)
    (hM : (C c⁻¹ * G).Monic) : (modulus d G c).Monic :=
  (effective_monic hd).of_mul_monic_left ((effective_mul_modulus hd hg c⁻¹).symm ▸ hM)

/-- The exact single-prime factorization on the original Gram subbox, including any
zero from the X-adic guard. -/
theorem factor {d G base v R : K[X]} {c : K} (hc : c ≠ 0) (hd : d.Monic) (hg : d ∣ G)
    (hM : (C c⁻¹*G).Monic) (heR : effective d G ∣ R) (ε : ℤ) (x : K[X] × K[X])
    (hs : SignOn d G base v c ε x) :
    maskedOriginal d G base v x =
      amp d G base v R c ε x *
        ∏ P ∈ good (C c⁻¹*G) R, (chiMultiPK (C c⁻¹*G) {tdualShiftK c false v} P (coord c base x) *
          dilQuadSign P (C c⁻¹*G) (effective d G) (tdualShiftK c false v) (coord c base x)) := by
  have hv := maskedMu_eq_factors (modulus_monic hd hg hM) (effective_monic hd) heR (coord c base x) ε hs
  change maskedMu (modulus d G c) (effective d G) (tdualShiftK c false v) (coord c base x) = _ at hv
  have he : effective d G * modulus d G c = C c⁻¹*G := effective_mul_modulus hd hg _
  rw [he] at hv
  rw [pullback hd hg hc]
  change -(guard d G base v x)*maskedMu (modulus d G c) (effective d G)
    (tdualShiftK c false v) (coord c base x) = _
  rw [hv, prod_mul_distrib]
  unfold amp
  ring

theorem even_sign {d G base v : K[X]} {c : K} (hc : c ≠ 0) (hd : d.Monic) (hg : d ∣ G)
    (hM : (C c⁻¹*G).Monic) (hsmall : (effective d G).natDegree < G.natDegree)
    (x : K[X] × K[X]) (hvar : (shiftInput base v x).natDegree < G.natDegree) :
    SignOn d G base v c (oddInfSignK K (modulus d G c).natDegree) x := by
  let e := effective d G
  have he := effective_monic (G := G) hd
  have hm : (modulus d G c).natDegree = G.natDegree-e.natDegree := by
    rw [modulus,natDegree_divByMonic _ he,natDegree_C_mul (inv_ne_zero hc)]
  have hA : ((frobNormMapK (coord c base x)+tdualShiftK c false v) /ₘ e).natDegree ≤ (modulus d G c).natDegree := by
    have heq := frobNormMapK_tdualAffineK_add_shift c base v false x
    change frobNormMapK (coord c base x)+tdualShiftK c false v = C c⁻¹*X*shiftInput base v x at heq
    rw [heq,natDegree_divByMonic _ he,hm]
    apply Nat.sub_le_sub_right
    rw [mul_assoc,natDegree_C_mul (inv_ne_zero hc)]
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  intro _ W hcop hW
  exact muK_frob_single_odd (by rw [hm]; change e.natDegree < _ at hsmall; omega)
    hA (modulus_monic hd hg hM) rfl hcop hW

/-- In the odd Gram box the leading part is fixed. Dividing it and the perturbation
by the same effective divisor preserves the even infinite-place sign. -/
theorem odd_sign {d G base v : K[X]} {c : K} (hc : c ≠ 0) (hd : d.Monic)
    (hM : (C c⁻¹*G).Monic) {m κ : ℕ} (hb : base.Monic) (hbdeg : base.natDegree = m)
    (hGlo : m+1-κ ≤ G.natDegree) (hGhi : G.natDegree ≤ m)
    (hspace : 2*κ+(effective d G).natDegree ≤ m) (x : K[X] × K[X])
    (hv : (X*frobNormMapK x + v).natDegree ≤ m-2*κ) :
    SignOn d G base v c
      (evenInfSignK ((X*base) /ₘ effective d G) (C c * modulus d G c)) x := by
  let e := effective d G
  let k := m+1-G.natDegree
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk : k ≤ κ := by dsimp [k]; omega
  have he := effective_monic (G := G) hd
  have hEq : frobNormMapK (coord c base x)+tdualShiftK c false v =
      C c⁻¹*(X*base + X*(X*frobNormMapK x+v)) := by
    have heq := frobNormMapK_tdualAffineK_add_shift c base v false x
    change frobNormMapK (coord c base x)+tdualShiftK c false v = C c⁻¹*X*shiftInput base v x at heq
    rw [heq]; unfold shiftInput; ring
  have hb' : (X*base).natDegree = m+1 := by rw [natDegree_mul X_ne_zero hb.ne_zero,natDegree_X,hbdeg]; omega
  have hm' : (C c⁻¹*G).natDegree = m+1-k := by rw [natDegree_C_mul (inv_ne_zero hc)]; dsimp [k]; omega
  have hδ : (X*(X*frobNormMapK x+v)).natDegree ≤ m+1-2*k :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  intro _ W hcop hW
  rw [hEq] at hcop hW ⊢
  exact LiouvilleEvenInput.quotient_sign hc hk1 (monic_X.mul hb) hb' hM hm' he (by omega) hδ hcop hW

end LiouvilleGramSingle
