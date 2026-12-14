import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowSavings
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveCharacters

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

The box form of the principal character loss is adapted from logtrusoul,
Goldbach-Proofs, Dyadic2kLitP3starUpperSieveGrh/Proof1.lean, lines 605–688
(Apache-2.0). We reuse the imported prime interval estimates in
PortWangSieveS1BaseCountLowerPremise/SieveCharacters.lean.
Our kernel is centred on the reduced residues, at the moving target L.
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star

private theorem primeFactors_card_le_log {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ Nat.log 2 d := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
      ((Nat.prod_primeFactors_dvd_iff hd).mpr (Finset.Subset.refl _))

private def unitPrimeCount (d : ℕ) (U : Finset ℕ) : ℕ :=
  (U.filter fun u : ℕ => u.Coprime d).card

private theorem boxTwist_one_eq_unitPrimeCount (d : ℕ) (U : Finset ℕ) :
    boxTwist (1 : DirichletCharacter ℂ d) U = (unitPrimeCount d U : ℂ) := by
  rw [boxTwist_one, unitPrimeCount]
  congr 2
  ext p
  simp [ZMod.isUnit_iff_coprime]

private theorem unitPrimeCount_defect {d : ℕ} [NeZero d] (U : Finset ℕ)
    (hU : ∀ u ∈ U, u.Prime) :
    (unitPrimeCount d U : ℝ) ≤ U.card ∧ (U.card : ℝ) - unitPrimeCount d U ≤ Nat.log 2 d := by
  have hsub : (U.filter fun u : ℕ => ¬ u.Coprime d) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpU, hnot⟩ := Finset.mem_filter.mp hp
    have hprime := hU p hpU
    have hpd : p ∣ d := by simpa [hprime.coprime_iff_not_dvd] using hnot
    exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne d)).mpr ⟨hprime, hpd⟩
  have hcap := (Finset.card_le_card hsub).trans (primeFactors_card_le_log (NeZero.ne d))
  have heq : unitPrimeCount d U + (U.filter fun u : ℕ => ¬ u.Coprime d).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have heqR : (unitPrimeCount d U : ℝ) + ((U.filter fun u : ℕ => ¬ u.Coprime d).card : ℝ) =
      U.card := by exact_mod_cast heq
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (U.filter fun u : ℕ => ¬ u.Coprime d).card]
  · linarith [show ((U.filter fun u : ℕ => ¬ u.Coprime d).card : ℝ) ≤ Nat.log 2 d by
      exact_mod_cast hcap]

/-- The principal character omits only the primes dividing the modulus. -/
theorem box_principal_loss {d : ℕ} [NeZero d] {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ)
    (hU : ∀ u ∈ U, u.Prime) (hV : ∀ v ∈ V, v.Prime) (hW : ∀ w ∈ W, w.Prime) :
    ‖threeFactorTerm a U V W 1 - (U.card : ℂ) * V.card * W.card‖ ≤
      (Nat.log 2 d : ℝ) * ((V.card : ℝ) * W.card + (U.card : ℝ) * W.card + (U.card : ℝ) * V.card) := by
  classical
  obtain ⟨hu, heu⟩ := unitPrimeCount_defect U hU (d := d)
  obtain ⟨hv, hev⟩ := unitPrimeCount_defect V hV (d := d)
  obtain ⟨hw, hew⟩ := unitPrimeCount_defect W hW (d := d)
  let m (S : Finset ℕ) : ℝ := unitPrimeCount d S
  let n (S : Finset ℕ) : ℝ := S.card
  have ha' : IsUnit a⁻¹ := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have hone : (1 : DirichletCharacter ℂ d) a⁻¹ = 1 := MulChar.one_apply ha'
  have hterm : threeFactorTerm a U V W 1 = ((m U * m V * m W : ℝ) : ℂ) := by
    rw [threeFactorTerm, hone, one_mul, boxTwist_one_eq_unitPrimeCount,
      boxTwist_one_eq_unitPrimeCount, boxTwist_one_eq_unitPrimeCount]
    simp [m, mul_assoc]
  have htotal : (U.card : ℂ) * V.card * W.card = ((n U * n V * n W : ℝ) : ℂ) := by
    simp [n]
  change m U ≤ n U at hu
  change m V ≤ n V at hv
  change m W ≤ n W at hw
  change n U - m U ≤ _ at heu
  change n V - m V ≤ _ at hev
  change n W - m W ≤ _ at hew
  have hprod : m U * m V * m W ≤ n U * n V * n W :=
    mul_le_mul (mul_le_mul hu hv (by dsimp [m]; positivity) (by dsimp [n]; positivity)) hw
      (by dsimp [m]; positivity) (by dsimp [n]; positivity)
  rw [hterm, htotal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hprod), neg_sub]
  change n U * n V * n W - m U * m V * m W ≤ _
  calc
    _ = (n U - m U) * (n V * n W) + (n V - m V) * (m U * n W) +
        (n W - m W) * (m U * m V) := by ring
    _ ≤ (Nat.log 2 d : ℝ) * (n V * n W) + (Nat.log 2 d : ℝ) * (n U * n W) +
        (Nat.log 2 d : ℝ) * (n U * n V) := by
      apply add_le_add (add_le_add _ _) _
      · exact mul_le_mul_of_nonneg_right heu (by dsimp [n]; positivity)
      · exact mul_le_mul hev (mul_le_mul_of_nonneg_right hu (by dsimp [n]; positivity))
          (by dsimp [m, n]; positivity) (Nat.cast_nonneg _)
      · exact mul_le_mul hew (mul_le_mul hu hv (by dsimp [m]; positivity) (by dsimp [n]; positivity))
          (by dsimp [m]; positivity) (Nat.cast_nonneg _)
    _ = _ := by dsimp [n]; ring

namespace Box
variable {k L r : ℕ} (B : Box k L)

theorem residue_complex :
    (B.residue r : ℂ) = boxClassMass (L:ZMod r) B.Q₁ B.Q₂ B.Q₃ := by
  simp only [residue, boxClassMass, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ZMod.natCast_eq_natCast_iff']
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  simp only [eq_comm (a := (p*q*s) % r)]

theorem principal_complex (hc : L.Coprime r) :
    threeFactorTerm (L:ZMod r) B.Q₁ B.Q₂ B.Q₃ 1 =
      ∑ p ∈ B.Q₁, ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (p*q*s).Coprime r then (1:ℂ) else 0 := by
  have ha := (ZMod.isUnit_iff_coprime L r).mpr hc
  have ha' : IsUnit (L:ZMod r)⁻¹ := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [threeFactorTerm, MulChar.one_apply ha', one_mul]
  rw [boxTwist, boxTwist, boxTwist, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he : (1 : DirichletCharacter ℂ r) ((p*q*s:ℕ):ZMod r) =
      if (p*q*s).Coprime r then (1:ℂ) else 0 := by
    split_ifs with h
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr h)
  simpa only [Nat.cast_mul, map_mul, mul_assoc] using he

theorem err_complex (hc : L.Coprime r) :
    (B.err r : ℂ) = boxClassMass (L:ZMod r) B.Q₁ B.Q₂ B.Q₃ -
      threeFactorTerm (L:ZMod r) B.Q₁ B.Q₂ B.Q₃ 1 / (r.totient:ℂ) := by
  rw [← B.residue_complex, B.principal_complex hc]
  simp only [err, hbKernel, sum_sub_distrib, residue, Complex.ofReal_sub]
  congr 1
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_zero, Finset.sum_div]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  split <;> simp

theorem loss_complex (hc : L.Coprime r) :
    (B.loss r : ℂ) = (threeFactorTerm (L:ZMod r) B.Q₁ B.Q₂ B.Q₃ 1 -
      (B.Q₁.card:ℂ) * B.Q₂.card * B.Q₃.card) / (r.totient:ℂ) := by
  rw [loss, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, B.residue_complex,
    B.err_complex hc, pool, card_product, card_product]
  push_cast
  ring

end Box

theorem log_arg {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (ht : r ≤ 2^k) :
    0 ≤ Real.log (2*(r:ℝ)*radius k) ∧
      Real.log (2*(r:ℝ)*radius k) ≤ 3 * Real.log (radius k) := by
  have ha : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hb : (2:ℝ) ≤ radius k := by
    unfold radius
    exact_mod_cast (show 2 ≤ (2:ℕ)^k by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hc : (r:ℝ) ≤ radius k := Nat.cast_le.mpr ht
  have hd := radius_pos k
  constructor
  · exact Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha)
        (radius_one k))
  · have h : 2 * (r:ℝ) * radius k ≤ radius k ^ 3 := by
      rw [pow_succ, sq]
      gcongr
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h

theorem small_point (hgrh : DirichletGRH) : SmallPoint := by
  obtain ⟨C,hC,h⟩ := grh_threePrimeBox hgrh
  refine ⟨C * 3^6, by positivity, ?_⟩
  intro k hk L B r hr ht hc
  let _ : NeZero r := ⟨hr.ne'⟩
  have he := h r (L:ZMod r) ((ZMod.isUnit_iff_coprime _ _).mpr hc)
    B.D₁ B.X₁ B.D₂ B.X₂ B.D₃ B.X₃ (2^k)
    B.lo₁ B.ord₁ B.hi₁ B.lo₂ B.ord₂ B.hi₂ B.lo₃ B.ord₃ B.hi₃
  rw [← Real.norm_eq_abs, ← Complex.norm_real, B.err_complex hc]
  refine he.trans ?_
  have hh := radius_pos k
  have hg := log_arg hk hr ht
  calc
    _ = C * (Real.sqrt B.X₁ * Real.sqrt B.X₂ * Real.sqrt B.X₃) *
        Real.log (2*(r:ℝ)*radius k)^6 := by unfold radius; ring
    _ ≤ C * radius k ^ (1/2:ℝ) * (3*Real.log (radius k))^6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left B.sqrt_volume hC.le)
        (pow_le_pow_left₀ hg.1 hg.2 6) (by positivity) (by positivity)
    _ = _ := by ring

theorem loss_point : LossPoint := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2)⁻¹ * 3, by positivity, ?_⟩
  intro k hk L B r hr ht hc
  let _ : NeZero r := ⟨hr.ne'⟩
  have he := box_principal_loss ((ZMod.isUnit_iff_coprime _ _).mpr hc) B.Q₁ B.Q₂ B.Q₃
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2)
  have hh := radius_pos k
  have hl := log_pos_of_k hk
  rw [← Real.norm_eq_abs, ← Complex.norm_real, B.loss_complex hc, norm_div,
    Complex.norm_natCast, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine he.trans ?_
  calc
    _ ≤ (Real.log 2)⁻¹ * Real.log (radius k) * (3 * radius k ^ (91/100:ℝ)) :=
      mul_le_mul (log_dyadic_bound hr ht) B.pair_volume (by positivity) (by positivity)
    _ = _ := by ring

end ChenBox
end
