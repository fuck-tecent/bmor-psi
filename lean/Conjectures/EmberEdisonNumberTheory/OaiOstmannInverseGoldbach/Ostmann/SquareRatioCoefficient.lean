import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RationalProfileLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AnchorGraphEvolution.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def anchorIncoming {n : ℕ} (α : Fin n → ℤ) (t : Fin n → Bool)
    (j : Fin n) (b : Bool) : ℤ :=
  finalCopyParity t * anchorCodeEntry α t j b

theorem copyPathParity_snoc_prefix {n : ℕ} (t : Fin n → Bool) (b : Bool)
    (j : ℕ) (hj : j ≤ n) :
    copyPathParity (finiteCopyPath (Fin.snoc t b)) j = copyPathParity (finiteCopyPath t) j := by
  apply copyPathParity_congr_prefix
  intro h hh
  have hhn : h < n := lt_of_lt_of_le hh hj
  simp only [finiteCopyPath, hhn, Nat.lt_succ_of_lt hhn, dite_true]
  exact @Fin.snoc_castSucc n (fun _ => Bool) b t ⟨h, hhn⟩

theorem anchorCodeEntry_snoc {n : ℕ} (α : Fin (n + 1) → ℤ)
    (t : Fin n → Bool) (u b : Bool) (j : Fin n) :
    anchorCodeEntry α (Fin.snoc t u) j.castSucc b =
      anchorCodeEntry (fun j => α j.castSucc) t j b := by
  have hp := copyPathParity_snoc_prefix t u j (Nat.le_of_lt j.isLt)
  simp only [anchorCodeEntry, finiteAnchorCode, Fin.val_castSucc, hp,
    @Fin.snoc_castSucc n (fun _ => Bool) u t j]


theorem anchorIncoming_snoc_old {n : ℕ} (α : Fin (n + 1) → ℤ)
    (t : Fin n → Bool) (u b : Bool) (j : Fin n) :
    anchorIncoming α (Fin.snoc t u) j.castSucc b =
      transferCopySign u * anchorIncoming (fun j => α j.castSucc) t j b := by
  unfold anchorIncoming
  rw [finalCopyParity_snoc, anchorCodeEntry_snoc, mul_assoc]

theorem anchorIncoming_snoc_new {n : ℕ} (α : Fin (n + 1) → ℤ)
    (t : Fin n → Bool) (u b : Bool) :
    anchorIncoming α (Fin.snoc t u) (Fin.last n) b =
      (transferCopySign u * finalCopyParity t) *
        (if b then (anchorSignPair (α (Fin.last n)) (finalCopyParity t) u).1
         else (anchorSignPair (α (Fin.last n)) (finalCopyParity t) u).2) := by
  have hp := copyPathParity_snoc_prefix t u n le_rfl
  unfold anchorIncoming
  rw [finalCopyParity_snoc]
  congr 1
  simp only [anchorCodeEntry, finiteAnchorCode, Fin.val_last, hp,
    @Fin.snoc_last n (fun _ => Bool) u t]
  rfl


theorem anchorIncoming_created_by_transfer {H Y : Type*}
    (graph : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (a i : H)
    {n : ℕ} (α : Fin (n + 1) → ℤ) (t : Fin n → Bool) (u b : Bool)
    (hincoming : graph (some (.inl a)) (some (.inl i)) = finalCopyParity t)
    (hpivot : graph (some (.inl a)) none = α (Fin.last n)) :
    anchorIncoming α (Fin.snoc t u) (Fin.last n) b =
      transferredGraph graph (.inl (b, a)) (.inl (u, i)) := by
  have hs := copyPathParity_sign (finiteCopyPath t) n
  change finalCopyParity t = 1 ∨ finalCopyParity t = -1 at hs
  have hpair := transferred_anchor_pair graph a i (α (Fin.last n)) (finalCopyParity t)
    hs hincoming hpivot u
  rw [anchorIncoming_snoc_new]
  have hsq : (transferCopySign u * finalCopyParity t) ^ 2 = 1 := by
    rw [mul_pow, transferCopySign_sq]
    rcases hs with hs | hs <;> simp only [hs] <;> norm_num
  cases b
  · have he := congrArg Prod.snd hpair
    dsimp only at he
    simp only [Bool.false_eq_true, ite_false]
    rw [← he]
    rw [← mul_assoc, ← pow_two, hsq, one_mul]
  · have he := congrArg Prod.fst hpair
    dsimp only at he
    simp only [ite_true]
    rw [← he]
    rw [← mul_assoc, ← pow_two, hsq, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquareRatioCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem squareCharacterMass_inv {p : ℕ} [Fact p.Prime]
    (a : MulChar (ZMod p) ℂ → ℝ) (ρ : MulChar (ZMod p) ℂ) :
    squareCharacterMass (fun ν => a ν⁻¹) ρ = squareCharacterMass a ρ⁻¹ := by
  classical
  unfold squareCharacterMass
  simp only [Finset.sum_filter]
  have h := (Equiv.inv (MulChar (ZMod p) ℂ)).bijective.sum_comp
    (fun ν => if ν ^ 2 = ρ then a ν⁻¹ else 0)
  change (∑ ν : MulChar (ZMod p) ℂ, if ν⁻¹ ^ 2 = ρ then a (ν⁻¹)⁻¹ else 0) = _ at h
  refine h.symm.trans ?_
  apply Finset.sum_congr rfl
  intro ν _
  simp only [inv_inv, inv_pow, inv_eq_iff_eq_inv]

theorem ratioTest_mellinCoefficient {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (h0 : F 0 = 0) (hy : F y = 0)
    (ν : MulChar (ZMod p) ℂ) :
    mellinCoefficient (ratioTest F y) ν =
      ((p : ℂ) / (Fintype.card (ZMod p)ˣ : ℂ)) *
        ratioDifferenceTransform F y ν⁻¹ := by
  have h := ratioDifferenceTransform_eq_mellin F y h0 hy ν⁻¹
  rw [inv_inv] at h
  rw [h]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hU : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp


theorem ratioTest_square_mellin_bound {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (h0 : F 0 = 0) (hy : F y = 0)
    (K : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun z => ratioTest F y (K * z ^ 2)) ρ‖ ^ 2 ≤
      2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        squareCharacterMass (fun ν => ‖ratioDifferenceTransform F y ν‖ ^ 2) ρ⁻¹ := by
  classical
  have h := mellinCoefficient_square_pullback_bound Finset.univ
    (mellinCoefficient (ratioTest F y)) (ratioTest F y)
    (fun z => (mellin_inversion _ z).symm) K ρ
  simp_rw [ratioTest_mellinCoefficient F y h0 hy, norm_mul, norm_div,
    Complex.norm_natCast, mul_pow] at h
  have he : (∑ ν ∈ Finset.univ.filter (fun ν : MulChar (ZMod p) ℂ => ν ^ 2 = ρ),
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        ‖ratioDifferenceTransform F y ν⁻¹‖ ^ 2) =
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        squareCharacterMass (fun ν => ‖ratioDifferenceTransform F y ν‖ ^ 2) ρ⁻¹ := by
    rw [← Finset.mul_sum]
    apply congrArg (fun r : ℝ => ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 * r)
    change squareCharacterMass (fun ν => ‖ratioDifferenceTransform F y ν⁻¹‖ ^ 2) ρ = _
    exact squareCharacterMass_inv (fun ν => ‖ratioDifferenceTransform F y ν‖ ^ 2) ρ
  rw [he] at h
  exact h.trans_eq (by ring)

noncomputable def quartetRatioValue {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : (ZMod p)ˣ)
    (z t r : (ZMod p)ˣ) : ℂ :=
  ratioTest (fun d =>
    fieldBottomPairValue g d (quartetLeftRatio left z d (d - y)) *
      fieldBottomPairValue h (d - y) (quartetRightRatio right t d (d - y))) y r

theorem quartetRatioValue_at_difference {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y d e z t : (ZMod p)ˣ)
    (hdiff : (d : ZMod p) - e = y) :
    quartetRatioValue g h left right y z t (d / e) =
      fieldBottomPairValue g d (quartetLeftRatio left z d e) *
        fieldBottomPairValue h e (quartetRightRatio right t d e) := by
  have hde : (d : ZMod p) ≠ e := by
    intro he
    have hz : (y : ZMod p) = 0 := by rw [← hdiff, he, sub_self]
    exact Units.ne_zero y hz
  have ht : d / e ≠ 1 := by
    intro hh
    apply hde
    exact Units.ext_iff.mp (div_eq_one.mp hh)
  have hc := pair_coordinates_reconstruct (d : ZMod p) e (Units.ne_zero e) hde
  have hx : (y : ZMod p) * ((d / e : (ZMod p)ˣ) : ZMod p) /
      (((d / e : (ZMod p)ˣ) : ZMod p) - 1) = d := by
    rw [← hdiff, Units.val_div_eq_div_val]
    exact congrArg Prod.fst hc
  simp only [quartetRatioValue, ratioTest, ht, ite_false, hx, sub_eq_iff_eq_add.mpr
    (show (d : ZMod p) = (e : ZMod p) + y by linear_combination hdiff)]

theorem quartetRatioValue_square_mellin_bound {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : (ZMod p)ˣ)
    (z t K : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun r => quartetRatioValue g h left right y z t (K * r ^ 2)) ρ‖ ^ 2 ≤
      2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        squareCharacterMass (fun ν => ‖quartetParameterValue g h left right ν y z t‖ ^ 2) ρ⁻¹ := by
  exact ratioTest_square_mellin_bound _ y (by simp) (by simp) K ρ

end Ostmann

end OAI

end
