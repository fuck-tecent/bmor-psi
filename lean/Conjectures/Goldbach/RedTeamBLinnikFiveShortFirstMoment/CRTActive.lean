import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxDefs

/-! Independent period labels and active weights on coprime moduli. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Five.Aux

variable {Q A d e : ℕ}

/-- The label residues are jointly uniform, even if the given periods are not minimal. -/
def labelCRT (hd : d.Coprime e) : Fin (d*e) ≃ Fin d × Fin e :=
  Equiv.ofBijective (fun i =>
    (⟨i.val % d, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt i.isLt))⟩,
     ⟨i.val % e, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt))⟩)) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
      intro i j hij
      apply Fin.ext
      have hm : i.val ≡ j.val [MOD d*e] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hd).mp
          ⟨congrArg (fun x : Fin d × Fin e => x.1.val) hij,
           congrArg (fun x : Fin d × Fin e => x.2.val) hij⟩
      exact hm.eq_of_lt_of_lt i.isLt j.isLt)

theorem labelCRT_fst (hd : d.Coprime e) (i : Fin (d*e)) :
    (labelCRT hd i).1.val = i.val % d := rfl

theorem labelCRT_snd (hd : d.Coprime e) (i : Fin (d*e)) :
    (labelCRT hd i).2.val = i.val % e := rfl

theorem period_prod (h : Q.Coprime A)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) :
    2^(d*e) ≡ 1 [MOD Q*A] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul h).mp
  constructor
  · rw [pow_mul]
    simpa only [one_pow] using hQ.pow e
  · rw [Nat.mul_comm d e, pow_mul]
    simpa only [one_pow] using hA.pow d

private theorem pow_mod_period (hQ : 2^d ≡ 1 [MOD Q]) (i : ℕ) :
    (2 : ZMod Q)^i = (2 : ZMod Q)^(i % d) := by
  refine pow_eq_pow_of_modEq (Nat.mod_modEq i d).symm ?_
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hQ

theorem labelCRT_pow (h : Q.Coprime A) (hd : d.Coprime e)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (i : Fin (d*e)) :
    ZMod.chineseRemainder h ((2 : ZMod (Q*A))^i.val) =
      ((2 : ZMod Q)^(labelCRT hd i).1.val, (2 : ZMod A)^(labelCRT hd i).2.val) := by
  rw [map_pow, map_ofNat, labelCRT_fst, labelCRT_snd]
  apply Prod.ext
  · simpa using pow_mod_period hQ i.val
  · simpa using pow_mod_period hA i.val

theorem labelCRT_pow_symm (h : Q.Coprime A) (hd : d.Coprime e)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (i : Fin d) (j : Fin e) :
    ZMod.chineseRemainder h ((2 : ZMod (Q*A))^((labelCRT hd).symm (i,j)).val) =
      ((2 : ZMod Q)^i.val, (2 : ZMod A)^j.val) := by
  rw [labelCRT_pow h hd hQ hA, Equiv.apply_symm_apply]

theorem unit_sub_pow_iff (h : Q.Coprime A) (hd : d.Coprime e)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (z : ZMod (Q*A)) (i : Fin (d*e)) :
    IsUnit (z - 2^i.val) ↔
    IsUnit ((ZMod.chineseRemainder h z).1 - 2^(labelCRT hd i).1.val) ∧
    IsUnit ((ZMod.chineseRemainder h z).2 - 2^(labelCRT hd i).2.val) := by
  rw [← isUnit_map_iff (ZMod.chineseRemainder h), map_sub, labelCRT_pow h hd hQ hA,
    Prod.isUnit_iff]
  rfl

theorem active_prod (h : Q.Coprime A) (hd : d.Coprime e)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (z : ZMod (Q*A)) :
    active (Q*A) (d*e) z = active Q d (ZMod.chineseRemainder h z).1 *
      active A e (ZMod.chineseRemainder h z).2 := by
  unfold active
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
    mul_mul_mul_comm ((Q:ℝ) / Q.totient) (𝔼 i : Fin d,
      if IsUnit ((ZMod.chineseRemainder h z).1 - 2^i.val) then (1 : ℝ) else 0)]
  congr 1
  rw [Fintype.expect_mul_expect, ← expect_product', univ_product_univ]
  refine Fintype.expect_equiv (labelCRT hd) _ _ fun i => ?_
  simp only [unit_sub_pow_iff h hd hQ hA z i]
  by_cases h₁ : IsUnit ((ZMod.chineseRemainder h z).1 - 2^(labelCRT hd i).1.val) <;> simp [h₁]

end Five.Aux
