import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Joint
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseMinor
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli

namespace OriginSieve
open Finset Filter
open scoped Classical
noncomputable section

def twist (N T : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ p ∈ carrier N T, χ ((N-p : ℕ) : ZMod q)
def bad (N T q : ℕ) := (carrier N T).filter fun p => ¬ (N-p).Coprime q

lemma character_bound (N T q : ℕ) [NeZero q] (hn : 2*T ≤ N) (hc : N.Coprime q)
    (B : ℝ) (hb : 0 ≤ B) (hh : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖twist N T χ‖ ≤ B) :
    |VariableSieve.discrepancy (carrier N T) (rawMass N T) q| ≤ B + (bad N T q).card / (q.totient : ℝ) := by
  let S := carrier N T
  let A := S.filter fun p => q ∣ p
  let G := S.filter fun p => (N-p).Coprime q
  let f := fun χ : DirichletCharacter ℂ q => χ (N : ZMod q)⁻¹ * twist N T χ
  have hu := (ZMod.isUnit_iff_coprime N q).mpr hc
  have hsum : ∑ χ, f χ = (q.totient : ℂ) * (A.card : ℂ) := by
    unfold f twist A
    simp only [mul_sum]
    rw [sum_comm,natCast_card_filter,mul_sum]
    apply sum_congr rfl
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    have he : (N : ZMod q) = ((N-p : ℕ) : ZMod q) ↔ q ∣ p := by
      rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (Nat.sub_le _ _),
        Nat.sub_sub_self (by omega : p ≤ N)]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    by_cases hd : q ∣ p <;> simp [he,hd]
  have hprincipal : f 1 = (G.card : ℂ) := by
    unfold f twist G
    have hi : IsUnit (N : ZMod q)⁻¹ := by
      rw [← hu.unit_spec,ZMod.inv_coe_unit]
      exact Units.isUnit _
    rw [MulChar.one_apply hi,one_mul,natCast_card_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : (N-p).Coprime q
    · rw [ite_eq_left h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)]
    · rw [ite_eq_right h,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  let C := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hc' : (C.card : ℝ) ≤ q.totient := by
    have he := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at he
    have h := card_le_card (erase_subset 1 (univ : Finset (DirichletCharacter ℂ q)))
    rw [card_univ,he] at h
    exact_mod_cast h
  have hnrm : ‖(q.totient : ℂ) * (A.card : ℂ) - G.card‖ ≤ (q.totient : ℝ) * B := by
    rw [← hsum,← hprincipal,← sum_erase_eq_sub (mem_univ _)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _χ ∈ C, B := by
        refine sum_le_sum fun χ hχ => ?_
        unfold f
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
          (hh χ (mem_erase.mp hχ).1)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  have hreal : |(q.totient : ℝ) * A.card - G.card| ≤ (q.totient : ℝ) * B := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    exact hnrm
  have hcard : (G.card : ℝ) + (bad N T q).card = rawMass N T := by
    unfold rawMass
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun p => (N-p).Coprime q)
  have hphi : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change |(A.card : ℝ) - rawMass N T / q.totient| ≤ _
  rw [← mul_le_mul_iff_right₀ hphi,← abs_of_pos hphi,← abs_mul,abs_of_pos hphi,
    mul_sub,mul_div_cancel₀ _ hphi.ne',mul_add,mul_div_cancel₀ _ hphi.ne']
  rw [abs_le] at hreal ⊢
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bad N T q).card]
end
end OriginSieve
