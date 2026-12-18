import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Charge
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Joint

namespace OriginSieve
open Finset Filter ChenMertens ChenCore
open scoped Classical
noncomputable section

lemma cover_mass {N T : ℕ} (ht : 20 ≤ T) (hn : 2*T ≤ N) :
    rawMass N T ≤ ∑ a ∈ outerBand N, ∑ b ∈ middle N, ((piece N T a b).card:ℝ) := by
  let S (a b : ℕ) := (piece N T a b).image (fun c => N-a*b*c)
  have hsub : carrier N T ⊆ (outerBand N).biUnion (fun a => (middle N).biUnion (S a)) := by
    intro p hp
    obtain ⟨hw,a,b,c,pa,pb,pc,haz,hay,hby,hbc,he⟩ := mem_filter.mp hp
    have hh := mem_Ioc.mp hw
    have ha : a ∈ outerBand N := mem_filter.mpr ⟨mem_Ico.mpr ⟨haz,hay⟩,pa⟩
    have hd := Nat.mul_pos pa.pos pb.pos
    have habb : a*b*b ≤ N := (Nat.mul_le_mul_left _ hbc).trans (he.trans_le (Nat.sub_le _ _))
    have hb' : b*b < N := by
      have h : b*b < a*(b*b) := by
        simpa using Nat.mul_lt_mul_of_pos_right pa.one_lt (Nat.mul_pos pb.pos pb.pos)
      rw [← mul_assoc] at h
      exact h.trans_le habb
    have hbr : (b:ℝ) < (N:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow,Real.lt_sqrt (by positivity : (0:ℝ) ≤ b),sq]
      exact_mod_cast hb'
    have hb : b ∈ middle N := mem_filter.mpr ⟨mem_Ico.mpr ⟨hby,Nat.lt_ceil.mpr hbr⟩,pb⟩
    refine mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨c,?_,by omega⟩⟩⟩
    rw [piece,ite_eq_left habb]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,pc⟩
    · unfold bot
      rw [Nat.div_lt_iff_lt_mul hd,mul_comm c]
      omega
    · unfold top
      rw [Nat.le_div_iff_mul_le hd,mul_comm c]
      omega
  unfold rawMass
  push_cast
  norm_cast
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun a _ => card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le)

theorem mass_proved : MassBound := by
  unfold MassBound Uniform
  filter_upwards [weighted,all_charges,growth 20] with N hw hc hg
  intro he T ht hn hT
  have hel : eligible N T := ⟨hn,hT⟩
  have h20 := hg T hel
  have hl := Real.log_natCast_nonneg N
  have h0 : 0 ≤ 10003/10000 * (lengthI T : ℝ) / Real.log N := by positivity
  refine (cover_mass h20 hn).trans ?_
  refine (sum_le_sum (fun a ha => sum_le_sum (hc T hel h20 a ha))).trans ?_
  simp only [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hw h0).trans ?_
  change _ ≤ 53/100 * (lengthI T : ℝ) / Real.log N
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hl
end
end OriginSieve
