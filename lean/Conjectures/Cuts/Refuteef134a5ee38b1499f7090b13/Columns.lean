import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Digits
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Count
namespace Rev23
open Finset

def rowA (i p : ℕ) := i = 0 ∨ (p+6*i).Prime
def rowB (j p : ℕ) := j = 0 ∨ (8408400-p+6*j).Prime

instance decA (i : ℕ) : DecidablePred (rowA i) := fun p => by unfold rowA; infer_instance
instance decB (j : ℕ) : DecidablePred (rowB j) := fun p => by unfold rowB; infer_instance

lemma bound_t {t : ℕ} (h : pt t ∈ points) : t < 2097152 := by
  have l := mem_Icc.mp (mem_filter.mp h).1
  unfold pt at l
  omega

theorem bit_A {i : ℕ} (hi : i ≤ 46) (t : ℕ) :
    (A i).testBit t = true ↔ pt t ∈ points ∧ rowA i (pt t) := by
  by_cases h0 : i=0
  · simp only [A,h0,ite_true,bit_P,rowA,true_or,and_true]
  rw [A,ite_eq_right h0,Nat.testBit_and,Bool.and_eq_true,bit_P,Nat.testBit_shiftRight]
  apply and_congr_right
  intro h
  have h' := bound_t h
  rw [bit_X (by omega),show 2*(3*i+t)+1=pt t+6*i by unfold pt; omega]
  simp only [rowA,h0,false_or]

theorem bit_B {j : ℕ} (hj : j ≤ 46) (t : ℕ) :
    (B j).testBit t = true ↔ pt t ∈ points ∧ rowB j (pt t) := by
  by_cases h0 : j=0
  · simp only [B,h0,ite_true,bit_P,rowB,true_or,and_true]
  rw [B,ite_eq_right h0,Nat.testBit_and,Bool.and_eq_true,bit_P,Nat.testBit_shiftRight]
  apply and_congr_right
  intro h
  have h' := bound_t h
  rw [bit_Y (by omega),show 8408675-2*(3*(46-j)+t)=8408400-pt t+6*j by unfold pt; omega]
  simp only [rowB,h0,false_or]

lemma count_of {f : ℕ → Prop} [DecidablePred f] {x : ℕ}
    (hx : ∀ t, x.testBit t = true ↔ pt t ∈ points ∧ f (pt t)) :
    pc x = (points.filter f).card := by
  rw [pc_counts]
  apply card_bij (fun t _ => pt t)
  · intro t ht
    exact mem_filter.mpr ((hx t).mp (mem_filter.mp ht).2)
  · intro t _ u _ e
    unfold pt at e
    omega
  · intro p hp
    obtain ⟨g,h⟩ := mem_filter.mp hp
    have hP := mem_filter.mp g
    have h₁ := mem_Icc.mp hP.1
    have h₂ := hP.2.1.eq_two_or_odd
    have he : pt (p/2) = p := by unfold pt;omega
    refine ⟨p/2,mem_filter.mpr ⟨mem_range.mpr (by omega),(hx _).mpr ?_⟩,he⟩
    rw [he]
    exact ⟨g,h⟩
end Rev23
