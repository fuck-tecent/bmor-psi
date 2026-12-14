import Conjectures.Goldbach.PcSingleStepSpectralGap.Weights

open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

def idx (z : Pt) := min z.1 z.2 / s.d
def base (z : Pt) : Pt := (z.1 - s.d * s.idx z, z.2 - s.d * s.idx z)
def pt (z : Pt) (i : ℕ) : Pt := ((s.base z).1 + s.d*i, (s.base z).2 + s.d*i)
def len (z : Pt) := (s.m 0 - 1 - max (s.base z).1 (s.base z).2) / s.d + 1
def chain (z : Pt) : Finset Pt := (s.sqr 0).filter fun u =>
  (u.1:ℤ) - u.2 = (z.1:ℤ) - z.2 ∧ Nat.mod u.1 s.d = Nat.mod z.1 s.d

lemma idx_pt (z : Pt) (i : ℕ) : s.idx (s.pt z i) = i := by
  unfold pt base idx
  rcases s.hd with h|h <;> simp only [h,one_mul,Nat.div_one] <;> omega

lemma pt_idx (z : Pt) : s.pt z (s.idx z) = z := by
  unfold pt base idx
  apply Prod.ext <;> rcases s.hd with h|h <;> simp only [h,one_mul,Nat.div_one] <;> omega

lemma mem_chain (z u : Pt) : u ∈ s.chain z ↔ u ∈ s.sqr 0 ∧ s.base u = s.base z := by
  simp only [chain,mem_filter,base,idx,Prod.mk.injEq,
    show Nat.mod = (fun a b : ℕ => a % b) from rfl]
  apply and_congr_right
  intro _
  have hu := Nat.mod_add_div u.1 s.d
  have hz := Nat.mod_add_div z.1 s.d
  have hu' := Nat.mod_add_div u.2 s.d
  have hz' := Nat.mod_add_div z.2 s.d
  rcases s.hd with h|h <;> simp only [h,Nat.div_one,one_mul,Nat.mod_one] at * <;>
    rcases le_total u.1 u.2 with a|a <;> rcases le_total z.1 z.2 with b|b <;>
    simp only [min_eq_left a,min_eq_right a,min_eq_left b,min_eq_right b] <;> constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> omega

lemma base_pt (z : Pt) (i : ℕ) : s.base (s.pt z i) = s.base z := by
  rw [base,s.idx_pt]
  simp [pt]

lemma len_le {z : Pt} (hz : z ∈ s.sqr 0) : s.len z ≤ s.b := by
  have h := (s.mem_sqr z 0).mp hz
  have := s.m_le 0
  unfold ok at h
  unfold len
  exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (by omega)

lemma pt_ok {z : Pt} (hz : z ∈ s.sqr 0) {r : ℕ} (hr : r ≤ s.K) (i : ℕ) :
    s.ok r (s.pt z i) ↔ i+r < s.len z := by
  have h := (s.mem_sqr z 0).mp hz
  have hb : max (s.base z).1 (s.base z).2 < s.m 0 := by
    unfold ok at h
    unfold base
    simp only
    omega
  have he := s.rel hr
  unfold ok pt len
  rcases s.hd with hd|hd <;> simp only [hd,one_mul,Nat.div_one] at he ⊢ <;> omega

lemma chain_sum {z : Pt} (hz : z ∈ s.sqr 0) (f : Pt → ℝ) :
    ∑ u ∈ s.chain z, f u = ∑ i ∈ range (s.len z), f (s.pt z i) := by
  symm
  apply sum_bij' (fun i _ => s.pt z i) (fun u _ => s.idx u)
  · intro i hi
    rw [s.mem_chain,s.mem_sqr,s.pt_ok hz (Nat.zero_le _)]
    exact ⟨mem_range.mp hi,s.base_pt z i⟩
  · intro u hu
    obtain ⟨h,he⟩ := (s.mem_chain z u).mp hu
    have eq : s.pt z (s.idx u) = u := by
      unfold pt
      rw [← he]
      exact s.pt_idx u
    rw [mem_range,← Nat.add_zero (s.idx u),← s.pt_ok hz (Nat.zero_le _),eq]
    exact (s.mem_sqr _ _).mp h
  · exact fun i _ => s.idx_pt z i
  · intro u hu
    have he := ((s.mem_chain z u).mp hu).2
    unfold pt
    rw [← he]
    exact s.pt_idx u
  · exact fun _ _ => rfl

lemma chain_card {z : Pt} (hz : z ∈ s.sqr 0) : (s.chain z).card = s.len z := by
  have h := s.chain_sum hz (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at h
  exact_mod_cast h

lemma flip_index (z : Pt) {r : ℕ} (hr : r ≤ s.K) (i : ℕ) :
    s.flip r (s.pt z i) = s.flip 0 (s.pt z (i+r)) := by
  have he := s.rel hr
  apply Prod.ext <;> simp only [flip,pt,Nat.mul_add] <;> omega

end Params
end CarryGap
