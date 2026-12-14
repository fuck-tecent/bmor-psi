import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Partners

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Pairs.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ} {u : Cl}


def lead (L : ℝ) (u : Cl) := choiceSet L (clear u) (Ico 100 346)
def follow (L : ℝ) (u : Cl) (p : Idl) := choiceSet L (mates u (cl p)) (Ico (bucket L p+1) (692-bucket L p))
def ordered (L : ℝ) (u : Cl) := (lead L u).sigma (follow L u)

theorem ordered_props {p q : Idl} (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L u) :
    p ∈ stock L ∧ q ∈ stock L ∧ bucket L p < bucket L q ∧
      bucket L p + bucket L q ≤ 691 ∧ cl p ∈ clear u ∧ cl q ∈ clear u ∧ cl (p*q) ∈ clear u := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp hp
  obtain ⟨hp,_,h₁⟩ := mem_choice.mp hp
  obtain ⟨hq,hj,hm⟩ := mem_choice.mp hq
  obtain ⟨h₃,h₂⟩ := mem_mates hm
  rw [mem_Ico] at hj
  change bucket L p+1 ≤ bucket L q ∧ bucket L q < 692-bucket L p at hj
  refine ⟨hp,hq,hj.1,by omega,h₁,h₃,?_⟩
  rw [cl_mul (mem_band.mp hp).1.ne_zero (mem_band.mp hq).1.ne_zero]
  exact h₂

theorem pair_inj : Set.InjOn (fun t : Σ _ : Idl, Idl => t.1*t.2) (ordered L u) := by
  rintro ⟨p,q⟩ hp ⟨r,w⟩ hr (he : p*q = r*w)
  obtain ⟨hp,_,hi,_⟩ := ordered_props hp
  obtain ⟨hr,hw,hj,_⟩ := ordered_props hr
  have h := (mem_band.mp hp).1
  have hd : p ∣ r*w := he ▸ (dvd_mul_right p q)
  rcases h.dvd_or_dvd hd with hd|hd
  · have hpr := associated_iff_eq.mp ((h.dvd_prime_iff_associated (mem_band.mp hr).1).mp hd)
    subst r
    rw [mul_left_cancel₀ h.ne_zero he]
  have hpw := associated_iff_eq.mp ((h.dvd_prime_iff_associated (mem_band.mp hw).1).mp hd)
  subst w
  rw [mul_comm r] at he
  have he' := mul_left_cancel₀ h.ne_zero he
  subst r
  exact False.elim (hi.not_ge hj.le)

theorem pair_core (hl : 0 < L) {p q : Idl}
    (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L u) :
    p*q ∈ core L u ∧ ¬Prime (p*q) ∧ p*q ≠ 1 := by
  obtain ⟨hp,hq,hi,hj,h₁,h₂,h₃⟩ := ordered_props hp
  have hn : p ≠ q := fun e => hi.ne (by rw [e])
  have hv := (mem_band.mp hp).1
  have hw := (mem_band.mp hq).1
  have hu : ell (p*q) ≤ 693/100*L := by
    have he : (bucket L p:ℝ) + bucket L q ≤ 691 := by exact_mod_cast hj
    rw [ell_mul hv.ne_zero hw.ne_zero]
    linarith [shelf_cost hl hp,shelf_cost hl hq,mul_le_mul_of_nonneg_right he hl.le]
  refine ⟨mem_filter.mpr ⟨?_,Or.inr (Or.inr ⟨p,q,hv,hw,rfl,h₁,h₂,h₃⟩),hu⟩,
    fun e => ?_,fun e => hv.not_isUnit (isUnit_iff_dvd_one.mpr ⟨q,e.symm⟩)⟩
  · have he : md {p,q} = p*q := by rw [md,prod_insert (by simpa),prod_singleton]
    rw [← he]
    exact into_lot hl (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [he];linarith)
  exact (e.irreducible.isUnit_or_isUnit rfl).elim hv.not_isUnit hw.not_isUnit

def laterMass (i : ℕ) := ∑ j ∈ Ico (i+1) (692-i), share j

theorem Sound.ordered_mass (h : Sound L) (u : Cl) :
    4/25 * (119/100) ≤ ∑ t ∈ ordered L u, invN (t.1*t.2) := by
  have he := h.weighted (U:=clear u) (N:=Ico 100 346)
    (fun i hi => by simp only [mem_Ico,mem_Icc] at hi ⊢;omega)
    laterMass (fun _ _ => sum_nonneg fun _ _ => (share_pos _).le)
    (credit u) (fun A => (by norm_num : (0:ℝ) ≤ 1/5).trans (baseline u A))
  have hh := (mul_le_mul (pair_density u) second_sum (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 4/25).trans (pair_density u))).trans he
  rw [ordered,sum_sigma]
  apply hh.trans
  refine sum_le_sum fun p hp => ?_
  have hn : Ico (bucket L p+1) (692-bucket L p) ⊆ Icc (100:ℕ) 694 := by
    have hi := (mem_choice.mp hp).2.1
    intro i hi'
    simp only [mem_Ico,mem_Icc] at hi hi' ⊢
    omega
  simp only [invN_mul,← mul_sum]
  rw [mul_assoc,mul_comm (laterMass _)]
  exact mul_le_mul_of_nonneg_left (h.choices hn (U:=mates u (cl p)) le_rfl) (invN_nonneg _)

theorem Sound.pairs (h : Sound L) (u : Cl) :
    4/25 * (119/100) ≤ ∑ J ∈ (core L u).erase 1 with ¬Prime J, invN J := by
  apply (h.ordered_mass u).trans
  apply sum_le_sum_of_injOn (fun t : Σ _ : Idl, Idl => t.1*t.2) pair_inj
  · intro p hp
    obtain ⟨⟨q,r⟩,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := pair_core h.pos hq
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h₃,h₁⟩,h₂⟩
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => invN_nonneg _


theorem Sound.core_cost (h : Sound L) (u : Cl) :
    23493/10000 ≤ ∑ J ∈ core L u, invN J := by
  have hn : 1 ∈ core L u := mem_filter.mpr ⟨one_lot L,Or.inl rfl,by
    rw [ell_one];linarith [h.pos]⟩
  have he : ((core L u).erase 1).filter Prime = (core L u).filter Prime := by
    ext I
    simp only [mem_filter,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne_one,a.1⟩,a.2⟩⟩
  rw [← add_sum_erase _ _ hn,invN_one,
    ← sum_filter_add_sum_filter_not ((core L u).erase 1) Prime,he]
  have hs := h.singles u
  linarith [h.pairs u]

theorem Sound.enough (h : Sound L) (u : Cl) :
    (1-allowance u+3/1000) * (∑ J ∈ lot L, invN J) ≤
      999/1000 * (∑ J ∈ core L u, invN J) := by
  have hg := h.core_cost u
  norm_num [allowance] at hg ⊢ <;> linarith [h.full]

end Sums
end Disc47
