import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Allowed

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Pairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}


def lead (L : ℝ) := choiceSet L 1 (Ico 100 346)
def follow (L : ℝ) (p : Idl) := choiceSet L (cl p)⁻¹ (Ico (bucket L p+1) (692-bucket L p))
def ordered (L : ℝ) := (lead L).sigma (follow L)

theorem ordered_props {p q : Idl} (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L) :
    p ∈ stock L ∧ q ∈ stock L ∧ bucket L p < bucket L q ∧
      bucket L p + bucket L q ≤ 691 ∧ cl p ≠ 1 ∧ cl q ≠ 1 ∧ cl (p*q) ≠ 1 := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp hp
  obtain ⟨hp,_,_,h₁⟩ := mem_choice.mp hp
  obtain ⟨hq,hj,h₂,h₃⟩ := mem_choice.mp hq
  rw [mem_Ico] at hj
  change bucket L p+1 ≤ bucket L q ∧ bucket L q < 692-bucket L p at hj
  refine ⟨hp,hq,hj.1,by omega,h₁,h₃,?_⟩
  rw [cl_mul (mem_band.mp hp).1.ne_zero (mem_band.mp hq).1.ne_zero]
  exact fun e => h₂ (eq_inv_of_mul_eq_one_right e)

theorem pair_inj : Set.InjOn (fun t : Σ _ : Idl, Idl => t.1*t.2) (ordered L) := by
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
    (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L) :
    p*q ∈ core L true ∧ ¬Prime (p*q) ∧ p*q ≠ 1 := by
  obtain ⟨hp,hq,hi,hj,h₁,h₂,h₃⟩ := ordered_props hp
  have hn : p ≠ q := fun e => hi.ne (by rw [e])
  have hv := (mem_band.mp hp).1
  have hw := (mem_band.mp hq).1
  have hu : ell (p*q) ≤ 693/100*L := by
    have he : (bucket L p:ℝ) + bucket L q ≤ 691 := by exact_mod_cast hj
    rw [ell_mul hv.ne_zero hw.ne_zero]
    linarith [shelf_cost hl hp,shelf_cost hl hq,mul_le_mul_of_nonneg_right he hl.le]
  refine ⟨mem_filter.mpr ⟨?_,Or.inr (Or.inr ⟨rfl,p,q,hv,hw,rfl,h₁,h₂,h₃⟩),hu⟩,
    fun e => ?_,fun e => hv.not_isUnit (isUnit_iff_dvd_one.mpr ⟨q,e.symm⟩)⟩
  · have he : md {p,q} = p*q := by rw [md,prod_insert (by simpa),prod_singleton]
    rw [← he]
    exact into_lot hl (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [he];linarith)
  exact (e.irreducible.isUnit_or_isUnit rfl).elim hv.not_isUnit hw.not_isUnit

def laterMass (i : ℕ) := ∑ j ∈ Ico (i+1) (692-i), share j

theorem Sound.ordered_mass (h : Sound L) :
    3/8 * (119/100) ≤ ∑ u ∈ ordered L, invN (u.1*u.2) := by
  have he := h.choice (N:=Ico 100 346)
    (fun i hi => by simp only [mem_Ico,mem_Icc] at hi ⊢;omega)
    clear_one laterMass (fun _ _ => sum_nonneg fun _ _ => (share_pos _).le)
  have hs : 3/4*(119/100) ≤ ∑ p ∈ lead L, invN p * laterMass (bucket L p) :=
    le_trans (mul_le_mul_of_nonneg_left second_sum (by norm_num)) he
  rw [ordered,sum_sigma]
  apply le_trans (b:=(1/2)*∑ p ∈ lead L, invN p * laterMass (bucket L p)) (by linarith)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hn : Ico (bucket L p+1) (692-bucket L p) ⊆ Icc (100:ℕ) 694 := by
    have hi := (mem_choice.mp hp).2.1
    intro i hi'
    simp only [mem_Ico,mem_Icc] at hi hi' ⊢
    omega
  simp only [invN_mul,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.choices hn (clear_mass _)) (invN_nonneg _)

theorem Sound.pairs (h : Sound L) :
    3/8 * (119/100) ≤ ∑ J ∈ (core L true).erase 1 with ¬Prime J, invN J := by
  apply h.ordered_mass.trans
  apply sum_le_sum_of_injOn (fun t : Σ _ : Idl, Idl => t.1*t.2) pair_inj
  · intro p hp
    obtain ⟨⟨q,r⟩,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := pair_core h.pos hq
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h₃,h₁⟩,h₂⟩
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => invN_nonneg _


theorem Sound.core_cost (h : Sound L) (u : Bool) :
    (if u then 2894/1000 else 1965/1000) ≤ ∑ J ∈ core L u, invN J := by
  have hn : 1 ∈ core L u := mem_filter.mpr ⟨one_lot L,Or.inl rfl,by
    rw [ell_one];linarith [h.pos]⟩
  have he : ((core L u).erase 1).filter Prime = (core L u).filter Prime := by
    ext I
    simp only [mem_filter,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne_one,a.1⟩,a.2⟩⟩
  rw [← add_sum_erase _ _ hn,invN_one,
    ← sum_filter_add_sum_filter_not ((core L u).erase 1) Prime,he]
  have hs := h.singles u
  cases u with
  | false =>
    have hg : 0 ≤ ∑ J ∈ (core L false).erase 1 with ¬Prime J, invN J :=
      sum_nonneg fun _ _ => invN_nonneg _
    norm_num at hs ⊢
    linarith
  | true =>
    norm_num at hs ⊢
    linarith [h.pairs]

theorem Sound.enough (h : Sound L) (u : Bool) :
    (1-allowance u+3/1000) * (∑ J ∈ lot L, invN J) ≤
      999/1000 * (∑ J ∈ core L u, invN J) := by
  have hg := h.core_cost u
  cases u <;> norm_num [allowance] at hg ⊢ <;> linarith [h.full]

end Sums
end Irred21
