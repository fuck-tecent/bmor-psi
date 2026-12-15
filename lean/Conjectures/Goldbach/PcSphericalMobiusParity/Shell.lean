import Conjectures.Goldbach.PcSphericalMobiusParity.Binomial
import Conjectures.Goldbach.PcSphericalMobiusParity.Config

open Finset CarryGap
noncomputable section
namespace SpherePC

variable {h : ℕ}

def flips (J : Finset (Fin h)) (o r : Fin h → ℕ) := J.filter fun i => r i ≠ o i

def shell (K : ℕ) (J : Finset (Fin h)) (o : Fin h → ℕ) (t : ℕ) :=
  (grid (fun _ : Fin h => range (K+1))).filter fun r =>
    (∀ i ∉ J, r i = o i) ∧ (flips J o r).card = t

theorem shell_le {K J o t} {r : Fin h → ℕ} (hr : r ∈ shell K J o t) (i) : r i ≤ K :=
  Nat.le_of_lt_succ (mem_range.mp (mem.mp (mem_filter.mp hr).1 i))

namespace Cfg
variable (a : Cfg h)

theorem shell_fiber {s} {U} (hu : U ∈ a.J.powersetCard s) :
    (shell a.K a.J a.o s).filter (fun r => flips a.J a.o r = U) =
      grid (fun i => if i ∈ U then (range (a.K+1)).erase (a.o i) else {a.o i}) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
  ext r
  rw [mem_filter,mem]
  constructor
  · rintro ⟨hr,hf⟩ i
    split
    · next hi =>
      rw [← hf] at hi
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2,mem.mp (mem_filter.mp hr).1 i⟩
    · next hi =>
      refine mem_singleton.mpr ?_
      by_cases h : i ∈ a.J
      · exact by_contra fun hn => hi (hf ▸ (show i ∈ flips a.J a.o r from mem_filter.mpr ⟨h,hn⟩))
      · exact (mem_filter.mp hr).2.1 i h
  · intro h
    have h1 (i) (hi : i ∈ U) : r i ≠ a.o i ∧ r i ∈ range (a.K+1) := by
      simpa [hi] using h i
    have h2 (i) (hi : i ∉ U) : r i = a.o i := by simpa [hi] using h i
    have hf : flips a.J a.o r = U := by
      ext i
      rw [flips,mem_filter]
      exact ⟨fun hx => by_contra fun hn => hx.2 (h2 i hn),fun hi => ⟨hs hi,(h1 i hi).1⟩⟩
    refine ⟨mem_filter.mpr ⟨mem.mpr ?_,fun i hi => h2 i (fun h => hi (hs h)),hf ▸ he⟩,hf⟩
    intro i
    by_cases hi : i ∈ U
    · exact (h1 i hi).2
    · rw [h2 i hi]; exact mem_range.mpr (Nat.lt_succ_of_le (a.bound i))

theorem shell_card (s) :
    (shell a.K a.J a.o s).card = a.J.card.choose s * a.K^s := by
  have hf : ∀ r ∈ shell a.K a.J a.o s, flips a.J a.o r ∈ a.J.powersetCard s :=
    fun _ hr => mem_powersetCard.mpr ⟨filter_subset ..,(mem_filter.mp hr).2.2⟩
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ = ∑ _U ∈ a.J.powersetCard s, a.K^s := by
      refine sum_congr rfl ?_
      intro U hu
      rw [a.shell_fiber hu,grid,Fintype.card_piFinset]
      have he (i) : (if i ∈ U then (range (a.K+1)).erase (a.o i) else {a.o i}).card =
          if i ∈ U then a.K else 1 := by
        split
        · rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le (a.bound i))),card_range]
          omega
        · exact card_singleton _
      simp_rw [he]
      rw [prod_ite_mem_eq,prod_const,(mem_powersetCard.mp hu).2]
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard]

def atom (s : ℕ) := (a.p/a.K)^s * (1-a.p)^(a.J.card-s)

theorem weight_shell {s r} (hr : r ∈ shell a.K a.J a.o s) :
    wt a.mdl.prob r = a.atom s := by
  have hf := (mem_filter.mp hr).2.1
  have hs := (mem_filter.mp hr).2.2
  have he (i) : a.mdl.prob i (r i) =
      if i ∈ a.J then (if r i ≠ a.o i then a.p/a.K else 1-a.p) else 1 := by
    by_cases hi : i ∈ a.J
    · by_cases e : r i = a.o i <;> simp [Model.prob,mdl,hi,Params.prob,e]
    · simp [Model.prob,mdl,hi,hf i hi]
  have hc := card_filter_add_card_filter_not (s := a.J) (fun i => r i ≠ a.o i)
  unfold flips at hs
  unfold wt
  simp_rw [he]
  rw [prod_ite_mem_eq,prod_ite,prod_const,prod_const,hs,atom,
    show (a.J.filter (fun i => ¬r i ≠ a.o i)).card = a.J.card-s by omega]

theorem mass_shell (s) :
    (shell a.K a.J a.o s).card * a.atom s = bin a.J.card a.p s := by
  have hk : (a.K:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hk).ne'
  rw [a.shell_card,Nat.cast_mul,Nat.cast_pow,atom,bin,div_pow]
  field_simp

theorem condition {s} (hs : s ≤ a.J.card) (he : (a.J.card:ℝ)*a.p = s)
    (f : (Fin h → ℕ) → ℝ) (hn : ∀ r ∈ grid a.mdl.plans, 0 ≤ f r) :
    mean (shell a.K a.J a.o s) f ≤ (2*(s:ℝ)+1)*av a.mdl.plans a.mdl.prob f := by
  let S := shell a.K a.J a.o s
  have sub : S ⊆ grid a.mdl.plans := filter_subset ..
  have hc : 0 < (S.card:ℝ) := by
    rw [Nat.cast_pos,shell_card]
    exact Nat.mul_pos (Nat.choose_pos hs) (pow_pos a.hk _)
  have hp := mode a.hp (by linarith [a.hq]) he hs
  rw [← a.mass_shell] at hp
  have hle : a.atom s * ∑ r ∈ S, f r ≤ av a.mdl.plans a.mdl.prob f := by
    rw [mul_sum]
    exact (sum_congr rfl (fun r hr => congrArg (· * f r) (a.weight_shell hr).symm)).le.trans
      (sum_le_sum_of_subset_of_nonneg sub fun r hr _ =>
        mul_nonneg (a.mdl.probW_nn r hr) (hn r hr))
  calc
    _ = (S.card:ℝ)⁻¹ * ∑ r ∈ S, f r := rfl
    _ ≤ ((2*(s:ℝ)+1)*a.atom s) * ∑ r ∈ S, f r := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun r hr => hn r (sub hr))
      rw [inv_le_iff_one_le_mul₀ hc]
      exact hp.trans_eq (by unfold S; ring)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)

end Cfg
end SpherePC
