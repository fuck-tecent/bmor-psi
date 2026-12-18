import Mathlib
import Conjectures.BenGreen.U4Quadratic.Entropy
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.DilationPFR

namespace Conjectures.BenGreen.U4Transfer.DilationPFRBridge

open SubspaceSelect U4TransferDilationPFR
open scoped Classical

variable {G : Type} [Fintype G]

private def law (X : PFRLogM.Dist G) : U4TransferDilationPFR.Dist G :=
  ⟨X.p, X.nonneg, X.sum_eq_one⟩

private lemma entropy (p : ℕ) (X : PFRLogM.Dist G) :
    Hp p X = (law X).H / Real.log p := by
  rw [Hp, PFRLogM.H_eq_sum_negMulLog, Real.logb,
    div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rfl

variable [AddCommGroup G]

private lemma distance (p : ℕ) (X Y : PFRLogM.Dist G) :
    ruzsaDistP p X Y = (law X).d (law Y) / Real.log p := by
  have hd : law ((X.prod Y).map (fun z => z.1 - z.2)) = (law X).diff (law Y) := by
    apply U4TransferDilationPFR.Dist.ext
    intro x
    simp only [law, PFRLogM.Dist.map_p, Finset.sum_filter,
      U4TransferDilationPFR.Dist.diff, U4TransferDilationPFR.Dist.push_val]
    rfl
  rw [ruzsaDistP, entropy, entropy, entropy, hd, U4TransferDilationPFR.Dist.d]
  ring

private lemma uniform {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    (W : Submodule (ZMod p) G) :
    law (uniformSubspace W) = U4TransferDilationPFR.Dist.box W := by
  apply U4TransferDilationPFR.Dist.ext
  intro x
  have hc : (Finset.univ.filter (fun y : G => y ∈ W)).card = Fintype.card W := by
    rw [Fintype.card_subtype]
  simp only [law, uniformSubspace, PFRLogM.Dist.uniform_p, Finset.mem_filter,
    Finset.mem_univ, true_and, hc, one_div, U4TransferDilationPFR.Dist.box,
    U4TransferDilationPFR.Dist.push_val]
  split
  next hx =>
    rw [Finset.sum_eq_single (⟨x, hx⟩ : W)]
    · simp [U4TransferDilationPFR.Dist.uniform]
    · exact fun _ _ hy => ite_eq_right (fun e => hy (Subtype.ext e))
    · simp
  next hx =>
    symm
    apply Finset.sum_eq_zero
    intro y _
    exact ite_eq_right (fun e : (y : G) = x => hx (e ▸ y.property))

theorem dilation_pfr_hyp (p : ℕ) [Fact p.Prime] : SubspaceSelect.DilationPFRHyp p := by
  intro G _ _ _ X hi
  have inv : U4TransferDilationPFR.Dist.Invar p (law X) := by
    intro a ha x
    have h := X.map_p_injective (f := fun y => a • y) (smul_right_injective G ha) x
    rw [hi a ha] at h
    exact h
  obtain ⟨W, hW⟩ := U4TransferDilationPFR.invariant_bound p (law X) inv
  refine ⟨W, ?_⟩
  rw [distance, distance, uniform, ← mul_div_assoc]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact div_le_div_of_nonneg_right hW (Real.log_pos hp).le

end Conjectures.BenGreen.U4Transfer.DilationPFRBridge
