import Conjectures.Goldbach.KcTargetThm119FewMultiples.Factors
import Conjectures.Goldbach.KcTargetThm113Powers.VaughanEndpoint

-- Adapted from GoldbachPreparation.VaughanEndpoint (adnxuic).
namespace GoldbachFewMultiples

open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeICombined GoldbachPreparation.TypeICenter GoldbachPreparation.TypeIBrun
open GoldbachPreparation.VaughanClosure GoldbachPreparation.VaughanEndpoint
open scoped Classical

noncomputable section

theorem tailTerm_eq_boxTerm {N a b u v m n : ℕ} (fam : Finset ℕ)
    (hmem : ∀ A : ℕ, A ∈ fam ↔ (1≤A ∧ A≤N) ∧ InA N 7 (markLam N) A)
    (hc : primeCenterF N fam (m*n) ≠ 0 → m.Coprime N ∧ n.Coprime N)
    (hm : m ∈ Ioc a b) (hn : n ∈ Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) fam m n : ℂ) =
    if N≤4*(m*n) ∧ 4*(m*n)≤3*N then boxTerm N a b u v (betaTail N) primeLog m n else 0 := by
  have mp : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
  have np : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  have cf := center_marks fam hmem (m*n)
  by_cases win : N≤4*(m*n) ∧ 4*(m*n)≤3*N
  · rw [ite_eq_left win] at cf ⊢
    unfold boxTerm
    rw [← cf]
    by_cases hF : primeCenterF N fam (m*n)=0
    · simp [tailTerm,hF]
    obtain ⟨cm, cn⟩ := hc hF
    have eq₁ : clipped N a b muC m = muC m*(roughInd ⌊sharpCut N⌋₊ m:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ m
      · have s : supported N a b m := ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2,cm,(rough_iff mp).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N a b m := fun h => r ((rough_iff mp).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    have eq₂ : clipped N u v (betaTail N) n = betaTail N n*(roughInd ⌊sharpCut N⌋₊ n:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ n
      · have s : supported N u v n := ⟨(Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2,cn,(rough_iff np).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N u v n := fun h => r ((rough_iff np).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    rw [eq₁,eq₂,tailTerm,rough_mul]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm,primeCenterF,win]

theorem remainder_small (hmo : sevenMoment) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a) →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ)) →
    |remaining N ⌊sharpCut N⌋₊ fam| ≤ ε*N := by
  obtain ⟨C,hC,global⟩ := TypeIIBoxes.center_sum_of_moment hmo
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp gr
  filter_upwards [global,GoldbachFewMultiples.F_small_masks 6300000000,pow.eventually_ge_atTop (C/ε),gr.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with N bound cop hheight hl hN
  intro fam hf hs
  have hg (n : ℕ) (hn : n≤N) : ‖betaTail N n‖ ≤ Real.log N := by
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp [betaTail,tail,Real.log_natCast_nonneg]
    · exact betaTail_bound hn hn'
  have h := bound (betaTail N) hg
  have re : (remaining N ⌊sharpCut N⌋₊ fam:ℂ) =
      ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        TypeIIBoxes.centerBoxTerm N (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
    unfold remaining
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    exact GoldbachFewMultiples.tailTerm_eq_boxTerm fam hf
      (fun hF => (cop fam hs (d*r) hF).2 d r rfl
        (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hr).1) hd hr
  rw [← re,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  let L := Real.log (N:ℝ)
  change 0<L at hl
  change C/ε ≤ L^(9/100:ℝ) at hheight
  have coef : C/L^(9/100:ℝ) ≤ ε :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).mpr (((div_le_iff₀ hε).mp hheight).trans_eq (mul_comm ..))
  change C*N*L^(-(9/100):ℝ) ≤ _
  rw [Real.rpow_neg hl.le]
  calc _ = (C/L^(9/100:ℝ))*N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg _)

end
end GoldbachFewMultiples
