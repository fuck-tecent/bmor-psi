import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPrimeBounds
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpWeights

/-! Weight estimates for one prime of the amplifier and one fixed field frequency. -/
noncomputable section
namespace Dwork.FKM
open Finset

variable {p : ℕ} {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {s : ℤ} {c : AmpPrime}

private lemma ampW_repeat (h : AmpRange p Cs Ls C L M T D)
    {u : ℝ} (hu : 0 ≤ u) {f : ℕ × ℤ × ℤ → ℝ}
    (hf : ∀ l ∈ Ls, ∀ k ∈ bandNZ T, (∑ j ∈ jset c.val D, f (l,k,j)) ≤
      80 * u * (1 + Real.log D)) :
    (∑ i ∈ Ls ×ˢ (bandNZ T ×ˢ jset c.val D), f i) ≤
      2000 * L*T * u * (1+Real.log D) := by
  have hL := h.hL
  have hT := h.hT
  have hlog := Real.log_nonneg (by exact_mod_cast h.hDp : (1:ℝ) ≤ D)
  have hb : ((bandNZ T).card:ℝ) ≤ 6*T :=
    le_trans (by exact_mod_cast card_le_card (erase_subset (0:ℤ) (band T)))
      (band_card_le (by linarith))
  rw [sum_product]
  calc
    _ ≤ ∑ _l ∈ Ls, ∑ _k ∈ bandNZ T, 80 * u * (1 + Real.log D) := by
      refine sum_le_sum fun l hl => ?_
      rw [sum_product]
      exact sum_le_sum (hf l hl)
    _ ≤ 3*L * (6*T * (80 * u * (1 + Real.log D))) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      · exact h.hLp
    _ ≤ _ := by
      have hn : 0 ≤ L*T*u*(1 + Real.log D) := by positivity
      linarith

variable [Fact p.Prime]

theorem ampW_all (h : AmpRange p Cs Ls C L M T D) (hc : c ∈ Cs) :
    (∑ i ∈ Ls ×ˢ (bandNZ T ×ˢ jset c.val D), ampW p M ⟨c,i⟩) ≤
      2000 * L*T * (p:ℝ)*C * (1+Real.log D) := by
  let : Fact c.val.Prime := ⟨c.property⟩
  have hC := h.hC
  rw [mul_assoc (2000 * L*T) (p:ℝ) C]
  refine ampW_repeat (c := c) (u := (p:ℝ)*C) (f := fun i => ampW p M ⟨c,i⟩) h
    (by positivity) ?_
  intro l _ k _
  simp only [ampW]
  rw [← mul_assoc (80:ℝ) (p:ℝ) C]
  exact weights_all (p := p) (c := c.val) (M := M) (D := D) (C := C) (S := jset c.val D)
    h.hM (h.hc c hc).2 (h.hD c hc).1 (fun _ hj => mem_filter.mp hj)

theorem ampW_class (h : AmpRange p Cs Ls C L M T D) (hs : |s| = 1)
    (hc : c ∈ Cs) (x : ZMod c.val) :
    (∑ i ∈ Ls ×ˢ (bandNZ T ×ˢ jset c.val D) with ampX p s ⟨c,i⟩ = x, ampW p M ⟨c,i⟩) ≤
      2000 * L*T * (M + p) * (1+Real.log D) := by
  let : Fact c.val.Prime := ⟨c.property⟩
  have hM := h.hM
  rw [sum_filter]
  refine ampW_repeat (c := c) (u := M+p)
    (f := fun i => if ampX p s ⟨c,i⟩ = x then ampW p M ⟨c,i⟩ else 0) h
    (by positivity) ?_
  intro l hl k _
  rw [← sum_filter]
  simp only [ampW]
  refine weights_class (p := p) (c := c.val) (l := l) (D := D) (M := M)
    (S := (jset c.val D).filter fun j => ampX p s ⟨c,l,k,j⟩ = x)
    hM (h.hD c hc).1 (h.p_ne_c hc) (h.l_ne_c hl hc)
    (fun _ hj => mem_filter.mp (mem_filter.mp hj).1) (x := x / (s:ZMod c.val)) ?_
  intro j hj
  rw [eq_div_iff (amp_sign_ne _ hs), mul_comm]
  exact (mem_filter.mp hj).2

end Dwork.FKM
