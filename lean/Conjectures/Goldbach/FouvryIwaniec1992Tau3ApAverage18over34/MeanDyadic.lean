import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.DyadicRange

/-!
Pass from a bound on one dyadic shell to the full upper band.
Each nonempty shell (Q/2, Q] carries harmonic mass at least 1/2.
This also covers the last shell, which can straddle the lower cutoff.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean

private lemma harmonic_step {Q : ℕ} (hq : 1 ≤ Q) :
    (∑ q ∈ Icc 1 (Q / 2), (q : ℝ)⁻¹) + 1 / 2 ≤ ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := by
  have he : Icc 1 Q = Icc 1 (Q / 2) ∪ Ioc (Q / 2) Q := by
    ext q
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (Q / 2)) (Ioc (Q / 2) Q) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (not_lt_of_ge (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
  rw [he, sum_union hd]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _ ∈ Ioc (Q / 2) Q, (Q : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, ← div_eq_mul_inv,
        div_le_div_iff₀ (by norm_num) (by positivity)]
      exact_mod_cast (show 1 * Q ≤ (Q - Q / 2) * 2 by omega)
    _ ≤ _ := sum_le_sum fun q h => by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
      have : 0 < q := by omega
      exact inv_anti₀ (by positivity) (by exact_mod_cast h₂)

private lemma shell_sum (a : ℤ) (X Q : ℕ) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ q : ℕ, q ≤ Q → 1 ≤ q → (X : ℝ) ^ (51 / 100 : ℝ) ≤ q →
      (∑ j ∈ (Ioc (q / 2) q).filter (fun j => a.natAbs.Coprime j), f j) ≤ B) :
    (∑ q ∈ band a X Q, f q) ≤ 2 * B * ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hc : (Q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ)
    · have he : band a X Q = ∅ := by
        refine eq_empty_of_forall_notMem fun q h => ?_
        obtain ⟨hq,ht⟩ := mem_filter.mp h
        exact (not_lt_of_ge ((show (q : ℝ) ≤ Q by
          exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2).trans hc)) ht
      rw [he, sum_empty]
      positivity
    have hq : 0 < Q := by
      by_contra! hc'
      rw [show Q = 0 by omega, Nat.cast_zero] at hc
      exact hc (by positivity)
    have hrec := ih (Q / 2) (by omega)
      (fun j hj => hb j (hj.trans (Nat.div_le_self Q 2)))
    let T := (Ioc (Q / 2) Q).filter (fun j => a.natAbs.Coprime j)
    have hd : Disjoint (band a X (Q / 2)) T := by
      refine disjoint_left.mpr fun q h₁ h₂ => ?_
      have hq₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
      exact (not_lt_of_ge hq₁) (mem_Ioc.mp (mem_filter.mp h₂).1).1
    have hs : band a X Q ⊆ band a X (Q / 2) ∪ T := by
      intro q h
      obtain ⟨hm,ht⟩ := mem_filter.mp h
      obtain ⟨hi,hcop⟩ := mem_filter.mp hm
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hi
      rcases le_or_gt q (Q / 2) with h' | h'
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq₁,h'⟩, hcop⟩, ht⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h',hq₂⟩, hcop⟩)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hf q)).trans ?_
    rw [sum_union hd]
    refine (add_le_add hrec (hb Q le_rfl hq (le_of_not_ge hc))).trans ?_
    have ht := mul_le_mul_of_nonneg_left (harmonic_step hq) (by positivity : 0 ≤ 2 * B)
    linarith only [ht]

theorem band_of_shell {a : ℤ} {e : ℝ} (he : 0 < e)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ, 3 ≤ X → 1 ≤ Q →
      (X : ℝ) ^ (51 / 100 : ℝ) ≤ Q →
      (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - 1000 * e) →
      CoreBox X u U v V w W → U / 2 ≤ u →
      (∑ q ∈ (Ioc (Q / 2) Q).filter (fun q => a.natAbs.Coprime q),
        err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - e)) :
    DyadicHardRange a (1000 * e) (e / 2) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨2 * C * (1 + (e / 2)⁻¹), by positivity, ?_⟩
  intro X Q u U v V w W hX hQ hq hc hu
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0 : ℝ) < X := by positivity
  have hqX : (Q : ℝ) ≤ X := hq.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : 9 / 17 - 1000 * e ≤ 1)).trans_eq (Real.rpow_one _))
  have hh : (∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹) ≤ (1 + (e / 2)⁻¹) * (X : ℝ) ^ (e / 2) := by
    have ht := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at ht
    push_cast at ht
    refine ht.trans ?_
    refine (add_le_add (Real.one_le_rpow hx (by positivity : 0 ≤ e / 2))
      ((Real.log_le_log (by positivity) hqX).trans
        (Real.log_le_rpow_div hx0.le (by positivity : 0 < e / 2)))).trans_eq ?_
    ring
  refine (shell_sum a X Q (fun q => err a q u U v V w W) (fun _ => abs_nonneg _)
    (B := C * (X : ℝ) ^ (1 - e)) (by positivity) (fun q h₁ h₂ h₃ =>
      hb X q u U v V w W hX h₂ h₃ ((Nat.cast_le.mpr h₁).trans hq) hc hu)).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [show 1 - e / 2 = (1 - e) + e / 2 by ring, Real.rpow_add hx0]
  ring

end Dwork.Tau.Mean
