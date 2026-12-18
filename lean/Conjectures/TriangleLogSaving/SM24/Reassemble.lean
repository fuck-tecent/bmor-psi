import Conjectures.TriangleLogSaving.SM24.Grid

noncomputable section
namespace Mesh24
open Finset

private lemma sum_finite_sections {m : ℕ} {A : ℂ → ℂ} {B : ℕ → ℂ → ℂ}
    (hfin : ∀ i ∈ range m, (Function.support (B i)).Finite)
    (hs : ∀ z, A z = ∑ i ∈ range m, B i z) :
    ∑ᶠ z : ℂ, A z = ∑ i ∈ range m, ∑ᶠ z : ℂ, B i z := by
  classical
  have hb := (finite_toSet (range m)).biUnion hfin
  let T := hb.toFinset
  have hT : ∀ i ∈ range m, Function.support (B i) ⊆ (T : Set ℂ) := by
    intro i hi z hz
    exact hb.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,
      Set.mem_iUnion.mpr ⟨hi,hz⟩⟩)
  have hA : Function.support A ⊆ (T : Set ℂ) := by
    intro z hz
    by_contra hh
    apply hz
    rw [hs]
    refine sum_eq_zero fun i hi => ?_
    exact not_ne_iff.mp (fun hn => hh (hT i hi hn))
  rw [finsum_eq_sum_of_support_subset _ hA]
  simp_rw [hs]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => (finsum_eq_sum_of_support_subset _ (hT i hi)).symm

lemma reassemble {s r t l q a c L : ℝ} {m : ℕ} {F Z : ℂ → ℂ}
    (hq : 3000000000 ≤ q) (hm : 0 < m) (hr : 0 < r) (hr' : r ≤ 1/10000)
    (hL : q^16 ≤ L) (hL' : L ≤ 3*q^16) (ht : t+a+2 ≤ c) (hl : c+a+2 ≤ t+l)
    (_hs : c-(a+1/q^4) ≤ s) (hs' : s ≤ c-a)
    (he : c+a ≤ edge s r m) (_he' : edge s r m ≤ c+(a+1/q^4))
    (hc : ∀ i ≤ m, Clear q Z (edge s r i))
    (hw : WeightBound q a c L)
    (hf : ∀ z : ℂ, |z.re-c| ≤ a+1/2 → |z.im| ≤ 1/10000 →
      F z = 0 → |z.im| < 1/q^22 ∧ ¬ Away q Z z.re)
    (hfin : ∀ i ∈ range m,
      {z : ℂ | ‖z-(mid s r i:ℂ)‖ < r ∧ analyticOrderNatAt F z ≠ 0}.Finite) :
    W t l a c L F = ∑ i ∈ range m, diskSum F (w a c L) (mid s r i) r := by
  classical
  unfold W diskSum
  refine sum_finite_sections ?_ ?_
  · intro i hi
    apply (hfin i hi).subset
    intro z hz
    simp only [Function.mem_support] at hz
    split_ifs at hz with h
    · exact ⟨h, fun e => hz (by simp [e])⟩
    · exact (hz rfl).elim
  intro z
  have hq' : 1 < q := by linarith
  have hq₀ : 0 < q := by linarith
  have hL₀ : 10000 ≤ L := by
    have h : (2:ℝ)^16 ≤ q^16 := by gcongr; linarith
    norm_num at h
    linarith
  have hLpos : 0 < L := by linarith
  have hthin : 1/q^22 ≤ 1/L := by
    apply div_le_div_of_nonneg_left (by norm_num) hLpos
    apply hL'.trans
    rw [show 22=6+16 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((show (3:ℝ) ≤ 2^6 by norm_num).trans
      (by gcongr; linarith)) (by positivity)
  have hb : 1/q^4 ≤ 1/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((show (2:ℝ) ≤ 2^4 by norm_num).trans (by gcongr; linarith))
  by_cases hz : (analyticOrderNatAt F z : ℂ) * w a c L z = 0
  · simp [hz]
  have hzF : F z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun e => hz (by simp [e]))
  have hzc : |z.re-c| ≤ a := by
    by_contra! hu
    exact hz (by rw [(hw z).2 hu,mul_zero])
  have hzc' := abs_le.mp hzc
  have hzf := hf z (by linarith)
  by_cases hy : |z.im| ≤ 1/10000
  · obtain ⟨h1,h2⟩ := hzf hy hzF
    obtain ⟨i,hi,h⟩ := to_disk hq' hm hc (z:=z) (by linarith) (by linarith) h1.le h2
    rw [sum_eq_single_of_mem i hi]
    · rw [ite_eq_left (show t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L from
        ⟨by linarith,by linarith,h1.le.trans hthin⟩), ite_eq_left h]
    · intro j _ hne
      exact ite_eq_right (fun hj => hne (disjoint_index hr hj h))
  · rw [ite_eq_right (show ¬(t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L) from
      fun e => hy (e.2.2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL₀)))]
    symm
    apply sum_eq_zero
    intro i _
    exact ite_eq_right fun h => hy ((disk_coords h.le).2.2.trans hr')

end Mesh24
