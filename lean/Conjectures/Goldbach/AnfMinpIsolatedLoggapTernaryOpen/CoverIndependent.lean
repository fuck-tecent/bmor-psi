import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverInput

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators



theorem CoverLaw.exists_independent_cover (L : CoverLaw) {D : ℝ}
    (hmass : ∀ q ∈ L.steps, ∀ u ∈ range L.startCount, 0 ≤ L.mass q u)
    (hnorm : ∀ q ∈ L.steps, ∑ u ∈ range L.startCount, L.mass q u = 1)
    (hdegree : ∀ v ∈ L.vertices, D ≤ ∑ q ∈ L.steps, L.probability q (fun e => v ∈ e)) :
    ∃ u : ℕ → ℕ, L.selects u ∧ ((L.uncovered u).card : ℝ) ≤ Real.exp (-D) * L.vertices.card := by
  classical
  let Step := {q // q ∈ L.steps}
  let support (q : Step) := (range L.startCount).filter (fun u => 0 < L.mass q u)
  let outcomes : Finset (Step → ℕ) := Fintype.piFinset support
  let weight (a : Step → ℕ) := ∏ q : Step, L.mass q (a q)
  let pick (a : Step → ℕ) (q : ℕ) := if hq : q ∈ L.steps then a ⟨q, hq⟩ else 0
  let misses (a : Step → ℕ) (v : ℤ) := ∀ q : Step, v ∉ L.edge q (a q)
  let p (q : ℕ) (v : ℤ) := L.probability q (fun e => v ∈ e)
  have hsupport (q : Step) (P : ℕ → Prop) [DecidablePred P] :
      (∑ u ∈ support q, if P u then L.mass q u else 0) =
        ∑ u ∈ range L.startCount, if P u then L.mass q u else 0 := by
    apply sum_subset (filter_subset _ _)
    intro u hu hnot
    have hz : L.mass q u = 0 :=
      le_antisymm (le_of_not_gt fun hp => hnot (mem_filter.mpr ⟨hu, hp⟩))
        (hmass q q.property u hu)
    simp [hz]
  have htotal : ∑ a ∈ outcomes, weight a = 1 := by
    change (∑ a ∈ Fintype.piFinset support, ∏ q : Step, L.mass q (a q)) = 1
    rw [← prod_univ_sum]
    apply prod_eq_one
    intro q _
    simpa only [ite_true, hnorm q q.property] using hsupport q (fun _ => True)
  have hweight (a : Step → ℕ) (ha : a ∈ outcomes) : 0 < weight a := by
    exact prod_pos fun q _ => (mem_filter.mp (Fintype.mem_piFinset.mp ha q)).2
  have hselects (a : Step → ℕ) (ha : a ∈ outcomes) : L.selects (pick a) := by
    intro q hq
    simpa only [pick, dite_eq_left hq] using mem_filter.mp (Fintype.mem_piFinset.mp ha ⟨q, hq⟩)
  have hcount (a : Step → ℕ) : ((L.uncovered (pick a)).card : ℝ) =
      ∑ v ∈ L.vertices, if misses a v then 1 else 0 := by
    have hset : L.uncovered (pick a) = L.vertices.filter (misses a) := by
      ext v
      simp only [CoverLaw.uncovered, mem_sdiff, mem_filter, mem_biUnion]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · intro hv q hq
        apply hv
        exact ⟨q, q.property, by simpa only [pick, dite_eq_left q.property] using hq⟩
      · rintro hv ⟨q, hq, he⟩
        exact hv ⟨q, hq⟩ (by simpa only [pick, dite_eq_left hq] using he)
    rw [hset, ← sum_filter]
    simp
  have hmissStep (q : Step) (v : ℤ) :
      (∑ u ∈ support q, if v ∉ L.edge q u then L.mass q u else 0) = 1 - p q v := by
    rw [hsupport, ← sum_filter]
    have h := sum_filter_add_sum_filter_not (range L.startCount) (fun u => v ∈ L.edge q u)
      (L.mass q)
    rw [hnorm q q.property] at h
    exact eq_sub_of_add_eq (by simpa only [p, CoverLaw.probability, add_comm] using h)
  have hmiss (v : ℤ) :
      (∑ a ∈ outcomes, if misses a v then weight a else 0) =
        ∏ q : Step, (1 - p q v) := by
    let f (q : Step) (u : ℕ) := if v ∉ L.edge q u then L.mass q u else 0
    calc
      _ = ∑ a ∈ outcomes, ∏ q : Step, f q (a q) := by
        exact sum_congr rfl fun a _ => Fintype.prod_ite_zero.symm
      _ = ∏ q : Step, ∑ u ∈ support q, f q u := (prod_univ_sum support f).symm
      _ = _ := prod_congr rfl fun q _ => hmissStep q v
  have hbound (v : ℤ) (hv : v ∈ L.vertices) :
      (∏ q : Step, (1 - p q v)) ≤ Real.exp (-D) := by
    calc
      _ ≤ ∏ q : Step, Real.exp (-p q v) := by
        apply prod_le_prod₀
        · intro q _
          rw [← hmissStep]
          exact sum_nonneg fun u hu => ite_nonneg
            (hmass q q.property u (mem_filter.mp hu).1) le_rfl
        · intro q _
          simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-p q v)
      _ = Real.exp (-∑ q ∈ L.steps, p q v) := by
        rw [← Real.exp_sum, sum_neg_distrib, sum_coe_sort L.steps (fun q => p q v)]
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (hdegree v hv))
  let target := Real.exp (-D) * (L.vertices.card : ℝ)
  have hmean : (∑ a ∈ outcomes, ((L.uncovered (pick a)).card : ℝ) * weight a) ≤ target := by
    calc
      _ = ∑ v ∈ L.vertices, ∑ a ∈ outcomes, if misses a v then weight a else 0 := by
        simp_rw [hcount, sum_mul, ite_mul, one_mul, zero_mul]
        exact sum_comm
      _ ≤ ∑ _v ∈ L.vertices, Real.exp (-D) :=
        sum_le_sum fun v hv => (hmiss v).le.trans (hbound v hv)
      _ = target := by simp [target, mul_comm]
  by_contra! h
  have hne : outcomes.Nonempty := by
    by_contra! hempty
    simp [hempty] at htotal
  have hlt : (∑ a ∈ outcomes, target * weight a) <
      ∑ a ∈ outcomes, ((L.uncovered (pick a)).card : ℝ) * weight a :=
    sum_lt_sum_of_nonempty hne fun a ha =>
      mul_lt_mul_of_pos_right (h (pick a) (hselects a ha)) (hweight a ha)
  rw [← mul_sum, htotal, mul_one] at hlt
  exact hlt.not_ge hmean

end Goldbach.IsolatedLoggap
