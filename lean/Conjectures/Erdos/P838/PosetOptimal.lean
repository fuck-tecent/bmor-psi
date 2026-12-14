import Conjectures.Erdos.P838.PosetBase

noncomputable section
open Finset Set
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {s : Finset α} {R : α → α → Prop} {π : α → ℝ}

private def chainBox (s : Finset α) (R : α → α → Prop) : Set (Finset α → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 1) ∩ {q | ∑ C ∈ chains s R, q C = 1}

private theorem mem_chainBox {q : Finset α → ℝ} :
    q ∈ chainBox s R ↔ (∀ C, 0 ≤ q C ∧ q C ≤ 1) ∧ (∑ C ∈ chains s R, q C) = 1 := by
  simp only [chainBox, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Icc, Set.mem_ofPred_eq]

private theorem isCompact_chainBox : IsCompact (chainBox s R) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
  apply isClosed_eq _ continuous_const
  exact continuous_finsetSum _ fun C _ => continuous_apply C

private theorem marginal_nonneg {q : Finset α → ℝ} (hq : q ∈ chainBox s R) (i : α) :
    0 ≤ marginal s R q i := by
  refine Finset.sum_nonneg fun C _ => ?_
  split_ifs
  · exact ((mem_chainBox.mp hq).1 C).1
  · exact le_rfl

private theorem exists_pos_marginal (hπ : IsLaw s π) :
    ∃ q ∈ chainBox s R, ∀ i ∈ s, 0 < marginal s R q i := by
  let q : Finset α → ℝ := fun C => ∑ j ∈ s, if C = {j} then π j else 0
  have hq₀ (C : Finset α) : 0 ≤ q C := by
    refine Finset.sum_nonneg fun j hj => ?_
    split_ifs
    · exact (hπ.pos j hj).le
    · exact le_rfl
  have hqs (C : Finset α) : q C ≤ 1 := by
    rw [← hπ.total]
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs
    · exact le_rfl
    · exact (hπ.pos j hj).le
  refine ⟨q, mem_chainBox.mpr ⟨fun C => ⟨hq₀ C, hqs C⟩, ?_⟩, ?_⟩
  · dsimp [q]
    rw [Finset.sum_comm, ← hπ.total]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.sum_ite_eq', singleton_mem_chains hi]
  · intro i hi
    have hs : ({i} : Finset α) ∈ chains s R := singleton_mem_chains hi
    have h₁ : π i ≤ q {i} := by
      simpa [q] using (Finset.single_le_sum
        (f := fun j => if ({i} : Finset α) = {j} then π j else 0)
        (fun j hj => by split_ifs; exact (hπ.pos j hj).le; exact le_rfl) hi)
    have h₂ : q {i} ≤ marginal s R q i := by
      simpa only [marginal, mem_singleton_self, ite_true] using
        (Finset.single_le_sum (s := chains s R) (f := fun C => if i ∈ C then q C else 0)
          (fun C _ => by split_ifs; exact hq₀ C; exact le_rfl) hs)
    exact (hπ.pos i hi).trans_le (h₁.trans h₂)

private def objective (s : Finset α) (R : α → α → Prop) (π : α → ℝ)
    (q : Finset α → ℝ) : ℝ :=
  ∏ i ∈ s, (marginal s R q i) ^ π i

private theorem continuous_objective (hπ : IsLaw s π) : Continuous (objective s R π) := by
  apply continuous_finsetProd
  intro i hi
  refine (Real.continuous_rpow_const (hπ.pos i hi).le).comp ?_
  exact continuous_finsetSum _ fun C _ => by
    by_cases h : i ∈ C
    · simpa [h] using (continuous_apply C : Continuous fun q : Finset α → ℝ => q C)
    · simpa [h] using (continuous_const : Continuous fun _ : Finset α → ℝ => (0 : ℝ))

private theorem objective_pos {q : Finset α → ℝ}
    (hq : ∀ i ∈ s, 0 < marginal s R q i) : 0 < objective s R π q :=
  Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hq i hi) _

private theorem log_objective {q : Finset α → ℝ}
    (hq : ∀ i ∈ s, 0 < marginal s R q i) :
    Real.log (objective s R π q) = ∑ i ∈ s, π i * Real.log (marginal s R q i) := by
  rw [objective, Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hq i hi) _).ne')]
  exact Finset.sum_congr rfl fun i hi => Real.log_rpow (hq i hi) _

private def towards (q : Finset α → ℝ) (C : Finset α) (t : ℝ) (D : Finset α) : ℝ :=
  (1 - t) * q D + t * (if D = C then 1 else 0)

private theorem towards_mem_chainBox {q : Finset α → ℝ} (hq : q ∈ chainBox s R)
    {C : Finset α} (hC : C ∈ chains s R) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    towards q C t ∈ chainBox s R := by
  obtain ⟨hb, hs⟩ := mem_chainBox.mp hq
  have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine mem_chainBox.mpr ⟨fun D => ⟨?_, ?_⟩, ?_⟩
  · unfold towards
    split_ifs <;> nlinarith [mul_nonneg h₀ (hb D).1, ht.1]
  · unfold towards
    split_ifs <;> nlinarith [mul_le_mul_of_nonneg_left (hb D).2 h₀, ht.1]
  · simp [towards, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_ite_eq', hC]

private theorem marginal_towards {q : Finset α → ℝ} {C : Finset α} (hC : C ∈ chains s R)
    (t : ℝ) (i : α) :
    marginal s R (towards q C t) i = (1 - t) * marginal s R q i + t * (if i ∈ C then 1 else 0) := by
  simp only [marginal, towards]
  calc
    ∑ D ∈ chains s R, (if i ∈ D then (1 - t) * q D + t * (if D = C then 1 else 0) else 0)
        = ∑ D ∈ chains s R, ((1 - t) * (if i ∈ D then q D else 0) +
            if D = C then t * (if i ∈ C then 1 else 0) else 0) := by
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hDC : D = C
      · subst D
        by_cases hi : i ∈ C <;> simp [hi]
      · by_cases hi : i ∈ D <;> simp [hDC, hi]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hC, Finset.mul_sum]

private theorem dual_bound (hπ : IsLaw s π) {q : Finset α → ℝ} (hq : q ∈ chainBox s R)
    (hmax : IsMaxOn (objective s R π) (chainBox s R) q)
    (hp : ∀ i ∈ s, 0 < marginal s R q i) {C : Finset α} (hC : C ∈ chains s R) :
    ∑ i ∈ C, π i / marginal s R q i ≤ 1 := by
  let b := marginal s R q
  let e : α → ℝ := fun i => if i ∈ C then 1 else 0
  let f : ℝ → ℝ := fun t => ∑ i ∈ s, π i * Real.log ((1 - t) * b i + t * e i)
  let d : ℝ := ∑ i ∈ s, π i * ((e i - b i) / b i)
  have hd : HasDerivAt f d 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    have h₁ : HasDerivAt (fun t : ℝ => (1 - t) * b i + t * e i) (e i - b i) 0 := by
      have h₂ := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const (b i)
      have h₃ := (hasDerivAt_id (0 : ℝ)).mul_const (e i)
      convert h₂.add h₃ using 1
      · funext t
        simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · ring
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (h₁.log (by simpa using (hp i hi).ne')).const_mul (π i)
  have hf : f 0 = Real.log (objective s R π q) := by
    rw [log_objective hp]
    simp [f, b]
  have hlocal : IsMaxOn f (Set.Icc (0 : ℝ) (1 / 2)) 0 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hm (i : α) (hi : i ∈ s) : 0 < marginal s R (towards q C t) i := by
      rw [marginal_towards hC]
      have hb' : 0 < (1 - t) * b i := mul_pos (by linarith [ht.2]) (hp i hi)
      have he' : 0 ≤ e i := by dsimp [e]; split_ifs <;> norm_num
      exact add_pos_of_pos_of_nonneg hb' (mul_nonneg ht.1 he')
    have htE : f t = Real.log (objective s R π (towards q C t)) := by
      rw [log_objective hm]
      simp_rw [marginal_towards hC]
      rfl
    change f t ≤ f 0
    rw [htE, hf]
    exact Real.log_le_log (objective_pos (π := π) hm) (hmax (towards_mem_chainBox hq hC ht'))
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) (1 / 2)) 0 := by
    apply one_mem_posTangentConeAt_iff_mem_closure.mpr
    have he : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 (1 / 2) = Set.Ioc 0 (1 / 2) := by ext; simp; grind
    rw [he, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    norm_num
  have hd' : d ≤ 0 := by
    simpa using hlocal.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hcone
  have hd_eq : d = (∑ i ∈ C, π i / b i) - 1 := by
    unfold d
    calc
      ∑ i ∈ s, π i * ((e i - b i) / b i) =
          ∑ i ∈ s, ((if i ∈ C then π i / b i else 0) - π i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hbi : b i ≠ 0 := (hp i hi).ne'
        dsimp [e]
        split_ifs <;> field_simp
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, hπ.total, ← Finset.sum_filter]
        congr 1
        congr 1
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_chains.mp hC).1 h, h⟩⟩
  linarith

private theorem primal_minimal (hπ : IsLaw s π) {a b u : α → ℝ}
    (ha : Feasible s R a) (hu : Feasible s R u)
    (hab : ∀ i ∈ s, π i = a i * b i) (hbound : ∑ i ∈ s, u i * b i ≤ 1) :
    cost s π a ≤ cost s π u := by
  have hs : (∑ i ∈ s, π i * Real.log (u i / a i)) ≤ ∑ i ∈ s, (u i * b i - π i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hu.pos i hi) (ha.pos i hi))) (hπ.pos i hi).le
    convert h using 1
    rw [mul_sub, mul_one]
    congr 1
    rw [hab i hi]
    field_simp [(ha.pos i hi).ne']
  have hlog : (∑ i ∈ s, π i * Real.log (u i / a i)) =
      (∑ i ∈ s, π i * Real.log (u i)) - (∑ i ∈ s, π i * Real.log (a i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Real.log_div (hu.pos i hi).ne' (ha.pos i hi).ne', mul_sub]
  rw [hlog, Finset.sum_sub_distrib, hπ.total] at hs
  simp only [cost, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem exists_optimalLaw (hπ : IsLaw s π) : ∃ a q, OptimalLaw s R π a q := by
  obtain ⟨q₀, hq₀, hq₀_pos⟩ := exists_pos_marginal (R := R) hπ
  obtain ⟨q, hq, hmax⟩ := (isCompact_chainBox (s := s) (R := R)).exists_isMaxOn ⟨q₀, hq₀⟩
    (continuous_objective (R := R) hπ).continuousOn
  have hpos : 0 < objective s R π q := (objective_pos hq₀_pos).trans_le (hmax hq₀)
  have hp (i : α) (hi : i ∈ s) : 0 < marginal s R q i := by
    refine lt_of_le_of_ne (marginal_nonneg hq i) ?_
    intro h
    have hz : (marginal s R q i) ^ π i = 0 := by rw [← h, Real.zero_rpow (hπ.pos i hi).ne']
    exact hpos.ne' (Finset.prod_eq_zero hi hz)
  let a : α → ℝ := fun i => π i / marginal s R q i
  have ha : Feasible s R a := ⟨fun i hi => div_pos (hπ.pos i hi) (hp i hi),
    fun _ hC => dual_bound hπ hq hmax hp hC⟩
  have hab (i : α) (hi : i ∈ s) : π i = a i * marginal s R q i := by
    dsimp [a]
    rw [div_mul_cancel₀ _ (hp i hi).ne']
  obtain ⟨hqb, hqs⟩ := mem_chainBox.mp hq
  have hbound (u : α → ℝ) (hu : Feasible s R u) : ∑ i ∈ s, u i * marginal s R q i ≤ 1 := by
    rw [sum_mul_marginal, ← hqs]
    refine Finset.sum_le_sum fun C hC => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu.bound C hC) (hqb C).1
  refine ⟨a, q, ⟨ha, fun u hu => primal_minimal hπ ha hu hab (hbound u hu),
    fun C _ => (hqb C).1, hqs, hab, ?_⟩⟩
  intro C hC hqC
  have he : ∑ D ∈ chains s R, q D * ((1 : ℝ) - ∑ i ∈ D, a i) = 0 := by
    have hmass : ∑ i ∈ s, a i * marginal s R q i = 1 := by
      rw [← hπ.total]
      exact Finset.sum_congr rfl fun i hi => (hab i hi).symm
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hqs, ← sum_mul_marginal, hmass, sub_self]
  have hn (D : Finset α) (hD : D ∈ chains s R) : 0 ≤ q D * (1 - ∑ i ∈ D, a i) :=
    mul_nonneg (hqb D).1 (sub_nonneg.mpr (ha.bound D hD))
  have ht := Finset.single_le_sum hn hC
  rw [he] at ht
  exact le_antisymm (ha.bound C hC) (by nlinarith [nonpos_of_mul_nonpos_right ht hqC])

end Erdos838.Poset
