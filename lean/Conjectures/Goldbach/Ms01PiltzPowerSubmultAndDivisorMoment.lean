import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace EP

theorem peel_factor {A p : ℕ} (f : Fin A → ℕ) (hf : ∀ i, 0 < f i)
    (hp : Nat.Prime p) (hd : p ∣ ∏ i, f i) :
    ∃ (i : Fin A) (F : Fin A → ℕ), (∀ j, 0 < F j) ∧
      (∀ j, f j = (if j = i then p else 1) * F j) ∧
      (∏ j, f j) = p * ∏ j, F j := by
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff f).mp hd
  let F := fun j => if j = i then f i / p else f j
  have e : ∀ j, f j = (if j = i then p else 1) * F j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [F] using (Nat.mul_div_cancel' hi).symm
    · simp [F, hj]
  refine ⟨i, F, ?_, e, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [F, hj] using Nat.div_pos (Nat.le_of_dvd (hf i) hi) hp.pos
    · simpa [F, hj] using hf j
  · calc
      _ = ∏ j, (if j = i then p else 1) * F j := Finset.prod_congr rfl fun j _ => e j
      _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem refine_prod {A B : ℕ} (f : Fin A → ℕ) (g : Fin B → ℕ)
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (h : (∏ i, f i) = ∏ j, g j) :
    ∃ m : Fin A → Fin B → ℕ, (∀ i, ∏ j, m i j = f i) ∧ (∀ j, ∏ i, m i j = g j) := by
  generalize hn : (∏ i, f i) = n at h
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases h1 : n = 1
    · refine ⟨fun _ _ => 1, ?_, ?_⟩
      · intro i
        rw [Finset.prod_const_one]
        apply Eq.symm
        apply Nat.eq_one_of_dvd_one
        rw [← h1, ← hn]
        exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      · intro j
        rw [Finset.prod_const_one]
        apply Eq.symm
        apply Nat.eq_one_of_dvd_one
        rw [← h1, h]
        exact Finset.dvd_prod_of_mem g (Finset.mem_univ j)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨a, F, hF, eF, tF⟩ := peel_factor f hf hp (hn.symm ▸ hd)
    obtain ⟨b, G, hG, eG, tG⟩ := peel_factor g hg hp (h ▸ hd)
    have he : (∏ i, F i) = ∏ j, G j := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← tF, ← tG, hn, h]
    have hl : (∏ i, F i) < n := by
      rw [← hn, tF]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
        (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hF i).ne'))
    obtain ⟨m, hm, hm'⟩ := ih _ hl F G hF hG rfl he
    refine ⟨fun i j => (if i = a ∧ j = b then p else 1) * m i j, ?_, ?_⟩
    · intro i
      rw [Finset.prod_mul_distrib, hm i, eF i]
      by_cases hi : i = a <;> simp [hi]
    · intro j
      rw [Finset.prod_mul_distrib, hm' j, eG j]
      by_cases hj : j = b <;> simp [hj]


noncomputable def D (k n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
    (fun f => (∏ i, (f i : ℕ)) = n)).card


abbrev Tuples (k n : ℕ) :=
  { f : Fin k → Finset.Icc 1 n // (∏ i, (f i : ℕ)) = n }

theorem count_tuples (k n : ℕ) : D k n = Fintype.card (Tuples k n) := by
  classical
  unfold Tuples
  rw [Fintype.card_subtype]
  rfl

theorem mult (A B n : ℕ) (_hA : 1 ≤ A) (_hB : 1 ≤ B) (hn : 1 ≤ n) :
    D A n * D B n ≤ D (A*B) n := by
  classical
  let e : Fin A × Fin B ≃ Fin (A * B) := finProdFinEquiv
  have pack (x : Tuples A n × Tuples B n) :
      ∃ c : Tuples (A * B) n,
        (∀ i, (∏ j, (c.val (e (i,j)) : ℕ)) = (x.1.val i : ℕ)) ∧
        (∀ j, (∏ i, (c.val (e (i,j)) : ℕ)) = (x.2.val j : ℕ)) := by
    obtain ⟨m, hr, hc⟩ := refine_prod (fun i => (x.1.val i : ℕ)) (fun j => (x.2.val j : ℕ))
      (fun i => (Finset.mem_Icc.mp (x.1.val i).property).1)
      (fun j => (Finset.mem_Icc.mp (x.2.val j).property).1)
      (x.1.property.trans x.2.property.symm)
    have hd (i : Fin A) (j : Fin B) : m i j ∣ n := by
      apply dvd_trans (Finset.dvd_prod_of_mem (m i) (Finset.mem_univ j))
      rw [hr]
      apply dvd_trans _ (dvd_of_eq x.1.property)
      exact Finset.dvd_prod_of_mem (fun u => (x.1.val u : ℕ)) (Finset.mem_univ i)
    let z (a : Fin A × Fin B) : Finset.Icc 1 n :=
      ⟨m a.1 a.2, Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd _ _) hn,
        Nat.le_of_dvd hn (hd _ _)⟩⟩
    have hprod : (∏ t, (z (e.symm t) : ℕ)) = n := by
      rw [e.symm.prod_comp (fun a => (z a : ℕ)), Fintype.prod_prod_type]
      exact (Finset.prod_congr rfl (fun i _ => hr i)).trans x.1.property
    refine ⟨⟨fun t => z (e.symm t), hprod⟩, ?_, ?_⟩
    · intro i
      simp only [Equiv.symm_apply_apply]
      exact hr i
    · intro j
      simp only [Equiv.symm_apply_apply]
      exact hc j
  choose F hF using pack
  rw [count_tuples, count_tuples, count_tuples, ← Fintype.card_prod]
  apply Fintype.card_le_of_injective F
  intro x y hxy
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [← (hF x).1 i, hxy, (hF y).1 i]
  · apply Subtype.ext
    funext j
    apply Subtype.ext
    rw [← (hF x).2 j, hxy, (hF y).2 j]

theorem power (C j n : ℕ) (hC : 1 ≤ C) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (D C n) ^ j ≤ D (C ^ j) n := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [pow_succ, pow_succ C]
    exact (Nat.mul_le_mul_right _ ih).trans (mult _ _ _ (Nat.one_le_pow _ _ hC) hC hn)

lemma rec_sum (k N : ℕ) (_hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, D (k+1) n) ≤
    ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N/m), D k q := by
  classical
  let F := fun (j n : ℕ) =>
    {f : Fin j → ↥(Finset.Icc 1 n) // (∏ i, (f i : ℕ)) = n}
  let A := Σ n : ↥(Finset.Icc 1 N), F (k+1) n.val
  let B := Σ m : ↥(Finset.Icc 1 N), Σ q : ↥(Finset.Icc 1 (N/m.val)), F k q.val
  have cardF (j n : ℕ) : Fintype.card (F j n) = D j n := by
    unfold F D
    rw [Fintype.card_subtype]
  have cardA : Fintype.card A = ∑ n ∈ Finset.Icc 1 N, D (k+1) n := by
    unfold A
    rw [Fintype.card_sigma]
    simp only [cardF]
    exact Finset.sum_coe_sort _ (D (k+1))
  have cardB : Fintype.card B = ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N/m), D k q := by
    unfold B
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 N)]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Fintype.card_sigma]
    simp only [cardF]
    exact Finset.sum_coe_sort _ (D k)
  let g : A → B := fun x => by
    let f := x.2.1
    let t := fun i : Fin k => (f i.succ : ℕ)
    let q := ∏ i, t i
    have hm := Finset.mem_Icc.mp (f 0).2
    have hn := (Finset.mem_Icc.mp x.1.2).2
    have he : (f 0 : ℕ) * q = x.1.val :=
      (Fin.prod_univ_succ (fun i => (f i : ℕ))).symm.trans x.2.2
    have ht (i : Fin k) : 0 < t i := (Finset.mem_Icc.mp (f i.succ).2).1
    have hq : 0 < q := Finset.prod_pos fun i _ => ht i
    have hqN : q ≤ N / (f 0 : ℕ) := by
      apply (Nat.le_div_iff_mul_le hm.1).mpr
      rw [Nat.mul_comm, he]
      exact hn
    refine ⟨⟨_, Finset.mem_Icc.mpr ⟨hm.1, hm.2.trans hn⟩⟩,
      ⟨_, Finset.mem_Icc.mpr ⟨hq, hqN⟩⟩, ⟨fun i => ⟨t i, ?_⟩, rfl⟩⟩
    exact Finset.mem_Icc.mpr ⟨ht i, Nat.le_of_dvd hq
      (Finset.dvd_prod_of_mem t (Finset.mem_univ i))⟩
  rw [← cardA, ← cardB]
  apply Fintype.card_le_of_injective g
  rintro ⟨n, f⟩ ⟨n', f'⟩ h
  have hf (i : Fin (k+1)) : (f.val i : ℕ) = (f'.val i : ℕ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun y : B => y.1.val) h
    · exact congrArg (fun y : B => (y.2.2.val j).val) h
  have hnn' : n = n' := Subtype.ext
    (f.property.symm.trans ((Finset.prod_congr rfl fun i _ => hf i).trans f'.property))
  subst n'
  have hff' : f = f' := Subtype.ext (funext fun i => Subtype.ext (hf i))
  rw [hff']

lemma harm (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hs, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < (n : ℝ) + 1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at hl
    have he : (n : ℝ) / (n + 1) + 1 / (n + 1 : ℝ) = 1 := by
      rw [← add_div, div_self hq.ne']
    linarith

theorem sum_bound (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (D k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) := by
  classical
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    have hone (n : ℕ) : D 1 n ≤ 1 := by
      unfold D
      refine Finset.card_le_one.mpr ?_
      intro f hf g hg
      have h1 := (Finset.mem_filter.mp hf).2
      have h2 := (Finset.mem_filter.mp hg).2
      rw [Fin.prod_univ_one] at h1 h2
      funext i
      rw [Fin.eq_zero i]
      exact Subtype.ext (h1.trans h2.symm)
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact_mod_cast hone n
      _ = _ := by simp [Nat.card_Icc]
  | succ k hk ih =>
    have hm (m : ℕ) (h : m ∈ Finset.Icc 1 N) :
        (∑ q ∈ Finset.Icc 1 (N / m), (D k q : ℝ)) ≤
          (N : ℝ) * (1 / (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ (k - 1) := by
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp h
      have hq : 1 ≤ N / m := Nat.div_pos hmN hm1
      have hq1 : (1 : ℝ) ≤ ↑(N / m) := by exact_mod_cast hq
      refine (ih (N / m) hq).trans ?_
      rw [← mul_div_assoc, mul_one]
      exact mul_le_mul Nat.cast_div_le
        (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hq1))
          (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hq1)
            (Nat.cast_le.mpr (Nat.div_le_self N m))) _) _)
        (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hq1)) _)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N/m), (D k q : ℝ) := by
        exact_mod_cast rec_sum k N hN
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (N : ℝ) * (1 / (m : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ (k - 1) := Finset.sum_le_sum hm
      _ = (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m) *
            (1 + Real.log (N : ℝ)) ^ (k - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (harm N hN) (Nat.cast_nonneg _))
          (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN))) _)
      _ = _ := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, Nat.add_sub_cancel]

end EP

theorem Conjectures.Goldbach.Ms01PiltzPowerSubmultAndDivisorMoment : (letI := Classical.propDecidable;
let d_piltz : ℕ → ℕ → ℕ := fun k n =>
  ((Finset.univ : Finset (Fin k → Finset.Icc 1 n)).filter
    (fun f => Finset.prod Finset.univ (fun i : Fin k => ((f i : Finset.Icc 1 n) : ℕ)) = n)).card
(∀ (A B n : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ n →
  d_piltz A n * d_piltz B n ≤ d_piltz (A * B) n) ∧
(∀ (C j n : ℕ), 1 ≤ C → 1 ≤ j → 1 ≤ n →
  (d_piltz C n) ^ j ≤ d_piltz (C ^ j) n) ∧
(∀ (k N : ℕ), 1 ≤ k → 1 ≤ N →
  ((Finset.Icc 1 N).sum (fun n => (d_piltz k n : ℝ))) ≤
    (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1))) := by
  intro d
  have he : d = EP.D := by
    funext k n
    unfold d EP.D
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ]
  rw [he]
  exact ⟨EP.mult, EP.power, EP.sum_bound⟩
