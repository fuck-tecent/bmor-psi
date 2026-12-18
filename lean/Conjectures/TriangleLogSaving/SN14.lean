import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Complex

private def snSign (b : Bool) : ℂ := if b then 1 else -1

private noncomputable def snChar {n : ℕ} (t x : Fin n → Bool) : ℂ :=
  ∏ i, if t i then snSign (x i) else 1

private noncomputable def snEval {n : ℕ} (c : (Fin n → Bool) → ℂ) (x : Fin n → Bool) : ℂ :=
  ∑ t, c t * snChar t x

private noncomputable def snWeight {n : ℕ} (k : ℝ) (t : Fin n → Bool) : ℝ :=
  ∏ i, if t i then k else 1

private noncomputable def snMass {n : ℕ} (k : ℝ) (c : (Fin n → Bool) → ℂ) : ℝ :=
  ∑ t, snWeight k t * ‖c t‖ ^ 2

private lemma snSum {n : ℕ} {R : Type*} [AddCommMonoid R] (f : (Fin (n + 1) → Bool) → R) :
    (∑ x, f x) = ∑ y : Fin n → Bool, (f (Fin.cons false y) + f (Fin.cons true y)) := by
  classical
  calc
    _ = ∑ b : Bool × (Fin n → Bool), f (Fin.cons b.1 b.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
    _ = ∑ y : Fin n → Bool, ∑ b : Bool, f (Fin.cons b y) := Fintype.sum_prod_type_right _
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro y _
      have hu : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
      rw [hu, Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma snEval_cons {n : ℕ} (c : (Fin (n + 1) → Bool) → ℂ) (b : Bool) (x : Fin n → Bool) :
    snEval c (Fin.cons b x) =
      snEval (fun t => c (Fin.cons false t)) x + snSign b * snEval (fun t => c (Fin.cons true t)) x := by
  rw [snEval, snSum]
  simp only [snChar, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
    ite_false, ite_true, one_mul, Finset.sum_add_distrib, snEval, Finset.mul_sum]
  refine congrArg (fun y : ℂ => (∑ t : Fin n → Bool, c (Fin.cons false t) * snChar t x) + y) ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private lemma snMass_cons {n : ℕ} (k : ℝ) (c : (Fin (n + 1) → Bool) → ℂ) :
    snMass k c = snMass k (fun t => c (Fin.cons false t)) + k * snMass k (fun t => c (Fin.cons true t)) := by
  rw [snMass, snSum]
  simp only [snWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
    ite_false, ite_true, one_mul, Finset.sum_add_distrib, snMass, Finset.mul_sum, mul_assoc]

private lemma snMass_nonneg {n : ℕ} (k : ℝ) (hk : 0 ≤ k) (c : (Fin n → Bool) → ℂ) :
    0 ≤ snMass k c := by
  unfold snMass snWeight
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => by split <;> positivity)) (sq_nonneg _)

private lemma sn2 (z w : ℂ) :
    ‖z - w‖ ^ 2 + ‖z + w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

private lemma sn4 (z w : ℂ) :
    ‖z - w‖ ^ 4 + ‖z + w‖ ^ 4 ≤ 2 * (‖z‖ ^ 2 + 3 * ‖w‖ ^ 2) ^ 2 := by
  rw [show ‖z - w‖ ^ 4 = (‖z - w‖ ^ 2) ^ 2 by ring,
    show ‖z + w‖ ^ 4 = (‖z + w‖ ^ 2) ^ 2 by ring]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  nlinarith only [sq_nonneg (z.re * w.im - z.im * w.re), sq_nonneg (w.re * w.re + w.im * w.im)]

private lemma snSqrMix {ι : Type*} (s : Finset ι) (A B : ι → ℝ) (D G J : ℝ)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (ha : (∑ x ∈ s, A x ^ 2) ≤ D * G ^ 2)
    (hb : (∑ x ∈ s, B x ^ 2) ≤ D * J ^ 2) :
    (∑ x ∈ s, (A x + 3 * B x) ^ 2) ≤ D * (G + 3 * J) ^ 2 := by
  have hc : (∑ x ∈ s, A x * B x) ≤ D * G * J := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ x ∈ s, A x ^ 2) * ∑ x ∈ s, B x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq s A B
      _ ≤ (D * G ^ 2) * (D * J ^ 2) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = (∑ x ∈ s, A x ^ 2) + 6 * (∑ x ∈ s, A x * B x) + 9 * (∑ x ∈ s, B x ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by ring
    _ ≤ _ := by nlinarith only [ha, hb, hc]

private lemma snMoments {n : ℕ} (c : (Fin n → Bool) → ℂ) :
    (∑ x, ‖snEval c x‖ ^ 2) = (2 : ℝ) ^ n * snMass 1 c ∧
    (∑ x, ‖snEval c x‖ ^ 4) ≤ (2 : ℝ) ^ n * (snMass 3 c) ^ 2 := by
  classical
  induction n with
  | zero =>
      simp [snEval, snChar, snMass, snWeight, ← pow_mul]
  | succ n ih =>
      let g (t : Fin n → Bool) := c (Fin.cons false t)
      let j (t : Fin n → Bool) := c (Fin.cons true t)
      have hg := ih g
      have hj := ih j
      have he0 (x : Fin n → Bool) : snEval c (Fin.cons false x) = snEval g x - snEval j x := by
        rw [snEval_cons]
        simp [snSign, g, j, sub_eq_add_neg]
      have he1 (x : Fin n → Bool) : snEval c (Fin.cons true x) = snEval g x + snEval j x := by
        rw [snEval_cons]
        simp [snSign, g, j]
      constructor
      · rw [snSum]
        simp_rw [he0, he1, sn2]
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        rw [hg.1, hj.1, snMass_cons, one_mul, pow_succ]
        ring
      · rw [snSum]
        simp_rw [he0, he1]
        calc
          _ ≤ ∑ x : Fin n → Bool, 2 * (‖snEval g x‖ ^ 2 + 3 * ‖snEval j x‖ ^ 2) ^ 2 :=
            Finset.sum_le_sum fun x _ => sn4 _ _
          _ = 2 * ∑ x : Fin n → Bool, (‖snEval g x‖ ^ 2 + 3 * ‖snEval j x‖ ^ 2) ^ 2 :=
            (Finset.mul_sum ..).symm
          _ ≤ 2 * ((2 : ℝ) ^ n * (snMass 3 g + 3 * snMass 3 j) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply snSqrMix _ _ _ _ _ _ (by positivity) (snMass_nonneg _ (by norm_num) _)
              (snMass_nonneg _ (by norm_num) _)
            · simpa only [← pow_mul] using hg.2
            · simpa only [← pow_mul] using hj.2
          _ = _ := by rw [snMass_cons, pow_succ]; ring

private noncomputable def snLift {α β : Type*} (e : α ↪ β) (c : α → ℂ) (t : β) : ℂ := by
  classical
  exact if h : t ∈ Set.range e then c (Classical.choose h) else 0

private lemma snLift_apply {α β : Type*} (e : α ↪ β) (c : α → ℂ) (x : α) :
    snLift e c (e x) = c x := by
  classical
  unfold snLift
  have h : e x ∈ Set.range e := ⟨x, rfl⟩
  rw [dite_eq_left h, e.injective (Classical.choose_spec h)]

private lemma snLift_sum {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ↪ β) (c : α → ℂ) (f : β → ℂ → R) (hf : ∀ t, f t 0 = 0) :
    (∑ t, f t (snLift e c t)) = ∑ x, f (e x) (c x) := by
  classical
  have h := Finset.sum_subset (f := fun t => f t (snLift e c t))
    (Finset.subset_univ (Finset.univ.map e)) (fun t _ ht => by
      have hm : t ∉ Set.range e := by simpa using ht
      unfold snLift
      rw [dite_eq_right hm, hf])
  rw [← h, Finset.sum_map]
  simp only [snLift_apply]

private lemma snFinitePaley {α : Type*} (s : Finset α) (F : α → ℝ) (V : ℝ)
    [DecidableEq α] (hV : 0 ≤ V) (hf : ∀ x, 0 ≤ F x)
    (hm : (∑ x ∈ s, F x) = (s.card : ℝ) * V)
    (hq : (∑ x ∈ s, F x ^ 2) ≤ 81 * (s.card : ℝ) * V ^ 2) (bad : Finset α)
    (hb : 648 * bad.card ≤ s.card) :
    s.card ≤ 648 * (s.filter (fun x => x ∉ bad ∧ V / 2 ≤ F x)).card := by
  classical
  let g := s.filter (fun x => V / 2 ≤ F x)
  have hg : s.card ≤ 324 * g.card := by
    by_cases hv : V = 0
    · have he : g = s := by ext x; simp [g, hv, hf]
      rw [he]
      omega
    · by_cases hs : s.card = 0
      · simp [hs]
      have hv' : 0 < V := lt_of_le_of_ne hV (Ne.symm hv)
      have hd : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
      have hsmall : (∑ x ∈ s.filter (fun x => ¬ V / 2 ≤ F x), F x) ≤ (s.card : ℝ) * (V / 2) := by
        calc
          _ ≤ ∑ x ∈ s.filter (fun x => ¬ V / 2 ≤ F x), V / 2 :=
            Finset.sum_le_sum fun x hx => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2)
          _ ≤ ∑ _ ∈ s, V / 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = _ := by simp [nsmul_eq_mul]
      have hsplit := Finset.sum_filter_add_sum_filter_not s (fun x => V / 2 ≤ F x) F
      have hlarge : (s.card : ℝ) * V / 2 ≤ ∑ x ∈ g, F x := by
        change (∑ x ∈ g, F x) + _ = _ at hsplit
        linarith
      have hgg : (∑ x ∈ g, F x ^ 2) ≤ 81 * (s.card : ℝ) * V ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hq
      have hCS : (∑ x ∈ g, F x) ^ 2 ≤ (g.card : ℝ) * ∑ x ∈ g, F x ^ 2 := by
        simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq g (fun _ => (1 : ℝ)) F
      have hreal : ((s.card : ℝ) * V / 2) ^ 2 ≤ (g.card : ℝ) * (81 * (s.card : ℝ) * V ^ 2) :=
        (pow_le_pow_left₀ (by positivity) hlarge 2).trans (hCS.trans (mul_le_mul_of_nonneg_left hgg (by positivity)))
      have hp : 0 < (s.card : ℝ) * V ^ 2 := by positivity
      have hre : (s.card : ℝ) * ((s.card : ℝ) * V ^ 2) ≤
          (324 * (g.card : ℝ)) * ((s.card : ℝ) * V ^ 2) := by nlinarith only [hreal]
      exact_mod_cast (le_of_mul_le_mul_right hre hp)
  have hsub : g ⊆ (s.filter (fun x => x ∉ bad ∧ V / 2 ≤ F x)) ∪ bad := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    by_cases hh : x ∈ bad
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem.1, ⟨hh, hmem.2⟩⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega


theorem Conjectures.TriangleLogSaving.SN14 : (∀ (n : ℕ) (c : ℂ) (a : Fin n → Fin n → ℂ),
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let Ω := (Finset.univ : Finset (Fin n → Bool))
  let s : (Fin n → Bool) → Fin n → ℂ := fun x i => if x i then 1 else -1
  let F : (Fin n → Bool) → ℂ := fun x => c + ∑ p ∈ P, a p.1 p.2 * s x p.1 * s x p.2
  let V : ℝ := ‖c‖ ^ 2 + ∑ p ∈ P, ‖a p.1 p.2‖ ^ 2
  (∑ x ∈ Ω, ‖F x‖ ^ 2) = (Ω.card : ℝ) * V ∧
  (∑ x ∈ Ω, ‖F x‖ ^ 4) ≤ 81 * (Ω.card : ℝ) * V ^ 2 ∧
  ∀ bad : Finset (Fin n → Bool), 648 * bad.card ≤ Ω.card →
    Ω.card ≤ 648 * ((Ω.filter (fun x => x ∉ bad ∧ V / 2 ≤ ‖F x‖ ^ 2)).card)) := by
  classical
  intro n c a P Ω s F V
  let α := Unit ⊕ ↑P
  let tag : α → Fin n → Bool := fun q i => match q with
    | Sum.inl _ => false
    | Sum.inr p => decide (i = p.val.1 ∨ i = p.val.2)
  have hP (p : ↑P) : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2
  have htag : Function.Injective tag := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => cases x; cases y; rfl
      | inr y => have hh := congrFun he y.val.1; simp [tag] at hh
    | inr x =>
      cases y with
      | inl y => have hh := congrFun he x.val.1; simp [tag] at hh
      | inr y =>
        have h₁ : x.val.1 = y.val.1 ∨ x.val.1 = y.val.2 := by
          have hh := congrFun he x.val.1
          simpa [tag] using hh.symm
        have h₂ : x.val.2 = y.val.1 ∨ x.val.2 = y.val.2 := by
          have hh := congrFun he x.val.2
          simpa [tag] using hh.symm
        have hx := hP x
        have hy := hP y
        congr 1
        apply Subtype.ext
        apply Prod.ext <;> omega
  let e : α ↪ (Fin n → Bool) := ⟨tag, htag⟩
  let d : α → ℂ := fun q => match q with
    | Sum.inl _ => c
    | Sum.inr p => a p.val.1 p.val.2
  let d' := snLift e d
  have hpair (p : ↑P) :
      (Finset.univ : Finset (Fin n)).filter (fun i => i = p.val.1 ∨ i = p.val.2) =
        {p.val.1, p.val.2} := by ext i; simp
  have hchar (p : ↑P) (x : Fin n → Bool) :
      snChar (e (Sum.inr p)) x = snSign (x p.val.1) * snSign (x p.val.2) := by
    have hne : p.val.1 ≠ p.val.2 := ne_of_lt (hP p)
    change (∏ i : Fin n, if decide (i = p.val.1 ∨ i = p.val.2) then snSign (x i) else 1) = _
    simp [Finset.prod_ite, hpair, hne]
  have hweight (p : ↑P) (k : ℝ) : snWeight k (e (Sum.inr p)) = k ^ 2 := by
    have hne : p.val.1 ≠ p.val.2 := ne_of_lt (hP p)
    change (∏ i : Fin n, if decide (i = p.val.1 ∨ i = p.val.2) then k else 1) = _
    simp [Finset.prod_ite, hpair, hne, pow_two]
  have hEval (x : Fin n → Bool) : snEval d' x = F x := by
    change (∑ t, snLift e d t * snChar t x) = _
    rw [snLift_sum e d (fun t z => z * snChar t x) (fun _ => zero_mul _), Fintype.sum_sum_type]
    simp only [hchar]
    simp [d, e, tag, snChar, F, s, snSign]
    exact Finset.sum_attach P (fun p =>
      if x p.2 then (if x p.1 then a p.1 p.2 else -a p.1 p.2)
      else -(if x p.1 then a p.1 p.2 else -a p.1 p.2))
  have hMass (k : ℝ) : snMass k d' = ‖c‖ ^ 2 + k ^ 2 * ∑ p ∈ P, ‖a p.1 p.2‖ ^ 2 := by
    change (∑ t, snWeight k t * ‖snLift e d t‖ ^ 2) = _
    rw [snLift_sum e d (fun t z => snWeight k t * ‖z‖ ^ 2) (fun _ => by simp), Fintype.sum_sum_type]
    simp only [hweight]
    simp [d, e, tag, snWeight, Finset.mul_sum]
    exact Finset.sum_attach P (fun p => k ^ 2 * ‖a p.1 p.2‖ ^ 2)
  have hm := snMoments d'
  simp_rw [hEval, hMass] at hm
  have hD : (Ω.card : ℝ) = (2 : ℝ) ^ n := by simp [Ω]
  have hm2 : (∑ x ∈ Ω, ‖F x‖ ^ 2) = (Ω.card : ℝ) * V := by
    rw [hD]
    simpa [Ω, V] using hm.1
  have hV : 0 ≤ V := by positivity
  have hq : ‖c‖ ^ 2 + (3 : ℝ) ^ 2 * ∑ p ∈ P, ‖a p.1 p.2‖ ^ 2 ≤ 9 * V := by
    dsimp [V]
    nlinarith only [sq_nonneg ‖c‖]
  have hm4 : (∑ x ∈ Ω, ‖F x‖ ^ 4) ≤ 81 * (Ω.card : ℝ) * V ^ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ n * (‖c‖ ^ 2 + (3 : ℝ) ^ 2 * ∑ p ∈ P, ‖a p.1 p.2‖ ^ 2) ^ 2 := hm.2
      _ ≤ (2 : ℝ) ^ n * (9 * V) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
      _ = _ := by rw [hD]; ring
  refine ⟨hm2, hm4, ?_⟩
  intro bad hb
  exact snFinitePaley Ω (fun x => ‖F x‖ ^ 2) V hV (fun _ => sq_nonneg _) hm2
    (by simpa only [← pow_mul] using hm4) bad hb

