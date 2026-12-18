import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory Set

private lemma f62_integral (X : ℕ) (f : ℝ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ x ∈ Finset.Ico X (2 * X), ∀ y ∈ Ico (x : ℝ) (x + 1), f y = g x) :
    (∫ y in Icc (X : ℝ) (2 * (X : ℝ)), f y) = ∑ x ∈ Finset.Ico X (2 * X), g x := by
  classical
  let S := Finset.Ico X (2 * X)
  let A (x : ℕ) := Ico (x : ℝ) (x + 1)
  have hu : (⋃ x ∈ S, A x) = Ico (X : ℝ) (2 * (X : ℝ)) := by
    ext y
    simp only [mem_iUnion, A, mem_Ico]
    constructor
    · rintro ⟨x, hx, hy, hy'⟩
      have hx := Finset.mem_Ico.mp hx
      constructor
      · exact (by exact_mod_cast hx.1 : (X : ℝ) ≤ (x : ℝ)).trans hy
      · have hh : x + 1 ≤ 2 * X := by omega
        exact hy'.trans_le (by exact_mod_cast hh)
    · intro hy
      have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
      have hl := Nat.floor_le hy0
      have hr := Nat.lt_floor_add_one y
      refine ⟨⌊y⌋₊, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hl, hr⟩
      · exact (Nat.le_floor_iff hy0).mpr hy.1
      · exact_mod_cast hl.trans_lt hy.2
  have hd : Set.Pairwise (↑S : Set ℕ) (fun i j => Disjoint (A i) (A j)) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro y hy hz
    change (i : ℝ) ≤ y ∧ y < (i : ℝ) + 1 at hy
    change (j : ℝ) ≤ y ∧ y < (j : ℝ) + 1 at hz
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      linarith [hy.2, hz.1]
    · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      linarith [hz.2, hy.1]
  have hi (x : ℕ) (hx : x ∈ S) : IntegrableOn f (A x) := by
    have h0 : IntegrableOn (fun _ : ℝ => g x) (A x) :=
      integrableOn_const (by simp [A, Real.volume_Ico])
    exact h0.congr_fun (fun y hy => (hf x hx y hy).symm) measurableSet_Ico
  rw [integral_Icc_eq_integral_Ico, ← hu,
    integral_biUnion_finset S (fun _ _ => measurableSet_Ico) hd hi]
  apply Finset.sum_congr rfl
  intro x hx
  rw [setIntegral_congr_fun measurableSet_Ico (hf x hx), setIntegral_const]
  simp [Measure.real, Real.volume_Ico]

private lemma f62_reindex (L x H : ℕ) (c : ℕ → ℝ) (hL : x + H ≤ L) :
    (∑ d ∈ Finset.Icc 1 L, ∑ q ∈ (Finset.Icc 1 L).filter (fun q => x < d * q ∧ d * q ≤ x + H),
      if Squarefree q then c d else 0) =
      ∑ m ∈ Finset.Ioc x (x + H), ∑ d ∈ m.divisors, if Squarefree (m / d) then c d else 0 := by
  classical
  rw [Finset.sum_sigma' (s := Finset.Icc 1 L)
    (t := fun d => (Finset.Icc 1 L).filter (fun q => x < d * q ∧ d * q ≤ x + H))
    (f := fun d q => if Squarefree q then c d else 0),
    Finset.sum_sigma' (s := Finset.Ioc x (x + H)) (t := Nat.divisors)
    (f := fun m d => if Squarefree (m / d) then c d else 0)]
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    exact ⟨hp.2.2, dvd_mul_right _ _, by omega⟩
  · rintro ⟨d,q⟩ hp ⟨e,r⟩ hq he
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp hq
    have hde : d = e := congrArg Sigma.snd he
    have hmul : d * q = e * r := congrArg Sigma.fst he
    subst e
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul
    subst r
    rfl
  · rintro ⟨m,d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp
    have hd := Nat.le_of_dvd (by omega : 0 < m) hp.2.1
    have hmul := Nat.mul_div_cancel' hp.2.1
    have hd0 : 0 < d := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hmul
      omega
    have hq0 : 0 < m / d := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hmul
      omega
    refine ⟨⟨d,m / d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, hmul]
      exact ⟨⟨hd0, by omega⟩, ⟨hq0, (Nat.div_le_self ..).trans (by omega)⟩, hp.1⟩
    · simp [hmul]
  · rintro ⟨d,q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp [Nat.mul_div_cancel_left q (by omega : 0 < d)]

private lemma f62_cell (x H d q : ℕ) (hd : 0 < d) (y : ℝ)
    (hy : y ∈ Ico (x : ℝ) (x + 1)) :
    (y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ)) ↔
       x < d * q ∧ d * q ≤ x + H := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd', le_div_iff₀ hd', mul_comm (q : ℝ)]
  have hy₁ := hy.1
  have hy₂ := hy.2
  constructor
  · intro hh
    constructor
    · exact_mod_cast hy₁.trans_lt hh.1
    · by_contra! h
      have hh' : (x : ℝ) + H + 1 ≤ (d : ℝ) * q := by
        exact_mod_cast (show x + H + 1 ≤ d * q by omega)
      linarith [hh.2]
  · rintro ⟨h₁,h₂⟩
    have hl : (x : ℝ) + 1 ≤ (d : ℝ) * q := by
      exact_mod_cast (show x + 1 ≤ d * q by omega)
    have hr : (d : ℝ) * q ≤ (x : ℝ) + H := by exact_mod_cast h₂
    exact ⟨hy₂.trans_le hl, by linarith⟩


theorem Conjectures.TriangleLogSaving.F062 : (∀ (X H a : ℕ) (ca : ℕ → ℝ),
  2 ≤ X → 1 ≤ H → 1 ≤ a →
  Summable (fun d : ℕ => if 1 ≤ d then |ca d| / (d : ℝ) else 0) →
  (∀ q : ℕ, 1 ≤ q →
    (∑ d ∈ q.divisors, (if Squarefree (q / d) then (1 : ℝ) else 0) * ca d)
      = if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0) →
  let va : ℕ → ℝ := fun q =>
    if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0
  let ma : ℝ := (6 / Real.pi ^ 2) * ∑' d : ℕ, if 1 ≤ d then ca d / (d : ℝ) else 0
  let Dd : ℕ → ℝ → ℝ := fun d y =>
    (∑ _q ∈ (Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
        y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ) ∧ Squarefree q), (1 : ℝ))
    - 6 * (H : ℝ) / (Real.pi ^ 2 * (d : ℝ))
  ((1 / (X : ℝ)) * ∑ x ∈ Finset.Ico X (2 * X),
      ((∑ q ∈ Finset.Ioc x (x + H), va q) - (H : ℝ) * ma) ^ 2)
    = (1 / (X : ℝ)) * ∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)),
        (∑' d : ℕ, if 1 ≤ d then ca d * Dd d y else 0) ^ 2) := by
  classical
  intro X H a ca hX hH ha hs hconv va ma Dd
  let L := 2 * X + H
  let W (y : ℝ) := (∑' d : ℕ, if 1 ≤ d then ca d * Dd d y else 0) ^ 2
  let V (x : ℕ) := ((∑ q ∈ Finset.Ioc x (x + H), va q) - (H : ℝ) * ma) ^ 2
  change (1 / (X : ℝ)) * (∑ x ∈ Finset.Ico X (2 * X), V x) =
    (1 / (X : ℝ)) * ∫ y in Icc (X : ℝ) (2 * (X : ℝ)), W y
  congr 1
  symm
  apply f62_integral
  intro x hx y hy
  have hL : x + H ≤ L := by
    have := (Finset.mem_Ico.mp hx).2
    dsimp [L]
    omega
  let f (d : ℕ) := ∑ q ∈ (Finset.Icc 1 L).filter (fun q => x < d * q ∧ d * q ≤ x + H),
    if Squarefree q then ca d else 0
  let k (d : ℕ) := if 1 ≤ d then ca d / (d : ℝ) else 0
  have hk : Summable k := by
    apply Summable.of_norm
    simpa only [k, apply_ite abs, abs_zero, abs_div, (fun d : ℕ => abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)), Real.norm_eq_abs] using hs
  have hf0 (d : ℕ) (hd : d ∉ Finset.Icc 1 L) : f d = 0 := by
    have hEmpty : (Finset.Icc 1 L).filter (fun q => x < d * q ∧ d * q ≤ x + H) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq', hh⟩ := Finset.mem_filter.mp hq
      have hq1 := (Finset.mem_Icc.mp hq').1
      have hl : d ≤ d * q := Nat.le_mul_of_pos_right d hq1
      have hd0 : 1 ≤ d := by
        by_contra! hn
        have hzero : d = 0 := by omega
        simp [hzero] at hh
      exact hd (Finset.mem_Icc.mpr ⟨hd0, by omega⟩)
    simp [f, hEmpty]
  have hf : Summable f := summable_of_ne_finset_zero (s := Finset.Icc 1 L) hf0
  have hfs : (∑' d, f d) = ∑ q ∈ Finset.Ioc x (x + H), va q := by
    rw [tsum_eq_sum hf0, f62_reindex L x H ca hL]
    apply Finset.sum_congr rfl
    intro m hm
    have mp : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    simpa only [ite_mul, one_mul, zero_mul, va] using hconv m mp
  have hterm (d : ℕ) :
      (if 1 ≤ d then ca d * Dd d y else 0) = f d - (6 * (H : ℝ) / Real.pi ^ 2) * k d := by
    by_cases hd : 1 ≤ d
    · simp only [Dd, k, ite_eq_left hd, mul_sub]
      have he : ((Finset.Icc 1 L).filter (fun q : ℕ =>
           y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ) ∧ Squarefree q)) =
         ((Finset.Icc 1 L).filter (fun q => x < d * q ∧ d * q ≤ x + H)).filter Squarefree := by
        ext q
        simp only [Finset.mem_filter, and_assoc]
        rw [← and_assoc (a := y / (d : ℝ) < (q : ℝ)),
          f62_cell x H d q hd y hy, and_assoc]
      rw [he, Finset.mul_sum, Finset.sum_filter]
      simp only [f, mul_one]
      ring
    · have hd' : d ∉ Finset.Icc 1 L := fun hh => hd (Finset.mem_Icc.mp hh).1
      simp [hd, k, hf0 d hd']
  dsimp only [W, V]
  simp_rw [hterm]
  rw [hf.tsum_sub (hk.mul_left _), tsum_mul_left, hfs]
  dsimp only [ma, k]
  ring

