import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem card_lt_sum_ite_le {ι: Type*} (T: Finset (ℕ × ℕ)) (Φ: ℕ × ℕ → Prop)
    [DecidablePred Φ] (s : Finset ι) {w : ι → ℝ} (hw : ∀ t ∈ s, 0 ≤ w t)
    (B : ℕ × ℕ → ι → Prop) [∀ P t, Decidable (B P t)] {θ : ℝ} (hθ : 0 < θ) :
    (#{P ∈ T | Φ P ∧ θ < ∑ t ∈ s, if B P t then w t else 0} : ℝ) ≤
      θ⁻¹ * ∑ t ∈ s, w t * #{P ∈ T | Φ P ∧ B P t} := by
  rw [le_inv_mul_iff₀ hθ]
  have hnn : ∀ P, 0 ≤ ∑ t ∈ s, if B P t then w t else 0 := fun P =>
    sum_nonneg fun t ht => by split_ifs; exacts [hw t ht, le_rfl]
  calc θ * (#{P ∈ T | Φ P ∧ θ < ∑ t ∈ s, if B P t then w t else 0} : ℝ)
      = ∑ _P ∈ {P ∈ T | Φ P ∧ θ < ∑ t ∈ s, if B P t then w t else 0}, θ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ P ∈ {P ∈ T | Φ P ∧ θ < ∑ t ∈ s, if B P t then w t else 0},
          ∑ t ∈ s, if B P t then w t else 0 := sum_le_sum fun P hP => (mem_filter.1 hP).2.2.le
    _ ≤ ∑ P ∈ {P ∈ T | Φ P}, ∑ t ∈ s, if B P t then w t else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => hnn P
        rw [mem_filter] at hP ⊢
        exact ⟨hP.1, hP.2.1⟩
    _ = ∑ t ∈ s, w t * #{P ∈ T | Φ P ∧ B P t} := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, mul_comm]
noncomputable def labelBound (x : ℝ) (d : Data K) : ℝ :=
  Real.exp (2 * ∑ i, Real.log x ^ d.a i)
theorem one_le_labelBound {x: ℝ} (hL: 0 ≤ Real.log x) (d: Data K): 1 ≤ labelBound x d :=
  Real.one_le_exp (mul_nonneg zero_le_two (sum_nonneg fun _ _ => Real.rpow_nonneg hL _))
theorem prod_le_labelBound {x: ℝ} (hL: 0 ≤ Real.log x) {d: Data K} {Z: Fin K → ℕ}
    (hZ : ∀ j, Z j = 1 ∨ Z j ∈ band x (d.a j)) : ((∏ j, Z j : ℕ) : ℝ) ≤ labelBound x d := by
  rw [labelBound, mul_sum, Real.exp_sum, Nat.cast_prod]
  refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
  rcases hZ j with h | h
  · rw [h, Nat.cast_one]
    exact Real.one_le_exp (mul_nonneg zero_le_two (Real.rpow_nonneg hL _))
  · exact le_exp_of_mem_band h
theorem card_selections_le_labelBound {x: ℝ} (hL: 0 ≤ Real.log x) (d: Data K)
    (I : Finset (Fin K)) (i : Fin K) : ((selections x d I i).card : ℝ) ≤ labelBound x d := by
  unfold selections
  rw [Fintype.card_piFinset, Nat.cast_prod, labelBound, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
  split_ifs
  · exact card_band_le _ _
  · rw [card_singleton, Nat.cast_one]
    exact Real.one_le_exp (mul_nonneg zero_le_two (Real.rpow_nonneg hL _))
theorem exp_div_four_le_labelBound {x: ℝ} (hL: 0 ≤ Real.log x) (d: Data K) (i: Fin K) :
    (Real.exp (-Real.log x ^ d.a i / 4))⁻¹ ≤ labelBound x d := by
  rw [← Real.exp_neg, labelBound]
  refine Real.exp_le_exp.2 ?_
  have h₁ : Real.log x ^ d.a i ≤ ∑ j, Real.log x ^ d.a j :=
    single_le_sum (fun j _ => Real.rpow_nonneg hL _) (mem_univ i)
  have h₂ : 0 ≤ Real.log x ^ d.a i := Real.rpow_nonneg hL _
  linarith
theorem omitProd_le_listProd {J: ℕ} {p: Lists K J} (hp: ∀ i h, p i h ≠ 0)
    (o : Fin K → Fin (J + 1)) : omitProd p o ≤ listProd p := by
  unfold omitProd listProd
  refine prod_le_prod fun i _ => ?_
  exact prod_le_prod_of_subset_of_one_le (erase_subset _ _) fun h _ _ =>
    Nat.one_le_iff_ne_zero.2 (hp i h)
noncomputable def badIntervals (x : ℝ) (d : Data K) (Y : ℝ) {J : ℕ} (p : Lists K J) : ℝ :=
  ((J : ℝ) + 1) ^ K * ⌊Y ^ (1 / 5 : ℝ)⌋₊ * (2 * ⌊Y ^ (1 / 5 : ℝ)⌋₊ * listProd p + 1) +
    2 ^ K * labelBound x d * (((J : ℝ) + 1) ^ K * labelBound x d) ^ 2 *
      (2 * listProd p * labelBound x d ^ 2 + 1)
private theorem eventually_rpow_ge_affine' {alo: ℝ} (halo: 1 / 10 < alo) (K: ℕ) :
    ∀ᶠ x : ℝ in atTop, 8 * (K + 2 * K * Real.log x ^ (1 / 100 : ℝ) + 600) ≤
      Real.log x ^ alo := by
  have hu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    Real.tendsto_log_atTop
  filter_upwards [hu.eventually_ge_atTop (8 * (3 * K + 600) + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  set u := Real.log x ^ (1 / 100 : ℝ) with hu_def
  have hx' : 8 * (3 * K + 600) + 1 ≤ u := hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h10 : u ^ (10 : ℕ) ≤ Real.log x ^ alo := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  have h2 : u ^ 2 ≤ u ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith
open scoped Classical in
theorem card_not_goodFirst_le {T: Finset (ℕ × ℕ)} (hT: ∀ P ∈ T, 0 < P.1)
    {Φ : ℕ × ℕ → Prop} [DecidablePred Φ] {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hI : IntervalBound T Φ A E) {Y : ℝ} (hY : 0 < Y) (d₀ : ℝ) {J : ℕ} {p : Lists K J}
    (hp : ∀ i h, p i h ≠ 0) :
    (#{P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} : ℝ) ≤
      ((J : ℝ) + 1) ^ K * ⌊Y ^ (1 / 5 : ℝ)⌋₊ *
        (6 * A * Y ^ (-(7 / 10 : ℝ)) + (2 * ⌊Y ^ (1 / 5 : ℝ)⌋₊ * listProd p + 1) * E) := by
  set n := ⌊Y ^ (1 / 5 : ℝ)⌋₊
  set δ := Y ^ (-(7 / 10 : ℝ))
  have hD : ∀ o, omitProd p o ≠ 0 := fun o =>
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun h _ => hp i h
  have hsub : {P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} ⊆
      (univ : Finset (Fin K → Fin (J + 1))).biUnion fun o => (Icc 1 n).biUnion fun l =>
        {P ∈ T | Φ P ∧ circleDist ((((l * omitProd p o : ℕ) : ℤ) : ℝ) * rootRatio P) ≤ δ} := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hPT, hΦ, hbad⟩ := hP
    unfold GoodFirst at hbad
    push Not at hbad
    obtain ⟨o, -, -, l, hl1, hlY, hl⟩ := hbad
    refine mem_biUnion.2 ⟨o, mem_univ o, mem_biUnion.2 ⟨l, mem_Icc.2 ⟨hl1, Nat.le_floor hlY⟩,
      mem_filter.2 ⟨hPT, hΦ, ?_⟩⟩⟩
    push_cast
    exact hl
  have hδ : 0 ≤ δ := Real.rpow_nonneg hY.le _
  have hn : (n : ℝ) ≤ Y ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hpair : ∀ o, ∀ l ∈ Icc 1 n,
      (#{P ∈ T | Φ P ∧ circleDist ((((l * omitProd p o : ℕ) : ℤ) : ℝ) * rootRatio P) ≤ δ} : ℝ) ≤
        6 * A * δ + (2 * n * listProd p + 1) * E := by
    intro o l hl
    have hl' := mem_Icc.1 hl
    have hN : ((l * omitProd p o : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by omega) (hD o))
    refine (card_circleDist_le hT hA hE hI hN hδ).trans ?_
    have habs : |((((l * omitProd p o : ℕ) : ℤ)) : ℝ)| ≤ n * listProd p := by
      rw [Int.cast_natCast, Nat.abs_cast, Nat.cast_mul]
      have h₁ : (l : ℝ) ≤ n := by exact_mod_cast hl'.2
      have h₂ : (omitProd p o : ℝ) ≤ listProd p := by exact_mod_cast omitProd_le_listProd hp o
      gcongr
    have h2 : (2 * |((((l * omitProd p o : ℕ) : ℤ)) : ℝ)| + 1) * E ≤
        (2 * n * listProd p + 1) * E := mul_le_mul_of_nonneg_right (by linarith) hE
    linarith
  calc (#{P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} : ℝ)
      ≤ ∑ o : Fin K → Fin (J + 1), ∑ l ∈ Icc 1 n,
          (#{P ∈ T | Φ P ∧ circleDist ((((l * omitProd p o : ℕ) : ℤ) : ℝ) * rootRatio P) ≤
            δ} : ℝ) := by
        refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
        push_cast
        exact sum_le_sum fun o _ => by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _o : Fin K → Fin (J + 1), ∑ _l ∈ Icc 1 n,
          (6 * A * δ + (2 * n * listProd p + 1) * E) :=
        sum_le_sum fun o _ => sum_le_sum fun l hl => hpair o l hl
    _ = _ := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
open scoped Classical in
theorem card_not_goodSecond_at_le {T: Finset (ℕ × ℕ)} (hT: ∀ P ∈ T, 0 < P.1)
    {Φ : ℕ × ℕ → Prop} [DecidablePred Φ] {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hI : IntervalBound T Φ A E) {x : ℝ} (hL : 0 ≤ Real.log x) {d : Data K}
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (d₀ : ℝ) {J : ℕ} {p : Lists K J}
    (hp : ∀ i h, p i h ≠ 0) {I : Finset (Fin K)} (hIne : I.Nonempty) :
    (#{P ∈ T | Φ P ∧ ¬ ∑ t ∈ (freshDraws x d I).filter
          (fun t => ¬ Separated x d d₀ I (I.max' hIne) (rootRatio P) p t), freshWeight x d I t ≤
        Real.exp (-Real.log x ^ d.a (I.max' hIne) / 4)} : ℝ) ≤
      (Real.exp (-Real.log x ^ d.a (I.max' hIne) / 4))⁻¹ *
        ((((J : ℝ) + 1) ^ K * (selections x d I (I.max' hIne)).card) ^ 2 *
          (6 * A * (100 * Real.exp (-Real.log x ^ d.a (I.max' hIne))) +
            (2 * listProd p * labelBound x d ^ 2 + 1) * E)) := by
  set i := I.max' hIne
  set θ := Real.exp (-Real.log x ^ d.a i / 4)
  set δ := 100 * Real.exp (-Real.log x ^ d.a i)
  set S := selections x d I i
  set Bd := labelBound x d
  set G := listProd p
  set N : (Fin K → Fin (J + 1)) × (Fin K → ℕ) → ℕ := fun q => omitProd p q.1 * ∏ j, q.2 j
  set Q := ((univ ×ˢ S) ×ˢ (univ ×ˢ S)).filter fun q => N q.1 ≠ N q.2
  set X := (Q.card : ℝ) * (6 * A * δ + (2 * G * Bd ^ 2 + 1) * E)
  have hδ : 0 ≤ δ := by positivity
  have hB1 := one_le_labelBound hL d
  have hfresh : ∀ t ∈ freshDraws x d I, ∀ j, t j = 1 ∨ t j ∈ band x (d.a j) := by
    intro t ht j
    have htj := Fintype.mem_piFinset.1 ht j
    split_ifs at htj
    · exact Or.inl (mem_singleton.1 htj)
    · exact Or.inr htj
  have hsel : ∀ Z ∈ S, ∀ j, Z j = 1 ∨ Z j ∈ band x (d.a j) := by
    intro Z hZ j
    have hZj := Fintype.mem_piFinset.1 hZ j
    split_ifs at hZj
    · exact Or.inr hZj
    · exact Or.inl (mem_singleton.1 hZj)
  have hsep : ∀ t ∈ freshDraws x d I,
      (#{P ∈ T | Φ P ∧ ¬ Separated x d d₀ I i (rootRatio P) p t} : ℝ) ≤ X := by
    intro t ht
    have hTt : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => by
      rcases hfresh t ht j with h | h
      · rw [h]; exact one_ne_zero
      · exact (TypeII.band_prime h).ne_zero
    set n : (Fin K → Fin (J + 1)) × (Fin K → ℕ) → (Fin K → Fin (J + 1)) × (Fin K → ℕ) → ℤ :=
      fun q q' => ((N q : ℤ) - N q') * ∏ j, (t j : ℤ)
    have hsub : {P ∈ T | Φ P ∧ ¬ Separated x d d₀ I i (rootRatio P) p t} ⊆
        Q.biUnion fun q => {P ∈ T | Φ P ∧ circleDist ((n q.1 q.2 : ℝ) * rootRatio P) ≤ δ} := by
      intro P hP
      rw [mem_filter] at hP
      obtain ⟨hPT, hΦ, hbad⟩ := hP
      unfold Separated at hbad
      push Not at hbad
      obtain ⟨o, o', Z, hZ, Z', hZ', -, -, -, -, hne, hlt⟩ := hbad
      refine mem_biUnion.2 ⟨((o, Z), (o', Z')),
        mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨mem_univ _, hZ⟩,
          mem_product.2 ⟨mem_univ _, hZ'⟩⟩, hne⟩, mem_filter.2 ⟨hPT, hΦ, ?_⟩⟩
      simp only [n, N]
      push_cast at hlt ⊢
      exact hlt.le
    have hq : ∀ q ∈ Q, (#{P ∈ T | Φ P ∧ circleDist ((n q.1 q.2 : ℝ) * rootRatio P) ≤ δ} : ℝ) ≤
        6 * A * δ + (2 * G * Bd ^ 2 + 1) * E := by
      intro q hq
      obtain ⟨hmem, hne⟩ := mem_filter.1 hq
      rw [mem_product, mem_product, mem_product] at hmem
      have hn0 : n q.1 q.2 ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hne)) (by exact_mod_cast hTt)
      refine (card_circleDist_le hT hA hE hI hn0 hδ).trans ?_
      have hNle : ∀ q' : (Fin K → Fin (J + 1)) × (Fin K → ℕ), q'.2 ∈ S →
          (N q' : ℝ) ≤ G * Bd := by
        intro q' hq'
        simp only [N]
        push_cast
        have h₁ : (omitProd p q'.1 : ℝ) ≤ G := by exact_mod_cast omitProd_le_listProd hp q'.1
        have h₂ := prod_le_labelBound hL (hsel q'.2 hq')
        push_cast at h₂
        exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
      have hT' := prod_le_labelBound hL (hfresh t ht)
      push_cast at hT'
      have habs : |(n q.1 q.2 : ℝ)| ≤ G * Bd ^ 2 := by
        simp only [n]
        push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ j, (t j : ℝ))]
        have h₁ := hNle q.1 hmem.1.2
        have h₂ := hNle q.2 hmem.2.2
        have h₃ : |(N q.1 : ℝ) - N q.2| ≤ G * Bd := by
          rw [abs_le]
          constructor <;> linarith [(Nat.cast_nonneg (N q.1) : (0 : ℝ) ≤ _),
            (Nat.cast_nonneg (N q.2) : (0 : ℝ) ≤ _)]
        calc |(N q.1 : ℝ) - N q.2| * ∏ j, (t j : ℝ) ≤ G * Bd * Bd :=
              mul_le_mul h₃ hT' (by positivity) (by positivity)
          _ = G * Bd ^ 2 := by ring
      have h2 : (2 * |(n q.1 q.2 : ℝ)| + 1) * E ≤ (2 * G * Bd ^ 2 + 1) * E :=
        mul_le_mul_of_nonneg_right (by linarith) hE
      linarith
    calc (#{P ∈ T | Φ P ∧ ¬ Separated x d d₀ I i (rootRatio P) p t} : ℝ)
        ≤ ∑ q ∈ Q, (#{P ∈ T | Φ P ∧ circleDist ((n q.1 q.2 : ℝ) * rootRatio P) ≤ δ} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _q ∈ Q, (6 * A * δ + (2 * G * Bd ^ 2 + 1) * E) := sum_le_sum hq
      _ = X := by rw [sum_const, nsmul_eq_mul]
  have hsub : {P ∈ T | Φ P ∧ ¬ ∑ t ∈ (freshDraws x d I).filter
        (fun t => ¬ Separated x d d₀ I i (rootRatio P) p t), freshWeight x d I t ≤ θ} ⊆
      {P ∈ T | Φ P ∧ θ < ∑ t ∈ freshDraws x d I,
        if ¬ Separated x d d₀ I i (rootRatio P) p t then freshWeight x d I t else 0} := by
    intro P hP
    rw [mem_filter] at hP ⊢
    rw [sum_filter, not_le] at hP
    exact hP
  have hX : 0 ≤ X := by positivity
  have hQ : (Q.card : ℝ) ≤ (((J : ℝ) + 1) ^ K * S.card) ^ 2 := by
    have := card_filter_le ((univ ×ˢ S) ×ˢ (univ ×ˢ S)) fun q => N q.1 ≠ N q.2
    rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at this
    calc (Q.card : ℝ) ≤ (((J + 1) ^ K * S.card * ((J + 1) ^ K * S.card) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = (((J : ℝ) + 1) ^ K * S.card) ^ 2 := by push_cast; ring
  calc _ ≤ (#{P ∈ T | Φ P ∧ θ < ∑ t ∈ freshDraws x d I,
        if ¬ Separated x d d₀ I i (rootRatio P) p t then freshWeight x d I t else 0} : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ θ⁻¹ * ∑ t ∈ freshDraws x d I, freshWeight x d I t *
          #{P ∈ T | Φ P ∧ ¬ Separated x d d₀ I i (rootRatio P) p t} :=
        card_lt_sum_ite_le T Φ _ (fun t _ => freshWeight_nonneg I hV t) _ (Real.exp_pos _)
    _ ≤ θ⁻¹ * ∑ t ∈ freshDraws x d I, freshWeight x d I t * X := by
        gcongr with t ht
        · exact freshWeight_nonneg I hV t
        · exact hsep t ht
    _ = θ⁻¹ * X := by rw [← sum_mul, sum_freshWeight I hV, one_mul]
    _ ≤ θ⁻¹ * ((((J : ℝ) + 1) ^ K * S.card) ^ 2 * (6 * A * δ + (2 * G * Bd ^ 2 + 1) * E)) := by
        gcongr
        exact mul_le_mul_of_nonneg_right hQ (by positivity)
open scoped Classical in
theorem eventually_card_not_isGood_le {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo)
    (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ Y d₀ : ℝ, Real.exp (Real.log x ^ alo) ≤ 4 * Y →
      ∀ p ∈ lists x d (padCount x), ∀ T : Finset (ℕ × ℕ), (∀ P ∈ T, 0 < P.1) →
      ∀ (Φ : ℕ × ℕ → Prop) [DecidablePred Φ] (A E : ℝ), 0 ≤ A → 0 ≤ E →
        IntervalBound T Φ A E →
        (#{P ∈ T | Φ P ∧ ¬ IsGood x d Y d₀ P p} : ℝ) ≤
          A * Real.exp (-Real.log x ^ alo / 4) + E * badIntervals x d Y p := by
  have hLg := (tendsto_rpow_atTop hg).comp Real.tendsto_log_atTop
  filter_upwards [eventually_harmonicMass_band halo.le, eventually_rpow_ge_affine' halo K,
    hLg.eventually_ge_atTop (32 * K), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hVx hlo hgK hL d hd Y d₀ hY4 p hp T hT Φ _ A E hA hE hI
  set u := Real.log x ^ (1 / 100 : ℝ)
  set ε := Real.exp (-Real.log x ^ alo / 4)
  set Bd := labelBound x d
  set G := listProd p
  set n := ⌊Y ^ (1 / 5 : ℝ)⌋₊
  have hL0 : 0 ≤ Real.log x := by linarith
  have hgK' : 32 * (K : ℝ) ≤ Real.log x ^ g := hgK
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hu : 0 ≤ u := by positivity
  have hY : 0 < Y := by linarith [Real.exp_pos (Real.log x ^ alo)]
  have hV : ∀ i, 0 < harmonicMass (band x (d.a i)) := fun i =>
    lt_of_lt_of_le (by norm_num) (hVx _ (hd.window i).1).1
  have hp' : ∀ i h, p i h ≠ 0 := fun i h =>
    (TypeII.band_prime (Fintype.mem_piFinset.1
      (Fintype.mem_piFinset.1 (mem_filter.1 hp).1 i) h)).ne_zero
  have hB1 := one_le_labelBound hL0 d
  have hM : ((padCount x : ℝ) + 1) ^ K ≤ Real.exp (K * u) := by
    rw [Real.exp_nat_mul]
    gcongr
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (Nat.floor_le (by positivity)))
  have hsub : {P ∈ T | Φ P ∧ ¬ IsGood x d Y d₀ P p} ⊆
      {P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} ∪
        univ.biUnion fun I : Finset (Fin K) => {P ∈ T | Φ P ∧ ∃ hI : I.Nonempty,
          ¬ ∑ t ∈ (freshDraws x d I).filter
              (fun t => ¬ Separated x d d₀ I (I.max' hI) (rootRatio P) p t),
            freshWeight x d I t ≤ Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)} := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hPT, hΦ, hbad⟩ := hP
    by_cases h1 : GoodFirst Y d₀ (rootRatio P) p
    · have h2 : ¬ GoodSecond x d d₀ (rootRatio P) p := fun h2 => hbad ⟨h1, h2⟩
      unfold GoodSecond at h2
      push Not at h2
      obtain ⟨I, hI', h⟩ := h2
      exact mem_union_right _ (mem_biUnion.2 ⟨I, mem_univ _,
        mem_filter.2 ⟨hPT, hΦ, hI', not_le.2 h⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hPT, hΦ, h1⟩)
  have hfirst : (#{P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} : ℝ) ≤
      A * (ε / 2) + E * (((padCount x : ℝ) + 1) ^ K * n * (2 * n * G + 1)) := by
    refine (card_not_goodFirst_le hT hA hE hI hY d₀ hp').trans ?_
    have hn : (n : ℝ) ≤ Y ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hδY : Y ^ (1 / 5 : ℝ) * Y ^ (-(7 / 10 : ℝ)) = Y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hY]
      norm_num
    have hlogY : Real.log x ^ alo ≤ 3 + Real.log Y := by
      have h := Real.log_le_log (Real.exp_pos _) hY4
      rw [Real.log_exp, Real.log_mul (by norm_num) hY.ne'] at h
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hYr : Y ^ (-(1 / 2 : ℝ)) ≤ Real.exp ((3 - Real.log x ^ alo) / 2) := by
      rw [Real.rpow_def_of_pos hY]
      exact Real.exp_le_exp.2 (by linarith)
    have h12 : (12 : ℝ) ≤ Real.exp 11 := by linarith [Real.add_one_le_exp (11 : ℝ)]
    have hmain : 6 * ((padCount x : ℝ) + 1) ^ K * Y ^ (-(1 / 2 : ℝ)) ≤ ε / 2 := by
      calc 6 * ((padCount x : ℝ) + 1) ^ K * Y ^ (-(1 / 2 : ℝ))
          ≤ 6 * Real.exp (K * u) * Real.exp ((3 - Real.log x ^ alo) / 2) := by gcongr
        _ ≤ Real.exp 11 * Real.exp (K * u) * Real.exp ((3 - Real.log x ^ alo) / 2) / 2 := by
            rw [le_div_iff₀ two_pos]
            nlinarith [mul_pos (Real.exp_pos (K * u))
              (Real.exp_pos ((3 - Real.log x ^ alo) / 2))]
        _ = Real.exp (11 + K * u + (3 - Real.log x ^ alo) / 2) / 2 := by
            rw [Real.exp_add, Real.exp_add]
        _ ≤ ε / 2 :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [mul_nonneg hK hu]))
              zero_le_two
    have hA6 : ((padCount x : ℝ) + 1) ^ K * n * (6 * A * Y ^ (-(7 / 10 : ℝ))) ≤ A * (ε / 2) := by
      calc ((padCount x : ℝ) + 1) ^ K * n * (6 * A * Y ^ (-(7 / 10 : ℝ)))
          ≤ ((padCount x : ℝ) + 1) ^ K * Y ^ (1 / 5 : ℝ) * (6 * A * Y ^ (-(7 / 10 : ℝ))) := by
            gcongr
        _ = A * (6 * ((padCount x : ℝ) + 1) ^ K * Y ^ (-(1 / 2 : ℝ))) := by rw [← hδY]; ring
        _ ≤ A * (ε / 2) := mul_le_mul_of_nonneg_left hmain hA
    nlinarith
  have hsecond : ∀ I : Finset (Fin K), (#{P ∈ T | Φ P ∧ ∃ hI : I.Nonempty,
      ¬ ∑ t ∈ (freshDraws x d I).filter
          (fun t => ¬ Separated x d d₀ I (I.max' hI) (rootRatio P) p t), freshWeight x d I t ≤
        Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)} : ℝ) ≤
      A * (ε / 2 / 2 ^ K) +
        E * (Bd * (((padCount x : ℝ) + 1) ^ K * Bd) ^ 2 * (2 * G * Bd ^ 2 + 1)) := by
    intro I
    by_cases hI' : I.Nonempty
    swap
    · have hempty : {P ∈ T | Φ P ∧ ∃ hI : I.Nonempty,
          ¬ ∑ t ∈ (freshDraws x d I).filter
              (fun t => ¬ Separated x d d₀ I (I.max' hI) (rootRatio P) p t),
            freshWeight x d I t ≤ Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)} = ∅ :=
        filter_false_of_mem fun P _ h => hI' h.2.1
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hsub' : {P ∈ T | Φ P ∧ ∃ hI : I.Nonempty,
        ¬ ∑ t ∈ (freshDraws x d I).filter
            (fun t => ¬ Separated x d d₀ I (I.max' hI) (rootRatio P) p t),
          freshWeight x d I t ≤ Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)} ⊆
        {P ∈ T | Φ P ∧ ¬ ∑ t ∈ (freshDraws x d I).filter
            (fun t => ¬ Separated x d d₀ I (I.max' hI') (rootRatio P) p t),
          freshWeight x d I t ≤ Real.exp (-Real.log x ^ d.a (I.max' hI') / 4)} := by
      intro P hP
      rw [mem_filter] at hP ⊢
      obtain ⟨hPT, hΦ, _, h⟩ := hP
      exact ⟨hPT, hΦ, h⟩
    refine (Nat.cast_le.2 (card_le_card hsub')).trans
      ((card_not_goodSecond_at_le hT hA hE hI hL0 hV d₀ hp' hI').trans ?_)
    set a := d.a (I.max' hI')
    set S := ((selections x d I (I.max' hI')).card : ℝ)
    set θ := Real.exp (-Real.log x ^ a / 4)
    have ha : alo ≤ a := (hd.window _).1
    have hLa : Real.log x ^ alo ≤ Real.log x ^ a := Real.rpow_le_rpow_of_exponent_le hL ha
    have hS := card_selections_le hd hL hI'
    have hSB : S ≤ Bd := card_selections_le_labelBound hL0 d I _
    have hθB : θ⁻¹ ≤ Bd := exp_div_four_le_labelBound hL0 d _
    have hgap : 4 * K * Real.log x ^ (a - g) ≤ Real.log x ^ a / 8 := by
      have h := Real.rpow_add (by linarith : (0 : ℝ) < Real.log x) (a - g) g
      rw [sub_add_cancel] at h
      have : 0 ≤ Real.log x ^ (a - g) := by positivity
      nlinarith
    have hMS : ((padCount x : ℝ) + 1) ^ K * S ≤
        Real.exp (K * u + 2 * K * Real.log x ^ (a - g)) := by
      calc ((padCount x : ℝ) + 1) ^ K * S
          ≤ Real.exp (K * u) * Real.exp (2 * Real.log x ^ (a - g)) ^ K :=
            mul_le_mul hM hS (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (K * u + 2 * K * Real.log x ^ (a - g)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
    have h600 : (600 : ℝ) ≤ Real.exp 599 := by linarith [Real.add_one_le_exp (599 : ℝ)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmain : (((padCount x : ℝ) + 1) ^ K * S) ^ 2 * (600 * Real.exp (-Real.log x ^ a)) / θ ≤
        ε / 2 / 2 ^ K := by
      calc (((padCount x : ℝ) + 1) ^ K * S) ^ 2 * (600 * Real.exp (-Real.log x ^ a)) / θ
          = (((padCount x : ℝ) + 1) ^ K * S) ^ 2 * 600 *
              Real.exp (-Real.log x ^ a - -Real.log x ^ a / 4) := by
            rw [Real.exp_sub]
            ring
        _ ≤ Real.exp (K * u + 2 * K * Real.log x ^ (a - g)) ^ 2 * Real.exp 599 *
              Real.exp (-Real.log x ^ a - -Real.log x ^ a / 4) := by
            gcongr
        _ = Real.exp (2 * (K * u + 2 * K * Real.log x ^ (a - g)) + 599 +
              (-Real.log x ^ a - -Real.log x ^ a / 4)) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-Real.log x ^ alo / 4 - (K + 1)) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith
        _ ≤ ε / 2 / 2 ^ K := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ two_pos, Real.exp_sub]
            calc Real.exp (-Real.log x ^ alo / 4) / Real.exp (K + 1) * 2 ^ K * 2
                ≤ Real.exp (-Real.log x ^ alo / 4) / Real.exp (K + 1) * Real.exp 1 ^ K *
                    Real.exp 1 := by gcongr
              _ = ε := by
                  rw [← Real.exp_nat_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add,
                    ← Real.exp_add, ← Real.exp_sub,
                    show ε = Real.exp (-Real.log x ^ alo / 4) from rfl]
                  congr 1
                  ring
    have hθ0 : 0 < θ⁻¹ := inv_pos.2 (Real.exp_pos _)
    have hA' : θ⁻¹ * ((((padCount x : ℝ) + 1) ^ K * S) ^ 2 *
        (6 * A * (100 * Real.exp (-Real.log x ^ a))))
        ≤ A * (ε / 2 / 2 ^ K) := by
      calc θ⁻¹ * ((((padCount x : ℝ) + 1) ^ K * S) ^ 2 *
            (6 * A * (100 * Real.exp (-Real.log x ^ a))))
          = A * ((((padCount x : ℝ) + 1) ^ K * S) ^ 2 * (600 * Real.exp (-Real.log x ^ a)) /
              θ) := by
            rw [div_eq_mul_inv]
            ring
        _ ≤ A * (ε / 2 / 2 ^ K) := mul_le_mul_of_nonneg_left hmain hA
    have hE' : θ⁻¹ * ((((padCount x : ℝ) + 1) ^ K * S) ^ 2 * ((2 * G * Bd ^ 2 + 1) * E)) ≤
        E * (Bd * (((padCount x : ℝ) + 1) ^ K * Bd) ^ 2 * (2 * G * Bd ^ 2 + 1)) := by
      have hS0 : 0 ≤ S := Nat.cast_nonneg _
      have hc : 0 ≤ (2 * (G : ℝ) * Bd ^ 2 + 1) * E := by positivity
      calc θ⁻¹ * ((((padCount x : ℝ) + 1) ^ K * S) ^ 2 * ((2 * G * Bd ^ 2 + 1) * E))
          ≤ Bd * ((((padCount x : ℝ) + 1) ^ K * Bd) ^ 2 * ((2 * G * Bd ^ 2 + 1) * E)) := by
            gcongr
        _ = _ := by ring
    rw [mul_add, mul_add]
    linarith
  calc (#{P ∈ T | Φ P ∧ ¬ IsGood x d Y d₀ P p} : ℝ)
      ≤ (#{P ∈ T | Φ P ∧ ¬ GoodFirst Y d₀ (rootRatio P) p} : ℝ) +
          ∑ I : Finset (Fin K), (#{P ∈ T | Φ P ∧ ∃ hI : I.Nonempty,
            ¬ ∑ t ∈ (freshDraws x d I).filter
                (fun t => ¬ Separated x d d₀ I (I.max' hI) (rootRatio P) p t),
              freshWeight x d I t ≤ Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)} : ℝ) := by
        refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
        push_cast
        gcongr
        exact_mod_cast card_biUnion_le
    _ ≤ (A * (ε / 2) + E * (((padCount x : ℝ) + 1) ^ K * n * (2 * n * G + 1))) +
          ∑ _I : Finset (Fin K), (A * (ε / 2 / 2 ^ K) +
            E * (Bd * (((padCount x : ℝ) + 1) ^ K * Bd) ^ 2 * (2 * G * Bd ^ 2 + 1))) := add_le_add hfirst (sum_le_sum fun I _ => hsecond I)
    _ = A * ε + E * badIntervals x d Y p := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
          badIntervals]
        push_cast
        field_simp
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
noncomputable def slopeCell (κ : ℝ) (P : ℕ × ℕ) : ℤ := ⌊(P.2 : ℝ) / P.1 * κ⌋
theorem slope_sub_slope {U H: ℝ} (hH: 0 < H) {P Q: ℕ × ℕ} (hP: 0 < (P.1: ℝ))
    (hQ : 0 < (Q.1 : ℝ)) :
    (Q.2 : ℝ) / Q.1 * (U ^ 2 / H) - (P.2 : ℝ) / P.1 * (U ^ 2 / H) =
      (det P Q : ℝ) * U ^ 2 / (H * (P.1 * Q.1)) := by
  unfold det
  push_cast
  field_simp
theorem abs_slopeCell_sub_le {U H: ℝ} (hU: 0 < U) (hH: 0 < H) {P Q: ℕ × ℕ}
    (hP : U ≤ P.1) (hQ : U ≤ Q.1) (hdet : |(det P Q : ℝ)| ≤ 10 * H) :
    |slopeCell (U ^ 2 / H) P - slopeCell (U ^ 2 / H) Q| ≤ 10 := by
  have hP₀ : 0 < (P.1 : ℝ) := hU.trans_le hP
  have hQ₀ : 0 < (Q.1 : ℝ) := hU.trans_le hQ
  set a := (P.2 : ℝ) / P.1 * (U ^ 2 / H)
  set b := (Q.2 : ℝ) / Q.1 * (U ^ 2 / H)
  have hab : |b - a| ≤ 10 := by
    rw [slope_sub_slope hH hP₀ hQ₀, abs_div, abs_mul, abs_of_pos (by positivity : 0 < U ^ 2),
      abs_of_pos (by positivity : 0 < H * (P.1 * Q.1)), div_le_iff₀ (by positivity)]
    have hUU : U ^ 2 ≤ P.1 * Q.1 := by nlinarith
    nlinarith [abs_nonneg (det P Q : ℝ)]
  have ha₁ := Int.floor_le a
  have ha₂ := Int.lt_floor_add_one a
  have hb₁ := Int.floor_le b
  have hb₂ := Int.lt_floor_add_one b
  have hab' := abs_le.1 hab
  have h₁ : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < 11 := by push_cast; linarith
  have h₂ : (-11 : ℝ) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith
  have h₁' : ⌊a⌋ - ⌊b⌋ < 11 := by exact_mod_cast h₁
  have h₂' : -11 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast h₂
  show |⌊a⌋ - ⌊b⌋| ≤ 10
  rw [abs_le]
  constructor <;> omega
theorem card_slopeCell_le {U H: ℝ} (hU: 0 < U) (hH: 0 < H) (S: Finset (ℕ × ℕ))
    (hS : ∀ P ∈ S, U ≤ P.1 ∧ (P.1 : ℝ) ≤ 16 * U ∧ Nat.Coprime P.1 P.2) (j : ℤ) :
    ((S.filter fun P => slopeCell (U ^ 2 / H) P = j).card : ℝ) ≤ 17 * (512 * H + 1) := by
  set T := S.filter fun P => slopeCell (U ^ 2 / H) P = j with hT
  rcases T.eq_empty_or_nonempty with hT₀ | ⟨P₀, hP₀⟩
  · rw [hT₀, card_empty, Nat.cast_zero]
    positivity
  set n := ⌊256 * H⌋₊
  obtain ⟨hP₀S, hP₀j⟩ := mem_filter.1 hP₀
  obtain ⟨hP₀U, -, hP₀cop⟩ := hS P₀ hP₀S
  have hP₀pos : 0 < (P₀.1 : ℝ) := hU.trans_le hP₀U
  have hslope : ∀ P ∈ T, (j : ℝ) ≤ (P.2 : ℝ) / P.1 * (U ^ 2 / H) ∧
      (P.2 : ℝ) / P.1 * (U ^ 2 / H) < j + 1 := by
    intro P hP
    have h := (mem_filter.1 hP).2
    unfold slopeCell at h
    rw [← h]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hdet : ∀ P ∈ T, |det P₀ P| ≤ n := by
    intro P hP
    obtain ⟨hPU, hP16, -⟩ := hS P (mem_filter.1 hP).1
    have hPpos : 0 < (P.1 : ℝ) := hU.trans_le hPU
    have hs := hslope P hP
    have hs₀ := hslope P₀ hP₀
    have h := slope_sub_slope (U := U) hH hP₀pos hPpos
    have hlt : |(det P₀ P : ℝ) * U ^ 2 / (H * (P₀.1 * P.1))| < 1 := by
      rw [← h, abs_sub_lt_iff]
      constructor <;> linarith
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < U ^ 2),
      abs_of_pos (by positivity : 0 < H * (P₀.1 * P.1)), div_lt_one (by positivity)] at hlt
    have hP₀16 := (hS P₀ hP₀S).2.1
    have hle : |(det P₀ P : ℝ)| ≤ 256 * H := by
      by_contra hcon
      push Not at hcon
      have : 256 * H * U ^ 2 ≥ H * (P₀.1 * P.1) := by
        have : (P₀.1 : ℝ) * P.1 ≤ 16 * U * (16 * U) :=
          mul_le_mul hP₀16 hP16 hPpos.le (by positivity)
        nlinarith
      nlinarith [abs_nonneg (det P₀ P : ℝ), sq_nonneg U]
    have h' : |det P₀ P| ≤ ⌊256 * H⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact hle)
    rwa [← Int.natCast_floor_eq_floor (by positivity)] at h'
  have hmaps : ∀ P ∈ T, (det P₀ P, P.1 / P₀.1) ∈ (Icc (-(n : ℤ)) n) ×ˢ range 17 := by
    intro P hP
    obtain ⟨-, hP16, -⟩ := hS P (mem_filter.1 hP).1
    have hd := abs_le.1 (hdet P hP)
    have h16 : P.1 < 17 * P₀.1 := by
      have : (P.1 : ℝ) < 17 * P₀.1 := by linarith
      exact_mod_cast this
    rw [mem_product, mem_Icc, mem_range]
    exact ⟨hd, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  have hinj : Set.InjOn (fun P : ℕ × ℕ => (det P₀ P, P.1 / P₀.1)) T := by
    intro P _ P' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hd, hq⟩ := h
    have hP₀ne : (P₀.1 : ℤ) ≠ 0 := by
      have : P₀.1 ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hP₀pos
        exact lt_irrefl _ hP₀pos
      exact_mod_cast this
    have hlin : (P₀.1 : ℤ) * (P.2 - P'.2) = (P.1 - P'.1) * P₀.2 := by
      unfold det at hd
      linarith
    have hdvd : (P₀.1 : ℤ) ∣ P.1 - P'.1 :=
      (Nat.isCoprime_iff_coprime.2 hP₀cop).dvd_of_dvd_mul_right ⟨P.2 - P'.2, hlin.symm⟩
    have hmod : P'.1 % P₀.1 = P.1 % P₀.1 := Nat.modEq_iff_dvd.2 hdvd
    have h1 : P.1 = P'.1 :=
      calc P.1 = P₀.1 * (P.1 / P₀.1) + P.1 % P₀.1 := (Nat.div_add_mod _ _).symm
        _ = P₀.1 * (P'.1 / P₀.1) + P'.1 % P₀.1 := by rw [hq, hmod]
        _ = P'.1 := Nat.div_add_mod _ _
    have h2 : P.2 = P'.2 := by
      rw [h1, sub_self, zero_mul] at hlin
      have := (mul_eq_zero.1 hlin).resolve_left hP₀ne
      omega
    exact Prod.ext h1 h2
  have hcard := card_le_card_of_injOn _ (fun P hP => hmaps P hP) hinj
  rw [card_product, Int.card_Icc, card_range,
    show (n + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega] at hcard
  have hn : (n : ℝ) ≤ 256 * H := Nat.floor_le (by positivity)
  calc (T.card : ℝ) ≤ ((2 * n + 1) * 17 : ℕ) := by exact_mod_cast hcard
    _ ≤ 17 * (512 * H + 1) := by push_cast; linarith
private theorem exists_ne_zero_of_mul_apply_ne_zero {ι: Type*} [Fintype ι]
    {M N : Matrix ι ι ℂ} {a c : ι} (h : (M * N) a c ≠ 0) : ∃ b, M a b ≠ 0 ∧ N b c ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩
variable {q A₀ x: ℝ} {d: Data K} {Y d₀: ℝ}
private theorem eq_of_goodOp_ne_zero {s t: State x d Y d₀} (h: goodOp x d Y d₀ s t ≠ 0) :
    s = t := by
  by_contra hst
  exact h (Matrix.diagonal_apply_ne _ hst)
private theorem pos_eq_of_symOp_ne_zero {s t: State x d Y d₀} (h: symOp x d Y d₀ s t ≠ 0) :
    s.1.1 = t.1.1 := by
  unfold symOp at h
  by_contra hst
  exact h (ite_eq_right fun hc => hst hc.1)
theorem exists_rowOp_ne_zero {s s' : State x d Y d₀} (h: edgeOp q A₀ x d Y d₀ s s' ≠ 0) :
    ∃ t t', t.1.1 = s.1.1 ∧ t'.1.1 = s'.1.1 ∧ rowOp q A₀ x d Y d₀ t t' ≠ 0 := by
  unfold edgeOp at h
  obtain ⟨b₄, h₄, hg₄⟩ := exists_ne_zero_of_mul_apply_ne_zero h
  obtain ⟨b₃, h₃, hs₃⟩ := exists_ne_zero_of_mul_apply_ne_zero h₄
  obtain ⟨b₂, h₂, hr⟩ := exists_ne_zero_of_mul_apply_ne_zero h₃
  obtain ⟨b₁, hg₁, hs₁⟩ := exists_ne_zero_of_mul_apply_ne_zero h₂
  refine ⟨b₂, b₃, ?_, ?_, hr⟩
  · rw [← pos_eq_of_symOp_ne_zero hs₁, eq_of_goodOp_ne_zero hg₁]
  · rw [pos_eq_of_symOp_ne_zero hs₃, eq_of_goodOp_ne_zero hg₄]
theorem rowOp_ne_zero {t t' : State x d Y d₀} (h: rowOp q A₀ x d Y d₀ t t' ≠ 0) :
    d₀ ≤ (padProd t.1.2 : ℝ) ∧ (padProd t.1.2 : ℝ) < 2 * d₀ ∧
      (padProd t.1.2 : ℤ) ∣ det t.1.1 t'.1.1 ∧ dyadicBump (lastProd t.1.2 / Y) ≠ 0 ∧
      plateau ((det t.1.1 t'.1.1 / padProd t.1.2 : ℤ) / Y) ≠ 0 := by
  unfold rowOp at h
  rw [ne_eq, ite_eq_right_iff, not_imp] at h
  obtain ⟨hc, h⟩ := h
  have h₁ := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h)
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h₁))),
    right_ne_zero_of_mul (left_ne_zero_of_mul h₁)⟩
theorem abs_det_lt_of_rowOp_ne_zero (hY: 0 < Y) {t t' : State x d Y d₀}
    (h : rowOp q A₀ x d Y d₀ t t' ≠ 0) : |(det t.1.1 t'.1.1 : ℝ)| < 10 * (d₀ * Y) := by
  obtain ⟨-, hD₂, hdvd, -, hψ⟩ := rowOp_ne_zero h
  set D := padProd t.1.2
  set τ := det t.1.1 t'.1.1 / D
  have hτ : |(τ : ℝ)| < 5 * Y := by
    have h₁ : |(τ : ℝ) / Y| < 5 := by
      by_contra hcon
      push Not at hcon
      exact hψ (smoothTransition.zero_of_nonpos (by linarith))
    rwa [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at h₁
  have hdet : (det t.1.1 t'.1.1 : ℝ) = D * τ := by
    exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
  rw [hdet, abs_mul, Nat.abs_cast]
  have hD₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith [abs_nonneg (τ : ℝ)]
theorem listProd_eq_padProd_mul_lastProd {J: ℕ} (p: Lists K J) :
    listProd p = padProd p * lastProd p := by
  unfold listProd padProd lastProd
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Fin.prod_univ_castSucc _
theorem le_listProd_of_rowOp_ne_zero (hY: 0 < Y) {t t' : State x d Y d₀}
    (h : rowOp q A₀ x d Y d₀ t t' ≠ 0) : d₀ * Y ≤ listProd t.1.2 := by
  obtain ⟨hD₁, -, -, hη, -⟩ := rowOp_ne_zero h
  have hb : Y < lastProd t.1.2 := by
    have h₁ := (lt_of_dyadicBump_ne_zero hη).1
    rwa [one_lt_div hY] at h₁
  rw [listProd_eq_padProd_mul_lastProd, Nat.cast_mul]
  exact mul_le_mul hD₁ hb.le hY.le (Nat.cast_nonneg _)
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
def RowEdge (Y d₀: ℝ) {J: ℕ} (P: ℕ × ℕ) (p: Lists K J) (Q: ℕ × ℕ) (p' : Lists K J) :
    Prop :=
  (∀ i (h : Fin J), p' i h.castSucc = p i h.castSucc) ∧
    (∀ i i' h', p' i (Fin.last J) ≠ p i' h') ∧
    d₀ ≤ (padProd p : ℝ) ∧ (padProd p : ℝ) < 2 * d₀ ∧ (padProd p : ℤ) ∣ det P Q ∧
    |((det P Q / padProd p : ℤ) : ℝ)| < 5 * Y ∧
    Y < (lastProd p : ℝ) ∧ (lastProd p : ℝ) < 4 * Y ∧
    Y < (lastProd p' : ℝ) ∧ (lastProd p' : ℝ) < 4 * Y
def RawEdge {J: ℕ} (P: ℕ × ℕ) (p: Lists K J) (Q: ℕ × ℕ) (p' : Lists K J): Prop :=
  det P Q / padProd p = (lastProd p : ℤ) - lastProd p'
theorem le_bandCount {x: ℝ} {d: Data K} {Y d₀: ℝ} (s: State x d Y d₀) :
    K * (padCount x + 1) ≤ bandCount x d s.1.1.1 := by
  obtain ⟨-, hband, hinj, hdvd⟩ := state_props s
  unfold bandCount
  have h : ∀ i, padCount x + 1 ≤ primeCount (band x (d.a i)) s.1.1.1 := by
    intro i
    unfold primeCount
    have hsub : univ.image (s.1.2 i) ⊆ (band x (d.a i)).filter (· ∣ s.1.1.1) := by
      intro r hr
      obtain ⟨h, -, rfl⟩ := mem_image.1 hr
      exact mem_filter.2 ⟨hband i h, hdvd i h⟩
    have := card_le_card hsub
    rwa [card_image_of_injective _ (hinj i), card_univ, Fintype.card_fin] at this
  calc K * (padCount x + 1) = ∑ _i : Fin K, (padCount x + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => h i
open scoped Classical in
theorem norm_rowOp_le {q A₀ x: ℝ} (hq: 0 < q) (hq₁: q ≤ 1) (hL: 0 < Real.log x)
    {d : Data K} (hV : 0 < d.bandMass x) {Y d₀ : ℝ} (hY : 0 < Y) (hd₀ : 0 < d₀)
    (s s' : State x d Y d₀) :
    ‖rowOp q A₀ x d Y d₀ s s'‖ ≤
      if RowEdge Y d₀ s.1.1 s.1.2 s'.1.1 s'.1.2 then
        (d.bandMass x)⁻¹ * ((if RawEdge s.1.1 s.1.2 s'.1.1 s'.1.2 then 1 else 0) +
          4 * Real.log x ^ (3 * A₀) / Y)
      else 0 := by
  by_cases h0 : rowOp q A₀ x d Y d₀ s s' = 0
  · rw [h0, norm_zero]
    split_ifs <;> positivity
  have hne := h0
  obtain ⟨hD₁, hD₂, hdvd, hηb, hψ⟩ := rowOp_ne_zero hne
  unfold rowOp at h0
  rw [ite_eq_right_iff, not_forall] at h0
  obtain ⟨hc, h0⟩ := h0
  set D := padProd s.1.2
  set t := det s.1.1 s'.1.1 / D
  have hD0 : (0 : ℝ) < D := hd₀.trans_le hD₁
  have hηa : dyadicBump (lastProd s'.1.2 / Y) ≠ 0 := by
    intro h
    apply h0
    rw [h]
    simp
  have hb := lt_of_dyadicBump_ne_zero hηb
  have ha := lt_of_dyadicBump_ne_zero hηa
  rw [one_lt_div hY, div_lt_iff₀ hY] at hb ha
  have ht : |(t : ℝ)| < 5 * Y := by
    have := abs_lt_of_plateau_ne_zero hψ
    rwa [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at this
  have hedge : RowEdge Y d₀ s.1.1 s.1.2 s'.1.1 s'.1.2 :=
    ⟨hc.1, hc.2.1, hD₁, hD₂, hdvd, ht, hb.1, by linarith, ha.1, by linarith⟩
  rw [ite_eq_left hedge]
  unfold rowOp
  rw [ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hdamp : 0 ≤ ((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
      ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 := by
    have h₁ : (K * (padCount x + 1) : ℝ) ≤ bandCount x d s.1.1.1 := by
      exact_mod_cast le_bandCount s
    have h₂ : (K * (padCount x + 1) : ℝ) ≤ bandCount x d s'.1.1.1 := by
      exact_mod_cast le_bandCount s'
    linarith
  have hreal : |(d.bandMass x)⁻¹ * (d₀ / D) * dyadicBump (lastProd s.1.2 / Y) *
      dyadicBump (lastProd s'.1.2 / Y) * plateau ((t : ℝ) / Y) *
      q ^ (((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
        ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2)| ≤ (d.bandMass x)⁻¹ := by
    have hW : 0 ≤ (d.bandMass x)⁻¹ := inv_nonneg.2 hV.le
    have hdD : d₀ / D ≤ 1 := (div_le_one hD0).2 hD₁
    have hψ0 : 0 ≤ plateau ((t : ℝ) / Y) := smoothTransition.nonneg _
    have hψ1 : plateau ((t : ℝ) / Y) ≤ 1 := smoothTransition.le_one _
    have hq0 := Real.rpow_nonneg hq.le (((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
        ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2)
    have hq1 := Real.rpow_le_one hq.le hq₁ hdamp
    have hb0 := dyadicBump_nonneg (lastProd s.1.2 / Y)
    have hb1 := dyadicBump_le_one (lastProd s.1.2 / Y)
    have ha0 := dyadicBump_nonneg (lastProd s'.1.2 / Y)
    have ha1 := dyadicBump_le_one (lastProd s'.1.2 / Y)
    rw [abs_of_nonneg (by positivity)]
    calc (d.bandMass x)⁻¹ * (d₀ / D) * dyadicBump (lastProd s.1.2 / Y) *
          dyadicBump (lastProd s'.1.2 / Y) * plateau ((t : ℝ) / Y) *
          q ^ (((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
            ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2)
        ≤ (d.bandMass x)⁻¹ * 1 * 1 * 1 * 1 * 1 := by gcongr
      _ = (d.bandMass x)⁻¹ := by ring
  have hkernel : ‖(if t = (lastProd s.1.2 : ℤ) - lastProd s'.1.2 then (1 : ℂ) else 0) -
      arcIntegral A₀ x Y (t - lastProd s.1.2 + lastProd s'.1.2)‖ ≤
        (if RawEdge s.1.1 s.1.2 s'.1.1 s'.1.2 then 1 else 0) + 4 * Real.log x ^ (3 * A₀) / Y := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_arcIntegral_le A₀ hL hY _))
    unfold RawEdge
    split_ifs <;> simp
  exact mul_le_mul hreal hkernel (norm_nonneg _) (inv_nonneg.2 hV.le)
theorem card_det_le {U V: ℝ} (hU: 0 ≤ U) (hV: 0 ≤ V) {P: ℕ × ℕ} (hP: U ≤ P.1)
    (hP0 : 0 < P.1) (hcop : Nat.Coprime P.1 P.2) (D : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    (#{Q ∈ rootBox U V | (D : ℤ) ∣ det P Q ∧ |((det P Q / D : ℤ) : ℝ)| < 5 * Y} : ℝ) ≤
      17 * (10 * Y + 1) := by
  set m := ⌊5 * Y⌋₊
  set F : Finset (ℕ × ℕ) :=
    {Q ∈ rootBox U V | (D : ℤ) ∣ det P Q ∧ |((det P Q / D : ℤ) : ℝ)| < 5 * Y}
  set f : ℕ × ℕ → ℤ × ℕ := fun Q => (det P Q / D, Q.1 / P.1)
  have hmaps : ∀ Q ∈ F,
      f Q ∈ Icc (-(m : ℤ)) m ×ˢ range 17 := by
    intro Q hQ
    obtain ⟨hbox, -, ht⟩ := mem_filter.1 hQ
    have hQ1 := (mem_rootBox_bounds hU hV hbox).2.1
    simp only [f]
    rw [mem_product, mem_Icc, mem_range]
    have habs : (det P Q / D).natAbs ≤ m := by
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact ht.le
    refine ⟨⟨by omega, by omega⟩, Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)⟩
    have : (Q.1 : ℝ) ≤ P.1 * 16 := by linarith
    exact_mod_cast this
  have hinj : Set.InjOn f F := by
    intro Q hQ Q' hQ' hf
    obtain ⟨-, hdvd, -⟩ := mem_filter.1 (mem_coe.1 hQ)
    obtain ⟨-, hdvd', -⟩ := mem_filter.1 (mem_coe.1 hQ')
    have ht : det P Q / D = det P Q' / D := congrArg Prod.fst hf
    have hq : Q.1 / P.1 = Q'.1 / P.1 := congrArg Prod.snd hf
    have hdet : det P Q = det P Q' := by
      rw [← Int.mul_ediv_cancel' hdvd, ← Int.mul_ediv_cancel' hdvd', ht]
    unfold det at hdet
    have hdvd₁ : (P.1 : ℤ) ∣ P.2 * ((Q.1 : ℤ) - Q'.1) := ⟨Q.2 - Q'.2, by linear_combination -hdet⟩
    have hdvd₂ : (P.1 : ℤ) ∣ (Q.1 : ℤ) - Q'.1 :=
      (Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast hcop)).dvd_of_dvd_mul_left hdvd₁
    have h₁ : Q.1 = Q'.1 := by
      have e₁ := Nat.div_add_mod Q.1 P.1
      have e₂ := Nat.div_add_mod Q'.1 P.1
      have hm₁ := Nat.mod_lt Q.1 hP0
      have hm₂ := Nat.mod_lt Q'.1 hP0
      obtain ⟨w, hw⟩ := hdvd₂
      have hw' : ((Q.1 % P.1 : ℕ) : ℤ) - (Q'.1 % P.1 : ℕ) = P.1 * w := by
        rw [← hw, hq] at *
        push_cast
        omega
      have : w = 0 := by
        by_contra hw0
        have : (P.1 : ℤ) ≤ |(P.1 : ℤ) * w| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hw0)
        rw [← hw'] at this
        have h₁ : ((Q.1 % P.1 : ℕ) : ℤ) < P.1 := by exact_mod_cast hm₁
        have h₂ : ((Q'.1 % P.1 : ℕ) : ℤ) < P.1 := by exact_mod_cast hm₂
        have h₃ : |((Q.1 % P.1 : ℕ) : ℤ) - (Q'.1 % P.1 : ℕ)| < P.1 :=
          abs_sub_lt_iff.2 ⟨by linarith [Int.natCast_nonneg (Q'.1 % P.1)],
            by linarith [Int.natCast_nonneg (Q.1 % P.1)]⟩
        linarith
      rw [this, mul_zero] at hw
      omega
    have h₂ : Q.2 = Q'.2 := by
      rw [h₁] at hdet
      have : (P.1 : ℤ) * Q.2 = P.1 * Q'.2 := by linarith
      exact_mod_cast mul_left_cancel₀ (by positivity : (P.1 : ℤ) ≠ 0) this
    exact Prod.ext h₁ h₂
  have hm : (m : ℝ) ≤ 5 * Y := Nat.floor_le (by positivity)
  calc (F.card : ℝ)
      ≤ ((Icc (-(m : ℤ)) m ×ˢ range 17).card : ℝ) := by
        exact_mod_cast card_le_card_of_injOn f hmaps hinj
    _ = (2 * m + 1) * 17 := by
        rw [card_product, card_range, Int.card_Icc]
        push_cast
        rw [show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega]
        push_cast
        ring
    _ ≤ 17 * (10 * Y + 1) := by linarith
theorem card_primeFactors_le_log {n: ℕ} (hn: n ≠ 0): n.primeFactors.card ≤ Nat.log 2 n := by
  refine Nat.le_log_of_pow_le one_lt_two ?_
  calc 2 ^ n.primeFactors.card ≤ ∏ r ∈ n.primeFactors, r :=
        pow_card_le_prod _ _ _ fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
theorem card_lists_dvd_le {x: ℝ} {d: Data K} {J: ℕ} (p: Lists K J) {n: ℕ} (hn: n ≠ 0) :
    #{p' ∈ lists x d J | (∀ i (h : Fin J), p' i h.castSucc = p i h.castSucc) ∧
      ∀ i, p' i (Fin.last J) ∣ n} ≤ Nat.log 2 n ^ K := by
  set F : Finset (Lists K J) :=
    {p' ∈ lists x d J | (∀ i (h : Fin J), p' i h.castSucc = p i h.castSucc) ∧
      ∀ i, p' i (Fin.last J) ∣ n}
  set f : Lists K J → Fin K → ℕ := fun p' i => p' i (Fin.last J)
  have hmaps : ∀ p' ∈ F, f p' ∈ Fintype.piFinset fun _ : Fin K => n.primeFactors := by
    intro p' hp'
    obtain ⟨hl, -, hdvd⟩ := mem_filter.1 hp'
    refine Fintype.mem_piFinset.2 fun i => Nat.mem_primeFactors.2 ⟨?_, hdvd i, hn⟩
    exact (mem_filter.1 (lists_slot_mem_band hl i _)).2
  have hinj : Set.InjOn f F := by
    intro p₁ hp₁ p₂ hp₂ hf
    obtain ⟨-, h₁, -⟩ := mem_filter.1 (mem_coe.1 hp₁)
    obtain ⟨-, h₂, -⟩ := mem_filter.1 (mem_coe.1 hp₂)
    funext i h
    refine Fin.lastCases ?_ (fun h => ?_) h
    · exact congrFun hf i
    · rw [h₁, h₂]
  calc _ ≤ (Fintype.piFinset fun _ : Fin K => n.primeFactors).card :=
        card_le_card_of_injOn f hmaps hinj
    _ = n.primeFactors.card ^ K := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    _ ≤ Nat.log 2 n ^ K := Nat.pow_le_pow_left (card_primeFactors_le_log hn) K
theorem dvd_sub_det_mul_rootC {P Q: ℕ × ℕ} (hP0: 0 < P.1) (hcop: Nat.Coprime P.1 P.2) :
    (P.1 : ℤ) ∣ Q.1 - det P Q * rootC P.1 P.2 := by
  obtain ⟨w, hw⟩ := RootResidue.dvd_rootC_mul_add_one hP0 hcop
  refine ⟨Q.1 * w - Q.2 * rootC P.1 P.2, ?_⟩
  have hw' : ((rootC P.1 P.2 : ℕ) : ℤ) * P.2 + 1 = P.1 * w := by exact_mod_cast hw
  unfold det
  linear_combination (Q.1 : ℤ) * hw'
theorem card_pairs_le {U V: ℝ} (hU: 0 < U) (hV: 0 ≤ V) (G a: ℕ) (z: ℤ)
    (B : ℕ × ℕ → Prop) [DecidablePred B] :
    #{PQ ∈ rootBox U V ×ˢ rootBox U V | (G : ℤ) ∣ PQ.1.1 ∧ (a : ℤ) ∣ PQ.2.1 ∧
        det PQ.1 PQ.2 = z ∧ B PQ.1} ≤
      ∑ k ∈ range 17, #{P ∈ rootBox U V | ((G : ℤ) ∣ P.1 ∧
        (a : ℤ) ∣ z * rootC P.1 P.2 + ((k : ℤ) - ⌊(z : ℝ) * rootRatio P⌋) * P.1) ∧ B P} := by
  set Φ : ℕ → ℕ × ℕ → Prop := fun k P => ((G : ℤ) ∣ P.1 ∧
    (a : ℤ) ∣ z * rootC P.1 P.2 + ((k : ℤ) - ⌊(z : ℝ) * rootRatio P⌋) * P.1) ∧ B P
  set k : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun PQ =>
    (((PQ.2.1 : ℤ) - z * rootC PQ.1.1 PQ.1.2) / PQ.1.1 + ⌊(z : ℝ) * rootRatio PQ.1⌋).toNat
  set f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun PQ => (PQ.1, k PQ)
  set F : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    {PQ ∈ rootBox U V ×ˢ rootBox U V | (G : ℤ) ∣ PQ.1.1 ∧ (a : ℤ) ∣ PQ.2.1 ∧
      det PQ.1 PQ.2 = z ∧ B PQ.1}
  set T := (rootBox U V ×ˢ range 17).filter fun Pk => Φ Pk.2 Pk.1
  have hkey : ∀ PQ ∈ F,
      ((k PQ : ℕ) : ℤ) = ((PQ.2.1 : ℤ) - z * rootC PQ.1.1 PQ.1.2) / PQ.1.1 +
        ⌊(z : ℝ) * rootRatio PQ.1⌋ ∧ k PQ < 17 ∧
      (PQ.2.1 : ℤ) =
        z * rootC PQ.1.1 PQ.1.2 + ((k PQ : ℤ) - ⌊(z : ℝ) * rootRatio PQ.1⌋) * PQ.1.1 := by
    intro PQ hPQ
    obtain ⟨hmem, -, -, hz, -⟩ := mem_filter.1 hPQ
    obtain ⟨hP, hQ⟩ := mem_product.1 hmem
    obtain ⟨hP1, -, -, -, hcop⟩ := mem_rootBox_bounds hU.le hV hP
    obtain ⟨hQ1, hQ16, -, -, -⟩ := mem_rootBox_bounds hU.le hV hQ
    have hP0 : 0 < PQ.1.1 := by exact_mod_cast hU.trans_le hP1
    have hP0' : (0 : ℝ) < PQ.1.1 := by exact_mod_cast hP0
    set z₁ := ((PQ.2.1 : ℤ) - z * rootC PQ.1.1 PQ.1.2) / PQ.1.1
    have hdvd := dvd_sub_det_mul_rootC (Q := PQ.2) hP0 hcop
    rw [hz] at hdvd
    have hQ : (PQ.2.1 : ℤ) = z * rootC PQ.1.1 PQ.1.2 + z₁ * PQ.1.1 := by
      have := Int.ediv_mul_cancel hdvd
      linarith
    have hQr : (PQ.2.1 : ℝ) / PQ.1.1 = z * rootRatio PQ.1 + z₁ := by
      rw [rootRatio_eq]
      have : (PQ.2.1 : ℝ) = z * rootC PQ.1.1 PQ.1.2 + z₁ * PQ.1.1 := by exact_mod_cast hQ
      rw [this]
      field_simp
    have hlo : 0 < (PQ.2.1 : ℝ) / PQ.1.1 := div_pos (by linarith) hP0'
    have hhi : (PQ.2.1 : ℝ) / PQ.1.1 ≤ 16 := by
      rw [div_le_iff₀ hP0']
      linarith
    have hfl := Int.floor_le ((z : ℝ) * rootRatio PQ.1)
    have hfl' := Int.lt_floor_add_one ((z : ℝ) * rootRatio PQ.1)
    have h0 : 0 ≤ z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ := by
      have : (-1 : ℝ) < z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ := by linarith
      have : (-1 : ℤ) < z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ := by exact_mod_cast this
      omega
    have h16 : z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ ≤ 16 := by
      have : ((z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ : ℤ) : ℝ) ≤ 16 := by push_cast; linarith
      exact_mod_cast this
    have hk : ((k PQ : ℕ) : ℤ) = z₁ + ⌊(z : ℝ) * rootRatio PQ.1⌋ := Int.toNat_of_nonneg h0
    refine ⟨hk, by omega, ?_⟩
    rw [hk, hQ]
    ring
  have hmaps : ∀ PQ ∈ F, f PQ ∈ T := by
    intro PQ hPQ
    obtain ⟨-, hk17, hQ⟩ := hkey PQ hPQ
    obtain ⟨hmem, hG, ha, -, hB⟩ := mem_filter.1 hPQ
    refine mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 hmem).1, mem_range.2 hk17⟩, ⟨hG, ?_⟩, hB⟩
    rw [← hQ]
    exact ha
  have hinj : Set.InjOn f F := by
    intro PQ hPQ PQ' hPQ' hf
    have hP : PQ.1 = PQ'.1 := (Prod.ext_iff.1 hf).1
    have hk : k PQ = k PQ' := (Prod.ext_iff.1 hf).2
    obtain ⟨-, -, hQ⟩ := hkey PQ hPQ
    obtain ⟨-, -, hQ'⟩ := hkey PQ' hPQ'
    obtain ⟨hmem, -, -, hz, -⟩ := mem_filter.1 (mem_coe.1 hPQ)
    obtain ⟨-, -, -, hz', -⟩ := mem_filter.1 (mem_coe.1 hPQ')
    have hP0 : 0 < PQ.1.1 := by
      have := (mem_rootBox_bounds hU.le hV (mem_product.1 hmem).1).1
      exact_mod_cast hU.trans_le this
    have h₁ : PQ.2.1 = PQ'.2.1 := by
      rw [← hP, ← hk] at hQ'
      exact_mod_cast hQ.trans hQ'.symm
    have h₂ : PQ.2.2 = PQ'.2.2 := by
      unfold det at hz hz'
      rw [← hP, ← h₁] at hz'
      have : (PQ.1.1 : ℤ) * PQ.2.2 = PQ.1.1 * PQ'.2.2 := by linarith
      exact_mod_cast mul_left_cancel₀ (by positivity : (PQ.1.1 : ℤ) ≠ 0) this
    exact Prod.ext hP (Prod.ext h₁ h₂)
  have hT : T.card = ∑ k ∈ range 17, #{P ∈ rootBox U V | Φ k P} := by
    rw [card_filter, sum_product, sum_comm]
    exact sum_congr rfl fun k _ => (card_filter _ _).symm
  exact (card_le_card_of_injOn f hmaps hinj).trans hT.le
theorem squarefree_prod_of_injective {ι: Type*} [Fintype ι] {f: ι → ℕ}
    (hf : Function.Injective f) (hp : ∀ i, (f i).Prime) : Squarefree (∏ i, f i) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
    fun i _ => (hp i).prime.squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hp i) (hp j)).2 (hf.ne hij))
theorem squarefree_listProd_mul_lastProd {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {J : ℕ}
    {p p' : Lists K J} (hp : p ∈ lists x d J) (hp' : p' ∈ lists x d J)
    (hban : ∀ i i' h', p' i (Fin.last J) ≠ p i' h') :
    Squarefree (listProd p * lastProd p') := by
  set f : (Fin K × Fin (J + 1)) ⊕ Fin K → ℕ :=
    Sum.elim (fun ih => p ih.1 ih.2) fun i => p' i (Fin.last J)
  have hf : Function.Injective f := by
    have hinj := label_injective hdisj (fun i h => lists_slot_mem_band hp i h)
      (lists_group_injective hp)
    rintro (⟨i, h⟩ | i) (⟨i', h'⟩ | i') heq
    · exact congrArg Sum.inl (hinj heq)
    · exact absurd heq.symm (hban i' i h)
    · exact absurd heq (hban i i' h')
    · simp only [f, Sum.elim_inr] at heq
      by_contra hne
      have hii : i ≠ i' := fun h => hne (congrArg Sum.inr h)
      exact disjoint_left.1 (hdisj i i' hii) (lists_slot_mem_band hp' i _)
        (heq ▸ lists_slot_mem_band hp' i' _)
  have hprime : ∀ e, (f e).Prime := by
    rintro (⟨i, h⟩ | i)
    · exact (mem_filter.1 (lists_slot_mem_band hp i h)).2
    · exact (mem_filter.1 (lists_slot_mem_band hp' i _)).2
  have := squarefree_prod_of_injective hf hprime
  rwa [Fintype.prod_sum_type, Fintype.prod_prod_type] at this
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real
open scoped Matrix
variable {K: ℕ}
theorem mem_positions_bounds {d: Data K} {Y d₀: ℝ} (hU: 0 ≤ d₀ * Y * d.Hm) {P: ℕ × ℕ}
    (hP : P ∈ positions d Y d₀) :
    d₀ * Y * d.Hm ≤ P.1 ∧ (P.1 : ℝ) ≤ 16 * (d₀ * Y * d.Hm) ∧ Nat.Coprime P.1 P.2 := by
  unfold positions at hP
  rw [mem_filter, mem_product, mem_Icc] at hP
  exact ⟨Nat.ceil_le.1 hP.1.1.1, (Nat.le_floor_iff (by positivity)).1 hP.1.1.2, hP.2⟩
theorem listProd_le_exp {C CX alo ahi g x: ℝ} {d: Data K} {Y d₀: ℝ}
    (hd : Admissible C CX alo ahi g x d) (hahi : ahi < 1 / 5) (hL : 1 ≤ Real.log x)
    (t : State x d Y d₀) :
    (listProd t.1.2 : ℝ) ≤ Real.exp (4 * K * Real.log x ^ (1 / 2 : ℝ)) := by
  obtain ⟨-, hband, -, -⟩ := state_props t
  set L := Real.log x
  set J := padCount x
  have hlabel : ∀ i h, (t.1.2 i h : ℝ) ≤ Real.exp (2 * L ^ ahi) := by
    intro i h
    have h₁ := Real.rpow_le_rpow_of_exponent_le hL (hd.window i).2
    exact (le_exp_of_mem_band (hband i h)).trans (Real.exp_le_exp.2 (by linarith))
  have hJ : (J : ℝ) + 1 ≤ 2 * L ^ (1 / 100 : ℝ) := by
    have h₁ : (J : ℝ) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h₂ : 1 ≤ L ^ (1 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
    linarith
  have hexp : L ^ (1 / 100 : ℝ) * L ^ ahi ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLa : 0 ≤ L ^ ahi := by positivity
  have hJa : ((J : ℝ) + 1) * L ^ ahi ≤ 2 * L ^ (1 / 2 : ℝ) := by nlinarith
  unfold listProd
  push_cast
  calc ∏ i, ∏ h, (t.1.2 i h : ℝ) ≤ ∏ _i : Fin K, ∏ _h : Fin (J + 1), Real.exp (2 * L ^ ahi) :=
        prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hlabel i h
    _ = Real.exp (K * ((J + 1 : ℕ) * (2 * L ^ ahi))) := by
        rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * K * L ^ (1 / 2 : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        push_cast
        nlinarith
theorem eventually_pairing_of_moment {q C CX alo ahi g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ E : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖detMoment q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
          2 ^ k * 2 ^ j * d.X * Real.log x ^ (-(E * (2 * momentPower x : ℕ))) →
        ‖pairing q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
          C₀ * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (4 * C - E) := by
  refine ⟨21 * 64 * 8721 * Real.exp (4 * K), ?_⟩
  filter_upwards [eventually_band_disjoint hg, eventually_not_dvd_of_isRough hahi,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hE1 hE2 hL hx1 d hd j k hmom
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hE1 _ _ (hd.gap i j h)
    · exact (hE1 _ _ (hd.gap j i h)).symm
  have hrough : ∀ i, ∀ p ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m :=
    fun i => hE2 (d.a i) (hd.window i).2
  have hγ : 0 < d.γ := (Real.rpow_pos_of_pos hL0 _).trans_le hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx1 hγ.le).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx1 hγ.le).trans hd.Hn_ge
  set Y : ℝ := 2 ^ j with hY
  set d₀ : ℝ := 2 ^ k with hd₀
  have hY0 : 0 < Y := by positivity
  have hd₀0 : 0 < d₀ := by positivity
  set H := d₀ * Y with hH
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ one_le_two)
  set U := d₀ * Y * d.Hm with hU
  have hU0 : 0 < U := by positivity
  set Z : ℝ := 2 ^ k * 2 ^ j * d.X with hZ
  have hZU : Z = d₀ * Y * d.Hm * d.Hn := by
    rw [hZ, Data.X]
    ring
  have hZ0 : 0 < Z := by
    rw [hZU]
    positivity
  set C₀ := 21 * 64 * 8721 * Real.exp (4 * K) with hC₀
  obtain ⟨R, hR⟩ : ∃ R, momentPower x = R + 1 := by
    have : 0 < momentPower x := Nat.ceil_pos.2 (by positivity)
    exact ⟨momentPower x - 1, by omega⟩
  have hLR : L ^ (1 / 2 : ℝ) ≤ 2 * (R + 1) := by
    have h₁ : L ^ (1 / 2 : ℝ) / 2 ≤ (momentPower x : ℝ) := Nat.le_ceil _
    rw [hR] at h₁
    push_cast at h₁
    linarith
  by_cases hT : ∃ t t' : State x d Y d₀, rowOp q A₀ x d Y d₀ t t' ≠ 0
  swap
  · have hA : edgeOp q A₀ x d Y d₀ = 0 := by
      ext s s'
      by_contra h
      obtain ⟨t, t', -, -, h'⟩ := exists_rowOp_ne_zero h
      exact hT ⟨t, t', h'⟩
    rw [pairing, hA, Matrix.zero_mulVec]
    simp only [stateInner, Pi.zero_apply, mul_zero, sum_const_zero, norm_zero]
    positivity
  obtain ⟨t, t', ht⟩ := hT
  have hHexp : H ≤ Real.exp (8 * K * (R + 1)) := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H ≤ listProd t.1.2 := le_listProd_of_rowOp_ne_zero hY0 ht
      _ ≤ Real.exp (4 * K * L ^ (1 / 2 : ℝ)) := listProd_le_exp hd hahi hL t
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  set N := ⌊17 * (512 * H + 1)⌋₊ with hN
  set σ := L ^ (4 * C) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hpos : ∀ s : State x d Y d₀, U ≤ s.1.1.1 := fun s =>
    (mem_positions_bounds hU0.le (state_props s).1).1
  have hA : ∀ s s', edgeOp q A₀ x d Y d₀ s s' ≠ 0 →
      |slopeCell (U ^ 2 / H) s.1.1 - slopeCell (U ^ 2 / H) s'.1.1| ≤ ((10 : ℕ) : ℤ) := by
    intro s s' h
    obtain ⟨u, u', hu, hu', h'⟩ := exists_rowOp_ne_zero h
    have hdet := abs_det_lt_of_rowOp_ne_zero hY0 h'
    rw [hu, hu'] at hdet
    exact_mod_cast abs_slopeCell_sub_le hU0 (by positivity) (hpos s) (hpos s') hdet.le
  have hcellN : ∀ c, ((univ.image fun s : State x d Y d₀ => s.1.1).filter
      fun P => slopeCell (U ^ 2 / H) P = c).card ≤ N := by
    intro c
    refine (card_le_card (filter_subset_filter _ fun P hP => ?_)).trans
      (Nat.le_floor (card_slopeCell_le hU0 (by positivity) (positions d Y d₀)
        (fun P hP => mem_positions_bounds hU0.le hP) c))
    obtain ⟨s, -, rfl⟩ := mem_image.1 hP
    exact (state_props s).1
  have hcells := norm_pow_le_of_cells (edgeOp q A₀ x d Y d₀) (fun s => s.1.1)
    (slopeCell (U ^ 2 / H)) (endVec x d Y d₀) hσ0 R hA
    (fun s s' h => endVec_eq_of_pos_eq hd hdisj hrough (by linarith) h) hcellN
    (fun s => norm_endVec_sq_le hd hL0 s)
  set m := stateMass x d with hm
  have hm0 : 0 ≤ m := stateMass_nonneg x d
  set P := ‖star (endVec x d Y d₀) ⬝ᵥ (edgeOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)‖ with hP
  set S := sqNorm (endVec x d Y d₀) with hS
  set ρ := ∑ s : State x d Y d₀, ∑ s' : State x d Y d₀, if s.1.1 = s'.1.1 then
    ((edgeOp q A₀ x d Y d₀ * (edgeOp q A₀ x d Y d₀)ᴴ) ^ (R + 1)) s s' else 0 with hρ
  have hpair : ‖pairing q A₀ x d Y d₀‖ = m * P := by
    rw [hP, ← Real.norm_of_nonneg hm0, ← Complex.norm_real, ← norm_mul]
    rfl
  have hmoment : ‖detMoment q A₀ x d Y d₀‖ = m * ‖ρ‖ := by
    have h₁ : detMoment q A₀ x d Y d₀ = (m : ℂ) * ρ := by
      unfold detMoment
      rw [hR]
    rw [h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0]
  set n := 2 * (R + 1) with hn
  have hn0 : n ≠ 0 := by omega
  have hmom' : m * ‖ρ‖ ≤ Z * L ^ (-(E * (n : ℝ))) := by
    rw [← hmoment]
    rw [hR] at hmom
    exact hmom
  have hS' : m * S ≤ 64 * σ * Z := by
    rw [hZU]
    exact stateMass_mul_sqNorm_endVec_le hd hdisj hHm hHn (by positivity) hσ0
      fun s => norm_endVec_sq_le hd hL0 s
  have hNH : (N : ℝ) ≤ 8721 * Real.exp (8 * K * (R + 1)) := by
    have h₁ : (N : ℝ) ≤ 17 * (512 * H + 1) := Nat.floor_le (by positivity)
    linarith
  have hrpow : σ ^ n * L ^ (-(E * (n : ℝ))) = (L ^ (4 * C - E)) ^ n := by
    rw [hσ, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le,
      ← Real.rpow_add hL0]
    congr 1
    ring
  have hnum : (21 : ℝ) ^ (R + 1) * 64 ^ (2 * R + 1) * N ≤ C₀ ^ n := by
    have h₁ : (21 : ℝ) ^ (R + 1) ≤ 21 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₂ : (64 : ℝ) ^ (2 * R + 1) ≤ 64 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₃ : (N : ℝ) ≤ 8721 ^ n * Real.exp (4 * K) ^ n := by
      have h₄ : (8721 : ℝ) ≤ 8721 ^ n := le_self_pow₀ (by norm_num) hn0
      have h₅ : Real.exp (8 * K * (R + 1)) = Real.exp (4 * K) ^ n := by
        rw [← Real.exp_nat_mul, hn]
        push_cast
        ring_nf
      rw [← h₅]
      exact hNH.trans (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le)
    rw [hC₀, mul_pow, mul_pow, mul_pow]
    calc (21 : ℝ) ^ (R + 1) * 64 ^ (2 * R + 1) * N
        ≤ 21 ^ n * 64 ^ n * (8721 ^ n * Real.exp (4 * K) ^ n) :=
          mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃ (Nat.cast_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hP0 : 0 ≤ P := norm_nonneg _
  have hS0 : 0 ≤ S := sqNorm_nonneg _
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hNσ : 0 ≤ (N : ℝ) * σ := mul_nonneg (Nat.cast_nonneg _) hσ0
  have hσZ : 0 ≤ 64 * σ * Z := mul_nonneg (mul_nonneg (by norm_num) hσ0) hZ0.le
  rw [hpair]
  refine le_of_pow_le_pow_left₀ hn0
    (mul_nonneg (mul_nonneg (by positivity) hZ0.le) (by positivity)) ?_
  calc (m * P) ^ n = m ^ n * P ^ n := mul_pow _ _ _
    _ ≤ m ^ n * ((2 * ((10 : ℕ) : ℝ) + 1) ^ (R + 1) * S ^ (2 * R + 1) * (N * σ) * ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hcells (pow_nonneg hm0 _)
    _ = 21 ^ (R + 1) * (m * S) ^ (2 * R + 1) * (N * σ) * (m * ‖ρ‖) := by
        rw [hn]
        push_cast
        ring
    _ ≤ 21 ^ (R + 1) * (64 * σ * Z) ^ (2 * R + 1) * (N * σ) * (Z * L ^ (-(E * (n : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hm0 hS0) hS' _) (by positivity)) hNσ) hmom'
          (mul_nonneg hm0 hρ0) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hσZ _)) hNσ)
    _ = (21 ^ (R + 1) * 64 ^ (2 * R + 1) * N) * (σ ^ n * L ^ (-(E * (n : ℝ)))) * Z ^ n := by
        rw [hn]
        ring
    _ ≤ C₀ ^ n * (σ ^ n * L ^ (-(E * (n : ℝ)))) * Z ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum
          (mul_nonneg (pow_nonneg hσ0 _) (by positivity))) (pow_nonneg hZ0.le _)
    _ = (C₀ * Z * L ^ (4 * C - E)) ^ n := by
        rw [hrpow]
        ring
end Erdos408.OneSided
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem omissionChoices_card_eq_number (F: FixedData) (P: PrimeGroups) (J: ℕ) :
    Fintype.card (OmissionChoices P (J + F.ell) F.ell) = omissionNumber F P J := by
  rw [omissionChoices_card, omissionNumber]
theorem fixedContextOmissionRowCost_le (A: Model F P J m) (r: MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (πB : P.BigPermutations (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell)
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            fixedContextRowCost A r n theta i v u s
              (combinePermutations P πB πS.1) τ S ≤
      (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  let C : ℝ := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
    P.memoryWeight r.v s *
      ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup)
  have hterm (πS : OmissionSmallFiber P J F.ell O)
      (τ : P.Permutations (J + F.ell)) :
      fixedContextRowCost A r n theta i v u s
        (combinePermutations P πB πS.1) τ S ≤ C := by
    simpa [C] using fixedContextRowCost_le A r n theta i v u s
      (combinePermutations P πB πS.1) τ S hVlo hVpos htilted htiltedSum
      Cprom Csmall0 hCprom hCsmall0
  simpa [C] using omissionSmallFiberAverage_le P J F.ell O πB
    (fun π τ => fixedContextRowCost A r n theta i v u s π τ S) C hterm
theorem fixedContextOmissionColumnCost_le (A: Model F P J m) (r: MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (t : P.MemoryState (J + F.ell)) (πB : P.BigPermutations (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell)
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ π : P.Permutations (J + F.ell),
          ∑ τS : OmissionSmallFiber P J F.ell O,
            fixedContextColumnCost A r n theta i v u t π
              (combinePermutations P πB τS.1) S ≤
      (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryMass F J n t * P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  let C : ℝ := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
    P.memoryMass F J n t * P.memoryWeight r.v t *
      ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
        (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup)
  have hterm (τS : OmissionSmallFiber P J F.ell O)
      (π : P.Permutations (J + F.ell)) :
      fixedContextColumnCost A r n theta i v u t π
        (combinePermutations P πB τS.1) S ≤ C := by
    simpa [C] using fixedContextColumnCost_le A r n theta i v u t π
      (combinePermutations P πB τS.1) S hVlo hVhi htilted htiltedSum
      Cprom Csmall0 hCprom hCsmall0
  simpa [C] using omissionSmallFiberTargetAverage_le P J F.ell O πB
    (fun π τ => fixedContextColumnCost A r n theta i v u t π τ S) C hterm
def omittedChoiceProduct {P: PrimeGroups} {M ell: ℕ} (a: P.Labels M)
    (O : OmissionChoices P M ell) : ℕ :=
  omittedPrimeProduct a (fun g => (O g).val)
def omittedChoiceProductReal {P: PrimeGroups} {M ell: ℕ} (a: P.Labels M)
    (O : OmissionChoices P M ell) : ℝ :=
  ∏ g : P.SmallGroup, ∏ i ∈ (O g).val, (a g.val i).val
theorem omittedChoiceProduct_unfold {P: PrimeGroups} {M ell: ℕ}
    (a : P.Labels M) (O : OmissionChoices P M ell) :
    omittedChoiceProduct a O =
      ∏ g : P.SmallGroup, ∏ i ∈ (O g).val, (a g.val i).val := by
  classical
  unfold omittedChoiceProduct omittedPrimeProduct omittedSlots
  rw [Finset.prod_sigma]
  rfl
theorem omittedChoiceProductReal_eq_cast {P: PrimeGroups} {M ell: ℕ}
    (a : P.Labels M) (O : OmissionChoices P M ell) :
    omittedChoiceProductReal a O = (omittedChoiceProduct a O : ℝ) := by
  rw [omittedChoiceProduct_unfold]
  simp [omittedChoiceProductReal, Nat.cast_prod]
theorem real_exp_nat_pow (x: ℝ) (n: ℕ) :
    Real.exp x ^ n = Real.exp (x * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add, Nat.cast_succ]
      ring_nf
theorem omittedChoiceProductReal_le_exp {F: FixedData} {P: PrimeGroups}
    {J : ℕ} {x : ℝ} (hAdm : P.Admissible F x)
    (a : P.Labels (J + F.ell)) (O : OmissionChoices P (J + F.ell) F.ell) :
    omittedChoiceProductReal a O ≤
      Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b) := by
  classical
  let B : ℝ := Real.exp ((L x) ^ F.b)
  have hprime (g : P.SmallGroup) (i : Fin (J + F.ell)) :
      ((a g.val i).val : ℝ) ≤ B := by
    have hrange := hAdm.2.2.2.2.2 g.val (a g.val i).val (a g.val i).property
    have hrange' : Real.exp ((L x) ^ F.a) ≤ (a g.val i).val ∧
        (a g.val i).val ≤ Real.exp ((L x) ^ F.b) := by
      simpa [g.property] using hrange
    simpa [B] using hrange'.2
  have hgroup (g : P.SmallGroup) :
      (∏ i ∈ (O g).val, ((a g.val i).val : ℝ)) ≤ B ^ F.ell := by
    calc
      _ ≤ ∏ i ∈ (O g).val, B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Nat.cast_nonneg _
        · intro i hi
          exact hprime g i
      _ = B ^ (O g).val.card := by simp
      _ = B ^ F.ell := by rw [(O g).property]
  calc
    _ ≤ ∏ g : P.SmallGroup, B ^ F.ell := by
      apply Finset.prod_le_prod₀
      · intro g hg
        positivity
      · intro g hg
        exact hgroup g
    _ = B ^ (F.ell * P.smallGroups.card) := by
      rw [Finset.prod_const, Finset.card_univ]
      rw [pow_mul]
      congr 1
      have hsmall : Fintype.card P.SmallGroup = P.smallGroups.card := by
        simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using
          (Fintype.card_subtype (fun g : P.Group => P.big g = false))
      exact hsmall
    _ = Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b) := by
      dsimp [B]
      rw [real_exp_nat_pow]
      congr 1
      push_cast
      ring
theorem const_log_mul_rpow_lt {C alpha beta: ℝ} (hC: 0 < C) (hαβ: alpha < beta) :
    ∀ᶠ y : ℝ in atTop, C * Real.log y * y ^ alpha < y ^ beta := by
  let delta : ℝ := (beta - alpha) / 2
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hpow : Tendsto (fun y : ℝ => y ^ delta) atTop atTop := tendsto_rpow_atTop hdelta
  have hlarge : ∀ᶠ y : ℝ in atTop, C / delta < y ^ delta :=
    hpow.eventually_gt_atTop (C / delta)
  have hypos : ∀ᶠ y : ℝ in atTop, 0 < y := eventually_gt_atTop (0 : ℝ)
  filter_upwards [hlarge, hypos] with y hlarge hy
  have hlog : delta * Real.log y ≤ y ^ delta := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy delta)
    rw [Real.log_rpow hy] at h
    linarith
  have hCdelta : 0 < C / delta := div_pos hC hdelta
  have hmain : C * Real.log y < y ^ (beta - alpha) := by
    have hupper : C * Real.log y ≤ (C / delta) * y ^ delta := by
      calc
        _ = (C / delta) * (delta * Real.log y) := by
          field_simp [ne_of_gt hdelta]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hCdelta.le
    have hsq := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hy delta)
    calc
      _ ≤ (C / delta) * y ^ delta := hupper
      _ < y ^ delta * y ^ delta := hsq
      _ = y ^ (beta - alpha) := by
        calc
          _ = y ^ (delta + delta) := (Real.rpow_add hy delta delta).symm
          _ = y ^ (beta - alpha) := by
            rw [show delta + delta = beta - alpha by dsimp [delta]; ring]
  calc
    _ < y ^ (beta - alpha) * y ^ alpha :=
      mul_lt_mul_of_pos_right hmain (Real.rpow_pos_of_pos hy alpha)
    _ = y ^ beta := by
      calc
        _ = y ^ ((beta - alpha) + alpha) := (Real.rpow_add hy (beta - alpha) alpha).symm
        _ = y ^ beta := by congr 1; ring
theorem rpow_lt_exp_rpow_eventually {C beta: ℝ} (hbeta: 0 < beta) :
    ∀ᶠ y : ℝ in atTop, y ^ C < Real.exp (y ^ beta) := by
  let C' : ℝ := max 1 C
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog := const_log_mul_rpow_lt hC' (show 0 < beta by exact hbeta)
  have hlog' : ∀ᶠ y : ℝ in atTop, C' * Real.log y < y ^ beta := by
    filter_upwards [hlog] with y hy
    simpa using hy
  have hy : ∀ᶠ y : ℝ in atTop, 1 < y := eventually_gt_atTop (1 : ℝ)
  filter_upwards [hlog', hy] with y hlogy hy
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hpow : y ^ C ≤ y ^ C' :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hy) (le_max_right _ _)
  have hpowExp : y ^ C' < Real.exp (y ^ beta) := by
    rw [Real.rpow_def_of_pos hypos C']
    apply Real.exp_lt_exp.mpr
    nlinarith [hlogy]
  exact hpow.trans_lt hpowExp
theorem not_dvd_int_of_natAbs_lt {p: ℕ} (k: ℤ) (hk0: k ≠ 0)
    (hlt : k.natAbs < p) : ¬ (p : ℤ) ∣ k := by
  intro hdiv
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hk0
  have hle' : p ≤ k.natAbs := by simpa using hle
  omega
theorem not_dvd_bigPrime_of_small_k {x: ℝ} (C₂: ℝ) {p: ℕ} (k: ℤ)
    (hk0 : k ≠ 0) (hK : (|k| : ℝ) ≤ (L x) ^ C₂)
    (hlarge : (L x) ^ C₂ < (p : ℝ)) : ¬ (p : ℤ) ∣ k := by
  have hAbsCast : (k.natAbs : ℝ) = (|k| : ℝ) := by
    calc
      _ = ((k.natAbs : ℤ) : ℝ) := by
        symm
        exact Int.cast_natCast _
      _ = ((|k| : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs k)
      _ = _ := by rw [Int.cast_abs]
  have hnatAbsLt : (k.natAbs : ℝ) < (p : ℝ) := by
    rw [hAbsCast]
    exact lt_of_le_of_lt hK hlarge
  exact not_dvd_int_of_natAbs_lt k hk0 (by exact_mod_cast hnatAbsLt)
theorem bigPrime_gt_logpow_eventually (F: FixedData) (C₂: ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
        (L x) ^ C₂ < (p.val : ℝ) := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hPow := rpow_lt_exp_rpow_eventually (C := C₂) hc
  have hEv : ∀ᶠ x : ℝ in atTop, (L x) ^ C₂ < Real.exp ((L x) ^ F.c) :=
    Real.tendsto_log_atTop.eventually hPow
  rcases Filter.eventually_atTop.1 hEv with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx P hAdm g p
  have hbase := hx₀ x hx
  have hrange := hAdm.2.2.2.2.2 g.val p.val p.property
  have hbig : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
    simpa [g.property] using hrange
  exact hbase.trans_le hbig.1
theorem bigPrime_not_dvd_k_of_bound {x C₂: ℝ}
    (P : PrimeGroups) (g : P.BigGroup)
    (p : P.Prime g.val) (k : ℤ) (hk : 0 < |k|)
    (hK : (|k| : ℝ) ≤ (L x) ^ C₂)
    (hlarge : (L x) ^ C₂ < (p.val : ℝ)) : ¬ (p.val : ℤ) ∣ k := by
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
  exact not_dvd_bigPrime_of_small_k C₂ k hk0 hK hlarge
theorem omittedChoiceProduct_lt_bigPrime_eventually (F: FixedData) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ J : ℕ, ∀ a : P.Labels (J + F.ell),
        ∀ O : OmissionChoices P (J + F.ell) F.ell,
          ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
            omittedChoiceProduct a O < p.val := by
  let C : ℝ := (F.ell : ℝ) * F.C₀
  have hell : 0 < (F.ell : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one F.ell_pos)
  have hC : 0 < C := by dsimp [C]; exact mul_pos hell F.C₀_pos
  have hlog := const_log_mul_rpow_lt hC F.bc
  have hlogX : ∀ᶠ x : ℝ in atTop,
      C * Real.log (L x) * (L x) ^ F.b < (L x) ^ F.c :=
    Real.tendsto_log_atTop.eventually hlog
  have hL : ∀ᶠ x : ℝ in atTop, 1 < L x :=
    Real.tendsto_log_atTop.eventually_gt_atTop 1
  have hAll := hlogX.and hL
  rcases Filter.eventually_atTop.1 hAll with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx P hAdm J a O g p
  obtain ⟨hlogx, hLx⟩ := hx₀ x hx
  have hsmallCard : (P.smallGroups.card : ℝ) ≤ F.C₀ * T x := hAdm.2.1
  have hcount :
      (F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b ≤
        C * Real.log (L x) * (L x) ^ F.b := by
    have hmul := mul_le_mul_of_nonneg_left hsmallCard (Nat.cast_nonneg F.ell)
    have hLpos : 0 < L x := lt_trans zero_lt_one hLx
    have hyPow : 0 ≤ (L x) ^ F.b := Real.rpow_nonneg hLpos.le _
    calc
      _ ≤ ((F.ell : ℝ) * (F.C₀ * T x)) * (L x) ^ F.b :=
        mul_le_mul_of_nonneg_right hmul hyPow
      _ = C * Real.log (L x) * (L x) ^ F.b := by
        dsimp [C, T]
        ring
  have hprod := omittedChoiceProductReal_le_exp hAdm a O
  have hbigRange := hAdm.2.2.2.2.2 g.val p.val p.property
  have hpLower : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := by
    have hpair : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧
        (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
      simpa [g.property] using hbigRange
    exact hpair.1
  have hltReal : omittedChoiceProductReal a O < (p.val : ℝ) := by
    calc
      _ ≤ Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b) := hprod
      _ < Real.exp ((L x) ^ F.c) := Real.exp_lt_exp.mpr (lt_of_le_of_lt hcount hlogx)
      _ ≤ (p.val : ℝ) := hpLower
  have hltNat : (omittedChoiceProduct a O : ℝ) < (p.val : ℝ) := by
    rw [← omittedChoiceProductReal_eq_cast a O]
    exact hltReal
  exact_mod_cast hltNat
theorem omittedChoiceProduct_pos {P: PrimeGroups} {M ell: ℕ}
    (a : P.Labels M) (O : OmissionChoices P M ell) : 0 < omittedChoiceProduct a O := by
  have hreal : 0 < omittedChoiceProductReal a O := by
    unfold omittedChoiceProductReal
    apply Finset.prod_pos
    intro g hg
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast (P.prime g.val (a g.val i).val (a g.val i).property).pos
  rw [omittedChoiceProductReal_eq_cast] at hreal
  exact_mod_cast hreal
def smallLabelProduct {P: PrimeGroups} {M: ℕ} (a: P.Labels M): ℕ :=
  ∏ g : P.SmallGroup, ∏ i : Fin M, (a g.val i).val
theorem smallLabelProduct_eq_slots {P: PrimeGroups} {M: ℕ} (a: P.Labels M) :
    smallLabelProduct a = (Finset.univ : Finset (SmallSlot P M)).prod (smallSlotPrime a) := by
  classical
  unfold smallLabelProduct
  change (∏ g : P.SmallGroup, ∏ i : Fin M, (a g.val i).val) =
    ∏ z : SmallSlot P M, (a z.1.val z.2).val
  exact (Fintype.prod_sigma (fun z : SmallSlot P M => (a z.1.val z.2).val)).symm
theorem bigPrime_not_dvd_smallLabelProduct {P: PrimeGroups} {M: ℕ}
    (a : P.Labels M) (g : P.BigGroup) (p : P.Prime g.val) :
    ¬ p.val ∣ smallLabelProduct a := by
  classical
  have hp : Nat.Prime p.val := P.prime g.val p.val p.property
  intro hdiv
  rw [smallLabelProduct_eq_slots] at hdiv
  obtain ⟨z, hz, hzdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  let q := a z.1.val z.2
  have hq : Nat.Prime q.val := P.prime z.1.val q.val q.property
  have hgroups : z.1.val ≠ g.val := by
    intro he
    have hb := congrArg P.big he
    rw [z.1.property, g.property] at hb
    cases hb
  have hval : p.val ≠ q.val := by
    intro he
    have hmem : q.val ∈ P.primes g.val := by simpa [q, he] using p.property
    exact (Finset.disjoint_left.mp (P.disjoint z.1.val g.val hgroups)) q.property hmem
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hzdvd
  exact hval heq
def sourceSmallHeadProduct {P: PrimeGroups} {J ell: ℕ}
    (a : P.Labels (J + ell)) (π : P.Permutations (J + ell)) : ℕ :=
  ∏ g : P.SmallGroup, ∏ j : Fin J,
    (a g.val (π g.val (Fin.castAdd ell j))).val
theorem omittedChoiceProduct_eq_tailProduct {P: PrimeGroups} {J ell: ℕ}
    (a : P.Labels (J + ell)) (π : P.Permutations (J + ell)) :
    omittedChoiceProduct a (omissionOfPerm P J ell π) =
      ∏ g : P.SmallGroup, ∏ k : Fin ell,
        (a g.val (π g.val (Fin.natAdd J k))).val := by
  classical
  rw [omittedChoiceProduct_unfold]
  apply Finset.prod_congr rfl
  intro g hg
  let f : Fin ell → Fin (J + ell) := fun k => π g.val (Fin.natAdd J k)
  have hinj : Function.Injective f := by
    intro k l h
    have h' : π g.val (Fin.natAdd J k) = π g.val (Fin.natAdd J l) := by simpa [f] using h
    have htail : Fin.natAdd J k = Fin.natAdd J l := (π g.val).injective h'
    apply Fin.ext
    have hv := congrArg Fin.val htail
    simp only [Fin.natAdd] at hv
    omega
  have himage : (omissionSlotsFromPerm (π g.val)) = Finset.univ.image f := by
    unfold omissionSlotsFromPerm omissionTail
    rw [Finset.image_image]
    change Finset.univ.image (fun k : Fin ell => π g.val (Fin.natAdd J k)) =
      Finset.univ.image f
    rfl
  change (∏ i ∈ omissionSlotsFromPerm (π g.val), (a g.val i).val) = _
  rw [himage, Finset.prod_image hinj.injOn]
theorem smallLabelProduct_source_split {P: PrimeGroups} {J ell: ℕ}
    (a : P.Labels (J + ell)) (π : P.Permutations (J + ell)) :
    smallLabelProduct a =
      sourceSmallHeadProduct a π * omittedChoiceProduct a (omissionOfPerm P J ell π) := by
  classical
  have hgroup (g : P.SmallGroup) :
      (∏ i : Fin (J + ell), (a g.val i).val) =
        (∏ j : Fin J, (a g.val (π g.val (Fin.castAdd ell j))).val) *
          (∏ k : Fin ell, (a g.val (π g.val (Fin.natAdd J k))).val) := by
    let f : Fin (J + ell) → ℕ := fun i => (a g.val (π g.val i)).val
    calc
      _ = ∏ i : Fin (J + ell), f i := by
        symm
        exact Equiv.prod_comp (π g.val) (fun i => (a g.val i).val)
      _ = ∏ z : Fin J ⊕ Fin ell, f (finSumFinEquiv z) :=
        (Equiv.prod_comp finSumFinEquiv f).symm
      _ = (∏ j : Fin J, f (finSumFinEquiv (Sum.inl j))) *
            ∏ k : Fin ell, f (finSumFinEquiv (Sum.inr k)) := by
        rw [Fintype.prod_sum_type]
      _ = _ := by
        simp [f, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  calc
    _ = ∏ g : P.SmallGroup,
          ((∏ j : Fin J, (a g.val (π g.val (Fin.castAdd ell j))).val) *
            ∏ k : Fin ell, (a g.val (π g.val (Fin.natAdd J k))).val) := by
      apply Finset.prod_congr rfl
      intro g hg
      exact hgroup g
    _ = (∏ g : P.SmallGroup, ∏ j : Fin J,
          (a g.val (π g.val (Fin.castAdd ell j))).val) *
        ∏ g : P.SmallGroup, ∏ k : Fin ell,
          (a g.val (π g.val (Fin.natAdd J k))).val := Finset.prod_mul_distrib
    _ = sourceSmallHeadProduct a π * omittedChoiceProduct a (omissionOfPerm P J ell π) := by
      rw [omittedChoiceProduct_eq_tailProduct]
      rfl
def patternSmallPart {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) : ℕ :=
  ∏ g : P.Group, ∏ j : Fin J,
    if P.big g = false then (a g (ν.slot j)).val else 1
def patternBigPart {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) : ℕ :=
  ∏ g : P.Group, ∏ j : Fin J,
    if P.big g = true then
      if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val
    else 1
theorem prod_smallGroup_if_false {P: PrimeGroups} {J: ℕ}
    (f : P.Group → Fin J → ℕ) :
    (∏ g : P.Group, ∏ j : Fin J, if P.big g = false then f g j else 1) =
      ∏ g : P.SmallGroup, ∏ j : Fin J, f g.val j := by
  classical
  calc
    _ = ∏ g ∈ P.smallGroups, ∏ j : Fin J, f g j := by
      simp [PrimeGroups.smallGroups, Finset.prod_filter]
    _ = ∏ g : P.SmallGroup, ∏ j : Fin J, f g.val j := by
      exact Finset.prod_subtype (p := fun g : P.Group => P.big g = false)
        P.smallGroups (by intro g; simp [PrimeGroups.smallGroups])
        (fun g => ∏ j : Fin J, f g j)
theorem pattern_D_split {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) :
    ν.D a u = patternSmallPart ν a * patternBigPart ν a u := by
  classical
  have hterm (g : P.Group) (j : Fin J) :
      (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val) =
        (if P.big g = false then (a g (ν.slot j)).val else 1) *
          (if P.big g = true then
            (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
            else 1) := by
    cases hb : P.big g with
    | false =>
        have hchanged := ν.small g hb
        have hj : j ∉ ν.changed g := by simp [hchanged]
        simp [hj]
    | true => simp
  calc
    _ = ∏ g : P.Group, ∏ j : Fin J,
          ((if P.big g = false then (a g (ν.slot j)).val else 1) *
            (if P.big g = true then
              (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
              else 1)) := by
        unfold Pattern.D
        apply Finset.prod_congr rfl
        intro g hg
        apply Finset.prod_congr rfl
        intro j hj
        exact hterm g j
    _ = ∏ g : P.Group,
          ((∏ j : Fin J, if P.big g = false then (a g (ν.slot j)).val else 1) *
            ∏ j : Fin J, if P.big g = true then
              (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
              else 1) := by
        apply Finset.prod_congr rfl
        intro g hg
        rw [Finset.prod_mul_distrib]
    _ = (∏ g : P.Group, ∏ j : Fin J,
            if P.big g = false then (a g (ν.slot j)).val else 1) *
          (∏ g : P.Group, ∏ j : Fin J,
            if P.big g = true then
              (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
              else 1) := Finset.prod_mul_distrib
    _ = patternSmallPart ν a * patternBigPart ν a u := rfl
theorem patternBigPart_eq_of_bigRestriction {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J)
    (π π' : P.Permutations (J + ell))
    (hπ : ∀ g : P.BigGroup, π g.val = π' g.val) :
    patternBigPart ν (P.act π a) u = patternBigPart ν (P.act π' a) u := by
  classical
  unfold patternBigPart
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro j hj
  cases hb : P.big g with
  | false => simp
  | true =>
      have heq := hπ ⟨g, hb⟩
      simp [heq, PrimeGroups.act]
theorem patternSmallPart_act_eq_sourceHead {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (π : P.Permutations (J + ell)) :
    patternSmallPart ν (P.act π a) = sourceSmallHeadProduct a π := by
  classical
  unfold patternSmallPart sourceSmallHeadProduct
  rw [prod_smallGroup_if_false]
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro j hj
  simp only [PrimeGroups.act]
  apply congrArg (fun k : Fin (J + ell) => (a g.val (π g.val k)).val)
  apply Fin.ext
  rfl
theorem pattern_D_mul_omitted_eq {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J)
    (π : P.Permutations (J + ell)) :
    ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J ell π) =
      patternBigPart ν (P.act π a) u * smallLabelProduct a := by
  rw [pattern_D_split, patternSmallPart_act_eq_sourceHead, smallLabelProduct_source_split]
  ring
theorem patternBigPart_not_dvd_of_D_not_dvd {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J)
    (p : ℕ) (hD : ¬ p ∣ ν.D a u) : ¬ p ∣ patternBigPart ν a u := by
  intro hB
  apply hD
  rw [pattern_D_split]
  rcases hB with ⟨k, hk⟩
  refine ⟨patternSmallPart ν a * k, ?_⟩
  rw [hk]
  ring
theorem promotionZModConstant_ne_zero {p: ℕ} (hp: Nat.Prime p)
    (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) (B S : ℕ)
    (hB : ¬ p ∣ B) (hS : ¬ p ∣ S) (forward : Bool) :
    (if forward then (k : ZMod p) * (B : ZMod p) * (S : ZMod p)
      else -((k : ZMod p) * (B : ZMod p) * (S : ZMod p))) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hkz : (k : ZMod p) ≠ 0 := by
    intro h
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h)
  have hBz : (B : ZMod p) ≠ 0 := by
    intro h
    exact hB ((CharP.cast_eq_zero_iff (ZMod p) p B).mp h)
  have hSz : (S : ZMod p) ≠ 0 := by
    intro h
    exact hS ((CharP.cast_eq_zero_iff (ZMod p) p S).mp h)
  have hprod : (k : ZMod p) * (B : ZMod p) * (S : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hkz hBz) hSz
  by_cases hf : forward <;> simp [hf, hprod]
theorem edgeDelta_mul_omitted_eq {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (a : P.Labels (J + F.ell)) (π : P.Permutations (J + F.ell))
    (forward : Bool) (p B S : ℕ)
    (hDF : ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J F.ell π) = B * S) :
    (Erdos821.S2Core.edgeDelta A ν forward (P.act π a) u : ZMod p) *
        (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p) =
      if forward then (A.k : ZMod p) * (B : ZMod p) * (S : ZMod p)
      else -((A.k : ZMod p) * (B : ZMod p) * (S : ZMod p)) := by
  have hcast : (ν.D (P.act π a) u : ZMod p) *
      (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p) =
      (B : ZMod p) * (S : ZMod p) := by
    calc
      _ = ((ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ℕ) : ZMod p) := by
        simp [Nat.cast_mul]
      _ = ((B * S : ℕ) : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) hDF
      _ = _ := by simp [Nat.cast_mul]
  cases forward with
  | false =>
      have hdelta :
          (Erdos821.S2Core.edgeDelta A ν false (P.act π a) u : ZMod p) =
            -((A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p)) := by
        simp [Erdos821.S2Core.edgeDelta, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      calc
        _ = -((A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p)) *
              (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p) := by rw [hdelta]
        _ = -((A.k : ZMod p) *
              ((ν.D (P.act π a) u : ZMod p) *
                (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p))) := by ring
        _ = -((A.k : ZMod p) * ((B : ZMod p) * (S : ZMod p))) := by rw [hcast]
        _ = _ := by simp; ring
  | true =>
      have hdelta :
          (Erdos821.S2Core.edgeDelta A ν true (P.act π a) u : ZMod p) =
            (A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p) := by
        simp [Erdos821.S2Core.edgeDelta, Int.cast_mul, Int.cast_natCast]
      calc
        _ = (A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p) *
              (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p) := by rw [hdelta]
        _ = (A.k : ZMod p) *
              ((ν.D (P.act π a) u : ZMod p) *
                (omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ZMod p)) := by ring
        _ = (A.k : ZMod p) * ((B : ZMod p) * (S : ZMod p)) := by rw [hcast]
        _ = _ := by simp; ring
theorem rawEdgeValid_promotion_data {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice s)
    (hvalid : Erdos821.S2Core.rawEdgeValid A ν forward u s t tr) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ tr.2.1 g}) :
    ∃ z : P.Particle g.val, z = Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g j) ∧
      z.1 = t.2.1 g.val j.val ∧
      z.2 + (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u : ZMod z.1.val) = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u := by
  rcases hvalid with ⟨_, _, _, _, _, hgroups⟩
  rcases hgroups g with ⟨_, _, _, hdata, _⟩
  have hj := hdata j
  change
    (let z := Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g j);
      z.1 = t.2.1 g.val j.val ∧
        z.2 + (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u : ZMod z.1.val) = 0 ∧
          ¬ z.1.val ∣ ν.D s.2.1 u) at hj
  exact ⟨Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g j), rfl, hj.1, hj.2.1, hj.2.2⟩
theorem translateParticle_cancel {P: PrimeGroups} {g: P.Group}
    (delta : ℤ) (z : P.Particle g) :
    Erdos821.S2Core.translateParticle (-delta) (Erdos821.S2Core.translateParticle delta z) = z := by
  rcases z with ⟨p, r⟩
  change (⟨p, (r + (delta : ZMod p.val)) + ((-delta : ℤ) : ZMod p.val)⟩ :
    P.Particle g) = ⟨p, r⟩
  have hr : r + (delta : ZMod p.val) + ((-delta : ℤ) : ZMod p.val) = r := by simp
  exact Sigma.ext rfl (heq_of_eq hr)
theorem translateMemory_add {P: PrimeGroups} {g: P.Group}
    (delta : ℤ) (z w : P.Memory g) :
    Erdos821.S2Core.translateMemory delta (z + w) = Erdos821.S2Core.translateMemory delta z + Erdos821.S2Core.translateMemory delta w := by
  simp [Erdos821.S2Core.translateMemory, Multiset.map_add]
theorem translateMemory_cancel {P: PrimeGroups} {g: P.Group}
    (delta : ℤ) (z : P.Memory g) :
    Erdos821.S2Core.translateMemory (-delta) (Erdos821.S2Core.translateMemory delta z) = z := by
  simp only [Erdos821.S2Core.translateMemory, Multiset.map_map]
  calc
    _ = Multiset.map (fun x => Erdos821.S2Core.translateParticle (-delta) (Erdos821.S2Core.translateParticle delta x)) z := by rfl
    _ = Multiset.map id z := by
      apply Multiset.map_congr rfl
      intro x hx
      exact translateParticle_cancel delta x
    _ = z := Multiset.map_id z
theorem translateSmallResidues_cancel {P: PrimeGroups}
    (delta : ℤ) (y : P.SmallResidues) :
    Erdos821.S2Core.translateSmallResidues (-delta) (Erdos821.S2Core.translateSmallResidues delta y) = y := by
  funext g p
  simp [Erdos821.S2Core.translateSmallResidues, add_assoc]
theorem edgeDelta_reverse_eq {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (hcompat : ν.compatible s.2.1 t.2.1) :
    Erdos821.S2Core.edgeDelta A ν (!forward) t.2.1 u = -Erdos821.S2Core.edgeDelta A ν forward s.2.1 u := by
  have hD : ν.D s.2.1 u = ν.D t.2.1 u :=
    compatible_D_eq ν s.2.1 t.2.1 u hcompat
  cases forward <;> simp [Erdos821.S2Core.edgeDelta, hD]
abbrev OldMemoryIndex {P: PrimeGroups} {M: ℕ} (s: P.MemoryState M) :=
  Σ g : P.BigGroup, Fin (s.2.2 g).card
theorem oldMemoryIndex_card {P: PrimeGroups} {M: ℕ} (s: P.MemoryState M) :
    Fintype.card (OldMemoryIndex s) = P.memorySize s := by
  classical
  simp [OldMemoryIndex, PrimeGroups.memorySize, Fintype.card_sigma]
theorem memoryEntry_fiber_card {P: PrimeGroups} {g: P.Group}
    (z : P.Memory g) (q : P.Particle g) :
    Fintype.card {i : Fin z.card // Erdos821.S2Core.memoryEntry z i = q} = z.count q := by
  classical
  calc
    _ = (Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = q)).card := by
      rw [Fintype.card_subtype]
    _ = (Finset.univ.val.map (Erdos821.S2Core.memoryEntry z)).count q := by
      rw [Multiset.count_map]
      change (Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = q)).card =
        (Finset.univ.filter (fun i : Fin z.card => q = Erdos821.S2Core.memoryEntry z i)).card
      congr 1
      ext i
      simp [eq_comm]
    _ = z.count q := by rw [memoryEntry_enumeration]
theorem finiteFiberEmbeddingOfSubmultiset {P: PrimeGroups} {g: P.Group}
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → P.Particle g) (z : P.Memory g)
    (hsub : Finset.univ.val.map v ≤ z) :
    ∃ f : α ↪ Fin z.card, ∀ a, Erdos821.S2Core.memoryEntry z (f a) = v a := by
  classical
  let SourceFiber (q : P.Particle g) := {a : α // v a = q}
  let TargetFiber (q : P.Particle g) := {i : Fin z.card // Erdos821.S2Core.memoryEntry z i = q}
  have hsourceCard (q : P.Particle g) :
      Fintype.card (SourceFiber q) = (Finset.univ.val.map v).count q := by
    calc
      _ = (Finset.univ.filter (fun a : α => v a = q)).card := by
        rw [Fintype.card_subtype]
      _ = (Finset.univ.val.map v).count q := by
        rw [Multiset.count_map]
        change (Finset.univ.filter (fun a : α => v a = q)).card =
          (Finset.univ.filter (fun a : α => q = v a)).card
        congr 1
        ext a
        simp [eq_comm]
  have hfiberCard (q : P.Particle g) :
      Fintype.card (SourceFiber q) ≤ Fintype.card (TargetFiber q) := by
    rw [hsourceCard, memoryEntry_fiber_card]
    exact Multiset.count_le_of_le q hsub
  let fiberEmbed (q : P.Particle g) : SourceFiber q ↪ TargetFiber q :=
    Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr (hfiberCard q))
  let sourceEquiv : α ≃ (Σ q : P.Particle g, SourceFiber q) :=
    { toFun := fun a => ⟨v a, ⟨a, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨q, ⟨a, ha⟩⟩
        cases ha
        rfl }
  let targetEquiv : Fin z.card ≃ (Σ q : P.Particle g, TargetFiber q) :=
    { toFun := fun i => ⟨Erdos821.S2Core.memoryEntry z i, ⟨i, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨q, ⟨i, hi⟩⟩
        cases hi
        rfl }
  let sigmaEmbed : (Σ q : P.Particle g, SourceFiber q) ↪
      (Σ q : P.Particle g, TargetFiber q) :=
    { toFun := fun x => ⟨x.1, fiberEmbed x.1 x.2⟩
      inj' := by
        rintro ⟨q, x⟩ ⟨q', y⟩ h
        have hq : q = q' := congrArg Sigma.fst h
        cases hq
        have hxy : fiberEmbed q x = fiberEmbed q y :=
          eq_of_heq (Sigma.ext_iff.mp h).2
        have hxy' : x = y := (fiberEmbed q).injective hxy
        subst y
        rfl }
  let f := sourceEquiv.toEmbedding.trans
    (sigmaEmbed.trans targetEquiv.symm.toEmbedding)
  refine ⟨f, ?_⟩
  intro a
  change Erdos821.S2Core.memoryEntry z ((fiberEmbed (v a) ⟨a, rfl⟩).val) = v a
  exact (fiberEmbed (v a) ⟨a, rfl⟩).property
theorem finiteFiberEmbedding_map_eq {P: PrimeGroups} {g: P.Group}
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → P.Particle g) (z : P.Memory g) (f : α ↪ Fin z.card)
    (hf : ∀ a, Erdos821.S2Core.memoryEntry z (f a) = v a) :
    (Finset.univ.map f).val.map (Erdos821.S2Core.memoryEntry z) = Finset.univ.val.map v := by
  calc
    _ = Finset.univ.val.map (fun a => Erdos821.S2Core.memoryEntry z (f a)) := by
      rw [Finset.map_val, Multiset.map_map]
      rfl
    _ = Finset.univ.val.map v := by
      apply Multiset.map_congr rfl
      intro a ha
      exact hf a
theorem deleteMemoryIndices_add_fiberEmbedding {P: PrimeGroups} {g: P.Group}
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → P.Particle g) (z : P.Memory g) (f : α ↪ Fin z.card)
    (hf : ∀ a, Erdos821.S2Core.memoryEntry z (f a) = v a) :
    Erdos821.S2Core.deleteMemoryIndices z (Finset.univ.map f) + Finset.univ.val.map v = z := by
  classical
  let S : Finset (Fin z.card) := Finset.univ.map f
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hpart : (Finset.univ \ S).val + S.val = Finset.univ.val := by
    have hUnion : (Finset.univ \ S).disjUnion S hdisj = Finset.univ := by
      ext i
      simp
    have hval := congrArg Finset.val hUnion
    simpa [Finset.disjUnion] using hval
  calc
    _ = (Finset.univ \ S).val.map (Erdos821.S2Core.memoryEntry z) + S.val.map (Erdos821.S2Core.memoryEntry z) := by
      rw [deleteMemoryIndices_eq_map, finiteFiberEmbedding_map_eq v z f hf]
    _ = ((Finset.univ \ S).val + S.val).map (Erdos821.S2Core.memoryEntry z) := by
      rw [Multiset.map_add]
    _ = z := by rw [hpart, memoryEntry_enumeration]
theorem deleteMemoryIndices_add_selected {P: PrimeGroups} {g: P.Group}
    (z : P.Memory g) (R : Finset (Fin z.card)) :
    Erdos821.S2Core.deleteMemoryIndices z R + R.val.map (Erdos821.S2Core.memoryEntry z) = z := by
  classical
  let f : {i : Fin z.card // i ∈ R} ↪ Fin z.card :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hf : ∀ i, Erdos821.S2Core.memoryEntry z (f i) = Erdos821.S2Core.memoryEntry z i.1 := by
    intro i
    rfl
  have h := deleteMemoryIndices_add_fiberEmbedding
    (fun i : {i : Fin z.card // i ∈ R} => Erdos821.S2Core.memoryEntry z i.1) z f hf
  have hR : Finset.univ.map f = R := by
    ext i
    simp [f]
  have hUniv : (Finset.univ : Finset {i : Fin z.card // i ∈ R}) = R.attach := by
    ext i
    simp
  have hM : Finset.univ.val.map (fun i : {i : Fin z.card // i ∈ R} => Erdos821.S2Core.memoryEntry z i.1) =
      R.val.map (Erdos821.S2Core.memoryEntry z) := by
    calc
      _ = R.val.attach.map (fun i => Erdos821.S2Core.memoryEntry z i.1) := by
        rw [hUniv, Finset.attach_val]
        rfl
      _ = _ := Multiset.attach_map_val' R.val (Erdos821.S2Core.memoryEntry z)
  rw [hR, hM] at h
  exact h
theorem storedMemory_indexed_map {P: PrimeGroups} {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    Finset.univ.val.map
      (fun i : {i : Fin M // i ∈ B} => (⟨a i.1, 0⟩ : P.Particle g)) =
      Erdos821.S2Core.storedMemory a B := by
  classical
  have hUniv : (Finset.univ : Finset {i : Fin M // i ∈ B}) = B.attach := by
    ext i
    simp
  have hstored : Erdos821.S2Core.storedMemory a B =
      B.val.map (fun j : Fin M => (⟨a j, 0⟩ : P.Particle g)) := by
    unfold Erdos821.S2Core.storedMemory
    rw [← Multiset.map_coe, Finset.coe_toList]
  calc
    _ = B.val.attach.map (fun i => (⟨a i.1, 0⟩ : P.Particle g)) := by
      rw [hUniv, Finset.attach_val]
      rfl
    _ = B.val.map (fun j : Fin M => (⟨a j, 0⟩ : P.Particle g)) := by
      exact Multiset.attach_map_val' B.val (fun j => (⟨a j, 0⟩ : P.Particle g))
    _ = Erdos821.S2Core.storedMemory a B := hstored.symm
theorem translatedStoredMemory_indexed_map {P: PrimeGroups} {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (delta : ℤ) :
    Finset.univ.val.map
      (fun i : {i : Fin M // i ∈ B} => Erdos821.S2Core.translateParticle delta (⟨a i.1, 0⟩ : P.Particle g)) =
      Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory a B) := by
  unfold Erdos821.S2Core.translateMemory
  change Finset.univ.val.map
      (Erdos821.S2Core.translateParticle delta ∘ fun i : {i : Fin M // i ∈ B} =>
        (⟨a i.1, 0⟩ : P.Particle g)) =
    (Erdos821.S2Core.storedMemory a B).map (Erdos821.S2Core.translateParticle delta)
  rw [← Multiset.map_map]
  exact congrArg (Multiset.map (Erdos821.S2Core.translateParticle delta)) (storedMemory_indexed_map a B)
theorem reverseStoreEmbedding_of_memoryStep {P: PrimeGroups} {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (delta : ℤ)
    (sMem tMem : P.Memory g) (R : Finset (Fin sMem.card))
    (hmem : tMem = Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices sMem R + Erdos821.S2Core.storedMemory a B)) :
    ∃ f : {i : Fin M // i ∈ B} ↪ Fin tMem.card,
      ∀ i, Erdos821.S2Core.memoryEntry tMem (f i) = Erdos821.S2Core.translateParticle delta (⟨a i.1, 0⟩ : P.Particle g) := by
  classical
  let v : {i : Fin M // i ∈ B} → P.Particle g :=
    fun i => Erdos821.S2Core.translateParticle delta (⟨a i.1, 0⟩ : P.Particle g)
  have hsub : Finset.univ.val.map v ≤ tMem := by
    have hExpanded : tMem =
        Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices sMem R) +
          Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory a B) := by
      calc
        _ = Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices sMem R + Erdos821.S2Core.storedMemory a B) := hmem
        _ = _ := translateMemory_add delta _ _
    calc
      _ = Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory a B) := by
        exact translatedStoredMemory_indexed_map a B delta
      _ ≤ Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices sMem R) +
            Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory a B) := Multiset.le_add_left _ _
      _ = tMem := hExpanded.symm
  obtain ⟨f, hf⟩ := finiteFiberEmbeddingOfSubmultiset v tMem hsub
  exact ⟨f, hf⟩
theorem reversePromotion_store_multiset {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice s)
    (hvalid : Erdos821.S2Core.rawEdgeValid A ν forward u s t tr) (g : P.BigGroup) :
    Erdos821.S2Core.translateMemory (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
        (Erdos821.S2Core.storedMemory (t.2.1 g.val) (tr.2.1 g)) =
      (Erdos821.S2Core.retrievedIndices tr g).val.map (Erdos821.S2Core.memoryEntry (s.2.2 g)) := by
  classical
  have hvalid0 := hvalid
  rcases hvalid with ⟨_, _, _, _, _, hgroups⟩
  obtain ⟨_, _, hinj, _, _⟩ := hgroups g
  let e : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} ↪ Fin (s.2.2 g).card :=
    ⟨tr.2.2 g, hinj⟩
  have hR : Finset.univ.map e = Erdos821.S2Core.retrievedIndices tr g := by
    change Finset.univ.map e = Finset.univ.image (tr.2.2 g)
    rw [Finset.map_eq_image]
    rfl
  have hpoint (i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g}) :
      Erdos821.S2Core.translateParticle (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
          (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val) =
        Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g i) := by
    obtain ⟨z, hzDef, hactive, hzero, _⟩ := rawEdgeValid_promotion_data A ν forward u
      s t tr hvalid0 g i
    have hres : z.2 = -(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u : ZMod z.1.val) :=
      eq_neg_of_add_eq_zero_left hzero
    have hparticle :
        Erdos821.S2Core.translateParticle (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
            (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val) = z := by
      rw [← hactive]
      simp only [Erdos821.S2Core.translateParticle, Int.cast_neg, zero_add]
      exact Sigma.ext rfl (heq_of_eq hres.symm)
    exact hparticle.trans hzDef
  have hmap :
      Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
        Erdos821.S2Core.translateParticle (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
          (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val)) =
      Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
        Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g i)) := by
    apply Multiset.map_congr rfl
    intro i hi
    exact hpoint i
  have hmapR :
      (Finset.univ.map e).val.map (Erdos821.S2Core.memoryEntry (s.2.2 g)) =
        Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
          Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g i)) :=
    finiteFiberEmbedding_map_eq (fun i => Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g i))
      (s.2.2 g) e (fun _ => rfl)
  calc
    _ = Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
          Erdos821.S2Core.translateParticle (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
            (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val)) :=
        (translatedStoredMemory_indexed_map (t.2.1 g.val) (tr.2.1 g)
          (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))).symm
    _ = Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
          Erdos821.S2Core.memoryEntry (s.2.2 g) (tr.2.2 g i)) := hmap
    _ = (Erdos821.S2Core.retrievedIndices tr g).val.map (Erdos821.S2Core.memoryEntry (s.2.2 g)) := by
      rw [← hmapR, hR]
theorem reverseMemoryGroup_eq {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice s)
    (hvalid : Erdos821.S2Core.rawEdgeValid A ν forward u s t tr) (g : P.BigGroup) :
    ∃ f : {i : Fin (J + F.ell) // i ∈ tr.1 g} ↪ Fin (t.2.2 g).card,
      (∀ i, Erdos821.S2Core.memoryEntry (t.2.2 g) (f i) =
        Erdos821.S2Core.translateParticle (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u)
          (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) ∧
      s.2.2 g = Erdos821.S2Core.translateMemory (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
        (Erdos821.S2Core.deleteMemoryIndices (t.2.2 g) (Finset.univ.map f) +
          Erdos821.S2Core.storedMemory (t.2.1 g.val) (tr.2.1 g)) := by
  classical
  have hvalid0 := hvalid
  obtain ⟨_, _, _, _, _, hgroups⟩ := hvalid
  have hmem := (hgroups g).2.2.2.2
  let delta := Erdos821.S2Core.edgeDelta A ν forward s.2.1 u
  obtain ⟨f, hf⟩ := reverseStoreEmbedding_of_memoryStep
    (s.2.1 g.val) (tr.1 g) delta (s.2.2 g) (t.2.2 g)
    (Erdos821.S2Core.retrievedIndices tr g) hmem
  have hsource : Finset.univ.val.map
      (fun i : {i : Fin (J + F.ell) // i ∈ tr.1 g} =>
        Erdos821.S2Core.translateParticle delta (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) =
      Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory (s.2.1 g.val) (tr.1 g)) :=
    translatedStoredMemory_indexed_map (s.2.1 g.val) (tr.1 g) delta
  have hdelEmbedding := deleteMemoryIndices_add_fiberEmbedding
    (fun i : {i : Fin (J + F.ell) // i ∈ tr.1 g} =>
      Erdos821.S2Core.translateParticle delta (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val))
    (t.2.2 g) f hf
  rw [hsource] at hdelEmbedding
  have hmemExpanded : t.2.2 g =
      Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g)) +
        Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory (s.2.1 g.val) (tr.1 g)) := by
    calc
      _ = Erdos821.S2Core.translateMemory delta
          (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g) +
            Erdos821.S2Core.storedMemory (s.2.1 g.val) (tr.1 g)) := hmem
      _ = _ := translateMemory_add delta _ _
  have hsameSum := hdelEmbedding.trans hmemExpanded
  have hdelRev : Erdos821.S2Core.deleteMemoryIndices (t.2.2 g) (Finset.univ.map f) =
      Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g)) :=
    Multiset.add_left_inj.mp hsameSum
  have hstoreRev := reversePromotion_store_multiset A ν forward u s t tr hvalid0 g
  have hselected := deleteMemoryIndices_add_selected (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g)
  refine ⟨f, hf, ?_⟩
  calc
    _ = Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g) +
          (Erdos821.S2Core.retrievedIndices tr g).val.map (Erdos821.S2Core.memoryEntry (s.2.2 g)) := hselected.symm
    _ = Erdos821.S2Core.translateMemory (-delta)
          (Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Erdos821.S2Core.retrievedIndices tr g)) +
            Erdos821.S2Core.storedMemory (t.2.1 g.val) (tr.2.1 g)) := by
      rw [translateMemory_add, translateMemory_cancel, hstoreRev]
    _ = _ := by rw [← hdelRev]
theorem rawEdgeValid_reverse {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice s)
    (hvalid : Erdos821.S2Core.rawEdgeValid A ν forward u s t tr) :
    ∃ trRev : Erdos821.S2Core.TransferChoice t,
      (∀ g, trRev.1 g = tr.2.1 g) ∧
      (∀ g, trRev.2.1 g = tr.1 g) ∧
      Erdos821.S2Core.rawEdgeValid A ν (!forward) u t s trRev := by
  classical
  have hvalid0 := hvalid
  rcases hvalid with ⟨hsPhys, htPhys, hcompat, hban, hy, hgroups⟩
  have hD : ν.D s.2.1 u = ν.D t.2.1 u := compatible_D_eq ν s.2.1 t.2.1 u hcompat
  have hdelta : Erdos821.S2Core.edgeDelta A ν (!forward) t.2.1 u =
      -Erdos821.S2Core.edgeDelta A ν forward s.2.1 u :=
    edgeDelta_reverse_eq A ν forward u s t hcompat
  have hyRev : s.1 = Erdos821.S2Core.translateSmallResidues
      (Erdos821.S2Core.edgeDelta A ν (!forward) t.2.1 u) t.1 := by
    rw [hdelta, hy]
    exact (translateSmallResidues_cancel (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u) s.1).symm
  have hcompatRev : ν.compatible t.2.1 s.2.1 := by
    intro g i hi
    exact (hcompat g i hi).symm
  have hbanRev : ν.ban t.2.1 s.2.1 u := by
    intro g i hi j
    exact ⟨(hban g i hi j).2, (hban g i hi j).1⟩
  have hReverseGroup (g : P.BigGroup) :=
    reverseMemoryGroup_eq A ν forward u s t tr hvalid0 g
  let fRev (g : P.BigGroup) :
      {i : Fin (J + F.ell) // i ∈ tr.1 g} ↪ Fin (t.2.2 g).card :=
    Classical.choose (hReverseGroup g)
  have hfRev (g : P.BigGroup) :
      (∀ i, Erdos821.S2Core.memoryEntry (t.2.2 g) (fRev g i) =
        Erdos821.S2Core.translateParticle (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u)
          (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) ∧
      s.2.2 g = Erdos821.S2Core.translateMemory (-(Erdos821.S2Core.edgeDelta A ν forward s.2.1 u))
        (Erdos821.S2Core.deleteMemoryIndices (t.2.2 g) (Finset.univ.map (fRev g)) +
          Erdos821.S2Core.storedMemory (t.2.1 g.val) (tr.2.1 g)) :=
    Classical.choose_spec (hReverseGroup g)
  let trRev : Erdos821.S2Core.TransferChoice t :=
    Prod.mk (fun g => tr.2.1 g)
      (Sigma.mk (fun g => tr.1 g) (fun g i => fRev g i))
  have hretrievedRev (g : P.BigGroup) :
      Erdos821.S2Core.retrievedIndices trRev g = Finset.univ.map (fRev g) := by
    unfold Erdos821.S2Core.retrievedIndices
    change Finset.univ.image (fRev g) = Finset.univ.map (fRev g)
    exact (Finset.map_eq_image (fRev g) Finset.univ).symm
  refine ⟨trRev, ?_, ?_, ?_⟩
  · intro g
    rfl
  · intro g
    rfl
  · refine ⟨htPhys, hsPhys, hcompatRev, hbanRev, hyRev, ?_⟩
    intro g
    obtain ⟨hstores, hpromNoShared, hretrievalInj, hpromData, hmem⟩ := hgroups g
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hdata := rawEdgeValid_promotion_data A ν forward u s t tr hvalid0 g ⟨i, hi⟩
      obtain ⟨z, hzDef, hactive, _, hnotdiv⟩ := hdata
      have hnotdivTarget : ¬ (t.2.1 g.val i).val ∣ ν.D t.2.1 u := by
        rw [← hD]
        simpa [hactive] using hnotdiv
      exact ⟨hpromNoShared i hi, hnotdivTarget⟩
    · intro i hi
      exact (hstores i hi).1
    · exact (fRev g).injective
    · intro i
      let z : P.Particle g.val := Erdos821.S2Core.translateParticle (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u)
        (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)
      have hentry : Erdos821.S2Core.memoryEntry (t.2.2 g) (fRev g i) = z := by
        simpa [z] using (hfRev g).1 i
      have hprime : z.1 = s.2.1 g.val i.1 := by simp [z, Erdos821.S2Core.translateParticle]
      have hzero : z.2 +
          (Erdos821.S2Core.edgeDelta A ν (!forward) t.2.1 u : ZMod z.1.val) = 0 := by
        have hz : z.2 = (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u : ZMod z.1.val) := by
          simp [z, Erdos821.S2Core.translateParticle]
          rfl
        rw [hdelta, Int.cast_neg, hz]
        exact add_neg_cancel _
      have hnotdiv : ¬ z.1.val ∣ ν.D t.2.1 u := by
        rw [← hD]
        simpa [z, Erdos821.S2Core.translateParticle] using (hstores i.1 i.2).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hentry]
        exact hprime
      · rw [hentry]
        exact hzero
      · rw [hentry]
        exact hnotdiv
    · simpa [trRev, hdelta, hretrievedRev] using (hfRev g).2
def transferRetrievesOldIndex {P: PrimeGroups} {M: ℕ} {s: P.MemoryState M}
    (tr : Erdos821.S2Core.TransferChoice s) (i : OldMemoryIndex s) : Prop :=
  ∃ j : {j : Fin M // j ∈ tr.2.1 i.1}, tr.2.2 i.1 j = i.2
theorem smallPhysical_act_iff {P: PrimeGroups} {M: ℕ}
    (y : P.SmallResidues) (π : P.Permutations M) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  classical
  constructor
  · intro h g
    obtain ⟨hinj, hzero⟩ := h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h' : (P.act π a) g ((π g).symm i) = (P.act π a) g ((π g).symm j) := by
        change a g ((π g) ((π g).symm i)) = a g ((π g) ((π g).symm j))
        simpa using hij
      have hsymm := hinj h'
      have hEq := congrArg (π g) hsymm
      simpa using hEq
    · intro i
      have hz := hzero ((π g).symm i)
      change y g (a g ((π g) ((π g).symm i))) = 0 at hz
      have hi : (π g) ((π g).symm i) = i := Equiv.apply_symm_apply (π g) i
      rw [hi] at hz
      exact hz
  · intro h g
    obtain ⟨hinj, hzero⟩ := h g
    refine ⟨?_, ?_⟩
    · change Function.Injective (fun i : Fin M => a g (π g i))
      exact hinj.comp (π g).injective
    · intro i
      change y g (a g (π g i)) = 0
      exact hzero (π g i)
theorem omission_config_eq_of_congruence {P: PrimeGroups} {M ell: ℕ}
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a)
    (p : ℕ) (hp : Nat.Prime p) (r C : ZMod p) (hC : C ≠ 0)
    (O O' : OmissionChoices P M ell)
    (hO : 0 < omittedChoiceProduct a O) (hOp : omittedChoiceProduct a O < p)
    (hO' : 0 < omittedChoiceProduct a O') (hO'p : omittedChoiceProduct a O' < p)
    (h₁ : r * (omittedChoiceProduct a O : ZMod p) + C = 0)
    (h₂ : r * (omittedChoiceProduct a O' : ZMod p) + C = 0) : O = O' := by
  have hprod : omittedChoiceProduct a O = omittedChoiceProduct a O' :=
    omission_congruence_unique p hp r C hC
      (omittedChoiceProduct a O) (omittedChoiceProduct a O') hO hOp hO' hO'p h₁ h₂
  funext g
  apply Subtype.ext
  exact congrFun (omittedPrimeProduct_injective y a hphys (by simpa [omittedChoiceProduct] using hprod)) g
theorem promotion_omission_unique {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (π π' : P.Permutations (J + F.ell)) (t t' : P.MemoryState (J + F.ell))
    (tr tr' : Erdos821.S2Core.TransferChoice s) (idx : OldMemoryIndex s)
    (hraw : Erdos821.S2Core.rawEdgeValid A ν forward u (Erdos821.S2Core.permuteActive π s) t tr)
    (hraw' : Erdos821.S2Core.rawEdgeValid A ν forward u (Erdos821.S2Core.permuteActive π' s) t' tr')
    (hbig : ∀ g : P.BigGroup, π g.val = π' g.val)
    (hret : transferRetrievesOldIndex tr idx)
    (hret' : transferRetrievesOldIndex tr' idx)
    (hk : ¬ ((Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hO : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π) <
      (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val)
    (hO' : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π') <
      (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val) :
    omissionOfPerm P J F.ell π = omissionOfPerm P J F.ell π' := by
  classical
  have hphys : P.smallPhysical s.1 s.2.1 := by
    exact (smallPhysical_act_iff s.1 π s.2.1).mp hraw.1
  obtain ⟨j, hj⟩ := hret
  obtain ⟨j', hj'⟩ := hret'
  obtain ⟨z, hzDef, _, hzero, hnotdiv⟩ := rawEdgeValid_promotion_data A ν forward u
    (Erdos821.S2Core.permuteActive π s) t tr hraw idx.1 j
  obtain ⟨z', hzDef', _, hzero', hnotdiv'⟩ := rawEdgeValid_promotion_data A ν forward u
    (Erdos821.S2Core.permuteActive π' s) t' tr' hraw' idx.1 j'
  have hentry : z = Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2 := by
    calc
      _ = Erdos821.S2Core.memoryEntry (s.2.2 idx.1) (tr.2.2 idx.1 j) := hzDef
      _ = _ := congrArg (Erdos821.S2Core.memoryEntry (s.2.2 idx.1)) hj
  have hzEq : z' = z := by
    calc
      _ = Erdos821.S2Core.memoryEntry (s.2.2 idx.1) (tr'.2.2 idx.1 j') := hzDef'
      _ = Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2 := congrArg (Erdos821.S2Core.memoryEntry (s.2.2 idx.1)) hj'
      _ = Erdos821.S2Core.memoryEntry (s.2.2 idx.1) (tr.2.2 idx.1 j) :=
        (congrArg (Erdos821.S2Core.memoryEntry (s.2.2 idx.1)) hj).symm
      _ = _ := hzDef.symm
  have hkz : ¬ (z.1.val : ℤ) ∣ A.k := by rw [hentry]; exact hk
  have hOz : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π) < z.1.val := by
    rw [hentry]
    exact hO
  have hO'z : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π') < z.1.val := by
    rw [hentry]
    exact hO'
  have hzeroZ : z.2 + (Erdos821.S2Core.edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val) = 0 := by
    simpa [Erdos821.S2Core.permuteActive] using hzero
  have hzeroZ' : z.2 + (Erdos821.S2Core.edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val) = 0 := by
    rw [← hzEq]
    simpa [Erdos821.S2Core.permuteActive] using hzero'
  have hnotdivZ : ¬ z.1.val ∣ ν.D (P.act π s.2.1) u := by
    simpa [Erdos821.S2Core.permuteActive] using hnotdiv
  have hnotdivZ' : ¬ z.1.val ∣ ν.D (P.act π' s.2.1) u := by
    rw [← hzEq]
    simpa [Erdos821.S2Core.permuteActive] using hnotdiv'
  let B : ℕ := patternBigPart ν (P.act π s.2.1) u
  let S : ℕ := smallLabelProduct s.2.1
  have hBpart : patternBigPart ν (P.act π' s.2.1) u = B := by
    dsimp [B]
    exact (patternBigPart_eq_of_bigRestriction ν s.2.1 u π π' hbig).symm
  have hBndiv : ¬ z.1.val ∣ B := by
    dsimp [B]
    exact patternBigPart_not_dvd_of_D_not_dvd ν (P.act π s.2.1) u z.1.val hnotdivZ
  have hBndiv' : ¬ z.1.val ∣ patternBigPart ν (P.act π' s.2.1) u := by
    rw [hBpart]
    exact hBndiv
  have hSndiv : ¬ z.1.val ∣ S := by
    dsimp [S]
    exact bigPrime_not_dvd_smallLabelProduct s.2.1 idx.1 z.1
  have hp : Nat.Prime z.1.val := P.prime idx.1.val z.1.val z.1.property
  let C : ZMod z.1.val :=
    if forward then (A.k : ZMod z.1.val) * (B : ZMod z.1.val) * (S : ZMod z.1.val)
    else -((A.k : ZMod z.1.val) * (B : ZMod z.1.val) * (S : ZMod z.1.val))
  have hC : C ≠ 0 := by
    dsimp [C]
    exact promotionZModConstant_ne_zero hp A.k hkz B S hBndiv hSndiv forward
  have hDF : ν.D (P.act π s.2.1) u *
        omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π) = B * S := by
    dsimp [B, S]
    exact pattern_D_mul_omitted_eq ν s.2.1 u π
  have hDF' : ν.D (P.act π' s.2.1) u *
        omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π') = B * S := by
    rw [← hBpart]
    dsimp [S]
    exact pattern_D_mul_omitted_eq ν s.2.1 u π'
  have hdelta := edgeDelta_mul_omitted_eq A ν u s.2.1 π forward z.1.val B S hDF
  have hdelta' := edgeDelta_mul_omitted_eq A ν u s.2.1 π' forward z.1.val B S hDF'
  let O : ℕ := omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π)
  let O' : ℕ := omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π')
  have hcong : z.2 * (O : ZMod z.1.val) + C = 0 := by
    calc
      _ = z.2 * (O : ZMod z.1.val) +
          (Erdos821.S2Core.edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val) * (O : ZMod z.1.val) := by
            rw [hdelta]
      _ = (z.2 + (Erdos821.S2Core.edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val)) *
          (O : ZMod z.1.val) := by ring
      _ = 0 := by rw [hzeroZ]; simp
  have hcong' : z.2 * (O' : ZMod z.1.val) + C = 0 := by
    calc
      _ = z.2 * (O' : ZMod z.1.val) +
          (Erdos821.S2Core.edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val) * (O' : ZMod z.1.val) := by
            rw [hdelta']
      _ = (z.2 + (Erdos821.S2Core.edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val)) *
          (O' : ZMod z.1.val) := by ring
      _ = 0 := by rw [hzeroZ']; simp
  have hOpos : 0 < O := by dsimp [O]; exact omittedChoiceProduct_pos s.2.1 _
  have hO'pos : 0 < O' := by dsimp [O']; exact omittedChoiceProduct_pos s.2.1 _
  have hOlt : O < z.1.val := by exact hOz
  have hO'lt : O' < z.1.val := by exact hO'z
  exact omission_config_eq_of_congruence s.1 s.2.1 hphys z.1.val hp z.2 C hC
    (omissionOfPerm P J F.ell π) (omissionOfPerm P J F.ell π')
    hOpos hOlt hO'pos hO'lt hcong hcong'
theorem finite_bad_omission_card_le {Ω I: Type*} [Fintype Ω] [Fintype I]
    (promotes : I → Ω → Prop)
    (hunique : ∀ i o o', promotes i o → promotes i o' → o = o') :
    (Finset.univ.filter (fun o : Ω => ∃ i, promotes i o)).card ≤ Fintype.card I := by
  classical
  let S : Finset Ω := Finset.univ.filter (fun o => ∃ i, promotes i o)
  have hmem (o : {o : Ω // o ∈ S}) : ∃ i, promotes i o.val := by
    have ho := o.property
    change o.val ∈ Finset.univ.filter (fun z => ∃ i, promotes i z) at ho
    exact (Finset.mem_filter.mp ho).2
  let witness : {o : Ω // o ∈ S} → I := fun o => Classical.choose (hmem o)
  have hwitness (o : {o : Ω // o ∈ S}) : promotes (witness o) o.val :=
    Classical.choose_spec (hmem o)
  have hinj : Function.Injective witness := by
    intro o o' hoo
    apply Subtype.ext
    exact hunique (witness o) o.val o'.val (hwitness o)
      (by simpa [hoo] using hwitness o')
  have hcard : Fintype.card {o : Ω // o ∈ S} = S.card := by
    simpa [S] using (Fintype.card_subtype (fun o : Ω => ∃ i, promotes i o))
  rw [← hcard]
  exact Fintype.card_le_of_injective witness hinj
def PromotionWitness {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell)) (idx : OldMemoryIndex s)
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  ∃ (π : P.Permutations (J + F.ell)) (t : P.MemoryState (J + F.ell))
      (tr : Erdos821.S2Core.TransferChoice s),
    (∀ g : P.BigGroup, π g.val = πBig g) ∧
    Erdos821.S2Core.rawEdgeValid A ν forward u (Erdos821.S2Core.permuteActive π s) t tr ∧
    ∃ j : {j : Fin (J + F.ell) // j ∈ tr.2.1 idx.1},
      tr.2.2 idx.1 j = idx.2 ∧ O = omissionOfPerm P J F.ell π
theorem promotionWitness_omission_unique {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell))
    (hk : ∀ idx : OldMemoryIndex s,
      ¬ ((Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hprod : ∀ (idx : OldMemoryIndex s) (O : OmissionChoices P (J + F.ell) F.ell),
      omittedChoiceProduct s.2.1 O < (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val)
    {idx : OldMemoryIndex s} {O O' : OmissionChoices P (J + F.ell) F.ell}
    (h : PromotionWitness A ν forward u s πBig idx O)
    (h' : PromotionWitness A ν forward u s πBig idx O') : O = O' := by
  rcases h with ⟨π, t, tr, hbig, hraw, j, hj, hO⟩
  rcases h' with ⟨π', t', tr', hbig', hraw', j', hj', hO'⟩
  have hunique := promotion_omission_unique A ν forward u s π π' t t' tr tr' idx
    hraw hraw' (fun g => (hbig g).trans (hbig' g).symm)
    ⟨j, hj⟩ ⟨j', hj'⟩ (hk idx) (hprod idx (omissionOfPerm P J F.ell π))
    (hprod idx (omissionOfPerm P J F.ell π'))
  simpa [hO, hO'] using hunique
end Erdos821.P3Rare
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
