import Mathlib
import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabInjectivity

/- Adapted from laoshucike, SquarefullRadicalSingleLog3 (8300ef3e), and
   Miyamoto-Renya/ABC-RESEARCH (799aa19f), Apache License 2.0.
   Split into modules and renamed the helper namespace. -/

namespace Mahler1933RadicalAux

open Nat Finset BigOperators Matrix





/-- 등비수열 유한합 보조정리: `∑ k ∈ range D, 2 ^ k < 2 ^ D`. -/
lemma sum_two_pow_lt (D : ℕ) : ∑ k ∈ Finset.range D, 2 ^ k < 2 ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

/-- 유한 단체 `simplexFin m D`의 원소 개수에 대한 지수 상계:
    `(simplexFin m D).card ≤ 2 ^ (D + m)`. -/
lemma card_simplexFin_le_two_pow :
    ∀ (m D : ℕ), (simplexFin m D).card ≤ 2 ^ (D + m) := by
  intro m
  induction m with
  | zero =>
    intro D
    have hcard : (simplexFin 0 D).card ≤ Fintype.card (Fin 0 → ℕ) := Finset.card_le_univ _
    have h1 : Fintype.card (Fin 0 → ℕ) = 1 := by simp
    have hpos : 1 ≤ 2 ^ (D + 0) := Nat.one_le_pow _ _ (by omega)
    omega
  | succ m ih =>
    intro D
    let T := (Finset.range D).sigma (fun a => simplexFin m (D - a))
    have hcard_le : (simplexFin (m + 1) D).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun ν => ⟨ν 0, Fin.tail ν⟩) ?_ ?_
      · intro ν hν
        simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, mem_simplexFin] at hν ⊢
        have hsum : ν 0 + ∑ i : Fin m, Fin.tail ν i = ∑ j : Fin (m + 1), ν j :=
          (Fin.sum_univ_succ ν).symm
        exact ⟨by omega, by omega⟩
      · intro ν₁ _ ν₂ _ heq
        have h0 : ν₁ 0 = ν₂ 0 := congrArg Sigma.fst heq
        have ht : Fin.tail ν₁ = Fin.tail ν₂ := congrArg Sigma.snd heq
        rw [← Fin.cons_self_tail ν₁, ← Fin.cons_self_tail ν₂, h0, ht]
    rw [Finset.card_sigma] at hcard_le
    have hsum_le : ∑ a ∈ Finset.range D, (simplexFin m (D - a)).card ≤
        ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) := by
      calc ∑ a ∈ Finset.range D, (simplexFin m (D - a)).card
          ≤ ∑ a ∈ Finset.range D, 2 ^ (D - a + m) :=
            Finset.sum_le_sum fun a _ => ih (D - a)
        _ = ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) := by
            -- Reverse index `a ↦ D - 1 - a`
            refine Finset.sum_bij (fun a _ => D - 1 - a) ?_ ?_ ?_ ?_
            · intro a ha; have := Finset.mem_range.mp ha; exact Finset.mem_range.mpr (by omega)
            · intro a₁ ha₁ a₂ ha₂ heq
              have := Finset.mem_range.mp ha₁
              have := Finset.mem_range.mp ha₂
              omega
            · intro b hb
              have := Finset.mem_range.mp hb
              exact ⟨D - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
            · intro a ha
              have := Finset.mem_range.mp ha
              congr 1; omega
    have hgeom : ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) < 2 ^ (D + (m + 1)) := by
      have hfac : ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) =
          2 ^ (m + 1) * ∑ k ∈ Finset.range D, 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← pow_add]; congr 1; omega
      rw [hfac, show D + (m + 1) = (m + 1) + D by omega, Nat.pow_add 2 (m + 1) D]
      exact Nat.mul_lt_mul_of_pos_left (sum_two_pow_lt D) (Nat.two_pow_pos (m + 1))
    omega

/-- 이진 분할 상계 (`ν = 2 β + η`): `D = (m + 1) * q`, `D₁ = (D + 1) / 2`일 때
    `N₀ = (weightSimplex m q D).card ≤ (m + 1) * 2 ^ m * (simplexFin m D₁).card`. -/
lemma card_weightSimplex_le_mul_two_pow_halfSimplex {m q : ℕ} (hq : 1 ≤ q) :
    (weightSimplex m q ((m + 1) * q)).card ≤
      (m + 1) * 2 ^ m * (simplexFin m (((m + 1) * q + 1) / 2)).card := by
  set D := (m + 1) * q
  set D₁ := (D + 1) / 2
  let Target : Finset (Fin (m + 1) × ((Fin m → Bool) × (Fin m → ℕ))) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ simplexFin m D₁)
  have hcard_T : Target.card = (m + 1) * 2 ^ m * (simplexFin m D₁).card := by
    simp only [Target, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool]
    ring
  rw [← hcard_T]
  let binMap : ℕ × (Fin m → ℕ) → Fin (m + 1) × ((Fin m → Bool) × (Fin m → ℕ)) :=
    fun p => (⟨p.1 % (m + 1), Nat.mod_lt _ (by omega)⟩,
      (fun i => decide (p.2 i % 2 = 1), fun i => p.2 i / 2))
  refine Finset.card_le_card_of_injOn binMap ?_ ?_
  · intro p hp
    have hw := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp)
    simp only [Finset.mem_coe, Target, Finset.mem_product, Finset.mem_univ, true_and, mem_simplexFin]
    have h2sum : 2 * (∑ i : Fin m, p.2 i / 2) ≤ ∑ i : Fin m, p.2 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (p.2 i) 2
    dsimp only [binMap, D₁, D] at *; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hw₁ := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp₁)
    have hw₂ := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp₂)
    have hr₁ : p₁.1 < m + 1 := by
      by_contra hge; push Not at hge
      have : (m + 1) * q ≤ q * p₁.1 := by rw [mul_comm q p₁.1]; exact Nat.mul_le_mul_right q hge
      dsimp only [D] at *; omega
    have hr₂ : p₂.1 < m + 1 := by
      by_contra hge; push Not at hge
      have : (m + 1) * q ≤ q * p₂.1 := by rw [mul_comm q p₂.1]; exact Nat.mul_le_mul_right q hge
      dsimp only [D] at *; omega
    have heq_r : p₁.1 = p₂.1 := by
      have hfst : p₁.1 % (m + 1) = p₂.1 % (m + 1) := congrArg (fun z => z.1.val) heq
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hfst
    have heq_b : (fun i => decide (p₁.2 i % 2 = 1)) = (fun i => decide (p₂.2 i % 2 = 1)) :=
      congrArg (fun z => z.2.1) heq
    have heq_d : (fun i => p₁.2 i / 2) = (fun i => p₂.2 i / 2) :=
      congrArg (fun z => z.2.2) heq
    refine Prod.ext heq_r (funext fun i => ?_)
    have hd_i : p₁.2 i / 2 = p₂.2 i / 2 := congrFun heq_d i
    have hb_i : decide (p₁.2 i % 2 = 1) = decide (p₂.2 i % 2 = 1) := congrFun heq_b i
    have hm_i : p₁.2 i % 2 = p₂.2 i % 2 := by
      have hlt1 : p₁.2 i % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt2 : p₂.2 i % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : p₁.2 i % 2 = 1
      · simp only [h1, decide_true, Bool.true_eq, decide_eq_true_eq] at hb_i
        omega
      · simp only [h1, decide_false, Bool.false_eq, decide_eq_false_iff_not] at hb_i
        omega
    have hdiv1 := Nat.div_add_mod (p₁.2 i) 2
    have hdiv2 := Nat.div_add_mod (p₂.2 i) 2
    omega

/-- 단일 슬래브 $S = V \cup (V + e')$의 명시적 유한집합 정의 (`K = (m + 2) * q`, `M = m * q`):
    `{(x, y) | -K ≤ x ≤ K, ∑ y ≤ K, 0 ≤ M * x + v · y < K + M}`. -/
def slabS (m q : ℕ) (v : Fin m → ℤ) : Finset (ℤ × (Fin m → ℕ)) :=
  let K : ℕ := (m + 1) * q + q
  let M : ℤ := ((m * q : ℕ) : ℤ)
  (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ simplexFin m (K + 1)).filter fun xy =>
    0 ≤ M * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ∧
    M * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) < (K : ℤ) + M

lemma mem_slabS_of_bounds {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (v : Fin m → ℤ) (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (x : ℤ) (y : Fin m → ℕ)
    (hy : ∑ i : Fin m, y i ≤ (m + 1) * q + q)
    (hlo : 0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ))
    (hhi : ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) <
      (((m + 1) * q + q : ℕ) : ℤ) + ((m * q : ℕ) : ℤ)) :
    (x, y) ∈ slabS m q v := by
  set K : ℕ := (m + 1) * q + q
  set M : ℤ := ((m * q : ℕ) : ℤ)
  have hM_ge4 : (4 : ℤ) ≤ M := by
    dsimp only [M]; exact_mod_cast Nat.mul_le_mul hm hq
  -- Bound `2 * |v · y| ≤ M * K`!
  have hvy_abs : 2 * |∑ i : Fin m, v i * (y i : ℤ)| ≤ M * (K : ℤ) := by
    have htri : |∑ i : Fin m, v i * (y i : ℤ)| ≤ ∑ i : Fin m, |v i * (y i : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : 2 * ∑ i : Fin m, |v i * (y i : ℤ)| ≤ M * ∑ i : Fin m, (y i : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, Int.abs_eq_natAbs (v i), abs_of_nonneg (Nat.cast_nonneg (y i))]
      have hvi : (2 : ℤ) * ((v i).natAbs : ℤ) ≤ M := by
        dsimp only [M]; exact_mod_cast hv_bound i
      have hy_nn : (0 : ℤ) ≤ (y i : ℤ) := Nat.cast_nonneg _
      nlinarith
    have hy_cast : ∑ i : Fin m, (y i : ℤ) ≤ (K : ℤ) := by exact_mod_cast hy
    nlinarith
  have hvy_lo : -(M * (K : ℤ)) ≤ 2 * (∑ i : Fin m, v i * (y i : ℤ)) := by
    have := neg_abs_le (∑ i : Fin m, v i * (y i : ℤ)); linarith
  have hvy_hi : 2 * (∑ i : Fin m, v i * (y i : ℤ)) ≤ M * (K : ℤ) := by
    have := le_abs_self (∑ i : Fin m, v i * (y i : ℤ)); linarith
  have hx_lo : -(K : ℤ) ≤ x := by
    have h1 : -M * (K : ℤ) ≤ 2 * M * x := by linarith
    have h2 : 2 * M * (-(K : ℤ) - 1) < -M * (K : ℤ) := by
      have hK_nn : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg _
      nlinarith
    have h3 : 2 * M * (-(K : ℤ) - 1) < 2 * M * x := lt_of_lt_of_le h2 h1
    have hlt : -(K : ℤ) - 1 < x := by
      by_contra hle; push Not at hle
      have : 2 * M * x ≤ 2 * M * (-(K : ℤ) - 1) := by nlinarith
      linarith
    omega
  have hx_hi : x ≤ (K : ℤ) := by
    have hK_pos : (1 : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
    have h1 : 2 * M * x < 2 * (K : ℤ) + 2 * M + M * (K : ℤ) := by linarith
    have h2 : 2 * (K : ℤ) + 2 * M + M * (K : ℤ) ≤ 2 * M * ((K : ℤ) + 1) := by
      -- Since `M ≥ 4` and `K ≥ 1`, `2 K ≤ (M - 2) K ≤ M K`!
      nlinarith
    have hlt : x < (K : ℤ) + 1 := by
      by_contra hge; push Not at hge
      have : 2 * M * ((K : ℤ) + 1) ≤ 2 * M * x := by nlinarith
      linarith
    omega
  simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin]
  exact ⟨⟨⟨hx_lo, hx_hi⟩, by omega⟩, hlo, hhi⟩

lemma slabS_coord_bounds {m q : ℕ} {v : Fin m → ℤ} {s : ℤ × (Fin m → ℕ)}
    (hs : s ∈ slabS m q v) :
    let K := (m + 1) * q + q
    0 ≤ s.1 + (K : ℤ) ∧ (s.1 + (K : ℤ)).toNat ≤ 2 * K ∧ ∑ i : Fin m, s.2 i ≤ K := by
  intro K
  simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hs
  rcases hs with ⟨⟨⟨hx1, hx2⟩, hy⟩, _⟩
  refine ⟨by omega, by omega, by omega⟩

/-- 슬래브 $S = V \cup (V + e')$ 위에서 가중 이항 블록 $A$와 지수-이항 블록 $C$의 결합 선형독립성! -/
lemma slab_joint_linear_indep {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (f : Fin m → ℚ) (hf0 : ∀ i : Fin m, f i ≠ 0)
    (cA : ℕ × (Fin m → ℕ) → ℚ) (cC : (Fin m → ℕ) → ℚ)
    (hrel : ∀ s ∈ slabS m q v,
      (∑ p ∈ weightSimplex m q ((m + 1) * q),
        cA p * (intChoose (s.1 + (((m + 1) * q + q : ℕ) : ℤ)) p.1 : ℚ) *
          ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ)) +
      z ^ (s.1 + (((m + 1) * q + q : ℕ) : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
        (∑ β ∈ simplexFin m (((m + 1) * q + 1) / 2),
          cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) = 0) :
    (∀ p ∈ weightSimplex m q ((m + 1) * q), cA p = 0) ∧
    (∀ β ∈ simplexFin m (((m + 1) * q + 1) / 2), cC β = 0) := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := hq.pos
  set D : ℕ := (m + 1) * q
  set K : ℕ := D + q
  set D₁ : ℕ := (D + 1) / 2
  set W := weightSimplex m q D
  -- Step 1: Express shifted `P_shift(x, y)` as `evalWeightRat m q D cA_un x y` via `intChoose_shift_nat`!
  let cA_un : ℕ × (Fin m → ℕ) → ℚ := fun q_p =>
    ∑ p ∈ W, if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then cA p * (K.choose (p.1 - q_p.1) : ℚ) else 0
  have hP_eq : ∀ (x : ℤ) (y : Fin m → ℕ),
      (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) =
      evalWeightRat m q D cA_un x y := by
    intro x y
    dsimp only [evalWeightRat, cA_un]
    have hrhs_comm :
        (∑ q_p ∈ W, (∑ p ∈ W, if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
            cA p * (K.choose (p.1 - q_p.1) : ℚ) else 0) *
          (intChoose x q_p.1 : ℚ) * ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)) =
        ∑ p ∈ W, ∑ q_p ∈ W,
          if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
            cA p * (K.choose (p.1 - q_p.1) : ℚ) * (intChoose x q_p.1 : ℚ) *
              ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)
          else 0 := by
      conv_lhs =>
        arg 2; ext q_p
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q_p _ => ?_
      split_ifs <;> ring
    rw [hrhs_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [intChoose_shift_nat x K p.1]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not W (fun q_p => p.2 = q_p.2 ∧ q_p.1 ≤ p.1)]
    have h0 : (∑ q_p ∈ W.filter (fun q_p => ¬ (p.2 = q_p.2 ∧ q_p.1 ≤ p.1)),
        if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
          cA p * (K.choose (p.1 - q_p.1) : ℚ) * (intChoose x q_p.1 : ℚ) *
            ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun q_p hqp => by simp [(Finset.mem_filter.mp hqp).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun j _ => (j, p.2)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_le : j ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw := (mem_weightSimplex hq1).mp hp
      have hqj : q * j ≤ q * p.1 := Nat.mul_le_mul_left q hj_le
      exact Finset.mem_filter.mpr ⟨(mem_weightSimplex hq1).mpr (by dsimp only; omega), ⟨rfl, hj_le⟩⟩
    · intro j₁ _ j₂ _ heq; exact (Prod.mk.inj heq).1
    · intro q_p hqp
      rcases (Finset.mem_filter.mp hqp).2 with ⟨h2, hle⟩
      exact ⟨q_p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl h2⟩
    · intro j hj
      have hj_le : j ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hj_le, and_self, ↓reduceIte]; ring
  -- Step 2: Twisted forward difference `evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y = 0` on `V`!
  have htwist_van : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ K →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (K : ℤ) →
      evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y = 0 := by
    intro x y hyK hlo hhi
    have hM_pos : (0 : ℤ) < ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) hq1
    have hs0 : (x, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound x y hyK hlo (by linarith)
    have hs1 : (x + 1, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound (x + 1) y hyK
        (by linarith) (by linarith)
    have heq0 := hrel (x, y) hs0
    have heq1 := hrel (x + 1, y) hs1
    dsimp only at heq0 heq1
    change (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq0
    change (∑ p ∈ W, cA p * (intChoose (x + 1 + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + 1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq1
    rw [hP_eq x y] at heq0
    rw [hP_eq (x + 1) y] at heq1
    have hxK_nn : 0 ≤ x + (K : ℤ) := (slabS_coord_bounds hs0).1
    have htn : (x + 1 + (K : ℤ)).toNat = (x + (K : ℤ)).toNat + 1 := by omega
    rw [htn, m_pow_succ'] at heq1
    linear_combination heq1 - z * heq0
  -- Step 3: Express `evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y` as `evalWeightRat m q D d_coeff x y`!
  let d_coeff : ℕ × (Fin m → ℕ) → ℚ := fun p =>
    (1 - z) * cA_un p + if (p.1 + 1, p.2) ∈ W then cA_un (p.1 + 1, p.2) else 0
  have hd_eq : ∀ (x : ℤ) (y : Fin m → ℕ),
      evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y =
        evalWeightRat m q D d_coeff x y := by
    intro x y
    dsimp only [evalWeightRat, d_coeff]
    have hstep : ∀ r : ℕ, (intChoose (x + 1) r : ℚ) - z * (intChoose x r : ℚ) =
        (1 - z) * (intChoose x r : ℚ) +
          if r = 0 then 0 else (intChoose x (r - 1) : ℚ) := by
      intro r
      cases r with
      | zero => simp only [intChoose_zero_right, ↓reduceIte, Int.cast_one]; ring
      | succ r' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : (intChoose (x + 1) (r' + 1) : ℚ) =
            (intChoose x (r' + 1) : ℚ) + (intChoose x r' : ℚ) := by
          have := intChoose_succ_sub x r'
          exact_mod_cast (by omega : intChoose (x + 1) (r' + 1) = intChoose x (r' + 1) + intChoose x r')
        rw [h1]; ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlhs : (∑ p ∈ W, (cA_un p * (intChoose (x + 1) p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) -
        z * (cA_un p * (intChoose x p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))))) =
        (∑ p ∈ W, (1 - z) * cA_un p * (intChoose x p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) +
        (∑ p ∈ W, if p.1 = 0 then 0 else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs := hstep p.1
      have hcomb : cA_un p * (intChoose (x + 1) p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) -
          z * (cA_un p * (intChoose x p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) =
          cA_un p * ((intChoose (x + 1) p.1 : ℚ) - z * (intChoose x p.1 : ℚ)) *
            (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) := by ring
      rw [hcomb, hs]
      split_ifs <;> ring
    rw [hlhs]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    -- Bijection between `{p ∈ W | p.1 ≠ 0}` and `{q_p ∈ W | (q_p.1 + 1, q_p.2) ∈ W}` via `q_p ↦ (q_p.1 + 1, q_p.2)`!
    have hshift_sum :
        (∑ p ∈ W, if p.1 = 0 then 0 else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) =
        ∑ q_p ∈ W, (if (q_p.1 + 1, q_p.2) ∈ W then cA_un (q_p.1 + 1, q_p.2) else 0) *
          (intChoose x q_p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not W (fun p => p.1 = 0)]
      have h0_part : (∑ p ∈ W.filter (fun p => p.1 = 0),
          if p.1 = 0 then (0 : ℚ) else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
            (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [h0_part, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not W (fun q_p => (q_p.1 + 1, q_p.2) ∈ W)]
      have hnot_part : (∑ q_p ∈ W.filter (fun q_p => ¬ (q_p.1 + 1, q_p.2) ∈ W),
          (if (q_p.1 + 1, q_p.2) ∈ W then cA_un (q_p.1 + 1, q_p.2) else 0) *
            (intChoose x q_p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ))) = 0 :=
        Finset.sum_eq_zero fun q_p hqp => by simp [(Finset.mem_filter.mp hqp).2]
      rw [hnot_part, add_zero]
      refine Finset.sum_bij (fun p _ => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hp_ne0⟩
        have hw := (mem_weightSimplex hq1).mp hpW
        have hsub_le : q * (p.1 - 1) ≤ q * p.1 := Nat.mul_le_mul_left q (Nat.sub_le _ _)
        refine Finset.mem_filter.mpr ⟨(mem_weightSimplex hq1).mpr (by dsimp only; omega), ?_⟩
        have heq_p : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
        rwa [heq_p]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hne₁ := (Finset.mem_filter.mp hp₁).2
        have hne₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      · intro q_p hqp
        rcases Finset.mem_filter.mp hqp with ⟨_, hsuccW⟩
        exact ⟨(q_p.1 + 1, q_p.2), Finset.mem_filter.mpr ⟨hsuccW, by simp⟩,
          Prod.ext (by omega) rfl⟩
      · intro p hp
        have hne := (Finset.mem_filter.mp hp).2
        have hpW := (Finset.mem_filter.mp hp).1
        have heq_p : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
        simp [hne, heq_p, hpW]
    exact hshift_sum
  -- Apply Theorem 130.1 (`cyclic_ideal_slab_injectivity`) to `d_coeff`!
  have hd_zero : ∀ p ∈ W, d_coeff p = 0 := by
    refine cyclic_ideal_slab_injectivity hm hq v hv_mod d_coeff ?_
    intro x y hyK hlo hhi
    rw [← hd_eq x y]
    exact htwist_van x y hyK hlo hhi
  -- Deduce `cA_un = 0` on `W` by picking maximal `p.1`!
  have hcA_un_zero : ∀ p ∈ W, cA_un p = 0 := by
    by_contra hnot; push Not at hnot
    let S_nz := W.filter (fun p => cA_un p ≠ 0)
    have hne : S_nz.Nonempty := by
      rcases hnot with ⟨p, hpW, hnz⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpW, hnz⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := S_nz.exists_max_image Prod.fst hne
    rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀W, hp₀_nz⟩
    have hd0 := hd_zero p₀ hp₀W
    dsimp only [d_coeff] at hd0
    have hsucc0 : (if (p₀.1 + 1, p₀.2) ∈ W then cA_un (p₀.1 + 1, p₀.2) else 0) = 0 := by
      split_ifs with hmem
      · by_contra hnz
        have hmax := hp₀_max (p₀.1 + 1, p₀.2) (Finset.mem_filter.mpr ⟨hmem, hnz⟩)
        dsimp only at hmax; omega
      · rfl
    rw [hsucc0, add_zero] at hd0
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    exact hp₀_nz ((mul_eq_zero.mp hd0).resolve_left h1z_ne)
  -- Deduce `cA = 0` on `W` by picking maximal `p.1` in `{p ∈ W | cA p ≠ 0}`!
  have hcA_zero : ∀ p ∈ W, cA p = 0 := by
    by_contra hnot; push Not at hnot
    let S_nz := W.filter (fun p => cA p ≠ 0)
    have hne : S_nz.Nonempty := by
      rcases hnot with ⟨p, hpW, hnz⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpW, hnz⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := S_nz.exists_max_image Prod.fst hne
    rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀W, hp₀_nz⟩
    have hun0 := hcA_un_zero p₀ hp₀W
    dsimp only [cA_un] at hun0
    rw [Finset.sum_eq_single p₀] at hun0
    · simp only [le_refl, and_self, ↓reduceIte, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one, mul_one] at hun0
      exact hp₀_nz hun0
    · intro p hpW hp_ne
      split_ifs with hcond
      · rcases hcond with ⟨h2, hle⟩
        have hne_1 : p.1 ≠ p₀.1 := fun h1 => hp_ne (Prod.ext h1 h2)
        have hlt : p₀.1 < p.1 := lt_of_le_of_ne hle hne_1.symm
        have hc0 : cA p = 0 := by
          by_contra hnz
          have hmax := hp₀_max p (Finset.mem_filter.mpr ⟨hpW, hnz⟩)
          omega
        rw [hc0, zero_mul]
      · rfl
    · intro hnot_mem; exact absurd hp₀W hnot_mem
  -- Step 4: Since `cA = 0` on `W`, `G(y) = 0` for every `y` with `∑ y ≤ K` (choosing `x = -((v · y) / M)`)!
  have hG_van : ∀ y : Fin m → ℕ, ∑ i : Fin m, y i ≤ K →
      (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 := by
    intro y hyK
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos (by omega) hq1
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set x : ℤ := -(vy / M)
    have hMx_vy : M * x + vy = vy % M := by
      rw [Int.emod_def]; dsimp only [x]; ring
    have hlo : 0 ≤ M * x + vy := by
      rw [hMx_vy]; exact Int.emod_nonneg vy hM_pos.ne'
    have hhi_M : M * x + vy < M := by
      rw [hMx_vy]; exact Int.emod_lt_of_pos vy hM_pos
    have hM_lt_K : M < (K : ℤ) := by
      dsimp only [M, K, D]; exact_mod_cast (by nlinarith : m * q < (m + 1) * q + q)
    have hs : (x, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound x y hyK hlo (by linarith)
    have heq := hrel (x, y) hs
    have hA0 : (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hcA_zero p hp, zero_mul, zero_mul]
    dsimp only at heq
    change (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq
    rw [hA0, zero_add] at heq
    have hfac_ne : z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf0 i))
    exact (mul_eq_zero.mp heq).resolve_left hfac_ne
  -- Triangular induction on `∑ β` gives `cC β = 0` for all `β ∈ simplexFin m D₁`!
  have hcC_zero : ∀ β ∈ simplexFin m D₁, cC β = 0 := by
    have hstrong : ∀ s_deg : ℕ, ∀ β ∈ simplexFin m D₁, ∑ i : Fin m, β i = s_deg → cC β = 0 := by
      intro s_deg
      induction s_deg using Nat.strong_induction_on with
      | ind s_deg ih =>
        intro β hβ hs_deg
        have hβ_lt : ∑ i : Fin m, β i < D₁ := mem_simplexFin.mp hβ
        have hβ_le_K : ∑ i : Fin m, β i ≤ K := by dsimp only [D₁, K, D] at *; omega
        have hev := hG_van β hβ_le_K
        rw [Finset.sum_eq_single β] at hev
        · have h1 : (∏ i : Fin m, ((β i).choose (β i) : ℚ)) = 1 :=
            Finset.prod_eq_one fun i _ => by simp
          rw [h1, mul_one] at hev; exact hev
        · intro β' hβ' hne
          by_cases hlt : ∑ i : Fin m, β' i < s_deg
          · rw [ih (∑ i : Fin m, β' i) hlt β' hβ' rfl, zero_mul]
          · have hex : ∃ i : Fin m, β i < β' i := by
              by_contra hle_all; push Not at hle_all
              have hle_sum : ∑ i : Fin m, β' i ≤ ∑ i : Fin m, β i :=
                Finset.sum_le_sum fun i _ => hle_all i
              have hex_lt : ∃ i : Fin m, β' i < β i := by
                by_contra heq_all; push Not at heq_all
                exact hne (funext fun i => le_antisymm (hle_all i) (heq_all i))
              rcases hex_lt with ⟨i₀, hi₀⟩
              have hlt_s := Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
              omega
            rcases hex with ⟨i₀, hi₀⟩
            have h0 : (∏ i : Fin m, ((β i).choose (β' i) : ℚ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
            rw [h0, mul_zero]
        · intro hnot; exact absurd hβ hnot
    intro β hβ; exact hstrong (∑ i : Fin m, β i) β hβ rfl
  exact ⟨hcA_zero, hcC_zero⟩

/-- 슬래브 행렬의 행 인덱스 타입 `RowSlab m q = weightSimplex ⊕ halfSimplex`. -/
abbrev RowSlab (m q : ℕ) : Type :=
  {p : ℕ × (Fin m → ℕ) // p ∈ weightSimplex m q ((m + 1) * q)} ⊕
  {β : Fin m → ℕ // β ∈ simplexFin m (((m + 1) * q + 1) / 2)}

/-- 유한집합 `S` 위의 정수 행 함수들이 $\mathbb{Q}$ 위에서 행 선형독립이면,
    비영 정사각 소행렬식 `det ≠ 0`을 주는 열 선택 `T : Row → α` (`∀ c, T c ∈ S`)가 존재한다. -/
lemma exists_nonzero_minor_of_row_indep {Row α : Type*} [Fintype Row] [DecidableEq Row]
    [DecidableEq α] (S : Finset α) (matEntry : Row → α → ℤ)
    (hindep : ∀ c : Row → ℚ, (∀ s ∈ S, ∑ row : Row, c row * (matEntry row s : ℚ) = 0) →
      ∀ row : Row, c row = 0) :
    ∃ T : Row → α, (∀ col : Row, T col ∈ S) ∧
      (Matrix.of fun row col : Row => matEntry row (T col)).det ≠ 0 := by
  let colVec : α → (Row → ℚ) := fun s row => (matEntry row s : ℚ)
  have hspan : Submodule.span ℚ (colVec '' (S : Set α)) = ⊤ := by
    by_contra hne
    set W_sub := Submodule.span ℚ (colVec '' (S : Set α))
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W_sub
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have hsup : W_sub ⊔ W' = ⊤ := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Row, w r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let proj : (Row → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj r₀).comp (Submodule.subtype W' |>.comp (Submodule.projectionOnto W' W_sub hcomp.symm))
    have hproj_w : proj w ≠ 0 := by
      have h1 : Submodule.projectionOnto W' W_sub hcomp.symm w = ⟨w, hwW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨w, hwW'⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; exact hr₀
    have hproj_W : ∀ v ∈ W_sub, proj v = 0 := fun v hv => by
      have h1 : Submodule.projectionOnto W' W_sub hcomp.symm v = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨v, hv⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; rfl
    let c : Row → ℚ := fun row => proj (Pi.single row 1)
    have hc_vanish : ∀ s ∈ S, ∑ row : Row, c row * (matEntry row s : ℚ) = 0 := fun s hs => by
      have hmem : colVec s ∈ W_sub := Submodule.subset_span ⟨s, hs, rfl⟩
      have hvec : colVec s = ∑ row : Row, colVec s row • Pi.single row (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj (colVec s) = 0 := hproj_W _ hmem
      rw [hvec, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc0 := hindep c hc_vanish
    have hw_sum : w = ∑ row : Row, w row • Pi.single row (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : proj w = 0 := by
      rw [hw_sum, map_sum]
      refine Finset.sum_eq_zero fun row _ => ?_
      rw [map_smul]; change w row • c row = 0; rw [hc0 row, smul_zero]
    exact hproj_w h0
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (colVec '' (S : Set α))
  rw [hspan] at hI_span
  have hI_fin : I.Finite := (Set.Finite.image colVec S.finite_toSet).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = Fintype.card Row := by
    have hbasis : Module.Basis I ℚ (Row → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_pi] at h1
    simpa using h1.symm
  let e : Row ≃ I := Fintype.equivOfCardEq hI_card.symm
  have hchoose : ∀ col : Row, ∃ s ∈ S, colVec s = (e col : Row → ℚ) := fun col => hI_sub (e col).2
  choose T hT_mem hT_eq using hchoose
  refine ⟨T, hT_mem, ?_⟩
  let M_Q : Matrix Row Row ℚ := Matrix.of fun row col => (matEntry row (T col) : ℚ)
  have hM_Q_det : M_Q.det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun col : Row => M_Qᵀ col) := by
      have hfun : (fun col : Row => M_Qᵀ col) = (fun col : Row => (e col : Row → ℚ)) := by
        funext col row
        exact hT_eq col ▸ rfl
      rw [hfun]
      exact hI_li.comp e e.injective
    have hisUnit : IsUnit M_Qᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hcols_li
    have hdetT : M_Qᵀ.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  intro hdet_int
  apply hM_Q_det
  have hcast : M_Q = (Int.castRingHom ℚ).mapMatrix (Matrix.of fun row col : Row => matEntry row (T col)) := by
    ext row col; rfl
  rw [hcast, ← RingHom.map_det, hdet_int, map_zero]

lemma matrix_map_det {Row R S : Type*} [Fintype Row] [DecidableEq Row]
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix Row Row R) :
    (M.map f).det = f M.det := by
  change (f.mapMatrix M).det = f M.det
  exact (f.map_det M).symm

lemma prod_sum_piFinset {m : ℕ} {R : Type*} [CommSemiring R]
    (L : ℕ) (g : Fin m → ℕ → R) :
    (∏ i : Fin m, ∑ t ∈ Finset.range L, g i t) =
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin m => Finset.range L), ∏ i : Fin m, g i (τ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, ih, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun at_p _ => Fin.cons at_p.1 at_p.2) ?_ ?_ ?_ ?_
    · intro at_p hat
      rcases Finset.mem_product.mp hat with ⟨ha, hτ⟩
      rw [Fintype.mem_piFinset] at hτ ⊢
      intro j
      exact Fin.cases ha hτ j
    · intro p₁ _ p₂ _ heq
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
      have ht : p₁.2 = p₂.2 := funext fun i => by simpa using congrFun heq i.succ
      exact Prod.ext h0 ht
    · intro τ hτ
      rw [Fintype.mem_piFinset] at hτ
      exact ⟨(τ 0, Fin.tail τ),
        Finset.mem_product.mpr ⟨hτ 0, Fintype.mem_piFinset.mpr fun i => hτ i.succ⟩,
        Fin.cons_self_tail τ⟩
    · intro at_p _
      rw [Fin.prod_univ_succ]; simp

lemma prod_inv_pow_eq {ι R : Type*} [CommGroupWithZero R]
    (s : Finset ι) (a : R) (g : ι → ℕ) :
    (∏ i ∈ s, (a ^ g i)⁻¹) = (a ^ (∑ i ∈ s, g i))⁻¹ := by
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

lemma sum_subtype_eq_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : {x // x ∈ s} → M) (g : α → M)
    (hfg : ∀ x : {x // x ∈ s}, f x = g x.val) :
    (∑ x : {x // x ∈ s}, f x) = ∑ x ∈ s, g x := by
  have h1 : (∑ x : {x // x ∈ s}, f x) = ∑ x ∈ s.attach, g x.val := by
    change ∑ x ∈ Finset.univ, f x = _
    rw [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ => hfg x
  rw [h1, Finset.sum_attach]

/-- 일변수 절단 이항 테일러 항등식: 모든 `y ≤ K`, `β : ℕ`, `f : ℚ`에 대해
    `(y.choose β : ℚ) * f ^ (y - β) = ∑ t ∈ range (K + 1), (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) * (f - 1) ^ t`. -/
lemma choose_mul_pow_sub_taylor {K y β : ℕ} (hy : y ≤ K) (f : ℚ) :
    (y.choose β : ℚ) * f ^ (y - β) =
      ∑ t ∈ Finset.range (K + 1),
        (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) * (f - 1) ^ t := by
  by_cases hle : β ≤ y
  · have hrew_f : f = (f - 1) + 1 := by ring
    conv_lhs => rw [hrew_f, add_pow]
    simp_rw [one_pow, mul_one, Finset.mul_sum]
    have hsub_le : y - β + 1 ≤ K + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub_le)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hcm : y.choose (β + t) * (β + t).choose β = y.choose β * (y - β).choose t := by
        have h := Nat.choose_mul (n := y) (k := β + t) (s := β) (by omega)
        rwa [Nat.add_sub_cancel_left] at h
      have hcm_q : (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) =
          (y.choose β : ℚ) * ((y - β).choose t : ℚ) := by exact_mod_cast hcm
      rw [hcm_q]; ring
    · intro t _ ht_not
      simp only [Finset.mem_range, not_lt] at ht_not
      have hgt : y < β + t := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  · push Not at hle
    rw [Nat.choose_eq_zero_of_lt hle, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have hgt : y < β + t := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

/-- 라이프니츠 공식에 의한 정사각 행렬식 절댓값 상계:
    각 행 `row`의 모든 성분이 `|M row col| ≤ B row` (`0 ≤ B row`)이면
    `|M.det| ≤ (Fintype.card Row)! * ∏ row, B row`. -/
lemma abs_det_le_factorial_mul_prod_row {Row : Type*} [Fintype Row] [DecidableEq Row]
    (M : Matrix Row Row ℝ) (B : Row → ℝ)
    (hB_nn : ∀ row : Row, 0 ≤ B row)
    (hM_le : ∀ row col : Row, |M row col| ≤ B row) :
    |M.det| ≤ ((Fintype.card Row).factorial : ℝ) * ∏ row : Row, B row := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm Row, Equiv.Perm.sign σ • ∏ i : Row, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm Row, |Equiv.Perm.sign σ • ∏ i : Row, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm Row, ∏ row : Row, B row := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [hsign, one_mul, Finset.abs_prod]
        have h1 : (∏ i : Row, |M (σ i) i|) ≤ ∏ i : Row, B (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hM_le (σ i) i)
        have h2 : (∏ i : Row, B (σ i)) = ∏ row : Row, B row :=
          Fintype.prod_equiv σ (fun i => B (σ i)) B (fun _ => rfl)
        linarith
    _ = ((Fintype.card Row).factorial : ℝ) * ∏ row : Row, B row := by
        simp [Fintype.card_perm]

/-- 아르키메데스 행렬식 상계와 $Q$-가분성 하계를 결합하여 높이 부등식을 도출하는 순수 대수 보조정리. -/
lemma slab_height_archimedean_finish
    {m q Q N_tot N₀ N₁ E_exp : ℕ} {t B_max absΔ : ℝ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (ht_nn : 0 ≤ t) (ht_le : t ≤ Real.log (Q : ℝ)) (hB_ge1 : 1 ≤ B_max)
    (hN_eq : N_tot = N₀ + N₁) (hN₁_pos : 1 ≤ N₁)
    (hN₀_card : N₀ ≤ ((m + 1) * q) * 2 ^ ((m + 1) * q + m))
    (hN₁_card : N₁ ≤ 2 ^ (((m + 1) * q + 1) / 2 + m))
    (hN₀_bin : N₀ ≤ (m + 1) * 2 ^ m * N₁)
    (hE_ge : (N₁ : ℝ) * (((m + 1) * q : ℕ) : ℝ) / 2 ≤ (E_exp : ℝ))
    (hQ_le_absΔ : (Q : ℝ) ^ E_exp ≤ absΔ)
    (habsΔ_le : absΔ ≤ (N_tot.factorial : ℝ) *
      ((2 : ℝ) ^ (5 * ((m + 1) * q) * N₀) *
        ((2 : ℝ) ^ (((m + 1) * q + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)))) :
    let D : ℕ := (m + 1) * q
    (Real.log (Q : ℝ) - t) / 2 ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  intro D
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- Bound `N_tot ≤ 2 ^ (4 * D)`!
  have hN_le_pow : N_tot ≤ 2 ^ (4 * D) := by
    have hD_le_pow : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
    have hm_le_D : m ≤ D := by dsimp only [D]; nlinarith
    have hN0_pow : N₀ ≤ 2 ^ (3 * D) := by
      calc N₀ ≤ D * 2 ^ (D + m) := hN₀_card
        _ ≤ 2 ^ D * 2 ^ (D + m) := Nat.mul_le_mul_right _ hD_le_pow
        _ = 2 ^ (2 * D + m) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (3 * D) := Nat.pow_le_pow_right (by omega) (by omega)
    have hD1_le_D : (D + 1) / 2 ≤ D := by omega
    have hN1_pow : N₁ ≤ 2 ^ (2 * D) := by
      calc N₁ ≤ 2 ^ ((D + 1) / 2 + m) := hN₁_card
        _ ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by omega) (by omega)
    calc N_tot = N₀ + N₁ := hN_eq
      _ ≤ 2 ^ (3 * D) + 2 ^ (3 * D) :=
          Nat.add_le_add hN0_pow (le_trans hN1_pow (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = 2 ^ (3 * D + 1) := by ring
      _ ≤ 2 ^ (4 * D) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfact_le : (N_tot.factorial : ℝ) ≤ (2 : ℝ) ^ (4 * D * N_tot) := by
    have h1 : N_tot.factorial ≤ N_tot ^ N_tot := Nat.factorial_le_pow N_tot
    have h2 : N_tot ^ N_tot ≤ (2 ^ (4 * D)) ^ N_tot := Nat.pow_le_pow_left hN_le_pow N_tot
    rw [← pow_mul] at h2
    exact_mod_cast le_trans h1 h2
  have hpow_comb : (2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁) ≤ (2 : ℝ) ^ (5 * D * N_tot) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hK_le : D + q ≤ 5 * D := by dsimp only [D]; nlinarith
    have hKN1 : (D + q) * N₁ ≤ 5 * D * N₁ := Nat.mul_le_mul_right N₁ hK_le
    nlinarith [hN_eq]
  have hQ_comb : (Q : ℝ) ^ E_exp ≤
      (2 : ℝ) ^ (9 * D * N_tot) * B_max ^ N₁ *
        Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
    have hprod_le : (2 : ℝ) ^ (5 * D * N₀) *
        ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) ≤
        (2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
      calc (2 : ℝ) ^ (5 * D * N₀) *
            ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))
          = ((2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁)) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) := by ring
        _ ≤ (2 : ℝ) ^ (5 * D * N_tot) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right hpow_comb (by positivity)
        _ = _ := by ring
    calc (Q : ℝ) ^ E_exp ≤ absΔ := hQ_le_absΔ
      _ ≤ (N_tot.factorial : ℝ) *
            ((2 : ℝ) ^ (5 * D * N₀) *
              ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
                Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))) := habsΔ_le
      _ ≤ (2 : ℝ) ^ (4 * D * N_tot) *
            ((2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
          mul_le_mul hfact_le hprod_le (by positivity) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; ring
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hB_pos : 0 < B_max := lt_of_lt_of_le zero_lt_one hB_ge1
  have hlog_ineq := Real.log_le_log (pow_pos hQ_pos E_exp) hQ_comb
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hB_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_exp] at hlog_ineq
  push_cast at hlog_ineq
  have hN_bound_N1 : (N_tot : ℝ) ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ m * (N₁ : ℝ) := by
    have h1_le_2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    have hnat : N_tot ≤ (m + 2) * 2 ^ m * N₁ := by
      calc N_tot = N₀ + N₁ := hN_eq
        _ ≤ (m + 1) * 2 ^ m * N₁ + 1 * N₁ := Nat.add_le_add hN₀_bin (by omega)
        _ ≤ (m + 1) * 2 ^ m * N₁ + 2 ^ m * N₁ :=
            Nat.add_le_add_left (Nat.mul_le_mul_right N₁ h1_le_2m) _
        _ = (m + 2) * 2 ^ m * N₁ := by ring
    exact_mod_cast hnat
  have hlog2_lt : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have herr_term : 9 * (D : ℝ) * (N_tot : ℝ) * Real.log 2 ≤
      12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
    have h1 : 9 * (D : ℝ) * (N_tot : ℝ) * Real.log 2 ≤ 9 * (D : ℝ) * (N_tot : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt (by positivity)
    have h2 : 9 * (D : ℝ) * (N_tot : ℝ) ≤
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
      have hm2 : 0 ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by positivity
      nlinarith [hN_bound_N1, hD_rpos]
    linarith
  have hsub_nn : 0 ≤ Real.log (Q : ℝ) - t := sub_nonneg.mpr ht_le
  have hN1_rpos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
  have hN1D_pos : 0 < (N₁ : ℝ) * (D : ℝ) := mul_pos hN1_rpos hD_rpos
  have hmain_mul : ((Real.log (Q : ℝ) - t) / 2) * ((N₁ : ℝ) * (D : ℝ)) ≤
      (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) := by
    have hlhs_le : ((Real.log (Q : ℝ) - t) / 2) * ((N₁ : ℝ) * (D : ℝ)) ≤
        (E_exp : ℝ) * (Real.log (Q : ℝ) - t) := by
      have h := mul_le_mul_of_nonneg_right hE_ge hsub_nn
      dsimp only [D] at *; linarith
    have hq_div_D : (q : ℝ) / (D : ℝ) = 1 / ((m : ℝ) + 1) := by
      have hD_cast : (D : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hD_cast]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, hm1_rpos.ne']
    have hrhs_eq :
        (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
          12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) =
        (N₁ : ℝ) * Real.log B_max + (N₁ : ℝ) * (q : ℝ) * t +
          12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
      have ht_term : (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ)) = (N₁ : ℝ) * (q : ℝ) * t := by
        calc (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ))
            = (N₁ : ℝ) * (D : ℝ) * (1 / ((m : ℝ) + 1)) * t := by ring
          _ = (N₁ : ℝ) * (D : ℝ) * ((q : ℝ) / (D : ℝ)) * t := by rw [← hq_div_D]
          _ = (N₁ : ℝ) * (q : ℝ) * t := by field_simp [hD_rpos.ne']
      have hB_term : (Real.log B_max / (D : ℝ)) * ((N₁ : ℝ) * (D : ℝ)) =
          (N₁ : ℝ) * Real.log B_max := by field_simp [hD_rpos.ne']
      linarith
    rw [hrhs_eq]
    linarith [hlhs_le, hlog_ineq, herr_term]
  exact le_of_mul_le_mul_right hmain_mul hN1D_pos

set_option maxHeartbeats 800000 in
/-- **정리 130.5 (`slab_height_determinant_inequality` — 슬래브 높이 행렬식 부등식, Pasten 보조정리 3.1)**:
    합성수 법 $Q \ge 2$, 소수 $q$, $m \ge 2$, $|v_i| \le m q / 2$, $z \equiv 1 \pmod{Q^q}$,
    $\rho_i w_i \equiv \rho_* \pmod Q$ ($1 \le \rho_*, \rho_i \le e^t$, $\gcd(\rho_*, Q) = 1$) 및
    슬래브 $S = \mathrm{slabS}\ m\ q\ v$ 위의 정수화 좌표 $|b_s| \le B_{\max}$에 대하여,
    $$\frac{\log Q - t}{2} \;\le\; \frac{\log B_{\max}}{D} \;+\; \frac{t}{m + 1} \;+\; 12 \, (m + 2) \, 2^m$$
    ($D = (m + 1) q$)가 무조건적으로 성립한다! -/
theorem slab_height_determinant_inequality
    {m q Q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (hQ : 2 ≤ Q)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (z_num : ℤ) (z_den : ℕ) (hz_den_pos : 1 ≤ z_den) (hz_cop : Nat.Coprime z_den Q)
    (hz_cong : z - 1 = (z_num : ℚ) * (Q : ℚ) ^ q / (z_den : ℚ))
    (w : Fin m → ℚ) (hw0 : ∀ i : Fin m, w i ≠ 0)
    (w_num : Fin m → ℤ) (w_den : Fin m → ℕ)
    (hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i) (hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q)
    (hw_eq : ∀ i : Fin m, w i = (w_num i : ℚ) / (w_den i : ℚ))
    (ρ_star : ℕ) (ρ : Fin m → ℕ)
    (hρ_star_pos : 1 ≤ ρ_star) (hρ_pos : ∀ i : Fin m, 1 ≤ ρ i)
    (hρ_star_cop : Nat.Coprime ρ_star Q)
    (f_num : Fin m → ℤ)
    (hf_cong : ∀ i : Fin m,
      (ρ i : ℚ) * w i - (ρ_star : ℚ) = (f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ))
    (t B_max : ℝ) (ht_nn : 0 ≤ t) (hB_ge1 : 1 ≤ B_max)
    (hρ_star_le : (ρ_star : ℝ) ≤ Real.exp t)
    (hρ_le : ∀ i : Fin m, (ρ i : ℝ) ≤ Real.exp t)
    (b_val : ℤ × (Fin m → ℕ) → ℤ)
    (γ_num : ℤ) (γ_den : ℕ) (hγ_num : γ_num ≠ 0)
    (hγ_den_pos : 1 ≤ γ_den) (hγ_cop : Nat.Coprime γ_den Q)
    (hb_eq : ∀ s ∈ slabS m q v,
      (b_val s : ℚ) = ((γ_num : ℚ) / (γ_den : ℚ)) *
        z ^ (s.1 + (((m + 1) * q + q : ℕ) : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (s.2 i))
    (hb_bound : ∀ s ∈ slabS m q v, |(b_val s : ℝ)| ≤ B_max) :
    let D : ℕ := (m + 1) * q
    (Real.log (Q : ℝ) - t) / 2 ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  classical
  intro D
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := hq.pos
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hq1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases ht_le : t ≤ Real.log (Q : ℝ)
  swap
  · push Not at ht_le
    have hlhs : (Real.log (Q : ℝ) - t) / 2 ≤ 0 := by linarith
    have hlogB_nn : 0 ≤ Real.log B_max := Real.log_nonneg hB_ge1
    have hrhs : 0 ≤ Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by positivity
    linarith
  set K : ℕ := D + q
  set D₁ : ℕ := (D + 1) / 2
  set γ : ℚ := (γ_num : ℚ) / (γ_den : ℚ)
  have hγ_ne : γ ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hγ_num) (Nat.cast_ne_zero.mpr (by omega))
  let f : Fin m → ℚ := fun i => (ρ i : ℚ) * w i / (ρ_star : ℚ)
  have hρs_ne : (ρ_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_ne : ∀ i : Fin m, (ρ i : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (by have := hρ_pos i; omega)
  have hf0 : ∀ i : Fin m, f i ≠ 0 := fun i =>
    div_ne_zero (mul_ne_zero (hρ_ne i) (hw0 i)) hρs_ne
  let matEntry : RowSlab m q → (ℤ × (Fin m → ℕ)) → ℤ := fun row s =>
    match row with
    | Sum.inl p =>
      intChoose (s.1 + (K : ℤ)) p.val.1 * ∏ i : Fin m, ((s.2 i).choose (p.val.2 i) : ℤ)
    | Sum.inr β =>
      b_val s * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℤ)) *
        (ρ_star : ℤ) ^ (K - ∑ i : Fin m, s.2 i) *
        ∏ i : Fin m, (ρ i : ℤ) ^ (s.2 i - β.val i)
  let c_scale : (Fin m → ℕ) → ℚ := fun β =>
    γ * (ρ_star : ℚ) ^ K * ∏ i : Fin m, ((ρ i : ℚ) ^ (β i))⁻¹
  have hc_scale_ne : ∀ β, c_scale β ≠ 0 := fun β =>
    mul_ne_zero (mul_ne_zero hγ_ne (pow_ne_zero _ hρs_ne))
      (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ (hρ_ne i)))
  have hC_rat_eq : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        c_scale β.val * z ^ (s.1 + (K : ℤ)).toNat *
          (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
    intro β s hs
    have hyK : ∑ i : Fin m, s.2 i ≤ K := (slabS_coord_bounds hs).2.2
    dsimp only [matEntry, c_scale, f]
    push_cast
    rw [hb_eq s hs]
    change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
        (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
        (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
        (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
    by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
    · have hρ_prod : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
          (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
          (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by
        have h1 : (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
              (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have h2 : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) =
            ∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hadd : β.val i + (s.2 i - β.val i) = s.2 i := Nat.add_sub_of_le (hle i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hρ_ne i)]
        have h3 : (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) =
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ :=
          prod_inv_pow_eq Finset.univ (ρ_star : ℚ) s.2
        rw [h1]
        calc (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              ((∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
                (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹))
            = ((∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i))) *
                (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by ring
          _ = (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by rw [h2, h3]; ring
      have hρs_pow : (ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ =
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
        have hadd : (∑ i : Fin m, s.2 i) + (K - ∑ i : Fin m, s.2 i) = K := Nat.add_sub_of_le hyK
        conv_lhs => rw [← hadd, pow_add]
        field_simp [pow_ne_zero (∑ i : Fin m, s.2 i) hρs_ne]
      calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
          = γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))) := by
            rw [hρs_pow]; ring
        _ = γ * (ρ_star : ℚ) ^ K * z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) := by ring
        _ = γ * (ρ_star : ℚ) ^ K * (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
            rw [← hρ_prod]; ring
    · push Not at hle
      rcases hle with ⟨i₀, hi₀⟩
      have h0 : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [h0]; ring
  -- Step 1: Extract nonzero square minor `Δ = M_int.det ≠ 0`!
  have hrow_indep : ∀ c : RowSlab m q → ℚ,
      (∀ s ∈ slabS m q v, ∑ row : RowSlab m q, c row * (matEntry row s : ℚ) = 0) →
      ∀ row : RowSlab m q, c row = 0 := by
    intro c hvan
    let cA : ℕ × (Fin m → ℕ) → ℚ := fun p =>
      if hp : p ∈ weightSimplex m q D then c (Sum.inl ⟨p, hp⟩) else 0
    let cC : (Fin m → ℕ) → ℚ := fun β =>
      if hβ : β ∈ simplexFin m D₁ then c (Sum.inr ⟨β, hβ⟩) * c_scale β else 0
    have hrel : ∀ s ∈ slabS m q v,
        (∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
          ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ)) +
        z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) = 0 := by
      intro s hs
      have hv0 := hvan s hs
      rw [Fintype.sum_sum_type] at hv0
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D}, c (Sum.inl p) * (matEntry (Sum.inl p) s : ℚ)) =
          ∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
            ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ) := by
        refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
        dsimp only [cA, matEntry]
        rw [dif_pos p.property]; push_cast; ring
      have h2 : (∑ β : {β // β ∈ simplexFin m D₁}, c (Sum.inr β) * (matEntry (Sum.inr β) s : ℚ)) =
          z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
            (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) := by
        rw [Finset.mul_sum]
        refine sum_subtype_eq_sum (simplexFin m D₁) _ _ fun β => ?_
        rw [hC_rat_eq β s hs]
        dsimp only [cC]
        rw [dif_pos β.property]; ring
      rw [← h1, ← h2]; exact hv0
    rcases slab_joint_linear_indep hm hq v hv_mod hv_bound z hz0 hz1 f hf0 cA cC hrel with
      ⟨hcA0, hcC0⟩
    intro row
    cases row with
    | inl p =>
      have h := hcA0 p.val p.property
      dsimp only [cA] at h; rwa [dif_pos p.property] at h
    | inr β =>
      have h := hcC0 β.val β.property
      dsimp only [cC] at h; rw [dif_pos β.property] at h
      exact (mul_eq_zero.mp h).resolve_right (hc_scale_ne β.val)
  obtain ⟨T, hT_mem, hΔ_ne⟩ := exists_nonzero_minor_of_row_indep (slabS m q v) matEntry hrow_indep
  set M_int : Matrix (RowSlab m q) (RowSlab m q) ℤ :=
    Matrix.of fun row col => matEntry row (T col)
  set Δ : ℤ := M_int.det
  -- Step 2: `Q`-adic Taylor expansion and `Q ^ (∑ β, (D - ∑ β)) ∣ Δ.natAbs`!
  let coeff_β : (Fin m → ℕ) → ℕ → (Fin m → ℕ) → ℚ := fun β r τ =>
    γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β i) * (∏ i : Fin m, (w i) ^ (β i)) *
      (∏ i : Fin m, ((β i + τ i).choose (β i) : ℚ)) * (z - 1) ^ r *
      (∏ i : Fin m, (f i - 1) ^ (τ i))
  let TauBox : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range (K + 1)
  have hTaylor_row : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) := by
    intro β s hs
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    have hlhs_f : (matEntry (Sum.inr β) s : ℚ) =
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, (w i) ^ (β.val i)) *
          z ^ (s.1 + (K : ℤ)).toNat *
          ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i)) := by
      dsimp only [matEntry, f]
      push_cast
      rw [hb_eq s hs]
      change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
          (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
      by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
      · have hprod_f : ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
              ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i)) =
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
              (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) *
              ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              prod_inv_pow_eq Finset.univ (ρ_star : ℚ) (fun i => s.2 i - β.val i)]
          ring
        have hw_comb : (∏ i : Fin m, (w i) ^ (β.val i)) *
            (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) = ∏ i : Fin m, (w i) ^ (s.2 i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        have hsum_sub : ∑ i : Fin m, (s.2 i - β.val i) = (∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i := by
          have h1 : (∑ i : Fin m, β.val i) + ∑ i : Fin m, (s.2 i - β.val i) = ∑ i : Fin m, s.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          omega
        have hsum_le : ∑ i : Fin m, β.val i ≤ ∑ i : Fin m, s.2 i := Finset.sum_le_sum fun i _ => hle i
        have hρs_comb : (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ =
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
          rw [hsum_sub]
          have hadd : ((∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i) + (K - ∑ i : Fin m, s.2 i) =
              K - ∑ i : Fin m, β.val i := by omega
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero _ hρs_ne]
        rw [hprod_f]
        calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
            = γ * ((ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹) *
              ((∏ i : Fin m, w i ^ β.val i) * (∏ i : Fin m, w i ^ (s.2 i - β.val i))) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) := by
              rw [hρs_comb, hw_comb]; ring
          _ = _ := by ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0_l : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        have h0_r : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
            ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0_l, h0_r]; ring
    have hz_exp : z ^ (s.1 + (K : ℤ)).toNat =
        ∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r := by
      have hz_rew : z = (z - 1) + 1 := by ring
      conv_lhs => rw [hz_rew, add_pow]
      simp_rw [one_pow, mul_one]
      have hsub_n : (s.1 + (K : ℤ)).toNat + 1 ≤ 2 * K + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub_n)]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [intChoose_of_nonneg hxK_nn, Int.cast_natCast, mul_comm]
      · intro r _ hr_not
        simp only [Finset.mem_range, not_lt] at hr_not
        have hgt : (s.1 + (K : ℤ)).toNat < r := by omega
        rw [intChoose_of_nonneg hxK_nn, Nat.choose_eq_zero_of_lt hgt]
        simp
    have hf_exp : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
        ∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
          (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
          (∏ i : Fin m, (f i - 1) ^ (τ i)) := by
      have hy_i : ∀ i : Fin m, s.2 i ≤ K := fun i =>
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hyK
      have h1 : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
          ∏ i : Fin m, ∑ t ∈ Finset.range (K + 1),
            ((s.2 i).choose (β.val i + t) : ℚ) * ((β.val i + t).choose (β.val i) : ℚ) *
              (f i - 1) ^ t :=
        Finset.prod_congr rfl fun i _ => choose_mul_pow_sub_taylor (hy_i i) (f i)
      rw [h1, prod_sum_piFinset]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hlhs_f, hz_exp, hf_exp]
    have hmul_eq :
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) =
        ∑ r ∈ Finset.range (2 * K + 1),
          (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r)) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) := by
      have hleft : γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) =
        ∑ r ∈ Finset.range (2 * K + 1),
          γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) := Finset.mul_sum _ _ _
      rw [hleft, Finset.sum_mul]
    rw [hmul_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [coeff_β]; ring
  let lowCoeff : {β // β ∈ simplexFin m D₁} → {p // p ∈ weightSimplex m q D} → ℚ :=
    fun β p =>
      if ∀ i : Fin m, β.val i ≤ p.val.2 i then
        coeff_β β.val p.val.1 (fun i => p.val.2 i - β.val i)
      else 0
  let highSum : {β // β ∈ simplexFin m D₁} → (ℤ × (Fin m → ℕ)) → ℚ :=
    fun β s =>
      ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
        if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ))
        else 0
  have hrow_split : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      (matEntry (Sum.inr β) (T col) : ℚ) -
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
      highSum β (T col) := by
    intro β col
    have hs := hT_mem col
    rw [hTaylor_row β (T col) hs]
    have hlow_eq :
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          if q * r + ∑ i : Fin m, (β.val i + τ i) < D then
            coeff_β β.val r τ *
              ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
          else 0 := by
      rw [← Finset.sum_product']
      let LowPairs := (Finset.range (2 * K + 1) ×ˢ TauBox).filter
        (fun rt : ℕ × (Fin m → ℕ) => q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D)
      have hrhs_f : (∑ rt ∈ Finset.range (2 * K + 1) ×ˢ TauBox,
            if q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D then
              coeff_β β.val rt.1 rt.2 *
                ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ))
            else 0) =
          ∑ rt ∈ LowPairs, coeff_β β.val rt.1 rt.2 *
            ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ)) := by
        rw [← Finset.sum_filter]
      rw [hrhs_f]
      let W_ge := (weightSimplex m q D).filter (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)
      have hlhs_f : (∑ p : {p // p ∈ weightSimplex m q D},
            lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p ∈ W_ge, coeff_β β.val p.1 (fun i => p.2 i - β.val i) *
            ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
        have hsub_sum : (∑ p : {p // p ∈ weightSimplex m q D},
              lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
            ∑ p ∈ weightSimplex m q D,
              (if ∀ i : Fin m, β.val i ≤ p.2 i then
                coeff_β β.val p.1 (fun i => p.2 i - β.val i)
              else 0) * ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
          refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
          dsimp only [lowCoeff, matEntry]
          push_cast; rfl
        rw [hsub_sum, ← Finset.sum_filter_add_sum_filter_not (weightSimplex m q D)
          (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)]
        have h0 : (∑ p ∈ (weightSimplex m q D).filter (fun p => ¬ ∀ i : Fin m, β.val i ≤ p.2 i),
            (if ∀ i : Fin m, β.val i ≤ p.2 i then coeff_β β.val p.1 (fun i => p.2 i - β.val i) else 0) *
              ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ))) = 0 :=
          Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hlhs_f]
      refine Finset.sum_bij (fun p _ => (p.1, fun i => p.2 i - β.val i)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hle⟩
        have hw := (mem_weightSimplex hq1).mp hpW
        have hr_lt : p.1 < 2 * K + 1 := by
          have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq1
          dsimp only [K] at *; omega
        have hτ_mem : (fun i => p.2 i - β.val i) ∈ TauBox := by
          simp only [TauBox, Fintype.mem_piFinset, Finset.mem_range]
          intro i
          have hi : p.2 i ≤ ∑ j : Fin m, p.2 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          dsimp only [K] at *; omega
        have hadd : (fun i => β.val i + (p.2 i - β.val i)) = p.2 :=
          funext fun i => Nat.add_sub_of_le (hle i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt, hτ_mem⟩, ?_⟩
        dsimp only; rwa [hadd]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hle₁ := (Finset.mem_filter.mp hp₁).2
        have hle₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        refine Prod.ext h1 (funext fun i => ?_)
        have hi := congrFun h2 i
        have := hle₁ i; have := hle₂ i; omega
      · intro rt hrt
        rcases Finset.mem_filter.mp hrt with ⟨_, hlt_D⟩
        refine ⟨(rt.1, fun i => β.val i + rt.2 i), Finset.mem_filter.mpr
          ⟨(mem_weightSimplex hq1).mpr hlt_D, fun i => Nat.le_add_right _ _⟩, ?_⟩
        exact Prod.ext rfl (funext fun i => Nat.add_sub_cancel_left _ _)
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        have hadd : ∀ i : Fin m, β.val i + (p.2 i - β.val i) = p.2 i :=
          fun i => Nat.add_sub_of_le (hle i)
        simp_rw [hadd]
    rw [hlow_eq]
    dsimp only [highSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hlt : q * r + ∑ i : Fin m, (β.val i + τ i) < D
    · have hnot : ¬ D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_lt.mp hlt
      simp [hlt, hge]
  let lowMat : Matrix {β // β ∈ simplexFin m D₁} {p // p ∈ weightSimplex m q D} ℚ :=
    Matrix.of fun β p => -lowCoeff β p
  let E_red : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    Matrix.fromBlocks 1 0 lowMat 1
  have hE_det : E_red.det = 1 := by
    dsimp only [E_red]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let M_rat : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    M_int.map (Int.castRingHom ℚ)
  let M_red : Matrix (RowSlab m q) (RowSlab m q) ℚ := E_red * M_rat
  have hM_red_det : M_red.det = (Δ : ℚ) := by
    dsimp only [M_red, M_rat, Δ]
    rw [Matrix.det_mul, hE_det, one_mul, matrix_map_det]; rfl
  have hM_red_inl : ∀ p col, M_red (Sum.inl p) col = (matEntry (Sum.inl p) (T col) : ℚ) := by
    intro p col
    dsimp only [M_red, M_rat, M_int]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inl p) (Sum.inl x) *
            (matEntry (Sum.inl x) (T col) : ℚ)) = (matEntry (Sum.inl p) (T col) : ℚ) := by
      rw [Finset.sum_eq_single p]
      · simp [E_red, Matrix.one_apply]
      · intro x _ hne; simp [E_red, Matrix.one_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ p) h
    have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inl p) (Sum.inr x) *
            (matEntry (Sum.inr x) (T col) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [E_red]
    change (∑ x : {p // p ∈ weightSimplex m q D},
        E_red (Sum.inl p) (Sum.inl x) * (matEntry (Sum.inl x) (T col) : ℚ)) +
      (∑ x : {β // β ∈ simplexFin m D₁},
        E_red (Sum.inl p) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
    rw [h1, h2, add_zero]
  have hM_red_inr : ∀ β col, M_red (Sum.inr β) col = highSum β (T col) := by
    intro β col
    have hmul : M_red (Sum.inr β) col =
        (∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) +
          (matEntry (Sum.inr β) (T col) : ℚ) := by
      dsimp only [M_red, M_rat, M_int]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D},
            E_red (Sum.inr β) (Sum.inl p) *
              (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ) :=
        Finset.sum_congr rfl fun p _ => rfl
      have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
            E_red (Sum.inr β) (Sum.inr x) *
              (matEntry (Sum.inr x) (T col) : ℚ)) = (matEntry (Sum.inr β) (T col) : ℚ) := by
        rw [Finset.sum_eq_single β]
        · simp [E_red, Matrix.one_apply]
        · intro x _ hne; simp [E_red, Matrix.one_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ β) h
      change (∑ p : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inr β) (Sum.inl p) * (matEntry (Sum.inl p) (T col) : ℚ)) +
        (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inr β) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
      rw [h1, h2]
    rw [hmul, ← hrow_split β col]
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]; ring
  -- Construct the uniform coprime denominator `U_den` clearing denominators of all `highSum` terms!
  let f_den : Fin m → ℕ := fun i => ρ_star * w_den i
  have hf_den_pos : ∀ i : Fin m, 1 ≤ f_den i := fun i => Nat.mul_pos hρ_star_pos (hw_den_pos i)
  have hf_den_cop : ∀ i : Fin m, Nat.Coprime (f_den i) Q :=
    fun i => Nat.Coprime.mul_left hρ_star_cop (hw_cop i)
  have hf_sub1 : ∀ i : Fin m, f i - 1 = (f_num i : ℚ) * (Q : ℚ) / (f_den i : ℚ) := by
    intro i
    dsimp only [f, f_den]
    have hwd_ne : (w_den i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
    have hcong := hf_cong i
    push_cast
    calc (ρ i : ℚ) * w i / (ρ_star : ℚ) - 1
        = ((ρ i : ℚ) * w i - (ρ_star : ℚ)) / (ρ_star : ℚ) := by field_simp [hρs_ne]
      _ = ((f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ)) / (ρ_star : ℚ) := by rw [hcong]
      _ = (f_num i : ℚ) * (Q : ℚ) / ((ρ_star : ℚ) * (w_den i : ℚ)) := by
            field_simp [hρs_ne, hwd_ne]
  let U_den : ℕ :=
    γ_den * z_den ^ (2 * K) * (∏ i : Fin m, (w_den i) ^ K) * (∏ i : Fin m, (f_den i) ^ K)
  have hU_cop : Nat.Coprime U_den Q := by
    dsimp only [U_den]
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hf_den_cop i).pow_left K)
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hw_cop i).pow_left K)
    exact Nat.Coprime.mul_left hγ_cop (hz_cop.pow_left (2 * K))
  have hU_high : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      ∃ z_int : ℤ, (U_den : ℚ) * M_red (Sum.inr β) col =
        (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_int : ℚ) := by
    intro β col
    rw [hM_red_inr, Finset.mul_sum]
    have hβ_lt : ∑ i : Fin m, β.val i < D₁ := mem_simplexFin.mp β.property
    have hβ_le_D : ∑ i : Fin m, β.val i ≤ D := by dsimp only [D₁] at hβ_lt; omega
    have hβ_i_le_K : ∀ i : Fin m, β.val i ≤ K := fun i => by
      have hi : β.val i ≤ ∑ j : Fin m, β.val j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [D₁, K] at *; omega
    have hterm_int : ∀ r ∈ Finset.range (2 * K + 1), ∀ τ ∈ TauBox,
        ∃ z_rt : ℤ,
          (U_den : ℚ) *
            (if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
              coeff_β β.val r τ *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
            else 0) =
          (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_rt : ℚ) := by
      intro r hr τ hτ
      by_cases hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i)
      · simp only [hge, ↓reduceIte]
        have hr_le : r ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hτ_le : ∀ i : Fin m, τ i ≤ K := fun i =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hτ i))
        have hsum_ge : D - ∑ i : Fin m, β.val i ≤ q * r + ∑ i : Fin m, τ i := by
          rw [Finset.sum_add_distrib] at hge; omega
        set e_rem : ℕ := q * r + (∑ i : Fin m, τ i) - (D - ∑ i : Fin m, β.val i)
        let z_rt : ℤ :=
          γ_num * (z_den : ℤ) ^ (2 * K - r) * z_num ^ r *
            (∏ i : Fin m, (w_den i : ℤ) ^ (K - β.val i) * (w_num i) ^ (β.val i)) *
            (∏ i : Fin m, (f_den i : ℤ) ^ (K - τ i) * (f_num i) ^ (τ i)) *
            (ρ_star : ℤ) ^ (K - ∑ i : Fin m, β.val i) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℤ)) *
            (Q : ℤ) ^ e_rem *
            (intChoose ((T col).1 + (K : ℤ)) r *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℤ))
        refine ⟨z_rt, ?_⟩
        have hγd_ne : (γ_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzd_ne : (z_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hwd_ne : ∀ i : Fin m, (w_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
        have hfd_ne : ∀ i : Fin m, (f_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hf_den_pos i; omega)
        have hz_pow : (z_den : ℚ) ^ (2 * K) * (z - 1) ^ r =
            (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r) := by
          rw [hz_cong, div_pow, mul_pow, ← pow_mul]
          have hadd : (2 * K - r) + r = 2 * K := Nat.sub_add_cancel hr_le
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero r hzd_ne]
        have hw_pow : (∏ i : Fin m, ((w_den i : ℚ) ^ K)) * (∏ i : Fin m, (w i) ^ (β.val i)) =
            ∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ (β.val i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hw_eq i, div_pow]
          have hadd : (K - β.val i) + β.val i = K := Nat.sub_add_cancel (hβ_i_le_K i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hwd_ne i)]
        have hf_pow : (∏ i : Fin m, ((f_den i : ℚ) ^ K)) * (∏ i : Fin m, (f i - 1) ^ (τ i)) =
            (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ (τ i))) *
              (Q : ℚ) ^ (∑ i : Fin m, τ i) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hf_sub1 i, div_pow, mul_pow]
          have hadd : (K - τ i) + τ i = K := Nat.sub_add_cancel (hτ_le i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (τ i) (hfd_ne i)]
        have hQ_split : (Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i) =
            (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (Q : ℚ) ^ e_rem := by
          rw [← pow_add, ← pow_add]
          congr 1; dsimp only [e_rem]; omega
        have hγ_clear : (γ_den : ℚ) * γ = (γ_num : ℚ) := by
          dsimp only [γ]; field_simp [hγd_ne]
        dsimp only [U_den, coeff_β, z_rt]
        push_cast
        calc ((γ_den : ℚ) * (z_den : ℚ) ^ (2 * K) * (∏ i : Fin m, (w_den i : ℚ) ^ K) *
              (∏ i : Fin m, (f_den i : ℚ) ^ K)) *
              (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) * (z - 1) ^ r *
                (∏ i : Fin m, (f i - 1) ^ τ i) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)))
            = ((γ_den : ℚ) * γ) * ((z_den : ℚ) ^ (2 * K) * (z - 1) ^ r) *
                ((∏ i : Fin m, (w_den i : ℚ) ^ K) * (∏ i : Fin m, w i ^ β.val i)) *
                ((∏ i : Fin m, (f_den i : ℚ) ^ K) * (∏ i : Fin m, (f i - 1) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = (γ_num : ℚ) * ((z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r)) *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                ((∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                  (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by
              rw [hγ_clear, hz_pow, hw_pow, hf_pow]
          _ = (γ_num : ℚ) * (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = _ := by rw [hQ_split]; ring
      · simp only [hge, ↓reduceIte, mul_zero]
        exact ⟨0, by simp⟩
    let z_fn : ℕ → (Fin m → ℕ) → ℤ := fun r τ =>
      if hr : r ∈ Finset.range (2 * K + 1) then
        if hτ : τ ∈ TauBox then (hterm_int r hr τ hτ).choose else 0
      else 0
    refine ⟨∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox, z_fn r τ, ?_⟩
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    dsimp only [z_fn]
    rw [dif_pos hr, dif_pos hτ]
    exact (hterm_int r hr τ hτ).choose_spec
  choose z_high hz_high using hU_high
  let M_Z : Matrix (RowSlab m q) (RowSlab m q) ℤ := Matrix.of fun row col =>
    match row with
    | Sum.inl p => (U_den : ℤ) * matEntry (Sum.inl p) (T col)
    | Sum.inr β => z_high β col
  let rowPowQ : RowSlab m q → ℕ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr β => D - ∑ i : Fin m, β.val i
  have hscaled_mat :
      ((U_den : ℚ) • M_red) =
        Matrix.diagonal (fun row => (Q : ℚ) ^ rowPowQ row) * M_Z.map (Int.castRingHom ℚ) := by
    ext row col
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.map_apply]
    cases row with
    | inl p =>
      rw [hM_red_inl]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
    | inr β =>
      rw [hz_high β col]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
  have hdet_eq_rat :
      (U_den : ℚ) ^ Fintype.card (RowSlab m q) * (Δ : ℚ) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) * (M_Z.det : ℚ) := by
    have h1 := congrArg Matrix.det hscaled_mat
    rw [Matrix.det_smul, hM_red_det, Matrix.det_mul, Matrix.det_diagonal,
        matrix_map_det] at h1
    have hprod_Q : (∏ row : RowSlab m q, (Q : ℚ) ^ rowPowQ row) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
      rw [Fintype.prod_sum_type]
      have hinl : (∏ p : {p // p ∈ weightSimplex m q D}, (Q : ℚ) ^ rowPowQ (Sum.inl p)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [rowPowQ]
      have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, (Q : ℚ) ^ rowPowQ (Sum.inr β)) =
          (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hinl, one_mul, hinr]
    rw [hprod_Q] at h1
    exact h1
  set E_exp : ℕ := ∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)
  have hQ_dvd_Δ : Q ^ E_exp ∣ Δ.natAbs := by
    have hint_eq : (U_den : ℤ) ^ Fintype.card (RowSlab m q) * Δ =
        (Q : ℤ) ^ E_exp * M_Z.det := by exact_mod_cast hdet_eq_rat
    have hnat_eq : U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs =
        Q ^ E_exp * M_Z.det.natAbs := by
      have h := congrArg Int.natAbs hint_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hdvd_mul : Q ^ E_exp ∣ U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs :=
      ⟨M_Z.det.natAbs, hnat_eq⟩
    have hcop_pow : Nat.Coprime (Q ^ E_exp) (U_den ^ Fintype.card (RowSlab m q)) :=
      ((hU_cop.symm).pow_left E_exp).pow_right _
    exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
  have hQ_le_absΔ : ((Q : ℝ) ^ E_exp) ≤ |(Δ : ℝ)| := by
    have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hle_nat : Q ^ E_exp ≤ Δ.natAbs := Nat.le_of_dvd hΔ_pos hQ_dvd_Δ
    have hle_r : ((Q ^ E_exp : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hle_nat
    rw [Nat.cast_pow] at hle_r
    have habs_eq : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by
      have hz : ((Δ.natAbs : ℤ) : ℝ) = |(Δ : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      simpa using hz
    linarith
  -- Step 3: Archimedean Leibniz bound + `slab_height_archimedean_finish`!
  let rowBound : RowSlab m q → ℝ := fun row =>
    match row with
    | Sum.inl _ => (2 : ℝ) ^ (5 * D)
    | Sum.inr β => (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t)
  have hrowBound_nn : ∀ row, 0 ≤ rowBound row := by
    intro row; cases row <;> dsimp only [rowBound] <;> positivity
  have hEntry_le : ∀ row col : RowSlab m q, |(matEntry row (T col) : ℝ)| ≤ rowBound row := by
    intro row col
    have hs := hT_mem col
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    cases row with
    | inl p =>
      dsimp only [matEntry, rowBound]
      push_cast
      rw [abs_mul, intChoose_of_nonneg hxK_nn, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      have h1' : (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) hn_le)
      have h2' : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) ≤ (2 : ℝ) ^ K := by
        have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)) ≤ 2 ^ K := by
          calc ∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)
              ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                Finset.prod_le_prod' fun i _ => Nat.choose_le_two_pow _ _
            _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
        have hcast_prod : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) =
            ((∏ i : Fin m, ((T col).2 i).choose (p.val.2 i) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          exact Finset.prod_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
        rw [hcast_prod]; exact_mod_cast hch_prod
      have h3K_le : 3 * K ≤ 5 * D := by dsimp only [K, D]; nlinarith
      calc (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) *
            (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|)
          ≤ (2 : ℝ) ^ (2 * K) * (2 : ℝ) ^ K :=
            mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (3 * K) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (5 * D) := pow_le_pow_right₀ (by norm_num) h3K_le
    | inr β =>
      dsimp only [matEntry, rowBound]
      by_cases hle : ∀ i : Fin m, β.val i ≤ (T col).2 i
      · push_cast
        rw [abs_mul, abs_mul, abs_mul]
        have hb_le := hb_bound (T col) hs
        have hch_le : |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| ≤ (2 : ℝ) ^ K := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
          have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (β.val i)) ≤ 2 ^ K := by
            calc ∏ i : Fin m, ((T col).2 i).choose (β.val i)
                ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                  Finset.prod_le_prod' fun _ _ => Nat.choose_le_two_pow _ _
              _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
              _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
          exact_mod_cast hch_prod
        have hρ1 : |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| ≤
            Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (by positivity), mul_comm, Real.exp_mul, Real.rpow_natCast]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hρ_star_le _
        have hρ2 : |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))| ≤
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          have hpr : ∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i) ≤
              ∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hρ_le i) _
          have hps : (∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i)) =
              (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) :=
            Finset.prod_pow_eq_pow_sum _ _ _
          have hexp_pow : (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) =
              Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
            set S_diff : ℕ := ∑ i : Fin m, ((T col).2 i - β.val i)
            rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
          linarith
        have hexp_eq : Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) =
            Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
          rw [← Real.exp_add]
          congr 1
          have hsum_add : (∑ i : Fin m, β.val i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              ∑ i : Fin m, (T col).2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          have hnat_eq : (K - ∑ i : Fin m, (T col).2 i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              K - ∑ i : Fin m, β.val i := by omega
          have hcast : ((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) +
              ((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) =
              ((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) := by
            rw [← Nat.cast_add, hnat_eq]
          rw [← add_mul, hcast]
        calc |(b_val (T col) : ℝ)| * |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| *
              |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| *
              |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))|
            ≤ (B_max * (2 : ℝ) ^ K) *
              (Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
                Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t)) := by
              have hp1 := mul_le_mul hb_le hch_le (abs_nonneg _) (by positivity)
              have hp2 := mul_le_mul hρ1 hρ2 (abs_nonneg _) (by positivity)
              have hp3 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
              linarith
          _ = (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
              rw [hexp_eq]; ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0 : (∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℤ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0, mul_zero, zero_mul, zero_mul, Int.cast_zero, abs_zero]
        positivity
  let M_real : Matrix (RowSlab m q) (RowSlab m q) ℝ := M_int.map (Int.castRingHom ℝ)
  have hM_real_det : M_real.det = (Δ : ℝ) := by
    dsimp only [M_real, Δ]; rw [matrix_map_det]; rfl
  have habsΔ_raw : |(Δ : ℝ)| ≤ ((Fintype.card (RowSlab m q)).factorial : ℝ) *
      ∏ row : RowSlab m q, rowBound row := by
    rw [← hM_real_det]
    exact abs_det_le_factorial_mul_prod_row M_real rowBound hrowBound_nn hEntry_le
  have hprod_eq : (∏ row : RowSlab m q, rowBound row) =
      (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) *
        ((2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t)) := by
    rw [Fintype.prod_sum_type]
    have hinl : (∏ _p : {p // p ∈ weightSimplex m q D}, rowBound (Sum.inl _p)) =
        (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) := by
      dsimp only [rowBound]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, rowBound (Sum.inr β)) =
        (2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t) := by
      dsimp only [rowBound]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_coe, ← pow_mul, ← Real.exp_sum, ← Finset.sum_mul]
      congr 2
      have hsub_sum : (∑ x : {β // β ∈ simplexFin m D₁}, ((K - ∑ i : Fin m, x.val i : ℕ) : ℝ)) =
          ∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ) :=
        sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hsub_sum]
      have hnat_sum : ∑ β ∈ simplexFin m D₁, (K - ∑ i : Fin m, β i) =
          E_exp + (simplexFin m D₁).card * q := by
        dsimp only [E_exp]
        have h1 : ∀ β ∈ simplexFin m D₁, K - ∑ i : Fin m, β i = (D - ∑ i : Fin m, β i) + q := by
          intro β hβ
          have hlt := mem_simplexFin.mp hβ
          dsimp only [K, D₁] at *; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hcast_sum : (∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ)) =
          ((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat_sum]
      rw [hcast_sum]
    rw [hinl, hinr]
  rw [hprod_eq] at habsΔ_raw
  have hN_eq : Fintype.card (RowSlab m q) =
      (weightSimplex m q D).card + (simplexFin m D₁).card := by
    dsimp only [RowSlab, D, D₁]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hN₁_pos : 1 ≤ (simplexFin m D₁).card := by
    have hD₁_pos : 1 ≤ D₁ := by dsimp only [D₁]; omega
    have hzero_mem : (fun _ : Fin m => 0) ∈ simplexFin m D₁ := by
      rw [mem_simplexFin]; simp; omega
    exact Finset.card_pos.mpr ⟨_, hzero_mem⟩
  have hN₀_card : (weightSimplex m q D).card ≤ D * 2 ^ (D + m) := by
    calc (weightSimplex m q D).card
        ≤ (Finset.range D ×ˢ simplexFin m D).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D * (simplexFin m D).card := by simp
      _ ≤ D * 2 ^ (D + m) := Nat.mul_le_mul_left D (card_simplexFin_le_two_pow m D)
  have hE_ge : ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2 ≤ (E_exp : ℝ) := by
    have hconst : ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2 =
        ∑ _β ∈ simplexFin m D₁, (D : ℝ) / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2
        = ∑ _β ∈ simplexFin m D₁, (D : ℝ) / 2 := hconst
      _ ≤ ∑ β ∈ simplexFin m D₁, ((D - ∑ i : Fin m, β i : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          have hlt : ∑ i : Fin m, β i < D₁ := mem_simplexFin.mp hβ
          have h2 : 2 * (∑ i : Fin m, β i) < D := by dsimp only [D₁] at hlt; omega
          have h3 : D ≤ 2 * (D - ∑ i : Fin m, β i) := by omega
          have h3r : (D : ℝ) ≤ 2 * ((D - ∑ i : Fin m, β i : ℕ) : ℝ) := by exact_mod_cast h3
          linarith
      _ = (E_exp : ℝ) := by dsimp only [E_exp]; rw [Nat.cast_sum]
  exact slab_height_archimedean_finish hm hq2 hQ ht_nn ht_le hB_ge1 hN_eq hN₁_pos
    hN₀_card (card_simplexFin_le_two_pow m D₁)
    (card_weightSimplex_le_mul_two_pow_halfSimplex hq1) hE_ge hQ_le_absΔ habsΔ_raw


end Mahler1933RadicalAux
