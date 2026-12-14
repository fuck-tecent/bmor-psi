import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeyl
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeylElim

/-!
# Peluse Single-Slot Readout Base (`PeluseReadoutBase`)

Core building blocks for Part B (Single-Slot Readout) of the serial inverse geometry:
1. `SlotPeelStatement` (exact verbatim contract matching `PeluseExt.SlotPeelStatement`).
2. Explicit real phase polynomials `phasePoly`, block subdivision identities, Markov counting,
   and uniform small-scale threshold conversion.
3. Multi-block downward peeling (`peel_blocks_one_step`, `peel_blocks_to_one`) from level `r + 1`
   down to level `1`.
4. Reverse-degree Weyl elimination specialized to the terminal phase (`weyl_elim_tail_freq`).
-/

namespace Conjectures.Goldbach.Ogp07.PeluseReadout

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Verbatim Single-Slot Peeling Contract -/

/-- Exact single-slot peeling contract at tuple length `l + 1`, matching
`PeluseExt.SlotPeelStatement` definitionally. -/
def SlotPeelStatement (l : ℕ) : Prop :=
  ∀ (P : Fin (l + 1) → Polynomial ℤ) (D_max : ℕ),
    1 ≤ l → P 0 = 0 → (∀ i, (P i).eval 0 = 0) →
    (∀ i j : Fin (l + 1), i < j → (P i).natDegree < (P j).natDegree) →
    (P (Fin.last l)).natDegree ≤ D_max →
    ∃ (c B c₀ : ℝ) (Y₀ : ℕ),
      0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y : ℕ), Y₀ ≤ Y →
        let L : ℕ := Y ^ (P (Fin.last l)).natDegree
        ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
        ∀ (x₀ : ℤ) (f : Fin (l + 1) → ℤ → ℂ) (ρ : ℝ),
          0 < ρ → ρ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) → f 0 n = 0) →
          ρ * ((L : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC (R.eval (y : ℝ)) *
                ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin (l + 1), f i (x + (P i).eval y)‖ →
          ρ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ θ : ℝ,
              let f' : Fin l → ℤ → ℂ := fun i n =>
                if i.val = 0 then f 0 n * Common.eC (θ * (n : ℝ)) else f i.castSucc n
              c * ρ ^ B * ((L : ℝ) * (Y : ℝ)) ≤
                ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (R.eval (y : ℝ) + θ * (((P (Fin.last l)).eval y : ℤ) : ℝ)) *
                    ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                      ∏ i : Fin l, f' i (x + (P i.castSucc).eval y)‖

/-! ### 2. Elementary Algebraic, Polynomial, and Block-Subdivision Helpers -/

lemma eC_eq_peluse (x : ℝ) : Common.eC x = Peluse.eC x := rfl

lemma weylPolyInverse_proved : PeluseExt.WeylPolyInverseHyp :=
  Peluse.weyl_poly_inverse

lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have h1 : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a t)
    have h2 : ‖∏ i ∈ t, g i‖ ≤ 1 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

lemma deg_succ_zero_pos {r : ℕ} {P : Fin (r + 2) → Polynomial ℤ}
    (hP0 : P 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree) :
    1 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree := by
  have hLt : (0 : Fin (r + 2)) < Fin.succ (0 : Fin (r + 1)) := Fin.succ_pos 0
  have h0 : (P 0).natDegree = 0 := by rw [hP0, Polynomial.natDegree_zero]
  have hDeg := hDegMono 0 (Fin.succ (0 : Fin (r + 1))) hLt
  omega

lemma abs_eval_le_polyL1Norm_mul_pow {p : Polynomial ℤ} {Y : ℕ} (hY : 1 ≤ Y)
    {y : ℤ} (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ)) :
    |p.eval y| ≤ (PeluseExt.polyL1Norm p : ℤ) * (Y : ℤ) ^ p.natDegree := by
  rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
  have hy0 : (0 : ℤ) ≤ y := by omega
  have hY1 : (1 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hY
  rw [Polynomial.eval_eq_sum_range]
  calc
    |∑ t ∈ Finset.range (p.natDegree + 1), p.coeff t * y ^ t|
        ≤ ∑ t ∈ Finset.range (p.natDegree + 1), |p.coeff t * y ^ t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (p.natDegree + 1), ((p.coeff t).natAbs : ℤ) * (Y : ℤ) ^ p.natDegree := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htLe : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [abs_mul, Int.abs_eq_natAbs, abs_pow, abs_of_nonneg hy0]
          have hpow1 : y ^ t ≤ (Y : ℤ) ^ t := pow_le_pow_left₀ hy0 hyY t
          have hpow2 : (Y : ℤ) ^ t ≤ (Y : ℤ) ^ p.natDegree := pow_le_pow_right₀ hY1 htLe
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Nat.cast_nonneg _)
    _ = (PeluseExt.polyL1Norm p : ℤ) * (Y : ℤ) ^ p.natDegree := by
          rw [← Finset.sum_mul]
          unfold PeluseExt.polyL1Norm
          push_cast
          rfl

/-- Explicit real phase polynomial `β * X + ∑_{i > l} θ i * P i` kept during downward peeling. -/
def phasePoly {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ) (l : ℕ) (β : ℝ)
    (θ : Fin (r + 2) → ℝ) : Polynomial ℝ :=
  Polynomial.C β * Polynomial.X +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => l < i.val),
      Polynomial.C (θ i) * (P i).map (Int.castRingHom ℝ)

private lemma eval_map_intCast (p : Polynomial ℤ) (y : ℤ) :
    (p.map (Int.castRingHom ℝ)).eval (y : ℝ) = ((p.eval y : ℤ) : ℝ) := by
  have h1 := Polynomial.eval_map_apply (Int.castRingHom ℝ) (p := p) (x := y)
  simp only [eq_intCast] at h1
  exact h1

lemma phasePoly_eval {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ) (l : ℕ) (β : ℝ)
    (θ : Fin (r + 2) → ℝ) (y : ℤ) :
    (phasePoly P l β θ).eval (y : ℝ) =
      β * (y : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => l < i.val),
          θ i * (((P i).eval y : ℤ) : ℝ) := by
  unfold phasePoly
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  change Polynomial.evalRingHom (y : ℝ)
    (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => l < i.val),
      Polynomial.C (θ i) * (P i).map (Int.castRingHom ℝ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Polynomial.C (θ i) * (P i).map (Int.castRingHom ℝ)).eval (y : ℝ) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_map_intCast]

lemma phasePoly_top_eq {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ) (β : ℝ)
    (θ : Fin (r + 2) → ℝ) :
    phasePoly P (r + 1) β θ = Polynomial.C β * Polynomial.X := by
  unfold phasePoly
  have hEmp : Finset.univ.filter (fun i : Fin (r + 2) => r + 1 < i.val) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact Nat.le_of_lt_succ i.isLt
  rw [hEmp, Finset.sum_empty, add_zero]

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℝ) (D : ℕ)
    (hg : ∀ i ∈ s, (g i).natDegree ≤ D) : (∑ i ∈ s, g i).natDegree ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hg a (Finset.mem_insert_self a t)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

lemma phasePoly_natDegree_le {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (hP0 : P 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree)
    (l : ℕ) (β : ℝ) (θ : Fin (r + 2) → ℝ) :
    (phasePoly P l β θ).natDegree ≤ (P (Fin.last (r + 1))).natDegree := by
  let D : ℕ := (P (Fin.last (r + 1))).natDegree
  have hD1 : 1 ≤ D := by
    have hLt : (0 : Fin (r + 2)) < Fin.last (r + 1) := by rw [Fin.lt_def]; simp
    have h0 : (P 0).natDegree = 0 := by rw [hP0, Polynomial.natDegree_zero]
    have hDeg := hDegMono 0 (Fin.last (r + 1)) hLt
    dsimp [D]; omega
  have hDegLe : ∀ i : Fin (r + 2), (P i).natDegree ≤ D := by
    intro i
    by_cases hEq : i = Fin.last (r + 1)
    · subst hEq; exact le_rfl
    · exact (hDegMono i (Fin.last (r + 1)) (lt_of_le_of_ne (Fin.le_last i) hEq)).le
  unfold phasePoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact ((Polynomial.natDegree_C_mul_le β Polynomial.X).trans Polynomial.natDegree_X_le).trans hD1
  · refine natDegree_sum_le_of_forall _ _ D fun i _ => ?_
    exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_map_le).trans (hDegLe i)

lemma phasePoly_update_eval {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r + 1) (β : ℝ) (θ : Fin (r + 2) → ℝ) (θ_new : ℝ) (y : ℤ) :
    let idx : Fin (r + 2) := ⟨l, by omega⟩
    (phasePoly P (l - 1) β (Function.update θ idx θ_new)).eval (y : ℝ) =
      (phasePoly P l β θ).eval (y : ℝ) + θ_new * (((P idx).eval y : ℤ) : ℝ) := by
  intro idx
  rw [phasePoly_eval, phasePoly_eval]
  let S_hi := Finset.univ.filter (fun i : Fin (r + 2) => l < i.val)
  let S_lo := Finset.univ.filter (fun i : Fin (r + 2) => l - 1 < i.val)
  have hNotMem : idx ∉ S_hi := by
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, idx, not_lt]
    exact le_rfl
  have hEqSet : S_lo = insert idx S_hi := by
    ext i
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, idx]
    omega
  change β * (y : ℝ) + ∑ i ∈ S_lo, Function.update θ idx θ_new i * (((P i).eval y : ℤ) : ℝ) =
    β * (y : ℝ) + (∑ i ∈ S_hi, θ i * (((P i).eval y : ℤ) : ℝ)) + θ_new * (((P idx).eval y : ℤ) : ℝ)
  rw [hEqSet, Finset.sum_insert hNotMem, Function.update_self]
  have hCongr :
      ∑ i ∈ S_hi, Function.update θ idx θ_new i * (((P i).eval y : ℤ) : ℝ) =
        ∑ i ∈ S_hi, θ i * (((P i).eval y : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hNe : i ≠ idx := fun hEq => hNotMem (hEq ▸ hi)
    rw [Function.update_of_ne hNe]
  rw [hCongr]
  ring

/-- Subdividing a block of length `q * L` into `q` consecutive disjoint sub-blocks of length `L`. -/
lemma sum_Icc_block_subdivide (base : ℤ) (q L : ℕ) (g : ℤ → ℂ) :
    ∑ x ∈ Finset.Icc (base + 1) (base + ((q * L : ℕ) : ℤ)), g x =
      ∑ s ∈ Finset.range q,
        ∑ x ∈ Finset.Icc (base + (s : ℤ) * (L : ℤ) + 1) (base + (s : ℤ) * (L : ℤ) + (L : ℤ)), g x := by
  induction q with
  | zero =>
    have hEmp : Finset.Icc (base + 1) (base + ((0 * L : ℕ) : ℤ)) = ∅ := by
      simp only [zero_mul, Nat.cast_zero, add_zero]
      exact Finset.Icc_eq_empty (by omega)
    rw [hEmp, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih]
    let A := Finset.Icc (base + 1) (base + ((q * L : ℕ) : ℤ))
    let B := Finset.Icc (base + (q : ℤ) * (L : ℤ) + 1) (base + (q : ℤ) * (L : ℤ) + (L : ℤ))
    let C := Finset.Icc (base + 1) (base + (((q + 1) * L : ℕ) : ℤ))
    have hDisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
      rcases Finset.mem_Icc.mp hxA with ⟨_, hA2⟩
      rcases Finset.mem_Icc.mp hxB with ⟨hB1, _⟩
      push_cast at hA2
      omega
    have hUnion : C = A ∪ B := by
      ext x
      simp only [C, A, B, Finset.mem_union, Finset.mem_Icc]
      have hMul : (((q + 1) * L : ℕ) : ℤ) = (q : ℤ) * (L : ℤ) + (L : ℤ) := by push_cast; ring
      have hMul0 : ((q * L : ℕ) : ℤ) = (q : ℤ) * (L : ℤ) := by push_cast; ring
      rw [hMul, hMul0]
      have hqL0 : (0 : ℤ) ≤ (q : ℤ) * (L : ℤ) := by positivity
      have hL0 : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
      omega
    change ∑ x ∈ C, g x = (∑ x ∈ A, g x) + ∑ x ∈ B, g x
    rw [hUnion, Finset.sum_union hDisj]

/-- Factoring a sum over `Finset.range (M * q)` into a double sum over `range M` and `range q`. -/
lemma sum_range_mul_eq (M q : ℕ) (F : ℕ → ℝ) :
    ∑ m' ∈ Finset.range (M * q), F m' =
      ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range q, F (m * q + s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Uniform small-scale threshold helper: converts `c * δ ^ B ≤ Y ^ (-c_old)` into
`δ ≤ Y ^ (-c_new)` once `Y ^ (c_old / 2) ≥ c⁻¹` and `c_new ≤ c_old / (2 * B)`. -/
lemma delta_le_Y_neg_of_threshold {Y : ℕ} {δ c B c_old c_new : ℝ}
    (hY1 : 1 ≤ Y) (hδ0 : 0 < δ) (hc0 : 0 < c) (hB0 : 0 < B)
    (hc_new : c_new ≤ c_old / (2 * B))
    (hY_large : c⁻¹ ≤ (Y : ℝ) ^ (c_old / 2))
    (hSmall : c * δ ^ B ≤ (Y : ℝ) ^ (-c_old)) :
    δ ≤ (Y : ℝ) ^ (-c_new) := by
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
  have hStep1 : δ ^ B ≤ (Y : ℝ) ^ (-(c_old / 2)) := by
    have h1 : δ ^ B ≤ c⁻¹ * (Y : ℝ) ^ (-c_old) := by
      have h2 := mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr hc0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] at h2
    have h2 : c⁻¹ * (Y : ℝ) ^ (-c_old) ≤ (Y : ℝ) ^ (c_old / 2) * (Y : ℝ) ^ (-c_old) :=
      mul_le_mul_of_nonneg_right hY_large (Real.rpow_nonneg hYPos.le _)
    have h3 : (Y : ℝ) ^ (c_old / 2) * (Y : ℝ) ^ (-c_old) = (Y : ℝ) ^ (-(c_old / 2)) := by
      rw [← Real.rpow_add hYPos]
      congr 1; ring
    exact h1.trans (h2.trans_eq h3)
  have hStep2 : δ ≤ (Y : ℝ) ^ (-(c_old / (2 * B))) := by
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg hδ0.le B) hStep1 (inv_nonneg.mpr hB0.le)
    rw [← Real.rpow_mul hδ0.le, mul_inv_cancel₀ hB0.ne', Real.rpow_one] at hPow
    rw [← Real.rpow_mul hYPos.le] at hPow
    refine hPow.trans_eq ?_
    congr 1; field_simp [hB0.ne']
  exact hStep2.trans (Real.rpow_le_rpow_of_exponent_le hY1R (neg_le_neg hc_new))

/-- Markov counting bound: if `η * M * U ≤ ∑_{m < M} v m` with `0 ≤ η`, `0 < U`, `v m ≤ U`,
then at least `(η / 2) * M` indices satisfy `(η / 2) * U ≤ v m`. -/
lemma markov_good_blocks {M : ℕ} {η U : ℝ} (hη0 : 0 ≤ η) (hU : 0 < U) {v : ℕ → ℝ}
    (hvLe : ∀ m ∈ Finset.range M, v m ≤ U)
    (hSum : η * ((M : ℝ) * U) ≤ ∑ m ∈ Finset.range M, v m) :
    (η / 2) * (M : ℝ) ≤
      (((Finset.range M).filter (fun m => (η / 2) * U ≤ v m)).card : ℝ) := by
  let G := (Finset.range M).filter (fun m => (η / 2) * U ≤ v m)
  let B := (Finset.range M).filter (fun m => ¬ ((η / 2) * U ≤ v m))
  have hSplit : ∑ m ∈ Finset.range M, v m = (∑ m ∈ G, v m) + ∑ m ∈ B, v m :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun m => (η / 2) * U ≤ v m) v).symm
  have hG : ∑ m ∈ G, v m ≤ (G.card : ℝ) * U := by
    calc
      ∑ m ∈ G, v m ≤ ∑ _m ∈ G, U := Finset.sum_le_sum fun m hm => hvLe m (Finset.mem_filter.mp hm).1
      _ = (G.card : ℝ) * U := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hBCard : (B.card : ℝ) ≤ (M : ℝ) := by
    have h1 : B.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  have hB : ∑ m ∈ B, v m ≤ (M : ℝ) * ((η / 2) * U) := by
    calc
      ∑ m ∈ B, v m ≤ ∑ _m ∈ B, ((η / 2) * U) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hNot := (Finset.mem_filter.mp hm).2
            linarith
      _ = (B.card : ℝ) * ((η / 2) * U) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((η / 2) * U) := mul_le_mul_of_nonneg_right hBCard (by positivity)
  have hMul : ((η / 2) * (M : ℝ)) * U ≤ (G.card : ℝ) * U := by linarith
  exact le_of_mul_le_mul_right hMul hU

/-! ### 3. Step B1: Multi-Block Downward Peeling (`r + 1` down to `1`) -/

/-- Block correlation sum at level `l` (`1 ≤ l ≤ r + 1`) on block `m` of length `L_l = Y^deg(P l)`. -/
def blockCorr {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ) (l : ℕ) (hl : l ≤ r + 1)
    (Y : ℕ) (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ)
    (m : ℕ) (a : ℤ → ℂ) (θ : Fin (r + 2) → ℝ) : ℂ :=
  let L : ℕ := Y ^ (P ⟨l, by omega⟩).natDegree
  let x₀ : ℤ := (m : ℤ) * (L : ℤ)
  ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
    Common.eC ((phasePoly P l β θ).eval (y : ℝ)) *
      ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
        a x * ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)

lemma norm_blockCorr_le {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (l : ℕ) (hl : l ≤ r + 1) (Y : ℕ) (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ)
    (hf1 : ∀ i n, ‖f i n‖ ≤ 1) (m : ℕ) (a : ℤ → ℂ) (ha1 : ∀ n, ‖a n‖ ≤ 1)
    (θ : Fin (r + 2) → ℝ) :
    ‖blockCorr P l hl Y β f m a θ‖ ≤ ((Y ^ (P ⟨l, by omega⟩).natDegree : ℕ) : ℝ) * (Y : ℝ) := by
  let L : ℕ := Y ^ (P ⟨l, by omega⟩).natDegree
  let x₀ : ℤ := (m : ℤ) * (L : ℤ)
  unfold blockCorr
  dsimp only
  calc
    ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        Common.eC ((phasePoly P l β θ).eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
            a x * ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)‖
        ≤ ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            ‖Common.eC ((phasePoly P l β θ).eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                a x * ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), (L : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, eC_eq_peluse, Peluse.norm_eC, one_mul]
          calc
            ‖∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                a x * ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)‖
                ≤ ∑ _x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), (1 : ℝ) := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
                  rw [norm_mul]
                  have hP : ‖∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)‖ ≤ 1 :=
                    norm_prod_le_one Finset.univ _ fun i _ => hf1 _ _
                  exact (mul_le_mul (ha1 x) hP (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            _ = (L : ℝ) := by
                  have hCard : (Finset.Icc (x₀ + 1) (x₀ + (L : ℤ))).card = L := by
                    rw [Int.card_Icc]; omega
                  simp [hCard]
    _ = (L : ℝ) * (Y : ℝ) := by
          have hCardY : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
          simp only [Finset.sum_const, hCardY, nsmul_eq_mul, mul_comm]

/-- Product-rewriting helper bridging `Fin (l + 2)` to `a x * ∏ i : Fin (l + 1), ...`. -/
private lemma prod_trunc_eq_mul {r l : ℕ} (hlr : l + 1 ≤ r + 1)
    (P : Fin (r + 2) → Polynomial ℤ) (hP0 : P 0 = 0)
    (f : Fin (r + 2) → ℤ → ℂ) (a : ℤ → ℂ) (y x : ℤ) :
    let P_tr : Fin (l + 2) → Polynomial ℤ := fun i => P ⟨i.val, by omega⟩
    let f_m : Fin (l + 2) → ℤ → ℂ := fun i => if i.val = 0 then a else f ⟨i.val, by omega⟩
    ∏ i : Fin (l + 2), f_m i (x + (P_tr i).eval y) =
      a x * ∏ i : Fin (l + 1), f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
  intro P_tr f_m
  rw [Fin.prod_univ_succ]
  congr 1
  change (if (0 : ℕ) = 0 then a else f ⟨0, by omega⟩) (x + (P 0).eval y) = a x
  simp only [↓reduceIte, hP0, Polynomial.eval_zero, add_zero]

/-- Product-rewriting helper after peeling slot `l + 1` down to `Fin (l + 1)`. -/
private lemma prod_peeled_eq_mul {r l : ℕ} (hlr : l + 1 ≤ r + 1)
    (P : Fin (r + 2) → Polynomial ℤ) (hP0 : P 0 = 0)
    (f : Fin (r + 2) → ℤ → ℂ) (a : ℤ → ℂ) (θ_new : ℝ) (y x : ℤ) :
    let P_tr : Fin (l + 2) → Polynomial ℤ := fun i => P ⟨i.val, by omega⟩
    let f_m : Fin (l + 2) → ℤ → ℂ := fun i => if i.val = 0 then a else f ⟨i.val, by omega⟩
    let f' : Fin (l + 1) → ℤ → ℂ := fun i n =>
      if i.val = 0 then f_m 0 n * Common.eC (θ_new * (n : ℝ)) else f_m i.castSucc n
    ∏ i : Fin (l + 1), f' i (x + (P_tr i.castSucc).eval y) =
      (a x * Common.eC (θ_new * (x : ℝ))) *
        ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
  intro P_tr f_m f'
  rw [Fin.prod_univ_succ]
  congr 1
  change (if (0 : ℕ) = 0 then (if (0 : ℕ) = 0 then a else f ⟨0, by omega⟩) (x + (P 0).eval y) *
    Common.eC (θ_new * ((x + (P 0).eval y : ℤ) : ℝ)) else _) = a x * Common.eC (θ_new * (x : ℝ))
  simp only [↓reduceIte, hP0, Polynomial.eval_zero, add_zero]

/-- Single downward multi-block peel step from level `l + 1` to level `l` (`1 ≤ l`, `l + 1 ≤ r + 1`). -/
lemma peel_blocks_one_step {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (hP0 : P 0 = 0) (hEval0 : ∀ i : Fin (r + 2), (P i).eval 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree)
    {l : ℕ} (hl1 : 1 ≤ l) (hlr : l + 1 ≤ r + 1)
    (hPeel : SlotPeelStatement (l + 1)) :
    ∃ (c_p B_p c₀_p : ℝ) (Y₀_p : ℕ),
      0 < c_p ∧ c_p ≤ 1 ∧ 1 ≤ B_p ∧ 0 < c₀_p ∧ 1 ≤ Y₀_p ∧
      ∀ (Y M : ℕ) (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ) (η : ℝ)
        (a : ℕ → ℤ → ℂ) (θ : ℕ → Fin (r + 2) → ℝ),
        Y₀_p ≤ Y → 1 ≤ M → 0 < η → η ≤ 1 →
        (∀ i n, ‖f i n‖ ≤ 1) →
        (∀ (m : ℕ) (n : ℤ), ‖a m n‖ ≤ 1) →
        (∀ (m : ℕ) (n : ℤ),
            n ∉ Finset.Icc ((m : ℤ) * ((Y ^ (P ⟨l + 1, by omega⟩).natDegree : ℕ) : ℤ) + 1)
              ((m : ℤ) * ((Y ^ (P ⟨l + 1, by omega⟩).natDegree : ℕ) : ℤ) +
                ((Y ^ (P ⟨l + 1, by omega⟩).natDegree : ℕ) : ℤ)) → a m n = 0) →
        η * ((((M * Y ^ (P ⟨l + 1, by omega⟩).natDegree : ℕ) : ℝ)) * (Y : ℝ)) ≤
          ∑ m ∈ Finset.range M, ‖blockCorr P (l + 1) hlr Y β f m (a m) (θ m)‖ →
        η / 2 ≤ (Y : ℝ) ^ (-c₀_p) ∨
          let q_step : ℕ := Y ^ ((P ⟨l + 1, by omega⟩).natDegree - (P ⟨l, by omega⟩).natDegree)
          ∃ (a' : ℕ → ℤ → ℂ) (θ' : ℕ → Fin (r + 2) → ℝ),
            (∀ (m' : ℕ) (n : ℤ), ‖a' m' n‖ ≤ 1) ∧
            (∀ (m' : ℕ) (n : ℤ),
                n ∉ Finset.Icc ((m' : ℤ) * ((Y ^ (P ⟨l, by omega⟩).natDegree : ℕ) : ℤ) + 1)
                  ((m' : ℤ) * ((Y ^ (P ⟨l, by omega⟩).natDegree : ℕ) : ℤ) +
                    ((Y ^ (P ⟨l, by omega⟩).natDegree : ℕ) : ℤ)) → a' m' n = 0) ∧
            c_p * (η / 2) ^ (B_p + 1) *
              ((((M * q_step) * Y ^ (P ⟨l, by omega⟩).natDegree : ℕ) : ℝ) * (Y : ℝ)) ≤
              ∑ m' ∈ Finset.range (M * q_step),
                ‖blockCorr P l (by omega) Y β f m' (a' m') (θ' m')‖ := by
  let D_max : ℕ := (P (Fin.last (r + 1))).natDegree
  let P_tr : Fin (l + 2) → Polynomial ℤ := fun i => P ⟨i.val, by omega⟩
  have hPtr0 : P_tr 0 = 0 := hP0
  have hPtrEval : ∀ i : Fin (l + 2), (P_tr i).eval 0 = 0 := fun i => hEval0 _
  have hPtrMono : ∀ i j : Fin (l + 2), i < j → (P_tr i).natDegree < (P_tr j).natDegree :=
    fun i j hij => hDegMono ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.lt_def.mpr hij)
  have hPtrTop : (P_tr (Fin.last (l + 1))).natDegree ≤ D_max := by
    by_cases hEq : (⟨l + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1)
    · have hEq' : P_tr (Fin.last (l + 1)) = P (Fin.last (r + 1)) := by
        dsimp [P_tr, Fin.last]; exact congrArg P hEq
      rw [hEq']
    · exact (hDegMono ⟨l + 1, by omega⟩ (Fin.last (r + 1))
        (lt_of_le_of_ne (Fin.le_last _) hEq)).le
  obtain ⟨c_p, B_p, c₀_p, Y₀_p, hcp0, hcp1, hBp1, hc₀p0, hY₀p1, hStepPeel⟩ :=
    hPeel P_tr D_max (by omega) hPtr0 hPtrEval hPtrMono hPtrTop
  refine ⟨c_p, B_p, c₀_p, Y₀_p, hcp0, hcp1, hBp1, hc₀p0, hY₀p1, ?_⟩
  intro Y M β f η a θ hY hM hη0 hη1 hf1 ha1 haSupp hSum
  have hY1 : 1 ≤ Y := hY₀p1.trans hY
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let L_hi : ℕ := Y ^ (P ⟨l + 1, by omega⟩).natDegree
  let L_lo : ℕ := Y ^ (P ⟨l, by omega⟩).natDegree
  let q_step : ℕ := Y ^ ((P ⟨l + 1, by omega⟩).natDegree - (P ⟨l, by omega⟩).natDegree)
  have hDegLt : (P ⟨l, by omega⟩).natDegree < (P ⟨l + 1, by omega⟩).natDegree :=
    hDegMono ⟨l, by omega⟩ ⟨l + 1, by omega⟩ (Fin.lt_def.mpr (by simp))
  have hLhiEq : L_hi = q_step * L_lo := by
    dsimp [L_hi, q_step, L_lo]
    rw [← pow_add, Nat.sub_add_cancel hDegLt.le]
  have hLhiPos : 1 ≤ L_hi := Nat.one_le_pow _ _ (by omega)
  have hqPos : 1 ≤ q_step := Nat.one_le_pow _ _ (by omega)
  have hLhiPosR : (0 : ℝ) < (L_hi : ℝ) := by exact_mod_cast (show 0 < L_hi by omega)
  by_cases hSmall : η / 2 ≤ (Y : ℝ) ^ (-c₀_p)
  · exact Or.inl hSmall
  · right
    let Good := (Finset.range M).filter
      (fun m => (η / 2) * ((L_hi : ℝ) * (Y : ℝ)) ≤ ‖blockCorr P (l + 1) hlr Y β f m (a m) (θ m)‖)
    have hGoodCard : (η / 2) * (M : ℝ) ≤ (Good.card : ℝ) := by
      have hLHS : η * ((M : ℝ) * ((L_hi : ℝ) * (Y : ℝ))) = η * (((M * L_hi : ℕ) : ℝ) * (Y : ℝ)) := by
        push_cast; ring
      exact markov_good_blocks hη0.le (mul_pos hLhiPosR hYPos)
        (fun m _ => norm_blockCorr_le P (l + 1) hlr Y β f hf1 m (a m) (ha1 m) (θ m))
        (hLHS.le.trans hSum)
    have hPeelGood : ∀ m ∈ Good, ∃ θ_new : ℝ,
        let a_new : ℤ → ℂ := fun x => a m x * Common.eC (θ_new * (x : ℝ))
        let θ_upd : Fin (r + 2) → ℝ := Function.update (θ m) ⟨l + 1, by omega⟩ θ_new
        let x₀ : ℤ := (m : ℤ) * (L_hi : ℤ)
        c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC ((phasePoly P l β θ_upd).eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_hi : ℤ)),
                a_new x * ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y)‖ := by
      intro m hm
      have hmBound := (Finset.mem_filter.mp hm).2
      let R_m : Polynomial ℝ := phasePoly P (l + 1) β (θ m)
      have hRdeg : R_m.natDegree ≤ D_max := phasePoly_natDegree_le P hP0 hDegMono (l + 1) β (θ m)
      let f_m : Fin (l + 2) → ℤ → ℂ := fun i =>
        if i.val = 0 then a m else f ⟨i.val, by omega⟩
      have hfm1 : ∀ i n, ‖f_m i n‖ ≤ 1 := by
        intro i n; dsimp [f_m]; split_ifs
        · exact ha1 m n
        · exact hf1 _ n
      have hfm0 : ∀ n : ℤ, n ∉ Finset.Icc ((m : ℤ) * (L_hi : ℤ) + 1) ((m : ℤ) * (L_hi : ℤ) + (L_hi : ℤ)) →
          f_m 0 n = 0 := fun n hn => by
        change (if (0 : ℕ) = 0 then a m else f ⟨0, by omega⟩) n = 0
        simp only [↓reduceIte]; exact haSupp m n hn
      have hCorrIn : (η / 2) * ((L_hi : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC (R_m.eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc ((m : ℤ) * (L_hi : ℤ) + 1) ((m : ℤ) * (L_hi : ℤ) + (L_hi : ℤ)),
                ∏ i : Fin (l + 2), f_m i (x + (P_tr i).eval y)‖ := by
        refine hmBound.trans_eq ?_
        unfold blockCorr
        exact congrArg norm (Finset.sum_congr rfl fun y _ => congrArg _
          (Finset.sum_congr rfl fun x _ => (prod_trunc_eq_mul hlr P hP0 f (a m) y x).symm))
      rcases hStepPeel Y hY R_m hRdeg ((m : ℤ) * (L_hi : ℤ)) f_m (η / 2)
          (by linarith) (by linarith) hfm1 hfm0 hCorrIn with hBad | ⟨θ_new, hOut⟩
      · exact False.elim (hSmall hBad)
      · refine ⟨θ_new, ?_⟩
        refine hOut.trans_eq ?_
        refine congrArg norm (Finset.sum_congr rfl fun y _ => ?_)
        have hPhEq : R_m.eval (y : ℝ) + θ_new * (((P_tr (Fin.last (l + 1))).eval y : ℤ) : ℝ) =
            (phasePoly P l β (Function.update (θ m) ⟨l + 1, by omega⟩ θ_new)).eval (y : ℝ) := by
          have hUp := phasePoly_update_eval P (l := l + 1) (by omega) hlr β (θ m) θ_new y
          simp only [Nat.add_sub_cancel] at hUp
          exact hUp.symm
        rw [hPhEq]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => prod_peeled_eq_mul hlr P hP0 f (a m) θ_new y x)
    let θ_pick : ℕ → ℝ := fun m => if hm : m ∈ Good then (hPeelGood m hm).choose else 0
    let a' : ℕ → ℤ → ℂ := fun m' x =>
      let m := m' / q_step
      if m ∈ Good ∧ x ∈ Finset.Icc ((m' : ℤ) * (L_lo : ℤ) + 1) ((m' : ℤ) * (L_lo : ℤ) + (L_lo : ℤ))
      then a m x * Common.eC (θ_pick m * (x : ℝ))
      else 0
    let θ' : ℕ → Fin (r + 2) → ℝ := fun m' =>
      Function.update (θ (m' / q_step)) ⟨l + 1, by omega⟩ (θ_pick (m' / q_step))
    refine ⟨a', θ', ?_, ?_, ?_⟩
    · intro m' x
      dsimp [a']; split_ifs
      · rw [norm_mul, eC_eq_peluse, Peluse.norm_eC, mul_one]; exact ha1 _ x
      · rw [norm_zero]; exact zero_le_one
    · intro m' x hx
      dsimp [a']
      have hNot : ¬ (m' / q_step ∈ Good ∧
          x ∈ Finset.Icc ((m' : ℤ) * (L_lo : ℤ) + 1) ((m' : ℤ) * (L_lo : ℤ) + (L_lo : ℤ))) :=
        fun h => hx h.2
      simp only [eq_false hNot, ↓reduceIte]
    · have hPerGood : ∀ m ∈ Good,
          c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ)) ≤
            ∑ s ∈ Finset.range q_step,
              ‖blockCorr P l (by omega) Y β f (m * q_step + s) (a' (m * q_step + s)) (θ' (m * q_step + s))‖ := by
        intro m hm
        have hSpec := (hPeelGood m hm).choose_spec
        have hθp : θ_pick m = (hPeelGood m hm).choose := by
          dsimp [θ_pick]; simp only [eq_true hm, ↓reduceDIte]
        have hEqSum :
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC ((phasePoly P l β (Function.update (θ m) ⟨l + 1, by omega⟩ (θ_pick m))).eval (y : ℝ)) *
                ∑ x ∈ Finset.Icc ((m : ℤ) * (L_hi : ℤ) + 1) ((m : ℤ) * (L_hi : ℤ) + (L_hi : ℤ)),
                  (a m x * Common.eC (θ_pick m * (x : ℝ))) *
                    ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) =
            ∑ s ∈ Finset.range q_step,
              blockCorr P l (by omega) Y β f (m * q_step + s) (a' (m * q_step + s)) (θ' (m * q_step + s)) := by
          have hSubX : ∀ y : ℤ,
              ∑ x ∈ Finset.Icc ((m : ℤ) * (L_hi : ℤ) + 1) ((m : ℤ) * (L_hi : ℤ) + (L_hi : ℤ)),
                (a m x * Common.eC (θ_pick m * (x : ℝ))) *
                  ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) =
              ∑ s ∈ Finset.range q_step,
                ∑ x ∈ Finset.Icc (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + 1)
                    (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + (L_lo : ℤ)),
                  a' (m * q_step + s) x *
                    ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
            intro y
            have h1 := sum_Icc_block_subdivide ((m : ℤ) * (L_hi : ℤ)) q_step L_lo
              (fun x => (a m x * Common.eC (θ_pick m * (x : ℝ))) *
                ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y))
            rw [← hLhiEq] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsLt : s < q_step := Finset.mem_range.mp hs
            have hDiv : (m * q_step + s) / q_step = m := by
              rw [mul_comm m q_step, Nat.mul_add_div (lt_of_lt_of_le Nat.zero_lt_one hqPos),
                Nat.div_eq_of_lt hsLt, add_zero]
            have hBase : (m : ℤ) * (L_hi : ℤ) + (s : ℤ) * (L_lo : ℤ) =
                ((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) := by
              rw [hLhiEq]; push_cast; ring
            rw [hBase]
            refine Finset.sum_congr rfl fun x hx => ?_
            dsimp only [a']
            rw [hDiv]
            have hCond : m ∈ Good ∧
                x ∈ Finset.Icc (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + 1)
                  (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + (L_lo : ℤ)) := ⟨hm, hx⟩
            simp only [eq_true hCond, ↓reduceIte]
          calc
            _ = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ s ∈ Finset.range q_step,
                  Common.eC ((phasePoly P l β (Function.update (θ m) ⟨l + 1, by omega⟩ (θ_pick m))).eval (y : ℝ)) *
                    ∑ x ∈ Finset.Icc (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + 1)
                        (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + (L_lo : ℤ)),
                      a' (m * q_step + s) x *
                        ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
                  refine Finset.sum_congr rfl fun y _ => by rw [hSubX y, Finset.mul_sum]
            _ = ∑ s ∈ Finset.range q_step, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC ((phasePoly P l β (Function.update (θ m) ⟨l + 1, by omega⟩ (θ_pick m))).eval (y : ℝ)) *
                    ∑ x ∈ Finset.Icc (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + 1)
                        (((m * q_step + s : ℕ) : ℤ) * (L_lo : ℤ) + (L_lo : ℤ)),
                      a' (m * q_step + s) x *
                        ∏ i : Fin l, f ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) :=
                  Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun s hs => ?_
                  have hsLt : s < q_step := Finset.mem_range.mp hs
                  have hDiv : (m * q_step + s) / q_step = m := by
                    rw [mul_comm m q_step, Nat.mul_add_div (lt_of_lt_of_le Nat.zero_lt_one hqPos),
                      Nat.div_eq_of_lt hsLt, add_zero]
                  unfold blockCorr
                  dsimp only [θ']
                  rw [hDiv]
        rw [← hθp] at hSpec
        exact hSpec.trans (by rw [hEqSum]; exact norm_sum_le _ _)
      have hTotal :
          (Good.card : ℝ) * (c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ))) ≤
            ∑ m' ∈ Finset.range (M * q_step),
              ‖blockCorr P l (by omega) Y β f m' (a' m') (θ' m')‖ := by
        rw [sum_range_mul_eq]
        calc
          (Good.card : ℝ) * (c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ)))
              = ∑ _m ∈ Good, (c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ))) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ Good, ∑ s ∈ Finset.range q_step,
                ‖blockCorr P l (by omega) Y β f (m * q_step + s) (a' (m * q_step + s)) (θ' (m * q_step + s))‖ :=
                Finset.sum_le_sum hPerGood
          _ ≤ ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range q_step,
                ‖blockCorr P l (by omega) Y β f (m * q_step + s) (a' (m * q_step + s)) (θ' (m * q_step + s))‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hMulEq : (M * q_step) * L_lo = M * L_hi := by rw [hLhiEq]; ring
      have hStepPow : (η / 2) ^ (B_p + 1) = (η / 2) * (η / 2) ^ B_p := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      have hLHS :
          c_p * (η / 2) ^ (B_p + 1) * ((((M * q_step) * L_lo : ℕ) : ℝ) * (Y : ℝ)) =
            ((η / 2) * (M : ℝ)) * (c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ))) := by
        rw [hMulEq, hStepPow]; push_cast; ring
      rw [hLHS]
      have hFacNonneg : 0 ≤ c_p * (η / 2) ^ B_p * ((L_hi : ℝ) * (Y : ℝ)) := by
        have : 0 ≤ (η / 2) ^ B_p := Real.rpow_nonneg (by linarith) B_p
        positivity
      exact (mul_le_mul_of_nonneg_right hGoodCard hFacNonneg).trans hTotal

/-- Iterated downward multi-block peel from level `k + 1` all the way down to level `1`. -/
lemma peel_blocks_to_one {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (hP0 : P 0 = 0) (hEval0 : ∀ i : Fin (r + 2), (P i).eval 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree)
    (hPeel : ∀ l, 1 ≤ l → SlotPeelStatement l) :
    ∀ (k : ℕ) (hkr : k ≤ r),
      ∃ (c_k B_k c₀_k : ℝ) (Y₀_k : ℕ),
        0 < c_k ∧ c_k ≤ 1 ∧ 1 ≤ B_k ∧ 0 < c₀_k ∧ 1 ≤ Y₀_k ∧
        ∀ (Y M : ℕ) (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ) (η : ℝ)
          (a : ℕ → ℤ → ℂ) (θ : ℕ → Fin (r + 2) → ℝ),
          Y₀_k ≤ Y → 1 ≤ M → 0 < η → η ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ (m : ℕ) (n : ℤ), ‖a m n‖ ≤ 1) →
          (∀ (m : ℕ) (n : ℤ),
              n ∉ Finset.Icc ((m : ℤ) * ((Y ^ (P ⟨k + 1, by omega⟩).natDegree : ℕ) : ℤ) + 1)
                ((m : ℤ) * ((Y ^ (P ⟨k + 1, by omega⟩).natDegree : ℕ) : ℤ) +
                  ((Y ^ (P ⟨k + 1, by omega⟩).natDegree : ℕ) : ℤ)) → a m n = 0) →
          η * ((((M * Y ^ (P ⟨k + 1, by omega⟩).natDegree : ℕ) : ℝ)) * (Y : ℝ)) ≤
            ∑ m ∈ Finset.range M, ‖blockCorr P (k + 1) (by omega) Y β f m (a m) (θ m)‖ →
          η ≤ (Y : ℝ) ^ (-c₀_k) ∨
            ∃ (M₁ : ℕ) (a₁ : ℕ → ℤ → ℂ) (θ₁ : ℕ → Fin (r + 2) → ℝ),
              1 ≤ M₁ ∧
              M₁ * Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree =
                M * Y ^ (P ⟨k + 1, by omega⟩).natDegree ∧
              (∀ (m : ℕ) (n : ℤ), ‖a₁ m n‖ ≤ 1) ∧
              c_k * η ^ B_k *
                (((M₁ * Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree : ℕ) : ℝ) * (Y : ℝ)) ≤
                ∑ m ∈ Finset.range M₁,
                  ‖blockCorr P 1 (by omega) Y β f m (a₁ m) (θ₁ m)‖ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, 1, 1, 1, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl, ?_⟩
    intro Y M β f η a θ _ hM _ _ _ ha1 _ hSum
    right
    refine ⟨M, a, θ, hM, rfl, ha1, ?_⟩
    simpa [Real.rpow_one] using hSum
  | succ k ih =>
    intro hkr
    obtain ⟨c_ih, B_ih, c₀_ih, Y₀_ih, hcih0, hcih1, hBih1, hc₀ih0, hY₀ih1, hRunIH⟩ :=
      ih (by omega)
    obtain ⟨c_p, B_p, c₀_p, Y₀_p, hcp0, hcp1, hBp1, hc₀p0, hY₀p1, hRunStep⟩ :=
      peel_blocks_one_step P hP0 hEval0 hDegMono (l := k + 1) (by omega) (by omega) (hPeel (k + 2) (by omega))
    let c_step : ℝ := c_p * (1 / 2 : ℝ) ^ (B_p + 1)
    have hcstep0 : 0 < c_step := mul_pos hcp0 (Real.rpow_pos_of_pos (by norm_num) _)
    have hcstep1 : c_step ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ (B_p + 1) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
      dsimp [c_step]; nlinarith
    let c_new : ℝ := c_ih * c_step ^ B_ih
    let B_new : ℝ := (B_p + 1) * B_ih
    let c₀_new : ℝ := min (c₀_p / 2) (c₀_ih / (2 * (B_p + 1)))
    have hcnew0 : 0 < c_new := mul_pos hcih0 (Real.rpow_pos_of_pos hcstep0 _)
    have hcnew1 : c_new ≤ 1 := by
      have h1 : c_step ^ B_ih ≤ 1 := Real.rpow_le_one hcstep0.le hcstep1 (by linarith)
      dsimp [c_new]; nlinarith
    have hBnew1 : 1 ≤ B_new := by dsimp [B_new]; nlinarith
    have hc₀new0 : 0 < c₀_new := lt_min (by positivity) (by positivity)
    let Y_thr1 : ℕ := ⌈(2 : ℝ) ^ (2 / c₀_p)⌉₊ + 2
    let Y_thr2 : ℕ := ⌈c_step⁻¹ ^ (2 / c₀_ih)⌉₊ + 2
    let Y₀_new : ℕ := max (max Y₀_ih Y₀_p) (max Y_thr1 Y_thr2)
    have hY₀new1 : 1 ≤ Y₀_new := le_trans hY₀ih1 (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨c_new, B_new, c₀_new, Y₀_new, hcnew0, hcnew1, hBnew1, hc₀new0, hY₀new1, ?_⟩
    intro Y M β f η a θ hY hM hη0 hη1 hf1 ha1 haSupp hSum
    have hYih : Y₀_ih ≤ Y := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hY
    have hYp : Y₀_p ≤ Y := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hY
    have hY1 : 1 ≤ Y := hY₀new1.trans hY
    rcases hRunStep Y M β f η a θ hYp hM hη0 hη1 hf1 ha1 haSupp hSum with hSmall1 | ⟨a', θ', ha'1, ha'Supp, hSum'⟩
    · left
      have h2Le : (2 : ℝ) ≤ (Y : ℝ) ^ (c₀_p / 2) := by
        have hYge : (Y_thr1 : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hY
        have hCeil : (2 : ℝ) ^ (2 / c₀_p) ≤ (Y : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp [Y_thr1] at hYge; push_cast at hYge; linarith)
        have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hCeil (by positivity : 0 ≤ c₀_p / 2)
        rw [← Real.rpow_mul (by norm_num)] at hPow
        have hCancel : (2 / c₀_p) * (c₀_p / 2) = 1 := by field_simp [hc₀p0.ne']
        rwa [hCancel, Real.rpow_one] at hPow
      have hEq1 : (1 / 2 : ℝ) * η ^ (1 : ℝ) ≤ (Y : ℝ) ^ (-c₀_p) := by rw [Real.rpow_one]; linarith
      exact delta_le_Y_neg_of_threshold hY1 hη0 (by norm_num) zero_lt_one
        (by dsimp [c₀_new]; exact (min_le_left _ _).trans (by ring_nf; rfl))
        (by simpa using h2Le) hEq1
    · let q_step : ℕ := Y ^ ((P ⟨k + 2, by omega⟩).natDegree - (P ⟨k + 1, by omega⟩).natDegree)
      have hqPos : 1 ≤ q_step := Nat.one_le_pow _ _ (by omega)
      have hMq1 : 1 ≤ M * q_step := Nat.mul_pos hM hqPos
      let η' : ℝ := c_step * η ^ (B_p + 1)
      have hη'Eq : c_p * (η / 2) ^ (B_p + 1) = η' := by
        dsimp [η', c_step]
        rw [div_eq_mul_inv, mul_comm η, Real.mul_rpow (by norm_num) hη0.le, one_div]
        ring
      have hη'0 : 0 < η' := mul_pos hcstep0 (Real.rpow_pos_of_pos hη0 _)
      have hη'1 : η' ≤ 1 := by
        have h1 : η ^ (B_p + 1) ≤ 1 := Real.rpow_le_one hη0.le hη1 (by linarith)
        dsimp [η']; nlinarith
      rw [hη'Eq] at hSum'
      rcases hRunIH Y (M * q_step) β f η' a' θ' hYih hMq1 hη'0 hη'1 hf1 ha'1 ha'Supp hSum' with
          hSmall2 | ⟨M₁, a₁, θ₁, hM₁1, hM₁Eq, ha₁1, hSum₁⟩
      · left
        have hInvLe : c_step⁻¹ ≤ (Y : ℝ) ^ (c₀_ih / 2) := by
          have hYge : (Y_thr2 : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hY
          have hCeil : c_step⁻¹ ^ (2 / c₀_ih) ≤ (Y : ℝ) :=
            (Nat.le_ceil _).trans (by dsimp [Y_thr2] at hYge; push_cast at hYge; linarith)
          have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hcstep0.le) _) hCeil
            (by positivity : 0 ≤ c₀_ih / 2)
          rw [← Real.rpow_mul (inv_nonneg.mpr hcstep0.le)] at hPow
          have hCancel : (2 / c₀_ih) * (c₀_ih / 2) = 1 := by field_simp [hc₀ih0.ne']
          rwa [hCancel, Real.rpow_one] at hPow
        exact delta_le_Y_neg_of_threshold hY1 hη0 hcstep0 (by linarith)
          (min_le_right _ _) hInvLe hSmall2
      · right
        have hDegLt : (P ⟨k + 1, by omega⟩).natDegree < (P ⟨k + 2, by omega⟩).natDegree :=
          hDegMono ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by simp))
        have hMulEq : (M * q_step) * Y ^ (P ⟨k + 1, by omega⟩).natDegree =
            M * Y ^ (P ⟨k + 2, by omega⟩).natDegree := by
          rw [mul_assoc]; congr 1
          dsimp [q_step]; rw [← pow_add, Nat.sub_add_cancel hDegLt.le]
        have hCoeffEq : c_ih * η' ^ B_ih = c_new * η ^ B_new := by
          dsimp [η', c_new, B_new]
          rw [Real.mul_rpow hcstep0.le (Real.rpow_nonneg hη0.le _), ← Real.rpow_mul hη0.le]
          ring
        refine ⟨M₁, a₁, θ₁, hM₁1, hM₁Eq.trans hMulEq, ha₁1, ?_⟩
        rwa [hCoeffEq] at hSum₁

/-! ### 4. Reverse-Degree Weyl Elimination for the Terminal Phase -/

/-- Reverse-degree Weyl elimination specialized to the terminal phase
`phasePoly P 1 β θ y + α * (P 1).eval y` under `β = 0 ∨ 2 ≤ deg (P 1)`. -/
lemma weyl_elim_tail_freq {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (hP0 : P 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree) :
    ∃ (C_w B_w : ℝ), 1 ≤ C_w ∧ 1 ≤ B_w ∧
      ∀ (Y : ℕ), 1 ≤ Y →
      ∀ (β : ℝ) (θ : Fin (r + 2) → ℝ) (α γ : ℝ),
        (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree) →
        0 < γ → γ ≤ 1 →
        γ * (Y : ℝ) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC ((phasePoly P 1 β θ).eval (y : ℝ) +
              α * (((P (Fin.succ (0 : Fin (r + 1)))).eval y : ℤ) : ℝ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C_w * γ ^ (-B_w) ∧
          Peluse.distInt ((q : ℝ) * α) ≤
            C_w * γ ^ (-B_w) / (Y : ℝ) ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree := by
  by_cases hDeg2 : 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree
  · let Q_ext : Fin (r + 2) → Polynomial ℤ := fun i => if i = 0 then Polynomial.X else P i
    have hQ0Deg : 1 ≤ (Q_ext 0).natDegree := by dsimp [Q_ext]; simp
    have hQMono : ∀ i j : Fin (r + 2), i < j → (Q_ext i).natDegree < (Q_ext j).natDegree := by
      intro i j hij
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := ne_of_gt hij
        dsimp [Q_ext]
        simp only [↓reduceIte, eq_false hj0, Polynomial.natDegree_X]
        by_cases hj1 : j = Fin.succ (0 : Fin (r + 1))
        · subst hj1; omega
        · have h1Lt : Fin.succ (0 : Fin (r + 1)) < j := by
            rw [Fin.lt_def]
            have hNe1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            have hPos : 0 < j.val := hij
            simp only [Fin.val_succ, Fin.val_zero]; omega
          have hLt := hDegMono (Fin.succ 0) j h1Lt
          omega
      · have hj0 : j ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero i) hij
        dsimp [Q_ext]
        simp only [eq_false hi0, eq_false hj0, ↓reduceIte]
        exact hDegMono i j hij
    obtain ⟨C_el, B_el, D_el, hCel1, hBel1, _hDel1, hElim⟩ :=
      PeluseExt.reverse_deg_weyl_elim weylPolyInverse_proved Q_ext hQ0Deg hQMono
    refine ⟨C_el, B_el, hCel1, hBel1, ?_⟩
    intro Y hY β θ α γ _ hγ0 hγ1 hSum
    have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    let βv : Fin (r + 2) → ℝ := fun i =>
      if i = 0 then β else if i = Fin.succ (0 : Fin (r + 1)) then α else θ i
    have hPhase : ∀ y : ℤ,
        (phasePoly P 1 β θ).eval (y : ℝ) + α * (((P (Fin.succ (0 : Fin (r + 1)))).eval y : ℤ) : ℝ) =
          ∑ i : Fin (r + 2), βv i * (((Q_ext i).eval (0 + (1 : ℤ) * y) : ℤ) : ℝ) := by
      intro y
      rw [phasePoly_eval]
      let S_gt := Finset.univ.filter (fun i : Fin (r + 2) => 1 < i.val)
      have hSplit :
          ∑ i : Fin (r + 2), βv i * (((Q_ext i).eval (0 + (1 : ℤ) * y) : ℤ) : ℝ) =
            βv 0 * (((Q_ext 0).eval y : ℤ) : ℝ) +
            βv (Fin.succ 0) * (((Q_ext (Fin.succ 0)).eval y : ℤ) : ℝ) +
            ∑ i ∈ S_gt, βv i * (((Q_ext i).eval y : ℤ) : ℝ) := by
        have hUniv : (Finset.univ : Finset (Fin (r + 2))) = insert 0 (insert (Fin.succ 0) S_gt) := by
          ext i; simp only [S_gt, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, Fin.val_zero, Fin.val_succ, true_iff]; omega
        have hNot0 : (0 : Fin (r + 2)) ∉ insert (Fin.succ 0) S_gt := by
          simp only [S_gt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, Fin.val_zero, Fin.val_succ]; omega
        have hNot1 : Fin.succ (0 : Fin (r + 1)) ∉ S_gt := by
          simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_zero]; omega
        have hSimpArg :
            ∑ i : Fin (r + 2), βv i * (((Q_ext i).eval (0 + (1 : ℤ) * y) : ℤ) : ℝ) =
              ∑ i ∈ (Finset.univ : Finset (Fin (r + 2))), βv i * (((Q_ext i).eval y : ℤ) : ℝ) :=
          Finset.sum_congr rfl fun i _ => by rw [one_mul, zero_add]
        rw [hSimpArg, hUniv, Finset.sum_insert hNot0, Finset.sum_insert hNot1]
        ring
      rw [hSplit]
      have h0Val : βv 0 * (((Q_ext 0).eval y : ℤ) : ℝ) = β * (y : ℝ) := by dsimp [βv, Q_ext]; simp
      have h1Val : βv (Fin.succ 0) * (((Q_ext (Fin.succ 0)).eval y : ℤ) : ℝ) =
          α * (((P (Fin.succ 0)).eval y : ℤ) : ℝ) := by dsimp [βv, Q_ext]
      have hTail :
          ∑ i ∈ S_gt, βv i * (((Q_ext i).eval y : ℤ) : ℝ) =
          ∑ i ∈ S_gt, θ i * (((P i).eval y : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hGt := (Finset.mem_filter.mp hi).2
        have hNe0 : i ≠ 0 := by intro h; subst h; simp at hGt
        have hNe1 : i ≠ Fin.succ (0 : Fin (r + 1)) := by intro h; subst h; simp at hGt
        dsimp only [βv, Q_ext]
        simp only [eq_false hNe0, eq_false hNe1, ↓reduceIte]
      rw [h0Val, h1Val, hTail]; ring
    have hSum' : γ * (Y : ℝ) ≤
        ‖∑ u ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (∑ i : Fin (r + 2), βv i * (((Q_ext i).eval (0 + (1 : ℤ) * u) : ℤ) : ℝ))‖ :=
      hSum.trans_eq (congrArg norm (Finset.sum_congr rfl fun y _ => congrArg Common.eC (hPhase y)))
    obtain ⟨q, hq1, hqLe, hDist⟩ :=
      hElim Y 1 Y 0 βv γ hY le_rfl hY (by simp) (by simp) hγ0 hγ1 hSum'
    have hqLe' : (q : ℝ) ≤ C_el * γ ^ (-B_el) := by simpa using hqLe
    have hDist1 := hDist (Fin.succ 0)
    have hβ1 : βv (Fin.succ 0) = α := by dsimp [βv]
    have hQ1 : Q_ext (Fin.succ 0) = P (Fin.succ 0) := by dsimp [Q_ext]
    rw [hβ1, hQ1] at hDist1
    have hRatio : ((1 : ℕ) : ℝ) * (Y : ℝ) / (Y : ℝ) = 1 := by
      simp only [Nat.cast_one, one_mul, div_self hYPos.ne']
    rw [hRatio, Real.one_rpow, mul_one] at hDist1
    exact ⟨q, hq1, hqLe', hDist1⟩
  · let Q_tail : Fin (r + 1) → Polynomial ℤ := fun i => P i.succ
    have hQ0Deg : 1 ≤ (Q_tail 0).natDegree := deg_succ_zero_pos hP0 hDegMono
    have hQMono : ∀ i j : Fin (r + 1), i < j → (Q_tail i).natDegree < (Q_tail j).natDegree :=
      fun i j hij => hDegMono i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    obtain ⟨C_el, B_el, D_el, hCel1, hBel1, _hDel1, hElim⟩ :=
      PeluseExt.reverse_deg_weyl_elim weylPolyInverse_proved Q_tail hQ0Deg hQMono
    refine ⟨C_el, B_el, hCel1, hBel1, ?_⟩
    intro Y hY β θ α γ hβOr hγ0 hγ1 hSum
    have hβ0 : β = 0 := hβOr.resolve_right hDeg2
    subst hβ0
    have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    let βv : Fin (r + 1) → ℝ := fun i => if i = 0 then α else θ i.succ
    have hPhase : ∀ y : ℤ,
        (phasePoly P 1 0 θ).eval (y : ℝ) + α * (((P (Fin.succ (0 : Fin (r + 1)))).eval y : ℤ) : ℝ) =
          ∑ i : Fin (r + 1), βv i * (((Q_tail i).eval (0 + (1 : ℤ) * y) : ℤ) : ℝ) := by
      intro y
      rw [phasePoly_eval, zero_mul, zero_add]
      have hSimpArg :
          ∑ i : Fin (r + 1), βv i * (((Q_tail i).eval (0 + (1 : ℤ) * y) : ℤ) : ℝ) =
            ∑ i : Fin (r + 1), βv i * (((P i.succ).eval y : ℤ) : ℝ) :=
        Finset.sum_congr rfl fun i _ => by dsimp [Q_tail]; rw [one_mul, zero_add]
      rw [hSimpArg, Fin.sum_univ_succ]
      have h0Val : βv 0 * (((P (Fin.succ 0)).eval y : ℤ) : ℝ) =
          α * (((P (Fin.succ 0)).eval y : ℤ) : ℝ) := by dsimp [βv]
      rw [h0Val, add_comm]
      congr 1
      refine (Finset.sum_bij (fun (i : Fin r) _ => i.succ.succ) ?_ ?_ ?_ ?_).symm
      · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      · intro a _ b _ h; exact Fin.succ_injective _ (Fin.succ_injective _ h)
      · intro j hj
        have hjGt := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp only [Fin.val_succ]; omega
      · intro i _
        dsimp [βv]
    have hSum' : γ * (Y : ℝ) ≤
        ‖∑ u ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (∑ i : Fin (r + 1), βv i * (((Q_tail i).eval (0 + (1 : ℤ) * u) : ℤ) : ℝ))‖ :=
      hSum.trans_eq (congrArg norm (Finset.sum_congr rfl fun y _ => congrArg Common.eC (hPhase y)))
    obtain ⟨q, hq1, hqLe, hDist⟩ :=
      hElim Y 1 Y 0 βv γ hY le_rfl hY (by simp) (by simp) hγ0 hγ1 hSum'
    have hqLe' : (q : ℝ) ≤ C_el * γ ^ (-B_el) := by simpa using hqLe
    have hDist0 := hDist 0
    have hβ0' : βv 0 = α := by dsimp [βv]
    rw [hβ0'] at hDist0
    have hRatio : ((1 : ℕ) : ℝ) * (Y : ℝ) / (Y : ℝ) = 1 := by
      simp only [Nat.cast_one, one_mul, div_self hYPos.ne']
    rw [hRatio, Real.one_rpow, mul_one] at hDist0
    exact ⟨q, hq1, hqLe', hDist0⟩

end

end Conjectures.Goldbach.Ogp07.PeluseReadout
