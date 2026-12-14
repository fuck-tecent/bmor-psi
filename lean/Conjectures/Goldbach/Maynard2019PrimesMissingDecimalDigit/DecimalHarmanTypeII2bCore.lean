import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeII2aCore

/-!
# Harman Type II Bounds (Part 2b Core: Unified 4-Tuple Terms 5, 6, 7 Core Helpers)

Provides the unified helper lemmas for `harmanTypeII4Sum C (base4Set idx C)` across all three
base regions (`idx = 0`: `reg5Base C`, `idx = 1`: `reg6Base C`, `idx = 2`: `reg9Base C`):
1. `base4Set`, `isGood4`, `mem_term4sum_of_isGood4`.
2. `term4sum_good_box_le` (dispatches all 11 subset products to `good_box_2_2/3_1/4_0_typeII_le`).
3. `term4sum_bad_cases` (classifies every bad 4D box into 3 adjacent diagonals, 1..4-prime strips,
   and the near-`X` strip).
4. `term4sum_n1_bd` (global `n = 1` bound, multiplicity `≤ 24`) and `term4sum_good_diag_bd`
   (cutoff-decoupling bound, `≤ 8000 * B_pair`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section Term4SumCore

/-- Unified base pair set for Terms 5, 6, and 7. -/
def base4Set (idx : Fin 3) (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  match idx with
  | ⟨0, _⟩ => reg5Base C
  | ⟨1, _⟩ => reg6Base C
  | ⟨2, _⟩ => reg9Base C

/-- Box-inclusion predicate for a product `lo ≤ a_prod ∧ hi ≤ b_prod` in Type II range. -/
def boxInTypeII (C : HarmanCutoffs) (lo hi : ℕ) : Prop :=
  (C.z₂ ≤ lo ∧ hi ≤ C.z₃) ∨ (C.z₅ ≤ lo ∧ hi ≤ C.z₆)

instance instDecidableBoxInTypeII (C : HarmanCutoffs) (lo hi : ℕ) :
    Decidable (boxInTypeII C lo hi) := by
  unfold boxInTypeII; infer_instance

/-- Base-region interior condition on bucket pair `(jp, jq)` for `base4Set idx C`. -/
def base4BoxGood (idx : Fin 3) (C : HarmanCutoffs) (M jp jq : ℕ) : Prop :=
  let L := bucketEdge C.X M
  match idx with
  | ⟨0, _⟩ => L (jp + 1) ≤ C.z₂ ∧ C.z₃ ≤ L jp * L jq ∧ L (jp + 1) * L (jq + 1) ≤ C.z₅ ∧
      L (jp + 1) * L (jq + 1) * L (jq + 1) ≤ C.z₆
  | ⟨1, _⟩ => L (jp + 1) ≤ C.z₂ ∧ L (jp + 1) * L (jq + 1) ≤ C.z₂
  | ⟨2, _⟩ => C.z₃ ≤ L jp ∧ L (jp + 1) ≤ C.z₄ ∧ C.z₃ ≤ L jp * L jq ∧
      L (jp + 1) * L (jq + 1) ≤ C.z₅ ∧ L (jp + 1) * L (jq + 1) * L (jq + 1) ≤ C.z₆

noncomputable instance instDecidableBase4BoxGood (idx : Fin 3) (C : HarmanCutoffs) (M jp jq : ℕ) :
    Decidable (base4BoxGood idx C M jp jq) := by
  rcases idx with ⟨_ | _ | _ | k, hk⟩
  · unfold base4BoxGood; dsimp only; infer_instance
  · unfold base4BoxGood; dsimp only; infer_instance
  · unfold base4BoxGood; dsimp only; infer_instance
  · omega

/-- Interior-box predicate for a 4D bucket quadruple `(jp, jq, jr, js)` in Terms 5, 6, 7. -/
def isGood4 (idx : Fin 3) (C : HarmanCutoffs) (M jp jq jr js : ℕ) : Prop :=
  let L := bucketEdge C.X M
  C.z₁ ≤ L jp ∧ C.z₁ ≤ L jq ∧ C.z₁ ≤ L jr ∧ C.z₁ ≤ L js ∧
  js < jr ∧ jr < jq ∧ jq < jp ∧
  base4BoxGood idx C M jp jq ∧
  L (jp + 1) * L (jq + 1) * L (jr + 1) * L (js + 1) * L (js + 1) ≤ C.X ∧
  (boxInTypeII C (L jp * L jq) (L (jp + 1) * L (jq + 1)) ∨
   boxInTypeII C (L jp * L jr) (L (jp + 1) * L (jr + 1)) ∨
   boxInTypeII C (L jp * L js) (L (jp + 1) * L (js + 1)) ∨
   boxInTypeII C (L jq * L jr) (L (jq + 1) * L (jr + 1)) ∨
   boxInTypeII C (L jq * L js) (L (jq + 1) * L (js + 1)) ∨
   boxInTypeII C (L jr * L js) (L (jr + 1) * L (js + 1)) ∨
   boxInTypeII C (L jp * L jq * L jr) (L (jp + 1) * L (jq + 1) * L (jr + 1)) ∨
   boxInTypeII C (L jp * L jq * L js) (L (jp + 1) * L (jq + 1) * L (js + 1)) ∨
   boxInTypeII C (L jp * L jr * L js) (L (jp + 1) * L (jr + 1) * L (js + 1)) ∨
   boxInTypeII C (L jq * L jr * L js) (L (jq + 1) * L (jr + 1) * L (js + 1)) ∨
   boxInTypeII C (L jp * L jq * L jr * L js) (L (jp + 1) * L (jq + 1) * L (jr + 1) * L (js + 1)))

noncomputable instance instDecidableIsGood4 (idx : Fin 3) (C : HarmanCutoffs) (M jp jq jr js : ℕ) :
    Decidable (isGood4 idx C M jp jq jr js) := by
  unfold isGood4; infer_instance

/-- Every 4-tuple `(p, q, r, s)` in a good 4D box `(jp, jq, jr, js)` lies in the domain of
`harmanTypeII4Sum C (base4Set idx C)`. -/
lemma mem_term4sum_of_isGood4 {idx : Fin 3} {C : HarmanCutoffs} {M jp jq jr js p q r s : ℕ}
    (hX1 : 1 ≤ C.X) (hM : 1 ≤ M) (hz2_sq : C.z₂ * C.z₂ ≤ C.X)
    (hg : isGood4 idx C M jp jq jr js)
    (hp : p ∈ primeBucket C.X M jp) (hq : q ∈ primeBucket C.X M jq)
    (hr : r ∈ primeBucket C.X M jr) (hs : s ∈ primeBucket C.X M js) :
    (p, q) ∈ base4Set idx C ∧ r ∈ primeIco C.z₁ q ∧ s ∈ primeIco C.z₁ r ∧
    ¬ noTypeII4 C p q r s ∧ p * q * r * s * s < C.X := by
  rcases hg with ⟨hzp, hzq, hzr, hzs, hsr, hrq, hqp, hbase, hprodX, hcase⟩
  rcases mem_primeBucket.mp hp with ⟨hp_lo, hp_hi, hp_pr⟩
  rcases mem_primeBucket.mp hq with ⟨hq_lo, hq_hi, hq_pr⟩
  rcases mem_primeBucket.mp hr with ⟨hr_lo, hr_hi, hr_pr⟩
  rcases mem_primeBucket.mp hs with ⟨hs_lo, hs_hi, hs_pr⟩
  have hmono : ∀ a b, a ≤ b → bucketEdge C.X M a ≤ bucketEdge C.X M b := fun a b h => bucketEdge_mono hX1 hM h
  have hs_lt_r : s < r := lt_of_lt_of_le hs_hi ((hmono (js + 1) jr (by omega)).trans hr_lo)
  have hr_lt_q : r < q := lt_of_lt_of_le hr_hi ((hmono (jr + 1) jq (by omega)).trans hq_lo)
  have hq_lt_p : q < p := lt_of_lt_of_le hq_hi ((hmono (jq + 1) jp (by omega)).trans hp_lo)
  have hp_ge_z1 : C.z₁ ≤ p := hzp.trans hp_lo
  have hq_ge_z1 : C.z₁ ≤ q := hzq.trans hq_lo
  have hr_ge_z1 : C.z₁ ≤ r := hzr.trans hr_lo
  have hs_ge_z1 : C.z₁ ≤ s := hzs.trans hs_lo
  have hr_mem : r ∈ primeIco C.z₁ q := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_ge_z1, hr_lt_q⟩, hr_pr⟩
  have hs_mem : s ∈ primeIco C.z₁ r := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs_ge_z1, hs_lt_r⟩, hs_pr⟩
  have hbase_mem : (p, q) ∈ base4Set idx C := by
    fin_cases idx
    · dsimp [base4Set, reg5Base]
      rcases hbase with ⟨hp2, hpq3, hpq5, hpq26⟩
      have hpq2_lt6 : p * q * q < C.z₆ :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hq_hi) hpq26
      refine Finset.mem_filter.mpr ⟨mem_pairSet.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge_z1, lt_of_lt_of_le hp_hi hp2⟩, hp_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge_z1, hq_lt_p⟩, hq_pr⟩⟩,
        lt_of_lt_of_le hpq2_lt6 C.h6X, hpq3.trans (Nat.mul_le_mul hp_lo hq_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hpq5, hpq2_lt6⟩
    · dsimp [base4Set, reg6Base]
      rcases hbase with ⟨hp2, hpq2⟩
      have hpq_lt2 : p * q < C.z₂ := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hpq2
      have hq_lt2 : q < C.z₂ := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hp_pr.pos) hpq_lt2
      have hpq2_ltX : p * q * q < C.X := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hpq_lt2 hq_lt2) hz2_sq
      refine Finset.mem_filter.mpr ⟨mem_pairSet.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge_z1, lt_of_lt_of_le hp_hi hp2⟩, hp_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge_z1, hq_lt_p⟩, hq_pr⟩⟩, hpq2_ltX, hpq_lt2⟩
    · dsimp [base4Set, reg9Base]
      rcases hbase with ⟨hp3, hp4, hpq3, hpq5, hpq26⟩
      have hpq2_lt6 : p * q * q < C.z₆ :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hq_hi) hpq26
      refine Finset.mem_filter.mpr ⟨mem_pairSet.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3.trans hp_lo, lt_of_lt_of_le hp_hi hp4⟩, hp_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge_z1, hq_lt_p⟩, hq_pr⟩⟩,
        lt_of_lt_of_le hpq2_lt6 C.h6X, hpq3.trans (Nat.mul_le_mul hp_lo hq_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hpq5, hpq2_lt6⟩
  have hpqrs2 : p * q * r * s * s < C.X :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hr_hi) hs_hi) hs_hi) hprodX
  have hin_of_box : ∀ {lo hi n : ℕ}, lo ≤ n → n < hi → boxInTypeII C lo hi → inTypeII C n := fun h1 h2 hb => by
    rcases hb with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.trans h1, lt_of_lt_of_le h2 b⟩
    · exact Or.inr ⟨a.trans h1, lt_of_lt_of_le h2 b⟩
  have hnot4 : ¬ noTypeII4 C p q r s := by
    intro hno
    rcases hcase with h | h | h | h | h | h | h | h | h | h | h
    · exact hno.1 (hin_of_box (Nat.mul_le_mul hp_lo hq_lo) (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) h)
    · exact hno.2.1 (hin_of_box (Nat.mul_le_mul hp_lo hr_lo) (Nat.mul_lt_mul_of_lt_of_lt hp_hi hr_hi) h)
    · exact hno.2.2.1 (hin_of_box (Nat.mul_le_mul hp_lo hs_lo) (Nat.mul_lt_mul_of_lt_of_lt hp_hi hs_hi) h)
    · exact hno.2.2.2.1 (hin_of_box (Nat.mul_le_mul hq_lo hr_lo) (Nat.mul_lt_mul_of_lt_of_lt hq_hi hr_hi) h)
    · exact hno.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul hq_lo hs_lo) (Nat.mul_lt_mul_of_lt_of_lt hq_hi hs_hi) h)
    · exact hno.2.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul hr_lo hs_lo) (Nat.mul_lt_mul_of_lt_of_lt hr_hi hs_hi) h)
    · exact hno.2.2.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul (Nat.mul_le_mul hp_lo hq_lo) hr_lo)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hr_hi) h)
    · exact hno.2.2.2.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul (Nat.mul_le_mul hp_lo hq_lo) hs_lo)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hs_hi) h)
    · exact hno.2.2.2.2.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul (Nat.mul_le_mul hp_lo hr_lo) hs_lo)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hr_hi) hs_hi) h)
    · exact hno.2.2.2.2.2.2.2.2.2.1 (hin_of_box (Nat.mul_le_mul (Nat.mul_le_mul hq_lo hr_lo) hs_lo)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq_hi hr_hi) hs_hi) h)
    · exact hno.2.2.2.2.2.2.2.2.2.2 (hin_of_box (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_lo hq_lo) hr_lo) hs_lo)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hr_hi) hs_hi) h)
  exact ⟨hbase_mem, hr_mem, hs_mem, hnot4, hpqrs2⟩

/-- Bound the off-diagonal sum on ONE good 4D box `(jp, jq, jr, js)` in Terms 5, 6, 7. -/
lemma term4sum_good_box_le {idx : Fin 3} {a₀ k M jp jq jr js : ℕ} {ε' : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = 10 ^ k) (hM : 1 ≤ M) (hjp : jp < M) (hjq : jq < M) (hjr : jr < M) (hjs : js < M)
    (hz1_2500 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_lo : ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hsum_inv : ∑ p ∈ primeIco C.z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (hg : isGood4 idx C M jp jq jr js)
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < 10 ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L').erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
      ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js,
        ∑ n ∈ (siftSet (10 ^ k) (p * q * r * s) (bucketEdge (10 ^ k) M (js + 1))).erase 1,
          decimalHarmanWeight a₀ k (p * q * r * s * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ)) := by
  have hX1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  unfold isGood4 at hg; rw [hCX] at hg
  rcases hg with ⟨hzp, hzq, hzr, hzs, hsr, hrq, hqp, _, _, hcase⟩
  have hsub_B : ∀ j < M, C.z₁ ≤ bucketEdge (10 ^ k) M j → primeBucket (10 ^ k) M j ⊆ primeIco C.z₁ (10 ^ k) := by
    intro j hj hzj p hp
    rcases mem_primeBucket.mp hp with ⟨hlo, hhi, hpr'⟩
    have hBX : bucketEdge (10 ^ k) M (j + 1) ≤ 10 ^ k := by
      conv_rhs => rw [← bucketEdge_self (X := 10 ^ k) hM]
      exact bucketEdge_mono hX1 hM (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hzj.trans hlo, lt_of_lt_of_le hhi hBX⟩, hpr'⟩
  have hBp := hsub_B jp hjp hzp; have hBq := hsub_B jq hjq hzq
  have hBr := hsub_B jr hjr hzr; have hBs := hsub_B js hjs hzs
  have hzL : C.z₁ ≤ bucketEdge (10 ^ k) M (js + 1) := hzs.trans (bucketEdge_mono hX1 hM (Nat.le_succ js))
  have hd : ∀ a b, a ≠ b → Disjoint (primeBucket (10 ^ k) M a) (primeBucket (10 ^ k) M b) :=
    fun a b hne => primeBucket_disjoint hX1 hM hne
  have hU2 : ∀ ja jb, boxInTypeII C (bucketEdge (10 ^ k) M ja * bucketEdge (10 ^ k) M jb)
        (bucketEdge (10 ^ k) M (ja + 1) * bucketEdge (10 ^ k) M (jb + 1)) →
      (∀ a ∈ primeBucket (10 ^ k) M ja, ∀ b ∈ primeBucket (10 ^ k) M jb,
        ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ primeBucket (10 ^ k) M ja, ∀ b ∈ primeBucket (10 ^ k) M jb,
        ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)) := by
    intro ja jb hb; rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro a ha b hb; rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      exact ⟨hz2_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul ha1 hb1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul ha2.le hb2.le).trans h2)).trans hz3_hi⟩
    · right; intro a ha b hb; rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      exact ⟨hz5_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul ha1 hb1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul ha2.le hb2.le).trans h2)).trans hz6_hi⟩
  have hU3 : ∀ ja jb jc, boxInTypeII C (bucketEdge (10 ^ k) M ja * bucketEdge (10 ^ k) M jb * bucketEdge (10 ^ k) M jc)
        (bucketEdge (10 ^ k) M (ja + 1) * bucketEdge (10 ^ k) M (jb + 1) * bucketEdge (10 ^ k) M (jc + 1)) →
      (∀ a ∈ primeBucket (10 ^ k) M ja, ∀ b ∈ primeBucket (10 ^ k) M jb, ∀ c ∈ primeBucket (10 ^ k) M jc,
        ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b * c : ℕ) : ℝ) ∧
        ((a * b * c : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ primeBucket (10 ^ k) M ja, ∀ b ∈ primeBucket (10 ^ k) M jb, ∀ c ∈ primeBucket (10 ^ k) M jc,
        ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b * c : ℕ) : ℝ) ∧
        ((a * b * c : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)) := by
    intro ja jb jc hb; rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro a ha b hb c hc
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩; rcases mem_primeBucket.mp hc with ⟨hc1, hc2, _⟩
      exact ⟨hz2_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul ha1 hb1) hc1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul (Nat.mul_le_mul ha2.le hb2.le) hc2.le).trans h2)).trans hz3_hi⟩
    · right; intro a ha b hb c hc
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩; rcases mem_primeBucket.mp hc with ⟨hc1, hc2, _⟩
      exact ⟨hz5_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul ha1 hb1) hc1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul (Nat.mul_le_mul ha2.le hb2.le) hc2.le).trans h2)).trans hz6_hi⟩
  -- Helper: permute any 4-fold sum of `f (p * q * r * s)` to any permutation of `(Bp, Bq, Br, Bs)`!
  let F4 : ℕ → ℝ := fun d => ∑ n ∈ (siftSet (10 ^ k) d (bucketEdge (10 ^ k) M (js + 1))).erase 1, decimalHarmanWeight a₀ k (d * n)
  change |∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
    ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s)| ≤ _
  rcases hcase with h | h | h | h | h | h | h | h | h | h | h
  · exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBq hBr hBs
      (hd jp jq (by omega)) (hd jr js (by omega)) (hU2 jp jq h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ r ∈ primeBucket (10 ^ k) M jr,
          ∑ q ∈ primeBucket (10 ^ k) M jq, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * r * q * s) := by
      refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by congr 1; ring
    rw [hrew]; exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBr hBq hBs
      (hd jp jr (by omega)) (hd jq js (by omega)) (hU2 jp jr h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ s ∈ primeBucket (10 ^ k) M js,
          ∑ q ∈ primeBucket (10 ^ k) M jq, ∑ r ∈ primeBucket (10 ^ k) M jr, F4 (p * s * q * r) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q ∈ primeBucket (10 ^ k) M jq, ∑ s ∈ primeBucket (10 ^ k) M js, ∑ r ∈ primeBucket (10 ^ k) M jr, F4 (p * s * q * r))
      · refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by congr 1; ring
      · rw [Finset.sum_comm]
    rw [hrew]; exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBs hBq hBr
      (hd jp js (by omega)) (hd jq jr (by omega)) (hU2 jp js h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ q ∈ primeBucket (10 ^ k) M jq, ∑ r ∈ primeBucket (10 ^ k) M jr,
          ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (q * r * p * s) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by congr 1; ring
    rw [hrew]; exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBq hBr hBp hBs
      (hd jq jr (by omega)) (hd jp js (by omega)) (hU2 jq jr h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ q ∈ primeBucket (10 ^ k) M jq, ∑ s ∈ primeBucket (10 ^ k) M js,
          ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ r ∈ primeBucket (10 ^ k) M jr, F4 (q * s * p * r) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      trans (∑ p ∈ primeBucket (10 ^ k) M jp, ∑ s ∈ primeBucket (10 ^ k) M js, ∑ r ∈ primeBucket (10 ^ k) M jr, F4 (q * s * p * r))
      · refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by congr 1; ring
      · rw [Finset.sum_comm]
    rw [hrew]; exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBq hBs hBp hBr
      (hd jq js (by omega)) (hd jp jr (by omega)) (hU2 jq js h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js,
          ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq, F4 (r * s * p * q) := by
      trans (∑ p ∈ primeBucket (10 ^ k) M jp, ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, ∑ q ∈ primeBucket (10 ^ k) M jq, F4 (r * s * p * q))
      · refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by congr 1; ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_comm]
    rw [hrew]; exact good_box_2_2_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBr hBs hBp hBq
      (hd jr js (by omega)) (hd jp jq (by omega)) (hU2 jr js h) htII
  · exact good_box_3_1_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBq hBr hBs
      (hd jp jq (by omega)) (hd jp jr (by omega)) (hd jq jr (by omega)) (hU3 jp jq jr h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ s ∈ primeBucket (10 ^ k) M js, ∑ r ∈ primeBucket (10 ^ k) M jr, F4 (p * q * s * r) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by congr 1; ring
    rw [hrew]; exact good_box_3_1_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBq hBs hBr
      (hd jp jq (by omega)) (hd jp js (by omega)) (hd jq js (by omega)) (hU3 jp jq js h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ r ∈ primeBucket (10 ^ k) M jr,
          ∑ s ∈ primeBucket (10 ^ k) M js, ∑ q ∈ primeBucket (10 ^ k) M jq, F4 (p * r * s * q) := by
      refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by congr 1; ring
    rw [hrew]; exact good_box_3_1_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBr hBs hBq
      (hd jp jr (by omega)) (hd jp js (by omega)) (hd jr js (by omega)) (hU3 jp jr js h) htII
  · have hrew : ∑ p ∈ primeBucket (10 ^ k) M jp, ∑ q ∈ primeBucket (10 ^ k) M jq,
          ∑ r ∈ primeBucket (10 ^ k) M jr, ∑ s ∈ primeBucket (10 ^ k) M js, F4 (p * q * r * s) =
        ∑ q ∈ primeBucket (10 ^ k) M jq, ∑ r ∈ primeBucket (10 ^ k) M jr,
          ∑ s ∈ primeBucket (10 ^ k) M js, ∑ p ∈ primeBucket (10 ^ k) M jp, F4 (q * r * s * p) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => by congr 1; ring
    rw [hrew]; exact good_box_3_1_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBq hBr hBs hBp
      (hd jq jr (by omega)) (hd jq js (by omega)) (hd jr js (by omega)) (hU3 jq jr js h) htII
  · refine good_box_4_0_typeII_le hz1_2500 hz1_20 hzL hsum_inv _ _ _ _ hBp hBq hBr hBs
      (hd jp jq (by omega)) (hd jp jr (by omega)) (hd jp js (by omega))
      (hd jq jr (by omega)) (hd jq js (by omega)) (hd jr js (by omega)) ?_ htII
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro a ha b hb c hc d' hd'
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      rcases mem_primeBucket.mp hc with ⟨hc1, hc2, _⟩; rcases mem_primeBucket.mp hd' with ⟨hd1, hd2, _⟩
      exact ⟨hz2_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha1 hb1) hc1) hd1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha2.le hb2.le) hc2.le) hd2.le).trans h2)).trans hz3_hi⟩
    · right; intro a ha b hb c hc d' hd'
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩; rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      rcases mem_primeBucket.mp hc with ⟨hc1, hc2, _⟩; rcases mem_primeBucket.mp hd' with ⟨hd1, hd2, _⟩
      exact ⟨hz5_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha1 hb1) hc1) hd1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha2.le hb2.le) hc2.le) hd2.le).trans h2)).trans hz6_hi⟩

/-- Global `n = 1` bound for any set `T4` of prime 4-tuples with `p * q * r * s < 10^(k - k/30000)`. -/
lemma term4sum_n1_bd {a₀ k : ℕ} {ε : ℝ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (T4 : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T4, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2.1 ∈ P ∧ t.2.2.2 ∈ P ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 < 10 ^ (k - k / 30000))
    (hsm : ∀ (S : Finset ℕ) (α : ℕ → ℝ),
      (∀ d ∈ S, d < 10 ^ (k - k / 30000) ∧ |α d| ≤ 24) →
      |∑ d ∈ S, α d * decimalHarmanWeight a₀ k d| ≤ (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ t ∈ T4, decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2)| ≤
      (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set S_img : Finset ℕ := T4.image (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2)
  let α : ℕ → ℝ := fun d => ((T4.filter (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = d)).card : ℝ)
  have hfib : ∑ t ∈ T4, decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) =
      ∑ d ∈ S_img, α d * decimalHarmanWeight a₀ k d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2.1 * t.2.2.2)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [α]
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hα_bd : ∀ d ∈ S_img, d < 10 ^ (k - k / 30000) ∧ |α d| ≤ 24 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨t₀, ht₀, rfl⟩
    refine ⟨(hT t₀ ht₀).2.2.2.2, ?_⟩
    dsimp only [α]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    set F := T4.filter (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = t₀.1 * t₀.2.1 * t₀.2.2.1 * t₀.2.2.2)
    have hP0 := hT t₀ ht₀
    have hp0 := hP t₀.1 hP0.1; have hq0 := hP t₀.2.1 hP0.2.1
    have hr0 := hP t₀.2.2.1 hP0.2.2.1; have hs0 := hP t₀.2.2.2 hP0.2.2.2.1
    have hsub_s : F.image (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) ⊆ {t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨t, htF, rfl⟩
      have ht' := Finset.mem_filter.mp htF
      have hcp := hP t.2.2.2 (hT t ht'.1).2.2.2.1
      have hdvd : t.2.2.2 ∣ t₀.1 * t₀.2.1 * t₀.2.2.1 * t₀.2.2.2 :=
        ⟨t.1 * t.2.1 * t.2.2.1, by linarith [ht'.2, mul_comm (t.1 * t.2.1 * t.2.2.1) t.2.2.2]⟩
      rcases hcp.dvd_mul.mp hdvd with habc | hd_d
      · rcases hcp.dvd_mul.mp habc with hab | hc_d
        · rcases hcp.dvd_mul.mp hab with ha_d | hb_d
          · rw [(Nat.prime_dvd_prime_iff_eq hcp hp0).mp ha_d]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hcp hq0).mp hb_d]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hcp hr0).mp hc_d]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hcp hs0).mp hd_d]; simp
    have hcard_s : (F.image (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2)).card ≤ 4 := by
      have h1 : ({t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset ℕ).card ≤ 4 := by
        calc ({t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset ℕ).card
            ≤ ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({t₀.2.2.1, t₀.2.2.2} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ((({t₀.2.2.2} : Finset ℕ).card + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
          _ = 4 := by simp
      exact (Finset.card_le_card hsub_s).trans h1
    -- For each `c`, at most `6` ordered triples `(p, q, r) ∈ P^3` satisfy `p * q * r = d / c`!
    have hcard3_le6 : ∀ n : ℕ, (((P ×ˢ P) ×ˢ P).filter (fun x => x.1.1 * x.1.2 * x.2 = n)).card ≤ 6 := by
      intro n; set G := ((P ×ˢ P) ×ˢ P).filter (fun x => x.1.1 * x.1.2 * x.2 = n)
      by_cases hemp : G = ∅
      · rw [hemp, Finset.card_empty]; omega
      obtain ⟨⟨⟨a₀', b₀'⟩, c₀'⟩, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have h0' := Finset.mem_filter.mp h0
      have ha0p := hP a₀' (Finset.mem_product.mp (Finset.mem_product.mp h0'.1).1).1
      have hb0p := hP b₀' (Finset.mem_product.mp (Finset.mem_product.mp h0'.1).1).2
      have hc0p := hP c₀' (Finset.mem_product.mp h0'.1).2
      have hsub_c : G.image (fun x : (ℕ × ℕ) × ℕ => x.2) ⊆ {a₀', b₀', c₀'} := by
        intro c hc; rcases Finset.mem_image.mp hc with ⟨⟨⟨a, b⟩, c'⟩, hxG, rfl⟩
        have hx' := Finset.mem_filter.mp hxG
        have hcp := hP c' (Finset.mem_product.mp hx'.1).2
        have hdvd : c' ∣ a₀' * b₀' * c₀' := ⟨a * b, by linarith [hx'.2, h0'.2, mul_comm (a * b) c']⟩
        rcases hcp.dvd_mul.mp hdvd with hab | hc_d
        · rcases hcp.dvd_mul.mp hab with ha_d | hb_d
          · rw [(Nat.prime_dvd_prime_iff_eq hcp ha0p).mp ha_d]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hcp hb0p).mp hb_d]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hcp hc0p).mp hc_d]; simp
      have hcc : (G.image (fun x : (ℕ × ℕ) × ℕ => x.2)).card ≤ 3 :=
        (Finset.card_le_card hsub_c).trans (by
          calc ({a₀', b₀', c₀'} : Finset ℕ).card ≤ ({b₀', c₀'} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ (({c₀'} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : (ℕ × ℕ) × ℕ => x.2)
        (fun x hx => Finset.mem_image_of_mem (fun x : (ℕ × ℕ) × ℕ => x.2) hx)]
      calc ∑ c ∈ G.image (fun x : (ℕ × ℕ) × ℕ => x.2), (G.filter (fun x => x.2 = c)).card
          ≤ ∑ _c ∈ G.image (fun x : (ℕ × ℕ) × ℕ => x.2), 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            rcases Finset.mem_image.mp hc with ⟨⟨⟨_, _⟩, c'⟩, hx₁, rfl⟩
            have hc'p := hP c' (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).2
            set Gc := G.filter (fun x => x.2 = c')
            have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => x.1) (Gc : Set _) := by
              intro ⟨ab₁, d₁⟩ h₁ ⟨ab₂, d₂⟩ h₂ heq; dsimp only at heq; subst heq
              have hd1 := (Finset.mem_filter.mp h₁).2; have hd2 := (Finset.mem_filter.mp h₂).2; subst hd1; subst hd2; rfl
            rw [← Finset.card_image_of_injOn hinj]
            have hsub2 : Gc.image (fun x : (ℕ × ℕ) × ℕ => x.1) ⊆ (P ×ˢ P).filter (fun ab => ab.1 * ab.2 = n / c') := by
              intro ab hab; rcases Finset.mem_image.mp hab with ⟨⟨ab', d'⟩, hmem, rfl⟩
              have hG' := (Finset.mem_filter.mp hmem).1; have hd' : d' = c' := (Finset.mem_filter.mp hmem).2
              have hmul : ab'.1 * ab'.2 * c' = n := by rw [← hd']; exact (Finset.mem_filter.mp hG').2
              exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hG').1).1,
                by rw [← hmul, Nat.mul_div_cancel _ hc'p.pos]⟩
            exact (Finset.card_le_card hsub2).trans (card_prime_pair_mul_eq_le_two (P ×ˢ P) (n / c') fun y hy =>
              ⟨hP y.1 (Finset.mem_product.mp hy).1, hP y.2 (Finset.mem_product.mp hy).2⟩)
        _ = (G.image (fun x : (ℕ × ℕ) × ℕ => x.2)).card * 2 := by simp
        _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hcc
        _ = 6 := by norm_num
    have hcard_F : F.card ≤ 24 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2)
        (fun t ht => Finset.mem_image_of_mem (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) ht)]
      calc ∑ c ∈ F.image (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2), (F.filter (fun t => t.2.2.2 = c)).card
          ≤ ∑ _c ∈ F.image (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2), 6 := by
            refine Finset.sum_le_sum fun c hc => ?_
            rcases Finset.mem_image.mp hc with ⟨t₁, ht₁, rfl⟩
            have hc1p := hP t₁.2.2.2 (hT t₁ (Finset.mem_filter.mp ht₁).1).2.2.2.1
            set Fc := F.filter (fun t => t.2.2.2 = t₁.2.2.2)
            have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => ((t.1, t.2.1), t.2.2.1)) (Fc : Set _) := by
              intro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
              rcases Prod.mk.inj heq with ⟨h12, rfl⟩; rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
              have hd1 := (Finset.mem_filter.mp h₁).2; have hd2 := (Finset.mem_filter.mp h₂).2; subst hd1; subst hd2; rfl
            rw [← Finset.card_image_of_injOn hinj]
            have hsub3 : Fc.image (fun t : ℕ × ℕ × ℕ × ℕ => ((t.1, t.2.1), t.2.2.1)) ⊆
                ((P ×ˢ P) ×ˢ P).filter (fun x => x.1.1 * x.1.2 * x.2 = (t₀.1 * t₀.2.1 * t₀.2.2.1 * t₀.2.2.2) / t₁.2.2.2) := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨t', ht', rfl⟩
              have hF' := (Finset.mem_filter.mp ht').1; have hd' : t'.2.2.2 = t₁.2.2.2 := (Finset.mem_filter.mp ht').2
              have hP' := hT t' (Finset.mem_filter.mp hF').1
              have hmul : t'.1 * t'.2.1 * t'.2.2.1 * t₁.2.2.2 = t₀.1 * t₀.2.1 * t₀.2.2.1 * t₀.2.2.2 := by
                rw [← hd']; exact (Finset.mem_filter.mp hF').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hP'.1, hP'.2.1⟩, hP'.2.2.1⟩,
                by rw [← hmul, Nat.mul_div_cancel _ hc1p.pos]⟩
            exact (Finset.card_le_card hsub3).trans (hcard3_le6 _)
        _ = (F.image (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2)).card * 6 := by simp
        _ ≤ 4 * 6 := Nat.mul_le_mul_right 6 hcard_s
        _ = 24 := by norm_num
    exact_mod_cast hcard_F
  exact hsm S_img α hα_bd

/-- Cutoff-decoupling sdiff bound on good 4D boxes in Terms 5, 6, 7 (`≤ 8000 * B_pair`). -/
lemma term4sum_good_diag_bd {idx : Fin 3} {a₀ k M D_max : ℕ} {B_pair : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = 10 ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((10 ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (T4 : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_info : ∀ t ∈ T4, t.1 ∈ primeIco C.z₁ (10 ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (10 ^ k) ∧
      t.2.2.1 ∈ primeIco C.z₁ (10 ^ k) ∧ t.2.2.2 ∈ primeIco C.z₁ (10 ^ k) ∧
      t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < 10 ^ k)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => C.z₁ ≤ bucketEdge (10 ^ k) M j),
      ∑ x ∈ primeBucket (10 ^ k) M j, ∑ y ∈ primeBucket (10 ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (10 ^ k) (x * y) C.z₁, |decimalHarmanWeight a₀ k (x * y * m)| else 0) ≤ B_pair) :
    let J4 := ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M) ×ˢ Finset.range M
    let box4 : ((ℕ × ℕ) × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun j =>
      T4.filter (fun t => t.1 ∈ primeBucket (10 ^ k) M j.1.1.1 ∧
        t.2.1 ∈ primeBucket (10 ^ k) M j.1.1.2 ∧ t.2.2.1 ∈ primeBucket (10 ^ k) M j.1.2 ∧
        t.2.2.2 ∈ primeBucket (10 ^ k) M j.2)
    |∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ t ∈ box4 j, ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
            siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (10 ^ k) M (j.2 + 1))).erase 1,
          decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤ 8000 * B_pair := by
  intro J4 box4
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set P := primeIco C.z₁ (10 ^ k)
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hM1 : 1 ≤ M := by omega
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set LHS_set := ((J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).sigma (fun j =>
    (box4 j).sigma (fun t => (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
      siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (10 ^ k) M (j.2 + 1))).erase 1)))
  set RHS_set := (((Finset.range M).filter (fun js => C.z₁ ≤ bucketEdge (10 ^ k) M js)).sigma (fun js =>
    (primeBucket (10 ^ k) M js).sigma (fun s =>
      ((primeBucket (10 ^ k) M js).filter (fun p' => s * p' ≤ D_max)).sigma (fun p' =>
        P.sigma (fun p => P.sigma (fun q => P.sigma (fun r => siftSet (10 ^ k) (s * p' * p * q * r) C.z₁)))))))
  have hstep1 : ∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        |∑ t ∈ box4 j, ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
            siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (10 ^ k) M (j.2 + 1))).erase 1,
          decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤
      ∑ js ∈ (Finset.range M).filter (fun js => C.z₁ ≤ bucketEdge (10 ^ k) M js),
        ∑ s ∈ primeBucket (10 ^ k) M js, ∑ p' ∈ primeBucket (10 ^ k) M js,
          (if s * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) C.z₁,
            |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| else 0) := by
    have hlhs_le : ∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
          |∑ t ∈ box4 j, ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
              siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (10 ^ k) M (j.2 + 1))).erase 1,
            decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤
        ∑ y ∈ LHS_set, |decimalHarmanWeight a₀ k (y.2.1.1 * y.2.1.2.1 * y.2.1.2.2.1 * y.2.1.2.2.2 * y.2.2)| := by
      rw [Finset.sum_sigma]; refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_sigma]; exact Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    have hrhs_eq : ∑ js ∈ (Finset.range M).filter (fun js => C.z₁ ≤ bucketEdge (10 ^ k) M js),
          ∑ s ∈ primeBucket (10 ^ k) M js, ∑ p' ∈ primeBucket (10 ^ k) M js,
            (if s * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) C.z₁,
              |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| else 0) =
        ∑ z ∈ RHS_set, |decimalHarmanWeight a₀ k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2.1 * z.2.2.2.2.2.2)| := by
      dsimp only [RHS_set]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun js _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_sigma, Finset.sum_filter]; refine Finset.sum_congr rfl fun p' _ => ?_
      split_ifs
      · rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_sigma]
      · rfl
    rw [hrhs_eq]; refine hlhs_le.trans ?_
    let φ : (Σ _ : ((ℕ × ℕ) × ℕ) × ℕ, Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) →
        (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
      fun y => ⟨y.1.2, y.2.1.2.2.2, y.2.2.minFac, y.2.1.1, y.2.1.2.1, y.2.1.2.2.1, y.2.2 / y.2.2.minFac⟩
    have hφ_mem : ∀ y ∈ LHS_set, φ y ∈ RHS_set := by
      intro ⟨j, ⟨p, q, r, s⟩, n⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨hj, htn⟩
      rcases Finset.mem_sigma.mp htn with ⟨ht, hn⟩
      have hj' := Finset.mem_filter.mp hj; have ht' := Finset.mem_filter.mp ht
      have hPt := hT_info (p, q, r, s) ht'.1
      have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2 with ⟨hn_s, hn_notL⟩
      rcases mem_siftSet.mp hn_s with ⟨hn1, _, hdn, hnr⟩
      dsimp only at hne1 hn1 hdn hnr
      have hp'_pr : n.minFac.Prime := Nat.minFac_prime hne1
      have hp'_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hs_le_p' : s ≤ n.minFac := hnr n.minFac hp'_pr hp'_dvd
      have hp'_lt_L : n.minFac < bucketEdge (10 ^ k) M (j.2 + 1) := by
        by_contra hge; push Not at hge
        have hn2 : 2 ≤ n := by omega
        exact hn_notL (mem_siftSet.mpr ⟨hn1, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hP_spec p hPt.1).1.pos (hP_spec q hPt.2.1).1.pos)
            (hP_spec r hPt.2.2.1).1.pos) (hP_spec s hPt.2.2.2.1).1.pos)) hdn,
          hdn, (isRough_iff_le_minFac hn2).mpr hge⟩)
      have hsb := mem_primeBucket.mp ht'.2.2.2.2
      have hp'_mem : n.minFac ∈ primeBucket (10 ^ k) M j.2 :=
        mem_primeBucket.mpr ⟨hsb.1.trans hs_le_p', hp'_lt_L, hp'_pr⟩
      -- Since `s < r < q < p` and `p * q * r * s^2 < 10^k`, `s^5 < 10^k` ⇒ `s ≤ X^{1/5}` ⇒ `s * p' ≤ X^{0.4 + δ} < X^{0.644}`!
      have hsp'_le : s * n.minFac ≤ D_max := by
        have hs_b := primeBucket_bounds hM1 (bucketEdge_ge_2500_of_mem_z1 hM10000 hX_100
          (hz1_lo.trans (Nat.cast_le.mpr (hP_spec s hPt.2.2.2.1).2)) hsb.2.1) hgap ht'.2.2.2.2
        have hp'_leR : (n.minFac : ℝ) ≤ (s : ℝ) * X ^ δ := (Nat.cast_le.mpr hp'_lt_L.le).trans hs_b.2.2.1
        have hs5 : s ^ 5 ≤ 10 ^ k := by
          have hsr := hPt.2.2.2.2.1; have hrq := hPt.2.2.2.2.2.1; have hqp := hPt.2.2.2.2.2.2.1
          have hprod := hPt.2.2.2.2.2.2.2
          dsimp only at hsr hrq hqp hprod
          have h1 : s * s * s * s * s ≤ p * q * r * s * s :=
            Nat.mul_le_mul_right s (Nat.mul_le_mul_right s (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)))
          have hpow : s ^ 5 = s * s * s * s * s := by ring
          omega
        have hs_le5 : (s : ℝ) ≤ X ^ ((1 : ℝ) / 5) := by
          have hpow5 : (s : ℝ) ^ (5 : ℕ) ≤ (X ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 5)), ← Real.rpow_mul hXpos.le]; norm_num; dsimp [X]; exact_mod_cast hs5
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow5
        refine hle_Dmax ?_
        rw [Nat.cast_mul]
        calc (s : ℝ) * (n.minFac : ℝ) ≤ (s : ℝ) * ((s : ℝ) * X ^ δ) := mul_le_mul_of_nonneg_left hp'_leR (Nat.cast_nonneg _)
          _ ≤ X ^ ((1 : ℝ) / 5) * (X ^ ((1 : ℝ) / 5) * X ^ ((2 : ℝ) / 10000)) :=
              mul_le_mul hs_le5 (mul_le_mul hs_le5 (Real.rpow_le_rpow_of_exponent_le hX1 hδ_le) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = X ^ ((4002 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hp'_dvd
      have hm1 : 1 ≤ n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp'_pr.pos
      have hmul_lt : s * n.minFac * p * q * r * (n / n.minFac) < 10 ^ k := by
        have heq : s * n.minFac * p * q * r * (n / n.minFac) = p * q * r * s * (n.minFac * (n / n.minFac)) := by ring
        rw [heq, hm_eq]; exact hdn
      have hm_ltX : n / n.minFac < 10 ^ k := Nat.lt_of_le_of_lt (Nat.div_le_self n _) (mem_siftSet.mp hn_s).2.1
      have hm_r : isRough C.z₁ (n / n.minFac) := fun l hl hldvd =>
        (hP_spec s hPt.2.2.2.1).2.trans (hnr l hl (dvd_trans hldvd (Nat.div_dvd_of_dvd hp'_dvd)))
      have hj_s := (Finset.mem_product.mp hj'.1).2
      have hzs : C.z₁ ≤ bucketEdge (10 ^ k) M j.2 := by
        have hg := hj'.2; unfold isGood4 at hg; rw [hCX] at hg; exact hg.2.2.2.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hj_s, hzs⟩,
        Finset.mem_sigma.mpr ⟨ht'.2.2.2.2,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hp'_mem, hsp'_le⟩,
            Finset.mem_sigma.mpr ⟨hPt.1, Finset.mem_sigma.mpr ⟨hPt.2.1, Finset.mem_sigma.mpr ⟨hPt.2.2.1,
              mem_siftSet.mpr ⟨hm1, hm_ltX, hmul_lt, hm_r⟩⟩⟩⟩⟩⟩⟩
    have hφ_inj : Set.InjOn φ (LHS_set : Set _) := by
      intro ⟨j₁, ⟨p₁, q₁, r₁, s₁⟩, n₁⟩ h₁ ⟨j₂, ⟨p₂, q₂, r₂, s₂⟩, n₂⟩ h₂ heq
      dsimp only [φ] at heq
      have h1' := Finset.mem_sigma.mp h₁; have h2' := Finset.mem_sigma.mp h₂
      have ht1 := Finset.mem_sigma.mp h1'.2; have ht2 := Finset.mem_sigma.mp h2'.2
      have hb1 := (Finset.mem_filter.mp ht1.1).2; have hb2 := (Finset.mem_filter.mp ht2.1).2
      have heq_js : j₁.2 = j₂.2 := congrArg Sigma.fst heq
      have h1 := eq_of_heq (Sigma.mk.inj heq).2
      have es : s₁ = s₂ := congrArg Sigma.fst h1
      have h2 := eq_of_heq (Sigma.mk.inj h1).2
      have emf : n₁.minFac = n₂.minFac := congrArg Sigma.fst h2
      have h3 := eq_of_heq (Sigma.mk.inj h2).2
      have ep : p₁ = p₂ := congrArg Sigma.fst h3
      have h4 := eq_of_heq (Sigma.mk.inj h3).2
      have eq_q : q₁ = q₂ := congrArg Sigma.fst h4
      have h5 := eq_of_heq (Sigma.mk.inj h4).2
      have er : r₁ = r₂ := congrArg Sigma.fst h5
      have ediv : n₁ / n₁.minFac = n₂ / n₂.minFac := eq_of_heq (Sigma.mk.inj h5).2
      have hn_eq : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' (Nat.minFac_dvd n₁), ← Nat.mul_div_cancel' (Nat.minFac_dvd n₂), ediv, emf]
      subst ep; subst eq_q; subst er; subst es; subst hn_eq
      have ejp := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp hb1.1).1, (mem_primeBucket.mp hb1.1).2.1⟩
        ⟨(mem_primeBucket.mp hb2.1).1, (mem_primeBucket.mp hb2.1).2.1⟩
      have ejq := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp hb1.2.1).1, (mem_primeBucket.mp hb1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp hb2.2.1).1, (mem_primeBucket.mp hb2.2.1).2.1⟩
      have ejr := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp hb1.2.2.1).1, (mem_primeBucket.mp hb1.2.2.1).2.1⟩
        ⟨(mem_primeBucket.mp hb2.2.2.1).1, (mem_primeBucket.mp hb2.2.2.1).2.1⟩
      rcases j₁ with ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩; rcases j₂ with ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩
      dsimp only at ejp ejq ejr heq_js; subst ejp; subst ejq; subst ejr; subst heq_js; rfl
    calc ∑ y ∈ LHS_set, |decimalHarmanWeight a₀ k (y.2.1.1 * y.2.1.2.1 * y.2.1.2.2.1 * y.2.1.2.2.2 * y.2.2)|
        = ∑ z ∈ LHS_set.image φ, |decimalHarmanWeight a₀ k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2.1 * z.2.2.2.2.2.2)| := by
          rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
          refine Finset.sum_congr rfl fun ⟨j, ⟨p, q, r, s⟩, n⟩ _ => ?_
          have hmul : s * n.minFac * p * q * r * (n / n.minFac) = p * q * r * s * (n.minFac * (n / n.minFac)) := by ring
          dsimp only [φ]; rw [hmul, Nat.mul_div_cancel' (Nat.minFac_dvd n)]
      _ ≤ ∑ z ∈ RHS_set, |decimalHarmanWeight a₀ k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2.1 * z.2.2.2.2.2.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) fun _ _ _ => abs_nonneg _
  refine hstep1.trans ?_
  have hstep2 : ∑ js ∈ (Finset.range M).filter (fun js => C.z₁ ≤ bucketEdge (10 ^ k) M js),
        ∑ s ∈ primeBucket (10 ^ k) M js, ∑ p' ∈ primeBucket (10 ^ k) M js,
          (if s * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) C.z₁,
            |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| else 0) ≤
      8000 * ∑ js ∈ (Finset.range M).filter (fun js => C.z₁ ≤ bucketEdge (10 ^ k) M js),
        ∑ s ∈ primeBucket (10 ^ k) M js, ∑ p' ∈ primeBucket (10 ^ k) M js,
          (if s * p' ≤ D_max then ∑ m ∈ siftSet (10 ^ k) (s * p') C.z₁,
            |decimalHarmanWeight a₀ k (s * p' * m)| else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun js _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p' hp' => ?_
    split_ifs
    · exact collapse_3primes_sift_le (Nat.mul_pos (mem_primeBucket.mp hs).2.2.one_le (mem_primeBucket.mp hp').2.2.one_le)
        hz1_20 P P P hP_spec hP_spec hP_spec (decimalHarmanWeight a₀ k)
    · norm_num
  exact hstep2.trans (mul_le_mul_of_nonneg_left hB_pair (by norm_num))

end Term4SumCore

end Maynard2019PrimesMissingDecimalDigit
