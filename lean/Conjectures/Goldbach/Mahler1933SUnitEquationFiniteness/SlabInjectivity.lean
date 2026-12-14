import Mathlib
import Conjectures.JoshiAbc.RadicalSupport

/- Adapted from laoshucike, SquarefullRadicalSingleLog3 (8300ef3e), and
   Miyamoto-Renya/ABC-RESEARCH (799aa19f), Apache License 2.0.
   Split into modules and renamed the helper namespace. -/

namespace Mahler1933RadicalAux

open Nat Finset BigOperators Matrix

lemma m_pow_succ' {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a ^ (n + 1) = a * a ^ n :=
  pow_succ' a n

lemma m_zpow_mul {G : Type*} [DivisionMonoid G] (a : G) (m n : ℤ) :
    a ^ (m * n) = (a ^ m) ^ n :=
  zpow_mul a m n

lemma m_zpow_neg {G : Type*} [DivisionMonoid G] (a : G) (n : ℤ) :
    a ^ (-n) = (a ^ n)⁻¹ :=
  zpow_neg a n

open Nat Finset BigOperators Matrix


/-- 모든 정수 `x : ℤ`에 대해 정의된 일반화 정수 이항 계수 `C(x, r) ∈ ℤ`. -/
def intChoose (x : ℤ) (r : ℕ) : ℤ :=
  if 0 ≤ x then (x.toNat.choose r : ℤ)
  else (-1 : ℤ) ^ r * (((-x).toNat + r - 1).choose r : ℤ)

@[simp]
lemma intChoose_zero_right (x : ℤ) : intChoose x 0 = 1 := by
  simp [intChoose]

lemma intChoose_of_nonneg {x : ℤ} (hx : 0 ≤ x) (r : ℕ) :
    intChoose x r = (x.toNat.choose r : ℤ) := by
  simp [intChoose, hx]

lemma intChoose_natCast (n r : ℕ) : intChoose (n : ℤ) r = (n.choose r : ℤ) := by
  simp [intChoose]

/-- 모든 `x : ℤ`와 `r : ℕ`에 대해 성립하는 파스칼 전진차분 항등식. -/
lemma intChoose_succ_sub (x : ℤ) (r : ℕ) :
    intChoose (x + 1) (r + 1) - intChoose x (r + 1) = intChoose x r := by
  by_cases hx0 : 0 ≤ x
  · have hx1 : 0 ≤ x + 1 := by omega
    rw [intChoose_of_nonneg hx1, intChoose_of_nonneg hx0, intChoose_of_nonneg hx0]
    have htn : (x + 1).toNat = x.toNat + 1 := by omega
    rw [htn, Nat.choose_succ_succ]
    push_cast; ring
  · push Not at hx0
    by_cases hx_neg1 : x = -1
    · subst hx_neg1
      simp [intChoose, pow_succ]
    · have h1 : ¬ 0 ≤ x + 1 := by omega
      have h2 : ¬ 0 ≤ x := by omega
      simp only [intChoose, h1, h2, ite_false]
      set m : ℕ := (-x).toNat
      have hm2 : 2 ≤ m := by omega
      have hnx1 : (-(x + 1)).toNat = m - 1 := by omega
      rw [hnx1]
      have h_eq1 : m + (r + 1) - 1 = (m - 1 + r) + 1 := by omega
      have h_eq2 : m - 1 + (r + 1) - 1 = m - 1 + r := by omega
      have h_eq3 : m + r - 1 = m - 1 + r := by omega
      rw [h_eq1, h_eq2, h_eq3, Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]
      ring

/-- 임의의 자연수 이동 `d : ℕ`에 대한 반데르몽드-추(Vandermonde-Chu) 항등식 (`x : ℤ`). -/
lemma intChoose_shift_nat (x : ℤ) (d r : ℕ) :
    intChoose (x + (d : ℤ)) r = ∑ k ∈ Finset.range (r + 1), (d.choose (r - k) : ℤ) * intChoose x k := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k hk hne
      have hlt : k < r := by
        have := Finset.mem_range.mp hk
        omega
      have hpos : 0 < r - k := by omega
      simp [Nat.choose_eq_zero_of_lt hpos]
    · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
  | succ d ih =>
    rw [show x + ((d + 1 : ℕ) : ℤ) = (x + 1) + (d : ℤ) by push_cast; ring]
    rw [ih (x + 1)]
    have hstep : ∀ k : ℕ, intChoose (x + 1) k =
        intChoose x k + if k = 0 then 0 else intChoose x (k - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have := intChoose_succ_sub x k'
        linarith
    simp_rw [hstep, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum2 : ∑ k ∈ Finset.range (r + 1),
        (d.choose (r - k) : ℤ) * (if k = 0 then 0 else intChoose x (k - 1)) =
        ∑ j ∈ Finset.range r, (d.choose (r - 1 - j) : ℤ) * intChoose x j := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, mul_zero, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : r - (j + 1) = r - 1 - j := by omega
      rw [this]
    rw [hsum2]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show (∑ x_1 ∈ Finset.range r, (d.choose (r - x_1) : ℤ) * intChoose x x_1 + intChoose x r) +
          ∑ j ∈ Finset.range r, (d.choose (r - 1 - j) : ℤ) * intChoose x j =
        (∑ j ∈ Finset.range r, ((d.choose (r - j) : ℤ) * intChoose x j +
          (d.choose (r - 1 - j) : ℤ) * intChoose x j)) + intChoose x r by
        rw [Finset.sum_add_distrib]; ring]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hsub : r - j = (r - 1 - j) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast; ring

lemma coeff_one_add_X_pow (R : Type*) [CommSemiring R] (n r : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ n).coeff r = (n.choose r : R) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add]
    cases r with
    | zero => simp [ih 0]
    | succ r =>
      rw [Polynomial.coeff_mul_X, ih (r + 1), ih r, Nat.choose_succ_succ]
      push_cast; ring

/-- 소수 거듭제곱 주기성: 소수 `q`와 `r < q ^ N`에 대해 `((a + q ^ N).choose r : ZMod q) = (a.choose r : ZMod q)`. -/
lemma choose_add_prime_pow_zmod {q : ℕ} [Fact q.Prime] (a N r : ℕ) (hr : r < q ^ N) :
    (((a + q ^ N).choose r : ℕ) : ZMod q) = (a.choose r : ZMod q) := by
  rw [← coeff_one_add_X_pow (ZMod q) (a + q ^ N) r, ← coeff_one_add_X_pow (ZMod q) a r, pow_add]
  have hchar : (1 + Polynomial.X : Polynomial (ZMod q)) ^ (q ^ N) = 1 + Polynomial.X ^ (q ^ N) := by
    rw [add_pow_char_pow, one_pow]
  rw [hchar, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
  have hnot : ¬ q ^ N ≤ r := not_le.mpr hr
  simp [hnot]

/-- `m`차원 단체 격자 `{ν : Fin m → ℕ | ∑ i, ν i < D}`. -/
def simplexFin (m D : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range D).filter (fun ν => ∑ i : Fin m, ν i < D)

lemma mem_simplexFin {m D : ℕ} {ν : Fin m → ℕ} :
    ν ∈ simplexFin m D ↔ ∑ i : Fin m, ν i < D := by
  simp only [simplexFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h, h⟩⟩

/-- 가중 차수 `< D`인 지수 쌍들의 유한집합 `{(r, ν) | q * r + ∑ ν < D}`. -/
def weightSimplex (m q D : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  (Finset.range D ×ˢ simplexFin m D).filter (fun p => q * p.1 + ∑ i : Fin m, p.2 i < D)

lemma mem_weightSimplex {m q D : ℕ} (hq : 1 ≤ q) {p : ℕ × (Fin m → ℕ)} :
    p ∈ weightSimplex m q D ↔ q * p.1 + ∑ i : Fin m, p.2 i < D := by
  simp only [weightSimplex, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_simplexFin]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, by omega⟩, h⟩⟩
  have h1 : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq
  omega

/-- 가중 이항 기저 단항식 `B_{r, ν}(x, y) = intChoose x r * ∏ i, C(y_i, ν_i) ∈ ℤ`. -/
def weightBasisInt (m : ℕ) (p : ℕ × (Fin m → ℕ)) (xy : ℤ × (Fin m → ℕ)) : ℤ :=
  intChoose xy.1 p.1 * ∏ i : Fin m, ((xy.2 i).choose (p.2 i) : ℤ)

/-- 함수 `F : ℤ × (Fin m → ℕ) → ℤ`가 가중 차수 `< W`인 정수 이항 결합으로 표현된다는 술어. -/
def HasWeightDegLt (m q W : ℕ) (F : ℤ × (Fin m → ℕ) → ℤ) : Prop :=
  ∃ (S : Finset (ℕ × (Fin m → ℕ))) (b : ℕ × (Fin m → ℕ) → ℤ),
    (∀ p ∈ S, q * p.1 + ∑ i : Fin m, p.2 i < W) ∧
    ∀ xy, F xy = ∑ p ∈ S, b p * weightBasisInt m p xy

lemma hasWeightDegLt_zero {m q : ℕ} {F : ℤ × (Fin m → ℕ) → ℤ}
    (h : HasWeightDegLt m q 0 F) : ∀ xy, F xy = 0 := by
  rcases h with ⟨S, b, hS, hF⟩
  intro xy
  rw [hF xy]
  refine Finset.sum_eq_zero fun p hp => ?_
  exfalso; have := hS p hp; omega

lemma hasWeightDegLt_zero_fn (m q W : ℕ) :
    HasWeightDegLt m q W (fun _ => 0) :=
  ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ => by simp⟩

lemma hasWeightDegLt_add {m q W : ℕ} {F G : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) (hG : HasWeightDegLt m q W G) :
    HasWeightDegLt m q W (fun xy => F xy + G xy) := by
  classical
  rcases hF with ⟨S₁, b₁, hS₁, heq₁⟩
  rcases hG with ⟨S₂, b₂, hS₂, heq₂⟩
  refine ⟨S₁ ∪ S₂, fun p => (if p ∈ S₁ then b₁ p else 0) + (if p ∈ S₂ then b₂ p else 0), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact hS₁ p hp₁
    · exact hS₂ p hp₂
  · intro xy
    dsimp only
    rw [heq₁ xy, heq₂ xy]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ p ∈ S₁ ∪ S₂, (if p ∈ S₁ then b₁ p else 0) * weightBasisInt m p xy) =
        ∑ p ∈ S₁, b₁ p * weightBasisInt m p xy := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))]
      · exact Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hpnot; simp [hpnot]
    have h2 : (∑ p ∈ S₁ ∪ S₂, (if p ∈ S₂ then b₂ p else 0) * weightBasisInt m p xy) =
        ∑ p ∈ S₂, b₂ p * weightBasisInt m p xy := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))]
      · exact Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hpnot; simp [hpnot]
    rw [h1, h2]

lemma hasWeightDegLt_smul {m q W : ℕ} (c : ℤ) {F : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q W (fun xy => c * F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  refine ⟨S, fun p => c * b p, hS, fun xy => ?_⟩
  dsimp only
  rw [heq xy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma hasWeightDegLt_sum {ι : Type*} (T : Finset ι) {m q W : ℕ}
    (f : ι → ℤ × (Fin m → ℕ) → ℤ)
    (hf : ∀ t ∈ T, HasWeightDegLt m q W (f t)) :
    HasWeightDegLt m q W (fun xy => ∑ t ∈ T, f t xy) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using hasWeightDegLt_zero_fn m q W
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun t ht => hf t (Finset.mem_insert_of_mem ht)
    rcases hasWeightDegLt_add h1 h2 with ⟨S, b, hS, hsum⟩
    refine ⟨S, b, hS, fun xy => ?_⟩
    dsimp only
    rw [Finset.sum_insert ha]
    exact hsum xy

lemma hasWeightDegLt_single {m q W : ℕ} (p : ℕ × (Fin m → ℕ))
    (hp : q * p.1 + ∑ i : Fin m, p.2 i < W) :
    HasWeightDegLt m q W (weightBasisInt m p) :=
  ⟨{p}, fun _ => 1, fun p' hp' => by rw [Finset.mem_singleton.mp hp']; exact hp,
    fun xy => by simp⟩

/-- `x ↦ x + 1` 전진차분은 가중 차수를 `q`만큼 낮춘다 (`W → W - q`). -/
lemma hasWeightDegLt_diff_x {m q W : ℕ} {F : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q (W - q) (fun xy => F (xy.1 + 1, xy.2) - F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  have hrew : (fun xy : ℤ × (Fin m → ℕ) => F (xy.1 + 1, xy.2) - F xy) =
      fun xy => ∑ p ∈ S, b p * (weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) := by
    ext xy
    rw [heq (xy.1 + 1, xy.2), heq xy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrew]
  refine hasWeightDegLt_sum S _ fun p hp => ?_
  refine hasWeightDegLt_smul (b p) ?_
  have hw := hS p hp
  cases hr : p.1 with
  | zero =>
    have hzero : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) = fun _ => 0 := by
      ext xy; simp [weightBasisInt, hr]
    rw [hzero]; exact hasWeightDegLt_zero_fn m q (W - q)
  | succ r' =>
    have hstep : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) =
        weightBasisInt m (r', p.2) := by
      ext xy
      dsimp only [weightBasisInt]
      rw [hr]
      have hsub := intChoose_succ_sub xy.1 r'
      calc intChoose (xy.1 + 1) (r' + 1) * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) -
            intChoose xy.1 (r' + 1) * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ))
          = (intChoose (xy.1 + 1) (r' + 1) - intChoose xy.1 (r' + 1)) *
              (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) := by ring
        _ = intChoose xy.1 r' * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) := by rw [hsub]
    rw [hstep]
    refine hasWeightDegLt_single (r', p.2) ?_
    dsimp only
    rw [hr] at hw
    have : q * (r' + 1) = q * r' + q := by ring
    omega

/-- `(x, y) ↦ (x + d, y + e_{i₀})` 전단 전진차분은 가중 차수를 최소 `1`만큼 낮춘다 (`W → W - 1`). -/
lemma hasWeightDegLt_diff_y {m q W : ℕ} (hq : 1 ≤ q) (d : ℕ) (i₀ : Fin m)
    {F : ℤ × (Fin m → ℕ) → ℤ} (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q (W - 1)
      (fun xy => F (xy.1 + (d : ℤ), fun i => if i = i₀ then xy.2 i + 1 else xy.2 i) - F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  let shY (y : Fin m → ℕ) : Fin m → ℕ := fun i => if i = i₀ then y i + 1 else y i
  have hrew : (fun xy : ℤ × (Fin m → ℕ) => F (xy.1 + (d : ℤ), shY xy.2) - F xy) =
      fun xy => ∑ p ∈ S, b p * (weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) := by
    ext xy
    rw [heq (xy.1 + (d : ℤ), shY xy.2), heq xy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  change HasWeightDegLt m q (W - 1) (fun xy => F (xy.1 + (d : ℤ), shY xy.2) - F xy)
  rw [hrew]
  refine hasWeightDegLt_sum S _ fun p hp => ?_
  refine hasWeightDegLt_smul (b p) ?_
  have hw := hS p hp
  have hshift_x : ∀ x : ℤ, intChoose (x + (d : ℤ)) p.1 =
      intChoose x p.1 + ∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * intChoose x k := by
    intro x
    rw [intChoose_shift_nat x d p.1, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring
  cases hν0 : p.2 i₀ with
  | zero =>
    have hprod_eq : ∀ y : Fin m → ℕ,
        (∏ i : Fin m, ((shY y i).choose (p.2 i) : ℤ)) =
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℤ) := by
      intro y
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [shY, hν0]
      · simp [shY, hi]
    have hdiff_eq : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) =
        fun xy => ∑ k ∈ Finset.range p.1,
          (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, p.2) xy := by
      ext xy
      dsimp only [weightBasisInt]
      rw [hprod_eq xy.2, hshift_x xy.1, add_mul, add_sub_cancel_left, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_eq]
    refine hasWeightDegLt_sum (Finset.range p.1) _ fun k hk => ?_
    refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, p.2) ?_)
    dsimp only
    have hk_lt : k < p.1 := Finset.mem_range.mp hk
    have hqk : q * k + q ≤ q * p.1 := by
      have : k + 1 ≤ p.1 := by omega
      calc q * k + q = q * (k + 1) := by ring
        _ ≤ q * p.1 := Nat.mul_le_mul_left q this
    omega
  | succ c =>
    let ν' : Fin m → ℕ := fun i => if i = i₀ then c else p.2 i
    have hsum_ν' : ∑ i : Fin m, ν' i + 1 = ∑ i : Fin m, p.2 i := by
      have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ i₀)
      have heq_er : ∑ i ∈ Finset.univ.erase i₀, ν' i = ∑ i ∈ Finset.univ.erase i₀, p.2 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [ν', hne]
      have hν'0 : ν' i₀ = c := by simp [ν']
      omega
    have hprod_split : ∀ y : Fin m → ℕ,
        (∏ i : Fin m, ((shY y i).choose (p.2 i) : ℤ)) =
        (∏ i : Fin m, ((y i).choose (p.2 i) : ℤ)) +
        (∏ i : Fin m, ((y i).choose (ν' i) : ℤ)) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ (fun i => ((y i).choose (ν' i) : ℤ)) (Finset.mem_univ i₀)]
      have heq_rest1 : (∏ i ∈ Finset.univ.erase i₀, ((shY y i).choose (p.2 i) : ℤ)) =
          ∏ i ∈ Finset.univ.erase i₀, ((y i).choose (p.2 i) : ℤ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [shY, Finset.ne_of_mem_erase hi]
      have heq_rest2 : (∏ i ∈ Finset.univ.erase i₀, ((y i).choose (ν' i) : ℤ)) =
          ∏ i ∈ Finset.univ.erase i₀, ((y i).choose (p.2 i) : ℤ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [ν', Finset.ne_of_mem_erase hi]
      rw [heq_rest1, heq_rest2]
      have h_i0 : ((shY y i₀).choose (p.2 i₀) : ℤ) =
          ((y i₀).choose (p.2 i₀) : ℤ) + ((y i₀).choose (ν' i₀) : ℤ) := by
        simp only [shY, ite_true, ν', hν0, Nat.choose_succ_succ]
        push_cast; ring
      rw [h_i0, add_mul]
    have hdiff_eq : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) =
        fun xy =>
          (∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, p.2) xy) +
          (∑ k ∈ Finset.range (p.1 + 1), (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, ν') xy) := by
      ext xy
      dsimp only [weightBasisInt]
      set P1 : ℤ := ∏ i : Fin m, ((xy.2 i).choose (p.2 i) : ℤ)
      set P2 : ℤ := ∏ i : Fin m, ((xy.2 i).choose (ν' i) : ℤ)
      set S1 : ℤ := ∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * intChoose xy.1 k
      set S2 : ℤ := ∑ k ∈ Finset.range (p.1 + 1), (d.choose (p.1 - k) : ℤ) * intChoose xy.1 k
      have hx1 : intChoose (xy.1 + (d : ℤ)) p.1 = intChoose xy.1 p.1 + S1 := hshift_x xy.1
      have hx2 : intChoose (xy.1 + (d : ℤ)) p.1 = S2 := intChoose_shift_nat xy.1 d p.1
      have hmul1 : S1 * P1 = ∑ k ∈ Finset.range p.1,
          (d.choose (p.1 - k) : ℤ) * (intChoose xy.1 k * P1) := by
        dsimp only [S1]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hmul2 : S2 * P2 = ∑ k ∈ Finset.range (p.1 + 1),
          (d.choose (p.1 - k) : ℤ) * (intChoose xy.1 k * P2) := by
        dsimp only [S2]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hprod_split xy.2]
      change intChoose (xy.1 + (d : ℤ)) p.1 * (P1 + P2) - intChoose xy.1 p.1 * P1 = _
      rw [mul_add, hx2, ← hmul1, ← hmul2]
      have hrel : S2 = intChoose xy.1 p.1 + S1 := hx2.symm.trans hx1
      rw [hrel]; ring
    rw [hdiff_eq]
    refine hasWeightDegLt_add ?_ ?_
    · refine hasWeightDegLt_sum (Finset.range p.1) _ fun k hk => ?_
      refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, p.2) ?_)
      dsimp only
      have hk_lt : k < p.1 := Finset.mem_range.mp hk
      have hqk : q * k + q ≤ q * p.1 := by
        have : k + 1 ≤ p.1 := by omega
        calc q * k + q = q * (k + 1) := by ring
          _ ≤ q * p.1 := Nat.mul_le_mul_left q this
      omega
    · refine hasWeightDegLt_sum (Finset.range (p.1 + 1)) _ fun k hk => ?_
      refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, ν') ?_)
      dsimp only
      have hk_le : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hqk : q * k ≤ q * p.1 := Nat.mul_le_mul_left q hk_le
      omega

/-- 정수 계수표 `b`에 대한 가중 이항 다항식의 `(x, y)` 평가값. -/
def evalWeightInt (m q D : ℕ) (b : ℕ × (Fin m → ℕ) → ℤ) (xy : ℤ × (Fin m → ℕ)) : ℤ :=
  ∑ p ∈ weightSimplex m q D, b p * weightBasisInt m p xy

lemma hasWeightDegLt_evalWeightInt {m q D : ℕ} (hq : 1 ≤ q) (b : ℕ × (Fin m → ℕ) → ℤ) :
    HasWeightDegLt m q D (evalWeightInt m q D b) :=
  ⟨weightSimplex m q D, b, fun _ hp => (mem_weightSimplex hq).mp hp, fun _ => rfl⟩

/-- 유리수 계수표 `c`에 대한 가중 이항 다항식의 `(x, y)` 평가값. -/
def evalWeightRat (m q D : ℕ) (c : ℕ × (Fin m → ℕ) → ℚ) (x : ℤ) (y : Fin m → ℕ) : ℚ :=
  ∑ p ∈ weightSimplex m q D,
    c p * (intChoose x p.1 : ℚ) * ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)

def uExp {m : ℕ} (s : Fin (m + 1) →₀ ℕ) : ℕ := s 0
def tExp {m : ℕ} (s : Fin (m + 1) →₀ ℕ) : Fin m → ℕ := fun i => s (Fin.succ i)

def ellMonVal (m q : ℕ) (v : Fin m → ℤ) (F : ℤ × (Fin m → ℕ) → ℤ)
    (s : Fin (m + 1) →₀ ℕ) : ZMod q :=
  let j : ℤ := (uExp s : ℤ)
  let y : Fin m → ℕ := tExp s
  let vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
  if (j - vy) % ((m * q : ℕ) : ℤ) = 0 then
    (F ((j - vy) / ((m * q : ℕ) : ℤ), y) : ZMod q)
  else 0

/-- 정수 함수 `F`가 유도하는 $\mathbb{F}_q[u, T_0, \dots, T_{m-1}]$ 위의 명시적 선형범함수 $\ell_F$. -/
noncomputable def ellFunctional (m q : ℕ) (v : Fin m → ℤ)
    (F : ℤ × (Fin m → ℕ) → ℤ) : MvPolynomial (Fin (m + 1)) (ZMod q) →ₗ[ZMod q] ZMod q where
  toFun f := ∑ s ∈ f.support, f.coeff s * ellMonVal m q v F s
  map_add' f g := by
    classical
    have hf : ∑ s ∈ f.support, f.coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, f.coeff s * ellMonVal m q v F s :=
      Finset.sum_subset Finset.subset_union_left fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    have hg : ∑ s ∈ g.support, g.coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, g.coeff s * ellMonVal m q v F s :=
      Finset.sum_subset Finset.subset_union_right fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    have hfg : ∑ s ∈ (f + g).support, (f + g).coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, (f + g).coeff s * ellMonVal m q v F s :=
      Finset.sum_subset MvPolynomial.support_add fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [hf, hg, hfg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : ∑ s ∈ (c • f).support, (c • f).coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support, (c • f).coeff s * ellMonVal m q v F s :=
      Finset.sum_subset MvPolynomial.support_smul fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

lemma ellFunctional_monomial (m q : ℕ) (v : Fin m → ℤ)
    (F : ℤ × (Fin m → ℕ) → ℤ) (s : Fin (m + 1) →₀ ℕ) (c : ZMod q) :
    ellFunctional m q v F (MvPolynomial.monomial s c) = c * ellMonVal m q v F s := by
  classical
  dsimp only [ellFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : s ∈ (MvPolynomial.monomial s c).support
  · rw [Finset.sum_eq_single s]
    · simp [MvPolynomial.coeff_monomial]
    · intro s' _ hs'
      have h0 : (MvPolynomial.monomial s c).coeff s' = 0 := by
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd h.symm hs'
      rw [h0, zero_mul]
    · intro hnot; exact absurd hs hnot
  · have hc0 : c = 0 := by
      have h0 := MvPolynomial.notMem_support_iff.mp hs
      simpa [MvPolynomial.coeff_monomial] using h0
    subst hc0; simp

lemma ellFunctional_mul_u_pow_mq {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (v : Fin m → ℤ) (F : ℤ × (Fin m → ℕ) → ℤ) (f : MvPolynomial (Fin (m + 1)) (ZMod q)) :
    ellFunctional m q v F (((MvPolynomial.X 0) ^ (m * q) - 1) * f) =
      ellFunctional m q v (fun xy => F (xy.1 + 1, xy.2) - F xy) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have hXpow : (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (m * q) =
        MvPolynomial.monomial (Finsupp.single 0 (m * q)) 1 := MvPolynomial.X_pow_eq_monomial
    rw [sub_mul, one_mul, map_sub, hXpow, MvPolynomial.monomial_mul_monomial, one_mul,
        ellFunctional_monomial, ellFunctional_monomial, ellFunctional_monomial]
    dsimp only [ellMonVal]
    have hu : uExp (Finsupp.single 0 (m * q) + s) = uExp s + m * q := by
      simp [uExp, add_comm]
    have ht : tExp (Finsupp.single 0 (m * q) + s) = tExp s := by
      ext i; simp [tExp]
    rw [hu, ht]
    set j : ℤ := (uExp s : ℤ)
    set y : Fin m → ℕ := tExp s
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm hq
    have h_shift : (((uExp s + m * q : ℕ) : ℤ) - vy) = (j - vy) + 1 * M := by
      dsimp only [j, M]; push_cast; ring
    have hmod_eq : (((uExp s + m * q : ℕ) : ℤ) - vy) % M = (j - vy) % M := by
      rw [h_shift, Int.add_mul_emod_self_right]
    rw [hmod_eq]
    by_cases h0 : (j - vy) % M = 0
    · simp only [h0, ite_true]
      have hdiv : (((uExp s + m * q : ℕ) : ℤ) - vy) / M = (j - vy) / M + 1 := by
        rw [h_shift, Int.add_mul_ediv_right _ _ hM_pos.ne']
      rw [hdiv]
      push_cast; ring
    · simp [h0]
  | add f g ihf ihg =>
    rw [mul_add, map_add, map_add, ihf, ihg]

lemma ellFunctional_mul_H {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (v : Fin m → ℤ) (i₀ : Fin m) (a d : ℕ)
    (had : (a : ℤ) = v i₀ + ((m * q : ℕ) : ℤ) * (d : ℤ))
    (F : ℤ × (Fin m → ℕ) → ℤ) (f : MvPolynomial (Fin (m + 1)) (ZMod q)) :
    ellFunctional m q v F (((MvPolynomial.X 0) ^ a * MvPolynomial.X (Fin.succ i₀) - 1) * f) =
      ellFunctional m q v
        (fun xy => F (xy.1 + (d : ℤ), fun i => if i = i₀ then xy.2 i + 1 else xy.2 i) - F xy) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    let ds : Fin (m + 1) →₀ ℕ := Finsupp.single 0 a + Finsupp.single (Fin.succ i₀) 1
    have hmon : (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ a *
        MvPolynomial.X (Fin.succ i₀) = MvPolynomial.monomial ds 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [sub_mul, one_mul, map_sub, hmon, MvPolynomial.monomial_mul_monomial, one_mul,
        ellFunctional_monomial, ellFunctional_monomial, ellFunctional_monomial]
    dsimp only [ellMonVal]
    have hu : uExp (ds + s) = uExp s + a := by
      simp [uExp, ds, add_comm]
    have ht : tExp (ds + s) = (fun i => if i = i₀ then tExp s i + 1 else tExp s i) := by
      ext i
      dsimp only [tExp, ds]
      have h0i : (Finsupp.single (0 : Fin (m + 1)) a) i.succ = 0 := by simp
      rw [Finsupp.add_apply, Finsupp.add_apply, h0i, zero_add]
      by_cases hi : i = i₀
      · subst hi; simp [add_comm]
      · have hne : i₀.succ ≠ i.succ := fun h => hi (Fin.succ_inj.mp h).symm
        rw [Finsupp.single_eq_of_ne hne.symm, if_neg hi, zero_add]
    rw [hu, ht]
    set j : ℤ := (uExp s : ℤ)
    set y : Fin m → ℕ := tExp s
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm hq
    have hvy_new : (∑ i : Fin m, v i * ((if i = i₀ then y i + 1 else y i : ℕ) : ℤ)) =
        vy + v i₀ := by
      dsimp only [vy]
      have hterm : ∀ i : Fin m, v i * ((if i = i₀ then y i + 1 else y i : ℕ) : ℤ) =
          v i * (y i : ℤ) + if i = i₀ then v i₀ else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp; ring
        · simp [hi]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rw [hvy_new]
    have h_shift : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) = (j - vy) + (d : ℤ) * M := by
      dsimp only [j, M]
      push_cast
      have had' : (a : ℤ) = v i₀ + ((m : ℤ) * (q : ℤ)) * (d : ℤ) := by exact_mod_cast had
      linarith
    have hmod_eq : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) % M = (j - vy) % M := by
      rw [h_shift, Int.add_mul_emod_self_right]
    rw [hmod_eq]
    by_cases h0 : (j - vy) % M = 0
    · simp only [h0, ite_true]
      have hdiv : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) / M = (j - vy) / M + (d : ℤ) := by
        rw [h_shift, Int.add_mul_ediv_right _ _ hM_pos.ne']
      rw [hdiv]
      push_cast; ring
    · simp [h0]
  | add f g ihf ihg =>
    rw [mul_add, map_add, map_add, ihf, ihg]

lemma ellFunctional_vanish_high_weight {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (v : Fin m → ℤ) (a d : Fin m → ℕ)
    (had : ∀ i, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ)) :
    ∀ (W : ℕ) (F : ℤ × (Fin m → ℕ) → ℤ), HasWeightDegLt m q W F →
      ∀ (r : ℕ) (ν : Fin m → ℕ), W ≤ q * r + ∑ i : Fin m, ν i →
        ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
          ellFunctional m q v F
            (((MvPolynomial.X 0) ^ m - 1) ^ (q * r) *
              (∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f) = 0 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  intro W F hF r
  induction r generalizing W F with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, zero_add]
    intro ν hW f
    suffices h_ind : ∀ (S_ν : ℕ) (W' : ℕ) (F' : ℤ × (Fin m → ℕ) → ℤ), HasWeightDegLt m q W' F' →
        ∀ (ν' : Fin m → ℕ), ∑ i, ν' i = S_ν → W' ≤ S_ν →
          ∀ f' : MvPolynomial (Fin (m + 1)) (ZMod q),
            ellFunctional m q v F'
              ((∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i)) * f') = 0 by
      exact h_ind (∑ i, ν i) W F hF ν rfl hW f
    intro S_ν
    induction S_ν with
    | zero =>
      intro W' F' hF' ν' _ hW0 f'
      have hW_eq0 : W' = 0 := by omega
      subst hW_eq0
      have hF0 := hasWeightDegLt_zero hF'
      dsimp only [ellFunctional, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [ellMonVal, hF0]
    | succ s ih_s =>
      intro W' F' hF' ν' hsum hW' f'
      have hex : ∃ i₀ : Fin m, 0 < ν' i₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ i, ν' i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hex with ⟨i₀, hi₀⟩
      let ν'' : Fin m → ℕ := fun i => if i = i₀ then ν' i - 1 else ν' i
      have hprod_eq : (∏ i : Fin m, ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (a i) *
            MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i)) =
          ((MvPolynomial.X 0) ^ (a i₀) * MvPolynomial.X (Fin.succ i₀) - 1) *
          ∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν'' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h1 : ν' i₀ = (ν' i₀ - 1) + 1 := by omega
        have h2 : ν'' i₀ = ν' i₀ - 1 := by simp [ν'']
        have her : (∏ i ∈ Finset.univ.erase i₀,
              ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (a i) *
                MvPolynomial.X (Fin.succ i) - 1) ^ (ν'' i)) =
            ∏ i ∈ Finset.univ.erase i₀,
              ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [ν'', Finset.ne_of_mem_erase hi]
        rw [her, h2]
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hprod_eq, mul_assoc, ellFunctional_mul_H hm hq1 v i₀ (a i₀) (d i₀) (had i₀)]
      have hsum'' : ∑ i : Fin m, ν'' i = s := by
        have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ ν'' (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, ν'' i = ∑ i ∈ Finset.univ.erase i₀, ν' i :=
          Finset.sum_congr rfl fun i hi => by simp [ν'', Finset.ne_of_mem_erase hi]
        have hν''0 : ν'' i₀ = ν' i₀ - 1 := by simp [ν'']
        omega
      exact ih_s (W' - 1) _ (hasWeightDegLt_diff_y hq1 (d i₀) i₀ hF') ν'' hsum'' (by omega) f'
  | succ r ih_r =>
    intro ν hW f
    have hpow_split : ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ m - 1) ^ (q * (r + 1)) =
        ((MvPolynomial.X 0) ^ (m * q) - 1) * ((MvPolynomial.X 0) ^ m - 1) ^ (q * r) := by
      rw [show q * (r + 1) = q + q * r by ring, pow_add]
      congr 1
      rw [sub_pow_char, ← pow_mul, one_pow]
    rw [hpow_split]
    rw [show (((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (m * q) - 1) *
          ((MvPolynomial.X 0) ^ m - 1) ^ (q * r)) *
          (∏ i, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f =
        ((MvPolynomial.X 0) ^ (m * q) - 1) *
          (((MvPolynomial.X 0) ^ m - 1) ^ (q * r) *
            (∏ i, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f) by ring]
    rw [ellFunctional_mul_u_pow_mq hm hq1 v F]
    refine ih_r (W - q) _ (hasWeightDegLt_diff_x hF) ν ?_ f
    have : q * (r + 1) = q * r + q := by ring
    omega

/-- 순환 선행자 `(i - 1) mod m`: 비의존적 정의 `⟨(i.val + m - 1) % m, _⟩`. -/
def cycPred {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

/-- 두 순환 다항식 아이디얼 표현의 일치 (`Pasten Lemma 2.1`의 대수적 핵심). -/
lemma cyclic_ideal_presentations_eq {m q : ℕ} (hm : 2 ≤ m)
    (a : Fin m → ℕ) (ha_mod : ∀ i : Fin m, a i % m = i.val) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₁ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {u ^ m - 1} ∪ Set.range (fun i : Fin m => u ^ (a i) * T i - 1)
    let G₂ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {T ⟨0, by omega⟩ - 1} ∪ Set.range (fun i : Fin m => u * T i - T (cycPred (by omega) i))
    Ideal.span G₁ = Ideal.span G₂ := by
  intro u T G₁ G₂
  set I₁ := Ideal.span G₁
  set I₂ := Ideal.span G₂
  have hm1 : 1 ≤ m := by omega
  have hpow_mult : ∀ {I : Ideal (MvPolynomial (Fin (m + 1)) (ZMod q))},
      u ^ m - 1 ∈ I → ∀ k : ℕ, u ^ (m * k) - 1 ∈ I := by
    intro I huI k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrew : u ^ (m * (k + 1)) - 1 = u ^ (m * k) * (u ^ m - 1) + (u ^ (m * k) - 1) := by
        rw [show m * (k + 1) = m * k + m by ring, pow_add]; ring
      rw [hrew]
      exact I.add_mem (I.mul_mem_left _ huI) ih
  have hdvd_of_add_mod : ∀ X r : ℕ, r < m → (X + r) % m = r → m ∣ X := by
    intro X r hr hmod
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.add_mod X r m
    rw [Nat.mod_eq_of_lt hr] at h1
    set Xm := X % m
    have hXm : Xm < m := Nat.mod_lt X hm1
    have hxr : (Xm + r) % m = r := h1.symm.trans hmod
    by_cases hlt : Xm + r < m
    · rw [Nat.mod_eq_of_lt hlt] at hxr; omega
    · have hsub := Nat.mod_eq_sub_mod (by omega : m ≤ Xm + r)
      rw [Nat.mod_eq_of_lt (by omega : Xm + r - m < m)] at hsub
      omega
  apply le_antisymm
  · have hT0 : T ⟨0, by omega⟩ - 1 ∈ I₂ := Ideal.subset_span (Or.inl rfl)
    have hG2 : ∀ i : Fin m, u * T i - T (cycPred hm1 i) ∈ I₂ :=
      fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hchain : ∀ s : ℕ, s ≤ m →
        T ⟨(m - s) % m, Nat.mod_lt _ hm1⟩ - u ^ s ∈ I₂ := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa [Nat.mod_self] using hT0
      | succ s ih =>
        intro hs1
        have ih_s := ih (by omega)
        let idx_cur : Fin m := ⟨(m - s) % m, Nat.mod_lt _ hm1⟩
        have hpred_eq : cycPred hm1 idx_cur = ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ := by
          ext; dsimp only [cycPred, idx_cur]
          by_cases hs0 : s = 0
          · subst hs0
            simp [Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          · have hms_lt : m - s < m := by omega
            rw [Nat.mod_eq_of_lt hms_lt]
            have hval : m - s + m - 1 = (m - (s + 1)) + m := by omega
            rw [hval, Nat.add_mod_right]
        have hid : T ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ - u ^ (s + 1) =
            u * (T idx_cur - u ^ s) - (u * T idx_cur - T (cycPred hm1 idx_cur)) := by
          rw [hpred_eq, pow_succ]; ring
        rw [hid]
        exact I₂.sub_mem (I₂.mul_mem_left u ih_s) (hG2 idx_cur)
    have hum_I2 : u ^ m - 1 ∈ I₂ := by
      have hm_step := hchain m le_rfl
      simp only [Nat.sub_self, Nat.zero_mod] at hm_step
      have hdiff : u ^ m - 1 = (T ⟨0, by omega⟩ - 1) - (T ⟨0, by omega⟩ - u ^ m) := by ring
      rw [hdiff]
      exact I₂.sub_mem hT0 hm_step
    rw [Ideal.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · exact hum_I2
    · dsimp only
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        have hdvd0 : m ∣ a ⟨0, by omega⟩ := by
          rw [Nat.dvd_iff_mod_eq_zero]; exact ha_mod ⟨0, by omega⟩
        rcases hdvd0 with ⟨k, ha0⟩
        rw [ha0]
        have hu_ak := hpow_mult hum_I2 k
        have hrew : u ^ (m * k) * T ⟨0, by omega⟩ - 1 =
            u ^ (m * k) * (T ⟨0, by omega⟩ - 1) + (u ^ (m * k) - 1) := by ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hT0) hu_ak
      · set s : ℕ := m - i.val
        have hs_le : s ≤ m := by omega
        have hms : (m - s) % m = i.val := by
          rw [show m - s = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hTi : T i - u ^ s ∈ I₂ := by
          have hc := hchain s hs_le
          have hfin : (⟨(m - s) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := Fin.ext hms
          rwa [hfin] at hc
        have hdvd_sum : m ∣ (a i + s) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ha_mod i,
              Nat.mod_eq_of_lt (by omega : s < m), show i.val + s = m by omega, Nat.mod_self]
        rcases hdvd_sum with ⟨k, hak⟩
        have huk : u ^ (m * k) - 1 ∈ I₂ := hpow_mult hum_I2 k
        have hrew : u ^ (a i) * T i - 1 =
            u ^ (a i) * (T i - u ^ s) + (u ^ (m * k) - 1) := by
          rw [← hak, pow_add]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hTi) huk
  · have hum_I1 : u ^ m - 1 ∈ I₁ := Ideal.subset_span (Or.inl rfl)
    have hH_I1 : ∀ i : Fin m, u ^ (a i) * T i - 1 ∈ I₁ :=
      fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hcancel_um : ∀ (k : ℕ) (g : MvPolynomial (Fin (m + 1)) (ZMod q)),
        u ^ (m * k) * g ∈ I₁ → g ∈ I₁ := by
      intro k g hg
      have huk := hpow_mult hum_I1 k
      have hrew : g = u ^ (m * k) * g - (u ^ (m * k) - 1) * g := by ring
      rw [hrew]
      exact I₁.sub_mem hg (I₁.mul_mem_right g huk)
    rw [Ideal.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · set i0 : Fin m := ⟨0, by omega⟩
      have hdvd0 : m ∣ a i0 := by rw [Nat.dvd_iff_mod_eq_zero]; exact ha_mod i0
      rcases hdvd0 with ⟨k, ha0⟩
      refine hcancel_um k (T i0 - 1) ?_
      have hrew : u ^ (m * k) * (T i0 - 1) =
          (u ^ (a i0) * T i0 - 1) - (u ^ (m * k) - 1) := by rw [ha0]; ring
      rw [hrew]
      exact I₁.sub_mem (hH_I1 i0) (hpow_mult hum_I1 k)
    · dsimp only
      let j := cycPred hm1 i
      have hmod_eq : (a j + 1) % m = a i % m := by
        rw [ha_mod i, Nat.add_mod, ha_mod j, Nat.mod_eq_of_lt (by omega : 1 < m)]
        dsimp only [j, cycPred]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
              show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hval : i.val + m - 1 = (i.val - 1) + m := by omega
          rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      set K_E : ℕ := a i + a j + 1
      set E : ℕ := m * K_E
      have hai_le_E : a i ≤ E := by
        have h1 : 1 * K_E ≤ m * K_E := Nat.mul_le_mul_right K_E hm1
        dsimp only [E, K_E] at h1 ⊢; omega
      have haj_le_E : a j ≤ E := by
        have h1 : 1 * K_E ≤ m * K_E := Nat.mul_le_mul_right K_E hm1
        dsimp only [E, K_E] at h1 ⊢; omega
      refine hcancel_um K_E (u * T i - T j) ?_
      have hu_diff_mem : u ^ (E + 1 - a i) - u ^ (E - a j) ∈ I₁ := by
        rcases le_total (a i) (a j + 1) with hle2 | hle2
        · set Δ : ℕ := (a j + 1) - a i
          have hsum_Δ : (E - a j) + Δ = E + 1 - a i := by omega
          have hdvd_Δ : m ∣ Δ := by
            refine hdvd_of_add_mod Δ (a i % m) (Nat.mod_lt _ hm1) ?_
            have h2 : (Δ + a i % m) % m = (Δ + a i) % m := by
              conv_lhs => rw [Nat.add_mod]
              rw [Nat.mod_mod, ← Nat.add_mod]
            rw [h2, show Δ + a i = a j + 1 by omega, hmod_eq]
          rcases hdvd_Δ with ⟨kΔ, hkΔ⟩
          have hrew : u ^ (E + 1 - a i) - u ^ (E - a j) =
              u ^ (E - a j) * (u ^ (m * kΔ) - 1) := by
            rw [← hsum_Δ, hkΔ, pow_add]; ring
          rw [hrew]
          exact I₁.mul_mem_left _ (hpow_mult hum_I1 kΔ)
        · set Δ : ℕ := a i - (a j + 1)
          have hsum_Δ : (E + 1 - a i) + Δ = E - a j := by omega
          have hdvd_Δ : m ∣ Δ := by
            refine hdvd_of_add_mod Δ ((a j + 1) % m) (Nat.mod_lt _ hm1) ?_
            have h2 : (Δ + (a j + 1) % m) % m = (Δ + (a j + 1)) % m := by
              conv_lhs => rw [Nat.add_mod]
              rw [Nat.mod_mod, ← Nat.add_mod]
            rw [h2, show Δ + (a j + 1) = a i by omega, hmod_eq]
          rcases hdvd_Δ with ⟨kΔ, hkΔ⟩
          have hrew : u ^ (E + 1 - a i) - u ^ (E - a j) =
              -(u ^ (E + 1 - a i) * (u ^ (m * kΔ) - 1)) := by
            rw [← hsum_Δ, hkΔ, pow_add]; ring
          rw [hrew]
          exact I₁.neg_mem (I₁.mul_mem_left _ (hpow_mult hum_I1 kΔ))
      have hmain_id : u ^ E * (u * T i - T j) =
          u ^ (E + 1 - a i) * (u ^ (a i) * T i - 1) -
          u ^ (E - a j) * (u ^ (a j) * T j - 1) +
          (u ^ (E + 1 - a i) - u ^ (E - a j)) := by
        have h1 : u ^ (E + 1 - a i) * u ^ (a i) = u ^ E * u := by
          rw [← pow_add, show E + 1 - a i + a i = E + 1 by omega, pow_succ]
        have h2 : u ^ (E - a j) * u ^ (a j) = u ^ E := by
          rw [← pow_add, show E - a j + a j = E by omega]
        calc u ^ E * (u * T i - T j)
            = (u ^ E * u) * T i - u ^ E * T j := by ring
          _ = (u ^ (E + 1 - a i) * u ^ (a i)) * T i - (u ^ (E - a j) * u ^ (a j)) * T j := by rw [h1, h2]
          _ = u ^ (E + 1 - a i) * (u ^ (a i) * T i - 1) -
              u ^ (E - a j) * (u ^ (a j) * T j - 1) +
              (u ^ (E + 1 - a i) - u ^ (E - a j)) := by ring
      rw [hmain_id]
      exact I₁.add_mem
        (I₁.sub_mem (I₁.mul_mem_left _ (hH_I1 i)) (I₁.mul_mem_left _ (hH_I1 j)))
        hu_diff_mem

/-- `I₁ ^ (D + q)`는 가중 차수 `< D`인 모든 `F`에 대해 `ellFunctional`에 의해 소멸된다. -/
lemma ellFunctional_vanish_I1_pow {m q D : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (v : Fin m → ℤ) (a d : Fin m → ℕ)
    (had : ∀ i, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ))
    (F : ℤ × (Fin m → ℕ) → ℤ) (hF : HasWeightDegLt m q D F) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₁ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {u ^ m - 1} ∪ Set.range (fun i : Fin m => u ^ (a i) * T i - 1)
    ∀ g ∈ (Ideal.span G₁) ^ (D + q), ellFunctional m q v F g = 0 := by
  intro u T G₁
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  set U := u ^ m - 1
  let H : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => u ^ (a i) * T i - 1
  have hbase : ∀ (c : ℕ) (ν : Fin m → ℕ), D + q ≤ c + ∑ i : Fin m, ν i →
      ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
        ellFunctional m q v F (U ^ c * (∏ i : Fin m, H i ^ (ν i)) * f) = 0 := by
    intro c ν hcν f
    have hdiv := Nat.div_add_mod c q
    have hmod : c % q < q := Nat.mod_lt c hq_pos
    have hD_le : D ≤ q * (c / q) + ∑ i : Fin m, ν i := by omega
    have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * f =
        U ^ (q * (c / q)) * (∏ i : Fin m, H i ^ (ν i)) * (U ^ (c % q) * f) := by
      conv_lhs => rw [← hdiv, pow_add]
      ring
    rw [hrew]
    exact ellFunctional_vanish_high_weight hm v a d had D F hF (c / q) ν hD_le (U ^ (c % q) * f)
  -- Prove by induction on `t` that for all `g ∈ (span G₁)^t`, `c + ∑ ν + t ≥ D + q` implies `∀ h, ell(U^c H^ν (g * h)) = 0`!
  have hind : ∀ (t : ℕ) (g : MvPolynomial (Fin (m + 1)) (ZMod q)),
      g ∈ (Ideal.span G₁) ^ t →
        ∀ (c : ℕ) (ν : Fin m → ℕ), D + q ≤ c + (∑ i : Fin m, ν i) + t →
          ∀ h : MvPolynomial (Fin (m + 1)) (ZMod q),
            ellFunctional m q v F (U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (g * h)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro g _ c ν hcν h
      exact hbase c ν (by omega) (g * h)
    | succ t ih =>
      intro g hg
      rw [m_pow_succ'] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro r hr s hs
        -- Induct on `hr : r ∈ Ideal.span G₁`!
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro x (rfl | ⟨i₀, rfl⟩) c ν hcν h
          · have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (U * s * h) =
                U ^ (c + 1) * (∏ i : Fin m, H i ^ (ν i)) * (s * h) := by
              rw [pow_succ]; ring
            rw [hrew]
            exact ih s hs (c + 1) ν (by omega) h
          · let ν' : Fin m → ℕ := fun i => if i = i₀ then ν i + 1 else ν i
            have hsum_ν' : ∑ i : Fin m, ν' i = ∑ i : Fin m, ν i + 1 := by
              have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i₀)
              have her : ∑ i ∈ Finset.univ.erase i₀, ν' i = ∑ i ∈ Finset.univ.erase i₀, ν i :=
                Finset.sum_congr rfl fun i hi => by simp [ν', Finset.ne_of_mem_erase hi]
              have h0 : ν' i₀ = ν i₀ + 1 := by simp [ν']
              omega
            have hprod_ν' : (∏ i : Fin m, H i ^ (ν i)) * H i₀ = ∏ i : Fin m, H i ^ (ν' i) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              have her : (∏ i ∈ Finset.univ.erase i₀, H i ^ (ν' i)) =
                  ∏ i ∈ Finset.univ.erase i₀, H i ^ (ν i) :=
                Finset.prod_congr rfl fun i hi => by simp [ν', Finset.ne_of_mem_erase hi]
              rw [her, show ν' i₀ = ν i₀ + 1 by simp [ν'], pow_succ]
              ring
            have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * ((u ^ (a i₀) * T i₀ - 1) * s * h) =
                U ^ c * (∏ i : Fin m, H i ^ (ν' i)) * (s * h) := by
              change U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (H i₀ * s * h) = _
              rw [← hprod_ν']; ring
            rw [hrew]
            exact ih s hs c ν' (by omega) h
        · intro c ν _ h
          simp
        · intro x y _ _ ihx ihy c ν hcν h
          rw [add_mul, add_mul, mul_add, map_add, ihx c ν hcν h, ihy c ν hcν h, add_zero]
        · intro f x _ ihx c ν hcν h
          have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * ((f • x) * s * h) =
              U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (x * s * (f * h)) := by
            rw [smul_eq_mul]; ring
          rw [hrew]
          exact ihx c ν hcν (f * h)
      · intro x y ihx ihy c ν hcν h
        rw [add_mul, mul_add, map_add, ihx c ν hcν h, ihy c ν hcν h, add_zero]
  intro g hg
  have h1 := hind (D + q) g hg 0 (fun _ => 0) (by simp) 1
  simpa using h1

/-- `I₂ ^ t` 법으로 모든 다항식은 `uExp < t` 및 `∑ tExp ≤ t`인 단항식들의 선형결합으로 환원된다. -/
noncomputable def lowDegSubmodule (m q t : ℕ) : Submodule (ZMod q) (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
  Submodule.span (ZMod q)
    { f | ∃ s : Fin (m + 1) →₀ ℕ, uExp s < t ∧ (∑ i : Fin m, tExp s i ≤ t) ∧
        f = MvPolynomial.monomial s 1 }

lemma lowDegSubmodule_mono {m q t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    lowDegSubmodule m q t₁ ≤ lowDegSubmodule m q t₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨s, hu, hT, rfl⟩
  exact ⟨s, lt_of_lt_of_le hu ht, le_trans hT ht, rfl⟩

lemma mul_G2_mem_lowDegSubmodule {m q t : ℕ} (hm : 2 ≤ m)
    {g x : MvPolynomial (Fin (m + 1)) (ZMod q)}
    (hg : g ∈ lowDegSubmodule m q t)
    (hx : x ∈ ({MvPolynomial.X (Fin.succ ⟨0, by omega⟩) - 1} ∪
      Set.range (fun i : Fin m =>
        MvPolynomial.X 0 * MvPolynomial.X (Fin.succ i) -
          MvPolynomial.X (Fin.succ (cycPred (by omega) i))) :
        Set (MvPolynomial (Fin (m + 1)) (ZMod q)))) :
    g * x ∈ lowDegSubmodule m q (t + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨s, hu, hT, rfl⟩
    have hsum_add1 : ∀ i₀ : Fin m,
        ∑ i : Fin m, tExp (s + Finsupp.single (Fin.succ i₀) 1) i = (∑ i : Fin m, tExp s i) + 1 := by
      intro i₀
      have hterm : ∀ i : Fin m, tExp (s + Finsupp.single (Fin.succ i₀) 1) i =
          tExp s i + if i = i₀ then 1 else 0 := by
        intro i
        dsimp only [tExp]
        rw [Finsupp.add_apply]
        by_cases hi : i = i₀
        · subst hi; simp
        · have hne : i₀.succ ≠ i.succ := fun h => hi (Fin.succ_inj.mp h).symm
          have h0 : (Finsupp.single i₀.succ 1) i.succ = 0 := Finsupp.single_eq_of_ne hne.symm
          simp [h0, hi]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rcases hx with rfl | ⟨i₀, rfl⟩
    · rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      refine (lowDegSubmodule m q (t + 1)).sub_mem ?_ ?_
      · refine Submodule.subset_span ⟨s + Finsupp.single (Fin.succ ⟨0, by omega⟩) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ (⟨0, by omega⟩ : Fin m)) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, h0]; omega
        · rw [hsum_add1]; omega
      · exact lowDegSubmodule_mono (by omega : t ≤ t + 1) (Submodule.subset_span ⟨s, hu, hT, rfl⟩)
    · rw [mul_sub, ← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, mul_one]
      refine (lowDegSubmodule m q (t + 1)).sub_mem ?_ ?_
      · refine Submodule.subset_span ⟨s + Finsupp.single 0 1 + Finsupp.single (Fin.succ i₀) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ i₀) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, h0]; omega
        · have h_eq : tExp (s + Finsupp.single 0 1 + Finsupp.single (Fin.succ i₀) 1) =
              tExp (s + Finsupp.single (Fin.succ i₀) 1) := by
            ext i; dsimp only [tExp]
            have h0 : (Finsupp.single (0 : Fin (m + 1)) 1) i.succ = 0 := by simp
            simp [h0]
          rw [h_eq, hsum_add1]; omega
      · refine Submodule.subset_span ⟨s + Finsupp.single (Fin.succ (cycPred (by omega) i₀)) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ (cycPred (by omega) i₀)) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, h0]; omega
        · rw [hsum_add1]; omega
  · simp
  · intro a b _ _ iha ihb
    rw [add_mul]
    exact (lowDegSubmodule m q (t + 1)).add_mem iha ihb
  · intro c a _ iha
    rw [smul_mul_assoc]
    exact (lowDegSubmodule m q (t + 1)).smul_mem c iha

lemma exists_lowDeg_mod_I2_pow {m q : ℕ} (hm : 2 ≤ m) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₂ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {T ⟨0, by omega⟩ - 1} ∪ Set.range (fun i : Fin m => u * T i - T (cycPred (by omega) i))
    ∀ (t : ℕ), 1 ≤ t → ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ g ∈ lowDegSubmodule m q t, f - g ∈ (Ideal.span G₂) ^ t := by
  intro u T G₂
  set I₂ := Ideal.span G₂
  have hm1 : 1 ≤ m := by omega
  have hT0 : T ⟨0, by omega⟩ - 1 ∈ I₂ := Ideal.subset_span (Or.inl rfl)
  have hG2 : ∀ i : Fin m, u * T i - T (cycPred hm1 i) ∈ I₂ :=
    fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have hTi_mem_L1 : ∀ i : Fin m, T i ∈ lowDegSubmodule m q 1 := by
    intro i
    refine Submodule.subset_span ⟨Finsupp.single (Fin.succ i) 1, ?_, ?_, ?_⟩
    · simp [uExp]
    · have hterm : ∀ j : Fin m, tExp (Finsupp.single (Fin.succ i) 1) j = if j = i then 1 else 0 := by
        intro j; dsimp only [tExp]
        by_cases hj : j = i
        · subst hj; simp
        · have hne : i.succ ≠ j.succ := fun h => hj (Fin.succ_inj.mp h).symm
          have h0 : (Finsupp.single i.succ 1) j.succ = 0 := Finsupp.single_eq_of_ne hne.symm
          simp [h0, hj]
      simp_rw [hterm]; simp
    · rfl
  -- Chain `T ⟨(m - s) % m⟩ - u ^ s ∈ I₂`
  have hchain : ∀ s : ℕ, s ≤ m →
      T ⟨(m - s) % m, Nat.mod_lt _ hm1⟩ - u ^ s ∈ I₂ := by
    intro s
    induction s with
    | zero => intro _; simpa [Nat.mod_self] using hT0
    | succ s ih =>
      intro hs1
      have ih_s := ih (by omega)
      let idx_cur : Fin m := ⟨(m - s) % m, Nat.mod_lt _ hm1⟩
      have hpred_eq : cycPred hm1 idx_cur = ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ := by
        ext; dsimp only [cycPred, idx_cur]
        by_cases hs0 : s = 0
        · subst hs0; simp [Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        · rw [Nat.mod_eq_of_lt (by omega : m - s < m),
              show m - s + m - 1 = (m - (s + 1)) + m by omega, Nat.add_mod_right]
      have hid : T ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ - u ^ (s + 1) =
          u * (T idx_cur - u ^ s) - (u * T idx_cur - T (cycPred hm1 idx_cur)) := by
        rw [hpred_eq, pow_succ]; ring
      rw [hid]
      exact I₂.sub_mem (I₂.mul_mem_left u ih_s) (hG2 idx_cur)
  -- Base `t = 1`: `∀ f, ∃ c : Fin m → ZMod q, f - ∑ i, C (c i) * T i ∈ I₂`
  have hbase_T : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ c : Fin m → ZMod q, f - ∑ i : Fin m, MvPolynomial.C (c i) * T i ∈ I₂ := by
    -- Helper: multiplying `∑ i, C (c i) * T i` by `u ^ s` stays modulo `I₂` in `span {T_i}`
    have hmul_u_pow : ∀ (s : ℕ) (c : Fin m → ZMod q),
        ∃ c' : Fin m → ZMod q,
          u ^ s * (∑ i : Fin m, MvPolynomial.C (c i) * T i) -
            (∑ i : Fin m, MvPolynomial.C (c' i) * T i) ∈ I₂ := by
      intro s
      induction s with
      | zero =>
        intro c; exact ⟨c, by simp⟩
      | succ s ih =>
        intro c
        -- First multiply `∑ C(c i) * T i` by `u` once:
        have hone : ∃ c₁ : Fin m → ZMod q,
            u * (∑ i : Fin m, MvPolynomial.C (c i) * T i) -
              (∑ i : Fin m, MvPolynomial.C (c₁ i) * T i) ∈ I₂ := by
          -- Express each `T (cycPred i)` as `∑ j, (if j = cycPred i then c i else 0) * T j`
          let c₁ : Fin m → ZMod q := fun j => ∑ i : Fin m, if cycPred hm1 i = j then c i else 0
          refine ⟨c₁, ?_⟩
          have hsum_eq : ∑ j : Fin m, MvPolynomial.C (c₁ j) * T j =
              ∑ i : Fin m, MvPolynomial.C (c i) * T (cycPred hm1 i) := by
            dsimp only [c₁]
            simp_rw [map_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (cycPred hm1 i)]
            · simp
            · intro j _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine I₂.sum_mem fun i _ => ?_
          have hrew : u * (MvPolynomial.C (c i) * T i) - MvPolynomial.C (c i) * T (cycPred hm1 i) =
              MvPolynomial.C (c i) * (u * T i - T (cycPred hm1 i)) := by ring
          rw [hrew]
          exact I₂.mul_mem_left _ (hG2 i)
        rcases hone with ⟨c₁, hc₁⟩
        rcases ih c₁ with ⟨c₂, hc₂⟩
        refine ⟨c₂, ?_⟩
        have hrew : u ^ (s + 1) * (∑ i, MvPolynomial.C (c i) * T i) -
              (∑ i, MvPolynomial.C (c₂ i) * T i) =
            u ^ s * (u * (∑ i, MvPolynomial.C (c i) * T i) - (∑ i, MvPolynomial.C (c₁ i) * T i)) +
            (u ^ s * (∑ i, MvPolynomial.C (c₁ i) * T i) - (∑ i, MvPolynomial.C (c₂ i) * T i)) := by
          rw [pow_succ]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hc₁) hc₂
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      let i0 : Fin m := ⟨0, by omega⟩
      refine ⟨fun i => if i = i0 then a else 0, ?_⟩
      have hsum : (∑ i : Fin m, MvPolynomial.C (if i = i0 then a else 0) * T i) =
          MvPolynomial.C a * T i0 := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hrew : MvPolynomial.C a - MvPolynomial.C a * T i0 =
          -(MvPolynomial.C a * (T i0 - 1)) := by ring
      rw [hrew]
      exact I₂.neg_mem (I₂.mul_mem_left _ hT0)
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁⟩
      rcases ih₂ with ⟨c₂, hc₂⟩
      refine ⟨fun i => c₁ i + c₂ i, ?_⟩
      have hrew : (p₁ + p₂) - (∑ i, MvPolynomial.C (c₁ i + c₂ i) * T i) =
          (p₁ - ∑ i, MvPolynomial.C (c₁ i) * T i) + (p₂ - ∑ i, MvPolynomial.C (c₂ i) * T i) := by
        simp_rw [map_add, add_mul]
        rw [Finset.sum_add_distrib]; ring
      rw [hrew]
      exact I₂.add_mem hc₁ hc₂
    | mul_X p idx ih =>
      rcases ih with ⟨c, hc⟩
      refine Fin.cases ?_ ?_ idx
      · -- `idx = 0`: multiply by `u`!
        rcases hmul_u_pow 1 c with ⟨c', hc'⟩
        simp only [pow_one] at hc'
        refine ⟨c', ?_⟩
        have hrew : p * MvPolynomial.X 0 - (∑ i, MvPolynomial.C (c' i) * T i) =
            u * (p - ∑ i, MvPolynomial.C (c i) * T i) +
            (u * (∑ i, MvPolynomial.C (c i) * T i) - ∑ i, MvPolynomial.C (c' i) * T i) := by
          dsimp only [u]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hc) hc'
      · intro j
        -- `idx = j.succ`: `X j.succ = T j ≡ u ^ s (mod I₂)`!
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [show MvPolynomial.X j.succ = T ⟨0, by omega⟩ by rw [hj_eq]]
          refine ⟨c, ?_⟩
          have hrew : p * T ⟨0, by omega⟩ - (∑ i, MvPolynomial.C (c i) * T i) =
              p * (T ⟨0, by omega⟩ - 1) + (p - ∑ i, MvPolynomial.C (c i) * T i) := by ring
          rw [hrew]
          exact I₂.add_mem (I₂.mul_mem_left _ hT0) hc
        · set s : ℕ := m - j.val
          have hms : (m - s) % m = j.val := by
            rw [show m - s = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          have hTj : T j - u ^ s ∈ I₂ := by
            have hc_s := hchain s (by omega)
            have hfin : (⟨(m - s) % m, Nat.mod_lt _ hm1⟩ : Fin m) = j := Fin.ext hms
            rwa [hfin] at hc_s
          rcases hmul_u_pow s c with ⟨c', hc'⟩
          refine ⟨c', ?_⟩
          have hrew : p * MvPolynomial.X j.succ - (∑ i, MvPolynomial.C (c' i) * T i) =
              p * (T j - u ^ s) + u ^ s * (p - ∑ i, MvPolynomial.C (c i) * T i) +
              (u ^ s * (∑ i, MvPolynomial.C (c i) * T i) - ∑ i, MvPolynomial.C (c' i) * T i) := by
            dsimp only [T]; ring
          rw [hrew]
          exact I₂.add_mem (I₂.add_mem (I₂.mul_mem_left _ hTj) (I₂.mul_mem_left _ hc)) hc'
  have hbase1 : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ g ∈ lowDegSubmodule m q 1, f - g ∈ I₂ := by
    intro f
    rcases hbase_T f with ⟨c, hc⟩
    refine ⟨∑ i : Fin m, c i • T i, ?_, ?_⟩
    · exact (lowDegSubmodule m q 1).sum_mem fun i _ =>
        (lowDegSubmodule m q 1).smul_mem (c i) (hTi_mem_L1 i)
    · have heq : (∑ i : Fin m, c i • T i) = ∑ i : Fin m, MvPolynomial.C (c i) * T i := by
        refine Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.smul_eq_C_mul]
      rwa [heq]
  -- Inductive step on powers of `I₂`: for `k ≥ 1`, `∀ x ∈ I₂ ^ k, ∃ g' ∈ lowDegSubmodule m q (k + 1), x - g' ∈ I₂ ^ (k + 1)`
  have hpow_step : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ I₂ ^ k,
      ∃ g' ∈ lowDegSubmodule m q (k + 1), x - g' ∈ I₂ ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add, pow_one]
        intro x hx
        have hspan : ∀ h : MvPolynomial (Fin (m + 1)) (ZMod q),
            ∃ g' ∈ lowDegSubmodule m q 2, h * x - g' ∈ I₂ ^ 2 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro gen hgen h
            rcases hbase1 h with ⟨g₁, hg₁, hr₁⟩
            refine ⟨g₁ * gen, mul_G2_mem_lowDegSubmodule hm hg₁ hgen, ?_⟩
            have hrew : h * gen - g₁ * gen = (h - g₁) * gen := by ring
            rw [hrew, sq]
            exact Ideal.mul_mem_mul hr₁ (Ideal.subset_span hgen)
          · intro h; exact ⟨0, (lowDegSubmodule m q 2).zero_mem, by simp⟩
          · intro y₁ y₂ _ _ ih₁ ih₂ h
            rcases ih₁ h with ⟨g₁, hg₁, hr₁⟩
            rcases ih₂ h with ⟨g₂, hg₂, hr₂⟩
            refine ⟨g₁ + g₂, (lowDegSubmodule m q 2).add_mem hg₁ hg₂, ?_⟩
            have hrew : h * (y₁ + y₂) - (g₁ + g₂) = (h * y₁ - g₁) + (h * y₂ - g₂) := by ring
            rw [hrew]
            exact (I₂ ^ 2).add_mem hr₁ hr₂
          · intro f y _ ihy h
            rcases ihy (h * f) with ⟨g', hg', hr'⟩
            refine ⟨g', hg', ?_⟩
            have hrew : h * (f • y) - g' = (h * f) * y - g' := by rw [smul_eq_mul]; ring
            rwa [hrew]
        rcases hspan 1 with ⟨g', hg', hr'⟩
        exact ⟨g', hg', by simpa using hr'⟩
      · have ih_k := ih (by omega)
        intro x hx
        rw [pow_succ] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          have hb_ind : ∀ a' ∈ I₂ ^ k,
              ∃ g' ∈ lowDegSubmodule m q (k + 2), a' * b - g' ∈ I₂ ^ (k + 2) := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · intro gen hgen a' ha'
              rcases ih_k a' ha' with ⟨g₁, hg₁, hr₁⟩
              refine ⟨g₁ * gen, mul_G2_mem_lowDegSubmodule hm hg₁ hgen, ?_⟩
              have hrew : a' * gen - g₁ * gen = (a' - g₁) * gen := by ring
              rw [hrew, pow_succ _ (k + 1)]
              exact Ideal.mul_mem_mul hr₁ (Ideal.subset_span hgen)
            · intro a' _; exact ⟨0, (lowDegSubmodule m q (k + 2)).zero_mem, by simp⟩
            · intro y₁ y₂ _ _ ih₁ ih₂ a' ha'
              rcases ih₁ a' ha' with ⟨g₁, hg₁, hr₁⟩
              rcases ih₂ a' ha' with ⟨g₂, hg₂, hr₂⟩
              refine ⟨g₁ + g₂, (lowDegSubmodule m q (k + 2)).add_mem hg₁ hg₂, ?_⟩
              have hrew : a' * (y₁ + y₂) - (g₁ + g₂) = (a' * y₁ - g₁) + (a' * y₂ - g₂) := by ring
              rw [hrew]
              exact (I₂ ^ (k + 2)).add_mem hr₁ hr₂
            · intro f y _ ihy a' ha'
              have haf : a' * f ∈ I₂ ^ k := (I₂ ^ k).mul_mem_right f ha'
              rcases ihy (a' * f) haf with ⟨g', hg', hr'⟩
              refine ⟨g', hg', ?_⟩
              have hrew : a' * (f • y) - g' = (a' * f) * y - g' := by rw [smul_eq_mul]; ring
              rwa [hrew]
          exact hb_ind a ha
        · intro x₁ x₂ ⟨g₁, hg₁, hr₁⟩ ⟨g₂, hg₂, hr₂⟩
          refine ⟨g₁ + g₂, (lowDegSubmodule m q (k + 2)).add_mem hg₁ hg₂, ?_⟩
          have hrew : (x₁ + x₂) - (g₁ + g₂) = (x₁ - g₁) + (x₂ - g₂) := by ring
          rw [hrew]
          exact (I₂ ^ (k + 2)).add_mem hr₁ hr₂
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ f
    by_cases ht0 : t = 0
    · subst ht0; simpa using hbase1 f
    · rcases ih (by omega) f with ⟨g_t, hg_t, hr_t⟩
      rcases hpow_step t (by omega) (f - g_t) hr_t with ⟨g', hg', hr'⟩
      refine ⟨g_t + g',
        (lowDegSubmodule m q (t + 1)).add_mem
          (lowDegSubmodule_mono (by omega : t ≤ t + 1) hg_t) hg', ?_⟩
      have hrew : f - (g_t + g') = (f - g_t) - g' := by ring
      rwa [hrew]

/-- 유한 유리수 계수표 `c ≠ 0`를 소수 `q`로 동시에 나누어떨어지지 않는 정수 계수표 `b`로 양수 스케일링한다. -/
lemma exists_prim_mod_prime_of_rat {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {q : ℕ} (hq : q.Prime)
    (c : ι → ℚ) (hc : ∃ p ∈ S, c p ≠ 0) :
    ∃ (b : ι → ℤ) (scale : ℚ), scale ≠ 0 ∧
      (∀ p ∈ S, (b p : ℚ) = scale * c p) ∧
      (∃ p ∈ S, (b p : ZMod q) ≠ 0) := by
  -- Clear denominators via `L = ∏ p ∈ S, (c p).den`
  let L : ℕ := ∏ p ∈ S, (c p).den
  have hL_pos : 0 < L := Finset.prod_pos fun p _ => (c p).pos
  have hInt : ∀ p ∈ S, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * c p := by
    intro p hp
    have hdvd : (c p).den ∣ L := Finset.dvd_prod_of_mem _ hp
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(c p).num * (k : ℤ), ?_⟩
    push_cast
    rw [hk]; push_cast
    have hden_ne : ((c p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c p).pos.ne'
    have hnum_den : (c p).num / ((c p).den : ℚ) = c p := Rat.num_div_den (c p)
    calc ((c p).num : ℚ) * (k : ℚ)
        = (((c p).den : ℚ) * (k : ℚ)) * ((c p).num / ((c p).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (((c p).den : ℚ) * (k : ℚ)) * c p := by rw [hnum_den]
  choose z0 hz0 using hInt
  let b0 : ι → ℤ := fun p => if hp : p ∈ S then z0 p hp else 0
  rcases hc with ⟨p_nz, hp_nz, hcp_nz⟩
  have hb0_nz : b0 p_nz ≠ 0 := by
    intro h0
    have hq0 : ((b0 p_nz : ℤ) : ℚ) = 0 := by rw [h0]; simp
    simp only [b0, dif_pos hp_nz, hz0 p_nz hp_nz] at hq0
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    exact hcp_nz ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  -- Divide all `b0 p` (`p ∈ S`) by `G := S.gcd (fun p => (b0 p).natAbs)`!
  set G : ℕ := S.gcd (fun p => (b0 p).natAbs) with hG_def
  have hG_pos : 0 < G := by
    have hne0 : G ≠ 0 := by
      intro hG0
      have hdvd0 : (b0 p_nz).natAbs = 0 := by
        have h : G ∣ (b0 p_nz).natAbs := Finset.gcd_dvd hp_nz
        rw [hG0, zero_dvd_iff] at h
        exact h
      exact hb0_nz (Int.natAbs_eq_zero.mp hdvd0)
    omega
  have hGdvd : ∀ p ∈ S, (G : ℤ) ∣ b0 p := by
    intro p hp
    exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hp)
  let b : ι → ℤ := fun p => b0 p / (G : ℤ)
  have hb_mul : ∀ p ∈ S, (G : ℤ) * b p = b0 p := fun p hp =>
    Int.mul_ediv_cancel' (hGdvd p hp)
  have hnot_all_q : ∃ p ∈ S, (b p : ZMod q) ≠ 0 := by
    by_contra hall; push Not at hall
    have hq_dvd_b : ∀ p ∈ S, q ∣ (b p).natAbs := by
      intro p hp
      have h0 : (b p : ZMod q) = 0 := hall p hp
      have hz_dvd : (q : ℤ) ∣ b p := (ZMod.intCast_zmod_eq_zero_iff_dvd (b p) q).mp h0
      exact Int.ofNat_dvd_left.mp hz_dvd
    have hqG_dvd : ∀ p ∈ S, q * G ∣ (b0 p).natAbs := by
      intro p hp
      rcases hq_dvd_b p hp with ⟨k, hk⟩
      have habs : (b0 p).natAbs = G * (b p).natAbs := by
        have h1 := congrArg Int.natAbs (hb_mul p hp)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1.symm
      rw [habs, hk]
      exact ⟨k, by ring⟩
    have hqG_le_G : q * G ≤ G := Nat.le_of_dvd hG_pos (Finset.dvd_gcd hqG_dvd)
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith
  refine ⟨b, (L : ℚ) / (G : ℚ), ?_, ?_, hnot_all_q⟩
  · exact div_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') (Nat.cast_ne_zero.mpr hG_pos.ne')
  · intro p hp
    have hG_ne : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
    have hbm : (G : ℚ) * (b p : ℚ) = (L : ℚ) * c p := by
      have h1 : ((G : ℤ) * b p : ℚ) = (b0 p : ℚ) := by exact_mod_cast hb_mul p hp
      simp only [b0, dif_pos hp, hz0 p hp] at h1
      push_cast at h1
      exact h1
    field_simp [hG_ne]
    linarith

/-- **정리 130.1 (`cyclic_ideal_slab_injectivity` — 순환 몫-아이디얼 슬래브 평가 단사성)**:
    $m \ge 2$, 소수 $q$, $v_i \equiv i \pmod m$인 정수 벡터 $v : \mathrm{Fin}\ m \to \mathbb{Z}$,
    $D = (m + 1) q$, $K = D + q$에 대하여, 가중 차수 $< D$인 유리수 다항식 `evalWeightRat m q D c`가
    단일 슬래브 $V = \{(x, y) \in \mathbb{Z} \times \mathbb{N}^m : |y| \le K \land 0 \le m q x + v \cdot y < K\}$
    위에서 모두 $0$이면, `weightSimplex m q D` 위의 모든 계수 `c p`는 항등적으로 $0$이다. -/
theorem cyclic_ideal_slab_injectivity {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (c : ℕ × (Fin m → ℕ) → ℚ)
    (hvan : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ (m + 1) * q + q →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (((m + 1) * q + q : ℕ) : ℤ) →
      evalWeightRat m q ((m + 1) * q) c x y = 0) :
    ∀ p ∈ weightSimplex m q ((m + 1) * q), c p = 0 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  have hm1 : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := hq.pos
  set D : ℕ := (m + 1) * q
  set K : ℕ := D + q
  by_contra hnot_zero; push Not at hnot_zero
  rcases exists_prim_mod_prime_of_rat (weightSimplex m q D) hq c hnot_zero with
    ⟨b, scale, hscale_ne, hb_scale, hb_nz_q⟩
  -- `evalWeightInt m q D b` vanishes on `V` over `ℤ`!
  have hb_van_V : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ K →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (K : ℤ) →
      evalWeightInt m q D b (x, y) = 0 := by
    intro x y hyK hlo hhi
    have hrat0 := hvan x y hyK hlo hhi
    have hq_eq : (evalWeightInt m q D b (x, y) : ℚ) = scale * evalWeightRat m q D c x y := by
      dsimp only [evalWeightInt, evalWeightRat, weightBasisInt]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hb_scale p hp]; ring
    rw [hrat0, mul_zero] at hq_eq
    exact_mod_cast hq_eq
  -- Construct `d_i = |v_i|` and `a_i = (v_i + m*q*d_i).toNat`!
  let d : Fin m → ℕ := fun i => (v i).natAbs
  let a : Fin m → ℕ := fun i => (v i + ((m * q : ℕ) : ℤ) * (d i : ℤ)).toNat
  have had_nonneg : ∀ i : Fin m, 0 ≤ v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) := by
    intro i
    have hmq1 : (1 : ℤ) ≤ ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
    have hd_ge : -v i ≤ (d i : ℤ) := by
      dsimp only [d]
      have := neg_le_abs (v i)
      rwa [Int.abs_eq_natAbs] at this
    have hmul : (1 : ℤ) * (d i : ℤ) ≤ ((m * q : ℕ) : ℤ) * (d i : ℤ) :=
      mul_le_mul_of_nonneg_right hmq1 (Nat.cast_nonneg _)
    linarith
  have had : ∀ i : Fin m, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) :=
    fun i => Int.toNat_of_nonneg (had_nonneg i)
  have ha_mod : ∀ i : Fin m, a i % m = i.val := by
    intro i
    have hcast_mod : ((a i % m : ℕ) : ℤ) = (a i : ℤ) % (m : ℤ) := by
      have hd := Nat.div_add_mod (a i) m
      have hlt : a i % m < m := Nat.mod_lt _ hm1
      have hd_z : (m : ℤ) * ((a i / m : ℕ) : ℤ) + ((a i % m : ℕ) : ℤ) = (a i : ℤ) := by
        exact_mod_cast hd
      have h1 : (a i : ℤ) = ((a i % m : ℕ) : ℤ) + ((a i / m : ℕ) : ℤ) * (m : ℤ) := by linarith
      rw [h1, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)]
    have hz : ((a i % m : ℕ) : ℤ) = (i.val : ℤ) := by
      rw [hcast_mod, had i,
          show v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) = v i + ((q * d i : ℕ) : ℤ) * (m : ℤ) by
            push_cast; ring,
          Int.add_mul_emod_self_right, hv_mod i]
    exact_mod_cast hz
  -- Show `ellFunctional m q v (evalWeightInt m q D b)` vanishes on ALL of `MvPolynomial (Fin (m + 1)) (ZMod q)`!
  set F := evalWeightInt m q D b
  have hF_deg : HasWeightDegLt m q D F := hasWeightDegLt_evalWeightInt hq1 b
  have hell_I1 : ∀ g ∈ (Ideal.span
      ({(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ m - 1} ∪
        Set.range (fun i : Fin m =>
          (MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1))) ^ K,
      ellFunctional m q v F g = 0 :=
    ellFunctional_vanish_I1_pow hm1 v a d had F hF_deg
  have hI_eq := cyclic_ideal_presentations_eq (q := q) hm a ha_mod
  have hell_low : ∀ g ∈ lowDegSubmodule m q K, ellFunctional m q v F g = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, hu_lt, hT_le, rfl⟩
      rw [ellFunctional_monomial, one_mul]
      dsimp only [ellMonVal]
      set j : ℤ := (uExp s : ℤ)
      set y : Fin m → ℕ := tExp s
      set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
      set M : ℤ := ((m * q : ℕ) : ℤ)
      have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm1 hq1
      by_cases hmod0 : (j - vy) % M = 0
      · simp only [hmod0, ite_true]
        set x : ℤ := (j - vy) / M
        have hj_eq : M * x + vy = j := by
          rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩
          dsimp only [x]
          rw [hk, Int.mul_ediv_cancel_left _ hM_pos.ne']
          linarith
        have hlo : 0 ≤ M * x + vy := by rw [hj_eq]; exact Nat.cast_nonneg _
        have hhi : M * x + vy < (K : ℤ) := by rw [hj_eq]; dsimp only [j]; exact_mod_cast hu_lt
        have hF0 : F (x, y) = 0 := hb_van_V x y hT_le hlo hhi
        rw [hF0, Int.cast_zero]
      · simp [hmod0]
    · simp
    · intro x y _ _ ihx ihy; rw [map_add, ihx, ihy, add_zero]
    · intro r x _ ihx; rw [map_smul, ihx, smul_zero]
  have hell_all : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q), ellFunctional m q v F f = 0 := by
    intro f
    have hK1 : 1 ≤ K := by dsimp only [K, D]; omega
    rcases exists_lowDeg_mod_I2_pow (q := q) hm K hK1 f with ⟨g, hg_low, hfg_I2⟩
    rw [← hI_eq] at hfg_I2
    have hsub0 : ellFunctional m q v F (f - g) = 0 := hell_I1 (f - g) hfg_I2
    have hg0 : ellFunctional m q v F g = 0 := hell_low g hg_low
    have hrew : f = (f - g) + g := by ring
    rw [hrew, map_add, hsub0, hg0, add_zero]
  -- Pick `p₀ = (r₀, ν₀)` in `{p ∈ weightSimplex m q D | (b p : ZMod q) ≠ 0}` minimizing `p.1 + ∑ p.2`!
  let S_nz := (weightSimplex m q D).filter (fun p => (b p : ZMod q) ≠ 0)
  have hSnz_ne : S_nz.Nonempty := by
    rcases hb_nz_q with ⟨p, hpS, hp_nz⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp_nz⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    S_nz.exists_min_image (fun p : ℕ × (Fin m → ℕ) => p.1 + ∑ i : Fin m, p.2 i) hSnz_ne
  rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀_ws, hbp₀_nz⟩
  set r₀ : ℕ := p₀.1
  set ν₀ : Fin m → ℕ := p₀.2
  -- Choose `N` large enough that `D ≤ q ^ N` and `0 ≤ m * q * (r₀ + q ^ N) + v · ν₀`!
  set V_abs : ℕ := ∑ i : Fin m, (v i).natAbs * ν₀ i
  set N : ℕ := D + V_abs + 1
  have hqN_gt : N < q ^ N := by
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hq.two_le N)
  have hD_le_qN : D ≤ q ^ N := by omega
  set x₀_nat : ℕ := r₀ + q ^ N
  set vy₀ : ℤ := ∑ i : Fin m, v i * (ν₀ i : ℤ)
  have hvy₀_ge : -(V_abs : ℤ) ≤ vy₀ := by
    dsimp only [V_abs, vy₀]
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.cast_mul]
    have h1 : -(((v i).natAbs : ℤ)) ≤ v i := by
      have h := neg_abs_le (v i)
      rwa [Int.abs_eq_natAbs] at h
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (ν₀ i))
    linarith
  have hj₀_nonneg : 0 ≤ ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀ := by
    have hmq1 : (1 : ℤ) ≤ ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
    have hx_ge : (V_abs : ℤ) ≤ (x₀_nat : ℤ) := by
      have : V_abs ≤ q ^ N := by omega
      dsimp only [x₀_nat]; exact_mod_cast (by omega : V_abs ≤ r₀ + q ^ N)
    have hmul : (V_abs : ℤ) ≤ ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) := by nlinarith
    linarith
  set j₀ : ℕ := (((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀).toNat
  have hj₀_cast : (j₀ : ℤ) = ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀ :=
    Int.toNat_of_nonneg hj₀_nonneg
  have hfs_sum : ∀ (f : Fin m → Fin (m + 1) →₀ ℕ) (a : Fin (m + 1)),
      (∑ i : Fin m, f i) a = ∑ i : Fin m, f i a := by
    intro f a
    have hrec : ∀ s : Finset (Fin m), (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
    exact hrec Finset.univ
  -- Construct monomial `s₀` with `uExp s₀ = j₀` and `tExp s₀ = ν₀`!
  let s₀ : Fin (m + 1) →₀ ℕ :=
    Finsupp.single 0 j₀ + ∑ i : Fin m, Finsupp.single (Fin.succ i) (ν₀ i)
  have hu_s0 : uExp s₀ = j₀ := by
    dsimp only [uExp, s₀]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hfs_sum]
    have h0 : ∑ i : Fin m, (Finsupp.single (Fin.succ i) (ν₀ i)) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    omega
  have ht_s0 : tExp s₀ = ν₀ := by
    ext i
    dsimp only [tExp, s₀]
    have h0 : (Finsupp.single (0 : Fin (m + 1)) j₀) i.succ = 0 := by simp
    rw [Finsupp.add_apply, h0, zero_add, hfs_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_inj.mp h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Evaluate `ellFunctional` at `monomial s₀ 1`: it equals `0` AND `(b p₀ : ZMod q) ≠ 0`!
  have hval0 := hell_all (MvPolynomial.monomial s₀ 1)
  rw [ellFunctional_monomial, one_mul] at hval0
  dsimp only [ellMonVal] at hval0
  rw [hu_s0, ht_s0] at hval0
  change (if ((j₀ : ℤ) - vy₀) % ((m * q : ℕ) : ℤ) = 0 then
      (F (((j₀ : ℤ) - vy₀) / ((m * q : ℕ) : ℤ), ν₀) : ZMod q) else 0) = 0 at hval0
  have hsub_j0 : ((j₀ : ℤ) - vy₀) = (x₀_nat : ℤ) * ((m * q : ℕ) : ℤ) := by
    rw [hj₀_cast]; ring
  have hM_pos : (0 : ℤ) < ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
  rw [hsub_j0, Int.mul_emod_left, if_pos rfl, Int.mul_ediv_cancel _ hM_pos.ne'] at hval0
  -- Now reduce `(F (x₀_nat, ν₀) : ZMod q)` via Lucas periodicity `choose_add_prime_pow_zmod`!
  have hF_mod : (F ((x₀_nat : ℤ), ν₀) : ZMod q) = (b p₀ : ZMod q) := by
    dsimp only [F, evalWeightInt, weightBasisInt]
    push_cast
    rw [Finset.sum_eq_single p₀]
    · dsimp only [x₀_nat]
      rw [intChoose_natCast, Int.cast_natCast]
      have hr0_lt : p₀.1 < q ^ N := by
        have hw := (mem_weightSimplex hq1).mp hp₀_ws
        have : p₀.1 ≤ q * p₀.1 := Nat.le_mul_of_pos_left p₀.1 hq1
        omega
      change (b p₀ : ZMod q) * ((((r₀ + q ^ N).choose p₀.1 : ℕ) : ZMod q) *
          (∏ i : Fin m, (((ν₀ i).choose (p₀.2 i) : ℕ) : ZMod q))) = _
      have hp0_r : p₀.1 = r₀ := rfl
      have hp0_ν : p₀.2 = ν₀ := rfl
      rw [hp0_r, hp0_ν, choose_add_prime_pow_zmod r₀ N r₀ hr0_lt, Nat.choose_self]
      have hprod1 : (∏ i : Fin m, (((ν₀ i).choose (ν₀ i) : ℕ) : ZMod q)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp
      rw [hprod1]; simp
    · intro p hp hne
      dsimp only [x₀_nat]
      rw [intChoose_natCast, Int.cast_natCast]
      have hr_lt : p.1 < q ^ N := by
        have hw := (mem_weightSimplex hq1).mp hp
        have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq1
        omega
      rw [choose_add_prime_pow_zmod r₀ N p.1 hr_lt]
      by_cases hle_r : p.1 ≤ r₀
      · by_cases hle_ν : ∀ i : Fin m, p.2 i ≤ ν₀ i
        · have hlt_deg : p.1 + ∑ i : Fin m, p.2 i < r₀ + ∑ i : Fin m, ν₀ i := by
            by_cases heq_r : p.1 = r₀
            · have hex_i : ∃ i : Fin m, p.2 i < ν₀ i := by
                by_contra hall_eq; push Not at hall_eq
                have h2_eq : p.2 = ν₀ := funext fun i => le_antisymm (hle_ν i) (hall_eq i)
                exact hne (Prod.ext heq_r h2_eq)
              rcases hex_i with ⟨i₀, hi₀⟩
              have hlt_sum := Finset.sum_lt_sum (fun i _ => hle_ν i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
              omega
            · have hle_sum : ∑ i : Fin m, p.2 i ≤ ∑ i : Fin m, ν₀ i :=
                Finset.sum_le_sum fun i _ => hle_ν i
              omega
          have hbp0 : (b p : ZMod q) = 0 := by
            by_contra hbnz
            have hmem_Snz : p ∈ S_nz := Finset.mem_filter.mpr ⟨hp, hbnz⟩
            have hmin := hp₀_min p hmem_Snz
            omega
          simp [hbp0]
        · push Not at hle_ν
          rcases hle_ν with ⟨i₀, hi₀⟩
          have h0 : (∏ i : Fin m, (((ν₀ i).choose (p.2 i) : ℕ) : ZMod q)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero])
          simp [h0]
      · push Not at hle_r
        simp [Nat.choose_eq_zero_of_lt hle_r]
    · intro h; exact absurd hp₀_ws h
  rw [hF_mod] at hval0
  exact hbp₀_nz hval0


end Mahler1933RadicalAux
