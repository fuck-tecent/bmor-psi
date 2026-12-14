import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagMoment

/- TwoBricksCells -/
section

/-! Coarse cells of ordered primes with an adjustable product threshold. -/

noncomputable section
namespace Lin2.Tag.Row
open Finset

def cell (R : Row) {r : ℕ} (N : ℕ) (x : Fin r → ℕ) (u : ℝ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => range (⌊u * N⌋₊ + 1)).filter
    (fun p => (∀ i, (p i).Prime ∧ R.inBin N (x i) (p i)) ∧ (∏ i, (p i : ℝ)) ≤ u * N)

theorem mem_cell {R : Row} {r N : ℕ} {x p : Fin r → ℕ} {u : ℝ} :
    p ∈ R.cell N x u ↔
      (∀ i, (p i).Prime ∧ R.inBin N (x i) (p i)) ∧ (∏ i, (p i : ℝ)) ≤ u * N := by
  classical
  unfold cell
  rw [mem_filter]
  refine and_iff_right_of_imp fun h => Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
  refine le_trans ?_ h.2
  exact_mod_cast single_le_prod (f := p) (fun j _ => (h.1 j).1.one_le) (mem_univ i)

end Lin2.Tag.Row
end

namespace Lin2.Bricks

theorem cell_closed {R : Tag.Row} {r N : ℕ} {x : Fin r → ℕ} {u : ℝ} (p : Fin r → ℕ)
    (h : (∏ i, (p i : ℝ)) ≤ u*N)
    (hmem : ∀ i, (p i).Prime ∧
      ∃ q ∈ R.cell N x 1, ∃ q' ∈ R.cell N x 1, q i ≤ p i ∧ p i ≤ q' i) :
    p ∈ R.cell N x u := by
  refine Tag.Row.mem_cell.mpr ⟨fun i => ?_,h⟩
  obtain ⟨hp,q,hq,q',hq',hl,hh⟩ := hmem i
  have hleft := ((Tag.Row.mem_cell.mp hq).1 i).2
  have hright := ((Tag.Row.mem_cell.mp hq').1 i).2
  exact ⟨hp,hleft.1.trans (Nat.pow_le_pow_left hl _),
    (Nat.pow_le_pow_left hh _).trans_lt hright.2⟩

end Lin2.Bricks

end

/- TwoTagOrderDefs -/
section

namespace Lin2.Tag.Row
open Finset
open scoped Classical
noncomputable section
variable (R : Row)

def orderSet (N : ℕ) (U : ℕ → Prop) : Finset ℕ :=
  (Icc 2 N).filter fun n => Squarefree n ∧
    (∀ p ∈ n.primeFactors, (N : ℝ)^R.alpha ≤ p) ∧ U n

def orderPrimes (N : ℕ) (U : ℕ → Prop) : Finset ℕ :=
  (Icc 2 N).filter fun n : ℕ => n.Prime ∧ (N : ℝ)^R.alpha ≤ n ∧ U n

def orderCell {h : ℕ} (N : ℕ) (U : ℕ → Prop) (x : Fin h → Fin R.width) :
    Finset (Fin h → ℕ) :=
  (R.cell N (fun i => (x i).val) 1).filter fun p => U (∏ i, p i)

def orderWeight {h : ℕ} (x : Fin h → Fin R.width) : ℝ :=
  ((R.Y (fun i => (x i).val) : ℝ) / (2 * D)) ^ 2 / (h.factorial : ℝ)

end
end Lin2.Tag.Row

end

/- TwoTagCube -/
section

/-! Exact inclusion-exclusion counts for coordinate sums in a discrete cube
`Fin (h - 1) → Fin Q`, using ascending factorials for kernel evaluation at `Q = 2^40`. -/

namespace Lin2.Tag

open Finset

/-- Binomial coefficient `(n + k).choose k` computed via `k`-term ascending factorial. -/
def ascChoose (n k : ℕ) : ℕ :=
  (n + 1).ascFactorial k / k.factorial

theorem ascChoose_eq_choose (n k : ℕ) : ascChoose n k = (n + k).choose k :=
  (Nat.choose_eq_asc_factorial_div_factorial n k).symm

private theorem ascChoose_sub_eq_choose {d j : ℕ} (hj : j ≤ d) :
    ascChoose (d - j) j = d.choose j := by
  rw [ascChoose_eq_choose, Nat.sub_add_cancel hj]

/-- Simplex count `B_d(x) = choose(x + d, d)` for `x ≥ 0`, and `0` for `x < 0`. -/
def simplexCount (d : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then ((x.toNat + d).choose d : ℤ) else 0

private theorem simplexCount_zero (x : ℤ) :
    simplexCount 0 x = if 0 ≤ x then 1 else 0 := by
  unfold simplexCount
  split_ifs <;> simp

private theorem simplexCount_of_neg (d : ℕ) {x : ℤ} (hx : x < 0) :
    simplexCount d x = 0 := by
  unfold simplexCount
  rw [ite_eq_right (not_le.mpr hx)]

private theorem simplexCount_sub_prev (d : ℕ) (x : ℤ) :
    simplexCount (d + 1) x - simplexCount (d + 1) (x - 1) = simplexCount d x := by
  unfold simplexCount
  by_cases hx : 0 ≤ x
  · by_cases hx1 : 0 ≤ x - 1
    · rw [ite_eq_left hx, ite_eq_left hx1, ite_eq_left hx]
      set k : ℕ := (x - 1).toNat
      have hk1 : (x - 1) = (k : ℤ) := (Int.toNat_of_nonneg hx1).symm
      have hx_eq : x = ((k + 1 : ℕ) : ℤ) := by omega
      have hto : x.toNat = k + 1 := by
        rw [hx_eq]
        exact Int.toNat_natCast (k + 1)
      rw [hto]
      have hpas : (k + 1 + (d + 1)).choose (d + 1) =
          (k + (d + 1)).choose d + (k + (d + 1)).choose (d + 1) := by
        have h1 : k + 1 + (d + 1) = (k + (d + 1)) + 1 := by omega
        rw [h1, Nat.choose_succ_succ]
      have h2 : k + (d + 1) = k + 1 + d := by omega
      rw [hpas, h2]
      push_cast
      ring
    · have hx0 : x = 0 := by omega
      subst hx0
      simp
  · have hx1 : ¬ 0 ≤ x - 1 := by omega
    rw [ite_eq_right hx, ite_eq_right hx1, ite_eq_right hx, sub_self]

private theorem sum_simplexCount_range (q d : ℕ) (x : ℤ) :
    ∑ r ∈ range q, simplexCount d (x - r) =
      simplexCount (d + 1) x - simplexCount (d + 1) (x - q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, ← simplexCount_sub_prev d (x - q)]
    have hq : x - (q : ℤ) - 1 = x - ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hq]
    ring

/-- Inclusion-exclusion cumulative count for `Fin d → Fin q` with coordinate sum `≤ x`. -/
def cdf (q d : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount d (x - j * q)

theorem cdf_of_neg (q d : ℕ) {x : ℤ} (hx : x < 0) : cdf q d x = 0 := by
  unfold cdf
  refine sum_eq_zero fun j _ => ?_
  have hlt : x - (j : ℤ) * q < 0 := by
    have hnn : (0 : ℤ) ≤ (j : ℤ) * q := by positivity
    omega
  rw [simplexCount_of_neg d hlt, mul_zero]

private theorem sum_cdf_range (q d : ℕ) (x : ℤ) :
    ∑ r ∈ range q, cdf q d (x - r) = cdf q (d + 1) x := by
  unfold cdf
  rw [sum_comm]
  have hinner : ∀ j ∈ range (d + 1),
      ∑ r ∈ range q, (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount d (x - r - j * q) =
        (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount (d + 1) (x - j * q) +
        (-1 : ℤ) ^ (j + 1) * (d.choose j : ℤ) * simplexCount (d + 1) (x - ((j + 1 : ℕ) : ℤ) * q) := by
    intro j _
    rw [← mul_sum]
    have hshift :
        ∑ r ∈ range q, simplexCount d (x - r - j * q) =
          ∑ r ∈ range q, simplexCount d ((x - j * q) - r) := by
      refine sum_congr rfl fun r _ => ?_
      ring_nf
    rw [hshift, sum_simplexCount_range]
    have hsub : x - (j : ℤ) * q - q = x - ((j + 1 : ℕ) : ℤ) * q := by push_cast; ring
    rw [hsub, pow_succ]
    ring
  rw [sum_congr rfl hinner, sum_add_distrib]
  let f : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * simplexCount (d + 1) (x - (k : ℤ) * q)
  have h1 :
      ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount (d + 1) (x - j * q) =
        ∑ j ∈ range (d + 1), (d.choose (j + 1) : ℤ) * f (j + 1) + f 0 := by
    have hext :
        ∑ j ∈ range (d + 1), (d.choose j : ℤ) * f j =
          ∑ j ∈ range (d + 2), (d.choose j : ℤ) * f j := by
      symm
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
      simp
    have hre :
        ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount (d + 1) (x - j * q) =
          ∑ j ∈ range (d + 1), (d.choose j : ℤ) * f j := by
      refine sum_congr rfl fun j _ => ?_
      dsimp [f]
      ring
    rw [hre, hext, sum_range_succ']
    simp
  have h2 :
      ∑ j ∈ range (d + 1),
          (-1 : ℤ) ^ (j + 1) * (d.choose j : ℤ) * simplexCount (d + 1) (x - ((j + 1 : ℕ) : ℤ) * q) =
        ∑ j ∈ range (d + 1), (d.choose j : ℤ) * f (j + 1) := by
    refine sum_congr rfl fun j _ => ?_
    dsimp [f]
    ring
  rw [h1, h2, add_right_comm, ← sum_add_distrib]
  have hcomb :
      ∑ j ∈ range (d + 1), ((d.choose (j + 1) : ℤ) * f (j + 1) + (d.choose j : ℤ) * f (j + 1)) =
        ∑ j ∈ range (d + 1), ((d + 1).choose (j + 1) : ℤ) * f (j + 1) := by
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul, add_comm (d.choose (j + 1) : ℤ), ← Nat.cast_add, ← Nat.choose_succ_succ]
  rw [hcomb]
  have hrhs :
      ∑ j ∈ range (d + 2), (-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * simplexCount (d + 1) (x - j * q) =
        ∑ j ∈ range (d + 2), ((d + 1).choose j : ℤ) * f j := by
    refine sum_congr rfl fun j _ => ?_
    dsimp [f]
    ring
  rw [hrhs]
  symm
  rw [sum_range_succ']
  simp

theorem cdf_eq (q d : ℕ) (x : ℤ) :
    cdf q d x =
      ((univ.filter fun b : Fin d → Fin q => (∑ i, ((b i).val : ℤ)) ≤ x).card : ℤ) := by
  induction d generalizing x with
  | zero =>
    unfold cdf
    simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero, simplexCount_zero]
    have hsum : ∀ b : Fin 0 → Fin q, (∑ i : Fin 0, ((b i).val : ℤ)) = 0 := fun _ => by simp
    simp_rw [hsum]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, filter_true_of_mem (fun _ _ => hx), card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, pow_zero, Nat.cast_one]
    · rw [ite_eq_right hx, filter_false_of_mem (fun _ _ => hx), card_empty, Nat.cast_zero]
  | succ d ih =>
    rw [← sum_cdf_range, ← Fin.sum_univ_eq_sum_range (fun r => cdf q d (x - (r : ℤ)))]
    simp_rw [ih]
    rw [← Nat.cast_sum]
    congr 1
    rw [← card_sigma]
    symm
    refine card_bij (fun b _ => ⟨b 0, Fin.tail b⟩) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb
      rw [mem_sigma]
      refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hs := hb.2
      rw [Fin.sum_univ_succ] at hs
      change (∑ i : Fin d, ((Fin.tail b i).val : ℤ)) ≤ x - ((b 0).val : ℤ)
      have htail : (∑ i : Fin d, ((Fin.tail b i).val : ℤ)) = ∑ i : Fin d, ((b i.succ).val : ℤ) := rfl
      omega
    · intro b₁ _ b₂ _ h
      have h0 : b₁ 0 = b₂ 0 := congrArg Sigma.fst h
      have ht : Fin.tail b₁ = Fin.tail b₂ := by
        simpa using congrArg Sigma.snd h
      rw [← Fin.cons_self_tail b₁, ← Fin.cons_self_tail b₂, h0, ht]
    · intro p hp
      rw [mem_sigma] at hp
      obtain ⟨_, htail⟩ := hp
      rw [mem_filter] at htail
      refine ⟨Fin.cons p.1 p.2, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have := htail.2
        omega
      · simp [Fin.cons_zero, Fin.tail_cons]

/-- Positive (even-index) sum in `cdf q d n`. -/
def cdfPos (q d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if j % 2 = 0 ∧ j * q ≤ n then
      cdfPos q d n j + ascChoose (d - j) j * ascChoose (n - j * q) d
    else
      cdfPos q d n j

/-- Negative (odd-index) sum in `cdf q d n`. -/
def cdfNeg (q d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if j % 2 = 1 ∧ j * q ≤ n then
      cdfNeg q d n j + ascChoose (d - j) j * ascChoose (n - j * q) d
    else
      cdfNeg q d n j

/-- Fast `ℕ`-valued cumulative count for nonnegative threshold `n`. -/
def cdfNat (q d n : ℕ) : ℕ :=
  cdfPos q d n (d + 1) - cdfNeg q d n (d + 1)

private theorem cdfPos_sub_cdfNeg (q d n : ℕ) :
    ∀ k ≤ d + 1,
      (cdfPos q d n k : ℤ) - (cdfNeg q d n k : ℤ) =
        ∑ j ∈ range k, (-1 : ℤ) ^ j * (d.choose j : ℤ) * simplexCount d ((n : ℤ) - j * q)
  | 0, _ => by simp [cdfPos, cdfNeg]
  | k + 1, hk => by
    have hk' : k ≤ d := Nat.le_of_succ_le_succ hk
    rw [sum_range_succ, ← cdfPos_sub_cdfNeg q d n k (Nat.le_of_succ_le hk)]
    by_cases hkn : k * q ≤ n
    · have hnn : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) * q := by
        have : ((k * q : ℕ) : ℤ) ≤ (n : ℤ) := Nat.cast_le.mpr hkn
        push_cast at this
        omega
      have hto : ((n : ℤ) - (k : ℤ) * q).toNat = n - k * q := by
        have hsub : (n : ℤ) - (k : ℤ) * q = ((n - k * q : ℕ) : ℤ) := by
          rw [Nat.cast_sub hkn, Nat.cast_mul]
        rw [hsub, Int.toNat_natCast]
      have hsimp : simplexCount d ((n : ℤ) - (k : ℤ) * q) = (ascChoose (n - k * q) d : ℤ) := by
        rw [simplexCount, ite_eq_left hnn, hto, ascChoose_eq_choose]
      have hch : (d.choose k : ℤ) = (ascChoose (d - k) k : ℤ) := by
        rw [ascChoose_sub_eq_choose hk']
      rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
      · have hev : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hpar)
        simp only [cdfPos, cdfNeg, hpar, hkn, and_self, zero_ne_one, false_and, ↓reduceIte,
          Nat.cast_add, Nat.cast_mul, hsimp, hch, hev, one_mul]
        ring
      · have hodd : (-1 : ℤ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hpar)
        simp only [cdfPos, cdfNeg, hpar, hkn, and_self, one_ne_zero, false_and, ↓reduceIte,
          Nat.cast_add, Nat.cast_mul, hsimp, hch, hodd, neg_one_mul]
        ring
    · have hneg : (n : ℤ) - (k : ℤ) * q < 0 := by
        have : (n : ℤ) < ((k * q : ℕ) : ℤ) := Nat.cast_lt.mpr (Nat.lt_of_not_ge hkn)
        push_cast at this
        omega
      simp only [cdfPos, cdfNeg, hkn, and_false, ↓reduceIte, simplexCount_of_neg d hneg,
        mul_zero, add_zero]

theorem cdfNat_eq_cdf (q d n : ℕ) : (cdfNat q d n : ℤ) = cdf q d (n : ℤ) := by
  have hdiff : (cdfPos q d n (d + 1) : ℤ) - (cdfNeg q d n (d + 1) : ℤ) = cdf q d (n : ℤ) :=
    cdfPos_sub_cdfNeg q d n (d + 1) le_rfl
  have hnn : (0 : ℤ) ≤ cdf q d (n : ℤ) := by
    rw [cdf_eq]
    exact Nat.cast_nonneg _
  have hle : cdfNeg q d n (d + 1) ≤ cdfPos q d n (d + 1) := by
    have : (cdfNeg q d n (d + 1) : ℤ) ≤ (cdfPos q d n (d + 1) : ℤ) := by omega
    exact Nat.cast_le.mp this
  rw [cdfNat, Nat.cast_sub hle, hdiff]

/-- Exact count of `b : Fin (h - 1) → Fin Q` with `((m : ℤ) - 1) * Q - h ≤ ∑ b_i ≤ m * Q + 1`. -/
def boxCount (h m : ℕ) : ℕ :=
  let d := h - 1
  let upper := cdfNat Q d (m * Q + 1)
  if Q + h + 1 ≤ m * Q then
    upper - cdfNat Q d (m * Q - (Q + h + 1))
  else
    upper

private theorem card_filter_Icc_eq_cdf_sub (q d : ℕ) {lo hi : ℤ} (h : lo - 1 ≤ hi) :
    ((univ.filter fun b : Fin d → Fin q =>
        lo ≤ (∑ i, ((b i).val : ℤ)) ∧ (∑ i, ((b i).val : ℤ)) ≤ hi).card : ℤ) =
      cdf q d hi - cdf q d (lo - 1) := by
  rw [cdf_eq, cdf_eq]
  set Shi := univ.filter fun b : Fin d → Fin q => (∑ i, ((b i).val : ℤ)) ≤ hi
  set Slo := univ.filter fun b : Fin d → Fin q => (∑ i, ((b i).val : ℤ)) ≤ lo - 1
  have hsub : Slo ⊆ Shi := by
    intro b hb
    rw [mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.trans h⟩
  have hdiff : (univ.filter fun b : Fin d → Fin q =>
      lo ≤ (∑ i, ((b i).val : ℤ)) ∧ (∑ i, ((b i).val : ℤ)) ≤ hi) = Shi \ Slo := by
    ext b
    simp only [Shi, Slo, mem_filter, mem_sdiff, mem_univ, true_and]
    omega
  rw [hdiff, card_sdiff, inter_eq_left.mpr hsub, Nat.cast_sub (card_le_card hsub)]

theorem boxCount_eq {h : ℕ} (hh : 2 ≤ h) (m : ℕ) :
    boxCount h m =
      (univ.filter fun b : Fin (h-1) → Fin Q =>
        ((m : ℤ) - 1) * Q - h ≤ (∑ i, ((b i).val : ℤ)) ∧
        (∑ i, ((b i).val : ℤ)) ≤ (m : ℤ) * Q + 1).card := by
  have _ : 2 ≤ h := hh
  apply Nat.cast_injective (R := ℤ)
  have hQ : (0 : ℤ) ≤ Q := Nat.cast_nonneg Q
  have hh0 : (0 : ℤ) ≤ h := Nat.cast_nonneg h
  have hord : ((m : ℤ) - 1) * Q - h - 1 ≤ (m : ℤ) * Q + 1 := by linarith
  rw [card_filter_Icc_eq_cdf_sub Q (h - 1) hord]
  have hup_cast : ((m * Q + 1 : ℕ) : ℤ) = (m : ℤ) * Q + 1 := by push_cast; ring
  have hup : (cdfNat Q (h - 1) (m * Q + 1) : ℤ) = cdf Q (h - 1) ((m : ℤ) * Q + 1) := by
    rw [cdfNat_eq_cdf, hup_cast]
  unfold boxCount
  dsimp only
  split_ifs with hlo
  · have hlo_cast : ((m * Q - (Q + h + 1) : ℕ) : ℤ) = ((m : ℤ) - 1) * Q - h - 1 := by
      rw [Nat.cast_sub hlo]
      push_cast
      ring
    have hlow : (cdfNat Q (h - 1) (m * Q - (Q + h + 1)) : ℤ) =
        cdf Q (h - 1) (((m : ℤ) - 1) * Q - h - 1) := by
      rw [cdfNat_eq_cdf, hlo_cast]
    have hle_z : cdf Q (h - 1) (((m : ℤ) - 1) * Q - h - 1) ≤ cdf Q (h - 1) ((m : ℤ) * Q + 1) := by
      rw [cdf_eq, cdf_eq]
      exact Nat.cast_le.mpr (card_le_card fun b hb => by
        rw [mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.trans hord⟩)
    have hle_n : cdfNat Q (h - 1) (m * Q - (Q + h + 1)) ≤ cdfNat Q (h - 1) (m * Q + 1) := by
      apply Nat.cast_le (α := ℤ).mp
      rw [hlow, hup]
      exact hle_z
    rw [Nat.cast_sub hle_n, hup, hlow]
  · have hneg : ((m : ℤ) - 1) * Q - h - 1 < 0 := by
      have : (m : ℤ) * Q < (Q : ℤ) + h + 1 := by
        exact_mod_cast Nat.lt_of_not_ge hlo
      linarith
    rw [cdf_of_neg Q (h - 1) hneg, sub_zero, hup]

end Lin2.Tag

end

/- TwoTagVolume -/
section

/-! Upper cost of a single row, with the atom and the composite cells. -/
namespace Lin2.Tag.Row

open Finset
noncomputable section
variable (R : Row)

def costWeight {h : ℕ} (x : Fin h → Fin R.width) : ℝ :=
  if R.K < h*R.A + (∑ i, (x i).val) ∨ h*R.A + (∑ i, (x i).val) + h < R.K then 0
  else (R.K : ℝ) * (boxCount h (R.K - (h*R.A + (∑ i, (x i).val))) : ℝ) / Q^(h-1) *
    ((∏ i, (R.w (x i).val : ℝ)) / B^h)

def cost : ℝ :=
  (1 - (R.g0 : ℝ) / D)^2 +
    ∑ h ∈ Icc 2 R.H, ∑ x : Fin h → Fin R.width, R.orderWeight x * R.costWeight x

theorem costWeight_nonneg {h : ℕ} (x : Fin h → Fin R.width) :
    0 ≤ R.costWeight x := by
  unfold costWeight
  split <;> positivity

theorem cost_nonneg : 0 ≤ R.cost := by
  unfold cost
  refine add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun x _ => ?_)
  exact mul_nonneg (by unfold orderWeight; positivity) (R.costWeight_nonneg x)

end
end Lin2.Tag.Row

end

/- TwoTagCost -/
section

/-! Reorganizing the finite cell upper costs by the sum of the bin indices. -/
namespace Lin2.Tag.Row

open Finset

variable {R : Row}

def denom (h : ℕ) : ℕ := B^h * (2*D)^2 * Q^(h-1) * h.factorial

def numerator (R : Row) (h m : ℕ) : ℕ :=
  R.K * R.digit h (R.K-h*R.A-m) * boxCount h m

private theorem slot_eq {h : ℕ} (x : Fin h → Fin R.width) (hK : h*R.A ≤ R.K) :
    R.orderWeight x * R.costWeight x =
      ∑ m ∈ range (min h (R.K-h*R.A) + 1),
        ((R.K * (if (∑ j, (x j).val) = R.K-h*R.A-m then
          (∏ j, R.w (x j).val) * (R.Y (fun j => (x j).val)).natAbs ^ 2
            else 0) * boxCount h m : ℕ) : ℝ) / denom h := by
  let t := ∑ j, (x j).val
  unfold costWeight
  split
  · rename_i he
    rw [mul_zero]
    symm
    apply sum_eq_zero
    intro m hm
    have hm' := mem_range.mp hm
    have hn : t ≠ R.K - h * R.A - m := by omega
    rw [ite_eq_right hn]
    simp
  · rename_i he
    rw [sum_eq_single (R.K-(h*R.A+t))]
    · rw [ite_eq_left (show t = R.K - h * R.A - (R.K - (h * R.A + t)) by omega)]
      unfold orderWeight denom
      have hsq (y : ℤ) : ((y.natAbs : ℝ)^2) = (y : ℝ)^2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      push_cast
      rw [hsq]
      ring
    · intro m hm hne
      have hm' := mem_range.mp hm
      have hn : t ≠ R.K - h * R.A - m := by omega
      rw [ite_eq_right hn]
      simp
    · intro hm
      have := mem_range.not.mp hm
      omega

theorem cost_eq (hR : R.Valid) (hw : (∑ i : Fin R.width, R.w i.val) ≤ 4 * B) :
    R.cost =
      (((D-R.g0)^2 : ℕ) : ℝ) / (D^2 : ℕ) +
      ∑ h ∈ Icc 2 R.H, ∑ m ∈ range (min h (R.K-h*R.A) + 1),
        (R.numerator h m : ℝ) / denom h := by
  unfold cost
  congr 1
  · rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (show R.g0 ≤ D from min_le_left _ _)]
    rw [← div_pow, sub_div, div_self (by norm_num [D] : (D : ℝ) ≠ 0)]
  apply sum_congr rfl
  intro h hh
  have hl := (mem_Icc.mp hh).2
  have hK : h * R.A ≤ R.K := (Nat.le_div_iff_mul_le hR.1 |>.mp hl).trans (Nat.sub_le _ _)
  simp_rw [fun x : Fin h → Fin R.width => slot_eq x hK]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [numerator, digit_eq_of_moment R h _ (hl.trans (H_le hR)) hw (R.moment_packed h)]
  rw [← sum_div, ← Nat.cast_sum, ← sum_mul, ← mul_sum]

end Lin2.Tag.Row

end
