import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace SphMS
open scoped BigOperators

namespace ChenCore

noncomputable def θ : ℝ := 2333 / 5000
noncomputable def σBV : ℝ := 14999 / 30000
noncomputable def t0 : ℝ := 63 / 1000
noncomputable def t1 : ℝ := 81 / 1000

def cutsNat : List ℕ := [63, 81, 117, 153, 189, 225, 261, 297, 333, 1000]
def cutRat (i : ℕ) : ℚ := (cutsNat.getD i 1000 : ℚ) / 1000
noncomputable def cutR (i : ℕ) : ℝ := (cutRat i : ℝ)

/-- Exact 35-row weight table `(markBins, threshIdx, weightMilli)`. -/
def weightTable : List (List ℕ × ℕ × ℤ) := [
  ([], 0, 726), ([], 1, 274),
  ([0], 0, -508), ([1], 0, -709), ([2], 0, -597), ([3], 0, -526), ([4], 0, -474),
  ([5], 0, -403), ([6], 0, -291), ([7], 0, -218),
  ([0, 0], 0, 290), ([0, 1], 0, 491), ([0, 2], 0, 379), ([0, 3], 0, 308),
  ([0, 4], 0, 256), ([0, 5], 0, 185), ([0, 6], 0, 17),
  ([1, 1], 0, 418), ([1, 2], 0, 306), ([1, 3], 0, 235), ([1, 4], 0, 183),
  ([1, 5], 0, 86), ([2, 2], 0, 194), ([2, 3], 0, 123),
  ([0, 0, 0], 0, -109), ([0, 0, 1], 0, -312), ([0, 0, 2], 0, -210),
  ([0, 0, 3], 0, -121), ([0, 0, 4], 0, -38), ([0, 1, 1], 0, -240),
  ([0, 1, 2], 0, -143), ([0, 1, 3], 0, -83), ([0, 2, 2], 0, -49),
  ([1, 1, 1], 0, -201), ([1, 1, 2], 0, -82)
]

/-- Exact frozen `good` count. -/
noncomputable def goodCount (N d a : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 (N - 2)).filter (fun p : ℕ =>
    p.Prime ∧ Nat.mod p d = a ∧
      ((N - p).Prime ∨ ∃ q r : ℕ,
        q.Prime ∧ r.Prime ∧ q < r ∧ N - p = q * r))).card

/-- Candidate set of primes `p` in `[2, N - 2]` with `p ≡ a (mod d)` and `¬ p ∣ N`. -/
noncomputable def candPrimes (N d a : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N - 2)).filter (fun p : ℕ => p.Prime ∧ Nat.mod p d = a ∧ ¬ p ∣ N)

noncomputable def shiftedCand (N d a : ℕ) : Finset ℕ :=
  (candPrimes N d a).image (fun p => N - p)

/-- Logarithmic integral `Li₂(x) = 0` for `x ≤ 2`, else `∫₂ˣ du / log u`. -/
noncomputable def li2 (x : ℝ) : ℝ :=
  if x ≤ 2 then 0 else ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹

/-- Singular series constant `S_{N,d} = C₂ * ∏_{p ∣ Nd, p > 2} (p-1)/(p-2)`. -/
noncomputable def twinConst : ℝ :=
  ∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1

noncomputable def singularFactor (N d : ℕ) : ℝ :=
  twinConst * ∏ p ∈ (N * d).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

noncomputable def mainScale (N d : ℕ) : ℝ :=
  singularFactor N d * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2)

/-- Sifting primes `2 < p < z` with `¬ p ∣ N * d`. -/
noncomputable def siftPrimes (N d : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N * d)

/-- Sieve density `g(p) = 1 / (p - 1)` for `p > 2`, else `0`. -/
noncomputable def chenG (p : ℕ) : ℝ :=
  if 2 < p then 1 / ((p : ℝ) - 1) else 0

/-- Occupancy bin index of a prime `p` across the 9 bins `[N^{t_i}, N^{t_{i+1}})`. -/
noncomputable def binOf (N p : ℕ) : ℕ :=
  (List.range 9).find? (fun i =>
    (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1)) |>.getD 9

noncomputable def occVec (N m : ℕ) : List ℕ :=
  (m.primeFactors.toList.map (binOf N)).mergeSort (· ≤ ·)

/-- Combinatorial weight `W(v)` in exact rationals (matches coarse certificate `cost v / 1000`). -/
def binomChoose (n k : ℕ) : ℕ := Nat.choose n k

def markWaysList (v ids : List ℕ) : ℕ :=
  (List.range 9).foldl (fun acc i => acc * Nat.choose (v.count i) (ids.count i)) 1

def occFact (v : List ℕ) : ℕ :=
  (List.range 9).foldl (fun acc i => acc * Nat.factorial (v.count i)) 1

def weightMilli (v : List ℕ) : ℤ :=
  weightTable.foldl (fun acc row =>
    let ids := row.1; let q := row.2.1; let w := row.2.2
    acc + if ids == [] && q == 1 && v.contains 0 then 0 else w * (markWaysList v ids : ℤ)) 0

noncomputable def weightW (v : List ℕ) : ℝ := (weightMilli v : ℝ) / 1000

/-- Maximal-endpoint prime progression error `E_π(x; q)` (coprime classes, `q = 1` uses `0`). -/
noncomputable def primeAPCount (x : ℝ) (q c : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.floor x)).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card

private lemma coprime_mod_one_mem_filter {q : ℕ} (hq : q ≠ 0) :
    Nat.mod 1 q ∈ (Finset.range q).filter (fun c => Nat.Coprime c q) := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt 1 hpos, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | h1
  · simp
  · change (1 % q).Coprime q
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.coprime_one_left q

noncomputable def primeAPError (x : ℝ) (q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    ((Finset.range q).filter (fun c => Nat.Coprime c q)).sup'
      ⟨Nat.mod 1 q, coprime_mod_one_mem_filter hq⟩
      (fun c => |(primeAPCount x q c : ℝ) - li2 x / (q.totient : ℝ)|)

noncomputable def maxPrimeAPError (X : ℝ) (q : ℕ) : ℝ :=
  sSup (Set.image (fun x => primeAPError x q) (Set.Icc 0 X))

/-- Rough candidates `m ∈ shiftedCand N d a` with all prime factors `≥ N^{t0}`. -/
noncomputable def roughCand (N d a : ℕ) : Finset ℕ :=
  (shiftedCand N d a).filter (fun m => ∀ p ∈ m.primeFactors, (N : ℝ) ^ t0 ≤ (p : ℝ))

noncomputable def roughSqfreeGe3Cand (N d a : ℕ) : Finset ℕ :=
  (roughCand N d a).filter (fun m => Squarefree m ∧ 3 ≤ m.primeFactors.card)

noncomputable def roughNonSqfreeCand (N d a : ℕ) : Finset ℕ :=
  (roughCand N d a).filter (fun m => ¬ Squarefree m)

/-- Generator of nondecreasing switching occupancies in `{0..8}` meeting the unit slice `∑ x_a = 1`. -/
def genOccsAux : ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, lo, hi, acc =>
      if lo < 1000 && 1000 < hi then [acc.reverse] else []
  | m + 1, j, lo, hi, acc =>
      (List.range (9 - j)).flatMap (fun t =>
        let i := j + t
        let lo' := lo + cutsNat.getD i 1000
        let hi' := hi + cutsNat.getD (i + 1) 1000
        if lo + (m + 1) * cutsNat.getD i 1000 < 1000 then
          genOccsAux m i lo' hi' (i :: acc)
        else [])

def switchOccsOfRank (k : ℕ) : List (List ℕ) :=
  genOccsAux k 0 0 0 []

def allSwitchOccs : List (List ℕ) :=
  (List.range 13).flatMap (fun i => switchOccsOfRank (3 + i))

/-! ### 1. Basic cut and error helper lemmas -/

theorem cutR_zero : cutR 0 = t0 := by
  unfold cutR cutRat cutsNat t0
  norm_num

theorem cutR_one : cutR 1 = t1 := by
  unfold cutR cutRat cutsNat t1
  norm_num

theorem cutR_nine : cutR 9 = 1 := by
  unfold cutR cutRat cutsNat
  norm_num

theorem cutsNat_getD_pos (i : ℕ) : 0 < cutsNat.getD i 1000 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | i + 10 =>
    simp [cutsNat, List.getD]

theorem cutR_pos (i : ℕ) : 0 < cutR i := by
  unfold cutR cutRat
  have h : (0 : ℝ) < (cutsNat.getD i 1000 : ℝ) := by exact_mod_cast cutsNat_getD_pos i
  push_cast
  positivity

theorem cutR_ge_t0 (i : ℕ) : t0 ≤ cutR i := by
  have h : 63 ≤ cutsNat.getD i 1000 := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | i + 10 => simp [cutsNat, List.getD]
  unfold cutR cutRat t0
  have hR : (63 : ℝ) ≤ (cutsNat.getD i 1000 : ℝ) := by exact_mod_cast h
  push_cast
  linarith

theorem cutR_lt_succ {i : ℕ} (hi : i < 9) : cutR i < cutR (i + 1) := by
  have h : cutsNat.getD i 1000 < cutsNat.getD (i + 1) 1000 := by
    interval_cases i <;> decide
  unfold cutR cutRat
  have hR : (cutsNat.getD i 1000 : ℝ) < (cutsNat.getD (i + 1) 1000 : ℝ) := by exact_mod_cast h
  push_cast
  linarith

theorem cutR_le_one (i : ℕ) : cutR i ≤ 1 := by
  have h : cutsNat.getD i 1000 ≤ 1000 := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | i + 10 => simp [cutsNat, List.getD]
  unfold cutR cutRat
  have hR : (cutsNat.getD i 1000 : ℝ) ≤ 1000 := by exact_mod_cast h
  push_cast
  linarith

theorem primeAPError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ primeAPError x q := by
  unfold primeAPError
  split_ifs with hq
  · exact le_rfl
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun c => |(primeAPCount x q c : ℝ) - li2 x / (q.totient : ℝ)|)
        (coprime_mod_one_mem_filter hq))

theorem occFact_pos (v : List ℕ) : 0 < occFact v := by
  unfold occFact
  have haux : ∀ (l : List ℕ) (a : ℕ), 0 < a →
      0 < l.foldl (fun acc i => acc * Nat.factorial (v.count i)) a := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x xs ih =>
      intro a ha
      exact ih _ (Nat.mul_pos ha (Nat.factorial_pos _))
  exact haux (List.range 9) 1 Nat.one_pos

/-! ### 2. Twin prime constant and singular factor lower bound -/

private theorem telescope_one_sub_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    ∏ j ∈ Finset.Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private noncomputable def twinTerm (p : Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

private lemma twinTerm_bounds (p : Nat.Primes) : 0 < twinTerm p ∧ twinTerm p ≤ 1 := by
  unfold twinTerm
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
    have hden : (4 : ℝ) ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    constructor
    · have hlt : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    · have hnn : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      linarith
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma finset_prod_twinTerm_ge_half (S : Finset Nat.Primes) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, twinTerm p := by
  let S3 := S.filter (fun p : Nat.Primes => 2 < (p : ℕ))
  have hEq : ∏ p ∈ S, twinTerm p = ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p : Nat.Primes => 2 < (p : ℕ))]
    have h1 : ∏ p ∈ S.filter (fun p : Nat.Primes => ¬ 2 < (p : ℕ)), twinTerm p = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      simp [twinTerm, hnot]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgt := (Finset.mem_filter.mp hp).2
    simp [twinTerm, hgt]
  rw [hEq]
  let M : ℕ := max 2 (S3.sup fun p : Nat.Primes => (p : ℕ))
  let T : Finset ℕ := S3.image (fun p : Nat.Primes => (p : ℕ) - 1)
  have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ) - 1) (S3 : Set Nat.Primes) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : 2 < (p₁ : ℕ) := (Finset.mem_filter.mp hp₁).2
    have h2 : 2 < (p₂ : ℕ) := (Finset.mem_filter.mp hp₂).2
    dsimp only at heq
    exact Subtype.ext (by omega)
  have himg : ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2) = ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ (p : ℕ) := by have := (Finset.mem_filter.mp hp).2; omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← himg]
  have hsub : T ⊆ Finset.Icc 2 M := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    have hgt : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
    have hle : (p : ℕ) ≤ M := le_trans (Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp)
      (le_max_right 2 _)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle_prod : ∏ j ∈ Finset.Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) ≤ ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    have hle1 : ∏ j ∈ Finset.Icc 2 M \ T, (1 - 1 / (j : ℝ) ^ 2) ≤ 1 := by
      calc ∏ j ∈ Finset.Icc 2 M \ T, (1 - 1 / (j : ℝ) ^ 2)
          ≤ ∏ _j ∈ Finset.Icc 2 M \ T, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
            · have hj2 : (2 : ℝ) ≤ j := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
              have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
              have hdiv : 1 / (j : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
              linarith
            · have hnn : 0 ≤ 1 / (j : ℝ) ^ 2 := by positivity
              linarith
        _ = 1 := Finset.prod_const_one
    have hTnn : 0 ≤ ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2) := by
      refine Finset.prod_nonneg fun j hj => ?_
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp (hsub hj)).1
      have hdiv : 1 / (j : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      linarith
    calc (∏ j ∈ Finset.Icc 2 M \ T, (1 - 1 / (j : ℝ) ^ 2)) * ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2)
        ≤ 1 * ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hle1 hTnn
      _ = ∏ j ∈ T, (1 - 1 / (j : ℝ) ^ 2) := one_mul _
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)
  rw [telescope_one_sub_inv_sq M hM1] at hle_prod
  have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
    have hMpos : (0 : ℝ) < M := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hhalf.trans hle_prod

theorem multipliable_twinConst :
    Multipliable (fun p : Nat.Primes =>
      if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1) := by
  change Multipliable twinTerm
  have hsum_neg : Summable (fun p : Nat.Primes => -Real.log (twinTerm p)) := by
    refine summable_of_sum_le (c := Real.log 2) (fun p => ?_) (fun S => ?_)
    · change 0 ≤ -Real.log (twinTerm p)
      have hb := twinTerm_bounds p
      linarith [Real.log_nonpos hb.1.le hb.2]
    · have hprod_pos : ∀ p ∈ S, twinTerm p ≠ 0 := fun p _ => (twinTerm_bounds p).1.ne'
      have hlog : ∑ p ∈ S, -Real.log (twinTerm p) = -Real.log (∏ p ∈ S, twinTerm p) := by
        rw [Finset.sum_neg_distrib, Real.log_prod hprod_pos]
      rw [hlog]
      have hge := finset_prod_twinTerm_ge_half S
      have hlog_le : Real.log (1 / 2 : ℝ) ≤ Real.log (∏ p ∈ S, twinTerm p) :=
        Real.log_le_log (by norm_num) hge
      rw [one_div, Real.log_inv] at hlog_le
      linarith
  have hsum : Summable (fun p : Nat.Primes => Real.log (twinTerm p)) := by
    simpa using hsum_neg.neg
  have hexp : HasProd (fun p : Nat.Primes => Real.exp (Real.log (twinTerm p)))
      (Real.exp (∑' p : Nat.Primes, Real.log (twinTerm p))) := by
    have h := hsum.hasSum.rexp
    exact h
  refine ⟨Real.exp (∑' p : Nat.Primes, Real.log (twinTerm p)), ?_⟩
  refine hexp.congr_fun fun p => (Real.exp_log (twinTerm_bounds p).1).symm

theorem twinConst_ge_half : (1 / 2 : ℝ) ≤ twinConst := by
  have hm := multipliable_twinConst
  have hhp : HasProd twinTerm twinConst := hm.hasProd
  exact ge_of_tendsto hhp (Filter.Eventually.of_forall finset_prod_twinTerm_ge_half)

theorem twinConst_pos : 0 < twinConst :=
  lt_of_lt_of_le (by norm_num) twinConst_ge_half

theorem twinConst_le_one : twinConst ≤ 1 := by
  have hhp : HasProd twinTerm twinConst := multipliable_twinConst.hasProd
  refine le_of_tendsto hhp (Filter.Eventually.of_forall fun S => ?_)
  calc ∏ p ∈ S, twinTerm p
      ≤ ∏ _p ∈ S, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => (twinTerm_bounds p).1.le) (fun p _ => (twinTerm_bounds p).2)
    _ = 1 := Finset.prod_const_one

theorem singularFactor_ge_twinConst (N d : ℕ) : twinConst ≤ singularFactor N d := by
  unfold singularFactor
  have hprod : 1 ≤ ∏ p ∈ (N * d).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    calc (1 : ℝ) = ∏ _p ∈ (N * d).primeFactors.filter (2 < ·), (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ (N * d).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
          rw [one_le_div (by linarith)]
          linarith
  calc twinConst = twinConst * 1 := (mul_one _).symm
    _ ≤ twinConst * ∏ p ∈ (N * d).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_left hprod twinConst_pos.le

theorem singularFactor_ge_half (N d : ℕ) : (1 / 2 : ℝ) ≤ singularFactor N d :=
  twinConst_ge_half.trans (singularFactor_ge_twinConst N d)

theorem singularFactor_pos (N d : ℕ) : 0 < singularFactor N d :=
  lt_of_lt_of_le (by norm_num) (singularFactor_ge_half N d)

/-! ### 3. Combinatorial weight bounds and pointwise Chen inequality -/

theorem occVec_length (N m : ℕ) : (occVec N m).length = m.primeFactors.card := by
  unfold occVec
  rw [List.length_mergeSort, List.length_map, Finset.length_toList]

private lemma sum_count_range_le_length (v : List ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, v.count i) ≤ v.length := by
  induction v with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons]
    have hsplit : (∑ i ∈ Finset.range k, (t.count i + if a == i then 1 else 0)) =
        (∑ i ∈ Finset.range k, t.count i) + ∑ i ∈ Finset.range k, (if a == i then 1 else 0) :=
      Finset.sum_add_distrib
    rw [hsplit]
    have h1 : (∑ i ∈ Finset.range k, if a == i then 1 else 0) ≤ 1 := by
      have heq : (∑ i ∈ Finset.range k, if a == i then 1 else 0) =
          ∑ i ∈ Finset.range k, if i = a then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hia : i = a
        · subst hia; simp
        · have hai : a ≠ i := Ne.symm hia
          simp [hia, hai]
      rw [heq, Finset.sum_ite_eq']
      split_ifs <;> omega
    omega

private lemma markWaysList_eval (v ids : List ℕ) :
    markWaysList v ids =
      Nat.choose (v.count 0) (ids.count 0) * Nat.choose (v.count 1) (ids.count 1) *
      Nat.choose (v.count 2) (ids.count 2) * Nat.choose (v.count 3) (ids.count 3) *
      Nat.choose (v.count 4) (ids.count 4) * Nat.choose (v.count 5) (ids.count 5) *
      Nat.choose (v.count 6) (ids.count 6) * Nat.choose (v.count 7) (ids.count 7) *
      Nat.choose (v.count 8) (ids.count 8) := by
  simp [markWaysList, List.range_succ]

private lemma two_mul_choose_two_int (n : ℕ) :
    (2 : ℤ) * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := Nat.choose_two_right n
  have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [h]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ k =>
    have h2' : (2 : ℤ) * (Nat.choose (k + 1) 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast h2
    push_cast at h2' ⊢
    linarith

private lemma six_mul_choose_three_int (n : ℕ) :
    (6 : ℤ) * (Nat.choose n 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using h.symm
  match n with
  | 0 => simp
  | 1 =>
    have hc : Nat.choose 1 3 = 0 := by decide
    simp [hc]
  | k + 2 =>
    have h6' : (6 : ℤ) * (Nat.choose (k + 2) 3 : ℤ) =
        ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast h6
    push_cast at h6' ⊢
    linarith

private lemma weightMilli_expand (v : List ℕ) :
    let c := fun i => v.count i
    weightMilli v =
      (726 + if v.contains 0 then 0 else 274)
      - (508 * (c 0 : ℤ) + 709 * (c 1 : ℤ) + 597 * (c 2 : ℤ) + 526 * (c 3 : ℤ)
         + 474 * (c 4 : ℤ) + 403 * (c 5 : ℤ) + 291 * (c 6 : ℤ) + 218 * (c 7 : ℤ))
      + (290 * (Nat.choose (c 0) 2 : ℤ) + 491 * ((c 0 : ℤ) * (c 1 : ℤ))
         + 379 * ((c 0 : ℤ) * (c 2 : ℤ)) + 308 * ((c 0 : ℤ) * (c 3 : ℤ))
         + 256 * ((c 0 : ℤ) * (c 4 : ℤ)) + 185 * ((c 0 : ℤ) * (c 5 : ℤ))
         + 17 * ((c 0 : ℤ) * (c 6 : ℤ)) + 418 * (Nat.choose (c 1) 2 : ℤ)
         + 306 * ((c 1 : ℤ) * (c 2 : ℤ)) + 235 * ((c 1 : ℤ) * (c 3 : ℤ))
         + 183 * ((c 1 : ℤ) * (c 4 : ℤ)) + 86 * ((c 1 : ℤ) * (c 5 : ℤ))
         + 194 * (Nat.choose (c 2) 2 : ℤ) + 123 * ((c 2 : ℤ) * (c 3 : ℤ)))
      - (109 * (Nat.choose (c 0) 3 : ℤ) + 312 * ((Nat.choose (c 0) 2 : ℤ) * (c 1 : ℤ))
         + 210 * ((Nat.choose (c 0) 2 : ℤ) * (c 2 : ℤ))
         + 121 * ((Nat.choose (c 0) 2 : ℤ) * (c 3 : ℤ))
         + 38 * ((Nat.choose (c 0) 2 : ℤ) * (c 4 : ℤ))
         + 240 * ((c 0 : ℤ) * (Nat.choose (c 1) 2 : ℤ))
         + 143 * ((c 0 : ℤ) * (c 1 : ℤ) * (c 2 : ℤ))
         + 83 * ((c 0 : ℤ) * (c 1 : ℤ) * (c 3 : ℤ))
         + 49 * ((c 0 : ℤ) * (Nat.choose (c 2) 2 : ℤ))
         + 201 * (Nat.choose (c 1) 3 : ℤ)
         + 82 * ((Nat.choose (c 1) 2 : ℤ) * (c 2 : ℤ))) := by
  dsimp only
  simp only [weightMilli, weightTable, List.foldl_cons, List.foldl_nil, markWaysList_eval]
  cases v.contains 0 <;> simp <;> ring

private lemma sum8_le_length (v : List ℕ) :
    v.count 0 + v.count 1 + v.count 2 + v.count 3 + v.count 4 + v.count 5 + v.count 6 + v.count 7
      ≤ v.length := by
  have h := sum_count_range_le_length v 8
  simpa [Finset.sum_range_succ, add_assoc] using h

private lemma pair_sum_le_int (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    let S : ℤ := (c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7
    2 * ((Nat.choose c0 2 : ℤ) + (c0 : ℤ) * c1 + (c0 : ℤ) * c2 + (c0 : ℤ) * c3
         + (c0 : ℤ) * c4 + (c0 : ℤ) * c5 + (c0 : ℤ) * c6
         + (Nat.choose c1 2 : ℤ) + (c1 : ℤ) * c2 + (c1 : ℤ) * c3 + (c1 : ℤ) * c4 + (c1 : ℤ) * c5
         + (Nat.choose c2 2 : ℤ) + (c2 : ℤ) * c3)
      ≤ S * (S - 1) := by
  dsimp only
  have h0 := two_mul_choose_two_int c0
  have h1 := two_mul_choose_two_int c1
  have h2 := two_mul_choose_two_int c2
  have h3 := two_mul_choose_two_int c3
  have h4 := two_mul_choose_two_int c4
  have h5 := two_mul_choose_two_int c5
  have h6 := two_mul_choose_two_int c6
  have h7 := two_mul_choose_two_int c7
  have hnonneg :
      (0 : ℤ) ≤ 2 * ((Nat.choose c3 2 : ℤ) + (Nat.choose c4 2 : ℤ) + (Nat.choose c5 2 : ℤ)
        + (Nat.choose c6 2 : ℤ) + (Nat.choose c7 2 : ℤ)
        + (c0 : ℤ) * c7 + (c1 : ℤ) * c6 + (c1 : ℤ) * c7
        + (c2 : ℤ) * c4 + (c2 : ℤ) * c5 + (c2 : ℤ) * c6 + (c2 : ℤ) * c7
        + (c3 : ℤ) * c4 + (c3 : ℤ) * c5 + (c3 : ℤ) * c6 + (c3 : ℤ) * c7
        + (c4 : ℤ) * c5 + (c4 : ℤ) * c6 + (c4 : ℤ) * c7
        + (c5 : ℤ) * c6 + (c5 : ℤ) * c7 + (c6 : ℤ) * c7) := by
    positivity
  have hId :
      2 * ((Nat.choose c0 2 : ℤ) + (c0 : ℤ) * c1 + (c0 : ℤ) * c2 + (c0 : ℤ) * c3
           + (c0 : ℤ) * c4 + (c0 : ℤ) * c5 + (c0 : ℤ) * c6
           + (Nat.choose c1 2 : ℤ) + (c1 : ℤ) * c2 + (c1 : ℤ) * c3 + (c1 : ℤ) * c4 + (c1 : ℤ) * c5
           + (Nat.choose c2 2 : ℤ) + (c2 : ℤ) * c3)
      + 2 * ((Nat.choose c3 2 : ℤ) + (Nat.choose c4 2 : ℤ) + (Nat.choose c5 2 : ℤ)
        + (Nat.choose c6 2 : ℤ) + (Nat.choose c7 2 : ℤ)
        + (c0 : ℤ) * c7 + (c1 : ℤ) * c6 + (c1 : ℤ) * c7
        + (c2 : ℤ) * c4 + (c2 : ℤ) * c5 + (c2 : ℤ) * c6 + (c2 : ℤ) * c7
        + (c3 : ℤ) * c4 + (c3 : ℤ) * c5 + (c3 : ℤ) * c6 + (c3 : ℤ) * c7
        + (c4 : ℤ) * c5 + (c4 : ℤ) * c6 + (c4 : ℤ) * c7
        + (c5 : ℤ) * c6 + (c5 : ℤ) * c7 + (c6 : ℤ) * c7)
      = ((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) *
          (((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) - 1) := by
    linarith [h0, h1, h2, h3, h4, h5, h6, h7,
      show (c0 : ℤ) * ((c0 : ℤ) - 1) + (c1 : ℤ) * ((c1 : ℤ) - 1) + (c2 : ℤ) * ((c2 : ℤ) - 1)
          + (c3 : ℤ) * ((c3 : ℤ) - 1) + (c4 : ℤ) * ((c4 : ℤ) - 1) + (c5 : ℤ) * ((c5 : ℤ) - 1)
          + (c6 : ℤ) * ((c6 : ℤ) - 1) + (c7 : ℤ) * ((c7 : ℤ) - 1)
          + 2 * ((c0 : ℤ) * c1 + (c0 : ℤ) * c2 + (c0 : ℤ) * c3 + (c0 : ℤ) * c4 + (c0 : ℤ) * c5
            + (c0 : ℤ) * c6 + (c0 : ℤ) * c7 + (c1 : ℤ) * c2 + (c1 : ℤ) * c3 + (c1 : ℤ) * c4
            + (c1 : ℤ) * c5 + (c1 : ℤ) * c6 + (c1 : ℤ) * c7 + (c2 : ℤ) * c3 + (c2 : ℤ) * c4
            + (c2 : ℤ) * c5 + (c2 : ℤ) * c6 + (c2 : ℤ) * c7 + (c3 : ℤ) * c4 + (c3 : ℤ) * c5
            + (c3 : ℤ) * c6 + (c3 : ℤ) * c7 + (c4 : ℤ) * c5 + (c4 : ℤ) * c6 + (c4 : ℤ) * c7
            + (c5 : ℤ) * c6 + (c5 : ℤ) * c7 + (c6 : ℤ) * c7)
        = ((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) *
            (((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) - 1) by ring]
  linarith

private lemma triple_sum_le_int (c0 c1 c2 c3 c4 : ℕ) :
    let S5 : ℤ := (c0 : ℤ) + c1 + c2 + c3 + c4
    6 * ((Nat.choose c0 3 : ℤ)
         + (Nat.choose c0 2 : ℤ) * c1 + (Nat.choose c0 2 : ℤ) * c2
         + (Nat.choose c0 2 : ℤ) * c3 + (Nat.choose c0 2 : ℤ) * c4
         + (c0 : ℤ) * (Nat.choose c1 2 : ℤ) + (c0 : ℤ) * c1 * c2
         + (c0 : ℤ) * c1 * c3 + (c0 : ℤ) * (Nat.choose c2 2 : ℤ)
         + (Nat.choose c1 3 : ℤ) + (Nat.choose c1 2 : ℤ) * c2)
      ≤ S5 * (S5 - 1) * (S5 - 2) := by
  dsimp only
  have h20 := two_mul_choose_two_int c0
  have h21 := two_mul_choose_two_int c1
  have h22 := two_mul_choose_two_int c2
  have h23 := two_mul_choose_two_int c3
  have h24 := two_mul_choose_two_int c4
  have h30 := six_mul_choose_three_int c0
  have h31 := six_mul_choose_three_int c1
  have h32 := six_mul_choose_three_int c2
  have h33 := six_mul_choose_three_int c3
  have h34 := six_mul_choose_three_int c4
  let R : ℤ :=
    (Nat.choose c2 3 : ℤ) + (Nat.choose c3 3 : ℤ) + (Nat.choose c4 3 : ℤ)
    + (Nat.choose c1 2 : ℤ) * c3 + (Nat.choose c1 2 : ℤ) * c4
    + (Nat.choose c2 2 : ℤ) * c1 + (Nat.choose c2 2 : ℤ) * c3 + (Nat.choose c2 2 : ℤ) * c4
    + (Nat.choose c3 2 : ℤ) * c0 + (Nat.choose c3 2 : ℤ) * c1 + (Nat.choose c3 2 : ℤ) * c2
    + (Nat.choose c3 2 : ℤ) * c4
    + (Nat.choose c4 2 : ℤ) * c0 + (Nat.choose c4 2 : ℤ) * c1 + (Nat.choose c4 2 : ℤ) * c2
    + (Nat.choose c4 2 : ℤ) * c3
    + (c0 : ℤ) * c1 * c4 + (c0 : ℤ) * c2 * c3 + (c0 : ℤ) * c2 * c4 + (c0 : ℤ) * c3 * c4
    + (c1 : ℤ) * c2 * c3 + (c1 : ℤ) * c2 * c4 + (c1 : ℤ) * c3 * c4 + (c2 : ℤ) * c3 * c4
  have hRnn : 0 ≤ 6 * R := by dsimp [R]; positivity
  have hMul : ∀ (a b : ℕ), (6 : ℤ) * ((Nat.choose a 2 : ℤ) * (b : ℤ)) =
      3 * ((a : ℤ) * ((a : ℤ) - 1) * (b : ℤ)) := fun a b => by
    have := two_mul_choose_two_int a
    nlinarith
  have hId :
      6 * ((Nat.choose c0 3 : ℤ)
           + (Nat.choose c0 2 : ℤ) * c1 + (Nat.choose c0 2 : ℤ) * c2
           + (Nat.choose c0 2 : ℤ) * c3 + (Nat.choose c0 2 : ℤ) * c4
           + (c0 : ℤ) * (Nat.choose c1 2 : ℤ) + (c0 : ℤ) * c1 * c2
           + (c0 : ℤ) * c1 * c3 + (c0 : ℤ) * (Nat.choose c2 2 : ℤ)
           + (Nat.choose c1 3 : ℤ) + (Nat.choose c1 2 : ℤ) * c2)
      + 6 * R
      = ((c0 : ℤ) + c1 + c2 + c3 + c4) * (((c0 : ℤ) + c1 + c2 + c3 + c4) - 1) *
          (((c0 : ℤ) + c1 + c2 + c3 + c4) - 2) := by
    dsimp [R]
    have hm01 := hMul c0 c1; have hm02 := hMul c0 c2; have hm03 := hMul c0 c3; have hm04 := hMul c0 c4
    have hm10 := hMul c1 c0; have hm12 := hMul c1 c2; have hm13 := hMul c1 c3; have hm14 := hMul c1 c4
    have hm20 := hMul c2 c0; have hm21 := hMul c2 c1; have hm23 := hMul c2 c3; have hm24 := hMul c2 c4
    have hm30 := hMul c3 c0; have hm31 := hMul c3 c1; have hm32 := hMul c3 c2; have hm34 := hMul c3 c4
    have hm40 := hMul c4 c0; have hm41 := hMul c4 c1; have hm42 := hMul c4 c2; have hm43 := hMul c4 c3
    have hpoly :
        (c0 : ℤ) * ((c0 : ℤ) - 1) * ((c0 : ℤ) - 2)
        + (c1 : ℤ) * ((c1 : ℤ) - 1) * ((c1 : ℤ) - 2)
        + (c2 : ℤ) * ((c2 : ℤ) - 1) * ((c2 : ℤ) - 2)
        + (c3 : ℤ) * ((c3 : ℤ) - 1) * ((c3 : ℤ) - 2)
        + (c4 : ℤ) * ((c4 : ℤ) - 1) * ((c4 : ℤ) - 2)
        + 3 * ((c0 : ℤ) * ((c0 : ℤ) - 1) * c1 + (c0 : ℤ) * ((c0 : ℤ) - 1) * c2
          + (c0 : ℤ) * ((c0 : ℤ) - 1) * c3 + (c0 : ℤ) * ((c0 : ℤ) - 1) * c4
          + (c1 : ℤ) * ((c1 : ℤ) - 1) * c0 + (c1 : ℤ) * ((c1 : ℤ) - 1) * c2
          + (c1 : ℤ) * ((c1 : ℤ) - 1) * c3 + (c1 : ℤ) * ((c1 : ℤ) - 1) * c4
          + (c2 : ℤ) * ((c2 : ℤ) - 1) * c0 + (c2 : ℤ) * ((c2 : ℤ) - 1) * c1
          + (c2 : ℤ) * ((c2 : ℤ) - 1) * c3 + (c2 : ℤ) * ((c2 : ℤ) - 1) * c4
          + (c3 : ℤ) * ((c3 : ℤ) - 1) * c0 + (c3 : ℤ) * ((c3 : ℤ) - 1) * c1
          + (c3 : ℤ) * ((c3 : ℤ) - 1) * c2 + (c3 : ℤ) * ((c3 : ℤ) - 1) * c4
          + (c4 : ℤ) * ((c4 : ℤ) - 1) * c0 + (c4 : ℤ) * ((c4 : ℤ) - 1) * c1
          + (c4 : ℤ) * ((c4 : ℤ) - 1) * c2 + (c4 : ℤ) * ((c4 : ℤ) - 1) * c3)
        + 6 * ((c0 : ℤ) * c1 * c2 + (c0 : ℤ) * c1 * c3 + (c0 : ℤ) * c1 * c4
          + (c0 : ℤ) * c2 * c3 + (c0 : ℤ) * c2 * c4 + (c0 : ℤ) * c3 * c4
          + (c1 : ℤ) * c2 * c3 + (c1 : ℤ) * c2 * c4 + (c1 : ℤ) * c3 * c4
          + (c2 : ℤ) * c3 * c4)
        = ((c0 : ℤ) + c1 + c2 + c3 + c4) * (((c0 : ℤ) + c1 + c2 + c3 + c4) - 1) *
            (((c0 : ℤ) + c1 + c2 + c3 + c4) - 2) := by ring
    linarith
  linarith

theorem weightW_le_two_of_le_two_factors {v : List ℕ} (hv : v.length ≤ 2) :
    weightW v ≤ 2 := by
  unfold weightW
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  norm_num
  have hint : weightMilli v ≤ 2000 := by
    rw [weightMilli_expand]
    set c0 := v.count 0; set c1 := v.count 1; set c2 := v.count 2; set c3 := v.count 3
    set c4 := v.count 4; set c5 := v.count 5; set c6 := v.count 6; set c7 := v.count 7
    have hS : (c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ 2 := by
      have h := (sum8_le_length v).trans hv
      exact_mod_cast h
    have hSnn : (0 : ℤ) ≤ (c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by positivity
    have hpair := pair_sum_le_int c0 c1 c2 c3 c4 c5 c6 c7
    have hpair1 : (Nat.choose c0 2 : ℤ) + (c0 : ℤ) * c1 + (c0 : ℤ) * c2 + (c0 : ℤ) * c3
         + (c0 : ℤ) * c4 + (c0 : ℤ) * c5 + (c0 : ℤ) * c6
         + (Nat.choose c1 2 : ℤ) + (c1 : ℤ) * c2 + (c1 : ℤ) * c3 + (c1 : ℤ) * c4 + (c1 : ℤ) * c5
         + (Nat.choose c2 2 : ℤ) + (c2 : ℤ) * c3 ≤ 1 := by
      have hprod : ((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) *
          (((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) - 1) ≤ 2 := by
        nlinarith
      omega
    have hbase : (726 + if v.contains 0 then (0 : ℤ) else 274) ≤ 1000 := by
      split_ifs <;> omega
    have h1nn : (0 : ℤ) ≤ 508 * c0 + 709 * c1 + 597 * c2 + 526 * c3
        + 474 * c4 + 403 * c5 + 291 * c6 + 218 * c7 := by positivity
    have h3nn : (0 : ℤ) ≤ 109 * (Nat.choose c0 3 : ℤ) + 312 * ((Nat.choose c0 2 : ℤ) * c1)
         + 210 * ((Nat.choose c0 2 : ℤ) * c2) + 121 * ((Nat.choose c0 2 : ℤ) * c3)
         + 38 * ((Nat.choose c0 2 : ℤ) * c4) + 240 * ((c0 : ℤ) * (Nat.choose c1 2 : ℤ))
         + 143 * ((c0 : ℤ) * c1 * c2) + 83 * ((c0 : ℤ) * c1 * c3)
         + 49 * ((c0 : ℤ) * (Nat.choose c2 2 : ℤ)) + 201 * (Nat.choose c1 3 : ℤ)
         + 82 * ((Nat.choose c1 2 : ℤ) * c2) := by positivity
    have h2le : 290 * (Nat.choose c0 2 : ℤ) + 491 * ((c0 : ℤ) * c1)
         + 379 * ((c0 : ℤ) * c2) + 308 * ((c0 : ℤ) * c3)
         + 256 * ((c0 : ℤ) * c4) + 185 * ((c0 : ℤ) * c5)
         + 17 * ((c0 : ℤ) * c6) + 418 * (Nat.choose c1 2 : ℤ)
         + 306 * ((c1 : ℤ) * c2) + 235 * ((c1 : ℤ) * c3)
         + 183 * ((c1 : ℤ) * c4) + 86 * ((c1 : ℤ) * c5)
         + 194 * (Nat.choose c2 2 : ℤ) + 123 * ((c2 : ℤ) * c3) ≤ 491 := by
      have h00 : (0 : ℤ) ≤ Nat.choose c0 2 := by positivity
      have h01 : (0 : ℤ) ≤ (c0 : ℤ) * c1 := by positivity
      have h02 : (0 : ℤ) ≤ (c0 : ℤ) * c2 := by positivity
      have h03 : (0 : ℤ) ≤ (c0 : ℤ) * c3 := by positivity
      have h04 : (0 : ℤ) ≤ (c0 : ℤ) * c4 := by positivity
      have h05 : (0 : ℤ) ≤ (c0 : ℤ) * c5 := by positivity
      have h06 : (0 : ℤ) ≤ (c0 : ℤ) * c6 := by positivity
      have h11 : (0 : ℤ) ≤ Nat.choose c1 2 := by positivity
      have h12 : (0 : ℤ) ≤ (c1 : ℤ) * c2 := by positivity
      have h13 : (0 : ℤ) ≤ (c1 : ℤ) * c3 := by positivity
      have h14 : (0 : ℤ) ≤ (c1 : ℤ) * c4 := by positivity
      have h15 : (0 : ℤ) ≤ (c1 : ℤ) * c5 := by positivity
      have h22 : (0 : ℤ) ≤ Nat.choose c2 2 := by positivity
      have h23 : (0 : ℤ) ≤ (c2 : ℤ) * c3 := by positivity
      linarith
    linarith
  exact_mod_cast hint

theorem abs_weightW_le_576 {v : List ℕ} (hv : v.length ≤ 15) :
    |weightW v| ≤ 576 := by
  unfold weightW
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  norm_num
  have hint : |weightMilli v| ≤ 576000 := by
    rw [weightMilli_expand]
    set c0 := v.count 0; set c1 := v.count 1; set c2 := v.count 2; set c3 := v.count 3
    set c4 := v.count 4; set c5 := v.count 5; set c6 := v.count 6; set c7 := v.count 7
    have hS : (c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ 15 := by
      have h := (sum8_le_length v).trans hv
      exact_mod_cast h
    have hSnn : (0 : ℤ) ≤ (c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by positivity
    have hS5 : (c0 : ℤ) + c1 + c2 + c3 + c4 ≤ 15 := by linarith
    have hS5nn : (0 : ℤ) ≤ (c0 : ℤ) + c1 + c2 + c3 + c4 := by positivity
    have hpair := pair_sum_le_int c0 c1 c2 c3 c4 c5 c6 c7
    have hpair105 : (Nat.choose c0 2 : ℤ) + (c0 : ℤ) * c1 + (c0 : ℤ) * c2 + (c0 : ℤ) * c3
         + (c0 : ℤ) * c4 + (c0 : ℤ) * c5 + (c0 : ℤ) * c6
         + (Nat.choose c1 2 : ℤ) + (c1 : ℤ) * c2 + (c1 : ℤ) * c3 + (c1 : ℤ) * c4 + (c1 : ℤ) * c5
         + (Nat.choose c2 2 : ℤ) + (c2 : ℤ) * c3 ≤ 105 := by
      have hprod : ((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) *
          (((c0 : ℤ) + c1 + c2 + c3 + c4 + c5 + c6 + c7) - 1) ≤ 210 := by
        nlinarith only [hS, hSnn]
      omega
    have htrip := triple_sum_le_int c0 c1 c2 c3 c4
    have htrip455 : (Nat.choose c0 3 : ℤ)
         + (Nat.choose c0 2 : ℤ) * c1 + (Nat.choose c0 2 : ℤ) * c2
         + (Nat.choose c0 2 : ℤ) * c3 + (Nat.choose c0 2 : ℤ) * c4
         + (c0 : ℤ) * (Nat.choose c1 2 : ℤ) + (c0 : ℤ) * c1 * c2
         + (c0 : ℤ) * c1 * c3 + (c0 : ℤ) * (Nat.choose c2 2 : ℤ)
         + (Nat.choose c1 3 : ℤ) + (Nat.choose c1 2 : ℤ) * c2 ≤ 455 := by
      set u : ℤ := (c0 : ℤ) + c1 + c2 + c3 + c4
      have hprod : u * (u - 1) * (u - 2) ≤ 2730 := by
        have hcases : u = 0 ∨ u = 1 ∨ 2 ≤ u := by omega
        rcases hcases with hu0 | hu1 | hu2
        · rw [hu0]; norm_num
        · rw [hu1]; norm_num
        · have h1 : u * (u - 1) ≤ 15 * 14 := by nlinarith only [hS5, hu2]
          have h2 : 0 ≤ u * (u - 1) := by nlinarith only [hu2]
          nlinarith only [h1, h2, hS5, hu2]
      omega
    let A0 : ℤ := 726 + if v.contains 0 then 0 else 274
    let A1 : ℤ := 508 * c0 + 709 * c1 + 597 * c2 + 526 * c3
        + 474 * c4 + 403 * c5 + 291 * c6 + 218 * c7
    let A2 : ℤ := 290 * (Nat.choose c0 2 : ℤ) + 491 * ((c0 : ℤ) * c1)
        + 379 * ((c0 : ℤ) * c2) + 308 * ((c0 : ℤ) * c3)
        + 256 * ((c0 : ℤ) * c4) + 185 * ((c0 : ℤ) * c5)
        + 17 * ((c0 : ℤ) * c6) + 418 * (Nat.choose c1 2 : ℤ)
        + 306 * ((c1 : ℤ) * c2) + 235 * ((c1 : ℤ) * c3)
        + 183 * ((c1 : ℤ) * c4) + 86 * ((c1 : ℤ) * c5)
        + 194 * (Nat.choose c2 2 : ℤ) + 123 * ((c2 : ℤ) * c3)
    let A3 : ℤ := 109 * (Nat.choose c0 3 : ℤ) + 312 * ((Nat.choose c0 2 : ℤ) * c1)
        + 210 * ((Nat.choose c0 2 : ℤ) * c2) + 121 * ((Nat.choose c0 2 : ℤ) * c3)
        + 38 * ((Nat.choose c0 2 : ℤ) * c4) + 240 * ((c0 : ℤ) * (Nat.choose c1 2 : ℤ))
        + 143 * ((c0 : ℤ) * c1 * c2) + 83 * ((c0 : ℤ) * c1 * c3)
        + 49 * ((c0 : ℤ) * (Nat.choose c2 2 : ℤ)) + 201 * (Nat.choose c1 3 : ℤ)
        + 82 * ((Nat.choose c1 2 : ℤ) * c2)
    have hA0 : 0 ≤ A0 ∧ A0 ≤ 1000 := by dsimp [A0]; split_ifs <;> omega
    have hA1 : 0 ≤ A1 ∧ A1 ≤ 15000 := by
      dsimp [A1]
      constructor <;> [positivity; linarith]
    have hA2 : 0 ≤ A2 ∧ A2 ≤ 105000 := by
      dsimp [A2]
      constructor
      · positivity
      · have h00 : (0 : ℤ) ≤ Nat.choose c0 2 := by positivity
        have h01 : (0 : ℤ) ≤ (c0 : ℤ) * c1 := by positivity
        have h02 : (0 : ℤ) ≤ (c0 : ℤ) * c2 := by positivity
        have h03 : (0 : ℤ) ≤ (c0 : ℤ) * c3 := by positivity
        have h04 : (0 : ℤ) ≤ (c0 : ℤ) * c4 := by positivity
        have h05 : (0 : ℤ) ≤ (c0 : ℤ) * c5 := by positivity
        have h06 : (0 : ℤ) ≤ (c0 : ℤ) * c6 := by positivity
        have h11 : (0 : ℤ) ≤ Nat.choose c1 2 := by positivity
        have h12 : (0 : ℤ) ≤ (c1 : ℤ) * c2 := by positivity
        have h13 : (0 : ℤ) ≤ (c1 : ℤ) * c3 := by positivity
        have h14 : (0 : ℤ) ≤ (c1 : ℤ) * c4 := by positivity
        have h15 : (0 : ℤ) ≤ (c1 : ℤ) * c5 := by positivity
        have h22 : (0 : ℤ) ≤ Nat.choose c2 2 := by positivity
        have h23 : (0 : ℤ) ≤ (c2 : ℤ) * c3 := by positivity
        linarith only [hpair105, h00, h01, h02, h03, h04, h05, h06, h11, h12, h13, h14, h15, h22, h23]
    have hA3 : 0 ≤ A3 ∧ A3 ≤ 455000 := by
      dsimp [A3]
      constructor
      · positivity
      · have t0 : (0 : ℤ) ≤ Nat.choose c0 3 := by positivity
        have t1 : (0 : ℤ) ≤ (Nat.choose c0 2 : ℤ) * c1 := by positivity
        have t2 : (0 : ℤ) ≤ (Nat.choose c0 2 : ℤ) * c2 := by positivity
        have t3 : (0 : ℤ) ≤ (Nat.choose c0 2 : ℤ) * c3 := by positivity
        have t4 : (0 : ℤ) ≤ (Nat.choose c0 2 : ℤ) * c4 := by positivity
        have t5 : (0 : ℤ) ≤ (c0 : ℤ) * (Nat.choose c1 2 : ℤ) := by positivity
        have t6 : (0 : ℤ) ≤ (c0 : ℤ) * c1 * c2 := by positivity
        have t7 : (0 : ℤ) ≤ (c0 : ℤ) * c1 * c3 := by positivity
        have t8 : (0 : ℤ) ≤ (c0 : ℤ) * (Nat.choose c2 2 : ℤ) := by positivity
        have t9 : (0 : ℤ) ≤ Nat.choose c1 3 := by positivity
        have t10 : (0 : ℤ) ≤ (Nat.choose c1 2 : ℤ) * c2 := by positivity
        linarith only [htrip455, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
    rw [abs_le]
    change -576000 ≤ A0 - A1 + A2 - A3 ∧ A0 - A1 + A2 - A3 ≤ 576000
    constructor <;> linarith only [hA0.1, hA0.2, hA1.1, hA1.2, hA2.1, hA2.2, hA3.1, hA3.2]
  exact_mod_cast hint

theorem shiftedCand_mem_bounds {N d a m : ℕ} (hN : 4 ≤ N) (hm : m ∈ shiftedCand N d a) :
    2 ≤ m ∧ m ≤ N - 2 ∧ m < N := by
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  omega

private lemma coprime_of_modEq_core {a b n : ℕ} (h : a ≡ b [MOD n])
    (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  change a % n = b % n at h
  change a.gcd n = 1
  rw [Nat.gcd_comm a n, Nat.gcd_rec n a, h, ← Nat.gcd_rec n b, Nat.gcd_comm n b]
  exact hb

theorem shiftedCand_coprime_mul {N d a m : ℕ}
    (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) (hcop2 : Nat.Coprime (N - a) d)
    (hm : m ∈ shiftedCand N d a) :
    Nat.Coprime m (N * d) := by
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpP, hpmod, hpndvd⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hp2, hpN2⟩
  have hcopN : Nat.Coprime (N - p) N := by
    have h1 : Nat.Coprime p N := hpP.coprime_iff_not_dvd.mpr hpndvd
    have hsub : N - p + p = N := Nat.sub_add_cancel (by omega)
    rw [Nat.coprime_iff_gcd_eq_one] at h1 ⊢
    have hgcd : Nat.gcd (N - p) N = Nat.gcd (N - p) p := by
      conv_lhs => arg 2; rw [← hsub]
      exact Nat.gcd_self_add_right (N - p) p
    have hgcd2 : Nat.gcd p N = Nat.gcd p (N - p) := by
      conv_lhs => arg 2; rw [← hsub]
      exact Nat.gcd_add_self_right p (N - p)
    rw [hgcd, Nat.gcd_comm, ← hgcd2, h1]
  have hcopd : Nat.Coprime (N - p) d := by
    have hmodEq : N - p ≡ N - a [MOD d] := by
      have haN : a ≤ N := by omega
      have hpN : p ≤ N := by omega
      have hpa : p ≡ a [MOD d] := by
        change p % d = a % d
        rw [Nat.mod_eq_of_lt ha]
        exact hpmod
      have hadd : (N - p) + p ≡ (N - a) + a [MOD d] := by
        rw [Nat.sub_add_cancel hpN, Nat.sub_add_cancel haN]
      exact Nat.ModEq.add_right_cancel hpa hadd
    exact coprime_of_modEq_core hmodEq hcop2
  exact hcopN.mul_right hcopd

theorem mem_roughCand_iff_sifted {N d a m : ℕ}
    (hEven : Even N) (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) (hcop2 : Nat.Coprime (N - a) d) :
    m ∈ roughCand N d a ↔
      m ∈ shiftedCand N d a ∧ ∀ q ∈ siftPrimes N d ((N : ℝ) ^ t0), ¬ q ∣ m := by
  constructor
  · intro hm
    rcases Finset.mem_filter.mp hm with ⟨hsh, hrough⟩
    refine ⟨hsh, fun q hq hqm => ?_⟩
    rcases Finset.mem_filter.mp hq with ⟨hqlt, hqP, _, _⟩
    have hm0 : m ≠ 0 := by have := (shiftedCand_mem_bounds hN hsh).1; omega
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqm, hm0⟩
    have hge := hrough q hqmem
    have hlt : (q : ℝ) < (N : ℝ) ^ t0 := Nat.lt_ceil.mp (Finset.mem_range.mp hqlt)
    linarith
  · rintro ⟨hsh, hsift⟩
    refine Finset.mem_filter.mpr ⟨hsh, fun q hq => ?_⟩
    rcases Nat.mem_primeFactors.mp hq with ⟨hqP, hqm, _⟩
    have hcop := shiftedCand_coprime_mul hN hdN ha hcop2 hsh
    have hqndvd : ¬ q ∣ N * d := by
      intro hdvd
      have hg : q ∣ Nat.gcd m (N * d) := Nat.dvd_gcd hqm hdvd
      rw [hcop.gcd_eq_one] at hg
      exact hqP.not_dvd_one hg
    have h2dvdN : 2 ∣ N := even_iff_two_dvd.mp hEven
    have hqgt2 : 2 < q := by
      have hq2 := hqP.two_le
      have hqne2 : q ≠ 2 := fun h2 => hqndvd (h2 ▸ dvd_mul_of_dvd_left h2dvdN d)
      omega
    by_contra hlt
    push Not at hlt
    have hqmem : q ∈ siftPrimes N d ((N : ℝ) ^ t0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hqP, hqgt2, hqndvd⟩
    exact hsift q hqmem hqm

theorem primeFactors_card_le_15_of_roughCand {N d a m : ℕ} (hN : 4 ≤ N)
    (hm : m ∈ roughCand N d a) :
    m.primeFactors.card ≤ 15 := by
  rcases Finset.mem_filter.mp hm with ⟨hsh, hrough⟩
  have hbd := shiftedCand_mem_bounds hN hsh
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdvd : (∏ q ∈ m.primeFactors, q) ∣ m := Nat.prod_primeFactors_dvd m
  have hle_m : (∏ q ∈ m.primeFactors, q) ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hprod_lt : (∏ q ∈ m.primeFactors, (q : ℝ)) < (N : ℝ) := by
    have hcast : (∏ q ∈ m.primeFactors, (q : ℝ)) ≤ (m : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hle_m
    have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2.2
    linarith
  have hpow_le : ((N : ℝ) ^ t0) ^ m.primeFactors.card ≤ ∏ q ∈ m.primeFactors, (q : ℝ) := by
    calc ((N : ℝ) ^ t0) ^ m.primeFactors.card
        = ∏ _q ∈ m.primeFactors, (N : ℝ) ^ t0 := by simp
      _ ≤ ∏ q ∈ m.primeFactors, (q : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hNpos.le _) (fun q hq => hrough q hq)
  by_contra hgt
  have h16 : (16 : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast (by omega : 16 ≤ m.primeFactors.card)
  have hexp : (1 : ℝ) ≤ t0 * (m.primeFactors.card : ℝ) := by
    unfold t0
    linarith
  have hNle : (N : ℝ) ≤ ((N : ℝ) ^ t0) ^ m.primeFactors.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ (t0 * (m.primeFactors.card : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1.le hexp
  linarith

private lemma prod_primeFactors_eq_of_squarefree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod] at hfac
  have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
  rw [hsupp] at hfac
  have hpow1 : ∀ q ∈ m.primeFactors, q ^ (m.factorization q) = q := by
    intro q hq
    have hle1 : m.factorization q ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
    have hge1 : 1 ≤ m.factorization q := by
      have hmem : q ∈ m.factorization.support := hsupp.symm ▸ hq
      have hne0 : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have heq1 : m.factorization q = 1 := le_antisymm hle1 hge1
    rw [heq1, pow_one]
  calc ∏ q ∈ m.primeFactors, q
      = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := Finset.prod_congr rfl fun q hq => (hpow1 q hq).symm
    _ = m := hfac

private lemma prime_or_semiprime_of_squarefree_card_le_two {m : ℕ}
    (hm2 : 2 ≤ m) (hsq : Squarefree m) (hcard : m.primeFactors.card ≤ 2) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r := by
  have hm0 : m ≠ 0 := by omega
  have hprod := prod_primeFactors_eq_of_squarefree hm0 hsq
  have hc0 : m.primeFactors.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    omega
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
  rcases hcases with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨q, hq⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hq ▸ Finset.mem_singleton_self q)
    rw [hq, Finset.prod_singleton] at hprod
    exact Or.inl (hprod ▸ hqP)
  · rcases Finset.card_eq_two.mp h2 with ⟨q, r, hqr, hset⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self q {r})
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors
      (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
    rw [hset, Finset.prod_pair hqr] at hprod
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · exact Or.inr ⟨q, r, hqP, hrP, hlt, hprod.symm⟩
    · exact Or.inr ⟨r, q, hrP, hqP, hgt, by rw [mul_comm]; exact hprod.symm⟩

theorem pointwise_chen_weight_ineq {N d a : ℕ}
    (hEven : Even N) (hN : 4 ≤ N) (hd1 : 1 ≤ d) (hd30 : d ^ 30 ≤ N)
    (ha : a < d) (hcop1 : Nat.Coprime a d) (hcop2 : Nat.Coprime (N - a) d) :
    (∑ m ∈ roughCand N d a, weightW (occVec N m))
      - (∑ m ∈ roughSqfreeGe3Cand N d a, max (weightW (occVec N m)) 0)
      - 576 * ((roughNonSqfreeCand N d a).card : ℝ)
      ≤ 2 * (goodCount N d a : ℝ) := by
  have _ := hEven
  have _ := hd1
  have _ := hd30
  have _ := ha
  have _ := hcop1
  have _ := hcop2
  classical
  let R := roughCand N d a
  let S_sq := R.filter Squarefree
  let S_nsq := roughNonSqfreeCand N d a
  let S_good := S_sq.filter (fun m => m.primeFactors.card ≤ 2)
  let S_ge3 := roughSqfreeGe3Cand N d a
  have hsplit1 : ∑ m ∈ R, weightW (occVec N m) =
      (∑ m ∈ S_sq, weightW (occVec N m)) + ∑ m ∈ S_nsq, weightW (occVec N m) := by
    exact (Finset.sum_filter_add_sum_filter_not R Squarefree (fun m => weightW (occVec N m))).symm
  have hS_ge3_eq : S_ge3 = S_sq.filter (fun m => ¬ m.primeFactors.card ≤ 2) := by
    ext m
    simp only [S_ge3, roughSqfreeGe3Cand, S_sq, R, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hsq, h3⟩; exact ⟨⟨hm, hsq⟩, by omega⟩
    · rintro ⟨⟨hm, hsq⟩, hnot⟩; exact ⟨hm, hsq, by omega⟩
  have hsplit2 : ∑ m ∈ S_sq, weightW (occVec N m) =
      (∑ m ∈ S_good, weightW (occVec N m)) + ∑ m ∈ S_ge3, weightW (occVec N m) := by
    rw [hS_ge3_eq]
    exact (Finset.sum_filter_add_sum_filter_not S_sq (fun m => m.primeFactors.card ≤ 2)
      (fun m => weightW (occVec N m))).symm
  have hge3_le : ∑ m ∈ S_ge3, weightW (occVec N m) ≤
      ∑ m ∈ S_ge3, max (weightW (occVec N m)) 0 :=
    Finset.sum_le_sum fun m _ => le_max_left _ _
  have hnsq_le : ∑ m ∈ S_nsq, weightW (occVec N m) ≤ 576 * (S_nsq.card : ℝ) := by
    calc ∑ m ∈ S_nsq, weightW (occVec N m)
        ≤ ∑ _m ∈ S_nsq, (576 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmR : m ∈ R := (Finset.mem_filter.mp hm).1
          have hlen : (occVec N m).length ≤ 15 := by
            rw [occVec_length]
            exact primeFactors_card_le_15_of_roughCand hN hmR
          exact (le_abs_self _).trans (abs_weightW_le_576 hlen)
      _ = 576 * (S_nsq.card : ℝ) := by simp [mul_comm]
  have hgood_sum_le : ∑ m ∈ S_good, weightW (occVec N m) ≤ 2 * (S_good.card : ℝ) := by
    calc ∑ m ∈ S_good, weightW (occVec N m)
        ≤ ∑ _m ∈ S_good, (2 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hcard : m.primeFactors.card ≤ 2 := (Finset.mem_filter.mp hm).2
          have hlen : (occVec N m).length ≤ 2 := by rwa [occVec_length]
          exact weightW_le_two_of_le_two_factors hlen
      _ = 2 * (S_good.card : ℝ) := by simp [mul_comm]
  have hcard_le : S_good.card ≤ goodCount N d a := by
    unfold goodCount
    refine Finset.card_le_card_of_injOn (fun m => N - m) ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_sq, hcard2⟩
      rcases Finset.mem_filter.mp hm_sq with ⟨hmR, hsq⟩
      have hmsh : m ∈ shiftedCand N d a := (Finset.mem_filter.mp hmR).1
      rcases Finset.mem_image.mp hmsh with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpP, hpmod, _⟩
      have hpbd := Finset.mem_Icc.mp hpIcc
      have hNm : N - (N - p) = p := Nat.sub_sub_self (by omega)
      dsimp only
      rw [hNm]
      refine Finset.mem_filter.mpr ⟨hpIcc, hpP, hpmod, ?_⟩
      exact prime_or_semiprime_of_squarefree_card_le_two (by omega) hsq hcard2
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ ≤ N := by
        have hmR : m₁ ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
        exact (shiftedCand_mem_bounds hN (Finset.mem_filter.mp hmR).1).2.2.le
      have h2 : m₂ ≤ N := by
        have hmR : m₂ ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
        exact (shiftedCand_mem_bounds hN (Finset.mem_filter.mp hmR).1).2.2.le
      dsimp only at heq
      omega
  have hcard_leR : (S_good.card : ℝ) ≤ (goodCount N d a : ℝ) := by exact_mod_cast hcard_le
  linarith

/-! ### 4. Switching occupancy enumeration characterization -/

private lemma cutsNat_getD_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 9) :
    cutsNat.getD i 1000 ≤ cutsNat.getD j 1000 := by
  interval_cases j <;> interval_cases i <;> first | omega | decide

private lemma genOccsAux_mem_iff :
    ∀ (m j lo hi : ℕ) (acc v : List ℕ),
      v ∈ genOccsAux m j lo hi acc ↔
        ∃ tail : List ℕ,
          v = acc.reverse ++ tail ∧
          tail.length = m ∧
          (∀ x ∈ tail, j ≤ x ∧ x < 9) ∧
          tail.Pairwise (· ≤ ·) ∧
          lo + (tail.map (fun i => cutsNat.getD i 1000)).sum < 1000 ∧
          1000 < hi + (tail.map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
  intro m
  induction m with
  | zero =>
    intro j lo hi acc v
    simp only [genOccsAux]
    constructor
    · intro hv
      split_ifs at hv with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton] at hv
        exact ⟨[], by simp [hv], rfl, by simp, List.Pairwise.nil, by simpa using hcond.1, by simpa using hcond.2⟩
      · simp at hv
    · rintro ⟨tail, hv, hlen, _, _, hlo, hhi⟩
      have hnil : tail = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [List.map_nil, List.sum_nil, add_zero] at hlo hhi
      simp [hv, hlo, hhi]
  | succ m ih =>
    intro j lo hi acc v
    simp only [genOccsAux, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨t, ht, hv⟩
      split_ifs at hv with hprune
      · rw [ih] at hv
        rcases hv with ⟨tail, hv, hlen, hbd, hpw, hlo, hhi⟩
        refine ⟨(j + t) :: tail, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hv
        · simp [hlen]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hbd x hx'; omega
        · refine List.pairwise_cons.mpr ⟨fun x hx => (hbd x hx).1, hpw⟩
        · simpa [List.map_cons, List.sum_cons, add_assoc] using hlo
        · simpa [List.map_cons, List.sum_cons, add_assoc] using hhi
      · simp at hv
    · rintro ⟨tail, hv, hlen, hbd, hpw, hlo, hhi⟩
      cases tail with
      | nil => simp at hlen
      | cons i rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hi_bd := hbd i List.mem_cons_self
        have hpw_c := List.pairwise_cons.mp hpw
        have hrest_bd : ∀ x ∈ rest, i ≤ x ∧ x < 9 := fun x hx =>
          ⟨hpw_c.1 x hx, (hbd x (List.mem_cons_of_mem i hx)).2⟩
        have hprune : lo + (m + 1) * cutsNat.getD i 1000 < 1000 := by
          have hsum_ge : m * cutsNat.getD i 1000 ≤ (rest.map (fun x => cutsNat.getD x 1000)).sum := by
            have hle : ∀ x ∈ rest, cutsNat.getD i 1000 ≤ cutsNat.getD x 1000 := fun x hx =>
              cutsNat_getD_mono (hrest_bd x hx).1 (hrest_bd x hx).2
            have hgen : ∀ (l : List ℕ), (∀ x ∈ l, cutsNat.getD i 1000 ≤ cutsNat.getD x 1000) →
                l.length * cutsNat.getD i 1000 ≤ (l.map (fun x => cutsNat.getD x 1000)).sum := by
              intro l
              induction l with
              | nil => simp
              | cons y ys ihl =>
                intro hy
                simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
                have h1 := hy y List.mem_cons_self
                have h2 := ihl fun x hx => hy x (List.mem_cons_of_mem y hx)
                omega
            simpa [hlen] using hgen rest hle
          simp only [List.map_cons, List.sum_cons] at hlo
          have : (m + 1) * cutsNat.getD i 1000 = cutsNat.getD i 1000 + m * cutsNat.getD i 1000 := by
            ring
          omega
        refine ⟨i - j, by omega, ?_⟩
        have hij : j + (i - j) = i := by omega
        simp only [hij, hprune, ↓reduceIte]
        rw [ih]
        refine ⟨rest, ?_, hlen, hrest_bd, hpw_c.2, ?_, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hv
        · simpa [List.map_cons, List.sum_cons, add_assoc] using hlo
        · simpa [List.map_cons, List.sum_cons, add_assoc] using hhi

theorem mem_switchOccsOfRank_iff (k : ℕ) (v : List ℕ) :
    v ∈ switchOccsOfRank k ↔
      v.length = k ∧
      (∀ x ∈ v, x < 9) ∧
      v.Pairwise (· ≤ ·) ∧
      (v.map (fun i => cutsNat.getD i 1000)).sum < 1000 ∧
      1000 < (v.map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
  unfold switchOccsOfRank
  rw [genOccsAux_mem_iff]
  constructor
  · rintro ⟨tail, hv, hlen, hbd, hpw, hlo, hhi⟩
    simp only [List.reverse_nil, List.nil_append] at hv
    subst hv
    exact ⟨hlen, fun x hx => (hbd x hx).2, hpw, by simpa using hlo, by simpa using hhi⟩
  · rintro ⟨hlen, hbd, hpw, hlo, hhi⟩
    exact ⟨v, by simp, hlen, fun x hx => ⟨Nat.zero_le x, hbd x hx⟩, hpw, by simpa using hlo, by simpa using hhi⟩

private lemma genOccsAux_nodup :
    ∀ (m j lo hi : ℕ) (acc : List ℕ), (genOccsAux m j lo hi acc).Nodup := by
  intro m
  induction m with
  | zero =>
    intro j lo hi acc
    simp only [genOccsAux]
    split_ifs <;> simp
  | succ m ih =>
    intro j lo hi acc
    simp only [genOccsAux]
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · split_ifs
      · exact ih _ _ _ _
      · simp
    · refine (List.nodup_range (n := 9 - j)).imp ?_
      intro t₁ t₂ hne v hv₁ hv₂
      dsimp only at hv₁ hv₂
      split_ifs at hv₁ with h1
      · split_ifs at hv₂ with h2
        · rw [genOccsAux_mem_iff] at hv₁ hv₂
          rcases hv₁ with ⟨tail₁, heq₁, _, _, _, _, _⟩
          rcases hv₂ with ⟨tail₂, heq₂, _, _, _, _, _⟩
          have hcat : acc.reverse ++ ((j + t₁) :: tail₁) = acc.reverse ++ ((j + t₂) :: tail₂) := by
            simpa [List.reverse_cons, List.append_assoc] using heq₁.symm.trans heq₂
          have htail := List.append_cancel_left hcat
          have hhd := List.cons.inj htail
          omega
        · simp at hv₂
      · simp at hv₁

theorem switchOccsOfRank_nodup (k : ℕ) : (switchOccsOfRank k).Nodup :=
  genOccsAux_nodup k 0 0 0 []

theorem allSwitchOccs_nodup : allSwitchOccs.Nodup := by
  unfold allSwitchOccs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => switchOccsOfRank_nodup (3 + i), ?_⟩
  refine (List.nodup_range (n := 13)).imp ?_
  intro i₁ i₂ hne v hv₁ hv₂
  rw [mem_switchOccsOfRank_iff] at hv₁ hv₂
  omega

theorem mem_allSwitchOccs_iff (v : List ℕ) :
    v ∈ allSwitchOccs ↔
      3 ≤ v.length ∧ v.length ≤ 15 ∧
      (∀ x ∈ v, x < 9) ∧
      v.Pairwise (· ≤ ·) ∧
      (v.map (fun i => cutsNat.getD i 1000)).sum < 1000 ∧
      1000 < (v.map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
  unfold allSwitchOccs
  simp only [List.mem_flatMap, List.mem_range, mem_switchOccsOfRank_iff]
  constructor
  · rintro ⟨i, hi, hlen, hbd, hpw, hlo, hhi⟩
    exact ⟨by omega, by omega, hbd, hpw, hlo, hhi⟩
  · rintro ⟨h3, h15, hbd, hpw, hlo, hhi⟩
    exact ⟨v.length - 3, by omega, by omega, hbd, hpw, hlo, hhi⟩

end ChenCore
end SphMS

namespace SphMS
/-!
# Combinatorial Rosser–Iwaniec Sieve Weights (`β = 2`)

Formalizes the combinatorial Rosser–Iwaniec upper and lower sieve weights (`DPlus`, `DMinus`)
for `β = 2` (linear-sieve / switching-compatible exponent `3` in `p_1 ⋯ p_m · p_m^2 < D`)
and proves their product bounds `DPlus_prod_lt` and `DMinus_prod_lt`.
-/

namespace BuchstabSwitching

noncomputable section

/-! ### 1. Combinatorial Rosser–Iwaniec Weights (`β = 2`) -/

/-- Elements of `S` listed in descending order. -/
def descPrimes (S : Finset ℕ) : List ℕ := S.sort (· ≥ ·)

/-- Recursive Rosser–Iwaniec (`β = 2`) truncation predicate on a descending list of integers.
When `parity = true`, the current head element `p` (at 0-based index `i` with `acc = ∏_{j < i} p_j`)
must satisfy `acc * p^3 < D` before flipping parity for the tail. -/
def riCond (parity : Bool) (D : ℝ) : ℝ → List ℕ → Prop
  | _, [] => True
  | acc, p :: L =>
      if parity then acc * (p : ℝ) ^ 3 < D ∧ riCond false D (acc * (p : ℝ)) L
      else riCond true D (acc * (p : ℝ)) L

/-- Rosser–Iwaniec upper-bound sieve support `D⁺(D)` (`β = 2`):
at every 0-based even index `i` (`i = 0, 2, 4, ...`), `(∏_{j ≤ i} p_j) * p_i^2 < D`. -/
def DPlus (D : ℝ) (S : Finset ℕ) : Prop := riCond true D 1 (descPrimes S)

/-- Rosser–Iwaniec lower-bound sieve support `D⁻(D)` (`β = 2`):
at every 0-based odd index `i` (`i = 1, 3, 5, ...`), `(∏_{j ≤ i} p_j) * p_i^2 < D`. -/
def DMinus (D : ℝ) (S : Finset ℕ) : Prop := riCond false D 1 (descPrimes S)

noncomputable instance instDecidablePredDPlus (D : ℝ) : DecidablePred (DPlus D) :=
  Classical.decPred _

noncomputable instance instDecidablePredDMinus (D : ℝ) : DecidablePred (DMinus D) :=
  Classical.decPred _

lemma prod_range_cons_getD (p : ℕ) (L : List ℕ) (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), ((p :: L).getD j 0 : ℝ)) =
      (p : ℝ) * ∏ j ∈ Finset.range m, (L.getD j 0 : ℝ) := by
  rw [Finset.prod_range_succ']
  simp [mul_comm]

lemma riCond_iff_forall (b : Bool) (D acc : ℝ) (L : List ℕ) :
    riCond b D acc L ↔
      ∀ (i : ℕ), i < L.length →
        (if b then i % 2 = 0 else i % 2 = 1) →
          acc * (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 < D := by
  induction L generalizing b acc with
  | nil =>
      simp [riCond]
  | cons p L ih =>
      constructor
      · intro h i hi hpar
        cases i with
        | zero =>
            cases b
            · simp at hpar
            · simp only [riCond, ↓reduceIte] at h
              simpa [Finset.prod_range_one, List.getD_cons_zero, mul_assoc, pow_succ] using h.1
        | succ i' =>
            have hi' : i' < L.length := Nat.lt_of_succ_lt_succ hi
            have htail : riCond (!b) D (acc * (p : ℝ)) L := by
              cases b <;> simp only [riCond, ↓reduceIte] at h
              · exact h
              · exact h.2
            have hrec := (ih (!b) (acc * (p : ℝ))).mp htail i' hi'
            have hpar' : if (!b) then i' % 2 = 0 else i' % 2 = 1 := by
              cases b <;> simp at hpar ⊢ <;> omega
            have hlt := hrec hpar'
            rw [prod_range_cons_getD, List.getD_cons_succ]
            simpa [mul_assoc] using hlt
      · intro h
        cases b
        · simp only [riCond]
          refine (ih true (acc * (p : ℝ))).mpr fun i' hi' hpar' => ?_
          have hi : i' + 1 < (p :: L).length := Nat.succ_lt_succ hi'
          have hpar : (i' + 1) % 2 = 1 := by simp at hpar'; omega
          have hlt := h (i' + 1) hi hpar
          rw [prod_range_cons_getD, List.getD_cons_succ] at hlt
          simpa [mul_assoc] using hlt
        · simp only [riCond, ↓reduceIte]
          constructor
          · have h0 := h 0 (by simp) (by simp)
            simpa [Finset.prod_range_one, List.getD_cons_zero, mul_assoc, pow_succ] using h0
          · refine (ih false (acc * (p : ℝ))).mpr fun i' hi' hpar' => ?_
            have hi : i' + 1 < (p :: L).length := Nat.succ_lt_succ hi'
            have hpar : (i' + 1) % 2 = 0 := by simp at hpar'; omega
            have hlt := h (i' + 1) hi hpar
            rw [prod_range_cons_getD, List.getD_cons_succ] at hlt
            simpa [mul_assoc] using hlt

lemma DPlus_iff_forall (D : ℝ) (S : Finset ℕ) :
    DPlus D S ↔
      ∀ (i : ℕ), i < (descPrimes S).length → i % 2 = 0 →
        (∏ j ∈ Finset.range (i + 1), ((descPrimes S).getD j 0 : ℝ)) *
          ((descPrimes S).getD i 0 : ℝ) ^ 2 < D := by
  simpa [DPlus] using riCond_iff_forall true D 1 (descPrimes S)

lemma DMinus_iff_forall (D : ℝ) (S : Finset ℕ) :
    DMinus D S ↔
      ∀ (i : ℕ), i < (descPrimes S).length → i % 2 = 1 →
        (∏ j ∈ Finset.range (i + 1), ((descPrimes S).getD j 0 : ℝ)) *
          ((descPrimes S).getD i 0 : ℝ) ^ 2 < D := by
  simpa [DMinus] using riCond_iff_forall false D 1 (descPrimes S)

lemma riCond_mul (b : Bool) (D c acc : ℝ) (hc : 0 < c) (L : List ℕ) :
    riCond b D (c * acc) L ↔ riCond b (D / c) acc L := by
  induction L generalizing b acc with
  | nil => simp [riCond]
  | cons p L ih =>
      cases b <;> simp only [riCond, ↓reduceIte]
      · simpa [mul_assoc] using ih true (acc * (p : ℝ))
      · constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(lt_div_iff₀ hc).mpr ?_, ?_⟩
          · linarith [show c * acc * (p : ℝ) ^ 3 = acc * (p : ℝ) ^ 3 * c by ring]
          · exact (ih false (acc * (p : ℝ))).mp (by simpa [mul_assoc] using h2)
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · have h1' := (lt_div_iff₀ hc).mp h1
            linarith [show c * acc * (p : ℝ) ^ 3 = acc * (p : ℝ) ^ 3 * c by ring]
          · simpa [mul_assoc] using (ih false (acc * (p : ℝ))).mpr h2

lemma descPrimes_empty : descPrimes ∅ = [] := by
  simp [descPrimes]

lemma descPrimes_singleton (p : ℕ) : descPrimes {p} = [p] := by
  simp [descPrimes]

lemma descPrimes_insert {p : ℕ} {S : Finset ℕ} (hp_gt : ∀ q ∈ S, q < p) :
    descPrimes (insert p S) = p :: descPrimes S := by
  have hp_ge : ∀ q ∈ S, p ≥ q := fun q hq => le_of_lt (hp_gt q hq)
  have hp_nmem : p ∉ S := fun h => Nat.lt_irrefl p (hp_gt p h)
  exact Finset.sort_insert (· ≥ ·) hp_ge hp_nmem

lemma DPlus_empty (D : ℝ) : DPlus D ∅ := by
  simp [DPlus, descPrimes, riCond]

lemma DMinus_empty (D : ℝ) : DMinus D ∅ := by
  simp [DMinus, descPrimes, riCond]

lemma DPlus_insert {D : ℝ} {p : ℕ} {S : Finset ℕ}
    (hp_pos : 0 < p) (hp_gt : ∀ q ∈ S, q < p) :
    DPlus D (insert p S) ↔ (p : ℝ) ^ 3 < D ∧ DMinus (D / (p : ℝ)) S := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  rw [DPlus, descPrimes_insert hp_gt, riCond]
  simp only [↓reduceIte, one_mul]
  have hsc := riCond_mul false D (p : ℝ) 1 hp_real (descPrimes S)
  simpa [mul_one, DMinus] using and_congr_right fun _ => hsc

lemma DMinus_insert {D : ℝ} {p : ℕ} {S : Finset ℕ}
    (hp_pos : 0 < p) (hp_gt : ∀ q ∈ S, q < p) :
    DMinus D (insert p S) ↔ DPlus (D / (p : ℝ)) S := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  rw [DMinus, descPrimes_insert hp_gt, riCond]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  have hsc := riCond_mul true D (p : ℝ) 1 hp_real (descPrimes S)
  simpa [mul_one, DPlus] using hsc

private lemma list_prod_range_eq_map_prod (L : List ℕ) :
    (∏ j ∈ Finset.range L.length, (L.getD j 0 : ℝ)) = (L.map (fun p : ℕ => (p : ℝ))).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.length_cons, prod_range_cons_getD, ih]
      simp

private lemma prod_descPrimes_range (S : Finset ℕ) :
    (∏ j ∈ Finset.range (descPrimes S).length, ((descPrimes S).getD j 0 : ℝ)) =
      ∏ p ∈ S, (p : ℝ) := by
  rw [list_prod_range_eq_map_prod]
  have hperm : List.Perm (descPrimes S) S.toList := Finset.sort_perm_toList S (· ≥ ·)
  rw [(hperm.map (fun p : ℕ => (p : ℝ))).prod_eq]
  change (S.toList.map (fun p : ℕ => (p : ℝ))).prod = (S.val.map (fun p : ℕ => (p : ℝ))).prod
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma getD_eq_getElem {L : List ℕ} {k : ℕ} (hk : k < L.length) :
    L.getD k 0 = L[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private lemma descPrimes_ge_last_two {S : Finset ℕ} (hcard : 2 ≤ (descPrimes S).length) :
    (descPrimes S).getD ((descPrimes S).length - 1) 0 ≤
      (descPrimes S).getD ((descPrimes S).length - 2) 0 := by
  have hpair : (descPrimes S).Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have h1 : (descPrimes S).length - 1 < (descPrimes S).length := by omega
  have h2 : (descPrimes S).length - 2 < (descPrimes S).length := by omega
  rw [getD_eq_getElem h1, getD_eq_getElem h2]
  exact hpair.rel_get_of_lt (by omega : (descPrimes S).length - 2 < (descPrimes S).length - 1)

private lemma prod_lt_of_prefix_bound {D : ℝ} {S : Finset ℕ}
    (_hD : 1 < D) (hpos : ∀ p ∈ S, 1 ≤ p)
    (hi_bound : ∃ i < (descPrimes S).length,
      (descPrimes S).length - 2 ≤ i ∧
      (∏ j ∈ Finset.range (i + 1), ((descPrimes S).getD j 0 : ℝ)) *
        ((descPrimes S).getD i 0 : ℝ) ^ 2 < D) :
    (∏ p ∈ S, (p : ℝ)) < D := by
  rcases hi_bound with ⟨i, hi_lt, hi_ge, hlt⟩
  set L := descPrimes S
  have hL_ge1 : ∀ k (hk : k < L.length), (1 : ℝ) ≤ (L.getD k 0 : ℝ) := by
    intro k hk
    rw [getD_eq_getElem hk]
    have hk_mem : L[k] ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hk)
    exact Nat.one_le_cast.mpr (hpos L[k] hk_mem)
  have hLi_ge1 : (1 : ℝ) ≤ (L.getD i 0 : ℝ) := hL_ge1 i hi_lt
  have hprod_nonneg : ∀ m : ℕ, 0 ≤ ∏ j ∈ Finset.range m, (L.getD j 0 : ℝ) := by
    intro m
    exact Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
  rw [← prod_descPrimes_range S]
  by_cases hlast : i = L.length - 1
  · subst hlast
    have hi1 : L.length - 1 + 1 = L.length := Nat.sub_add_cancel (by omega)
    rw [hi1] at hlt
    have hsq : (1 : ℝ) ≤ (L.getD (L.length - 1) 0 : ℝ) ^ 2 := by nlinarith
    have hle : (∏ j ∈ Finset.range L.length, (L.getD j 0 : ℝ)) ≤
        (∏ j ∈ Finset.range L.length, (L.getD j 0 : ℝ)) *
          (L.getD (L.length - 1) 0 : ℝ) ^ 2 :=
      le_mul_of_one_le_right (hprod_nonneg L.length) hsq
    exact lt_of_le_of_lt hle hlt
  · have hlen2 : 2 ≤ L.length := by omega
    have hi_eq : i = L.length - 2 := by omega
    subst hi_eq
    have hi1 : L.length - 2 + 1 = L.length - 1 := by omega
    rw [hi1] at hlt
    have hstep : (∏ j ∈ Finset.range L.length, (L.getD j 0 : ℝ)) =
        (∏ j ∈ Finset.range (L.length - 1), (L.getD j 0 : ℝ)) *
          (L.getD (L.length - 1) 0 : ℝ) := by
      conv_lhs => rw [show L.length = (L.length - 1) + 1 by omega, Finset.prod_range_succ]
    rw [hstep]
    have hmono : (L.getD (L.length - 1) 0 : ℝ) ≤ (L.getD (L.length - 2) 0 : ℝ) :=
      Nat.cast_le.mpr (descPrimes_ge_last_two hlen2)
    have hL2_ge1 : (1 : ℝ) ≤ (L.getD (L.length - 2) 0 : ℝ) := hL_ge1 (L.length - 2) (by omega)
    have hsq : (L.getD (L.length - 1) 0 : ℝ) ≤ (L.getD (L.length - 2) 0 : ℝ) ^ 2 := by
      nlinarith
    have hle : (∏ j ∈ Finset.range (L.length - 1), (L.getD j 0 : ℝ)) *
          (L.getD (L.length - 1) 0 : ℝ) ≤
        (∏ j ∈ Finset.range (L.length - 1), (L.getD j 0 : ℝ)) *
          (L.getD (L.length - 2) 0 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (hprod_nonneg (L.length - 1))
    exact lt_of_le_of_lt hle hlt

/-- Every `S ∈ DPlus D` (with `1 < D`) satisfies `∏_{p ∈ S} p < D`. -/
theorem DPlus_prod_lt (D : ℝ) (S : Finset ℕ) (hD : 1 < D) (hS : DPlus D S) :
    (∏ p ∈ S, (p : ℝ)) < D := by
  by_cases h0 : 0 ∈ S
  · have hzero : (∏ p ∈ S, (p : ℝ)) = 0 :=
      Finset.prod_eq_zero h0 (by simp)
    linarith
  · have hpos : ∀ p ∈ S, 1 ≤ p := fun p hp => Nat.pos_of_ne_zero fun h => h0 (h ▸ hp)
    by_cases hne : S = ∅
    · subst hne; simpa using hD
    · have hlen_pos : 0 < (descPrimes S).length := by
        rw [descPrimes, Finset.length_sort]
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hall := (DPlus_iff_forall D S).mp hS
      refine prod_lt_of_prefix_bound hD hpos ?_
      by_cases hpar : ((descPrimes S).length - 1) % 2 = 0
      · exact ⟨(descPrimes S).length - 1, by omega, by omega, hall _ (by omega) hpar⟩
      · have hlen2 : 2 ≤ (descPrimes S).length := by omega
        have hpar2 : ((descPrimes S).length - 2) % 2 = 0 := by omega
        exact ⟨(descPrimes S).length - 2, by omega, le_rfl, hall _ (by omega) hpar2⟩

/-- Every `S ∈ DMinus D` with `S.card ≠ 1` (and `1 < D`) satisfies `∏_{p ∈ S} p < D`. -/
theorem DMinus_prod_lt_of_card_ne_one (D : ℝ) (S : Finset ℕ) (hD : 1 < D)
    (hcard : S.card ≠ 1) (hS : DMinus D S) :
    (∏ p ∈ S, (p : ℝ)) < D := by
  by_cases h0 : 0 ∈ S
  · have hzero : (∏ p ∈ S, (p : ℝ)) = 0 :=
      Finset.prod_eq_zero h0 (by simp)
    linarith
  · have hpos : ∀ p ∈ S, 1 ≤ p := fun p hp => Nat.pos_of_ne_zero fun h => h0 (h ▸ hp)
    by_cases hne : S = ∅
    · subst hne; simpa using hD
    · have hcard_ge2 : 2 ≤ S.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      have hlen2 : 2 ≤ (descPrimes S).length := by
        rw [descPrimes, Finset.length_sort]; exact hcard_ge2
      have hall := (DMinus_iff_forall D S).mp hS
      refine prod_lt_of_prefix_bound hD hpos ?_
      by_cases hpar : ((descPrimes S).length - 1) % 2 = 1
      · exact ⟨(descPrimes S).length - 1, by omega, by omega, hall _ (by omega) hpar⟩
      · have hpar2 : ((descPrimes S).length - 2) % 2 = 1 := by omega
        exact ⟨(descPrimes S).length - 2, by omega, le_rfl, hall _ (by omega) hpar2⟩

/-- Every `S ∈ DMinus D` whose singleton elements are `< D` (e.g. `S ⊆ P` with `∀ p ∈ P, p < D`)
satisfies `∏_{p ∈ S} p < D` when `1 < D`. -/
theorem DMinus_prod_lt (D : ℝ) (S : Finset ℕ) (hD : 1 < D) (hS : DMinus D S)
    (hlt : S.card = 1 → ∀ p ∈ S, (p : ℝ) < D) :
    (∏ p ∈ S, (p : ℝ)) < D := by
  by_cases hcard : S.card = 1
  · rcases Finset.card_eq_one.mp hcard with ⟨p, rfl⟩
    simpa using hlt hcard p (Finset.mem_singleton_self p)
  · exact DMinus_prod_lt_of_card_ne_one D S hD hcard hS

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Combinatorial Rosser–Iwaniec Main-Term Identities (`β = 2`)

Defines `sieveV`, `riTermCond`, `riTermPred`, `T_sum`, `WPlus`, `WMinus`, and proves
the recursion `T_sum_recursion` together with the exact main-term Buchstab identities
`ri_main_term_upper_eq` and `ri_main_term_lower_eq`.
-/

namespace BuchstabSwitching

noncomputable section

/-! ### 2. `T_sum`, Recursion, and Exact Main-Term Identities -/

/-- Euler-type sieve density product `V(g, P) = ∏_{p ∈ P} (1 - g(p))`. -/
def sieveV (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - g p)

/-- Rosser–Iwaniec remainder condition on a nonempty descending tuple `p_1 > ⋯ > p_n`:
every proper initial segment `m < n` with `m ≡ n (mod 2)` satisfies `(∏_{j ≤ m} p_j) * p_m^2 < D`,
and the full `n`-tuple satisfies `D ≤ (∏_{j ≤ n} p_j) * p_n^2`. -/
def riTermCond (D : ℝ) : ℝ → List ℕ → Prop
  | _, [] => False
  | acc, [p] => D ≤ acc * (p : ℝ) ^ 3
  | acc, p :: q :: L =>
      (if L.length % 2 = 1 then acc * (p : ℝ) ^ 3 < D else True) ∧
        riTermCond D (acc * (p : ℝ)) (q :: L)

/-- Predicate on `S : Finset ℕ` expressing `riTermCond` on `descPrimes S`. -/
def riTermPred (D : ℝ) (S : Finset ℕ) : Prop := riTermCond D 1 (descPrimes S)

noncomputable instance instDecidablePredRiTermPred (D : ℝ) : DecidablePred (riTermPred D) :=
  Classical.decPred _

/-- Exact `n`-th Rosser–Iwaniec boundary sum `T_n(D, P)` weighted by `g`. -/
def T_sum (g : ℕ → ℝ) (n : ℕ) (D : ℝ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ (P.powersetCard n).filter (riTermPred D),
    if hS : S.Nonempty then
      (∏ p ∈ S, g p) * sieveV g (P.filter (· < S.min' hS))
    else 0

/-- Alternating Rosser–Iwaniec upper sieve sum weighted by `g`. -/
def WPlus (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (DPlus D), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p

/-- Alternating Rosser–Iwaniec lower sieve sum weighted by `g`. -/
def WMinus (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p

lemma riTermCond_iff_forall (D acc : ℝ) (L : List ℕ) (hL : 1 ≤ L.length) :
    riTermCond D acc L ↔
      (∀ (i : ℕ), i < L.length - 1 → i % 2 = (L.length - 1) % 2 →
        acc * (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 < D) ∧
      D ≤ acc * (∏ j ∈ Finset.range L.length, (L.getD j 0 : ℝ)) *
        (L.getD (L.length - 1) 0 : ℝ) ^ 2 := by
  induction L generalizing acc with
  | nil => simp at hL
  | cons p L ih =>
      cases L with
      | nil =>
          simp [riTermCond, mul_assoc, pow_succ]
      | cons q L' =>
          have hqL : 1 ≤ (q :: L').length := by simp
          have ih' := ih (acc * (p : ℝ)) hqL
          simp only [riTermCond]
          constructor
          · rintro ⟨hhead, htail⟩
            rcases ih'.mp htail with ⟨ht1, ht2⟩
            refine ⟨fun i hi hpar => ?_, ?_⟩
            · cases i with
              | zero =>
                  have hlen_sub : (p :: q :: L').length - 1 = L'.length + 1 := by simp
                  have hodd : L'.length % 2 = 1 := by
                    rw [hlen_sub] at hpar
                    omega
                  simp only [hodd, ↓reduceIte] at hhead
                  simpa [Finset.prod_range_one, List.getD_cons_zero, mul_assoc, pow_succ] using hhead
              | succ i' =>
                  have hi' : i' < (q :: L').length - 1 := by simp at hi ⊢; omega
                  have hlen1 : (q :: L').length - 1 = L'.length := by simp
                  have hlen2 : (p :: q :: L').length - 1 = L'.length + 1 := by simp
                  have hpar' : i' % 2 = ((q :: L').length - 1) % 2 := by
                    rw [hlen1]; rw [hlen2] at hpar; omega
                  have hlt := ht1 i' hi' hpar'
                  rw [prod_range_cons_getD, List.getD_cons_succ]
                  simpa [mul_assoc] using hlt
            · have hlast :
                  (p :: q :: L').getD ((p :: q :: L').length - 1) 0 =
                    (q :: L').getD ((q :: L').length - 1) 0 := by
                simp
              rw [hlast, List.length_cons, prod_range_cons_getD]
              simpa [mul_assoc] using ht2
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ih'.mpr ⟨?_, ?_⟩⟩
            · split_ifs with hodd
              have hpar0 : 0 % 2 = ((p :: q :: L').length - 1) % 2 := by
                have hlen2 : (p :: q :: L').length - 1 = L'.length + 1 := by simp
                rw [hlen2]; omega
              have h0 := h1 0 (by simp) hpar0
              simpa [Finset.prod_range_one, List.getD_cons_zero, mul_assoc, pow_succ] using h0
            · intro i' hi' hpar'
              have hi : i' + 1 < (p :: q :: L').length - 1 := by simp at hi' ⊢; omega
              have hlen1 : (q :: L').length - 1 = L'.length := by simp
              have hlen2 : (p :: q :: L').length - 1 = L'.length + 1 := by simp
              have hpar : (i' + 1) % 2 = ((p :: q :: L').length - 1) % 2 := by
                rw [hlen2]; rw [hlen1] at hpar'; omega
              have hlt := h1 (i' + 1) hi hpar
              rw [prod_range_cons_getD, List.getD_cons_succ] at hlt
              simpa [mul_assoc] using hlt
            · have hlast :
                  (p :: q :: L').getD ((p :: q :: L').length - 1) 0 =
                    (q :: L').getD ((q :: L').length - 1) 0 := by
                simp
              rw [hlast, List.length_cons, prod_range_cons_getD] at h2
              simpa [mul_assoc] using h2

lemma riTermCond_mul (D c acc : ℝ) (hc : 0 < c) (L : List ℕ) :
    riTermCond D (c * acc) L ↔ riTermCond (D / c) acc L := by
  induction L generalizing acc with
  | nil => simp [riTermCond]
  | cons p L ih =>
      cases L with
      | nil =>
          rw [riTermCond, riTermCond, div_le_iff₀ hc]
          constructor <;> intro h <;> linarith [show c * acc * (p : ℝ) ^ 3 = acc * (p : ℝ) ^ 3 * c by ring]
      | cons q L' =>
          simp only [riTermCond]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, (ih (acc * (p : ℝ))).mp (by simpa [mul_assoc] using h2)⟩
            split_ifs with hodd
            simp only [hodd, ↓reduceIte] at h1
            rw [lt_div_iff₀ hc]
            linarith [show c * acc * (p : ℝ) ^ 3 = acc * (p : ℝ) ^ 3 * c by ring]
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · split_ifs with hodd
              simp only [hodd, ↓reduceIte] at h1
              have h1' := (lt_div_iff₀ hc).mp h1
              linarith [show c * acc * (p : ℝ) ^ 3 = acc * (p : ℝ) ^ 3 * c by ring]
            · simpa [mul_assoc] using (ih (acc * (p : ℝ))).mpr h2

lemma riTermPred_singleton (D : ℝ) (p : ℕ) :
    riTermPred D {p} ↔ D ≤ (p : ℝ) ^ 3 := by
  simp [riTermPred, descPrimes_singleton, riTermCond]

lemma riTermPred_insert {D : ℝ} {p : ℕ} {S : Finset ℕ}
    (hp_pos : 0 < p) (hp_gt : ∀ q ∈ S, q < p) (hS : S.Nonempty) :
    riTermPred D (insert p S) ↔
      (if S.card % 2 = 0 then (p : ℝ) ^ 3 < D else True) ∧ riTermPred (D / (p : ℝ)) S := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlen_pos : 0 < (descPrimes S).length := by
    rw [descPrimes, Finset.length_sort]
    exact Finset.card_pos.mpr hS
  obtain ⟨q, L', hL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen_pos)
  have hlen : S.card = L'.length + 1 := by
    rw [← Finset.length_sort (s := S) (· ≥ ·)]
    change (descPrimes S).length = _
    rw [hL, List.length_cons]
  have hpar : S.card % 2 = 0 ↔ L'.length % 2 = 1 := by omega
  rw [riTermPred, descPrimes_insert hp_gt, hL, riTermCond]
  simp only [one_mul, hpar]
  have hsc := riTermCond_mul D (p : ℝ) 1 hp_real (q :: L')
  simpa [mul_one, riTermPred, hL] using and_congr_right fun _ => hsc

lemma T_sum_zero (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) : T_sum g 0 D P = 0 := by
  rw [T_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hmem := Finset.mem_filter.mp hS
  have hcard : S.card = 0 := (Finset.mem_powersetCard.mp hmem.1).2
  have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
  have hfalse : riTermPred D S := hmem.2
  simp [hS_empty, riTermPred, descPrimes_empty, riTermCond] at hfalse

lemma T_sum_eq_zero_of_card_lt {g : ℕ → ℝ} {n : ℕ} {D : ℝ} {P : Finset ℕ} (hn : P.card < n) :
    T_sum g n D P = 0 := by
  rw [T_sum]
  have hempty : P.powersetCard n = ∅ := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
    intro hSP hSc
    exact absurd (Finset.card_le_card hSP) (by omega)
  simp [hempty]

private lemma min'_insert_of_gt {p : ℕ} {S : Finset ℕ} (hp_gt : ∀ q ∈ S, q < p) (hS : S.Nonempty) :
    (insert p S).min' (Finset.insert_nonempty p S) = S.min' hS := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem S hS))
  · refine Finset.le_min' (insert p S) (Finset.insert_nonempty p S) (S.min' hS) fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_of_lt (hp_gt _ (Finset.min'_mem S hS))
    · exact Finset.min'_le _ _ hxS

private lemma filter_lt_insert_eq {P : Finset ℕ} {p : ℕ} {q : ℕ} (hq : q < p) :
    P.filter (· < q) = (P.filter (· < p)).filter (· < q) := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hxP, hxq⟩ => ⟨⟨hxP, lt_trans hxq hq⟩, hxq⟩, fun ⟨⟨hxP, _⟩, hxq⟩ => ⟨hxP, hxq⟩⟩

lemma T_sum_one (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) :
    T_sum g 1 D P =
      ∑ p ∈ P.filter (fun p : ℕ => D ≤ (p : ℝ) ^ 3), g p * sieveV g (P.filter (· < p)) := by
  rw [T_sum]
  refine Finset.sum_bij (fun S hS => S.min' (Finset.card_pos.mp (by
      have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      omega))) ?_ ?_ ?_ ?_
  · intro S hS
    have hmem := Finset.mem_filter.mp hS
    rcases Finset.mem_powersetCard.mp hmem.1 with ⟨hSP, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨p, rfl⟩
    simp only [Finset.min'_singleton, Finset.mem_filter]
    exact ⟨hSP (Finset.mem_singleton_self p), (riTermPred_singleton D p).mp hmem.2⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
    rcases Finset.card_eq_one.mp hc1 with ⟨p₁, rfl⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨p₂, rfl⟩
    simp only [Finset.min'_singleton] at heq
    subst heq; rfl
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine ⟨{p}, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hp'.1,
      Finset.card_singleton p⟩, (riTermPred_singleton D p).mpr hp'.2⟩, by simp⟩
  · intro S hS
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases Finset.card_eq_one.mp hc with ⟨p, rfl⟩
    simp

/-- General recursion for `T_sum` at `n + 1` (`n ≥ 1`): sums over the largest chosen element `p ∈ P`. -/
theorem T_sum_recursion (g : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (D : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    T_sum g (n + 1) D P =
      ∑ p ∈ P,
        if (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) then
          g p * T_sum g n (D / (p : ℝ)) (P.filter (· < p))
        else 0 := by
  rw [T_sum]
  symm
  calc ∑ p ∈ P,
        (if (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) then
          g p * T_sum g n (D / (p : ℝ)) (P.filter (· < p))
        else 0)
    _ = ∑ p ∈ P,
          ∑ S ∈ ((P.filter (· < p)).powersetCard n).filter
            (fun S => (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) ∧ riTermPred (D / (p : ℝ)) S),
            if hS : S.Nonempty then
              g p * ((∏ q ∈ S, g q) * sieveV g ((P.filter (· < p)).filter (· < S.min' hS)))
            else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hcond : (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True)
        · have hfilt_eq :
              ((P.filter (· < p)).powersetCard n).filter (riTermPred (D / (p : ℝ))) =
              ((P.filter (· < p)).powersetCard n).filter
                (fun S => (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) ∧ riTermPred (D / (p : ℝ)) S) := by
            ext S
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hcond, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
          rw [← hfilt_eq]
          simp only [hcond, ↓reduceIte, T_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs <;> ring
        · have hempty : ((P.filter (· < p)).powersetCard n).filter
              (fun S => (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) ∧
                riTermPred (D / (p : ℝ)) S) = ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hc _
            exact hcond hc
          rw [hempty, Finset.sum_empty]
          simp [hcond]
    _ = ∑ x ∈ P.sigma (fun p => ((P.filter (· < p)).powersetCard n).filter
            (fun S => (if n % 2 = 0 then (p : ℝ) ^ 3 < D else True) ∧ riTermPred (D / (p : ℝ)) S)),
          if hS : x.2.Nonempty then
            g x.1 * ((∏ q ∈ x.2, g q) * sieveV g ((P.filter (· < x.1)).filter (· < x.2.min' hS)))
          else 0 := by
        rw [Finset.sum_sigma]
    _ = ∑ S ∈ (P.powersetCard (n + 1)).filter (riTermPred D),
          if hS : S.Nonempty then
            (∏ p ∈ S, g p) * sieveV g (P.filter (· < S.min' hS))
          else 0 := by
        refine Finset.sum_bij (fun x _ => insert x.1 x.2) ?_ ?_ ?_ ?_
        · rintro ⟨p, S'⟩ hx
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx
          rcases hx with ⟨hpP, ⟨⟨hS'sub, hS'card⟩, hcond, hri'⟩⟩
          have hp_gt : ∀ q ∈ S', q < p := fun q hq => (Finset.mem_filter.mp (hS'sub hq)).2
          have hp_nmem : p ∉ S' := fun h => Nat.lt_irrefl p (hp_gt p h)
          have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'card]; omega)
          have hS'P : S' ⊆ P := fun q hq => (Finset.mem_filter.mp (hS'sub hq)).1
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hpP, hS'P⟩,
            by rw [Finset.card_insert_of_notMem hp_nmem, hS'card]⟩, ?_⟩
          rw [riTermPred_insert (hP p hpP) hp_gt hS'ne, hS'card]
          exact ⟨hcond, hri'⟩
        · rintro ⟨p₁, S₁⟩ hx₁ ⟨p₂, S₂⟩ hx₂ heq
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx₁ hx₂
          have hgt₁ : ∀ q ∈ S₁, q < p₁ := fun q hq => (Finset.mem_filter.mp (hx₁.2.1.1 hq)).2
          have hgt₂ : ∀ q ∈ S₂, q < p₂ := fun q hq => (Finset.mem_filter.mp (hx₂.2.1.1 hq)).2
          have hm₁ : (insert p₁ S₁).max' (Finset.insert_nonempty p₁ S₁) = p₁ := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun q hq => ?_
              rcases Finset.mem_insert.mp hq with rfl | hqS₁
              · exact le_rfl
              · exact le_of_lt (hgt₁ q hqS₁)
            · exact Finset.le_max' _ _ (Finset.mem_insert_self p₁ S₁)
          have hm₂ : (insert p₂ S₂).max' (Finset.insert_nonempty p₂ S₂) = p₂ := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun q hq => ?_
              rcases Finset.mem_insert.mp hq with rfl | hqS₂
              · exact le_rfl
              · exact le_of_lt (hgt₂ q hqS₂)
            · exact Finset.le_max' _ _ (Finset.mem_insert_self p₂ S₂)
          have hp_eq : p₁ = p₂ := by
            calc p₁ = (insert p₁ S₁).max' (Finset.insert_nonempty p₁ S₁) := hm₁.symm
              _ = (insert p₂ S₂).max' (Finset.insert_nonempty p₂ S₂) := by simp [heq]
              _ = p₂ := hm₂
          subst hp_eq
          have hn₁ : p₁ ∉ S₁ := fun h => Nat.lt_irrefl p₁ (hgt₁ p₁ h)
          have hn₂ : p₁ ∉ S₂ := fun h => Nat.lt_irrefl p₁ (hgt₂ p₁ h)
          have hS_eq : S₁ = S₂ := by
            have := congrArg (fun T => T.erase p₁) heq
            simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using this
          subst hS_eq; rfl
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS with ⟨⟨hSP, hScard⟩, hri⟩
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          set p := S.max' hSne
          set S' := S.erase p
          have hpS : p ∈ S := Finset.max'_mem S hSne
          have hpP : p ∈ P := hSP hpS
          have hS'card : S'.card = n := by
            rw [Finset.card_erase_of_mem hpS, hScard]; omega
          have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
          have hp_gt : ∀ q ∈ S', q < p := fun q hq => by
            have hq' := Finset.mem_erase.mp hq
            exact lt_of_le_of_ne (Finset.le_max' S q hq'.2) hq'.1
          have hS'sub : S' ⊆ P.filter (· < p) := fun q hq =>
            Finset.mem_filter.mpr ⟨hSP (Finset.erase_subset p S hq), hp_gt q hq⟩
          have hS_eq : insert p S' = S := Finset.insert_erase hpS
          have hri' := hri
          rw [← hS_eq, riTermPred_insert (hP p hpP) hp_gt hS'ne, hS'card] at hri'
          refine ⟨⟨p, S'⟩, Finset.mem_sigma.mpr ⟨hpP, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hS'sub, hS'card⟩, hri'⟩⟩, hS_eq⟩
        · rintro ⟨p, S'⟩ hx
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx
          rcases hx with ⟨_, ⟨hS'sub, hS'card⟩, _⟩
          have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'card]; omega)
          have hp_gt : ∀ q ∈ S', q < p := fun q hq => (Finset.mem_filter.mp (hS'sub hq)).2
          have hp_nmem : p ∉ S' := fun h => Nat.lt_irrefl p (hp_gt p h)
          have hmin_lt : S'.min' hS'ne < p := hp_gt _ (Finset.min'_mem S' hS'ne)
          have hmin_eq : (insert p S').min' (Finset.insert_nonempty p S') = S'.min' hS'ne :=
            min'_insert_of_gt hp_gt hS'ne
          simp only [hS'ne, Finset.insert_nonempty, ↓reduceDIte,
            Finset.prod_insert hp_nmem, hmin_eq, ← filter_lt_insert_eq hmin_lt, mul_assoc]

theorem T_sum_recursion_even_step (g : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hn_odd : n % 2 = 1)
    (D : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    T_sum g (n + 1) D P = ∑ p ∈ P, g p * T_sum g n (D / (p : ℝ)) (P.filter (· < p)) := by
  rw [T_sum_recursion g n hn D P hP]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hne0 : n % 2 ≠ 0 := by omega
  simp [hne0]

theorem T_sum_recursion_odd_step (g : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hn_even : n % 2 = 0)
    (D : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    T_sum g (n + 1) D P =
      ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ^ 3 < D),
        g p * T_sum g n (D / (p : ℝ)) (P.filter (· < p)) := by
  rw [T_sum_recursion g n hn D P hP, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [hn_even]

/-! #### Splitting on `P.max'` for `sieveV`, `WPlus`, `WMinus`, and `T_sum` -/

private lemma filter_lt_max'_eq_erase {P : Finset ℕ} (hP : P.Nonempty) :
    P.filter (· < P.max' hP) = P.erase (P.max' hP) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hqP, hqlt⟩
    exact ⟨ne_of_lt hqlt, hqP⟩
  · rintro ⟨hqne, hqP⟩
    exact ⟨hqP, lt_of_le_of_ne (Finset.le_max' P q hqP) hqne⟩

private lemma sieveV_erase_max' (g : ℕ → ℝ) {P : Finset ℕ} (hP : P.Nonempty) :
    sieveV g P = sieveV g (P.erase (P.max' hP)) - g (P.max' hP) * sieveV g (P.erase (P.max' hP)) := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  have hp_nmem : p ∉ P' := Finset.notMem_erase p P
  have hins : insert p P' = P := Finset.insert_erase hpP
  calc sieveV g P
    _ = ∏ q ∈ insert p P', (1 - g q) := by rw [sieveV, hins]
    _ = (1 - g p) * sieveV g P' := by rw [Finset.prod_insert hp_nmem, sieveV]
    _ = sieveV g P' - g p * sieveV g P' := by ring

private lemma powerset_filter_split {P : Finset ℕ} (hP : P.Nonempty) (Q : Finset ℕ → Prop)
    [DecidablePred Q] :
    P.powerset.filter Q =
      ((P.erase (P.max' hP)).powerset.filter Q) ∪
        (((P.erase (P.max' hP)).powerset.filter (fun S => Q (insert (P.max' hP) S))).image
          (insert (P.max' hP))) := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  ext S
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hSP, hQS⟩
    by_cases hpS : p ∈ S
    · right
      refine ⟨S.erase p, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro q hq
        rcases Finset.mem_erase.mp hq with ⟨hqne, hqS⟩
        exact Finset.mem_erase.mpr ⟨hqne, hSP hqS⟩
      · simpa [Finset.insert_erase hpS] using hQS
      · exact Finset.insert_erase hpS
    · left
      refine ⟨fun q hq => Finset.mem_erase.mpr ⟨fun h => hpS (h ▸ hq), hSP hq⟩, hQS⟩
  · rintro (⟨hSP', hQS⟩ | ⟨S', ⟨hS'P', hQins⟩, rfl⟩)
    · exact ⟨hSP'.trans (Finset.erase_subset p P), hQS⟩
    · refine ⟨Finset.insert_subset_iff.mpr ⟨hpP, hS'P'.trans (Finset.erase_subset p P)⟩, hQins⟩

private lemma powerset_filter_split_disjoint {P : Finset ℕ} (hP : P.Nonempty) (Q : Finset ℕ → Prop)
    [DecidablePred Q] :
    Disjoint ((P.erase (P.max' hP)).powerset.filter Q)
      (((P.erase (P.max' hP)).powerset.filter (fun S => Q (insert (P.max' hP) S))).image
        (insert (P.max' hP))) := by
  set p := P.max' hP
  refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
  have hp_nmem : p ∉ S := fun hpS =>
    Finset.notMem_erase p P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1) hpS)
  rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
  exact hp_nmem (Finset.mem_insert_self p S')

private lemma WPlus_erase_max' (g : ℕ → ℝ) (D : ℝ) {P : Finset ℕ} (hP : P.Nonempty)
    (hpos : ∀ p ∈ P, 1 ≤ p) :
    WPlus g D P = WPlus g D (P.erase (P.max' hP)) -
      if (P.max' hP : ℝ) ^ 3 < D then g (P.max' hP) * WMinus g (D / (P.max' hP : ℝ)) (P.erase (P.max' hP)) else 0 := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  have hp_pos : 0 < p := hpos p hpP
  have hp_gt : ∀ S ∈ P'.powerset, ∀ q ∈ S, q < p := fun S hS q hq => by
    have hq' := Finset.mem_erase.mp (Finset.mem_powerset.mp hS hq)
    exact lt_of_le_of_ne (Finset.le_max' P q hq'.2) hq'.1
  rw [WPlus, powerset_filter_split hP (DPlus D),
    Finset.sum_union (powerset_filter_split_disjoint hP (DPlus D))]
  rw [show ∑ S ∈ P'.powerset.filter (DPlus D), (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q = WPlus g D P' from rfl]
  rw [Finset.sum_image]
  · have hfilt : P'.powerset.filter (fun S => DPlus D (insert p S)) =
        if (p : ℝ) ^ 3 < D then P'.powerset.filter (DMinus (D / (p : ℝ))) else ∅ := by
      split_ifs with hlt
      · ext S
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hS, hD⟩ => ⟨hS, ((DPlus_insert hp_pos (hp_gt S hS)).mp hD).2⟩,
          fun ⟨hS, hD⟩ => ⟨hS, (DPlus_insert hp_pos (hp_gt S hS)).mpr ⟨hlt, hD⟩⟩⟩
      · ext S
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hS hD
        exact hlt ((DPlus_insert hp_pos (hp_gt S hS)).mp hD).1
    rw [hfilt]
    split_ifs with hlt
    · have hterm : ∑ S ∈ P'.powerset.filter (DMinus (D / (p : ℝ))),
          (-1 : ℝ) ^ (insert p S).card * ∏ q ∈ insert p S, g q =
          - (g p * WMinus g (D / (p : ℝ)) P') := by
        rw [WMinus, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSP' : S ∈ P'.powerset := (Finset.mem_filter.mp hS).1
        have hp_nmem : p ∉ S := fun h => Nat.lt_irrefl p (hp_gt S hSP' p h)
        rw [Finset.card_insert_of_notMem hp_nmem, Finset.prod_insert hp_nmem, pow_succ]
        ring
      rw [hterm, sub_eq_add_neg]
    · simp
  · intro S₁ hS₁ S₂ hS₂ heq
    have hn₁ : p ∉ S₁ := fun h => Nat.lt_irrefl p (hp_gt S₁ (Finset.mem_filter.mp hS₁).1 p h)
    have hn₂ : p ∉ S₂ := fun h => Nat.lt_irrefl p (hp_gt S₂ (Finset.mem_filter.mp hS₂).1 p h)
    have h_er := congrArg (fun T => T.erase p) heq
    simpa [p, Finset.erase_insert hn₁, Finset.erase_insert hn₂] using h_er

private lemma WMinus_erase_max' (g : ℕ → ℝ) (D : ℝ) {P : Finset ℕ} (hP : P.Nonempty)
    (hpos : ∀ p ∈ P, 1 ≤ p) :
    WMinus g D P = WMinus g D (P.erase (P.max' hP)) -
      g (P.max' hP) * WPlus g (D / (P.max' hP : ℝ)) (P.erase (P.max' hP)) := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  have hp_pos : 0 < p := hpos p hpP
  have hp_gt : ∀ S ∈ P'.powerset, ∀ q ∈ S, q < p := fun S hS q hq => by
    have hq' := Finset.mem_erase.mp (Finset.mem_powerset.mp hS hq)
    exact lt_of_le_of_ne (Finset.le_max' P q hq'.2) hq'.1
  rw [WMinus, powerset_filter_split hP (DMinus D),
    Finset.sum_union (powerset_filter_split_disjoint hP (DMinus D))]
  rw [show ∑ S ∈ P'.powerset.filter (DMinus D), (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q = WMinus g D P' from rfl]
  rw [Finset.sum_image]
  · have hfilt : P'.powerset.filter (fun S => DMinus D (insert p S)) =
        P'.powerset.filter (DPlus (D / (p : ℝ))) := by
      ext S
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hS, hD⟩ => ⟨hS, (DMinus_insert hp_pos (hp_gt S hS)).mp hD⟩,
        fun ⟨hS, hD⟩ => ⟨hS, (DMinus_insert hp_pos (hp_gt S hS)).mpr hD⟩⟩
    rw [hfilt]
    have hterm : ∑ S ∈ P'.powerset.filter (DPlus (D / (p : ℝ))),
        (-1 : ℝ) ^ (insert p S).card * ∏ q ∈ insert p S, g q =
        - (g p * WPlus g (D / (p : ℝ)) P') := by
      rw [WPlus, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSP' : S ∈ P'.powerset := (Finset.mem_filter.mp hS).1
      have hp_nmem : p ∉ S := fun h => Nat.lt_irrefl p (hp_gt S hSP' p h)
      rw [Finset.card_insert_of_notMem hp_nmem, Finset.prod_insert hp_nmem, pow_succ]
      ring
    rw [hterm, sub_eq_add_neg]
  · intro S₁ hS₁ S₂ hS₂ heq
    have hn₁ : p ∉ S₁ := fun h => Nat.lt_irrefl p (hp_gt S₁ (Finset.mem_filter.mp hS₁).1 p h)
    have hn₂ : p ∉ S₂ := fun h => Nat.lt_irrefl p (hp_gt S₂ (Finset.mem_filter.mp hS₂).1 p h)
    have h_er := congrArg (fun T => T.erase p) heq
    simpa [p, Finset.erase_insert hn₁, Finset.erase_insert hn₂] using h_er

private lemma T_sum_erase_max'_one (g : ℕ → ℝ) (D : ℝ) {P : Finset ℕ} (hP : P.Nonempty) :
    T_sum g 1 D P = T_sum g 1 D (P.erase (P.max' hP)) +
      (if D ≤ (P.max' hP : ℝ) ^ 3 then g (P.max' hP) * sieveV g (P.erase (P.max' hP)) else 0) := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  have hp_nmem : p ∉ P' := Finset.notMem_erase p P
  rw [T_sum_one, T_sum_one]
  have hfilt_eq : P.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3) =
      (if D ≤ (p : ℝ) ^ 3 then insert p (P'.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3))
       else P'.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3)) := by
    ext q
    by_cases hcond : D ≤ (p : ℝ) ^ 3
    · simp only [hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, P', Finset.mem_erase]
      constructor
      · rintro ⟨hqP, hqD⟩
        by_cases hqp : q = p
        · left; exact hqp
        · right; exact ⟨⟨hqp, hqP⟩, hqD⟩
      · rintro (rfl | ⟨⟨_, hqP⟩, hqD⟩)
        · exact ⟨hpP, hcond⟩
        · exact ⟨hqP, hqD⟩
    · simp only [hcond, ↓reduceIte, Finset.mem_filter, P', Finset.mem_erase]
      constructor
      · rintro ⟨hqP, hqD⟩
        have hne : q ≠ p := fun h => hcond (h ▸ hqD)
        exact ⟨⟨hne, hqP⟩, hqD⟩
      · rintro ⟨⟨_, hqP⟩, hqD⟩
        exact ⟨hqP, hqD⟩
  rw [hfilt_eq]
  have hcongr : ∑ q ∈ P'.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3), g q * sieveV g (P.filter (· < q)) =
      ∑ q ∈ P'.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3), g q * sieveV g (P'.filter (· < q)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hql : q < p := lt_of_le_of_ne (Finset.le_max' P q hq'.2) hq'.1
    rw [filter_lt_insert_eq hql, filter_lt_max'_eq_erase hP]
  split_ifs with hcond
  · have hp_nf : p ∉ P'.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3) := fun h =>
      hp_nmem (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hp_nf, hcongr, filter_lt_max'_eq_erase hP, add_comm]
  · rw [hcongr, add_zero]

private lemma T_sum_erase_max'_succ (g : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (D : ℝ) {P : Finset ℕ}
    (hP : P.Nonempty) (hpos : ∀ p ∈ P, 1 ≤ p) :
    T_sum g (n + 1) D P = T_sum g (n + 1) D (P.erase (P.max' hP)) +
      (if (if n % 2 = 0 then (P.max' hP : ℝ) ^ 3 < D else True) then
        g (P.max' hP) * T_sum g n (D / (P.max' hP : ℝ)) (P.erase (P.max' hP)) else 0) := by
  set p := P.max' hP
  set P' := P.erase p
  have hpP : p ∈ P := Finset.max'_mem P hP
  have hPpos' : ∀ q ∈ P', 1 ≤ q := fun q hq => hpos q (Finset.erase_subset p P hq)
  rw [T_sum_recursion g n hn D P hpos, T_sum_recursion g n hn D P' hPpos']
  rw [← Finset.sum_erase_add P _ hpP]
  have hsum_eq :
      ∑ q ∈ P',
        (if (if n % 2 = 0 then (q : ℝ) ^ 3 < D else True) then
          g q * T_sum g n (D / (q : ℝ)) (P.filter (· < q))
        else 0) =
      ∑ q ∈ P',
        (if (if n % 2 = 0 then (q : ℝ) ^ 3 < D else True) then
          g q * T_sum g n (D / (q : ℝ)) (P'.filter (· < q))
        else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_erase.mp hq
    have hql : q < p := lt_of_le_of_ne (Finset.le_max' P q hq'.2) hq'.1
    rw [filter_lt_insert_eq hql, filter_lt_max'_eq_erase hP]
  change (∑ q ∈ P', _) + _ = _
  rw [hsum_eq, filter_lt_max'_eq_erase hP]

private theorem ri_main_term_eq_aux (m : ℕ) :
    ∀ (P : Finset ℕ), P.card = m → (∀ p ∈ P, 1 ≤ p) → ∀ (g : ℕ → ℝ) (D : ℝ),
      (WPlus g D P = sieveV g P + ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k - 1) D P) ∧
      (WMinus g D P = sieveV g P - ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P) := by
  induction m with
  | zero =>
      intro P hcard _ g D
      have hP : P = ∅ := Finset.card_eq_zero.mp hcard
      subst hP
      have hfp : Finset.filter (DPlus D) ({∅} : Finset (Finset ℕ)) = {∅} :=
        Finset.filter_true_of_mem fun S hS => by
          rcases Finset.mem_singleton.mp hS with rfl
          exact DPlus_empty D
      have hfm : Finset.filter (DMinus D) ({∅} : Finset (Finset ℕ)) = {∅} :=
        Finset.filter_true_of_mem fun S hS => by
          rcases Finset.mem_singleton.mp hS with rfl
          exact DMinus_empty D
      simp only [WPlus, WMinus, sieveV, Finset.powerset_empty, hfp, hfm, Finset.sum_singleton,
        Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
      norm_num
  | succ m ih =>
      intro P hcard hpos g D
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      set p := P.max' hPne
      set P' := P.erase p
      have hpP : p ∈ P := Finset.max'_mem P hPne
      have hP'card : P'.card = m := by rw [Finset.card_erase_of_mem hpP, hcard]; omega
      have hP'pos : ∀ q ∈ P', 1 ≤ q := fun q hq => hpos q (Finset.erase_subset p P hq)
      have ih_D := ih P' hP'card hP'pos g D
      have ih_Dp := ih P' hP'card hP'pos g (D / (p : ℝ))
      have hsum_odd_P' :
          ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k - 1) D P' =
            ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P' := by
        rw [hcard, hP'card, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hzero : T_sum g (2 * (m + 1) - 1) D P' = 0 :=
          T_sum_eq_zero_of_card_lt (by rw [hP'card]; omega)
        rw [hzero, add_zero]
      have hsum_even_P' :
          ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P' =
            ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P' := by
        rw [hcard, hP'card, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hzero : T_sum g (2 * (m + 1)) D P' = 0 :=
          T_sum_eq_zero_of_card_lt (by rw [hP'card]; omega)
        rw [hzero, add_zero]
      constructor
      · -- Upper identity: `WPlus`
        have hsplit_odd :
            ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k - 1) D P =
              (∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P') +
                (if (p : ℝ) ^ 3 < D then
                  g p * ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) (D / (p : ℝ)) P'
                 else g p * sieveV g P') := by
          have hIcc : Finset.Icc 1 P.card = insert 1 (Finset.Icc 2 P.card) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have h1_nmem : 1 ∉ Finset.Icc 2 P.card := by simp
          have hT_split : ∀ k ∈ Finset.Icc 1 P.card,
              T_sum g (2 * k - 1) D P = T_sum g (2 * k - 1) D P' +
                (if k = 1 then (if D ≤ (p : ℝ) ^ 3 then g p * sieveV g P' else 0)
                 else (if (p : ℝ) ^ 3 < D then g p * T_sum g (2 * (k - 1)) (D / (p : ℝ)) P' else 0)) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            by_cases hk_eq : k = 1
            · subst hk_eq
              simpa [p, P'] using T_sum_erase_max'_one g D hPne
            · have hk2 : 2 ≤ k := by omega
              have hn : 1 ≤ 2 * k - 2 := by omega
              have hev : (2 * k - 2) % 2 = 0 := by omega
              have hsucc : 2 * k - 1 = (2 * k - 2) + 1 := by omega
              rw [hsucc, T_sum_erase_max'_succ g (2 * k - 2) hn D hPne hpos]
              simp only [hk_eq, ↓reduceIte, hev, p, P']
              congr 1
              rw [show 2 * k - 2 = 2 * (k - 1) by omega]
          rw [Finset.sum_congr rfl hT_split, Finset.sum_add_distrib, hsum_odd_P']
          congr 1
          rw [hIcc, Finset.sum_insert h1_nmem]
          simp only [↓reduceIte]
          have hshift :
              ∑ k ∈ Finset.Icc 2 P.card,
                (if k = 1 then (if D ≤ (p : ℝ) ^ 3 then g p * sieveV g P' else 0)
                 else (if (p : ℝ) ^ 3 < D then g p * T_sum g (2 * (k - 1)) (D / (p : ℝ)) P' else 0)) =
              ∑ k ∈ Finset.Icc 1 P'.card,
                (if (p : ℝ) ^ 3 < D then g p * T_sum g (2 * k) (D / (p : ℝ)) P' else 0) := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro k hk
              rw [Finset.mem_Icc] at hk
              refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkne : k ≠ 1 := by omega
              simp [hkne]
          rw [hshift]
          by_cases hlt : (p : ℝ) ^ 3 < D
          · have hnot : ¬ D ≤ (p : ℝ) ^ 3 := not_le_of_gt hlt
            simp [hlt, hnot, Finset.mul_sum]
          · have hle : D ≤ (p : ℝ) ^ 3 := not_lt.mp hlt
            simp [hlt, hle]
        rw [WPlus_erase_max' g D hPne hpos, sieveV_erase_max' g hPne, ih_D.1, ih_Dp.2, hsplit_odd]
        change (sieveV g P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P') -
            (if (p : ℝ) ^ 3 < D then
              g p * (sieveV g P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) (D / (p : ℝ)) P')
             else 0) = _
        split_ifs <;> ring
      · -- Lower identity: `WMinus`
        have hsplit_even :
            ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P =
              (∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P') +
                g p * ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) (D / (p : ℝ)) P' := by
          have hT_split : ∀ k ∈ Finset.Icc 1 P.card,
              T_sum g (2 * k) D P = T_sum g (2 * k) D P' +
                g p * T_sum g (2 * k - 1) (D / (p : ℝ)) P' := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hn : 1 ≤ 2 * k - 1 := by omega
            have hodd : (2 * k - 1) % 2 = 1 := by omega
            have hsucc : 2 * k = (2 * k - 1) + 1 := by omega
            rw [hsucc, T_sum_erase_max'_succ g (2 * k - 1) hn D hPne hpos]
            simp [hodd, p, P']
          rw [Finset.sum_congr rfl hT_split, Finset.sum_add_distrib, hsum_even_P', ← Finset.mul_sum]
          congr 2
          rw [hcard, hP'card, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
          have hzero : T_sum g (2 * (m + 1) - 1) (D / (p : ℝ)) P' = 0 :=
            T_sum_eq_zero_of_card_lt (by rw [hP'card]; omega)
          rw [hzero, add_zero]
        rw [WMinus_erase_max' g D hPne hpos, sieveV_erase_max' g hPne, ih_D.2, ih_Dp.1, hsplit_even]
        change (sieveV g P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P') -
            g p * (sieveV g P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) (D / (p : ℝ)) P') = _
        ring

/-- Exact combinatorial Rosser–Iwaniec upper-sieve main-term identity. -/
theorem ri_main_term_upper_eq (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∑ S ∈ P.powerset.filter (DPlus D), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p =
      sieveV g P + ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k - 1) D P :=
  (ri_main_term_eq_aux P.card P rfl hP g D).1

/-- Exact combinatorial Rosser–Iwaniec lower-sieve main-term identity. -/
theorem ri_main_term_lower_eq (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p =
      sieveV g P - ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P :=
  (ri_main_term_eq_aux P.card P rfl hP g D).2

end

end BuchstabSwitching
end SphMS
