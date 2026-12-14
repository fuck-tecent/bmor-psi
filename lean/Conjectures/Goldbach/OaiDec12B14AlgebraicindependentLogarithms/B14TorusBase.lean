import Mathlib
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Arith.Lcm
section
section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))

namespace denom

variable {m k n l : ℕ}

theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _

@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'
@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]
theorem succ (m k : ℕ) : denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _

theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]

theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]

theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr

theorem mul_dvd_add (m k n l : ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _), Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp, factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have : m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1) := Nat.div_add_div_le_add_div
  omega

theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)

theorem prod_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i)
    (hm : ∑ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)

theorem prod_dvd_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hinj : Set.InjOn f s)
    (h : ∀ i ∈ s, 0 < f i) (hm : ∀ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  have hz := fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply, factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b := #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    replace hd := (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

-- PadicLogarithms.Torus.Binom
section
section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open OAI.NumberTheory.Transcendence.Arith Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

variable {R : Type*} [CommRing R]

def Cleared (S : Subring R) (n : ℕ) (x : R) : Prop := n * x ∈ S

namespace Cleared

variable {S : Subring R} {n m : ℕ} {x y : R}

theorem of_mem (h : x ∈ S) : Cleared S n x := S.mul_mem (natCast_mem _ _) h

theorem one_iff : Cleared S 1 x ↔ x ∈ S := by simp [Cleared]

theorem zero : Cleared S n 0 := of_mem (S.zero_mem)

theorem mono (h : Cleared S n x) (e : n ∣ m) : Cleared S m x := by
  obtain ⟨d,rfl⟩ := e
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul, mul_assoc]
  exact S.mul_mem (natCast_mem _ _) h

theorem mul (hx : Cleared S n x) (hy : Cleared S m y) : Cleared S (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact S.mul_mem hx hy

theorem mul_mem (hx : Cleared S n x) (hy : y ∈ S) : Cleared S n (x*y) := by
  simpa using hx.mul (one_iff.mpr hy)

theorem add (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x+y) := by
  unfold Cleared; rw [mul_add]; exact S.add_mem hx hy

theorem sub (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x-y) := by
  unfold Cleared; rw [mul_sub]; exact S.sub_mem hx hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Cleared S n (f i)) :
    Cleared S n (∑ i ∈ s, f i) := by
  unfold Cleared; rw [mul_sum]; exact S.sum_mem h

theorem absorb (h : Cleared S n (m * x)) : Cleared S (n*m) x := by
  unfold Cleared; rw [Nat.cast_mul, mul_assoc]; exact h

theorem mem_bot (h : Cleared (⊥ : Subring R) n x) : ∃ z : ℤ, n * x = z := by
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp h
  exact ⟨z,hz.symm⟩

end Cleared

theorem choose_intCast_mem [BinomialRing R] (S : Subring R) (c : ℤ) (j : ℕ) :
    Ring.choose (c : R) j ∈ S := by
  change Ring.choose (Int.castRingHom R c) j ∈ S
  rw [← Ring.map_choose]
  exact intCast_mem S _

theorem choose_cleared' [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j-1)) (Ring.choose a j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | ind j ih =>
  cases j with
  | zero =>
    rw [Ring.choose_zero_right]
    exact .of_mem (S.one_mem)
  | succ j =>
    have add (k : ℕ) : Cleared S (n ^ (2*j))
        (Ring.choose (a * k) (j+1) - k * Ring.choose a (j+1)) := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, Ring.choose_zero_succ, zero_mul, sub_zero]
        exact .zero
      | succ k hk =>
        rw [Nat.cast_succ, mul_add, mul_one, Ring.add_choose_eq _ (.all ..),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ, sum_range_succ']
        simp only [Nat.sub_self, tsub_zero, Ring.choose_zero_right, one_mul, mul_one]
        rw [add_mul, one_mul, add_right_comm _ (Ring.choose a (j+1)), add_sub_add_right_eq_sub, add_sub_assoc]
        refine Cleared.add (.sum fun i hi => ?_) hk
        rw [mem_range] at hi
        exact ((ih _ (by omega) (ha.mul_mem (natCast_mem _ _))).mul
          (ih _ (by omega) ha)).mono (by rw [← pow_add]; apply pow_dvd_pow; omega)
    obtain ⟨z,hz⟩ := ha.mem_bot
    specialize add n
    rw [mul_comm a, hz] at add
    have h := (Cleared.of_mem (choose_intCast_mem S z (j+1))).sub add
    rw [sub_sub_cancel] at h
    rw [show 2*(j+1)-1=2*j+1 by omega, pow_succ]
    exact h.absorb

theorem choose_cleared [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j)) (Ring.choose a j) :=
  (choose_cleared' S ha j).mono (pow_dvd_pow _ (by omega))

theorem denom_succ_dvd (m k : ℕ) :
    denom m k * (m+1) ∣ denom (m+1) (k+1) := by
  have hz : m+1 ≠ 0 := Nat.succ_ne_zero m
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (denom.ne_zero _ _) hz) (denom.ne_zero _ _)).mp fun p hp => ?_
  have hcnt : ∑ b ∈ range (m+1), (if p^(b+1) ∣ m+1 then 1 else 0) = (m+1).factorization p := by
    have : {b ∈ range (m+1) | p^(b+1) ∣ m+1} = range ((m+1).factorization p) := by
      ext
      rw [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hz, mem_range]
      have := Nat.factorization_lt p hz
      omega
    rw [sum_boole, this, card_range, Nat.cast_id]
  rw [Nat.factorization_mul (denom.ne_zero _ _) hz, Finsupp.add_apply,
    denom.factorization _ (Nat.le_succ m) hp, denom.factorization _ le_rfl hp,
    ← hcnt, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Nat.succ_div]
  split <;> omega

theorem succ_mul_choose [BinomialRing R] (r : R) (j : ℕ) :
    ((j+1:ℕ) : R) * Ring.choose r (j+1) = Ring.choose r j * (r-j) := by
  simpa using Ring.choose_smul_choose r (Nat.le_succ j)

theorem coeff_choose_sub_one [BinomialRing R] [BinomialRing R[X]] {S : Subring R} {b : R}
    (hb : b ∈ S) (j h : ℕ) :
    Cleared S (denom j h) ((Ring.choose (X * C b - 1) j).coeff h) := by
  induction j generalizing h with
  | zero =>
    rw [Ring.choose_zero_right, coeff_one]
    split
    · exact .of_mem S.one_mem
    · exact .zero
  | succ j ih =>
    set p := X * C b - 1
    have heq : (↑(j+1:ℕ) : R[X]) * (Ring.choose p (j+1) + Ring.choose p j) =
        Ring.choose p j * X * C b := by
      rw [mul_add, succ_mul_choose, Nat.cast_add, Nat.cast_one]
      unfold p
      ring
    rw [← map_natCast (C (R := R))] at heq
    replace heq := congrArg (fun q => AddMonoidAlgebra.coeff q h) heq
    rw [coeff_C_mul, coeff_add, coeff_mul_C] at heq
    suffices cur : Cleared S (denom (j+1) h)
        ((Ring.choose p (j+1)).coeff h + (Ring.choose p j).coeff h) by
      have := cur.sub ((ih h).mono (denom.dvd_mono (by omega) le_rfl))
      rwa [add_sub_cancel_right] at this
    cases h with
    | zero =>
      rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_add, add_comm _ (Ring.choose p j), ← Ring.choose_succ_succ, Ring.map_choose]
      have : constantCoeff (p + 1) = 0 := by simp [p]
      rw [this, Ring.choose_zero_succ]
      exact .zero
    | succ h =>
      refine Cleared.mono (Cleared.absorb ?_) (denom_succ_dvd j h)
      rw [heq, coeff_mul_X]
      exact (ih h).mul_mem hb

theorem coeff_choose_cleared [BinomialRing R] [BinomialRing R[X]]
    {S : Subring R} {a b : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (j h : ℕ) :
    Cleared S (n^(2*j) * denom j h) ((Ring.choose (C a + X * C b) j).coeff h) := by
  rw [show C a + X * C b = C (a+1) + (X * C b - 1) by rw [map_add, map_one]; ring,
    Ring.add_choose_eq _ (.all ..), finsetSum_coeff]
  refine Cleared.sum fun ij hij => ?_
  rw [← Ring.map_choose, coeff_C_mul]
  have := mem_antidiagonal.mp hij
  refine ((choose_cleared S (ha.add (.of_mem (one_mem _))) ij.1).mul
    (coeff_choose_sub_one hb ij.2 h)).mono ?_
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl)

def binDen (n j h : ℕ) : ℕ := n^(2*j) * denom j h

theorem binDen.pos {n : ℕ} (hn : 0 < n) (j h : ℕ) : 0 < binDen n j h :=
  mul_pos (pow_pos hn _) (denom.pos ..)

theorem binDen.mono {n j h j' h' : ℕ} (hj : j ≤ j') (hh : h ≤ h') :
    binDen n j h ∣ binDen n j' h' :=
  mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono hj hh)

def ClearsJet (S : Subring R) (r d : ℕ) (p : R[X]) : Prop :=
  ∀ h, h < r → Cleared S d (p.coeff h)

namespace ClearsJet
variable {S : Subring R} {p q : R[X]} {r d e : ℕ}

theorem mono (hp : ClearsJet S r d p) (h : d ∣ e) :
    ClearsJet S r e p :=
  fun i hi => (hp i hi).mono h

theorem mul (hp : ClearsJet S r d p) (hq : ClearsJet S r e q) :
    ClearsJet S r (d*e) (p*q) := by
  intro h hh
  rw [coeff_mul]
  refine Cleared.sum fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact (hp _ (by omega)).mul (hq _ (by omega))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (h : ∀ i ∈ s, ClearsJet S r d (f i)) :
    ClearsJet S r d (∑ i ∈ s, f i) := by
  intro j hj
  rw [finsetSum_coeff]
  exact Cleared.sum fun i hi => h i hi j hj

theorem C_mul {x : R} (hx : Cleared S d x) (hp : ClearsJet S r e p) :
    ClearsJet S r (d*e) (C x * p) := by
  intro h hh
  rw [coeff_C_mul]
  exact hx.mul (hp h hh)

theorem C_mul_mem {x : R} (hx : x ∈ S) (hp : ClearsJet S r e p) :
    ClearsJet S r e (C x * p) := by
  simpa only [one_mul] using hp.C_mul (Cleared.one_iff.mpr hx)

theorem choose [BinomialRing R] [BinomialRing R[X]]
    {a b : R} {n m j : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) (hj : j ≤ m) :
    ClearsJet S r (binDen n m r) (Ring.choose (C a + X * C b) j) :=
  fun h hh => (coeff_choose_cleared ha hb j h).mono (binDen.mono hj hh.le)
end ClearsJet

variable {m : ℕ}

section
variable [BinomialRing R]

noncomputable def cardinal (i : Fin m) (x : R) : R :=
  Ring.choose x i * Ring.choose ((↑(m-1 : ℕ) : R) - x) (m-1-i)

theorem map_cardinal {R' F : Type*} [CommRing R'] [BinomialRing R']
    [FunLike F R R'] [RingHomClass F R R']
    (f : F) (i : Fin m) (x : R) : f (cardinal i x) = cardinal i (f x) := by
  rw [cardinal, cardinal, map_mul, Ring.map_choose, Ring.map_choose, map_sub, map_natCast]

theorem cardinal_fin (i j : Fin m) :
    cardinal i (j.val : R) = if i = j then (1 : R) else 0 := by
  rw [cardinal, ← Nat.cast_sub (by omega), Ring.choose_natCast, Ring.choose_natCast]
  split
  next h => simp [h]
  next h =>
    obtain lt|lt := lt_or_gt_of_ne h
    · rw [Nat.choose_eq_zero_of_lt (show m-1-j < m-1-i by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega), Nat.cast_zero, zero_mul]

variable [BinomialRing R[X]]

theorem ClearsJet.cardinal {S : Subring R} {a b : R} {n r : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (i : Fin m) :
    ClearsJet S r (binDen n m r ^ 2) (cardinal i (C a + X * C b)) := by
  rw [sq, Torus.cardinal,
    show ↑(m-1 : ℕ) - (C a + X * C b) =
      C (↑(m-1 : ℕ) - a) + X * C (-b) by simp only [map_sub, map_natCast, map_neg]; ring]
  exact (ClearsJet.choose ha hb i.isLt.le).mul (.choose
    ((Cleared.of_mem (natCast_mem _ _)).sub ha) (S.neg_mem hb) (by omega))

end

noncomputable section

def interp (p : Fin m → K) : K[X] :=
  ∑ i, C (p i) * cardinal i X

theorem eval_cardinal (i : Fin m) (x : K) (p : K[X]) :
    (cardinal i p).eval x = cardinal i (p.eval x) :=
  map_cardinal (evalRingHom x) i p

theorem comp_cardinal (i : Fin m) (p q : K[X]) :
    (cardinal i p).comp q = cardinal i (p.comp q) :=
  map_cardinal (compRingHom q) i p

variable {L : Type*} [Field L] [CharZero L]

theorem polyMap_cardinal (i : Fin m) (p : K[X]) (f : K →+* L) :
    (cardinal i p).map f = cardinal i (p.map f) :=
  map_cardinal (mapRingHom f) i p

theorem interp_eval (p : Fin m → K) (x : K) :
    (interp p).eval x = ∑ i, p i * cardinal i x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_cardinal, eval_X]

theorem interp_comp (p : Fin m → K) (q : K[X]) :
    (interp p).comp q = ∑ i, C (p i) * cardinal i q := by
  simp only [interp, Polynomial.sum_comp, mul_comp, C_comp, comp_cardinal, X_comp]

theorem interp_map (p : Fin m → K) (f : K →+* L) :
    (interp p).map f = interp (fun i => f (p i)) := by
  simp only [interp, Polynomial.map_sum, Polynomial.map_mul, map_C, polyMap_cardinal, map_X]

theorem interp_eval_fin (p : Fin m → K) (i : Fin m) :
    (interp p).eval (i.val : K) = p i := by
  simp [interp_eval, cardinal_fin]

theorem natDegree_choose {q : K[X]} (hq : q.natDegree ≤ 1) (j : ℕ) :
    (Ring.choose q j).natDegree ≤ j := by
  induction j with
  | zero => rw [Ring.choose_zero_right, natDegree_one]
  | succ j ih =>
    have hu : IsUnit (↑(j+1:ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [← natDegree_C_mul_of_isUnit hu, map_natCast, succ_mul_choose]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le ..).trans (max_le hq (by simp))))

theorem natDegree_cardinal (i : Fin m) {q : K[X]} (hq : q.natDegree ≤ 1) :
    (cardinal i q).natDegree ≤ m-1 :=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_choose hq _)
    (natDegree_choose ((natDegree_sub_le ..).trans (max_le (by simp) hq)) _)).trans (by omega))

theorem natDegree_interp (hm : 0 < m) (p : Fin m → K) :
    (interp p).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le ..).trans (natDegree_cardinal i (le_of_eq natDegree_X)))) ?_
  omega

theorem interp_eq {q : K[X]} (hq : q.natDegree < m) :
    interp (fun i : Fin m => q.eval (i.val : K)) = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin m => (i.val : K))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    (fun i => interp_eval_fin ..) ?_
  rw [Fintype.card_fin]
  exact max_lt (natDegree_interp (by omega) _) hq

theorem cardinal_add (i : Fin m) (x y : K) :
    cardinal i (x+y) = ∑ j : Fin m, cardinal i (x+j.val) * cardinal j y := by
  have := i.isLt
  have deg : (cardinal i (C x + X)).natDegree < m :=
    (natDegree_cardinal i ((natDegree_add_le ..).trans (by simp))).trans_lt (by omega)
  simpa only [interp_eval, eval_cardinal, eval_add, eval_C, eval_X] using
    congrArg (eval y) (interp_eq deg).symm

theorem ClearsJet.interp {S : Subring K} {p : Fin m → K} (hp : ∀ i, p i ∈ S)
    {a b : K} {n r : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) :
    ClearsJet S r (binDen n m r ^ 2) ((interp p).comp (C a + X * C b)) := by
  rw [interp_comp]
  exact .sum fun i _ => ClearsJet.C_mul_mem (hp i) (.cardinal ha hb i)

end

theorem norm_choose (x : ℂ) (j : ℕ) :
    ‖Ring.choose x j‖ ≤ Real.exp (‖x‖ + j) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) j)
  rw [le_div_iff₀' (by positivity)]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (↑(j+1:ℕ) : ℝ) * ‖Ring.choose x (j+1)‖ =
        ‖Ring.choose x j‖ * ‖x-j‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, succ_mul_choose, norm_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (j.factorial : ℝ), mul_assoc, h,
      ← mul_assoc, pow_succ]
    have hx : ‖x-j‖ ≤ ‖x‖ + j := by simpa using norm_sub_le x (j:ℂ)
    exact (mul_le_mul ih hx (by positivity) (by positivity)).trans (by gcongr <;> omega)

theorem norm_cardinal (i : Fin m) (x : ℂ) :
    ‖cardinal i x‖ ≤ Real.exp (2 * (‖x‖ + m)) := by
  rw [cardinal, norm_mul]
  refine (mul_le_mul (norm_choose ..) (norm_choose ..) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := norm_sub_le (↑(m-1 : ℕ) : ℂ) x
  rw [Complex.norm_natCast] at h
  rw [Nat.cast_sub (show i.val ≤ m-1 by omega)]
  have : (↑(m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le ..
  linarith

theorem norm_interp_eval {p : Fin m → ℂ} {a : ℝ} (h : ∀ i, ‖p i‖ ≤ Real.exp a)
    (x : ℂ) :
    ‖(interp p).eval x‖ ≤ Real.exp (m + (a + 2 * (‖x‖ + m))) := by
  rw [interp_eval, Real.exp_add, Real.exp_add]
  refine (norm_sum_le_of_le _ (fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (norm_cardinal ..) (by positivity) (by positivity)))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)

theorem binDen.log_le {n : ℕ} (hn : 0 < n) (j h : ℕ) :
    Real.log (binDen n j h) ≤ 2 * j * Real.log n + 7 * j * (1 + Real.log h) := by
  rw [binDen, Nat.cast_mul, Real.log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero _ _)), Nat.cast_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact denom.log_bound ..

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end

-- PadicLogarithms.Torus.Flow
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial

structure Flow (Z : Type) [Fintype Z] [DecidableEq Z] where
  step {R : Type} [CommRing R] : R → Matrix Z Z R
  map_step {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (step x).map f = step (f x)
  step_zero {R : Type} [CommRing R] : step (0 : R) = 1
  step_add {R : Type} [CommRing R] (x y : R) : step (x+y) = step x * step y

namespace Flow

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
variable {R S : Type} [CommRing R] [CommRing S]

theorem map_apply (f : R →+* S) (x : R) (i j : Z) :
    f (F.step x i j) = F.step (f x) i j :=
  congrArg (fun A => A i j) (F.map_step f x)

def gen (R : Type) [CommRing R] : Matrix Z Z R :=
  .of fun i j => (F.step (X : R[X]) i j).coeff 1

theorem map_gen (f : R →+* S) :
    (F.gen R).map f = F.gen S := by
  ext i j
  simp only [gen, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map]
  have h := F.map_apply (mapRingHom f) X i j
  simp only [coe_mapRingHom, map_X] at h
  rw [h]

theorem eval_step (x : R) (i j : Z) :
    (F.step (X : R[X]) i j).eval x = F.step x i j := by
  have h := F.map_apply (evalRingHom x) X i j
  simpa using h

theorem gen_power_mem (A : Subring R) (h : ℕ) (i j : Z) :
    (F.gen R ^ h) i j ∈ A := by
  rw [← F.map_gen A.subtype, ← Matrix.map_pow _ _ _, Matrix.map_apply]
  exact Subtype.property _

theorem derivative_step [IsDomain R] [Infinite R] (i j : Z) :
    derivative (F.step (X : R[X]) i j) =
      ∑ k, C (F.gen R i k) * F.step X k j := by
  refine Polynomial.funext fun x => ?_
  have h : taylor x (F.step X i j) = F.step (taylor x X) i j :=
    F.map_apply (taylorAlgHom x).toRingHom X i j
  rw [← taylor_coeff_one, h, taylor_X, step_add, ← F.map_step C x,
    Matrix.mul_apply, finsetSum_coeff, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, coeff_mul_C, eval_mul, eval_C, eval_step]
  rfl

theorem gen_pow [IsDomain R] [Infinite R] (i j : Z) (h : ℕ) :
    (F.gen R ^ h) i j =
      (h.factorial : R) * (F.step (X : R[X]) i j).coeff h := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero,
      eval_step, step_zero]
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have heq := coeff_derivative (F.step (X : R[X]) i j) h
    rw [derivative_step, finsetSum_coeff] at heq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm _ (h.factorial : R), mul_assoc, mul_comm _ ((F.step X i j).coeff _),
      ← heq, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul, mul_left_comm]

theorem gen_pow_card :
    F.gen ℤ ^ Fintype.card Z = 0 := by
  have hnil : IsNilpotent (F.gen ℤ) := by
    refine ⟨univ.sup (fun ij : Z × Z =>
      (F.step (X : ℤ[X]) ij.1 ij.2).natDegree) + 1, ?_⟩
    ext i j
    rw [gen_pow, coeff_eq_zero_of_natDegree_lt, mul_zero, Matrix.zero_apply]
    refine Nat.lt_succ_of_le ?_
    exact le_sup (f := fun ij : Z × Z => (F.step (X : ℤ[X]) ij.1 ij.2).natDegree)
      (mem_univ (i,j))
  have cp : (F.gen ℤ).charpoly = X ^ Fintype.card Z :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h := Matrix.aeval_self_charpoly (F.gen ℤ)
  rwa [cp, map_pow, aeval_X] at h

theorem gen_pow_of_card_le (R : Type) [CommRing R] {h : ℕ} (hle : Fintype.card Z ≤ h) :
    F.gen R ^ h = 0 := by
  refine pow_eq_zero_of_le hle ?_
  rw [← F.map_gen (Int.castRingHom R), ← Matrix.map_pow, gen_pow_card]
  simp

def jet : R[X] →ₐ[R] Matrix Z Z R := aeval (F.gen R)

theorem jet_eq_sum (p : R[X]) :
    F.jet p = ∑ h ∈ range (Fintype.card Z), p.coeff h • F.gen R ^ h := by
  rw [jet, aeval_eq_sum_range' (n := Fintype.card Z + p.natDegree + 1) (by omega)]
  refine (sum_subset (range_mono (by omega)) (fun h hh hn => ?_)).symm
  rw [F.gen_pow_of_card_le R (not_lt.mp (mt mem_range.mpr hn)), smul_zero]

theorem jet_apply (p : R[X]) (i j : Z) :
    F.jet p i j = ∑ h ∈ range (Fintype.card Z), p.coeff h * (F.gen R ^ h) i j := by
  rw [jet_eq_sum, Matrix.sum_apply]
  rfl

theorem jet_mem (A : Subring R) {p : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h ∈ A)
    (i j : Z) : F.jet p i j ∈ A := by
  rw [jet_apply]
  exact A.sum_mem fun h₀ h₁ => A.mul_mem (h _ (mem_range.mp h₁)) (F.gen_power_mem ..)

theorem map_jet (f : R →+* S) (p : R[X]) :
    (F.jet p).map f = F.jet (p.map f) := by
  ext i j
  rw [Matrix.map_apply, jet_apply, jet_apply, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff_map, map_mul, ← F.map_gen f, ← Matrix.map_pow, Matrix.map_apply]

theorem jet_congr {p q : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h = q.coeff h) :
    F.jet p = F.jet q := by
  rw [jet_eq_sum, jet_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem jet_C_mul (x : R) (p : R[X]) :
    F.jet (C x * p) = x • F.jet p := by
  rw [← smul_eq_C_mul, map_smul]

theorem commute_gen [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) : Commute T (F.gen R) := by
  ext i j
  have eq : ∑ k, C (T i k) * F.step X k j = ∑ k, F.step X i k * C (T k j) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_step]
    exact congrArg (fun A => A i j) (h x)
  replace eq := congrArg (fun p => AddMonoidAlgebra.coeff p 1) eq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at eq
  exact eq

theorem commute_jet [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) (p : R[X]) : Commute T (F.jet p) := by
  rw [jet_eq_sum]
  exact Commute.sum_right _ _ _ fun i _ => ((F.commute_gen h).pow_right i).smul_right _

variable {K : Type} [Field K] [CharZero K]

theorem jet_exp {p : K[X]} {x : K}
    (hp : ∀ h < Fintype.card Z, p.coeff h = x ^ h / h.factorial) :
    F.jet p = F.step x := by
  ext i j
  rw [jet_apply, ← eval_step]
  set q := F.step (X : K[X]) i j
  rw [eval_eq_sum_range' (n := Fintype.card Z + q.natDegree + 1) (by omega)]
  have hf (h : ℕ) : (h.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  trans ∑ h ∈ range (Fintype.card Z), q.coeff h * x ^ h
  · refine sum_congr rfl fun h hh => ?_
    rw [hp h (mem_range.mp hh), gen_pow, ← mul_assoc, div_mul_cancel₀ _ (hf h), mul_comm]
  · refine sum_subset (range_mono (by omega)) (fun h _ hn => ?_)
    have hh := F.gen_pow (R := K) i j h
    rw [gen_pow_of_card_le _ _ (not_lt.mp (mt mem_range.mpr hn)), Matrix.zero_apply] at hh
    have : q.coeff h = 0 := (mul_eq_zero.mp hh.symm).resolve_left (hf h)
    rw [this, zero_mul]

end Flow

def pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) : R[X] :=
  ∑ h ∈ range t, monomial h (a h)

theorem coeff_pref {R : Type*} [Semiring R] {t h : ℕ} (a : ℕ → R) (hh : h < t) :
    (pref t a).coeff h = a h := by
  unfold pref
  rw [finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_range, if_pos hh]

theorem natDegree_pref {R : Type*} [Semiring R] {t : ℕ} (a : ℕ → R) (ht : 0 < t) :
    (pref t a).natDegree < t := by
  have : (pref t a).natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun h hh =>
      (natDegree_monomial_le ..).trans (by rw [mem_range] at hh; omega))
  omega

theorem eval_pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) (x : R) :
    (pref t a).eval x = ∑ h ∈ range t, a h * x^h := by
  simp [pref, eval_finsetSum]

def expPoly {K : Type*} [Field K] (t : ℕ) (x : K) : K[X] :=
  pref t (fun h => x ^ h / h.factorial)

def taylorPoly (t : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ[X] :=
  pref t (fun h => iteratedDeriv h f x / h.factorial)

theorem coeff_taylorPoly {t h : ℕ} (f : ℂ → ℂ) (x : ℂ) (hh : h < t) :
    (taylorPoly t f x).coeff h = iteratedDeriv h f x / h.factorial :=
  coeff_pref _ hh

theorem iteratedDeriv_wave (h : ℕ) (a x : ℂ) :
    iteratedDeriv h (fun z => Complex.exp (a*z)) x = a ^ h * Complex.exp (a*x) := by
  have he : iteratedDeriv h Complex.exp = Complex.exp := by
    induction h with
    | zero => simp
    | succ h ih => rwa [iteratedDeriv_succ', Complex.deriv_exp]
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp, he]

theorem taylorPoly_wave_zero (t : ℕ) (a : ℂ) :
    taylorPoly t (fun z => Complex.exp (a*z)) 0 = expPoly t a := by
  simp only [taylorPoly, iteratedDeriv_wave, mul_zero, Complex.exp_zero, mul_one, expPoly]

def entire : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}; add_mem' hf hg := Differentiable.add hf hg
  mul_mem' hf hg := Differentiable.mul hf hg
  algebraMap_mem' _ := differentiable_const _

abbrev Entire := ↥entire

def ev (x : ℂ) : Entire →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp entire.val

namespace Entire

theorem ext {f g : Entire} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

theorem diff (f : Entire) : Differentiable ℂ (fun x => ev x f) := f.property

def z : Entire := ⟨id, differentiable_id⟩

@[simp] theorem ev_z (x : ℂ) : ev x z = x := rfl

def poly : ℂ[X] →ₐ[ℂ] Entire := aeval z

@[simp] theorem ev_poly (x : ℂ) (p : ℂ[X]) : ev x (poly p) = p.eval x := by
  rw [poly, ← aeval_algHom_apply, ev_z]
  rfl

def shift (a : ℂ) : Entire →ₐ[ℂ] Entire where
  toFun f := ⟨fun x => ev (x+a) f, (diff f).comp (differentiable_id.add_const a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem ev_shift (x a : ℂ) (f : Entire) : ev x (shift a f) = ev (x+a) f := rfl

end Entire

def wave (a : ℂ) : Entire :=
  ⟨fun x => Complex.exp (a*x), by
    show Differentiable ℂ _
    fun_prop⟩

@[simp] theorem ev_wave (x a : ℂ) : ev x (wave a) = Complex.exp (a*x) := rfl

theorem wave_add (a b : ℂ) : wave (a+b) = wave a * wave b := by
  refine Entire.ext fun x => ?_
  rw [ev_wave, add_mul, Complex.exp_add, map_mul, ev_wave, ev_wave]

theorem coeff_taylorPoly_mul {t h : ℕ} (f g : ℂ → ℂ) (x : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : h < t) :
    (taylorPoly t (f*g) x).coeff h =
      (taylorPoly t f x * taylorPoly t g x).coeff h := by
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only
  rw [Nat.cast_choose _ (by omega), coeff_taylorPoly _ _ (by omega),
    coeff_taylorPoly _ _ (by omega)]
  have : (↑h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  field_simp

namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_const (x a : ℂ) :
    F.jet (taylorPoly (Fintype.card Z) (fun _ => a) x) =
      algebraMap ℂ (Matrix Z Z ℂ) a := by
  rw [← F.jet.commutes]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_const, algebraMap_eq, coeff_C]
  split
  next he => simp [he]
  next => simp

def eval (x : ℂ) : Entire →ₐ[ℂ] Matrix Z Z ℂ where
  toFun f := F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x)
  map_one' := (F.jet_const x 1).trans (map_one _)
  map_zero' := (F.jet_const x 0).trans (map_zero _)
  commutes' := F.jet_const x
  map_mul' f g := by
    rw [← map_mul]
    exact F.jet_congr fun _ hh =>
      coeff_taylorPoly_mul _ _ x (Entire.diff f) (Entire.diff g) hh
  map_add' f g := by
    rw [← map_add]
    refine F.jet_congr fun h hh => ?_
    rw [coeff_add, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh,
      ← add_div, ← iteratedDeriv_add (Entire.diff f).contDiff.contDiffAt
        (Entire.diff g).contDiff.contDiffAt]
    rfl

theorem eval_eq (x : ℂ) (f : Entire) :
    F.eval x f = F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x) := rfl

theorem eval_z (x : ℂ) : F.eval x Entire.z = F.jet (X + C x) := by
  rw [eval_eq]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh]
  change iteratedDeriv h id x / _ = _
  rw [iteratedDeriv_id, coeff_add, coeff_X, coeff_C]
  match h with
  | 0 | 1 => simp
  | _ + 2 => simp

theorem eval_poly (x : ℂ) (p : ℂ[X]) :
    F.eval x (Entire.poly p) = F.jet (p.comp (X + C x)) := by
  rw [Entire.poly, ← aeval_algHom_apply, eval_z, aeval_algHom_apply]
  rfl

theorem jet_expPoly {K : Type} [Field K] [CharZero K] {t : ℕ}
    (ht : Fintype.card Z ≤ t) (a : K) : F.jet (expPoly t a) = F.step a :=
  F.jet_exp fun _ hh => coeff_pref _ (hh.trans_le ht)

theorem eval_wave (x a : ℂ) :
    F.eval x (wave a) = Complex.exp (a*x) • F.step a := by
  rw [eval_eq, ← F.jet_expPoly le_rfl, ← jet_C_mul]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, coeff_C_mul, expPoly, coeff_pref _ hh]
  simp only [ev_wave, iteratedDeriv_wave]
  ring

def evalCost : ℝ :=
  1 + ∑ h ∈ range (Fintype.card Z), ∑ i, ∑ j, ‖(F.gen ℂ ^ h) i j‖

theorem evalCost_ge : 1 ≤ F.evalCost := by
  rw [evalCost]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_eval_le {x : ℂ} (hx : ‖x‖ ≤ 1) {f : Entire} {b : ℝ}
    (hf : ∀ y, ‖y‖ ≤ 2 → ‖ev y f‖ ≤ b) (i j : Z) :
    ‖F.eval x f i j‖ ≤ b * F.evalCost := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf 0 (by simp))
  have hs : ∀ y ∈ Metric.sphere x 1, ‖ev y f‖ ≤ b := by
    intro y hy
    apply hf
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    simpa using (norm_add_le (y-x) x).trans (show _ ≤ 2 by linarith)
  rw [eval_eq, jet_apply, evalCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
  rw [mul_sum]
  refine norm_sum_le_of_le _ (fun h hh => ?_)
  rw [coeff_taylorPoly _ _ (mem_range.mp hh), norm_mul, norm_div, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hb
  · rw [div_le_iff₀' (by positivity)]
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h one_pos
      (Entire.diff f).diffContOnCl hs
  · trans ∑ j, ‖(F.gen ℂ ^ h) i j‖
    · exact single_le_sum (f := fun j => ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ j)
    · exact single_le_sum (f := fun i => ∑ j, ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ i)

end Flow
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end
