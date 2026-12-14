import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.RankOne

/-!
# Rank three exceptional primes

The box count adapts the method of coh2noob's GuptaMurty1984ArtinPrimitiveRootFiniteSet
at revision 5e70e15cc55e742423faec38f645aa45532c6657 (Apache-2.0).
A collision between two exponent vectors produces a difference
vector translated by the constant vector K. This keeps all exponents natural.
-/

noncomputable section
namespace HBArtin
open Filter

namespace RankThree

private def value (e : Fin 3 → ℕ) : ℕ := ∏ i, base i ^ e i

private lemma value_factorization (e : Fin 3 → ℕ) (i : Fin 3) :
    (value e).factorization (base i) = e i := by
  have hinj : Function.Injective base := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp [base] at h ⊢
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (base_prime j).ne_zero),
    Finset.sum_eq_single i]
  · simp [Nat.factorization_pow, (base_prime i).factorization_self]
  · intro j _ hji
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hji (hinj ((Nat.prime_dvd_prime_iff_eq (base_prime i) (base_prime j)).mp
        ((base_prime i).dvd_of_dvd_pow hd)).symm)
  · simp

private lemma value_injective : Function.Injective value := by
  intro e f h
  funext i
  rw [← value_factorization e i, h, value_factorization]

private def diffNat (K : ℕ) (w : Fin 3 → ℕ) : ℕ :=
  Int.natAbs ((value w : ℤ) - (value (fun _ => K) : ℤ))

private lemma value_le {K : ℕ} {w : Fin 3 → ℕ} (hw : ∀ i, w i ≤ K) : value w ≤ 30 ^ K := by
  calc
    value w ≤ ∏ i, base i ^ K :=
      Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right (base_prime i).pos (hw i)
    _ = 30 ^ K := by
      rw [Finset.prod_pow, show (∏ i, base i) = 30 from by decide]

private lemma prime_count {K : ℕ} {w : Fin 3 → ℕ} (hw : ∀ i, w i < 2 * K) :
    (diffNat K w).primeFactors.card ≤ 10 * K := by
  by_cases hzero : diffNat K w = 0
  · simp [hzero]
  have hdiff : diffNat K w ≤ 30 ^ (2 * K) := by
    have h1 := value_le (K := 2*K) (w := w) fun i => (hw i).le
    have h2 := value_le (K := 2*K) (w := fun _ => K) fun _ => by omega
    unfold diffNat
    omega
  apply primeFactors_card_of_le_pow (Nat.pos_of_ne_zero hzero)
  refine hdiff.trans ?_
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- All the products lie among the at most d roots of unity of order dividing d. -/
private lemma collision {p K d : ℕ} (hp : p.Prime) (hd : 0 < d) (hK : d < K ^ 3)
    (hbase : ∀ i : Fin 3, (base i : ZMod p) ^ d = 1) :
    ∃ e f : Fin 3 → ℕ, (∀ i, e i < K) ∧ (∀ i, f i < K) ∧ e ≠ f ∧
      (value e : ZMod p) = (value f : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let E := Fintype.piFinset (fun _ : Fin 3 => Finset.range K)
  have hE : E.card = K ^ 3 := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  have hcard : (Polynomial.nthRootsFinset d (1 : ZMod p)).card < E.card := by
    rw [Polynomial.nthRootsFinset_def, hE]
    exact (Multiset.toFinset_card_le _).trans_lt ((Polynomial.card_nthRoots _ _).trans_lt hK)
  have hmem : ∀ e : Fin 3 → ℕ, (value e : ZMod p) ∈ Polynomial.nthRootsFinset d (1 : ZMod p) := by
    intro e
    rw [Polynomial.mem_nthRootsFinset hd, value, Nat.cast_prod, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm, pow_mul, hbase i, one_pow]
  obtain ⟨e, he, f, hf, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun e => (value e : ZMod p)) (fun e _ => hmem e)
  exact ⟨e, f, fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp he i),
    fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i), hne, heq⟩

/-- The translated vector w satisfies w + f = K + e in every coordinate.
The common nonzero factor corresponding to f cancels modulo p. -/
private lemma prime_cover {p K d : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hd : 0 < d) (hK : d < K ^ 3) (hbase : ∀ i : Fin 3, (base i : ZMod p) ^ d = 1) :
    ∃ w : Fin 3 → ℕ, (∀ i, w i < 2 * K) ∧ p ∈ (diffNat K w).primeFactors := by
  obtain ⟨e, f, he, hf, hne, heq⟩ := collision hp hd hK hbase
  let w : Fin 3 → ℕ := fun i => K + e i - f i
  have hw : ∀ i, w i < 2 * K := by
    intro i
    have := he i
    dsimp only [w]
    omega
  have hval : value f * value w = value e * value (fun _ => K) := by
    unfold value
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hf i
    rw [← pow_add, ← pow_add, show f i + w i = e i + K from by dsimp only [w]; omega]
  have hne0 : diffNat K w ≠ 0 := by
    have : value w ≠ value (fun _ => K) := by
      intro hequal
      have h' := value_injective hequal
      apply hne
      funext i
      have hi : K + e i - f i = K := congrFun h' i
      have := hf i
      omega
    unfold diffNat
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (value w : ZMod p) = (value (fun _ => K) : ZMod p) := by
    have hf0 : (value f : ZMod p) ≠ 0 := by
      rw [value, Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (base_ne_zero hp5 i)
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hval
    rw [Nat.cast_mul, Nat.cast_mul, heq] at hcast
    exact mul_left_cancel₀ hf0 hcast
  have hdvd : p ∣ diffNat K w := by
    have hz0 : (((value w : ℤ) - (value (fun _ => K) : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hmod
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0))
  exact ⟨w, hw, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne0⟩⟩

/-- There are at most eight times K cubed vectors and at most ten times
K primes for each difference. -/
private lemma card_le {X K : ℕ} {δ : ℝ} (hK : sizeThree X δ < (K : ℝ) ^ 3) :
    (exception X (smallThree X δ)).card ≤ 80 * K ^ 4 := by
  classical
  let W := Fintype.piFinset (fun _ : Fin 3 => Finset.range (2 * K))
  have hW : W.card = (2 * K) ^ 3 := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  have hsub : exception X (smallThree X δ) ⊆ W.biUnion (fun w => (diffNat K w).primeFactors) := by
    intro p hp
    obtain ⟨_, hpr, hp5, d, hd, hsize, hbase⟩ := Finset.mem_filter.mp hp
    have hK' : d < K ^ 3 := by exact_mod_cast hsize.trans_lt hK
    obtain ⟨w, hw, hmem⟩ := prime_cover hpr hp5 hd hK' hbase
    exact Finset.mem_biUnion.mpr ⟨w, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (hw i), hmem⟩
  calc
    (exception X (smallThree X δ)).card ≤
        (W.biUnion (fun w => (diffNat K w).primeFactors)).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, (diffNat K w).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ W, 10 * K := Finset.sum_le_sum fun w hw =>
      prime_count fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hw i)
    _ = 80 * K ^ 4 := by rw [Finset.sum_const, hW, smul_eq_mul]; ring

private lemma real_card_le {X : ℕ} {δ : ℝ} (hd : δ ≤ 1/10) (hX : 1 ≤ X) :
    ((exception X (smallThree X δ)).card : ℝ) ≤
      1280 * (X : ℝ) ^ (((3/4 : ℝ) - δ) / 3 * 4) := by
  let α : ℝ := (3/4 - δ) / 3
  let Y : ℝ := (X : ℝ) ^ α
  let K := ⌊Y⌋₊ + 1
  have hY : 1 ≤ Y := Real.one_le_rpow (by exact_mod_cast hX) (by unfold α; linarith)
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hYK : Y < (K : ℝ) := by
    unfold K
    push_cast
    exact Nat.lt_floor_add_one _
  have hKY : (K : ℝ) ≤ 2 * Y := by
    unfold K
    push_cast
    linarith [Nat.floor_le hY0]
  have h3 : sizeThree X δ = Y ^ 3 := by
    unfold sizeThree Y α
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hK : sizeThree X δ < (K : ℝ) ^ 3 := by
    rw [h3]
    exact pow_lt_pow_left₀ hYK hY0 (by decide)
  calc
    ((exception X (smallThree X δ)).card : ℝ) ≤ 80 * (K : ℝ) ^ 4 := by
      exact_mod_cast card_le hK
    _ ≤ 80 * (2 * Y) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKY _) (by norm_num)
    _ = 1280 * (X : ℝ) ^ (((3/4 : ℝ) - δ) / 3 * 4) := by
      unfold Y α
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      push_cast
      ring

end RankThree

theorem rank_three {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/10) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((exception X (smallThree X δ)).card : ℝ) ≤ ε * mass X := by
  filter_upwards [eventually_ge_atTop 1, eventually_const_rpow_le_mass 1280
    (θ := ((3/4 : ℝ) - δ) / 3 * 4) (by linarith) ε he] with X hX h
  exact (RankThree.real_card_le hd hX).trans h

end HBArtin
