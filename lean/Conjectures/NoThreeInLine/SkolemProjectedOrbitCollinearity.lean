import Mathlib

namespace SkolemProjectedOrbitCollinearityAux

private lemma kronecker_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (n : ℕ) :
    (Matrix.kroneckerMap (· * ·) A A) ^ n = Matrix.kroneckerMap (· * ·) (A ^ n) (A ^ n) := by
  induction n with
  | zero =>
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp [Matrix.one_apply, Matrix.kroneckerMap_apply]
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

private lemma det_eq_linear_functional {d : ℕ} (A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ)
    (u v w : Fin (d + 2) → ℤ) (n : ℕ) :
    let point := fun (k : ℕ) (s : Fin (d + 2) → ℤ) => (A ^ k).mulVec s
    let det := fun k : ℕ =>
      (point k v 0 - point k u 0) * (point k w 1 - point k u 1) -
      (point k v 1 - point k u 1) * (point k w 0 - point k u 0)
    let K := Matrix.kroneckerMap (· * ·) A A
    let x := fun i => v i - u i
    let y := fun j => w j - u j
    det n = ∑ p : Fin (d + 2) × Fin (d + 2),
      ((K ^ n) (0, 1) p - (K ^ n) (1, 0) p) * (x p.1 * y p.2) := by
  intro point det K x y
  have hdiff : ∀ (r : Fin (d + 2)) (s : Fin (d + 2) → ℤ),
      point n s r - point n u r = ∑ i : Fin (d + 2), (A ^ n) r i * (s i - u i) := by
    intro r s
    simp only [point, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1 : point n v 0 - point n u 0 = ∑ i : Fin (d + 2), (A ^ n) 0 i * x i := hdiff 0 v
  have h2 : point n w 1 - point n u 1 = ∑ j : Fin (d + 2), (A ^ n) 1 j * y j := hdiff 1 w
  have h3 : point n v 1 - point n u 1 = ∑ i : Fin (d + 2), (A ^ n) 1 i * x i := hdiff 1 v
  have h4 : point n w 0 - point n u 0 = ∑ j : Fin (d + 2), (A ^ n) 0 j * y j := hdiff 0 w
  dsimp only [det]
  rw [h1, h2, h3, h4, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_sub_distrib]
  have huniv : (Finset.univ : Finset (Fin (d + 2))) ×ˢ (Finset.univ : Finset (Fin (d + 2))) =
      Finset.univ := Finset.univ_product_univ
  rw [huniv]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [K]
  rw [kronecker_pow, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  ring

private lemma mat_pow_recurrence {α : Type*} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℤ) :
    let N := Fintype.card α
    ∀ n : ℕ, K ^ (n + N) = ∑ i : Fin N, (- K.charpoly.coeff i.val) • K ^ (n + i.val) := by
  intro N
  have hmon : K.charpoly.Monic := Matrix.charpoly_monic K
  have hdeg : K.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim K
  have hch : Polynomial.aeval K K.charpoly = 0 := Matrix.aeval_self_charpoly K
  have haeval : Polynomial.aeval K K.charpoly =
      ∑ i ∈ Finset.range (N + 1), K.charpoly.coeff i • K ^ i :=
    Polynomial.aeval_eq_sum_range' (show K.charpoly.natDegree < N + 1 by omega) K
  rw [haeval, Finset.sum_range_succ, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff,
    one_smul, hdeg] at hch
  have hKN : K ^ N = ∑ i : Fin N, (- K.charpoly.coeff i.val) • K ^ i.val := by
    have h1 : K ^ N = - ∑ i ∈ Finset.range N, K.charpoly.coeff i • K ^ i := eq_neg_of_add_eq_zero_right hch
    rw [h1, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_smul]
  intro n
  rw [pow_add, hKN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, ← pow_add]

end SkolemProjectedOrbitCollinearityAux

open SkolemProjectedOrbitCollinearityAux

theorem Conjectures.NoThreeInLine.SkolemProjectedOrbitCollinearity :
(
  let tw := (fun (n x : ℕ) => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) n);
  let rS := (fun (N : ℕ) (c s : Fin N → ℤ) (j : Fin N) => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i));
  let rQ := (fun (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) => if h : 0 < N then (rS N c)^[k] u0 ⟨0, h⟩ else 0);
  let SB := (fun (B : ℕ → ℕ → ℕ) => ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) → (∃ k, rQ N c u0 k = 0) → ∃ k ≤ B N M, rQ N c u0 k = 0);
  let rL := (fun (c u0 : List ℤ) (k : ℕ) => rQ c.length (fun i => c.get i) (fun i => u0.getD i 0) k);
  let LR := (fun {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) => ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i));
  let CP := (fun {k : ℕ} (a : Fin k → ℤ) => (Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ) : Polynomial ℚ));
  let SR := (fun (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) => LR a u ∧ (CP a).Separable ∧ (CP a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H);
  let tB := (fun (d : ℕ) => (2 * d) ^ (d + 1));
  let ZP := (fun (f : ℕ → ℤ) (L B : ℕ) => ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0));
  let sP := (fun (N : ℕ) => (tB N.factorial).factorial);
  let SZP := (fun (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) => ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) → 0 < P N ∧ ZP (rQ N c u0) (P N) (B N M));
  let sE := (fun (N M : ℕ) => let F := N.factorial; let P := ((2 * F) ^ (F + 1)).factorial; let R := (N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)); let T := ((N + 1) * ((F + 1) * 2 ^ 2 ^ tw 4 (N + N + F + 440)) * (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1); (N + 1) * (P * (T + 1)) + N + P);
  let rT := (fun (a w : List ℤ) => w.tail ++ [(List.zipWith (· * ·) a w).sum]);
  let lR := (fun (a init : List ℤ) (m : ℕ) => ((rT a)^[m] init).headD 0);
  let SL := (fun (a init : List ℤ) => init.length = a.length ∧ (CP fun i : Fin a.length => a.get i).Separable ∧ (CP fun i : Fin a.length => a.get i).coeff 0 ≠ 0);
  let sX := (fun (k H : ℕ) => (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490));
  (ComputablePred fun p : List ℤ × List ℤ => ∃ k, rL p.1 p.2 k = 0) ∧
  (∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ), rL p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2) ∧
  SB sE ∧ Computable₂ sE ∧
  (∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, SL a init → (f (a, init) = true ↔ ∀ m, 0 ≤ lR a init m)) ∧
  SZP sP sE ∧
  ((∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), SR k H a u → (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, sX k H ≤ m → 0 ≤ u m) ∧
  (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), SR k H a u → (∀ m ≤ sX k H, 0 ≤ u m) → ∀ m, 0 ≤ u m))
) → (
  ∀ d : ℕ, ∀ A : Matrix (Fin (d+2)) (Fin (d+2)) ℤ,
        ∀ u v w : Fin (d+2) → ℤ,
        let point := fun (n : ℕ) (s : Fin (d+2) → ℤ) => (A^n).mulVec s
        let det := fun n : ℕ =>
          (point n v 0 - point n u 0) * (point n w 1 - point n u 1) -
          (point n v 1 - point n u 1) * (point n w 0 - point n u 0)
        ∃ B P : ℕ, 0 < P ∧ ∀ n ≥ B, (det (n+P) = 0 ↔ det n = 0)
) := by
  intro hSkolem d A u v w point det
  have hSZP := hSkolem.2.2.2.2.2.1
  let K : Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℤ :=
    Matrix.kroneckerMap (· * ·) A A
  let N : ℕ := Fintype.card (Fin (d + 2) × Fin (d + 2))
  have hN_pos : 0 < N := by
    dsimp only [N]
    rw [Fintype.card_prod, Fintype.card_fin]
    positivity
  let x : Fin (d + 2) → ℤ := fun i => v i - u i
  let y : Fin (d + 2) → ℤ := fun j => w j - u j
  let L : Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℤ → ℤ :=
    fun M => ∑ p : Fin (d + 2) × Fin (d + 2), (M (0, 1) p - M (1, 0) p) * (x p.1 * y p.2)
  have hdet_eq : ∀ n : ℕ, det n = L (K ^ n) := fun n =>
    det_eq_linear_functional A u v w n
  have hL_sum : ∀ (S : Finset (Fin N)) (f : Fin N → ℤ)
      (g : Fin N → Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℤ),
      L (∑ i ∈ S, f i • g i) = ∑ i ∈ S, f i * L (g i) := by
    intro S f g
    dsimp only [L]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hrec : ∀ n : ℕ, det (n + N) = ∑ i : Fin N, (- K.charpoly.coeff i.val) * det (n + i.val) := by
    intro n
    rw [hdet_eq (n + N), mat_pow_recurrence K n, hL_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdet_eq]
  let c : Fin N → ℤ := fun i => - K.charpoly.coeff (Fin.rev i).val
  let u0 : Fin N → ℤ := fun i => det i.val
  let rS := fun (N : ℕ) (c s : Fin N → ℤ) (j : Fin N) =>
    if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)
  let rQ := fun (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) =>
    if h : 0 < N then (rS N c)^[k] u0 ⟨0, h⟩ else 0
  have hiter : ∀ k : ℕ, ∀ j : Fin N, (rS N c)^[k] u0 j = det (k + j.val) := by
    intro k
    induction k with
    | zero =>
      intro j
      simp [u0]
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply']
      dsimp only [rS]
      by_cases hlt : j.val + 1 < N
      · simp only [hlt, dite_true]
        rw [ih ⟨j.val + 1, hlt⟩]
        congr 1
        dsimp only
        omega
      · simp only [hlt, dite_false]
        have hj_eq : j.val + 1 = N := by omega
        have hsum_eq : (∑ i : Fin N, c i * (rS N c)^[m] u0 (Fin.rev i)) =
            ∑ i : Fin N, (- K.charpoly.coeff (Fin.rev i).val) * det (m + (Fin.rev i).val) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ih (Fin.rev i)]
        rw [hsum_eq]
        have hperm := Equiv.sum_comp Fin.revPerm (fun i : Fin N => (- K.charpoly.coeff i.val) * det (m + i.val))
        have hrev_eq : (∑ i : Fin N, (- K.charpoly.coeff (Fin.rev i).val) * det (m + (Fin.rev i).val)) =
            ∑ i : Fin N, (- K.charpoly.coeff i.val) * det (m + i.val) := hperm
        rw [hrev_eq, ← hrec m]
        congr 1
        omega
  have hrQ_eq : ∀ k : ℕ, rQ N c u0 k = det k := by
    intro k
    dsimp only [rQ]
    simp only [hN_pos, dite_true]
    rw [hiter k ⟨0, hN_pos⟩]
    simp
  let M : ℕ := Finset.univ.sup (fun i : Fin N => max (c i).natAbs (u0 i).natAbs)
  have hc_bd : ∀ i : Fin N, |c i| ≤ (M : ℤ) := by
    intro i
    have h1 : (c i).natAbs ≤ M :=
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin N => max (c i).natAbs (u0 i).natAbs) (Finset.mem_univ i))
    have h2 : ((c i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1
    rwa [Int.natCast_natAbs] at h2
  have hu0_bd : ∀ i : Fin N, |u0 i| ≤ (M : ℤ) := by
    intro i
    have h1 : (u0 i).natAbs ≤ M :=
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin N => max (c i).natAbs (u0 i).natAbs) (Finset.mem_univ i))
    have h2 : ((u0 i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1
    rwa [Int.natCast_natAbs] at h2
  obtain ⟨hP_pos, hZP⟩ := hSZP N M c u0 hc_bd hu0_bd
  have hconcl : ∀ (P B0 : ℕ), 0 < P →
      (∀ k k', B0 < k → B0 < k' → k % P = k' % P → (rQ N c u0 k = 0 ↔ rQ N c u0 k' = 0)) →
      ∃ B P' : ℕ, 0 < P' ∧ ∀ n ≥ B, (det (n + P') = 0 ↔ det n = 0) := by
    intro P B0 hP0 hZP0
    refine ⟨B0 + 1, P, hP0, fun n hn => ?_⟩
    have hiff := hZP0 (n + P) n (by omega) (by omega) (Nat.add_mod_right n P)
    simpa [hrQ_eq] using hiff
  exact hconcl _ _ hP_pos hZP
