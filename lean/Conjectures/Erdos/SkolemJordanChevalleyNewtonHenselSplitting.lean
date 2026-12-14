import Mathlib

private lemma aeval_mem_adjoin_singleton {A : Type} [CommRing A] [Algebra ℚ A]
    {T s : A} (hs : s ∈ Algebra.adjoin ℚ ({T} : Set A)) (p : Polynomial ℚ) :
    Polynomial.aeval s p ∈ Algebra.adjoin ℚ ({T} : Set A) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
  | monomial n c =>
      rw [Polynomial.aeval_monomial]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (Subalgebra.pow_mem _ hs n)

private lemma pow_add_taylor {A : Type} [CommRing A] (x y : A) :
    ∀ n : ℕ, ∃ r : A, (x + y) ^ (n + 1) = x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * y + y ^ 2 * r
  | 0 => ⟨0, by ring⟩
  | n + 1 => by
      obtain ⟨r, hr⟩ := pow_add_taylor x y n
      refine ⟨((n + 1 : ℕ) : A) * x ^ n + r * (x + y), ?_⟩
      calc
        (x + y) ^ (n + 2) = (x + y) ^ (n + 1) * (x + y) := by rw [pow_succ]
        _ = (x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * y + y ^ 2 * r) * (x + y) := by rw [hr]
        _ = x ^ (n + 2) + ((n + 2 : ℕ) : A) * x ^ (n + 1) * y +
              y ^ 2 * (((n + 1 : ℕ) : A) * x ^ n + r * (x + y)) := by
            push_cast
            ring

private lemma aeval_add_taylor {A : Type} [CommRing A] [Algebra ℚ A]
    (x y : A) (f : Polynomial ℚ) :
    ∃ r : A, Polynomial.aeval (x + y) f =
      Polynomial.aeval x f + Polynomial.aeval x f.derivative * y + y ^ 2 * r := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨rp, hrp⟩ := hp
      obtain ⟨rq, hrq⟩ := hq
      refine ⟨rp + rq, ?_⟩
      rw [map_add, Polynomial.derivative_add, map_add, map_add, hrp, hrq]
      ring
  | monomial n c =>
      cases n with
      | zero =>
          refine ⟨0, ?_⟩
          rw [Polynomial.monomial_zero_left, Polynomial.derivative_C, map_zero,
            Polynomial.aeval_C, Polynomial.aeval_C]
          ring
      | succ m =>
          obtain ⟨r, hr⟩ := pow_add_taylor x y m
          refine ⟨algebraMap ℚ A c * r, ?_⟩
          rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial,
            Polynomial.aeval_monomial, Polynomial.aeval_monomial, hr]
          simp only [Nat.succ_sub_one, map_mul, map_natCast]
          ring

private lemma exists_nonzero_const_annihilator {A : Type} [CommRing A] [Algebra ℚ A]
    {T : A} (hT : IsUnit T) :
    ∀ n : ℕ, ∀ g : Polynomial ℚ, g.natDegree ≤ n → g ≠ 0 → Polynomial.aeval T g = 0 →
      ∃ c : ℚ, c ≠ 0 ∧ ∃ q : Polynomial ℚ,
        algebraMap ℚ A c + T * Polynomial.aeval T q = 0
  | 0, g, hdeg, hg0, hgaeval => by
      have hge : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
      have hcoeff : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg0
        rw [hge, hc, map_zero]
      refine ⟨g.coeff 0, hcoeff, 0, ?_⟩
      have h0 : algebraMap ℚ A (g.coeff 0) = 0 := by
        rw [hge, Polynomial.aeval_C] at hgaeval
        exact hgaeval
      rw [h0, map_zero, mul_zero, add_zero]
  | n + 1, g, hdeg, hg0, hgaeval => by
      by_cases hc : g.coeff 0 = 0
      · have hsplit : Polynomial.X * g.divX = g := by
          have h := Polynomial.X_mul_divX_add g
          rw [hc, map_zero, add_zero] at h
          exact h
        have hdiv_ne : g.divX ≠ 0 := by
          intro hd
          apply hg0
          rw [← hsplit, hd, mul_zero]
        have hdiv_deg : g.divX.natDegree ≤ n := by
          have h1 : g.natDegree = g.divX.natDegree + 1 := by
            nth_rw 1 [← hsplit]
            exact Polynomial.natDegree_X_mul hdiv_ne
          omega
        have hdiv_aeval : Polynomial.aeval T g.divX = 0 := by
          have hmul : T * Polynomial.aeval T g.divX = 0 := by
            have h := congrArg (Polynomial.aeval T) hsplit
            rw [map_mul, Polynomial.aeval_X, hgaeval] at h
            exact h
          obtain ⟨u, rfl⟩ := hT
          have h := congrArg (fun z => (↑u⁻¹ : A) * z) hmul
          simpa [← mul_assoc] using h
        exact exists_nonzero_const_annihilator hT n g.divX hdiv_deg hdiv_ne hdiv_aeval
      · refine ⟨g.coeff 0, hc, g.divX, ?_⟩
        have h := congrArg (Polynomial.aeval T) (Polynomial.X_mul_divX_add g)
        rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hgaeval, add_comm] at h
        exact h

private lemma skolem_jc_part1 (A : Type) [CommRing A] [Algebra ℚ A]
    (T : A) (f : Polynomial ℚ) (k : ℕ)
    (hT : IsUnit T) (hcop : IsCoprime f f.derivative) (_hk : 1 ≤ k)
    (hfk : (Polynomial.aeval T f) ^ k = 0) :
    ∃ S N : A, S ∈ Algebra.adjoin ℚ ({T} : Set A) ∧ N ∈ Algebra.adjoin ℚ ({T} : Set A) ∧
      Polynomial.aeval S f = 0 ∧ IsUnit S ∧ T = S * (1 + N) ∧ N ^ k = 0 := by
  have hfne : f ≠ 0 := by
    intro hf0
    obtain ⟨a, b, hab⟩ := hcop
    rw [hf0, Polynomial.derivative_zero, mul_zero, mul_zero, add_zero] at hab
    exact zero_ne_one hab
  obtain ⟨u, v, huv⟩ := hcop
  let x0 : A := Polynomial.aeval T f
  let Sseq : ℕ → A := Nat.rec T (fun _ s => s - Polynomial.aeval s (v * f))
  have hTmem : T ∈ Algebra.adjoin ℚ ({T} : Set A) :=
    Algebra.subset_adjoin (Set.mem_singleton T)
  have hSseq : ∀ m : ℕ,
      Sseq m ∈ Algebra.adjoin ℚ ({T} : Set A) ∧
      x0 ∣ Sseq m - T ∧
      x0 ^ (2 ^ m) ∣ Polynomial.aeval (Sseq m) f := by
    intro m
    induction m with
    | zero =>
        refine ⟨hTmem, ?_, ?_⟩
        · simp [Sseq]
        · simp [Sseq, x0]
    | succ m ih =>
        obtain ⟨hmem, hdiff, hpow⟩ := ih
        set s : A := Sseq m
        have hstep : Sseq (m + 1) = s - Polynomial.aeval s (v * f) := rfl
        have hmem' : Sseq (m + 1) ∈ Algebra.adjoin ℚ ({T} : Set A) := by
          rw [hstep]
          exact Subalgebra.sub_mem _ hmem (aeval_mem_adjoin_singleton hmem (v * f))
        have hx0_dvd_fs : x0 ∣ Polynomial.aeval s f :=
          dvd_trans (dvd_pow_self x0 (pow_ne_zero m (by norm_num))) hpow
        have hdiff' : x0 ∣ Sseq (m + 1) - T := by
          have hrew : Sseq (m + 1) - T = (s - T) - Polynomial.aeval s v * Polynomial.aeval s f := by
            rw [hstep, map_mul]
            ring
          rw [hrew]
          exact dvd_sub hdiff (dvd_mul_of_dvd_right hx0_dvd_fs _)
        have hpow' : x0 ^ (2 ^ (m + 1)) ∣ Polynomial.aeval (Sseq (m + 1)) f := by
          let y : A := - (Polynomial.aeval s v * Polynomial.aeval s f)
          have hsy : Sseq (m + 1) = s + y := by
            rw [hstep, map_mul]
            dsimp [y]
            ring
          obtain ⟨r, hr⟩ := aeval_add_taylor s y f
          have huvs : Polynomial.aeval s u * Polynomial.aeval s f +
              Polynomial.aeval s v * Polynomial.aeval s f.derivative = 1 := by
            have h := congrArg (Polynomial.aeval s) huv
            simpa [map_add, map_mul] using h
          have hfs2 : (Polynomial.aeval s f) ^ 2 ∣ Polynomial.aeval (Sseq (m + 1)) f := by
            refine ⟨Polynomial.aeval s u + (Polynomial.aeval s v) ^ 2 * r, ?_⟩
            rw [hsy, hr]
            dsimp [y]
            calc
              Polynomial.aeval s f +
                  Polynomial.aeval s f.derivative * -(Polynomial.aeval s v * Polynomial.aeval s f) +
                  (-(Polynomial.aeval s v * Polynomial.aeval s f)) ^ 2 * r
                  = Polynomial.aeval s f * (1 - Polynomial.aeval s v * Polynomial.aeval s f.derivative) +
                      (Polynomial.aeval s f) ^ 2 * ((Polynomial.aeval s v) ^ 2 * r) := by ring
              _ = Polynomial.aeval s f * (Polynomial.aeval s u * Polynomial.aeval s f) +
                      (Polynomial.aeval s f) ^ 2 * ((Polynomial.aeval s v) ^ 2 * r) := by
                    have hsub : 1 - Polynomial.aeval s v * Polynomial.aeval s f.derivative =
                        Polynomial.aeval s u * Polynomial.aeval s f := by
                      linear_combination -huvs
                    rw [hsub]
              _ = (Polynomial.aeval s f) ^ 2 * (Polynomial.aeval s u + (Polynomial.aeval s v) ^ 2 * r) := by
                    ring
          have hsq : x0 ^ (2 ^ (m + 1)) ∣ (Polynomial.aeval s f) ^ 2 := by
            have hexp : x0 ^ (2 ^ (m + 1)) = (x0 ^ (2 ^ m)) ^ 2 := by
              rw [← pow_mul, pow_succ]
            rw [hexp]
            exact pow_dvd_pow_of_dvd hpow 2
          exact dvd_trans hsq hfs2
        exact ⟨hmem', hdiff', hpow'⟩
  let S : A := Sseq k
  have hSmem : S ∈ Algebra.adjoin ℚ ({T} : Set A) := (hSseq k).1
  have hSdiff : x0 ∣ S - T := (hSseq k).2.1
  have hSf : Polynomial.aeval S f = 0 := by
    have hkle : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h0dvd : x0 ^ k ∣ Polynomial.aeval S f := dvd_trans (pow_dvd_pow x0 hkle) (hSseq k).2.2
    rw [show x0 ^ k = 0 from hfk] at h0dvd
    exact zero_dvd_iff.mp h0dvd
  have hgk_ne : f ^ k ≠ 0 := pow_ne_zero k hfne
  have hgk_aeval : Polynomial.aeval T (f ^ k) = 0 := by
    rw [map_pow]
    exact hfk
  obtain ⟨c, hc0, q, hcq⟩ :=
    exists_nonzero_const_annihilator hT (f ^ k).natDegree (f ^ k) le_rfl hgk_ne hgk_aeval
  let Tinv : A := - algebraMap ℚ A c⁻¹ * Polynomial.aeval T q
  have hTinv_mem : Tinv ∈ Algebra.adjoin ℚ ({T} : Set A) := by
    dsimp [Tinv]
    exact Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ (Subalgebra.algebraMap_mem _ c⁻¹))
      (aeval_mem_adjoin_singleton hTmem q)
  have hTTinv : T * Tinv = 1 := by
    have hTq : T * Polynomial.aeval T q = - algebraMap ℚ A c := by
      linear_combination hcq
    calc
      T * Tinv = algebraMap ℚ A c⁻¹ * (-(T * Polynomial.aeval T q)) := by
            dsimp [Tinv]
            ring
      _ = algebraMap ℚ A c⁻¹ * algebraMap ℚ A c := by rw [hTq, neg_neg]
      _ = algebraMap ℚ A (c⁻¹ * c) := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
  let D : A := T - S
  have hDmem : D ∈ Algebra.adjoin ℚ ({T} : Set A) := Subalgebra.sub_mem _ hTmem hSmem
  have hx0_dvd_D : x0 ∣ D := by
    obtain ⟨r, hr⟩ := hSdiff
    refine ⟨-r, ?_⟩
    dsimp [D]
    linear_combination -hr
  have hDk : D ^ k = 0 := by
    obtain ⟨r, hr⟩ := hx0_dvd_D
    rw [hr, mul_pow, show x0 ^ k = 0 from hfk, zero_mul]
  let w : A := Tinv * D
  have hwmem : w ∈ Algebra.adjoin ℚ ({T} : Set A) := Subalgebra.mul_mem _ hTinv_mem hDmem
  have hwk : w ^ k = 0 := by
    dsimp [w]
    rw [mul_pow, hDk, mul_zero]
  let U : A := (Finset.range k).sum (fun j => w ^ j)
  have hUmem : U ∈ Algebra.adjoin ℚ ({T} : Set A) :=
    Subalgebra.sum_mem _ (fun j _ => Subalgebra.pow_mem _ hwmem j)
  have h1wU : (1 - w) * U = 1 := by
    have hgeom : U * (w - 1) = w ^ k - 1 := geom_sum_mul w k
    linear_combination -hgeom - hwk
  let Sinv : A := Tinv * U
  have hSinv_mem : Sinv ∈ Algebra.adjoin ℚ ({T} : Set A) := Subalgebra.mul_mem _ hTinv_mem hUmem
  have hSSinv : S * Sinv = 1 := by
    have hS_eq : S = T * (1 - w) := by
      dsimp [w, D]
      calc
        S = T - (T - S) := by ring
        _ = T - (T * Tinv) * (T - S) := by rw [hTTinv, one_mul]
        _ = T * (1 - Tinv * (T - S)) := by ring
    calc
      S * Sinv = (T * (1 - w)) * (Tinv * U) := by rw [hS_eq]
      _ = (T * Tinv) * ((1 - w) * U) := by ring
      _ = 1 := by rw [hTTinv, h1wU, mul_one]
  have hSunit : IsUnit S := ⟨Units.mkOfMulEqOne S Sinv hSSinv, rfl⟩
  let N : A := Sinv * D
  have hNmem : N ∈ Algebra.adjoin ℚ ({T} : Set A) := Subalgebra.mul_mem _ hSinv_mem hDmem
  have hT_eq : T = S * (1 + N) := by
    symm
    calc
      S * (1 + N) = S + (S * Sinv) * D := by dsimp [N]; ring
      _ = S + D := by rw [hSSinv, one_mul]
      _ = T := by dsimp [D]; ring
  have hNk : N ^ k = 0 := by
    dsimp [N]
    rw [mul_pow, hDk, mul_zero]
  exact ⟨S, N, hSmem, hNmem, hSf, hSunit, hT_eq, hNk⟩

private lemma vandermonde_vec_eq_zero {K : Type} [Field K] {s : ℕ}
    (α : Fin s → K) (hα : Function.Injective α) (v : Fin s → K)
    (hv : ∀ j : Fin s, (Finset.univ.sum fun i => α i ^ j.val * v i) = 0) :
    ∀ i : Fin s, v i = 0 := by
  let V : Matrix (Fin s) (Fin s) K := (Matrix.vandermonde α).transpose
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hα.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
  have hmul : V.mulVec v = 0 := by
    ext j
    simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde] using hv j
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hVdet hmul
  intro i
  exact congrFun hv0 i

private lemma skolem_jc_part2 (K : Type) [Field K] (s : ℕ)
    (α : Fin s → K) (P : Fin s → Polynomial K) (hα : Function.Injective α) :
    let F := fun j : Fin s => Finset.univ.sum fun i => Polynomial.C (α i ^ j.val) * P i
    (∀ x : K, (∀ i, Polynomial.eval x (P i) = 0) ↔ (∀ j, Polynomial.eval x (F j) = 0)) ∧
    ((∀ i, P i = 0) ↔ (∀ j, F j = 0)) := by
  intro F
  have hevalF : ∀ (x : K) (j : Fin s),
      Polynomial.eval x (F j) = Finset.univ.sum (fun i => α i ^ j.val * Polynomial.eval x (P i)) := by
    intro x j
    dsimp [F]
    change Polynomial.evalRingHom x (Finset.univ.sum fun i => Polynomial.C (α i ^ j.val) * P i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hcoeffF : ∀ (d : ℕ) (j : Fin s),
      (F j).coeff d = Finset.univ.sum (fun i => α i ^ j.val * (P i).coeff d) := by
    intro d j
    dsimp [F]
    change Polynomial.lcoeff K d (Finset.univ.sum fun i => Polynomial.C (α i ^ j.val) * P i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  constructor
  · intro x
    constructor
    · intro hP j
      rw [hevalF x j]
      apply Finset.sum_eq_zero
      intro i _
      rw [hP i, mul_zero]
    · intro hF
      apply vandermonde_vec_eq_zero α hα (fun i => Polynomial.eval x (P i))
      intro j
      rw [← hevalF x j]
      exact hF j
  · constructor
    · intro hP j
      dsimp [F]
      apply Finset.sum_eq_zero
      intro i _
      rw [hP i, mul_zero]
    · intro hF i
      ext d
      rw [Polynomial.coeff_zero]
      refine vandermonde_vec_eq_zero α hα (fun l => (P l).coeff d) ?_ i
      intro j
      rw [← hcoeffF d j, hF j, Polynomial.coeff_zero]

theorem Conjectures.Erdos.SkolemJordanChevalleyNewtonHenselSplitting : ((∀ (A : Type) [CommRing A] [Algebra ℚ A] (T : A) (f : Polynomial ℚ) (k : ℕ),
  IsUnit T → IsCoprime f f.derivative → 1 ≤ k → (Polynomial.aeval T f) ^ k = 0 →
  ∃ S N : A, S ∈ Algebra.adjoin ℚ ({T} : Set A) ∧ N ∈ Algebra.adjoin ℚ ({T} : Set A) ∧
    Polynomial.aeval S f = 0 ∧ IsUnit S ∧ T = S * (1 + N) ∧ N ^ k = 0) ∧
(∀ (K : Type) [Field K] (s : ℕ) (α : Fin s → K) (P : Fin s → Polynomial K),
  Function.Injective α →
  let F := fun j : Fin s => Finset.univ.sum fun i => Polynomial.C (α i ^ j.val) * P i
  (∀ x : K, (∀ i, Polynomial.eval x (P i) = 0) ↔ (∀ j, Polynomial.eval x (F j) = 0)) ∧
  ((∀ i, P i = 0) ↔ (∀ j, F j = 0)))) := by
  exact ⟨skolem_jc_part1, skolem_jc_part2⟩
