import Mathlib

namespace Er1Aux

open MvPolynomial

variable {K : Type} [Field K]

noncomputable def iter (F0 F1 : MvPolynomial (Fin 2) K) : ℕ → Fin 2 → MvPolynomial (Fin 2) K :=
  fun n => Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
      (fun _ prev c => MvPolynomial.bind₁ prev (if c.val = 0 then F0 else F1)) n

theorem iter_succ (F0 F1 : MvPolynomial (Fin 2) K) (n : ℕ) (c : Fin 2) :
    iter F0 F1 (n+1) c
      = MvPolynomial.bind₁ (iter F0 F1 n) (if c.val = 0 then F0 else F1) := rfl

theorem iter_hom (F0 F1 : MvPolynomial (Fin 2) K) (d : ℕ)
    (h0 : F0.IsHomogeneous d) (h1 : F1.IsHomogeneous d) (n : ℕ) :
    ∀ c : Fin 2, (iter F0 F1 n c).IsHomogeneous (d ^ n) := by
  induction n with
  | zero =>
    intro c
    simpa [iter] using MvPolynomial.isHomogeneous_X K c
  | succ n ih =>
    intro c
    rw [iter_succ, pow_succ]
    have hF : (if c.val = 0 then F0 else F1).IsHomogeneous d := by
      split_ifs <;> assumption
    exact hF.aeval _ ih

theorem iter_rad (F0 F1 : MvPolynomial (Fin 2) K) (d : ℕ)
    (hx : (X 0 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (hy : (X 1 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (n : ℕ) :
    ∀ c : Fin 2, (X c : MvPolynomial (Fin 2) K) ∈
      (Ideal.span ({iter F0 F1 n 0, iter F0 F1 n 1} : Set (MvPolynomial (Fin 2) K))).radical := by
  induction n with
  | zero =>
    intro c
    apply Ideal.le_radical
    apply Ideal.subset_span
    fin_cases c <;> simp [iter]
  | succ n ih =>
    have hpow : ∀ c : Fin 2, (X c : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈
        Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)) :=
      Fin.forall_fin_two.mpr ⟨hx, hy⟩
    have hmap : Ideal.map (bind₁ (iter F0 F1 n)) (Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
        = Ideal.span ({iter F0 F1 (n+1) 0, iter F0 F1 (n+1) 1} : Set (MvPolynomial (Fin 2) K)) := by
      rw [Ideal.map_span, Set.image_pair]; rfl
    have hmem : ∀ c : Fin 2, iter F0 F1 n c ∈
        (Ideal.span ({iter F0 F1 (n+1) 0, iter F0 F1 (n+1) 1} : Set (MvPolynomial (Fin 2) K))).radical := by
      intro c
      refine ⟨2*d-1, ?_⟩
      rw [← hmap]
      have := Ideal.mem_map_of_mem (bind₁ (iter F0 F1 n)) (hpow c)
      simpa using this
    have hle : Ideal.span ({iter F0 F1 n 0, iter F0 F1 n 1} : Set (MvPolynomial (Fin 2) K)) ≤
        (Ideal.span ({iter F0 F1 (n+1) 0, iter F0 F1 (n+1) 1} : Set (MvPolynomial (Fin 2) K))).radical := by
      rw [Ideal.span_le]
      intro p hp
      rcases hp with rfl | rfl
      · exact hmem 0
      · exact hmem 1
    intro c
    exact (Ideal.radical_le_radical_iff.mpr hle) (ih c)

theorem relPrime_X : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
  (MvPolynomial.prime_X (i := (0 : Fin 2)) (R := K)).irreducible.isRelPrime_iff_not_dvd.mpr
    (by simp [MvPolynomial.X_dvd_X])

theorem iter_relPrime (F0 F1 : MvPolynomial (Fin 2) K) (d : ℕ)
    (hx : (X 0 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (hy : (X 1 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (n : ℕ) : IsRelPrime (iter F0 F1 n 0) (iter F0 F1 n 1) := by
  obtain ⟨N, hN⟩ := iter_rad F0 F1 d hx hy n 0
  obtain ⟨M, hM⟩ := iter_rad F0 F1 d hx hy n 1
  intro g hg0 hg1
  have hdiv : ∀ p ∈ Ideal.span ({iter F0 F1 n 0, iter F0 F1 n 1} : Set (MvPolynomial (Fin 2) K)),
      g ∣ p := by
    intro p hp
    rw [Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    exact dvd_add (Dvd.dvd.mul_left hg0 a) (Dvd.dvd.mul_left hg1 b)
  exact (relPrime_X.pow (m := N) (n := M)) (hdiv _ hN) (hdiv _ hM)

theorem hom_dvd_zero (U P : MvPolynomial (Fin 2) K) (m n : ℕ) (hnm : n < m)
    (hU : U.IsHomogeneous m) (hP : P.IsHomogeneous n) (h : U ∣ P) : P = 0 := by
  by_contra hP0
  obtain ⟨C, rfl⟩ := h
  have hU0 : U ≠ 0 := by
    rintro rfl
    exact hP0 (zero_mul _)
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hP0 (mul_zero _)
  have h1 := MvPolynomial.totalDegree_mul_of_isDomain hU0 hC0
  have h2 := hP.totalDegree hP0
  have h3 := hU.totalDegree hU0
  omega

theorem hom_unit_false (p : MvPolynomial (Fin 2) K) (m : ℕ) (hm : 0 < m)
    (hp : p.IsHomogeneous m) (hu : IsUnit p) : False := by
  have h1 : (1 : MvPolynomial (Fin 2) K) = 0 :=
    hom_dvd_zero p 1 m 0 hm hp (MvPolynomial.isHomogeneous_one (Fin 2) K) hu.dvd
  exact one_ne_zero h1

theorem indep_aux (U V : MvPolynomial (Fin 2) K) (m n : ℕ) (hnm : n < m)
    (hU : U.IsHomogeneous m) (hU0 : U ≠ 0) (hUV : IsRelPrime U V) :
    ∀ (D : ℕ) (P : ℕ → MvPolynomial (Fin 2) K), (∀ r, (P r).IsHomogeneous n) →
      ∑ r ∈ Finset.range (D+1), P r * U ^ r * V ^ (D - r) = 0 → ∀ r, r ≤ D → P r = 0 := by
  intro D
  induction D with
  | zero =>
    intro P hP h r hr
    obtain rfl : r = 0 := by omega
    simpa using h
  | succ D ih =>
    intro P hP h
    rw [Finset.sum_range_succ'] at h
    have h' : U * ∑ r ∈ Finset.range (D+1), P (r+1) * U ^ r * V ^ (D - r)
        + P 0 * V ^ (D+1) = 0 := by
      rw [Finset.mul_sum, ← h]
      congr 1
      · apply Finset.sum_congr rfl
        intro r _
        rw [Nat.add_sub_add_right]; ring
      · simp
    have hdvd : U ∣ P 0 * V ^ (D+1) := by
      have : P 0 * V ^ (D+1)
          = U * (- ∑ r ∈ Finset.range (D+1), P (r+1) * U ^ r * V ^ (D - r)) := by
        linear_combination h'
      exact ⟨_, this⟩
    have hP0 : P 0 = 0 :=
      hom_dvd_zero U (P 0) m n hnm hU (hP 0) ((hUV.pow_right).dvd_of_dvd_mul_right hdvd)
    rw [hP0, zero_mul, add_zero] at h'
    have h'' := (mul_eq_zero.mp h').resolve_left hU0
    have key := ih (fun r => P (r+1)) (fun r => hP (r+1)) h''
    intro r hr
    rcases r with _ | r
    · exact hP0
    · exact key r (by omega)

noncomputable def bas (F0 F1 : MvPolynomial (Fin 2) K) (d k : ℕ) (j : Fin k → Fin d) :
    MvPolynomial (Fin 2) K :=
  (Finset.univ : Finset (Fin k)).prod (fun i =>
      (iter F0 F1 i.val 0) ^ (j i).val * (iter F0 F1 i.val 1) ^ (d - 1 - (j i).val))

theorem bas_succ (F0 F1 : MvPolynomial (Fin 2) K) (d k : ℕ) (j : Fin (k+1) → Fin d) :
    bas F0 F1 d (k+1) j = bas F0 F1 d k (fun i => j i.castSucc) *
      ((iter F0 F1 k 0) ^ (j (Fin.last k)).val
        * (iter F0 F1 k 1) ^ (d - 1 - (j (Fin.last k)).val)) := by
  unfold bas
  rw [Fin.prod_univ_castSucc]
  rfl

theorem bas_hom (F0 F1 : MvPolynomial (Fin 2) K) (d : ℕ) (hd : 1 ≤ d)
    (h0 : F0.IsHomogeneous d) (h1 : F1.IsHomogeneous d) (k : ℕ) :
    ∀ j : Fin k → Fin d, (bas F0 F1 d k j).IsHomogeneous (d ^ k - 1) := by
  induction k with
  | zero =>
    intro j
    simpa [bas] using MvPolynomial.isHomogeneous_one (Fin 2) K
  | succ k ih =>
    intro j
    rw [bas_succ]
    have hU := iter_hom F0 F1 d h0 h1 k 0
    have hV := iter_hom F0 F1 d h0 h1 k 1
    have key := (ih (fun i => j i.castSucc)).mul
      ((hU.pow (j (Fin.last k)).val).mul (hV.pow (d - 1 - (j (Fin.last k)).val)))
    have ha : (j (Fin.last k)).val < d := (j (Fin.last k)).isLt
    have he : 1 ≤ d ^ k := Nat.one_le_pow _ _ hd
    have harith : d ^ k - 1 + (d ^ k * (j (Fin.last k)).val
        + d ^ k * (d - 1 - (j (Fin.last k)).val)) = d ^ (k+1) - 1 := by
      rw [← mul_add, show (j (Fin.last k)).val + (d - 1 - (j (Fin.last k)).val) = d - 1 by omega,
        pow_succ]
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel, mul_add, mul_one]
      omega
    rw [harith] at key
    exact key

theorem bas_indep (F0 F1 : MvPolynomial (Fin 2) K) (d : ℕ) (hd : 2 ≤ d)
    (h0 : F0.IsHomogeneous d) (h1 : F1.IsHomogeneous d)
    (hx : (X 0 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (hy : (X 1 : MvPolynomial (Fin 2) K) ^ (2*d-1) ∈ Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)))
    (k : ℕ) :
    ∀ g : (Fin k → Fin d) → K, ∑ j, g j • bas F0 F1 d k j = 0 → ∀ j, g j = 0 := by
  induction k with
  | zero =>
    intro g hg j
    rw [Subsingleton.elim j default]
    simpa [bas] using hg
  | succ k ih =>
    intro g hg
    have hUh := iter_hom F0 F1 d h0 h1 k 0
    have hVh := iter_hom F0 F1 d h0 h1 k 1
    have hrel := iter_relPrime F0 F1 d hx hy k
    have hpos : 0 < d ^ k := Nat.pow_pos (by omega)
    have hU0 : iter F0 F1 k 0 ≠ 0 := by
      intro hz
      rw [hz] at hrel
      exact hom_unit_false _ _ hpos hVh (hrel (dvd_zero _) dvd_rfl)
    have hPhom : ∀ r : ℕ, (∑ j' : Fin k → Fin d,
        (if h : r < d then g (@Fin.snoc k (fun _ => Fin d) j' ⟨r, h⟩) else 0)
          • bas F0 F1 d k j').IsHomogeneous (d ^ k - 1) := by
      intro r
      have hmem : (∑ j' : Fin k → Fin d,
        (if h : r < d then g (@Fin.snoc k (fun _ => Fin d) j' ⟨r, h⟩) else 0)
          • bas F0 F1 d k j') ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K (d ^ k - 1) :=
        Submodule.sum_mem _ (fun j' _ => Submodule.smul_mem _ _
          (bas_hom F0 F1 d (by omega) h0 h1 k j'))
      exact hmem
    have hsum : ∑ r ∈ Finset.range (d - 1 + 1), (∑ j' : Fin k → Fin d,
        (if h : r < d then g (@Fin.snoc k (fun _ => Fin d) j' ⟨r, h⟩) else 0)
          • bas F0 F1 d k j') * (iter F0 F1 k 0) ^ r * (iter F0 F1 k 1) ^ (d - 1 - r) = 0 := by
      rw [show d - 1 + 1 = d by omega]
      rw [← Fin.sum_univ_eq_sum_range (fun r => (∑ j' : Fin k → Fin d,
        (if h : r < d then g (@Fin.snoc k (fun _ => Fin d) j' ⟨r, h⟩) else 0)
          • bas F0 F1 d k j') * (iter F0 F1 k 0) ^ r * (iter F0 F1 k 1) ^ (d - 1 - r)) d]
      rw [← hg, ← (Fin.snocEquiv (fun _ : Fin (k+1) => Fin d)).sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j' _
      rw [Fin.snocEquiv_apply, bas_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, r.isLt, dite_true, Fin.eta]
      rw [smul_mul_assoc, smul_mul_assoc, mul_assoc]
    have hzero := indep_aux (iter F0 F1 k 0) (iter F0 F1 k 1) (d ^ k) (d ^ k - 1) (by omega)
      hUh hU0 hrel (d - 1) _ hPhom hsum
    intro j
    have hr := hzero (j (Fin.last k)).val (by have := (j (Fin.last k)).isLt; omega)
    have hj := ih _ hr (Fin.init j)
    simpa [Fin.snoc_init_self] using hj

end Er1Aux

theorem Conjectures.Erdos.Ms19BakerHomogeneousIterateBasisAndCollisionDet : ((∀ (K : Type) [Field K] (d k : ℕ) (F0 F1 : MvPolynomial (Fin 2) K),
  2 ≤ d → 1 ≤ k →
  F0.IsHomogeneous d → F1.IsHomogeneous d →
  MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)) →
  MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0, F1} : Set (MvPolynomial (Fin 2) K)) →
  let iterPair : ℕ → Fin 2 → MvPolynomial (Fin 2) K :=
    fun n => Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
      (fun _ prev c => MvPolynomial.bind₁ prev (if c.val = 0 then F0 else F1)) n
  let basis : (Fin k → Fin d) → MvPolynomial (Fin 2) K :=
    fun j => (Finset.univ : Finset (Fin k)).prod (fun i =>
      (iterPair i.val 0) ^ (j i).val * (iterPair i.val 1) ^ (d - 1 - (j i).val))
  (∀ j : Fin k → Fin d, (basis j).IsHomogeneous (d ^ k - 1)) ∧
  LinearIndependent K basis) ∧
(∀ (α : Type) (d : ℕ) (A H : ℝ) (canonical : α → ℝ) (T : Finset α)
   (e : α → α → ℝ) (good : ℕ → Prop) [DecidablePred good]
   (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ) (row : α → ℕ → ℝ),
  2 ≤ d →
  (∀ x ∈ T, ∀ i : ℕ, row x i ≤ ((d : ℝ) ^ i) * canonical x + A * H) →
  (∀ k : ℕ, 1 ≤ k → ∀ Q : Finset α, Q ⊆ T → Q.card = d ^ k →
    (∀ w : ℕ, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
    ∃ (W : Finset ℕ) (weight : ℕ → ℝ) (arch : ℝ),
      (∀ w : ℕ, 0 ≤ weight w) ∧
      - Real.log (Nat.factorial (d ^ k) : ℝ) ≤ arch ∧
      Q.sum (fun x => Q.sum (fun y => e x y)) =
        2 * (W.filter good).sum (fun w => weight w * J k Q w) ∧
      W.sum (fun w => weight w * J k Q w) + arch =
        ((d : ℝ) - 1) * Q.sum (fun x => (Finset.range k).sum (fun i => row x i))) →
  ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
    ∀ Q : Finset α, Q ⊆ T → Q.card = d ^ k → (∀ x ∈ Q, canonical x ≤ b * H) →
      (∀ w : ℕ, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      let q : ℕ := d ^ k
      Q.sum (fun x => Q.sum (fun y => e x y)) ≤
        2 * ((q : ℝ) * ((q : ℝ) - 1) * b * H +
          (q : ℝ) * ((d : ℝ) - 1) * (k : ℝ) * A * H + Real.log (Nat.factorial q : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro K _ d k F0 F1 hd hk h0 h1 hx hy iterPair basis
    refine ⟨?_, ?_⟩
    · intro j
      exact Er1Aux.bas_hom F0 F1 d (by omega) h0 h1 k j
    · rw [Fintype.linearIndependent_iff]
      exact Er1Aux.bas_indep F0 F1 d hd h0 h1 hx hy k
  · intro α d A H canonical T e good _ basisVal J row hd hrow hmain k hk b hb Q hQT hcard hcan
    obtain ⟨h1, W, weight, arch, hw, harch, hsum, hprod⟩ := hmain k hk Q hQT hcard
    refine ⟨h1, ?_⟩
    dsimp only
    have hq : ((d ^ k : ℕ) : ℝ) = (d:ℝ)^k := by push_cast; rfl
    rw [hq]
    have hd1 : (0:ℝ) ≤ (d:ℝ) - 1 := by
      have : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      linarith
    have hS : ((d:ℝ) - 1) * (∑ i ∈ Finset.range k, (d:ℝ)^i) = (d:ℝ)^k - 1 := by
      rw [mul_comm]; exact geom_sum_mul (d:ℝ) k
    have h0 : (W.filter good).sum (fun w => weight w * J k Q w)
        ≤ W.sum (fun w => weight w * J k Q w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg (hw w) (h1 w).1)
    have h3 : Q.sum (fun x => (Finset.range k).sum (fun i => row x i))
        ≤ Q.sum (fun x => (Finset.range k).sum (fun i => (d:ℝ)^i * (b*H) + A*H)) :=
      Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun i _ => (hrow x (hQT hx) i).trans
        (by
          have := mul_le_mul_of_nonneg_left (hcan x hx) (pow_nonneg (Nat.cast_nonneg d) i)
          linarith)))
    have h4 : Q.sum (fun x => (Finset.range k).sum (fun i => (d:ℝ)^i * (b*H) + A*H))
        = (d:ℝ)^k * ((∑ i ∈ Finset.range k, (d:ℝ)^i) * (b*H) + k*(A*H)) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq]
    have h5 := mul_le_mul_of_nonneg_left (h3.trans_eq h4) hd1
    have h6 : ((d:ℝ) - 1) * ((d:ℝ)^k * ((∑ i ∈ Finset.range k, (d:ℝ)^i) * (b*H) + k*(A*H)))
        = (d:ℝ)^k * ((d:ℝ)^k - 1) * b * H + (d:ℝ)^k * ((d : ℝ) - 1) * (k : ℝ) * A * H := by
      linear_combination ((d:ℝ)^k * b * H) * hS
    rw [h6] at h5
    rw [hsum]
    linarith
