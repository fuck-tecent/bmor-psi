import Mathlib

noncomputable section
namespace R266
open Finset Matrix Polynomial

def poly (d : ℕ) (a : ℕ → ℚ) : ℚ[X] := ∑ j ∈ range (d+1), Polynomial.C (a j) * Polynomial.X^j
def hom (d : ℕ) (a : ℕ → ℚ) (x y : ℚ) := ∑ j ∈ range (d+1), a j*x^(d-j)*y^j

lemma pcoeff (d : ℕ) (a : ℕ → ℚ) (i : ℕ) (hi : i ≤ d) : (poly d a).coeff i = a i := by
  rw [poly, finsetSum_coeff, Finset.sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]

lemma pdeg (d : ℕ) (a : ℕ → ℚ) : (poly d a).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi))

def M (d : ℕ) (a : ℕ → ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ j ∈ range (d+1), MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) ^ (d-j) *
    MvPolynomial.X (1 : Fin 2) ^ j

lemma special (d : ℕ) (a : ℕ → ℚ) :
    MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] (M d a) = poly d a := by
  simp only [M, poly, map_sum, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
    map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]

lemma top (d : ℕ) (a : ℕ → ℚ) :
    MvPolynomial.eval ![(0 : ℚ), 1] (M d a) = a d := by
  simp only [M, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [Finset.sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · simp
  · intro j hj hne
    have := mem_range.mp hj
    rw [zero_pow (by omega : d-j ≠ 0), mul_zero]

lemma rigid (d : ℕ) (a b g h : ℕ → ℚ)
    (hx : MvPolynomial.X (0 : Fin 2) ^ (2*d-1) ∈
      Ideal.span ({M d a,M d b} : Set (MvPolynomial (Fin 2) ℚ)))
    (hy : MvPolynomial.X (1 : Fin 2) ^ (2*d-1) ∈
      Ideal.span ({M d a,M d b} : Set (MvPolynomial (Fin 2) ℚ)))
    (he : poly d a * poly d h = poly d b * poly d g) :
    ∃ c : ℚ, ∀ i ≤ d, g i = c * a i ∧ h i = c * b i := by
  obtain ⟨U,V,hUV⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨A,B,hAB⟩ := Ideal.mem_span_pair.mp hy
  have cp := congrArg (MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X]) hUV
  simp only [map_add, map_mul, special, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, one_pow] at cp
  have tp := congrArg (MvPolynomial.eval ![(0 : ℚ),1]) hAB
  simp only [map_add, map_mul, top, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one] at tp
  let T := MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] U * poly d g +
    MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] V * poly d h
  have eg : T * poly d a = poly d g := by
    unfold T
    linear_combination (poly d g) * cp + (MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] V) * he
  have eh : T * poly d b = poly d h := by
    unfold T
    linear_combination (poly d h) * cp - (MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] U) * he
  have td : T.natDegree = 0 := by
    by_cases ht : T = 0
    · simp [ht]
    have aux (c f : ℕ → ℚ) (hc : c d ≠ 0) (ee : T * poly d c = poly d f) :
        T.natDegree = 0 := by
      have ht' : (poly d c).coeff d ≠ 0 := by rwa [pcoeff _ _ _ le_rfl]
      have hn : poly d c ≠ 0 := by intro hn; simp [hn] at ht'
      have hh := pdeg d f
      rw [← ee, natDegree_mul ht hn, natDegree_eq_of_le_of_coeff_ne_zero (pdeg d c) ht'] at hh
      omega
    by_cases ha : a d = 0
    · exact aux b h (by intro hh; simp [ha,hh] at tp) eh
    · exact aux a g ha eg
  rw [eq_C_of_natDegree_eq_zero td] at eg eh
  refine ⟨T.coeff 0,?_⟩
  intro i hi
  have e1 := congrArg (fun P : ℚ[X] => P.coeff i) eg
  have e2 := congrArg (fun P : ℚ[X] => P.coeff i) eh
  simp only [coeff_C_mul, pcoeff _ _ _ hi] at e1 e2
  exact ⟨e1.symm, e2.symm⟩


lemma minors {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) ℤ) (x : Fin (n+1) → ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ x j)
    (hk : ∀ y : Fin (n+1) → ℚ, (A.map (Int.cast : ℤ → ℚ)) *ᵥ y = 0 →
      ∃ c : ℚ, ∀ i, y i = c * x i) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ j, (-1 : ℤ)^j.val * (A.submatrix id j.succAbove).det = m * x j := by
  let b : Fin (n+1) → ℤ := fun j => (-1 : ℤ)^j.val * (A.submatrix id j.succAbove).det
  let B (t : Fin (n+1) → ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => ℤ) (t j) (fun l => A l j) i
  have bz (t : Fin (n+1) → ℤ) (j : Fin (n+1)) : B t 0 j = t j := by
    simp only [B, Matrix.of_apply, Fin.cases_zero]
  have bs (t : Fin (n+1) → ℤ) (i : Fin n) (j : Fin (n+1)) :
      B t i.succ j = A i j := by
    simp only [B, Matrix.of_apply, Fin.cases_succ]
  have expB (t : Fin (n+1) → ℤ) : (B t).det = ∑ j, t j * b j := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl ?_
    intro j _
    have e : (B t).submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext i l
      exact bs t i (j.succAbove l)
    rw [e, bz]
    unfold b
    ring
  have transfer (y : Fin (n+1) → ℤ) (hy : A *ᵥ y = 0) :
      ∃ c : ℚ, ∀ i, (y i : ℚ) = c * x i := by
    apply hk (fun i => (y i : ℚ))
    funext i
    change (A.map (Int.castRingHom ℚ) *ᵥ ((Int.castRingHom ℚ) ∘ y)) i = 0
    rw [← RingHom.map_mulVec, hy, Pi.zero_apply, map_zero]
  have hb : A *ᵥ b = 0 := by
    funext i
    change (∑ j, A i j * b j) = 0
    rw [← expB (A i)]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
    funext j
    rw [bs, bz]
  obtain ⟨c,hc⟩ := transfer b hb
  obtain ⟨k,hk'⟩ := hprim 2 Nat.prime_two
  have hx : (x k : ℚ) ≠ 0 := by
    exact_mod_cast (show x k ≠ 0 by intro h; apply hk'; rw [h]; exact dvd_zero _)
  have hbk : b k ≠ 0 := by
    intro h
    let t : Fin (n+1) → ℤ := fun j => if j = k then 1 else 0
    have hdet : (B t).det = 0 := by
      rw [expB]
      simp [t, ite_mul, h]
    obtain ⟨y,hy,hy'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hyk : y k = 0 := by
      have e := congrFun hy' 0
      change (∑ j, B t 0 j * y j) = 0 at e
      simp only [bz] at e
      simpa [t, ite_mul] using e
    have hky : A *ᵥ y = 0 := by
      funext i
      have e := congrFun hy' i.succ
      change (∑ j, B t i.succ j * y j) = 0 at e
      simp only [bs] at e
      exact e
    obtain ⟨z,hz⟩ := transfer y hky
    have hz0 : z = 0 := by
      have e := hz k
      rw [hyk, Int.cast_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_right hx
    apply hy
    funext i
    have e := hz i
    rw [hz0,zero_mul] at e
    exact Int.cast_eq_zero.mp e
  have hd : c.den = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨j,hj⟩ := hprim p hp
    have he := hc j
    rw [← Rat.num_div_den c, div_mul_eq_mul_div,
      eq_div_iff (by exact_mod_cast c.den_ne_zero : (c.den : ℚ) ≠ 0)] at he
    have hmul : b j * (c.den : ℤ) = c.num * x j := by exact_mod_cast he
    have hdvd : (c.den : ℤ) ∣ c.num * x j := by rw [← hmul]; exact dvd_mul_left _ _
    rw [Int.natCast_dvd, Int.natAbs_mul] at hdvd
    apply hj
    rw [Int.natCast_dvd]
    exact hpd.trans (c.reduced.symm.dvd_of_dvd_mul_left hdvd)
  have eq (i : Fin (n+1)) : b i = c.num * x i := by
    have hi := hc i
    rw [← (Rat.den_eq_one_iff c).mp hd] at hi
    exact_mod_cast hi
  refine ⟨c.num, ?_, eq⟩
  intro h
  apply hbk
  rw [eq, h, zero_mul]

lemma depolyAt (d : ℕ) (a : ℕ → ℚ) (x y : ℚ) (hx : x ≠ 0) :
    hom d a x y = x^d * (poly d a).eval (y/x) := by
  unfold hom poly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ex : x^d = x^(d-j)*x^j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hx), ex]
  ring

lemma depolyInf (d : ℕ) (a : ℕ → ℚ) (y : ℚ) :
    hom d a 0 y = a d * y ^ d := by
  unfold hom
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · simp
  · intro j hj hjd
    have hj' := Finset.mem_range.mp hj
    rw [zero_pow (by omega : d-j ≠ 0), mul_zero, zero_mul]

lemma interp (d : ℕ) (a b g h : ℕ → ℚ) (u v : Fin (2*d+1) → ℚ) (hd : 1 ≤ d)
    (hne : ∀ i j, i ≠ j → u i * v j - v i * u j ≠ 0)
    (he : ∀ i, hom d a (u i) (v i) * hom d h (u i) (v i) =
      hom d b (u i) (v i) * hom d g (u i) (v i)) :
    poly d a * poly d h = poly d b * poly d g := by
  let P := poly d a * poly d h - poly d b * poly d g
  have degP : P.natDegree ≤ 2*d := by
    rw [two_mul]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (pdeg d a) (pdeg d h)))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (pdeg d b) (pdeg d g))))
  have vanish (s : Finset (Fin (2*d+1))) (hs : ∀ i ∈ s, u i ≠ 0)
      (hcard : P.natDegree < s.card) : P = 0 := by
    let f : s → ℚ := fun i => v i.val / u i.val
    have inj : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      by_contra hn
      apply hne i.val j.val hn
      change v i.val / u i.val = v j.val / u j.val at eq
      have e := (div_eq_div_iff (hs i.val i.property) (hs j.val j.property)).mp eq
      rw [sub_eq_zero, mul_comm (u i.val), ← e]
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P inj ?_
      (by rwa [Fintype.card_coe])
    intro i
    have hi := hs i.val i.property
    have eq := he i.val
    rw [depolyAt d a _ _ hi, depolyAt d h _ _ hi, depolyAt d b _ _ hi,
      depolyAt d g _ _ hi] at eq
    dsimp only [P,f]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, sub_eq_zero]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hi) (pow_ne_zero d hi))
    linear_combination eq
  apply sub_eq_zero.mp
  change P = 0
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i,hi⟩ := hz
    have hnz : v i ≠ 0 := by
      intro hv
      obtain ⟨j,hj⟩ : ∃ j : Fin (2*d+1), i ≠ j := by
        by_cases h0 : i.val = 0
        · exact ⟨⟨1,by omega⟩,fun hh => by have := congrArg Fin.val hh; simp [h0] at this⟩
        · exact ⟨⟨0,by omega⟩,fun hh => h0 (congrArg Fin.val hh)⟩
      exact hne i j hj (by rw [hi,hv,zero_mul,zero_mul,sub_self])
    have eh := he i
    rw [hi, depolyInf, depolyInf, depolyInf, depolyInf] at eh
    have lead : a d * h d = b d * g d := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero d hnz) (pow_ne_zero d hnz))
      linear_combination eh
    have hc : P.coeff (2*d) = 0 := by
      unfold P
      rw [two_mul, Polynomial.coeff_sub,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (pdeg d a) (pdeg d h),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (pdeg d b) (pdeg d g),
        pcoeff _ _ _ le_rfl, pcoeff _ _ _ le_rfl, pcoeff _ _ _ le_rfl,
        pcoeff _ _ _ le_rfl, lead, sub_self]
    by_cases hp : P = 0
    · exact hp
    have hdeg : P.natDegree ≠ 2*d := by
      intro hdeg
      rw [← hdeg, Polynomial.coeff_natDegree] at hc
      exact hp (Polynomial.leadingCoeff_eq_zero.mp hc)
    apply vanish (Finset.univ.erase i)
    · intro j hj hju
      exact hne j i (Finset.mem_erase.mp hj).1 (by simp only [hi,hju,zero_mul,mul_zero,sub_self])
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
  · apply vanish Finset.univ
    · exact fun i _ hi => hz ⟨i,hi⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      omega

lemma rowProductBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin n → ℕ) (h : ∀ i j, (A i j).natAbs ≤ B i) :
    A.det.natAbs ≤ (∏ i, B i) * n.factorial := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, B i := by
      refine Finset.sum_le_sum ?_
      intro σ _
      simp only [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul,
        Int.natAbs_prod, Matrix.transpose_apply]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => h i (σ i))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        smul_eq_mul, mul_comm]

lemma frameEntry {x y t : ℤ} {d j U W : ℕ} (hj : j ≤ d)
    (hx : x.natAbs ≤ U) (hy : y.natAbs ≤ U) (ht : t.natAbs ≤ W) :
    (t * x^(d-j) * y^j).natAbs ≤ U^d * W := by
  rw [mul_assoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    mul_comm t.natAbs]
  refine Nat.mul_le_mul ?_ ht
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)).trans
    (by rw [← pow_add, Nat.sub_add_cancel hj])

lemma frameLog {n M d : ℕ} (U W : Fin n → ℕ) (hp : 0 < M)
    (hb : M ≤ (∏ i, U i ^ d * W i) * n.factorial) :
    Real.log (M : ℝ) ≤
      (∑ i, ((d : ℝ) * Real.log (U i : ℝ) + Real.log (W i : ℝ))) +
      Real.log (n.factorial : ℝ) := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hp : 0 < (M : ℝ))).mpr
  rw [Real.exp_add, Real.exp_sum]
  have hh : (M : ℝ) ≤ (((∏ i, U i ^ d * W i) * n.factorial : ℕ) : ℝ) :=
    by exact_mod_cast hb
  rw [Nat.cast_mul, Nat.cast_prod] at hh
  refine hh.trans (mul_le_mul ?_ (Real.le_exp_log _) (by positivity) (by positivity))
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
  intro i _
  rw [Nat.cast_mul, Nat.cast_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.le_exp_log _) d)
    (Real.le_exp_log _) (by positivity) (by positivity)

theorem ineq :
    ∀ (d : ℕ) (a b : ℕ → ℤ) (u v w z : Fin (2 * d + 1) → ℤ),
  1 ≤ d →
  let F0_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((a j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  let F1_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((b j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  (∀ p : ℕ, p.Prime → ∃ j ∈ Finset.range (d + 1), ¬ ((p : ℤ) ∣ a j) ∨ ¬ ((p : ℤ) ∣ b j)) →
  (∀ i i' : Fin (2 * d + 1), i ≠ i' → u i * v i' - v i * u i' ≠ 0) →
  (∀ i : Fin (2 * d + 1), w i ≠ 0 ∨ z i ≠ 0) →
  (∀ i : Fin (2 * d + 1),
    z i * ((Finset.range (d + 1)).sum (fun j => a j * (u i) ^ (d - j) * (v i) ^ j)) -
    w i * ((Finset.range (d + 1)).sum (fun j => b j * (u i) ^ (d - j) * (v i) ^ j)) = 0) →
  let M_int : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 2)) ℤ := fun i col =>
    if col.val ≤ d then
      z i * (u i) ^ (d - col.val) * (v i) ^ col.val
    else
      - w i * (u i) ^ (d - (col.val - (d + 1))) * (v i) ^ (col.val - (d + 1))
  let minor : Fin (2 * d + 2) → ℤ := fun col =>
    ((-1 : ℤ) ^ col.val) * Matrix.det (M_int.submatrix id col.succAbove)
  let M_ab : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
  (∃ m0 : ℤ, m0 ≠ 0 ∧ ∀ col : Fin (2 * d + 2),
    minor col = m0 * (if col.val ≤ d then a col.val else b (col.val - (d + 1)))) →
  Real.log (M_ab : ℝ) ≤
    (Finset.univ : Finset (Fin (2 * d + 1))).sum (fun i =>
      (d : ℝ) * Real.log ((max (u i).natAbs (v i).natAbs : ℕ) : ℝ) +
        Real.log ((max (w i).natAbs (z i).natAbs : ℕ) : ℝ)) +
    Real.log (Nat.factorial (2 * d + 1) : ℝ) := by
  intro d a b u v w z _ F0 F1 _ _ hprim _ _ _ A minor M hm
  obtain ⟨m,hm0,heq⟩ := hm
  let U := fun i => max (u i).natAbs (v i).natAbs
  let W := fun i => max (w i).natAbs (z i).natAbs
  have hentry (i : Fin (2*d+1)) (j : Fin (2*d+2)) :
      (A i j).natAbs ≤ U i ^ d * W i := by
    dsimp only [A]
    split
    · exact frameEntry (by omega) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    · exact frameEntry (by omega) (le_max_left _ _) (le_max_right _ _)
        (by rw [Int.natAbs_neg]; exact le_max_left _ _)
  let cap := (∏ i, U i ^ d * W i) * Nat.factorial (2*d+1)
  have hmnr (j : Fin (2*d+2)) : (minor j).natAbs ≤ cap := by
    dsimp only [minor]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    apply rowProductBound (A.submatrix id j.succAbove) (fun i => U i ^ d * W i)
    intro i l
    exact hentry i (j.succAbove l)
  have hc (j : Fin (2*d+2)) :
      (if j.val ≤ d then a j.val else b (j.val - (d+1))).natAbs ≤ cap := by
    have h := hmnr j
    rw [heq j, Int.natAbs_mul] at h
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm0)).trans h
  have hp : 0 < M := by
    obtain ⟨j,hj,hn⟩ := hprim 2 Nat.prime_two
    have hu : max (a j).natAbs (b j).natAbs ≤ M :=
      Finset.le_sup (f := fun i => max (a i).natAbs (b i).natAbs) hj
    rcases hn with ha|hb
    · have hne : a j ≠ 0 := fun h => ha (by rw [h]; exact dvd_zero _)
      exact (Int.natAbs_pos.mpr hne).trans_le ((le_max_left _ _).trans hu)
    · have hne : b j ≠ 0 := fun h => hb (by rw [h]; exact dvd_zero _)
      exact (Int.natAbs_pos.mpr hne).trans_le ((le_max_right _ _).trans hu)
  apply frameLog (d := d) U W hp
  unfold M
  refine Finset.sup_le_iff.mpr ?_
  intro j hj
  have hjd := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  apply max_le
  · have h := hc ⟨j,by omega⟩
    simpa only [ite_eq_left hjd] using h
  · have h := hc ⟨j+(d+1),by omega⟩
    simpa only [ite_eq_right (show ¬ j+(d+1) ≤ d by omega), Nat.add_sub_cancel] using h

theorem lastPart :
    ∀ (α : Type) (d : ℕ) (H : ℝ) (f : α → α) (h : α → ℝ),
  (∀ S : Finset α, S.card = 2 * d + 1 →
    ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (row : ℕ → α → ℝ),
      H - 1 ≤ W.sum coeff ∧
      W.sum loss ≤ 1 ∧
      (∀ w ∈ W, coeff w ≤ S.sum (fun x => row w x) +
        loss w * Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
      (∀ x ∈ S, W.sum (fun w => row w x) = (d : ℝ) * h x + h (f x))) →
  ∀ S : Finset α, S.card = 2 * d + 1 →
    H - 1 ≤ S.sum (fun x => (d : ℝ) * h x + h (f x)) + Real.log (Nat.factorial (2 * d + 1) : ℝ) := by
  intro α d H f h hpack S hS
  obtain ⟨W,coeff,loss,row,hH,hL,hc,hr⟩ := hpack S hS
  have hnonneg : 0 ≤ Real.log (Nat.factorial (2*d+1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.factorial (2*d+1) from Nat.factorial_pos _))
  refine hH.trans ((Finset.sum_le_sum hc).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl hr)) ?_
  exact (mul_le_mul_of_nonneg_right hL hnonneg).trans_eq (one_mul _)

theorem result :
    ∀ (d : ℕ) (a b : ℕ → ℤ) (u v w z : Fin (2 * d + 1) → ℤ),
  1 ≤ d →
  let F0_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((a j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  let F1_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((b j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  (∀ p : ℕ, p.Prime → ∃ j ∈ Finset.range (d + 1), ¬ ((p : ℤ) ∣ a j) ∨ ¬ ((p : ℤ) ∣ b j)) →
  (∀ i i' : Fin (2 * d + 1), i ≠ i' → u i * v i' - v i * u i' ≠ 0) →
  (∀ i : Fin (2 * d + 1), w i ≠ 0 ∨ z i ≠ 0) →
  (∀ i : Fin (2 * d + 1),
    z i * ((Finset.range (d + 1)).sum (fun j => a j * (u i) ^ (d - j) * (v i) ^ j)) -
    w i * ((Finset.range (d + 1)).sum (fun j => b j * (u i) ^ (d - j) * (v i) ^ j)) = 0) →
  let M_int : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 2)) ℤ := fun i col =>
    if col.val ≤ d then
      z i * (u i) ^ (d - col.val) * (v i) ^ col.val
    else
      - w i * (u i) ^ (d - (col.val - (d + 1))) * (v i) ^ (col.val - (d + 1))
  let minor : Fin (2 * d + 2) → ℤ := fun col =>
    ((-1 : ℤ) ^ col.val) * Matrix.det (M_int.submatrix id col.succAbove)
  let M_ab : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
  (∃ m0 : ℤ, m0 ≠ 0 ∧ ∀ col : Fin (2 * d + 2),
    minor col = m0 * (if col.val ≤ d then a col.val else b (col.val - (d + 1)))) ∧
  Real.log (M_ab : ℝ) ≤
    (Finset.univ : Finset (Fin (2 * d + 1))).sum (fun i =>
      (d : ℝ) * Real.log ((max (u i).natAbs (v i).natAbs : ℕ) : ℝ) +
        Real.log ((max (w i).natAbs (z i).natAbs : ℕ) : ℝ)) +
    Real.log (Nat.factorial (2 * d + 1) : ℝ) := by
  intro d a b u v w z hd F0 F1 h0 h1 hpr hsep hw heq A minor Mx
  let x : Fin (2*d+2) → ℤ := fun j => if j.val ≤ d then a j.val else b (j.val-(d+1))
  have xp : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ x j := by
    intro p hp
    obtain ⟨j,hj,ha|hb⟩ := hpr p hp
    · have h := mem_range.mp hj
      exact ⟨⟨j, by omega⟩,by simpa only [x, ite_eq_left (by omega : j ≤ d)] using ha⟩
    · have h := mem_range.mp hj
      refine ⟨⟨d+1+j,by omega⟩,?_⟩
      simpa only [x, ite_eq_right (by omega : ¬ d+1+j ≤ d), Nat.add_sub_cancel_left] using hb
  have hk : ∀ y : Fin (2*d+2) → ℚ, (A.map (Int.cast : ℤ → ℚ)) *ᵥ y = 0 →
      ∃ c : ℚ, ∀ i, y i = c * x i := by
    intro y hy
    let Y : ℕ → ℚ := fun i => if h : i < 2*d+2 then y ⟨i,h⟩ else 0
    let Z : ℕ → ℚ := fun i => Y (d+1+i)
    let a' : ℕ → ℚ := fun j => a j
    let b' : ℕ → ℚ := fun j => b j
    let U : Fin (2*d+1) → ℚ := fun i => u i
    let V : Fin (2*d+1) → ℚ := fun i => v i
    have ker (i : Fin (2*d+1)) :
        (z i : ℚ) * hom d Y (U i) (V i) - w i * hom d Z (U i) (V i) = 0 := by
      have hi := congrFun hy i
      change (∑ j : Fin (2*d+2), (A i j : ℚ) * y j) = 0 at hi
      conv_rhs =>
        rw [← hi, Finset.sum_fin_eq_sum_range]
        arg 1
        rw [show 2*d+2=d+1+(d+1) by omega]
      rw [Finset.sum_range_add, sub_eq_add_neg]
      unfold hom
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        simp only [A, Y, U, V, dite_eq_left (show j < 2*d+2 by omega),
          ite_eq_left (show j ≤ d by omega)]
        push_cast
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        simp only [A, Z, Y, U, V, dite_eq_left (show d+1+j < 2*d+2 by omega),
          ite_eq_right (show ¬ d+1+j ≤ d by omega), Nat.add_sub_cancel_left]
        push_cast
        ring
    have orig (i : Fin (2*d+1)) :
        (z i : ℚ) * hom d a' (U i) (V i) - w i * hom d b' (U i) (V i) = 0 := by
      have h := congrArg (Int.cast : ℤ → ℚ) (heq i)
      unfold hom a' b' U V
      push_cast at h
      exact h
    have interpEq : poly d a' * poly d Z = poly d b' * poly d Y := by
      apply interp d a' b' Y Z U V hd
      · intro i j hij
        unfold U V
        exact_mod_cast hsep i j hij
      intro i
      rcases hw i with h|h
      · have hn : (w i : ℚ) ≠ 0 := by exact_mod_cast h
        apply mul_left_cancel₀ hn
        linear_combination (hom d Y (U i) (V i)) * orig i - (hom d a' (U i) (V i)) * ker i
      · have hn : (z i : ℚ) ≠ 0 := by exact_mod_cast h
        apply mul_left_cancel₀ hn
        linear_combination (hom d Z (U i) (V i)) * orig i - (hom d b' (U i) (V i)) * ker i
    obtain ⟨c,hc⟩ := rigid d a' b' Y Z h0 h1 interpEq
    refine ⟨c,?_⟩
    intro i
    by_cases h : i.val ≤ d
    · simpa only [Y, a', dite_eq_left i.isLt, Fin.eta, x, ite_eq_left h] using (hc i.val h).1
    · have hh := (hc (i.val-(d+1)) (by omega)).2
      simpa only [Z, Y, b', show d+1+(i.val-(d+1)) = i.val by omega,
        dite_eq_left i.isLt, Fin.eta, x, ite_eq_right h] using hh
  have hex := minors (n := 2*d+1) A x xp hk
  exact ⟨hex, ineq d a b u v w z hd h0 h1 hpr hsep hw heq hex⟩


end R266
end

theorem Conjectures.Erdos.Ms19RationalFrameMinorInterpolationHeight : (
(∀ (d : ℕ) (a b : ℕ → ℤ) (u v w z : Fin (2 * d + 1) → ℤ),
  1 ≤ d →
  let F0_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((a j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  let F1_Q : MvPolynomial (Fin 2) ℚ :=
    (Finset.range (d + 1)).sum (fun j =>
      MvPolynomial.C ((b j : ℤ) : ℚ) *
        MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X (1 : Fin 2) ^ j)
  MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
    Ideal.span ({F0_Q, F1_Q} : Set (MvPolynomial (Fin 2) ℚ)) →
  (∀ p : ℕ, p.Prime → ∃ j ∈ Finset.range (d + 1), ¬ ((p : ℤ) ∣ a j) ∨ ¬ ((p : ℤ) ∣ b j)) →
  (∀ i i' : Fin (2 * d + 1), i ≠ i' → u i * v i' - v i * u i' ≠ 0) →
  (∀ i : Fin (2 * d + 1), w i ≠ 0 ∨ z i ≠ 0) →
  (∀ i : Fin (2 * d + 1),
    z i * ((Finset.range (d + 1)).sum (fun j => a j * (u i) ^ (d - j) * (v i) ^ j)) -
    w i * ((Finset.range (d + 1)).sum (fun j => b j * (u i) ^ (d - j) * (v i) ^ j)) = 0) →
  let M_int : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 2)) ℤ := fun i col =>
    if col.val ≤ d then
      z i * (u i) ^ (d - col.val) * (v i) ^ col.val
    else
      - w i * (u i) ^ (d - (col.val - (d + 1))) * (v i) ^ (col.val - (d + 1))
  let minor : Fin (2 * d + 2) → ℤ := fun col =>
    ((-1 : ℤ) ^ col.val) * Matrix.det (M_int.submatrix id col.succAbove)
  let M_ab : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
  (∃ m0 : ℤ, m0 ≠ 0 ∧ ∀ col : Fin (2 * d + 2),
    minor col = m0 * (if col.val ≤ d then a col.val else b (col.val - (d + 1)))) ∧
  Real.log (M_ab : ℝ) ≤
    (Finset.univ : Finset (Fin (2 * d + 1))).sum (fun i =>
      (d : ℝ) * Real.log ((max (u i).natAbs (v i).natAbs : ℕ) : ℝ) +
        Real.log ((max (w i).natAbs (z i).natAbs : ℕ) : ℝ)) +
    Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
(∀ (α : Type) (d : ℕ) (H : ℝ) (f : α → α) (h : α → ℝ),
  (∀ S : Finset α, S.card = 2 * d + 1 →
    ∃ (W : Finset ℕ) (coeff loss : ℕ → ℝ) (row : ℕ → α → ℝ),
      H - 1 ≤ W.sum coeff ∧
      W.sum loss ≤ 1 ∧
      (∀ w ∈ W, coeff w ≤ S.sum (fun x => row w x) +
        loss w * Real.log (Nat.factorial (2 * d + 1) : ℝ)) ∧
      (∀ x ∈ S, W.sum (fun w => row w x) = (d : ℝ) * h x + h (f x))) →
  ∀ S : Finset α, S.card = 2 * d + 1 →
    H - 1 ≤ S.sum (fun x => (d : ℝ) * h x + h (f x)) + Real.log (Nat.factorial (2 * d + 1) : ℝ))
) := by
  classical
  exact ⟨R266.result, R266.lastPart⟩
