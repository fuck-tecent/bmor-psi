import Mathlib

open Finset Polynomial

private theorem char_single {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (a : F) : (∑ x : F, quadraticChar F (x - a)) = 0 := by
  let e : F ≃ F := Equiv.addRight (-a)
  have h := Equiv.sum_comp e (quadraticChar F)
  rw [quadraticChar_sum_zero hc] at h
  simpa [e, sub_eq_add_neg] using h

private theorem char_double {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    (∑ x : F, quadraticChar F ((x - a) * (x - b))) = -1 := by
  let e : F ≃ F :=
    (Equiv.addRight (-b)).trans <|
      ({ toFun := fun x : F => x⁻¹, invFun := fun x : F => x⁻¹,
         left_inv := inv_inv, right_inv := inv_inv } : F ≃ F).trans <|
        (Equiv.mulLeft₀ (b - a) (sub_ne_zero.mpr hab.symm)).trans (Equiv.addRight 1)
  have he (x : F) : e x = (b - a) * (x - b)⁻¹ + 1 := by
    simp [e, sub_eq_add_neg]
  have hx (x : F) :
      quadraticChar F ((x - a) * (x - b)) = quadraticChar F (e x) - if x = b then 1 else 0 := by
    by_cases h : x = b
    · subst x
      simp [he]
    · rw [ite_eq_right h, sub_zero]
      have hn : x - b ≠ 0 := sub_ne_zero.mpr h
      have hid : (x - a) * (x - b) = e x * (x - b)^2 := by
        rw [he]
        field_simp
        ring
      rw [hid, map_mul, quadraticChar_sq_one' hn, mul_one]
  simp_rw [hx]
  rw [sum_sub_distrib, Equiv.sum_comp e, quadraticChar_sum_zero hc]
  simp

private theorem char_cases {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (oddF : Odd (Fintype.card F)) :
  (∀ a : F, (∑ x : F, quadraticChar F (x - a)) = 0) ∧
  (∀ a b : F, a ≠ b → (∑ x : F, quadraticChar F ((x - a) * (x - b))) = -1) ∧
  (∀ (C : Finset F) (u : F → ℤ), (∀ x ∈ C, u x = 0) →
    ((∃ a ∈ C, C.card ≤ 2 ∧ ∀ x ∉ C, u x = quadraticChar F (x - a)) ∨
     (∃ a b : F, a ≠ b ∧ C = {a,b} ∧ ∀ x ∉ C, u x = quadraticChar F ((x - a) * (x - b)))) →
    |∑ x : F, u x| ≤ 1) := by
  have hc : ringChar F ≠ 2 := by
    intro h
    have h' := FiniteField.even_card_of_char_two h
    have h'' := Nat.odd_iff.mp oddF
    omega
  refine ⟨char_single hc, char_double hc, ?_⟩
  intro C u hu h
  rcases h with ⟨a, ha, hC, hout⟩ | ⟨a, b, hab, rfl, hout⟩
  · let χ (x : F) := quadraticChar F (x - a)
    have hu' (x : F) : u x = χ x - if x ∈ C then χ x else 0 := by
      by_cases h : x ∈ C
      · simp [h, hu x h]
      · simp [h, χ, hout x h]
    rw [show (∑ x, u x) = (∑ x, χ x) - ∑ x ∈ C, χ x by
          simp_rw [hu', sum_sub_distrib]
          rw [← sum_filter]
          simp]
    rw [show (∑ x, χ x) = 0 from char_single hc a, zero_sub, abs_neg]
    rw [← sum_erase_add C χ ha, show χ a = 0 by simp [χ], add_zero]
    calc
      _ ≤ ∑ x ∈ C.erase a, |χ x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ C.erase a, (1 : ℤ) := by
        apply sum_le_sum
        intro x hx
        have hx' := (mem_erase.mp hx).1
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx') with eq | eq
        · change |quadraticChar F (x - a)| ≤ 1
          rw [eq]
          norm_num
        · change |quadraticChar F (x - a)| ≤ 1
          rw [eq]
          norm_num
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem ha]
        exact_mod_cast (show C.card - 1 ≤ 1 by omega)
  · have hu' (x : F) : u x = quadraticChar F ((x - a) * (x - b)) := by
      by_cases h : x ∈ ({a, b} : Finset F)
      · rw [hu x h]
        rcases mem_insert.mp h with rfl | h
        · simp
        · obtain rfl := mem_singleton.mp h
          simp
      · exact hout x h
    simp_rw [hu', char_double hc a b hab]
    norm_num

private theorem binomial_tail (t M : ℕ) (q : ℝ) (ht : 1 ≤ t) (hM : 1 ≤ M)
    (hq : 0 < q) (h : Real.exp 1 * M ≤ (t : ℝ) * Real.sqrt q) :
    2 * ((Finset.Icc (t - 1) M).sum fun i => (Nat.choose M i : ℝ) * q ^ (-(i : ℝ) / 2)) ≤
      2 * Real.sqrt q * (Real.exp 1 * M / ((t : ℝ) * Real.sqrt q)) ^ t := by
  let r := Real.sqrt q
  let a := r⁻¹
  let z := (t : ℝ) / (M : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have ha : 0 < a := inv_pos.2 hr
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hz : 0 < z := div_pos ht' hM'
  have he : 2 ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hzR : Real.exp 1 * M / ((t : ℝ) * r) = Real.exp 1 * (a / z) := by
    dsimp [a, z]
    field_simp
  have hpow (i : ℕ) : q ^ (-(i : ℝ) / 2) = a ^ i := by
    rw [show -(i : ℝ) / 2 = -((1 / 2) * (i : ℝ)) by ring, Real.rpow_neg hq.le,
      Real.rpow_mul hq.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow, inv_pow]
  have hra : r * a = 1 := mul_inv_cancel₀ hr.ne'
  simp_rw [hpow]
  change 2 * (∑ i ∈ Icc (t - 1) M, (M.choose i : ℝ) * a ^ i) ≤
    2 * r * (Real.exp 1 * M / ((t : ℝ) * r)) ^ t
  by_cases htM : t ≤ M
  · have hz1 : z ≤ 1 := (div_le_one hM').2 (by exact_mod_cast htM)
    have haZ : a / z ≤ 1 := by
      apply (div_le_one hz).2
      apply (inv_le_iff_one_le_mul₀ hr).2
      have hh : Real.exp 1 ≤ z * r := by
        dsimp [z]
        rw [div_mul_eq_mul_div, le_div_iff₀ hM']
        exact h
      linarith
    have hterms (i : ℕ) (hi : i ∈ Icc (t-1) M) :
        a ^ i ≤ r * (a / z)^t * z^i := by
      have hil := (mem_Icc.mp hi).1
      have haeq : a = (a / z) * z := (div_mul_cancel₀ _ hz.ne').symm
      calc
        _ = r * a ^ (i + 1) := by rw [pow_succ, mul_left_comm r, hra, mul_one]
        _ = r * ((a / z) ^ (i + 1) * z ^ (i + 1)) := by nth_rw 1 [haeq]; rw [mul_pow]
        _ ≤ r * ((a / z) ^ t * z ^ i) := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          apply mul_le_mul
          · exact pow_le_pow_of_le_one (by positivity) haZ (by omega)
          · exact pow_le_pow_of_le_one hz.le hz1 (by omega)
          · positivity
          · positivity
        _ = _ := by ring
    have hbin :
        (∑ i ∈ Icc (t-1) M, (M.choose i : ℝ) * z ^ i) ≤ (z + 1)^M := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      simp_rw [mul_comm (z ^ _)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
      · intro i _ _
        positivity
    have hexp : (z + 1)^M ≤ Real.exp 1 ^ t := by
      calc
        _ ≤ Real.exp z ^ M := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp z) _
        _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          dsimp [z]
          field_simp
    rw [hzR, mul_pow]
    have hh :
        (∑ i ∈ Icc (t-1) M, (M.choose i : ℝ) * a ^ i) ≤
          r * (a / z)^t * (Real.exp 1)^t := by
      calc
        _ ≤ ∑ i ∈ Icc (t-1) M, (M.choose i : ℝ) * (r * (a / z)^t * z^i) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterms i hi) (by positivity)
        _ = r * (a / z)^t * (∑ i ∈ Icc (t-1) M, (M.choose i : ℝ) * z ^ i) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
        _ ≤ _ := by gcongr; exact hbin.trans hexp
    linarith [mul_nonneg (show 0 ≤ r by positivity) (show 0 ≤ (a / z) ^ t by positivity)]
  · by_cases htM' : t = M + 1
    · subst t
      simp only [Nat.add_sub_cancel, Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul]
      have hsmall : (1 : ℝ) ≤ Real.exp 1 * M / (↑(M + 1) : ℝ) := by
        apply (le_div_iff₀ (by positivity)).2
        push_cast
        have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hh := mul_le_mul_of_nonneg_right he hM'.le
        linarith
      have heq : Real.exp 1 * M / (↑(M + 1) * r) =
          (Real.exp 1 * M / ↑(M + 1)) * a := by
        dsimp [a]
        field_simp
      rw [heq, mul_pow]
      calc
        _ = 2 * r * a ^ (M+1) := by
          rw [pow_succ]
          calc
            2 * a ^ M = 2 * a ^ M * (r * a) := by rw [hra, mul_one]
            _ = _ := by ring
        _ ≤ _ := by
          have hlarge := pow_le_pow_left₀ zero_le_one hsmall (M+1)
          rw [one_pow] at hlarge
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_left (by positivity) hlarge
    · have hempty : Icc (t-1) M = ∅ := Icc_eq_empty_of_lt (by omega)
      rw [hempty, sum_empty, mul_zero]
      positivity

open scoped Function

private theorem uniform_average {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (L : A →+ B) (hL : Function.Surjective L) (u : B → ℝ) :
    (∑ x, u (L x)) / (Fintype.card A : ℝ) = (∑ y, u y) / (Fintype.card B : ℝ) := by
  classical
  let s := Function.surjInv hL
  have hs (y : B) : L (s y) = y := Function.rightInverse_surjInv hL y
  let e : A ≃ B × L.ker := {
    toFun x := (L x, ⟨x - s (L x), by simp [hs]⟩)
    invFun y := y.2 + s y.1
    left_inv x := by simp
    right_inv y := by
      have hk : L y.2 = 0 := y.2.property
      have hy : L (↑y.2 + s y.1) = y.1 := by simp [hk, hs]
      apply Prod.ext
      · exact hy
      · apply Subtype.ext
        simp [hy] }
  let : Fintype L.ker := Fintype.ofFinite _
  have hcard : Fintype.card A = Fintype.card B * Fintype.card L.ker := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : (∑ x, u (L x)) = (Fintype.card L.ker : ℝ) * ∑ y, u y := by
    change (∑ x, u (e x).1) = _
    rw [Equiv.sum_comp e (fun y => u y.1), Fintype.sum_prod_type]
    simp [nsmul_eq_mul, mul_sum]
  rw [hsum, hcard, Nat.cast_mul]
  have hk : (Fintype.card L.ker : ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card B : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def lowForm (F : Type) [Field F] (d : ℕ) (c : Fin d → F) :
    Polynomial F := ∑ i : Fin d, C (c i) * X ^ i.val

private theorem lowForm_eq (F : Type) [Field F] (d : ℕ) (c : Fin d → F) :
    lowForm F d c = ((degreeLTEquiv F d).symm c : Polynomial F) := by
  simp only [lowForm, C_mul_X_pow_eq_monomial]
  rfl

private theorem low_sum (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (u : Polynomial F → ℝ) [Fintype (degreeLT F d)] :
    (∑ p ∈ (univ.image (lowForm F d)), u p) = ∑ f : degreeLT F d, u f := by
  classical
  rw [sum_image]
  · simp_rw [lowForm_eq]
    exact Equiv.sum_comp (degreeLTEquiv F d).symm.toEquiv (fun f => u f)
  · intro c _ c' _ h
    simp only [lowForm_eq] at h
    exact (degreeLTEquiv F d).symm.injective (Subtype.ext h)

private noncomputable def remainderEquiv {F : Type} [Field F]
    (P : Polynomial F) (hP : P.Monic) : AdjoinRoot P ≃ degreeLT F P.natDegree where
  toFun q := ⟨AdjoinRoot.modByMonicHom hP q, by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := P) q
    rw [AdjoinRoot.modByMonicHom_mk, mem_degreeLT, ← degree_eq_natDegree hP.ne_zero]
    exact degree_modByMonic_lt _ hP⟩
  invFun f := AdjoinRoot.mk P f
  left_inv := AdjoinRoot.mk_leftInverse hP
  right_inv f := by
    apply Subtype.ext
    change AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P (f : Polynomial F)) = (f : Polynomial F)
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hP, degree_eq_natDegree hP.ne_zero]
    exact mem_degreeLT.mp f.property

set_option maxHeartbeats 2000000 in
private theorem average_crt (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Polynomial F)) (u : Polynomial F → Polynomial F → ℝ) (t : ℕ)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hu : ∀ P ∈ S, ∀ f g, P ∣ f - g → u P f = u P g)
    (ht : S.sum natDegree ≤ t) :
    (Fintype.card F : ℝ) ^ (-(t : ℤ)) *
      ((univ.image (lowForm F t)).sum fun v => S.prod fun P => u P v) =
      S.prod fun P => (Fintype.card F : ℝ) ^ (-(P.natDegree : ℤ)) *
        (univ.image (lowForm F P.natDegree)).sum (u P) := by
  classical
  let Pprod := ∏ i ∈ S, i
  have hmono : Pprod.Monic := monic_prod_of_monic _ _ fun i hi => (hS i hi).1
  have hdeg : Pprod.natDegree ≤ t := (natDegree_prod_le S id).trans ht
  have hcop : Pairwise (fun i j : S => IsCoprime (i : Polynomial F) (j : Polynomial F)) := by
    intro i j hij
    rcases (hS _ i.property).2.isCoprime_or_dvd (j : Polynomial F) with h | h
    · exact h
    · exact False.elim (hij (Subtype.ext (eq_of_monic_of_associated (hS _ i.property).1
        (hS _ j.property).1 (Irreducible.associated_of_dvd (hS _ i.property).2 (hS _ j.property).2 h))))
  let I (i : S) : Ideal (Polynomial F) := Ideal.span {(i : Polynomial F)}
  have hI : Pairwise (IsCoprime on I) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).2 (hcop hij)
  let (d : ℕ) : Fintype (degreeLT F d) :=
    Fintype.ofEquiv (Fin d → F) (degreeLTEquiv F d).symm.toEquiv
  let R (i : S) := AdjoinRoot (i : Polynomial F)
  let e (i : S) := remainderEquiv (i : Polynomial F) (hS _ i.property).1
  let (i : S) : Fintype (R i) := Fintype.ofEquiv _ (e i).symm
  let L : degreeLT F t →+ (∀ i : S, R i) :=
    { toFun := fun f i => AdjoinRoot.mk (i : Polynomial F) f
      map_zero' := by ext i; simp
      map_add' := by intro f g; ext i; simp }
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨xx, hxx⟩ := Ideal.quotientInfToPiQuotient_surj hI y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective xx
    have hrem : f %ₘ Pprod ∈ degreeLT F t := by
      rw [mem_degreeLT]
      apply (degree_modByMonic_lt f hmono).trans_le
      rw [degree_eq_natDegree hmono.ne_zero]
      exact_mod_cast hdeg
    refine ⟨⟨f %ₘ Pprod, hrem⟩, ?_⟩
    funext i
    calc
      _ = AdjoinRoot.mk (i : Polynomial F) f := by
        apply AdjoinRoot.mk_eq_mk.2
        exact dvd_trans (dvd_prod_of_mem id i.property) (dvd_modByMonic_sub f Pprod)
      _ = y i := congrFun hxx i
  let v (i : S) (y : R i) := u i (e i y)
  have hv (i : S) (f : Polynomial F) : v i (AdjoinRoot.mk (i : Polynomial F) f) = u i f := by
    change u i (AdjoinRoot.modByMonicHom (hS i i.property).1 (AdjoinRoot.mk (i : Polynomial F) f)) = u i f
    rw [AdjoinRoot.modByMonicHom_mk]
    exact hu i i.property _ _ (dvd_modByMonic_sub f i)
  have hcd (d : ℕ) : Fintype.card (degreeLT F d) = Fintype.card F ^ d := by
    rw [Fintype.card_congr (degreeLTEquiv F d).toEquiv]
    exact Fintype.card_pi_const F d
  have hcr (i : S) : Fintype.card (R i) = Fintype.card F ^ (i : Polynomial F).natDegree :=
    (Fintype.card_congr (e i)).trans (hcd _)
  have hw (i : S) : (∑ y : R i, v i y) =
      (univ.image (lowForm F (i : Polynomial F).natDegree)).sum (u i) := by
    rw [low_sum]
    exact Equiv.sum_comp (e i) (fun f => u i f)
  simp_rw [← prod_coe_sort S]
  rw [low_sum]
  have havg := uniform_average L hL (fun y => ∏ i : S, v i (y i))
  have hsum : (∑ x : degreeLT F t, ∏ i : S, v i (L x i)) =
      ∑ x : degreeLT F t, ∏ i : S, u i x := by
    apply sum_congr rfl
    intro x _
    exact prod_congr rfl fun i _ => hv i x
  rw [hsum, hcd, ← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod] at havg
  simp_rw [hcr, Nat.cast_pow, hw] at havg
  simp_rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul, prod_div_distrib]
  exact havg

theorem Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound : ((∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Odd (Fintype.card K) →
  (∀ a : K, (∑ x : K, quadraticChar K (x - a)) = 0) ∧
  (∀ a b : K, a ≠ b → (∑ x : K, quadraticChar K ((x - a) * (x - b))) = -1) ∧
  (∀ (C : Finset K) (u : K → ℤ), (∀ x ∈ C, u x = 0) →
    ((∃ a ∈ C, C.card ≤ 2 ∧ ∀ x ∉ C, u x = quadraticChar K (x - a)) ∨
     (∃ a b : K, a ≠ b ∧ C = {a,b} ∧ ∀ x ∉ C, u x = quadraticChar K ((x - a) * (x - b)))) →
    |∑ x : K, u x| ≤ 1)) ∧
(∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  ∀ (S : Finset (Polynomial F)) (u : Polynomial F → Polynomial F → ℝ) (t : ℕ),
    (∀ P ∈ S, P.Monic ∧ Irreducible P) →
    (∀ P ∈ S, ∀ f g, P ∣ f - g → u P f = u P g) → S.sum Polynomial.natDegree ≤ t →
    (q : ℝ) ^ (-(t : ℤ)) * ((low t).sum fun v => S.prod fun P => u P v) =
      S.prod fun P => (q : ℝ) ^ (-(P.natDegree : ℤ)) * (low P.natDegree).sum (u P)) ∧
(∀ (t M : ℕ) (q : ℝ), 1 ≤ t → 1 ≤ M → 0 < q →
  Real.exp 1 * M ≤ (t : ℝ) * Real.sqrt q →
  2 * ((Finset.Icc (t - 1) M).sum fun i => (Nat.choose M i : ℝ) * q ^ (-(i : ℝ) / 2)) ≤
    2 * Real.sqrt q * (Real.exp 1 * M / ((t : ℝ) * Real.sqrt q)) ^ t)) := by
  exact ⟨@char_cases, (fun F _ _ _ => average_crt F), binomial_tail⟩
