import Mathlib
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.DicriticalChauBase

namespace AsymCurve

open MvPolynomial

lemma escapes_of_lp_nonneg {P Q : A} {M : ℕ} (hM : 0 < M) (φ : LP)
    (hP_nn : ∀ k < 0, (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ P).coeff k = 0)
    (hQ_nn : ∀ k < 0, (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ Q).coeff k = 0)
    (ξ : ℂ) :
    escapes ![P, Q] ![((evalLP (LaurentPolynomial.T (-(M : ℤ))) φ P).coeff 0).eval ξ,
                      ((evalLP (LaurentPolynomial.T (-(M : ℤ))) φ Q).coeff 0).eval ξ] := by
  let tn : ℕ → ℂ := fun n => ((n : ℂ) + 1)⁻¹
  have htn_ne : ∀ n, tn n ≠ 0 := fun n => inv_ne_zero (by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have htn_zero : Filter.Tendsto tn Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnat : Filter.Tendsto (fun n : ℕ => ‖(n : ℂ) + 1‖) Filter.atTop Filter.atTop := by
      have : ∀ n : ℕ, (n : ℝ) ≤ ‖(n : ℂ) + 1‖ := fun n => by
        have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
        calc (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
          _ = ((n : ℂ) + 1).re := hre.symm
          _ ≤ ‖(n : ℂ) + 1‖ := Complex.re_le_norm _
      exact Filter.tendsto_atTop_mono this tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, tn, norm_inv] using tendsto_inv_atTop_zero.comp hnat
  have hlim : ∀ f : LP, (∀ k < 0, f.coeff k = 0) →
      Filter.Tendsto (fun n => lpEval (tn n) (htn_ne n) ξ f) Filter.atTop (nhds ((f.coeff 0).eval ξ)) := by
    intro f hf
    have heq : ∀ n, lpEval (tn n) (htn_ne n) ξ f =
        (f.coeff 0).eval ξ + ∑ k ∈ f.coeff.support.erase 0, (f.coeff k).eval ξ * (tn n) ^ k := by
      intro n
      change (∑ k ∈ f.coeff.support, (f.coeff k).eval ξ * (tn n) ^ k) = _
      by_cases h0 : (0 : ℤ) ∈ f.coeff.support
      · rw [← Finset.add_sum_erase _ _ h0, zpow_zero, mul_one]
      · rw [Finset.erase_eq_of_notMem h0, Finsupp.notMem_support_iff.mp h0,
          Polynomial.eval_zero, zero_add]
    simp_rw [heq]
    suffices hsum : Filter.Tendsto
        (fun n => ∑ k ∈ f.coeff.support.erase 0, (f.coeff k).eval ξ * (tn n) ^ k)
        Filter.atTop (nhds 0) by
      simpa using tendsto_const_nhds.add hsum
    have hsum_zero : ∀ s : Finset ℤ, (∀ k ∈ s, 0 < k) →
        Filter.Tendsto (fun n => ∑ k ∈ s, (f.coeff k).eval ξ * (tn n) ^ k) Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have ha_pos : 0 < a := hs a (Finset.mem_insert_self a s)
        have h1 : Filter.Tendsto (fun n => (f.coeff a).eval ξ * (tn n) ^ a) Filter.atTop (nhds 0) := by
          have ha_eq : ∀ n, (tn n) ^ a = (tn n) ^ a.toNat := fun n => by
            rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt ha_pos)]
          simp_rw [ha_eq]
          have hp : Filter.Tendsto (fun n => (tn n) ^ a.toNat) Filter.atTop (nhds 0) := by
            simpa [zero_pow (by omega : a.toNat ≠ 0)] using htn_zero.pow a.toNat
          simpa using tendsto_const_nhds.mul hp
        have h2 := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
        simpa [Finset.sum_insert ha] using h1.add h2
    apply hsum_zero
    intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hkmem : k ∈ f.coeff.support := Finset.mem_of_mem_erase hk
    by_contra hle
    have hlt : k < 0 := by omega
    exact (Finsupp.mem_support_iff.mp hkmem) (hf k hlt)
  let zn : ℕ → Plane := fun n =>
    ![lpEval (tn n) (htn_ne n) ξ (LaurentPolynomial.T (-(M : ℤ))),
      lpEval (tn n) (htn_ne n) ξ φ]
  refine ⟨zn, ?_, ?_⟩
  · have hnorm0 : ∀ n : ℕ, ((n : ℝ) + 1) ^ M ≤ ‖zn n‖ := fun n => by
      have h0 : ‖zn n 0‖ ≤ ‖zn n‖ := norm_le_pi_norm (zn n) 0
      have hT : zn n 0 = ((n : ℂ) + 1) ^ M := by
        change lpEval (tn n) (htn_ne n) ξ (LaurentPolynomial.T (-(M : ℤ))) = _
        have h1 : (LaurentPolynomial.T (-(M : ℤ)) : LP) = LaurentPolynomial.C 1 * LaurentPolynomial.T (-(M : ℤ)) := by simp
        rw [h1, lpEval_C_mul_T, Polynomial.eval_one, one_mul, zpow_neg, zpow_natCast]
        dsimp only [tn]
        rw [inv_pow, inv_inv]
      have hle : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1‖ := by
        have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
        exact hre ▸ Complex.re_le_norm _
      calc ((n : ℝ) + 1) ^ M ≤ ‖(n : ℂ) + 1‖ ^ M := pow_le_pow_left₀ (by positivity) hle M
        _ = ‖((n : ℂ) + 1) ^ M‖ := (norm_pow _ M).symm
        _ = ‖zn n 0‖ := by rw [hT]
        _ ≤ ‖zn n‖ := h0
    have hpow : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ M) Filter.atTop Filter.atTop := by
      have h1 : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) + 1) ^ M := fun n => by
        have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
          _ = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((n : ℝ) + 1) ^ M := pow_le_pow_right₀ hge hM
      exact Filter.tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop_mono hnorm0 hpow
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa [Ev, zn, lpEval_evalLP] using hlim _ hP_nn
    · simpa [Ev, zn, lpEval_evalLP] using hlim _ hQ_nn

/-! ### Order lower bound for roots of P(t^{-M}, Y) and Chau's 1-step integer induction -/

lemma order_ge_neg_M_of_root {P : A} (hP : MonicBoth P) {M : ℕ} (hM : 0 < M)
    {c u : LaurentSeries ℂ} (hc : c = 0 ∨ 0 ≤ c.order) (hu : u ≠ 0)
    (hroot : (evalXL (HahnSeries.single (-(M : ℤ)) 1) P - Polynomial.C c).eval u = 0) :
    -(M : ℤ) ≤ u.order := by
  by_contra hlt
  push Not at hlt
  set tM : LaurentSeries ℂ := HahnSeries.single (-(M : ℤ)) 1
  set d := P.totalDegree
  set F := evalXL tM P - Polynomial.C c
  have hFdeg : F.natDegree = d := (evalXL_sub_natDegree_eq hP tM c).1
  have hFlc : F.leadingCoeff = HahnSeries.C (P.coeff (Finsupp.single 1 d)) :=
    (evalXL_sub_natDegree_eq hP tM c).2
  have hcoeff_ord : ∀ j < d, F.coeff j = 0 ∨ -((d - j : ℕ) : ℤ) * (M : ℤ) ≤ (F.coeff j).order := by
    intro j hj
    have hPcoeff : ∀ k : ℕ, (evalXL tM P).coeff k =
        ∑ e ∈ P.support.filter (fun e => e 1 = k),
          HahnSeries.single (-(e 0 : ℤ) * (M : ℤ)) (P.coeff e) := by
      intro k
      rw [← map_toPolyY_evalXL, Polynomial.coeff_map, toPolyY_coeff_eq, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      have hpow : tM ^ (e 0) = HahnSeries.single (-(e 0 : ℤ) * (M : ℤ)) 1 := by
        dsimp only [tM]
        rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
        congr 1; ring
      simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
        mul_one]
    have hvan_P : ∀ n < -((d - j : ℕ) : ℤ) * (M : ℤ), ((evalXL tM P).coeff j).coeff n = 0 := by
      intro n hn
      rw [hPcoeff j, HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.mem_filter] at he
      have hdeg : e 0 + e 1 ≤ d := by
        have h1 := le_totalDegree he.1
        change (Finsupp.sum e fun _ m => m) ≤ d at h1
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
        exact h1
      have he0 : e 0 ≤ d - j := by omega
      have hne : -(e 0 : ℤ) * (M : ℤ) ≠ n := by
        have hle : -((d - j : ℕ) : ℤ) * (M : ℤ) ≤ -(e 0 : ℤ) * (M : ℤ) := by nlinarith
        omega
      rw [HahnSeries.coeff_single, if_neg hne.symm]
    by_cases hFj : F.coeff j = 0
    · exact Or.inl hFj
    · right
      rw [HahnSeries.le_order_iff_forall hFj]
      intro n hn
      rw [Polynomial.coeff_sub, HahnSeries.coeff_sub, hvan_P n hn, zero_sub, neg_eq_zero]
      rw [Polynomial.coeff_C]
      split_ifs with hj0
      · rcases hc with rfl | hco
        · simp
        · apply HahnSeries.coeff_eq_zero_of_lt_order
          have hneg : -((d - j : ℕ) : ℤ) * (M : ℤ) ≤ 0 := by
            have : (0 : ℤ) ≤ ((d - j : ℕ) : ℤ) * (M : ℤ) := by positivity
            linarith
          omega
      · simp
  have hterm_van : ∀ j < d, (F.coeff j * u ^ j).coeff ((d : ℤ) * u.order) = 0 := by
    intro j hj
    rcases hcoeff_ord j hj with h0 | hord
    · rw [h0, zero_mul, HahnSeries.coeff_zero]
    · by_cases hFj : F.coeff j = 0
      · rw [hFj, zero_mul, HahnSeries.coeff_zero]
      · apply HahnSeries.coeff_eq_zero_of_lt_order
        have huj : u ^ j ≠ 0 := pow_ne_zero j hu
        rw [HahnSeries.order_mul hFj huj, hahn_order_pow hu]
        have hdj_pos : (0 : ℤ) < ((d - j : ℕ) : ℤ) := by exact_mod_cast (show 0 < d - j by omega)
        have hcast : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
        have hstrict : (d : ℤ) * u.order < -((d - j : ℕ) : ℤ) * (M : ℤ) + (j : ℤ) * u.order := by
          rw [hcast]; nlinarith
        linarith
  have hev_sum : F.eval u = ∑ j ∈ Finset.range (d + 1), F.coeff j * u ^ j := by
    rw [Polynomial.eval_eq_sum_range' (by omega : F.natDegree < d + 1)]
  rw [hev_sum, Finset.sum_range_succ] at hroot
  have hcoeff_top := congrArg (fun s : LaurentSeries ℂ => s.coeff ((d : ℤ) * u.order)) hroot
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_eq_zero (fun j hj => hterm_van j (Finset.mem_range.mp hj)),
    zero_add, HahnSeries.coeff_zero] at hcoeff_top
  have hFd : F.coeff d = HahnSeries.C (P.coeff (Finsupp.single 1 d)) := by
    conv_lhs => rw [← hFdeg, ← Polynomial.leadingCoeff]
    exact hFlc
  have htop_ne : F.coeff d * u ^ d ≠ 0 := by
    rw [hFd]
    refine mul_ne_zero ?_ (pow_ne_zero d hu)
    intro h0
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h0
    simp at this; exact hP.2.2 this
  have htop_ord : (F.coeff d * u ^ d).order = (d : ℤ) * u.order := by
    have hCne : HahnSeries.C (Γ := ℤ) (P.coeff (Finsupp.single 1 d)) ≠ 0 := by
      intro h0
      have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h0
      simp at this; exact hP.2.2 this
    rw [hFd, HahnSeries.order_mul hCne (pow_ne_zero d hu), HahnSeries.order_C, zero_add,
      hahn_order_pow hu]
  have hne := HahnSeries.coeff_order_eq_zero.not.mpr htop_ne
  rw [htop_ord] at hne
  exact hne hcoeff_top

private noncomputable def truncLP (M : ℕ) (y : LaurentSeries ℂ) (r : ℤ) : LP :=
  (∑ s ∈ Finset.Ico (-(M : ℤ)) r,
    LaurentPolynomial.C (Polynomial.C (y.coeff s)) * LaurentPolynomial.T s) +
  LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T r

private lemma truncLP_coeff (M : ℕ) (y : LaurentSeries ℂ) (r k : ℤ) :
    (lpToHahn (truncLP M y r)).coeff k =
      if k = r then Polynomial.X
      else if -(M : ℤ) ≤ k ∧ k < r then Polynomial.C (y.coeff k) else 0 := by
  unfold truncLP
  rw [map_add, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum, lpToHahn_C_mul_T,
    HahnSeries.coeff_single]
  have hterm : ∀ s ∈ Finset.Ico (-(M : ℤ)) r,
      (lpToHahn (LaurentPolynomial.C (Polynomial.C (y.coeff s)) * LaurentPolynomial.T s)).coeff k =
      if k = s then Polynomial.C (y.coeff s) else 0 := fun s _ => by
    rw [lpToHahn_C_mul_T, HahnSeries.coeff_single]
    by_cases h : k = s <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkr : k = r
  · subst hkr
    rw [if_pos rfl, if_pos rfl]
    have hsum0 : ∑ s ∈ Finset.Ico (-(M : ℤ)) k, (if k = s then Polynomial.C (y.coeff s) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hlt : s < k := (Finset.mem_Ico.mp hs).2
      rw [if_neg (ne_of_gt hlt)]
    rw [hsum0, zero_add]
  · rw [if_neg hkr, if_neg hkr, add_zero]
    by_cases hmem : k ∈ Finset.Ico (-(M : ℤ)) r
    · rw [Finset.mem_Ico] at hmem
      rw [if_pos hmem, Finset.sum_eq_single k]
      · rw [if_pos rfl]
      · intro s _ hsk; rw [if_neg hsk.symm]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr hmem) hnot
    · rw [Finset.mem_Ico] at hmem
      rw [if_neg hmem]
      apply Finset.sum_eq_zero
      intro s hs
      have hsk : k ≠ s := fun h => hmem (h ▸ Finset.mem_Ico.mp hs)
      rw [if_neg hsk]

private lemma derivXi_truncLP (M : ℕ) (y : LaurentSeries ℂ) (r : ℤ) :
    derivXi (truncLP M y r) = LaurentPolynomial.T r := by
  unfold truncLP
  rw [derivXi_add, derivXi_single, Polynomial.derivative_X, map_one, one_mul]
  have hsum0 : ∀ s : Finset ℤ,
      derivXi (∑ k ∈ s, LaurentPolynomial.C (Polynomial.C (y.coeff k)) * LaurentPolynomial.T k) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simp [derivXi]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, derivXi_add, derivXi_single, Polynomial.derivative_C, map_zero,
        zero_mul, zero_add, ih]
  rw [hsum0, zero_add]

private lemma poly_prod_natDegree_and_mult {ι : Type*} (s : Multiset ι) (c : ℂ) (hc : c ≠ 0)
    (P_pred : ι → Prop) [DecidablePred P_pred] (lam root : ι → ℂ) (hlam : ∀ x ∈ s, ¬ P_pred x → lam x ≠ 0) :
    let poly : Polynomial ℂ :=
      Polynomial.C c * (s.map fun x => if P_pred x then Polynomial.X - Polynomial.C (root x)
                                       else Polynomial.C (lam x)).prod
    poly ≠ 0 ∧
    poly.natDegree = (s.filter P_pred).card ∧
    ∀ a : ℂ, poly.rootMultiplicity a = (s.filter fun x => P_pred x ∧ root x = a).card := by
  classical
  intro poly
  have hind : ∀ t : Multiset ι, (∀ x ∈ t, ¬ P_pred x → lam x ≠ 0) →
      let q : Polynomial ℂ := (t.map fun x => if P_pred x then Polynomial.X - Polynomial.C (root x)
                                              else Polynomial.C (lam x)).prod
      q ≠ 0 ∧ q.natDegree = (t.filter P_pred).card ∧
      ∀ a : ℂ, q.rootMultiplicity a = (t.filter fun x => P_pred x ∧ root x = a).card := by
    intro t
    induction t using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨one_ne_zero, by simp, fun a => by simp⟩
    | cons x t ih =>
      intro ht
      obtain ⟨hqne, hqdeg, hqmult⟩ := ih fun z hz => ht z (Multiset.mem_cons_of_mem hz)
      dsimp only
      rw [Multiset.map_cons, Multiset.prod_cons]
      set q := (t.map fun z => if P_pred z then Polynomial.X - Polynomial.C (root z)
                               else Polynomial.C (lam z)).prod
      by_cases hx : P_pred x
      · rw [if_pos hx]
        have hlin_ne : Polynomial.X - Polynomial.C (root x) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        refine ⟨mul_ne_zero hlin_ne hqne, ?_, fun a => ?_⟩
        · rw [Polynomial.natDegree_mul hlin_ne hqne, Polynomial.natDegree_X_sub_C, hqdeg,
            Multiset.filter_cons_of_pos t hx, Multiset.card_cons]; omega
        · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_ne hqne), hqmult a]
          by_cases hra : root x = a
          · rw [hra, Polynomial.rootMultiplicity_X_sub_C, if_pos rfl,
              Multiset.filter_cons_of_pos t ⟨hx, hra⟩, Multiset.card_cons]; omega
          · rw [Polynomial.rootMultiplicity_X_sub_C, if_neg (Ne.symm hra), zero_add,
              Multiset.filter_cons_of_neg t (fun h => hra h.2)]
      · rw [if_neg hx]
        have hlam_x : lam x ≠ 0 := ht x (Multiset.mem_cons_self x t) hx
        have hCne : Polynomial.C (lam x) ≠ 0 := Polynomial.C_ne_zero.mpr hlam_x
        refine ⟨mul_ne_zero hCne hqne, ?_, fun a => ?_⟩
        · rw [Polynomial.natDegree_C_mul hlam_x, hqdeg, Multiset.filter_cons_of_neg t hx]
        · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hCne hqne),
            Polynomial.rootMultiplicity_C, zero_add, hqmult a,
            Multiset.filter_cons_of_neg t (fun h => hx h.1)]
  obtain ⟨hqne, hqdeg, hqmult⟩ := hind s hlam
  have hCne : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
  refine ⟨mul_ne_zero hCne hqne, ?_, fun a => ?_⟩
  · exact (Polynomial.natDegree_C_mul hc).trans hqdeg
  · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hCne hqne),
      Polynomial.rootMultiplicity_C, zero_add, hqmult a]

private lemma evalLP_trunc_leading {P : A} {cP : ℂ} (hcP : cP ≠ 0) {M : ℕ}
    {y : LaurentSeries ℂ} (hy : y = 0 ∨ -(M : ℤ) ≤ y.order)
    {U : Multiset (LaurentSeries ℂ)}
    (hfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) P =
      Polynomial.C (HahnSeries.C cP) * (U.map fun u => Polynomial.X - Polynomial.C u).prod)
    (hU : ∀ u ∈ U, (u = 0 ∨ -(M : ℤ) ≤ u.order) ∧ y - u ≠ 0)
    (r : ℤ) (hr : -(M : ℤ) ≤ r) :
    let a : ℤ := -(U.map fun u => min r (y - u).order).sum
    let p : Polynomial ℂ :=
      Polynomial.C cP *
        (U.map fun u =>
          if r ≤ (y - u).order then Polynomial.X - Polynomial.C (u.coeff r)
          else Polynomial.C ((y - u).coeff (y - u).order)).prod
    (∀ k < -a, (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff k = 0) ∧
    (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff (-a) = p ∧
    p ≠ 0 ∧
    p.natDegree = (U.filter fun u => r ≤ (y - u).order).card ∧
    p.rootMultiplicity (y.coeff r) = (U.filter fun u => r + 1 ≤ (y - u).order).card ∧
    (evalL (HahnSeries.single (-(M : ℤ)) 1) y P).coeff (-a) = p.eval (y.coeff r) := by
  classical
  intro a p
  have hdiff_ge : ∀ u ∈ U, -(M : ℤ) ≤ (y - u).order := by
    intro u hu
    obtain ⟨hu_ord, hne⟩ := hU u hu
    rw [HahnSeries.le_order_iff_forall hne]
    intro n hn
    rw [HahnSeries.coeff_sub]
    have hyn : y.coeff n = 0 := by
      rcases hy with rfl | hyo
      · simp
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hyo)
    have hun : u.coeff n = 0 := by
      rcases hu_ord with rfl | huo
      · simp
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn huo)
    rw [hyn, hun, sub_self]
  have hlp_eq : lpToHahn (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P) =
      HahnSeries.C (Polynomial.C cP) *
        (U.map fun u => lpToHahn (truncLP M y r) - hahnMapC u).prod := by
    rw [lpToHahn_evalLP_eq_evalXL, hfac, Polynomial.map_mul, Polynomial.map_C, hahnMapC_C,
      Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp [Function.comp_def]
  have hfac_van : ∀ u ∈ U, ∀ n < min r (y - u).order,
      (lpToHahn (truncLP M y r) - hahnMapC u).coeff n = 0 := by
    intro u hu n hn
    have hnr : n < r := lt_of_lt_of_le hn (min_le_left _ _)
    have hno : n < (y - u).order := lt_of_lt_of_le hn (min_le_right _ _)
    rw [HahnSeries.coeff_sub, truncLP_coeff, hahnMapC_coeff, if_neg (ne_of_lt hnr)]
    by_cases hM : -(M : ℤ) ≤ n
    · rw [if_pos ⟨hM, hnr⟩, ← map_sub]
      have h0 : (y - u).coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order hno
      rw [HahnSeries.coeff_sub] at h0
      rw [h0, map_zero]
    · rw [if_neg (fun h => hM h.1), zero_sub, neg_eq_zero]
      rcases (hU u hu).1 with rfl | huo
      · simp
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (not_le.mp hM) huo), map_zero]
  have hfac_lead : ∀ u ∈ U,
      (lpToHahn (truncLP M y r) - hahnMapC u).coeff (min r (y - u).order) =
      if r ≤ (y - u).order then Polynomial.X - Polynomial.C (u.coeff r)
      else Polynomial.C ((y - u).coeff (y - u).order) := by
    intro u hu
    have hge := hdiff_ge u hu
    rw [HahnSeries.coeff_sub, truncLP_coeff, hahnMapC_coeff]
    by_cases hle : r ≤ (y - u).order
    · rw [min_eq_left hle, if_pos rfl, if_pos hle]
    · have hlt : (y - u).order < r := not_le.mp hle
      rw [min_eq_right (le_of_lt hlt), if_neg (ne_of_lt hlt), if_pos ⟨hge, hlt⟩, if_neg hle,
        ← map_sub, ← HahnSeries.coeff_sub]
  obtain ⟨hprod_van, hprod_lead⟩ := hahn_prod_vanish_and_coeff U
    (fun u => lpToHahn (truncLP M y r) - hahnMapC u) (fun u => min r (y - u).order) hfac_van
  have ha_neg : -a = (U.map fun u => min r (y - u).order).sum := by simp [a]
  have hvan : ∀ k < -a, (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff k = 0 := by
    intro k hk
    rw [← lpToHahn_coeff, hlp_eq, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul]
    rw [ha_neg] at hk
    rw [hprod_van k hk, mul_zero]
  have hlead : (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff (-a) = p := by
    rw [← lpToHahn_coeff, hlp_eq, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, ha_neg, hprod_lead]
    congr 1
    congr 1
    exact Multiset.map_congr rfl hfac_lead
  have hlam : ∀ u ∈ U, ¬ (r ≤ (y - u).order) → (y - u).coeff (y - u).order ≠ 0 := fun u hu _ =>
    HahnSeries.coeff_order_eq_zero.not.mpr (hU u hu).2
  obtain ⟨hp_ne, hp_deg, hp_mult⟩ := poly_prod_natDegree_and_mult U cP hcP
    (fun u => r ≤ (y - u).order) (fun u => (y - u).coeff (y - u).order) (fun u => u.coeff r) hlam
  have hfilt_eq : (U.filter fun u => r ≤ (y - u).order ∧ u.coeff r = y.coeff r) =
      (U.filter fun u => r + 1 ≤ (y - u).order) := by
    apply Multiset.filter_congr
    intro u hu
    have hne := (hU u hu).2
    constructor
    · rintro ⟨hle, hcr⟩
      rw [HahnSeries.le_order_iff_forall hne]
      intro n hn
      by_cases hnr : n = r
      · subst hnr; rw [HahnSeries.coeff_sub, hcr, sub_self]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hle)
    · intro hle1
      refine ⟨by omega, ?_⟩
      have h0 : (y - u).coeff r = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      rw [HahnSeries.coeff_sub] at h0
      exact (sub_eq_zero.mp h0).symm
  have hev_y : (evalL (HahnSeries.single (-(M : ℤ)) 1) y P).coeff (-a) = p.eval (y.coeff r) := by
    have hPy : evalL (HahnSeries.single (-(M : ℤ)) 1) y P =
        HahnSeries.C cP * (U.map fun u => y - u).prod := by
      rw [← evalXL_eval, hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 1; congr 1
      apply Multiset.map_congr rfl
      intro u _; simp [Function.comp_def]
    have hvan_y : ∀ u ∈ U, ∀ n < min r (y - u).order, (y - u).coeff n = 0 := fun u _ n hn =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_right _ _))
    obtain ⟨_, hlead_y⟩ := hahn_prod_vanish_and_coeff U (fun u => y - u)
      (fun u => min r (y - u).order) hvan_y
    rw [hPy, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul, ha_neg, hlead_y]
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp only [Function.comp_def]
    split_ifs with hle
    · rw [min_eq_left hle, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        HahnSeries.coeff_sub]
    · rw [min_eq_right (le_of_lt (not_le.mp hle)), Polynomial.eval_C]
  refine ⟨hvan, hlead, hp_ne, hp_deg, ?_, hev_y⟩
  rw [hp_mult, hfilt_eq]

private lemma wronskian_is_const_of_leading {P Q : A} (hJ : IsUnit (J P Q))
    {M : ℕ} (y : LaurentSeries ℂ) (r : ℤ) {a b : ℤ} {p q : Polynomial ℂ}
    (hP_van : ∀ k < -a, (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff k = 0)
    (hP_lead : (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) P).coeff (-a) = p)
    (hQ_van : ∀ k < -b, (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) Q).coeff k = 0)
    (hQ_lead : (evalLP (LaurentPolynomial.T (-(M : ℤ))) (truncLP M y r) Q).coeff (-b) = q) :
    ∃ C₀ : ℂ, Polynomial.C (a : ℂ) * p * Polynomial.derivative q -
      Polynomial.C (b : ℂ) * Polynomial.derivative p * q = Polynomial.C C₀ := by
  set xLP : LP := LaurentPolynomial.T (-(M : ℤ))
  set yLP : LP := truncLP M y r
  set P_lp := evalLP xLP yLP P
  set Q_lp := evalLP xLP yLP Q
  obtain ⟨cJ, _, hcJ⟩ := isUnit_iff_eq_C_of_isReduced.mp hJ
  have hwr := wronskian_evalLP xLP yLP P Q
  have hdxLP : derivT xLP = LaurentPolynomial.C (-(M : Polynomial ℂ)) * LaurentPolynomial.T (-(M : ℤ) - 1) := by
    have hx : xLP = LaurentPolynomial.C 1 * LaurentPolynomial.T (-(M : ℤ)) := by simp [xLP]
    rw [hx, derivT_single]; simp
  have hdxi_x : derivXi xLP = 0 := by
    have hx : xLP = LaurentPolynomial.C 1 * LaurentPolynomial.T (-(M : ℤ)) := by simp [xLP]
    rw [hx, derivXi_single]; simp
  have hdxi_y : derivXi yLP = LaurentPolynomial.T r := derivXi_truncLP M y r
  have hJ_lp : evalLP xLP yLP (J P Q) = LaurentPolynomial.C (Polynomial.C cJ) := by
    rw [hcJ]; simp [evalLP]
  have hrhs_eq : evalLP xLP yLP (J P Q) * (derivT xLP * derivXi yLP - derivXi xLP * derivT yLP) =
      LaurentPolynomial.C (Polynomial.C (-(M : ℂ) * cJ)) * LaurentPolynomial.T (r - (M : ℤ) - 1) := by
    rw [hJ_lp, hdxLP, hdxi_x, hdxi_y, zero_mul, sub_zero, mul_assoc, ← LaurentPolynomial.T_add,
      ← mul_assoc, ← map_mul]
    congr 2
    · simp only [map_mul, map_neg, map_natCast]; ring
    · omega
  rw [hrhs_eq] at hwr
  have hcoeff_rhs : ∃ C₀ : ℂ,
      (derivT P_lp * derivXi Q_lp - derivXi P_lp * derivT Q_lp).coeff (-a - b - 1) = Polynomial.C C₀ := by
    rw [hwr, ← lpToHahn_coeff, lpToHahn_C_mul_T, HahnSeries.coeff_single]
    split_ifs
    · exact ⟨-(M : ℂ) * cJ, rfl⟩
    · exact ⟨0, (map_zero Polynomial.C).symm⟩
  -- Compute LHS coeff at (-a - b - 1) via lpToHahn + hahn_prod_vanish_and_coeff
  have hterm1 : (derivT P_lp * derivXi Q_lp).coeff (-a - b - 1) =
      ((-a : ℤ) : Polynomial ℂ) * p * Polynomial.derivative q := by
    rw [← lpToHahn_coeff, map_mul]
    -- Direct 2-factor product lemma via coeff_mul
    have hvan1 : ∀ n < -a - 1, (lpToHahn (derivT P_lp)).coeff n = 0 := fun n hn => by
      rw [lpToHahn_coeff, lp_coeff_derivT, hP_van (n + 1) (by omega), mul_zero]
    have hvan2 : ∀ n < -b, (lpToHahn (derivXi Q_lp)).coeff n = 0 := fun n hn => by
      rw [lpToHahn_coeff, lp_coeff_derivXi, hQ_van n hn, map_zero]
    have hpair := (hahn_prod_vanish_and_coeff (({(0 : Fin 2), 1} : Multiset (Fin 2)))
      (fun i => if i = 0 then lpToHahn (derivT P_lp) else lpToHahn (derivXi Q_lp))
      (fun i => if i = 0 then -a - 1 else -b)
      (fun i _ n hn => by
        fin_cases i
        · exact hvan1 n hn
        · exact hvan2 n hn)).2
    have hsum_k : (({(0 : Fin 2), 1} : Multiset (Fin 2)).map fun i => if i = 0 then -a - 1 else -b).sum =
        -a - b - 1 := by simp; ring
    have hprod_f : (({(0 : Fin 2), 1} : Multiset (Fin 2)).map fun i =>
        if i = 0 then lpToHahn (derivT P_lp) else lpToHahn (derivXi Q_lp)).prod =
        lpToHahn (derivT P_lp) * lpToHahn (derivXi Q_lp) := by simp
    rw [hsum_k, hprod_f] at hpair
    rw [hpair]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, lpToHahn_coeff,
      lp_coeff_derivT, lp_coeff_derivXi]
    have ha1 : -a - 1 + 1 = -a := by omega
    rw [ha1, hP_lead, hQ_lead]
  have hterm2 : (derivXi P_lp * derivT Q_lp).coeff (-a - b - 1) =
      Polynomial.derivative p * (((-b : ℤ) : Polynomial ℂ) * q) := by
    rw [← lpToHahn_coeff, map_mul]
    have hvan1 : ∀ n < -a, (lpToHahn (derivXi P_lp)).coeff n = 0 := fun n hn => by
      rw [lpToHahn_coeff, lp_coeff_derivXi, hP_van n hn, map_zero]
    have hvan2 : ∀ n < -b - 1, (lpToHahn (derivT Q_lp)).coeff n = 0 := fun n hn => by
      rw [lpToHahn_coeff, lp_coeff_derivT, hQ_van (n + 1) (by omega), mul_zero]
    have hpair := (hahn_prod_vanish_and_coeff (({(0 : Fin 2), 1} : Multiset (Fin 2)))
      (fun i => if i = 0 then lpToHahn (derivXi P_lp) else lpToHahn (derivT Q_lp))
      (fun i => if i = 0 then -a else -b - 1)
      (fun i _ n hn => by
        fin_cases i
        · exact hvan1 n hn
        · exact hvan2 n hn)).2
    have hsum_k : (({(0 : Fin 2), 1} : Multiset (Fin 2)).map fun i => if i = 0 then -a else -b - 1).sum =
        -a - b - 1 := by simp; ring
    have hprod_f : (({(0 : Fin 2), 1} : Multiset (Fin 2)).map fun i =>
        if i = 0 then lpToHahn (derivXi P_lp) else lpToHahn (derivT Q_lp)).prod =
        lpToHahn (derivXi P_lp) * lpToHahn (derivT Q_lp) := by simp
    rw [hsum_k, hprod_f] at hpair
    rw [hpair]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, lpToHahn_coeff,
      lp_coeff_derivT, lp_coeff_derivXi]
    have hb1 : -b - 1 + 1 = -b := by omega
    rw [hb1, hP_lead, hQ_lead]
  obtain ⟨C₀, hC₀⟩ := hcoeff_rhs
  refine ⟨-C₀, ?_⟩
  rw [← lpToHahn_coeff, map_sub, HahnSeries.coeff_sub, lpToHahn_coeff, lpToHahn_coeff,
    hterm1, hterm2] at hC₀
  have hcast : ∀ z : ℤ, (z : Polynomial ℂ) = Polynomial.C (z : ℂ) := fun z => by simp
  rw [Int.cast_neg, Int.cast_neg, hcast, hcast] at hC₀
  rw [map_neg, ← hC₀]
  ring

private lemma multiset_min_succ_sub {ι : Type*} (s : Multiset ι) (o : ι → ℤ) (r : ℤ) :
    (s.map fun u => min (r + 1) (o u)).sum - (s.map fun u => min r (o u)).sum =
      ((s.filter fun u => r + 1 ≤ o u).card : ℤ) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    by_cases h : r + 1 ≤ o x
    · rw [Multiset.filter_cons_of_pos s h, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        min_eq_left h, min_eq_left (by omega : r ≤ o x)]
      linarith
    · rw [Multiset.filter_cons_of_neg s h, min_eq_right (by omega : o x ≤ r + 1),
        min_eq_right (by omega : o x ≤ r)]
      linarith

private lemma multiset_exists_upper_bound (s : Multiset ℤ) : ∃ B : ℤ, ∀ x ∈ s, x ≤ B := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max a B, fun x hx => ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hs
    · exact le_max_left x B
    · exact (hB x hs).trans (le_max_right a B)

private lemma order_multiset_prod_laurent {ι : Type*} (s : Multiset ι) (f : ι → LaurentSeries ℂ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (s.map f).prod ≠ 0 ∧ ((s.map f).prod).order = (s.map fun x => (f x).order).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [HahnSeries.order_one]
  | cons a s ih =>
    have ha := hf a (Multiset.mem_cons_self a s)
    obtain ⟨hs_ne, hs_ord⟩ := ih (fun x hx => hf x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact ⟨mul_ne_zero ha hs_ne, by rw [HahnSeries.order_mul ha hs_ne, hs_ord]⟩

private lemma chau_dicritical_ramify {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (w₀ : Plane)
    (y : LaurentSeries ℂ) (hy : y = 0 ∨ -(M : ℤ) ≤ y.order)
    (U V : Multiset (LaurentSeries ℂ))
    (hPfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) P =
      Polynomial.C (HahnSeries.C (P.coeff (Finsupp.single 1 P.totalDegree))) *
        (U.map fun u => Polynomial.X - Polynomial.C u).prod)
    (hQfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) Q =
      Polynomial.C (HahnSeries.C (Q.coeff (Finsupp.single 1 Q.totalDegree))) *
        (V.map fun v => Polynomial.X - Polynomial.C v).prod)
    (hUord : ∀ u ∈ U, u = 0 ∨ -(M : ℤ) ≤ u.order)
    (hVord : ∀ v ∈ V, v = 0 ∨ -(M : ℤ) ≤ v.order)
    (hU_ne : ∀ u ∈ U, y - u ≠ 0) (hV_ne : ∀ v ∈ V, y - v ≠ 0)
    (hPy_c0 : (evalL (HahnSeries.single (-(M : ℤ)) 1) y P).coeff 0 = w₀ 0)
    (hQy_c0 : (evalL (HahnSeries.single (-(M : ℤ)) 1) y Q).coeff 0 = w₀ 1)
    (r₀ a0 : ℤ) (hr₀_ge : -(M : ℤ) ≤ r₀) (ha0_pos : 0 < a0) (ha0_le_K : a0 ≤ (K : ℤ))
    (ha0_eq : (K : ℤ) * (U.map fun u => min r₀ (y - u).order).sum +
      ((U.filter fun u => r₀ + 1 ≤ (y - u).order).card : ℤ) * a0 = 0)
    (hb0_eq : (K : ℤ) * (V.map fun v => min r₀ (y - v).order).sum +
      ((V.filter fun v => r₀ + 1 ≤ (y - v).order).card : ℤ) * a0 = 0)
    (hK_eq : (U.filter fun u => r₀ + 1 ≤ (y - u).order).card = K)
    (hT_pos : 0 < (V.filter fun v => r₀ + 1 ≤ (y - v).order).card)
    (hST_deg : (K : ℤ) * (Q.totalDegree : ℤ) =
      ((V.filter fun v => r₀ + 1 ≤ (y - v).order).card : ℤ) * (P.totalDegree : ℤ)) :
    ∃ (f g : Polynomial ℂ) (ξ₀ : ℂ),
      0 < f.natDegree ∧ 0 < g.natDegree ∧
      f.natDegree * Q.totalDegree = g.natDegree * P.totalDegree ∧
      f.eval ξ₀ = w₀ 0 ∧ g.eval ξ₀ = w₀ 1 ∧
      ∀ ξ : ℂ, escapes ![P, Q] ![f.eval ξ, g.eval ξ] := by
  classical
  set cP := P.coeff (Finsupp.single 1 P.totalDegree)
  set cQ := Q.coeff (Finsupp.single 1 Q.totalDegree)
  let M' : ℕ := K * M
  have hM' : 0 < M' := Nat.mul_pos hK hM
  let y' : LaurentSeries ℂ := expandL K hK y
  let U' : Multiset (LaurentSeries ℂ) := U.map (expandL K hK)
  let V' : Multiset (LaurentSeries ℂ) := V.map (expandL K hK)
  let rStar : ℤ := (K : ℤ) * r₀ + a0
  have hrStar_ge : -(M' : ℤ) ≤ rStar := by
    have h1 : -(M' : ℤ) = (K : ℤ) * (-(M : ℤ)) := by push_cast [M']; ring
    dsimp only [rStar]; rw [h1]; nlinarith
  have hy' : y' = 0 ∨ -(M' : ℤ) ≤ y'.order := by
    rcases hy with rfl | ho
    · exact Or.inl (map_zero _)
    · by_cases hy0 : y = 0
      · exact Or.inl (by dsimp only [y']; rw [hy0, map_zero])
      · right; dsimp only [y']; rw [expandL_order K hK hy0]; push_cast [M']; nlinarith
  have hU' : ∀ u' ∈ U', (u' = 0 ∨ -(M' : ℤ) ≤ u'.order) ∧ y' - u' ≠ 0 := by
    intro u' hu'
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hu'
    constructor
    · rcases hUord u hu with rfl | ho
      · exact Or.inl (map_zero _)
      · by_cases hu0 : u = 0
        · exact Or.inl (by rw [hu0, map_zero])
        · right; rw [expandL_order K hK hu0]; push_cast [M']; nlinarith
    · dsimp only [y']
      rw [← map_sub]
      intro h0
      exact hU_ne u hu (expandL_injective K hK (by rw [h0, map_zero]))
  have hV' : ∀ v' ∈ V', (v' = 0 ∨ -(M' : ℤ) ≤ v'.order) ∧ y' - v' ≠ 0 := by
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hv'
    constructor
    · rcases hVord v hv with rfl | ho
      · exact Or.inl (map_zero _)
      · by_cases hv0 : v = 0
        · exact Or.inl (by rw [hv0, map_zero])
        · right; rw [expandL_order K hK hv0]; push_cast [M']; nlinarith
    · dsimp only [y']
      rw [← map_sub]
      intro h0
      exact hV_ne v hv (expandL_injective K hK (by rw [h0, map_zero]))
  have hPfac' : evalXL (HahnSeries.single (-(M' : ℤ)) 1) P =
      Polynomial.C (HahnSeries.C cP) * (U'.map fun u' => Polynomial.X - Polynomial.C u').prod := by
    have h1 := congrArg (Polynomial.map (expandL K hK)) hPfac
    rw [map_evalXL_hom (expandL K hK) (expandL_C K hK), expandL_single,
      show (K : ℤ) * -(M : ℤ) = -(M' : ℤ) by push_cast [M']; ring,
      Polynomial.map_mul, Polynomial.map_C, expandL_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at h1
    rw [h1]; congr 1; dsimp only [U']; rw [Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro u _; simp [Function.comp_def]
  have hQfac' : evalXL (HahnSeries.single (-(M' : ℤ)) 1) Q =
      Polynomial.C (HahnSeries.C cQ) * (V'.map fun v' => Polynomial.X - Polynomial.C v').prod := by
    have h1 := congrArg (Polynomial.map (expandL K hK)) hQfac
    rw [map_evalXL_hom (expandL K hK) (expandL_C K hK), expandL_single,
      show (K : ℤ) * -(M : ℤ) = -(M' : ℤ) by push_cast [M']; ring,
      Polynomial.map_mul, Polynomial.map_C, expandL_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at h1
    rw [h1]; congr 1; dsimp only [V']; rw [Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro v _; simp [Function.comp_def]
  have hmin_aux : ∀ (s : Multiset (LaurentSeries ℂ)) (hs_ne : ∀ u ∈ s, y - u ≠ 0),
      ((s.map (expandL K hK)).map fun u' => min rStar (y' - u').order).sum =
        (K : ℤ) * (s.map fun u => min r₀ (y - u).order).sum +
        ((s.filter fun u => r₀ + 1 ≤ (y - u).order).card : ℤ) * a0 := by
    intro s hs_ne
    rw [Multiset.map_map]
    have hmin_pt : ∀ u ∈ s, min rStar (y' - expandL K hK u).order =
        (K : ℤ) * min r₀ (y - u).order + if r₀ + 1 ≤ (y - u).order then a0 else 0 := by
      intro u hu
      have hord : (y' - expandL K hK u).order = (K : ℤ) * (y - u).order := by
        dsimp only [y']; rw [← map_sub, expandL_order K hK (hs_ne u hu)]
      rw [hord]
      by_cases hle : r₀ + 1 ≤ (y - u).order
      · rw [if_pos hle, min_eq_left (by omega : r₀ ≤ (y - u).order)]
        have h1 : rStar ≤ (K : ℤ) * (y - u).order := by dsimp only [rStar]; nlinarith
        rw [min_eq_left h1]
      · rw [if_neg hle, add_zero, min_eq_right (by omega : (y - u).order ≤ r₀)]
        have h1 : (K : ℤ) * (y - u).order ≤ rStar := by dsimp only [rStar]; nlinarith
        rw [min_eq_right h1]
    have heq : (s.map ((fun u' => min rStar (y' - u').order) ∘ expandL K hK)) =
        (s.map fun u => (K : ℤ) * min r₀ (y - u).order + if r₀ + 1 ≤ (y - u).order then a0 else 0) :=
      Multiset.map_congr rfl (fun u hu => hmin_pt u hu)
    rw [heq]
    clear heq hmin_pt hs_ne
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      by_cases hle : r₀ + 1 ≤ (y - x).order
      · rw [if_pos hle, Multiset.filter_cons_of_pos s hle, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith
      · rw [if_neg hle, Multiset.filter_cons_of_neg s hle]
        linarith
  have haStar : -(U'.map fun u' => min rStar (y' - u').order).sum = 0 := by
    dsimp only [U']; rw [hmin_aux U hU_ne, ha0_eq, neg_zero]
  have hbStar : -(V'.map fun v' => min rStar (y' - v').order).sum = 0 := by
    dsimp only [V']; rw [hmin_aux V hV_ne, hb0_eq, neg_zero]
  obtain ⟨hPvan', hPlead', _, hf_deg, _, hf_ev⟩ :=
    evalLP_trunc_leading hP.2.2 hy' hPfac' hU' rStar hrStar_ge
  obtain ⟨hQvan', hQlead', _, hg_deg, _, hg_ev⟩ :=
    evalLP_trunc_leading hQ.2.2 hy' hQfac' hV' rStar hrStar_ge
  rw [haStar, neg_zero] at hPvan' hPlead' hf_ev
  rw [hbStar, neg_zero] at hQvan' hQlead' hg_ev
  set f := Polynomial.C cP * (U'.map fun u' =>
    if rStar ≤ (y' - u').order then Polynomial.X - Polynomial.C (u'.coeff rStar)
    else Polynomial.C ((y' - u').coeff (y' - u').order)).prod
  set g := Polynomial.C cQ * (V'.map fun v' =>
    if rStar ≤ (y' - v').order then Polynomial.X - Polynomial.C (v'.coeff rStar)
    else Polynomial.C ((y' - v').coeff (y' - v').order)).prod
  have hiff_ord : ∀ z : ℤ, rStar ≤ (K : ℤ) * z ↔ r₀ + 1 ≤ z := fun z => by
    dsimp only [rStar]; constructor <;> intro h <;> nlinarith
  have hS'_eq : (U'.filter fun u' => rStar ≤ (y' - u').order).card = K := by
    rw [← hK_eq]
    dsimp only [U']
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1; apply Multiset.filter_congr; intro u hu
    simp only [Function.comp_def, y', ← map_sub, expandL_order K hK (hU_ne u hu)]
    exact hiff_ord (y - u).order
  have hT'_eq : (V'.filter fun v' => rStar ≤ (y' - v').order).card =
      (V.filter fun v => r₀ + 1 ≤ (y - v).order).card := by
    dsimp only [V']
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1; apply Multiset.filter_congr; intro v hv
    simp only [Function.comp_def, y', ← map_sub, expandL_order K hK (hV_ne v hv)]
    exact hiff_ord (y - v).order
  rw [hS'_eq] at hf_deg
  rw [hT'_eq] at hg_deg
  have hPy'_c0 : (evalL (HahnSeries.single (-(M' : ℤ)) 1) y' P).coeff 0 = w₀ 0 := by
    have h1 := evalL_map_hom (expandL K hK) (expandL_C K hK) (HahnSeries.single (-(M : ℤ)) 1) y P
    rw [expandL_single, show (K : ℤ) * -(M : ℤ) = -(M' : ℤ) by push_cast [M']; ring] at h1
    dsimp only [y']; rw [← h1]
    have h0 := expandL_coeff_mul K hK (evalL (HahnSeries.single (-(M : ℤ)) 1) y P) 0
    rw [mul_zero] at h0; rw [h0, hPy_c0]
  have hQy'_c0 : (evalL (HahnSeries.single (-(M' : ℤ)) 1) y' Q).coeff 0 = w₀ 1 := by
    have h1 := evalL_map_hom (expandL K hK) (expandL_C K hK) (HahnSeries.single (-(M : ℤ)) 1) y Q
    rw [expandL_single, show (K : ℤ) * -(M : ℤ) = -(M' : ℤ) by push_cast [M']; ring] at h1
    dsimp only [y']; rw [← h1]
    have h0 := expandL_coeff_mul K hK (evalL (HahnSeries.single (-(M : ℤ)) 1) y Q) 0
    rw [mul_zero] at h0; rw [h0, hQy_c0]
  refine ⟨f, g, y'.coeff rStar, hf_deg ▸ hK, hg_deg ▸ hT_pos, ?_, ?_, ?_, fun ξ => ?_⟩
  · rw [hf_deg, hg_deg]; exact_mod_cast hST_deg
  · rw [← hf_ev, hPy'_c0]
  · rw [← hg_ev, hQy'_c0]
  · have hesc := escapes_of_lp_nonneg hM' (truncLP M' y' rStar) hPvan' hQvan' ξ
    rwa [hPlead', hQlead'] at hesc

private lemma chau_dicritical_from_split {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) {M : ℕ} (hM : 0 < M) (w₀ : Plane)
    (y : LaurentSeries ℂ) (hy : y = 0 ∨ -(M : ℤ) ≤ y.order)
    (U V : Multiset (LaurentSeries ℂ))
    (hUcard : U.card = P.totalDegree) (hVcard : V.card = Q.totalDegree)
    (hPfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) P =
      Polynomial.C (HahnSeries.C (P.coeff (Finsupp.single 1 P.totalDegree))) *
        (U.map fun u => Polynomial.X - Polynomial.C u).prod)
    (hQfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) Q =
      Polynomial.C (HahnSeries.C (Q.coeff (Finsupp.single 1 Q.totalDegree))) *
        (V.map fun v => Polynomial.X - Polynomial.C v).prod)
    (hUord : ∀ u ∈ U, u = 0 ∨ -(M : ℤ) ≤ u.order)
    (hVord : ∀ v ∈ V, v = 0 ∨ -(M : ℤ) ≤ v.order)
    (hPy_ne : evalL (HahnSeries.single (-(M : ℤ)) 1) y P ≠ 0)
    (hPy_nn : 0 ≤ (evalL (HahnSeries.single (-(M : ℤ)) 1) y P).order)
    (hPy_c0 : (evalL (HahnSeries.single (-(M : ℤ)) 1) y P).coeff 0 = w₀ 0)
    (hQy_ne : evalL (HahnSeries.single (-(M : ℤ)) 1) y Q ≠ 0)
    (hQy_nn : 0 ≤ (evalL (HahnSeries.single (-(M : ℤ)) 1) y Q).order)
    (hQy_c0 : (evalL (HahnSeries.single (-(M : ℤ)) 1) y Q).coeff 0 = w₀ 1) :
    ∃ (f g : Polynomial ℂ) (ξ₀ : ℂ),
      0 < f.natDegree ∧ 0 < g.natDegree ∧
      f.natDegree * Q.totalDegree = g.natDegree * P.totalDegree ∧
      f.eval ξ₀ = w₀ 0 ∧ g.eval ξ₀ = w₀ 1 ∧
      ∀ ξ : ℂ, escapes ![P, Q] ![f.eval ξ, g.eval ξ] := by
  classical
  set cP := P.coeff (Finsupp.single 1 P.totalDegree)
  set cQ := Q.coeff (Finsupp.single 1 Q.totalDegree)
  have hPy_fac : evalL (HahnSeries.single (-(M : ℤ)) 1) y P =
      HahnSeries.C cP * (U.map fun u => y - u).prod := by
    rw [← evalXL_eval, hPfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 1; congr 1; apply Multiset.map_congr rfl; intro u _; simp [Function.comp_def]
  have hQy_fac : evalL (HahnSeries.single (-(M : ℤ)) 1) y Q =
      HahnSeries.C cQ * (V.map fun v => y - v).prod := by
    rw [← evalXL_eval, hQfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 1; congr 1; apply Multiset.map_congr rfl; intro v _; simp [Function.comp_def]
  have hU_ne : ∀ u ∈ U, y - u ≠ 0 := fun u hu h0 => hPy_ne (by
    rw [hPy_fac, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨u, hu, h0⟩), mul_zero])
  have hV_ne : ∀ v ∈ V, y - v ≠ 0 := fun v hv h0 => hQy_ne (by
    rw [hQy_fac, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨v, hv, h0⟩), mul_zero])
  have hU : ∀ u ∈ U, (u = 0 ∨ -(M : ℤ) ≤ u.order) ∧ y - u ≠ 0 := fun u hu => ⟨hUord u hu, hU_ne u hu⟩
  have hV : ∀ v ∈ V, (v = 0 ∨ -(M : ℤ) ≤ v.order) ∧ y - v ≠ 0 := fun v hv => ⟨hVord v hv, hV_ne v hv⟩
  have hUdiff_ge : ∀ u ∈ U, -(M : ℤ) ≤ (y - u).order := fun u hu => by
    rw [HahnSeries.le_order_iff_forall (hU_ne u hu)]
    intro n hn; rw [HahnSeries.coeff_sub]
    have hyn : y.coeff n = 0 := by rcases hy with rfl | ho; simp; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn ho)
    have hun : u.coeff n = 0 := by rcases hUord u hu with rfl | ho; simp; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn ho)
    rw [hyn, hun, sub_self]
  have hVdiff_ge : ∀ v ∈ V, -(M : ℤ) ≤ (y - v).order := fun v hv => by
    rw [HahnSeries.le_order_iff_forall (hV_ne v hv)]
    intro n hn; rw [HahnSeries.coeff_sub]
    have hyn : y.coeff n = 0 := by rcases hy with rfl | ho; simp; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn ho)
    have hvn : v.coeff n = 0 := by rcases hVord v hv with rfl | ho; simp; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn ho)
    rw [hyn, hvn, sub_self]
  let a : ℤ → ℤ := fun r => -(U.map fun u => min r (y - u).order).sum
  let b : ℤ → ℤ := fun r => -(V.map fun v => min r (y - v).order).sum
  let S : ℤ → ℕ := fun r => (U.filter fun u => r ≤ (y - u).order).card
  let T : ℤ → ℕ := fun r => (V.filter fun v => r ≤ (y - v).order).card
  have ha_step : ∀ r : ℤ, a (r + 1) = a r - (S (r + 1) : ℤ) := fun r => by
    have := multiset_min_succ_sub U (fun u => (y - u).order) r
    dsimp only [a, S]; linarith
  have hb_step : ∀ r : ℤ, b (r + 1) = b r - (T (r + 1) : ℤ) := fun r => by
    have := multiset_min_succ_sub V (fun v => (y - v).order) r
    dsimp only [b, T]; linarith
  have ha_ord_nonneg : 0 ≤ (U.map fun u => (y - u).order).sum := by
    obtain ⟨hprod_ne, hprod_ord⟩ := order_multiset_prod_laurent U (fun u => y - u) hU_ne
    have hcP_ne : HahnSeries.C (Γ := ℤ) cP ≠ 0 := fun h => hP.2.2 (by
      have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h; simpa using this)
    have := hPy_nn
    rw [hPy_fac, HahnSeries.order_mul hcP_ne hprod_ne, HahnSeries.order_C, zero_add, hprod_ord] at this
    exact this
  have hb_ord_nonneg : 0 ≤ (V.map fun v => (y - v).order).sum := by
    obtain ⟨hprod_ne, hprod_ord⟩ := order_multiset_prod_laurent V (fun v => y - v) hV_ne
    have hcQ_ne : HahnSeries.C (Γ := ℤ) cQ ≠ 0 := fun h => hQ.2.2 (by
      have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h; simpa using this)
    have := hQy_nn
    rw [hQy_fac, HahnSeries.order_mul hcQ_ne hprod_ne, HahnSeries.order_C, zero_add, hprod_ord] at this
    exact this
  have hS_pos_of_a_pos : ∀ r : ℤ, 0 < a r → 0 < S (r + 1) := by
    intro r har
    by_contra h0
    have hS0 : S (r + 1) = 0 := by omega
    have hall : ∀ u ∈ U, (y - u).order ≤ r := by
      intro u hu
      by_contra hgt
      have hmem : u ∈ U.filter (fun u => r + 1 ≤ (y - u).order) :=
        Multiset.mem_filter.mpr ⟨hu, by omega⟩
      have hpos : 0 < S (r + 1) := Multiset.card_pos_iff_exists_mem.mpr ⟨u, hmem⟩
      omega
    have ha_eq : a r = -(U.map fun u => (y - u).order).sum := by
      dsimp only [a]; congr 2
      exact Multiset.map_congr rfl fun u hu => min_eq_right (hall u hu)
    omega
  have hT_pos_of_b_pos : ∀ r : ℤ, 0 < b r → 0 < T (r + 1) := by
    intro r hbr
    by_contra h0
    have hT0 : T (r + 1) = 0 := by omega
    have hall : ∀ v ∈ V, (y - v).order ≤ r := by
      intro v hv
      by_contra hgt
      have hmem : v ∈ V.filter (fun v => r + 1 ≤ (y - v).order) :=
        Multiset.mem_filter.mpr ⟨hv, by omega⟩
      have hpos : 0 < T (r + 1) := Multiset.card_pos_iff_exists_mem.mpr ⟨v, hmem⟩
      omega
    have hb_eq : b r = -(V.map fun v => (y - v).order).sum := by
      dsimp only [b]; congr 2
      exact Multiset.map_congr rfl fun v hv => min_eq_right (hall v hv)
    omega
  -- Key step: whenever r ≥ -M, a r > 0, b r > 0, a r * d_Q = b r * d_P,
  -- we get S (r+1) > 0, T (r+1) > 0, a r * T (r+1) = b r * S (r+1), S (r+1) * d_Q = T (r+1) * d_P!
  have hwr_step : ∀ r : ℤ, -(M : ℤ) ≤ r → 0 < a r → 0 < b r →
      a r * (Q.totalDegree : ℤ) = b r * (P.totalDegree : ℤ) →
      0 < S (r + 1) ∧ 0 < T (r + 1) ∧
      a r * (T (r + 1) : ℤ) = b r * (S (r + 1) : ℤ) ∧
      (S (r + 1) : ℤ) * (Q.totalDegree : ℤ) = (T (r + 1) : ℤ) * (P.totalDegree : ℤ) := by
    intro r hr har hbr hratio
    have hSpos := hS_pos_of_a_pos r har
    have hTpos := hT_pos_of_b_pos r hbr
    obtain ⟨hPvan, hPlead, hpne, _, hpmult, _⟩ := evalLP_trunc_leading hP.2.2 hy hPfac hU r hr
    obtain ⟨hQvan, hQlead, hqne, _, hqmult, _⟩ := evalLP_trunc_leading hQ.2.2 hy hQfac hV r hr
    set pr := Polynomial.C cP * (U.map fun u =>
      if r ≤ (y - u).order then Polynomial.X - Polynomial.C (u.coeff r)
      else Polynomial.C ((y - u).coeff (y - u).order)).prod
    set qr := Polynomial.C cQ * (V.map fun v =>
      if r ≤ (y - v).order then Polynomial.X - Polynomial.C (v.coeff r)
      else Polynomial.C ((y - v).coeff (y - v).order)).prod
    obtain ⟨C₀, hC₀⟩ := wronskian_is_const_of_leading hJ y r hPvan hPlead hQvan hQlead
    have hp_root : pr.eval (y.coeff r) = 0 := by
      have hpos : 0 < pr.rootMultiplicity (y.coeff r) := by rw [hpmult]; exact hSpos
      exact (Polynomial.rootMultiplicity_pos hpne).mp hpos
    have hq_root : qr.eval (y.coeff r) = 0 := by
      have hpos : 0 < qr.rootMultiplicity (y.coeff r) := by rw [hqmult]; exact hTpos
      exact (Polynomial.rootMultiplicity_pos hqne).mp hpos
    have hC₀0 : C₀ = 0 := by
      have hev := congrArg (Polynomial.eval (y.coeff r)) hC₀
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hp_root, hq_root,
        mul_zero, zero_mul, sub_self] at hev
      exact hev.symm
    rw [hC₀0, map_zero] at hC₀
    have hwr_eq : Polynomial.C ((a r).toNat : ℂ) * pr * Polynomial.derivative qr =
        Polynomial.C ((b r).toNat : ℂ) * Polynomial.derivative pr * qr := by
      have ha_cast : ((a r).toNat : ℂ) = (a r : ℂ) := by
        have : ((a r).toNat : ℤ) = a r := Int.toNat_of_nonneg (le_of_lt har)
        exact_mod_cast this
      have hb_cast : ((b r).toNat : ℂ) = (b r : ℂ) := by
        have : ((b r).toNat : ℤ) = b r := Int.toNat_of_nonneg (le_of_lt hbr)
        exact_mod_cast this
      rw [ha_cast, hb_cast]
      exact sub_eq_zero.mp hC₀
    have hmult_eq := multiplicity_ratio_of_wronskian hpne hqne hwr_eq (y.coeff r)
    rw [hpmult, hqmult] at hmult_eq
    have haT_bS : a r * (T (r + 1) : ℤ) = b r * (S (r + 1) : ℤ) := by
      have h1 : ((a r).toNat : ℤ) * (T (r + 1) : ℤ) = ((b r).toNat : ℤ) * (S (r + 1) : ℤ) := by
        exact_mod_cast hmult_eq
      rwa [Int.toNat_of_nonneg (le_of_lt har), Int.toNat_of_nonneg (le_of_lt hbr)] at h1
    have hST_deg : (S (r + 1) : ℤ) * (Q.totalDegree : ℤ) = (T (r + 1) : ℤ) * (P.totalDegree : ℤ) := by
      have hmul : b r * ((S (r + 1) : ℤ) * (Q.totalDegree : ℤ)) =
          b r * ((T (r + 1) : ℤ) * (P.totalDegree : ℤ)) := by
        calc b r * ((S (r + 1) : ℤ) * (Q.totalDegree : ℤ))
            = (b r * (S (r + 1) : ℤ)) * (Q.totalDegree : ℤ) := by ring
          _ = (a r * (T (r + 1) : ℤ)) * (Q.totalDegree : ℤ) := by rw [← haT_bS]
          _ = (a r * (Q.totalDegree : ℤ)) * (T (r + 1) : ℤ) := by ring
          _ = (b r * (P.totalDegree : ℤ)) * (T (r + 1) : ℤ) := by rw [hratio]
          _ = b r * ((T (r + 1) : ℤ) * (P.totalDegree : ℤ)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hbr) hmul
    exact ⟨hSpos, hTpos, haT_bS, hST_deg⟩
  -- Base case at r = -M
  have ha_base : a (-(M : ℤ)) = (P.totalDegree : ℤ) * (M : ℤ) := by
    have h1 : (U.map fun u => min (-(M : ℤ)) (y - u).order) = Multiset.replicate U.card (-(M : ℤ)) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
      exact min_eq_left (hUdiff_ge u hu)
    dsimp only [a]
    rw [h1, Multiset.sum_replicate, hUcard, nsmul_eq_mul]; ring
  have hb_base : b (-(M : ℤ)) = (Q.totalDegree : ℤ) * (M : ℤ) := by
    have h1 : (V.map fun v => min (-(M : ℤ)) (y - v).order) = Multiset.replicate V.card (-(M : ℤ)) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
      exact min_eq_left (hVdiff_ge v hv)
    dsimp only [b]
    rw [h1, Multiset.sum_replicate, hVcard, nsmul_eq_mul]; ring
  -- Induction on k : ℕ for r = -M + k
  have hind : ∀ k : ℕ, 0 < a (-(M : ℤ) + k) →
      0 < b (-(M : ℤ) + k) ∧ a (-(M : ℤ) + k) * (Q.totalDegree : ℤ) = b (-(M : ℤ) + k) * (P.totalDegree : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero, ha_base, hb_base]
      exact ⟨by nlinarith [hQ.1, hM], by ring⟩
    | succ k ih =>
      intro ha_succ
      set r := -(M : ℤ) + (k : ℤ)
      have hr_succ : -(M : ℤ) + ((k + 1 : ℕ) : ℤ) = r + 1 := by push_cast; ring
      rw [hr_succ] at ha_succ ⊢
      have har : 0 < a r := by have := ha_step r; omega
      obtain ⟨hbr, hratio⟩ := ih har
      obtain ⟨_, _, _, hST⟩ := hwr_step r (by omega) har hbr hratio
      have hratio1 : a (r + 1) * (Q.totalDegree : ℤ) = b (r + 1) * (P.totalDegree : ℤ) := by
        rw [ha_step r, hb_step r]; linear_combination hratio - hST
      have hb1 : 0 < b (r + 1) := by nlinarith [hP.1, hQ.1]
      exact ⟨hb1, hratio1⟩
  -- Find the first k₁ with a (-M + k₁) ≤ 0
  have hex_nonpos : ∃ k : ℕ, a (-(M : ℤ) + k) ≤ 0 := by
    obtain ⟨B, hB⟩ := multiset_exists_upper_bound (U.map fun u => (y - u).order)
    refine ⟨(max B 0 + (M : ℤ)).toNat, ?_⟩
    set r := -(M : ℤ) + ((max B 0 + (M : ℤ)).toNat : ℤ)
    have hrB : ∀ u ∈ U, (y - u).order ≤ r := fun u hu => by
      have h1 : (y - u).order ≤ B := hB _ (Multiset.mem_map.mpr ⟨u, hu, rfl⟩)
      have h2 : 0 ≤ max B 0 + (M : ℤ) := by omega
      have h3 : r = max B 0 := by
        dsimp only [r]; rw [Int.toNat_of_nonneg h2]; ring
      omega
    have ha_eq : a r = -(U.map fun u => (y - u).order).sum := by
      dsimp only [a]; congr 2
      exact Multiset.map_congr rfl fun u hu => min_eq_right (hrB u hu)
    omega
  set k₁ := Nat.find hex_nonpos
  have hk₁_le : a (-(M : ℤ) + k₁) ≤ 0 := Nat.find_spec hex_nonpos
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, Nat.cast_zero, add_zero, ha_base] at hk₁_le
    nlinarith [hP.1, hM]
  set r₀ : ℤ := -(M : ℤ) + ((k₁ - 1 : ℕ) : ℤ)
  have hr₀_ge : -(M : ℤ) ≤ r₀ := by omega
  have hr₀_pos : 0 < a r₀ := by
    have hlt := Nat.find_min hex_nonpos (show k₁ - 1 < k₁ by omega)
    dsimp only [r₀]; omega
  have hr₀_succ : r₀ + 1 = -(M : ℤ) + (k₁ : ℤ) := by
    dsimp only [r₀]; omega
  have har₀_succ_le : a (r₀ + 1) ≤ 0 := by rwa [hr₀_succ]
  obtain ⟨hbr₀_pos, hratio₀⟩ := hind (k₁ - 1) hr₀_pos
  obtain ⟨hS_pos, hT_pos, haT_bS, hST_deg⟩ := hwr_step r₀ hr₀_ge hr₀_pos hbr₀_pos hratio₀
  have har₀_le_S : a r₀ ≤ (S (r₀ + 1) : ℤ) := by have := ha_step r₀; omega
  exact chau_dicritical_ramify hP hQ hM hS_pos w₀ y hy U V hPfac hQfac hUord hVord hU_ne hV_ne
    hPy_c0 hQy_c0 r₀ (a r₀) hr₀_ge hr₀_pos har₀_le_S
    (by dsimp only [a, S]; linarith) (by dsimp only [a, b, S, T] at haT_bS ⊢; linarith)
    rfl hT_pos hST_deg

theorem dicritical_param_of_component {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) {C : Finset A}
    (hescC : ∀ w, escapes ![P, Q] w ↔ ∃ H ∈ C, eval w H = 0)
    (hirr : ∀ H ∈ C, Irreducible H)
    (hpair : ∀ H ∈ C, ∀ H' ∈ C, H ≠ H' → ¬ Associated H H')
    {H : A} (hHC : H ∈ C) :
    ∃ f g : Polynomial ℂ,
      0 < f.natDegree ∧ 0 < g.natDegree ∧
      f.natDegree * Q.totalDegree = g.natDegree * P.totalDegree ∧
      ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f.eval t = w 0 ∧ g.eval t = w 1 := by
  classical
  obtain ⟨w₀, hw₀H, hw₀_other⟩ := exists_point_only_on_H hHC hirr hpair
  have hw₀_esc : escapes ![P, Q] w₀ := (hescC w₀).mpr ⟨H, hHC, hw₀H⟩
  have hw₀_LC : eval w₀ (resPoly P Q).leadingCoeff = 0 :=
    (escapes_iff_leadingCoeff_eq_zero hP hQ hJ w₀).mp hw₀_esc
  obtain ⟨α, β, m, hα, hβ, hm, x, y, hx_ne, hx_ord, hPx, hQx⟩ :=
    exists_puiseux_branch_at_w0 hP hQ hJ w₀ hw₀_LC
  set r : ℕ := (-x.order).toNat
  have hr : 0 < r := by omega
  have hx_ord_eq : x.order = -(r : ℤ) := by dsimp only [r]; omega
  obtain ⟨τ, hτ0, hτ1, hinv⟩ := formal_invert_neg_order x r hr hx_ne hx_ord_eq
  set σ := substL τ hτ0 hτ1
  set y₁ := σ y
  have hPy₁ : evalL (HahnSeries.single (-(r : ℤ)) 1) y₁ P =
      HahnSeries.C (w₀ 0) + HahnSeries.C α * (psToL τ) ^ m := by
    have h1 := congrArg σ hPx
    rw [evalL_map_hom σ (substL_C τ hτ0 hτ1), hinv] at h1
    rw [h1, map_add, map_mul, substL_C, substL_C]
    have ht : σ (HahnSeries.single (m : ℤ) 1) = (psToL τ) ^ m := by
      rw [← HahnSeries.ofPowerSeries_X_pow m, substL_ps,
        PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0),
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0), map_pow]
    rw [ht]
  have hQy₁ : evalL (HahnSeries.single (-(r : ℤ)) 1) y₁ Q =
      HahnSeries.C (w₀ 1) + HahnSeries.C β * (psToL τ) ^ m := by
    have h1 := congrArg σ hQx
    rw [evalL_map_hom σ (substL_C τ hτ0 hτ1), hinv] at h1
    rw [h1, map_add, map_mul, substL_C, substL_C]
    have ht : σ (HahnSeries.single (m : ℤ) 1) = (psToL τ) ^ m := by
      rw [← HahnSeries.ofPowerSeries_X_pow m, substL_ps,
        PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0),
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0), map_pow]
    rw [ht]
  -- Split both P(t^{-r}, Y) and Q(t^{-r}, Y) via formal_puiseux_splits
  set cP := P.coeff (Finsupp.single 1 P.totalDegree)
  set cQ := Q.coeff (Finsupp.single 1 Q.totalDegree)
  have hcPL : HahnSeries.C (Γ := ℤ) cP ≠ 0 := fun h => hP.2.2 (by
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h; simpa using this)
  have hcQL : HahnSeries.C (Γ := ℤ) cQ ≠ 0 := fun h => hQ.2.2 (by
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h; simpa using this)
  let P₁ := Polynomial.C (HahnSeries.C cP)⁻¹ * evalXL (HahnSeries.single (-(r : ℤ)) 1) P
  let Q₁ := Polynomial.C (HahnSeries.C cQ)⁻¹ * evalXL (HahnSeries.single (-(r : ℤ)) 1) Q
  have hP₁_mon : P₁.Monic := by
    have hlc := (evalXL_sub_natDegree_eq hP (HahnSeries.single (-(r : ℤ)) 1) 0).2
    have hsub0 : evalXL (HahnSeries.single (-(r : ℤ)) 1) P - Polynomial.C 0 =
        evalXL (HahnSeries.single (-(r : ℤ)) 1) P := by
      apply Polynomial.ext; intro j; simp
    rw [hsub0] at hlc
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero hcPL),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hlc, inv_mul_cancel₀ hcPL]
  have hQ₁_mon : Q₁.Monic := by
    have hlc := (evalXL_sub_natDegree_eq hQ (HahnSeries.single (-(r : ℤ)) 1) 0).2
    have hsub0 : evalXL (HahnSeries.single (-(r : ℤ)) 1) Q - Polynomial.C 0 =
        evalXL (HahnSeries.single (-(r : ℤ)) 1) Q := by
      apply Polynomial.ext; intro j; simp
    rw [hsub0] at hlc
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero hcQL),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hlc, inv_mul_cancel₀ hcQL]
  obtain ⟨k, hk, hspPQ⟩ := formal_puiseux_splits (P₁ * Q₁) (hP₁_mon.mul hQ₁_mon)
  rw [Polynomial.map_mul] at hspPQ
  have hspP := hspPQ.of_dvd (mul_ne_zero (hP₁_mon.map _).ne_zero (hQ₁_mon.map _).ne_zero)
    (dvd_mul_right _ _)
  have hspQ := hspPQ.of_dvd (mul_ne_zero (hP₁_mon.map _).ne_zero (hQ₁_mon.map _).ne_zero)
    (dvd_mul_left _ _)
  set M := k * r
  have hM : 0 < M := Nat.mul_pos hk hr
  set y₂ := expandL k hk y₁
  set U := (P₁.map (expandL k hk)).roots
  set V := (Q₁.map (expandL k hk)).roots
  have hkM : (k : ℤ) * -(r : ℤ) = -(M : ℤ) := by push_cast [M]; ring
  have hP₁k_eq : P₁.map (expandL k hk) =
      Polynomial.C (HahnSeries.C cP)⁻¹ * evalXL (HahnSeries.single (-(M : ℤ)) 1) P := by
    unfold P₁
    rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, expandL_C,
      map_evalXL_hom (expandL k hk) (expandL_C k hk), expandL_single, hkM]
  have hQ₁k_eq : Q₁.map (expandL k hk) =
      Polynomial.C (HahnSeries.C cQ)⁻¹ * evalXL (HahnSeries.single (-(M : ℤ)) 1) Q := by
    unfold Q₁
    rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, expandL_C,
      map_evalXL_hom (expandL k hk) (expandL_C k hk), expandL_single, hkM]
  have hPfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) P =
      Polynomial.C (HahnSeries.C cP) * (U.map fun u => Polynomial.X - Polynomial.C u).prod := by
    have h1 := hspP.eq_prod_roots
    rw [(hP₁_mon.map _).leadingCoeff, map_one, one_mul] at h1
    conv_lhs at h1 => rw [hP₁k_eq]
    have h2 := congrArg (Polynomial.C (HahnSeries.C cP) * ·) h1
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hcPL, map_one, one_mul] at h2
    exact h2
  have hQfac : evalXL (HahnSeries.single (-(M : ℤ)) 1) Q =
      Polynomial.C (HahnSeries.C cQ) * (V.map fun v => Polynomial.X - Polynomial.C v).prod := by
    have h1 := hspQ.eq_prod_roots
    rw [(hQ₁_mon.map _).leadingCoeff, map_one, one_mul] at h1
    conv_lhs at h1 => rw [hQ₁k_eq]
    have h2 := congrArg (Polynomial.C (HahnSeries.C cQ) * ·) h1
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hcQL, map_one, one_mul] at h2
    exact h2
  have hUcard : U.card = P.totalDegree := by
    rw [← hspP.natDegree_eq_card_roots, hP₁k_eq, Polynomial.natDegree_C_mul (inv_ne_zero hcPL)]
    have h1 := (evalXL_sub_natDegree_eq hP (HahnSeries.single (-(M : ℤ)) 1) 0).1
    have hsub0 : evalXL (HahnSeries.single (-(M : ℤ)) 1) P - Polynomial.C 0 =
        evalXL (HahnSeries.single (-(M : ℤ)) 1) P := by apply Polynomial.ext; intro j; simp
    rwa [hsub0] at h1
  have hVcard : V.card = Q.totalDegree := by
    rw [← hspQ.natDegree_eq_card_roots, hQ₁k_eq, Polynomial.natDegree_C_mul (inv_ne_zero hcQL)]
    have h1 := (evalXL_sub_natDegree_eq hQ (HahnSeries.single (-(M : ℤ)) 1) 0).1
    have hsub0 : evalXL (HahnSeries.single (-(M : ℤ)) 1) Q - Polynomial.C 0 =
        evalXL (HahnSeries.single (-(M : ℤ)) 1) Q := by apply Polynomial.ext; intro j; simp
    rwa [hsub0] at h1
  have hτ_ord1 : psToL τ ≠ 0 ∧ (psToL τ).order = 1 := by
    have hne : psToL τ ≠ 0 := fun h => hτ1 (by
      have h0 : τ = 0 := psToL_injective (by rw [h, map_zero])
      rw [h0, map_zero])
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · apply HahnSeries.order_le_of_coeff_ne_zero
      rw [psToL_coeff, if_pos (by omega)]; exact hτ1
    · rw [HahnSeries.le_order_iff_forall hne]
      intro j hj
      rw [psToL_coeff]
      by_cases h0 : 0 ≤ j
      · have hj0 : j = 0 := by omega
        rw [if_pos h0, hj0]; simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hτ0
      · rw [if_neg h0]
  have hPy₂_eq : evalL (HahnSeries.single (-(M : ℤ)) 1) y₂ P =
      HahnSeries.C (w₀ 0) + HahnSeries.C α * expandL k hk ((psToL τ) ^ m) := by
    have h1 := congrArg (expandL k hk) hPy₁
    rw [evalL_map_hom (expandL k hk) (expandL_C k hk), expandL_single,
      show (k : ℤ) * -(r : ℤ) = -(M : ℤ) by push_cast [M]; ring,
      map_add, map_mul, expandL_C, expandL_C] at h1
    exact h1
  have hQy₂_eq : evalL (HahnSeries.single (-(M : ℤ)) 1) y₂ Q =
      HahnSeries.C (w₀ 1) + HahnSeries.C β * expandL k hk ((psToL τ) ^ m) := by
    have h1 := congrArg (expandL k hk) hQy₁
    rw [evalL_map_hom (expandL k hk) (expandL_C k hk), expandL_single,
      show (k : ℤ) * -(r : ℤ) = -(M : ℤ) by push_cast [M]; ring,
      map_add, map_mul, expandL_C, expandL_C] at h1
    exact h1
  have hterm_ord : ∀ (γ : ℂ), γ ≠ 0 →
      HahnSeries.C (Γ := ℤ) γ * expandL k hk ((psToL τ) ^ m) ≠ 0 ∧
      (HahnSeries.C (Γ := ℤ) γ * expandL k hk ((psToL τ) ^ m)).order = (k : ℤ) * (m : ℤ) := by
    intro γ hγ
    have hγL : HahnSeries.C (Γ := ℤ) γ ≠ 0 := fun h => hγ (by
      have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h; simpa using this)
    have hpow_ne : (psToL τ) ^ m ≠ 0 := pow_ne_zero m hτ_ord1.1
    have hexp_ne : expandL k hk ((psToL τ) ^ m) ≠ 0 :=
      fun h => hpow_ne (expandL_injective k hk (by simpa using h))
    refine ⟨mul_ne_zero hγL hexp_ne, ?_⟩
    rw [HahnSeries.order_mul hγL hexp_ne, HahnSeries.order_C, zero_add,
      expandL_order k hk hpow_ne, hahn_order_pow hτ_ord1.1, hτ_ord1.2, mul_one]
  have hsum_props : ∀ (w_c γ : ℂ), γ ≠ 0 →
      let z := HahnSeries.C (Γ := ℤ) w_c + HahnSeries.C γ * expandL k hk ((psToL τ) ^ m)
      z ≠ 0 ∧ 0 ≤ z.order ∧ z.coeff 0 = w_c := by
    intro w_c γ hγ z
    obtain ⟨ht_ne, ht_ord⟩ := hterm_ord γ hγ
    have hkm_pos : (0 : ℤ) < (k : ℤ) * (m : ℤ) := by positivity
    have ht0 : (HahnSeries.C (Γ := ℤ) γ * expandL k hk ((psToL τ) ^ m)).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hz_c0 : z.coeff 0 = w_c := by
      dsimp only [z]; rw [HahnSeries.coeff_add, ht0, add_zero]; simp
    have hz_ne : z ≠ 0 := by
      intro h0
      have hkm := congrArg (fun s : LaurentSeries ℂ => s.coeff ((k : ℤ) * (m : ℤ))) h0
      dsimp only [z] at hkm
      rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_gt hkm_pos),
        zero_add, HahnSeries.coeff_zero] at hkm
      have hc := HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
      rw [ht_ord] at hc
      exact hc hkm
    have hz_nn : 0 ≤ z.order := by
      rw [HahnSeries.le_order_iff_forall hz_ne]
      intro j hj
      dsimp only [z]
      rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hj),
        zero_add]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    exact ⟨hz_ne, hz_nn, hz_c0⟩
  obtain ⟨hPy₂_ne, hPy₂_nn, hPy₂_c0⟩ := hsum_props (w₀ 0) α hα
  obtain ⟨hQy₂_ne, hQy₂_nn, hQy₂_c0⟩ := hsum_props (w₀ 1) β hβ
  rw [← hPy₂_eq] at hPy₂_ne hPy₂_nn hPy₂_c0
  rw [← hQy₂_eq] at hQy₂_ne hQy₂_nn hQy₂_c0
  have hy₂_ord : y₂ = 0 ∨ -(M : ℤ) ≤ y₂.order := by
    by_cases h0 : y₂ = 0
    · exact Or.inl h0
    · right
      apply order_ge_neg_M_of_root hP hM (Or.inr hPy₂_nn) h0
      rw [Polynomial.eval_sub, Polynomial.eval_C, evalXL_eval, sub_self]
  have hUord : ∀ u ∈ U, u = 0 ∨ -(M : ℤ) ≤ u.order := fun u hu => by
    by_cases h0 : u = 0
    · exact Or.inl h0
    · right
      apply order_ge_neg_M_of_root hP hM (Or.inl rfl) h0
      have hroot : (P₁.map (expandL k hk)).eval u = 0 :=
        (Polynomial.mem_roots (hP₁_mon.map _).ne_zero).mp hu
      rw [hP₁k_eq, Polynomial.eval_mul, Polynomial.eval_C] at hroot
      have h1 := (mul_eq_zero.mp hroot).resolve_left (inv_ne_zero hcPL)
      simpa using h1
  have hVord : ∀ v ∈ V, v = 0 ∨ -(M : ℤ) ≤ v.order := fun v hv => by
    by_cases h0 : v = 0
    · exact Or.inl h0
    · right
      apply order_ge_neg_M_of_root hQ hM (Or.inl rfl) h0
      have hroot : (Q₁.map (expandL k hk)).eval v = 0 :=
        (Polynomial.mem_roots (hQ₁_mon.map _).ne_zero).mp hv
      rw [hQ₁k_eq, Polynomial.eval_mul, Polynomial.eval_C] at hroot
      have h1 := (mul_eq_zero.mp hroot).resolve_left (inv_ne_zero hcQL)
      simpa using h1
  obtain ⟨f, g, ξ₀, hf_pos, hg_pos, hdeg_eq, hfξ₀, hgξ₀, hesc_fg⟩ :=
    chau_dicritical_from_split hP hQ hJ hM w₀ y₂ hy₂_ord U V hUcard hVcard hPfac hQfac
      hUord hVord hPy₂_ne hPy₂_nn hPy₂_c0 hQy₂_ne hQy₂_nn hQy₂_c0
  -- Show f, g parameterize H!
  let φ_fg : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f, g]
  have hφ_ev : ∀ (K : A) (ξ : ℂ), (φ_fg K).eval ξ = eval ![f.eval ξ, g.eval ξ] K := by
    intro K ξ
    induction K using MvPolynomial.induction_on with
    | C a => simp [φ_fg]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [φ_fg]
  have hprod0 : (∏ K ∈ C, φ_fg K) = 0 := by
    apply Polynomial.funext
    intro ξ
    rw [Polynomial.eval_zero]
    change Polynomial.evalRingHom ξ (∏ K ∈ C, φ_fg K) = 0
    rw [map_prod]
    obtain ⟨K, hKC, hK0⟩ := (hescC ![f.eval ξ, g.eval ξ]).mp (hesc_fg ξ)
    exact Finset.prod_eq_zero hKC (by simpa [hφ_ev] using hK0)
  obtain ⟨H₁, hH₁C, hH₁0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hH₁_eq : H₁ = H := by
    by_contra hne
    apply hw₀_other H₁ hH₁C hne
    have h1 := congrArg (Polynomial.eval ξ₀) hH₁0
    rw [hφ_ev, Polynomial.eval_zero] at h1
    have hw_eq : ![f.eval ξ₀, g.eval ξ₀] = w₀ := by
      funext i; fin_cases i
      · exact hfξ₀
      · exact hgξ₀
    rwa [hw_eq] at h1
  rw [hH₁_eq] at hH₁0
  have hon : ∀ ξ : ℂ, eval ![f.eval ξ, g.eval ξ] H = 0 := fun ξ => by
    rw [← hφ_ev, hH₁0, Polynomial.eval_zero]
  exact ⟨f, g, hf_pos, hg_pos, hdeg_eq, surj_of_param_on_irred (hirr H hHC) hf_pos hg_pos hon⟩

end AsymCurve
