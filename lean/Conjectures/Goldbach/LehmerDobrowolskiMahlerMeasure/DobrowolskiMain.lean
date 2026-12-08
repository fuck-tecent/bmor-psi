import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiTools
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiCapelli

namespace LehmerDobrowolski

/-! ### Chunk 4e: Resultant Lower Bounds, Cantor-Straus Assembly, Northcott & Dobrowolski -/

lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℂ) (i : ι) (hi : i ∈ s) :
    (Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (α j)))).eval (α i) =
      ∏ j ∈ s.erase i, (α i - α j) := by
  have hsplit : ∏ j ∈ s, (Polynomial.X - Polynomial.C (α j)) =
      (Polynomial.X - Polynomial.C (α i)) * ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (α j)) :=
    (Finset.mul_prod_erase s (fun j => Polynomial.X - Polynomial.C (α j)) hi).symm
  rw [hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
  have h0 : (Polynomial.X - Polynomial.C (α i)).eval (α i) = 0 := by simp
  have hd : (Polynomial.derivative (Polynomial.X - Polynomial.C (α i))).eval (α i) = 1 := by simp
  rw [hd, one_mul, h0, zero_mul, add_zero, Polynomial.eval_prod]
  simp

lemma discriminant_norm_ge_one (P : Polynomial ℤ) (hP : P.Monic)
    (α : Fin P.natDegree → ℂ) (hinj : Function.Injective α)
    (hroots : (P.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map α)
    (hprod : P.map (Int.castRingHom ℂ) = ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i))) :
    (1 : ℝ) ≤ ∏ i : Fin P.natDegree, ∏ j ∈ Finset.univ.filter (fun j : Fin P.natDegree => j ≠ i), ‖α i - α j‖ := by
  have hres := eval_prod_eq_resultant P (Polynomial.derivative P) hP P.natDegree
    ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _))
  have hderiv_eval : ∀ i : Fin P.natDegree,
      ((Polynomial.derivative P).map (Int.castRingHom ℂ)).eval (α i) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin P.natDegree => j ≠ i), (α i - α j) := by
    intro i
    rw [← Polynomial.derivative_map, hprod, derivative_finset_prod_X_sub_C Finset.univ α i (Finset.mem_univ i)]
    congr 1
    ext j
    simp [Finset.mem_erase, Finset.mem_filter]
  rw [hroots, Multiset.map_map] at hres
  change ((P.resultant (Polynomial.derivative P) P.natDegree P.natDegree : ℤ) : ℂ) =
      ∏ i : Fin P.natDegree, ((Polynomial.derivative P).map (Int.castRingHom ℂ)).eval (α i) at hres
  simp_rw [hderiv_eval] at hres
  have hne : (∏ i : Fin P.natDegree, ∏ j ∈ Finset.univ.filter (fun j : Fin P.natDegree => j ≠ i), (α i - α j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => (Finset.mem_filter.mp hj).2 (hinj heq).symm
  have hint_ne : P.resultant (Polynomial.derivative P) P.natDegree P.natDegree ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hres; exact hne hres.symm
  have hnorm_eq : ‖((P.resultant (Polynomial.derivative P) P.natDegree P.natDegree : ℤ) : ℂ)‖ =
      ∏ i : Fin P.natDegree, ∏ j ∈ Finset.univ.filter (fun j : Fin P.natDegree => j ≠ i), ‖α i - α j‖ := by
    rw [hres, norm_prod]
    refine Finset.prod_congr rfl fun i _ => norm_prod _ _
  rw [← hnorm_eq, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hint_ne

lemma cross_resultant_norm_ge_one (P₁ P₂ : Polynomial ℤ) (hP₁ : P₁.Monic) (_hP₂ : P₂.Monic)
    (α : Fin P₁.natDegree → ℂ) (β : Fin P₂.natDegree → ℂ)
    (hroots₁ : (P₁.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map α)
    (hprod₂ : P₂.map (Int.castRingHom ℂ) = ∏ j : Fin P₂.natDegree, (Polynomial.X - Polynomial.C (β j)))
    (hdisj : ∀ i j, α i ≠ β j) :
    (1 : ℝ) ≤ ∏ i : Fin P₁.natDegree, ∏ j : Fin P₂.natDegree, ‖α i - β j‖ := by
  have hres := eval_prod_eq_resultant P₁ P₂ hP₁ P₂.natDegree le_rfl
  rw [hroots₁, Multiset.map_map] at hres
  change ((P₁.resultant P₂ P₁.natDegree P₂.natDegree : ℤ) : ℂ) =
      ∏ i : Fin P₁.natDegree, (P₂.map (Int.castRingHom ℂ)).eval (α i) at hres
  simp_rw [hprod₂, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hres
  have hne : (∏ i : Fin P₁.natDegree, ∏ j : Fin P₂.natDegree, (α i - β j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j)
  have hint_ne : P₁.resultant P₂ P₁.natDegree P₂.natDegree ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hres; exact hne hres.symm
  have hnorm_eq : ‖((P₁.resultant P₂ P₁.natDegree P₂.natDegree : ℤ) : ℂ)‖ =
      ∏ i : Fin P₁.natDegree, ∏ j : Fin P₂.natDegree, ‖α i - β j‖ := by
    rw [hres, norm_prod]
    refine Finset.prod_congr rfl fun i _ => norm_prod _ _
  rw [← hnorm_eq, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hint_ne

lemma fermat_resultant_norm_ge_pow (Q : Polynomial ℤ) (hQ : Q.Monic)
    (α : Fin Q.natDegree → ℂ)
    (hroots : (Q.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map α)
    (hprod : Q.map (Int.castRingHom ℂ) = ∏ j : Fin Q.natDegree, (Polynomial.X - Polynomial.C (α j)))
    (p : ℕ) (hp : p.Prime) (hdisj : ∀ i j, (α i) ^ p ≠ α j) :
    (p : ℝ) ^ Q.natDegree ≤ ∏ i : Fin Q.natDegree, ∏ j : Fin Q.natDegree, ‖(α i) ^ p - α j‖ := by
  obtain ⟨H, hH⟩ := poly_fermat_congruence Q p hp
  have hQ_eval_p : ∀ i : Fin Q.natDegree,
      (Q.map (Int.castRingHom ℂ)).eval ((α i) ^ p) =
        (p : ℂ) * (H.map (Int.castRingHom ℂ)).eval (α i) := by
    intro i
    have hα0 : (Q.map (Int.castRingHom ℂ)).eval (α i) = 0 := by
      rw [hprod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hmap := congrArg (fun f : Polynomial ℤ => (f.map (Int.castRingHom ℂ)).eval (α i)) hH
    simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      hα0, zero_pow hp.ne_zero, sub_zero] at hmap
    simpa using hmap
  have hres := eval_prod_eq_resultant Q H hQ H.natDegree le_rfl
  rw [hroots, Multiset.map_map] at hres
  change ((Q.resultant H Q.natDegree H.natDegree : ℤ) : ℂ) =
      ∏ i : Fin Q.natDegree, (H.map (Int.castRingHom ℂ)).eval (α i) at hres
  have hprod_eq : (∏ i : Fin Q.natDegree, ∏ j : Fin Q.natDegree, ((α i) ^ p - α j)) =
      (p : ℂ) ^ Q.natDegree * ((Q.resultant H Q.natDegree H.natDegree : ℤ) : ℂ) := by
    have h1 : ∀ i : Fin Q.natDegree,
        ∏ j : Fin Q.natDegree, ((α i) ^ p - α j) = (p : ℂ) * (H.map (Int.castRingHom ℂ)).eval (α i) := by
      intro i
      rw [← hQ_eval_p i, hprod, Polynomial.eval_prod]
      simp
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hres]
  have hne : (∏ i : Fin Q.natDegree, ∏ j : Fin Q.natDegree, ((α i) ^ p - α j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j)
  have hint_ne : Q.resultant H Q.natDegree H.natDegree ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, mul_zero] at hprod_eq; exact hne hprod_eq
  have hnorm_lhs : ‖∏ i : Fin Q.natDegree, ∏ j : Fin Q.natDegree, ((α i) ^ p - α j)‖ =
      ∏ i : Fin Q.natDegree, ∏ j : Fin Q.natDegree, ‖(α i) ^ p - α j‖ := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => norm_prod _ _
  rw [← hnorm_lhs, hprod_eq, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
  have h1 : (1 : ℝ) ≤ (|Q.resultant H Q.natDegree H.natDegree| : ℝ) := by
    exact_mod_cast Int.one_le_abs hint_ne
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)) Q.natDegree]

lemma choose_le_exp_div_pow (N k r j : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (hr : r < k) (hj : j < N) :
    (Nat.choose j r : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_le : (Nat.choose j r : ℝ) ≤ (Nat.choose N r : ℝ) := by
    exact_mod_cast Nat.choose_le_choose r (le_of_lt hj)
  have hterm_le : (Nat.choose N r : ℝ) * ((k : ℝ) / (N : ℝ)) ^ r ≤
      ∑ m ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * (1 : ℝ) ^ (N - m) * (Nat.choose N m : ℝ) := by
    have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum
      (f := fun m => ((k : ℝ) / (N : ℝ)) ^ m * (1 : ℝ) ^ (N - m) * (Nat.choose N m : ℝ))
      (fun m _ => by positivity) hmem
    simpa [mul_comm] using h1
  have hsum_eq : ∑ m ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * (1 : ℝ) ^ (N - m) * (Nat.choose N m : ℝ) =
      ((k : ℝ) / (N : ℝ) + 1) ^ N := (add_pow ((k : ℝ) / (N : ℝ)) 1 N).symm
  have hexp_le : ((k : ℝ) / (N : ℝ) + 1) ^ N ≤ Real.exp (k : ℝ) := by
    calc ((k : ℝ) / (N : ℝ) + 1) ^ N
        ≤ (Real.exp ((k : ℝ) / (N : ℝ))) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) N
      _ = Real.exp ((N : ℝ) * ((k : ℝ) / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (k : ℝ) := by congr 1; field_simp [hN_pos.ne']
  have hprod_le : (Nat.choose N r : ℝ) * ((k : ℝ) / (N : ℝ)) ^ r ≤ Real.exp (k : ℝ) :=
    hterm_le.trans (hsum_eq.le.trans hexp_le)
  have hch_bound : (Nat.choose N r : ℝ) ≤ Real.exp (k : ℝ) * ((N : ℝ) / (k : ℝ)) ^ r := by
    have h1 := mul_le_mul_of_nonneg_right hprod_le (show (0 : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ r by positivity)
    have hcancel : ((k : ℝ) / (N : ℝ)) ^ r * ((N : ℝ) / (k : ℝ)) ^ r = 1 := by
      rw [← mul_pow]
      have : (k : ℝ) / (N : ℝ) * ((N : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_pos.ne', hN_pos.ne']
      rw [this, one_pow]
    calc (Nat.choose N r : ℝ) = (Nat.choose N r : ℝ) * (((k : ℝ) / (N : ℝ)) ^ r * ((N : ℝ) / (k : ℝ)) ^ r) := by
          rw [hcancel, mul_one]
      _ = (Nat.choose N r : ℝ) * ((k : ℝ) / (N : ℝ)) ^ r * ((N : ℝ) / (k : ℝ)) ^ r := by ring
      _ ≤ Real.exp (k : ℝ) * ((N : ℝ) / (k : ℝ)) ^ r := h1
  have h1_le : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [one_le_div hk_pos]; exact_mod_cast hkN
  have hpow_le : ((N : ℝ) / (k : ℝ)) ^ r ≤ ((N : ℝ) / (k : ℝ)) ^ k :=
    pow_le_pow_right₀ h1_le (le_of_lt hr)
  calc (Nat.choose j r : ℝ) ≤ (Nat.choose N r : ℝ) := hch_le
    _ ≤ Real.exp (k : ℝ) * ((N : ℝ) / (k : ℝ)) ^ r := hch_bound
    _ ≤ Real.exp (k : ℝ) * ((N : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = (Real.exp 1) ^ k * ((N : ℝ) / (k : ℝ)) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

lemma cantor_straus_matrix_ineq (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (L k s : ℕ) (hd_pos : 0 < Q.natDegree) (hk_pos : 1 ≤ k)
    (primes : Fin s → ℕ) (hprimes_inj : Function.Injective primes)
    (hprimes_prime : ∀ t : Fin s, (primes t).Prime)
    (hprimes_gt : ∀ t : Fin s, L < primes t)
    (hprimes_le : ∀ t : Fin s, primes t ≤ 10 * L)
    (hnodup_t : ∀ t : Fin s, ((powRootsPoly Q (primes t)).map (Int.castRingHom ℂ)).roots.Nodup) :
    (L : ℝ) ^ (2 * k * s * Q.natDegree) ≤
      ((Q.natDegree * (k + s) : ℕ) : ℝ) ^ (Q.natDegree * (k + s)) *
      (Real.exp 1 * ((Q.natDegree * (k + s) : ℕ) : ℝ) / (k : ℝ)) ^ (2 * k * k * Q.natDegree) *
      (mahler Q) ^ (2 * (Q.natDegree * (k + s)) * (k + 10 * L * s)) := by
  set d := Q.natDegree
  let primesNat : ℕ → ℕ := fun m => if h : m < s then primes ⟨m, h⟩ else 2
  obtain ⟨α, hα_roots, hα_prod⟩ := monic_exists_root_enum Q hQmon
  have hα_nodup : (Q.map (Int.castRingHom ℂ)).roots.Nodup := monic_irreducible_roots_nodup Q hQmon hQirr
  have hα_inj : Function.Injective α := by
    rw [hα_roots] at hα_nodup
    intro a b hab
    by_contra hne
    have hmem : a ∈ Finset.univ.val.erase b := by
      rw [Multiset.mem_erase_of_ne hne]; exact Finset.mem_univ a
    have hsplit : Finset.univ.val = b ::ₘ Finset.univ.val.erase b :=
      (Multiset.cons_erase (Finset.mem_univ b)).symm
    rw [hsplit, Multiset.map_cons, Multiset.nodup_cons] at hα_nodup
    exact hα_nodup.1 (hab ▸ Multiset.mem_map_of_mem α hmem)
  have hα_mem : ∀ a : Fin d, α a ∈ (Q.map (Int.castRingHom ℂ)).roots := fun a => by
    rw [hα_roots]; exact Multiset.mem_map_of_mem α (Finset.mem_univ a)
  have hpow_inj : ∀ t : Fin s, Function.Injective (fun a : Fin d => (α a) ^ (primes t)) := by
    intro t
    have hnod := hnodup_t t
    rw [powRootsPoly_roots Q hQmon (primes t) (hprimes_prime t).pos, hα_roots, Multiset.map_map] at hnod
    intro a b hab
    by_contra hne
    have hmem : a ∈ Finset.univ.val.erase b := by
      rw [Multiset.mem_erase_of_ne hne]; exact Finset.mem_univ a
    have hsplit : Finset.univ.val = b ::ₘ Finset.univ.val.erase b :=
      (Multiset.cons_erase (Finset.mem_univ b)).symm
    rw [hsplit, Multiset.map_cons, Multiset.nodup_cons] at hnod
    have hab' : ((fun z : ℂ => z ^ primes t) ∘ α) a = ((fun z : ℂ => z ^ primes t) ∘ α) b := hab
    exact hnod.1 (hab' ▸ Multiset.mem_map_of_mem ((fun z : ℂ => z ^ primes t) ∘ α) hmem)
  have hdisj_Q : ∀ (t : Fin s) (a b : Fin d), (α a) ^ (primes t) ≠ α b := fun t a b =>
    no_root_eq_prime_pow Q hQmon hQirr hM (primes t) (hprimes_prime t).two_le (α a) (α b) (hα_mem a) (hα_mem b)
  have hdisj_PQ : ∀ (t u : Fin s), t ≠ u → ∀ a b : Fin d, (α a) ^ (primes t) ≠ (α b) ^ (primes u) :=
    fun t u htu a b => no_prime_pow_eq_other_prime_pow Q hQmon hQirr hM (primes t) (primes u)
      (hprimes_prime t).pos (hprimes_prime u).pos (fun h => htu (hprimes_inj h)) (α a) (α b) (hα_mem a) (hα_mem b)
  set N := d * (k + s)
  let eN : Fin d × Fin (k + s) ≃ Fin N := finProdFinEquiv
  let pts : Fin N → ℂ := fun i =>
    let p := eN.symm i
    if p.2.1 < k then α p.1 else (α p.1) ^ (primesNat (p.2.1 - k))
  let ord : Fin N → ℕ := fun i =>
    let p := eN.symm i
    if p.2.1 < k then p.2.1 else 0
  have hpts_ord_inj : Function.Injective (fun i => (pts i, ord i)) := by
    intro i₁ i₂ heq
    have hpt : pts i₁ = pts i₂ := congrArg Prod.fst heq
    have hord : ord i₁ = ord i₂ := congrArg Prod.snd heq
    have hp_eq : eN.symm i₁ = eN.symm i₂ := by
      rcases h1 : eN.symm i₁ with ⟨a₁, r₁⟩
      rcases h2 : eN.symm i₂ with ⟨a₂, r₂⟩
      dsimp only [pts, ord] at hpt hord
      rw [h1, h2] at hpt hord
      by_cases hr1 : r₁.1 < k <;> by_cases hr2 : r₂.1 < k
      · simp only [hr1, hr2, ↓reduceIte] at hpt hord
        exact Prod.ext (hα_inj hpt) (Fin.ext hord)
      · have hs2 : r₂.1 - k < s := by omega
        simp only [hr1, hr2, ↓reduceIte, primesNat, hs2, ↓reduceDIte] at hpt
        exact absurd hpt.symm (hdisj_Q ⟨r₂.1 - k, hs2⟩ a₂ a₁)
      · have hs1 : r₁.1 - k < s := by omega
        simp only [hr1, hr2, ↓reduceIte, primesNat, hs1, ↓reduceDIte] at hpt
        exact absurd hpt (hdisj_Q ⟨r₁.1 - k, hs1⟩ a₁ a₂)
      · have hs1 : r₁.1 - k < s := by omega
        have hs2 : r₂.1 - k < s := by omega
        simp only [hr1, hr2, ↓reduceIte, primesNat, hs1, hs2, ↓reduceDIte] at hpt
        by_cases ht : (⟨r₁.1 - k, hs1⟩ : Fin s) = ⟨r₂.1 - k, hs2⟩
        · rw [ht] at hpt
          have ha : a₁ = a₂ := hpow_inj ⟨r₂.1 - k, hs2⟩ hpt
          have hr : r₁ = r₂ := Fin.ext (by have := congrArg Fin.val ht; dsimp only at this; omega)
          exact Prod.ext ha hr
        · exact absurd hpt (hdisj_PQ ⟨r₁.1 - k, hs1⟩ ⟨r₂.1 - k, hs2⟩ ht a₁ a₂)
    exact eN.symm.injective hp_eq
  have hdown : ∀ i r, r < ord i → ∃ j, pts j = pts i ∧ ord j = r := by
    intro i r hr
    rcases h1 : eN.symm i with ⟨a, r'⟩
    dsimp only [ord] at hr
    rw [h1] at hr
    by_cases hlt : r'.1 < k
    · simp only [hlt, ↓reduceIte] at hr
      let j := eN (a, ⟨r, by omega⟩)
      refine ⟨j, ?_, ?_⟩
      · dsimp only [pts, j]
        rw [Equiv.symm_apply_apply, h1]
        have hrk : r < k := by omega
        simp [hrk, hlt]
      · dsimp only [ord, j]
        rw [Equiv.symm_apply_apply]
        have hrk : r < k := by omega
        simp [hrk]
    · simp only [hlt, ↓reduceIte] at hr
      omega
  let W : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => (Nat.choose j.1 (ord i) : ℂ) * (pts i) ^ (j.1 - ord i)
  have hvand := confluent_vandermonde_norm_det_sq N pts ord hpts_ord_inj hdown
  let val : Fin d × Fin (k + s) → ℂ := fun p => pts (eN p)
  have hval_lt : ∀ (a : Fin d) (r : Fin k), val (a, Fin.castAdd s r) = α a := fun a r => by
    dsimp only [val, pts]; rw [Equiv.symm_apply_apply]; simp [r.2]
  have hval_ge : ∀ (a : Fin d) (t : Fin s), val (a, Fin.natAdd k t) = (α a) ^ (primes t) := fun a t => by
    dsimp only [val, pts]; rw [Equiv.symm_apply_apply]
    have hnot : ¬ k + t.1 < k := by omega
    have hsub : k + t.1 - k = t.1 := Nat.add_sub_cancel_left k t.1
    simp only [Fin.val_natAdd, hnot, ↓reduceIte, hsub, primesNat, t.2, ↓reduceDIte, Fin.eta]
  have hvand_prod : ‖W.det‖ ^ 2 =
      ∏ p : Fin d × Fin (k + s), ∏ q : Fin d × Fin (k + s),
        if val p ≠ val q then ‖val p - val q‖ else 1 := by
    rw [hvand, ← Equiv.prod_comp eN]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Finset.prod_filter, ← Equiv.prod_comp eN]
  have hblock_ge1 : (L : ℝ) ^ (2 * k * s * d) ≤ ‖W.det‖ ^ 2 := by
    have houter : ∀ f : Fin d × Fin (k + s) → ℝ,
        (∏ p : Fin d × Fin (k + s), f p) =
        (∏ r : Fin k, ∏ a : Fin d, f (a, Fin.castAdd s r)) *
        (∏ t : Fin s, ∏ a : Fin d, f (a, Fin.natAdd k t)) := by
      intro f
      rw [Fintype.prod_prod_type, Finset.prod_comm, Fin.prod_univ_add]
    have hsplit : ‖W.det‖ ^ 2 =
        ((∏ _r₁ : Fin k, ∏ _r₂ : Fin k, ∏ a : Fin d, ∏ b : Fin d, if α a ≠ α b then ‖α a - α b‖ else 1) *
         (∏ _r : Fin k, ∏ t : Fin s, ∏ a : Fin d, ∏ b : Fin d, ‖α a - (α b) ^ (primes t)‖)) *
        ((∏ t : Fin s, ∏ _r : Fin k, ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖) *
         (∏ t : Fin s, ∏ u : Fin s, ∏ a : Fin d, ∏ b : Fin d,
           if (α a) ^ (primes t) ≠ (α b) ^ (primes u) then ‖(α a) ^ (primes t) - (α b) ^ (primes u)‖ else 1)) := by
      rw [hvand_prod, houter]
      congr 1
      · simp_rw [houter, Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun r₁ _ => ?_
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun r₂ _ => Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
          simp [hval_lt]
        · refine Finset.prod_congr rfl fun r₁ _ => ?_
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
          simp [hval_lt, hval_ge, (hdisj_Q t b a).symm]
      · simp_rw [houter, Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun r₂ _ => Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
          simp [hval_lt, hval_ge, hdisj_Q t a b]
        · refine Finset.prod_congr rfl fun t _ => ?_
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
          simp [hval_ge]
    have hF1 : (1 : ℝ) ≤ ∏ _r₁ : Fin k, ∏ _r₂ : Fin k, ∏ a : Fin d, ∏ b : Fin d,
        if α a ≠ α b then ‖α a - α b‖ else 1 := by
      have hdisc := discriminant_norm_ge_one Q hQmon α hα_inj hα_roots hα_prod
      have hinner : (1 : ℝ) ≤ ∏ a : Fin d, ∏ b : Fin d, if α a ≠ α b then ‖α a - α b‖ else 1 := by
        convert hdisc using 1
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hba : b ≠ a
        · have hab : α a ≠ α b := fun h => hba (hα_inj h).symm
          simp [hba, hab]
        · push Not at hba; subst hba; simp
      have h1 : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → 1 ≤ ∏ _i : Fin n, x := fun n x hx => by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact one_le_pow₀ hx
      exact h1 k _ (h1 k _ hinner)
    have hfermat_t : ∀ t : Fin s, (L : ℝ) ^ d ≤ ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖ := fun t => by
      have h1 := fermat_resultant_norm_ge_pow Q hQmon α hα_roots hα_prod (primes t) (hprimes_prime t) (hdisj_Q t)
      have hLlt : (L : ℝ) ≤ (primes t : ℝ) := by exact_mod_cast (hprimes_gt t).le
      exact (pow_le_pow_left₀ (by positivity) hLlt d).trans h1
    have hF2 : (L : ℝ) ^ (k * s * d) ≤ ∏ _r : Fin k, ∏ t : Fin s, ∏ a : Fin d, ∏ b : Fin d,
        ‖α a - (α b) ^ (primes t)‖ := by
      have hswap : ∀ t : Fin s,
          (∏ a : Fin d, ∏ b : Fin d, ‖α a - (α b) ^ (primes t)‖) =
          (∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖) := fun t => by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => norm_sub_rev _ _
      simp_rw [hswap]
      have hs_ge : (L : ℝ) ^ (s * d) ≤ ∏ t : Fin s, ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖ := by
        have hgen : ∀ S : Finset (Fin s),
            (L : ℝ) ^ (S.card * d) ≤ ∏ t ∈ S, ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert x S hx ihS =>
            rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.add_mul, one_mul, pow_add, mul_comm]
            exact mul_le_mul (hfermat_t x) ihS (by positivity) (by positivity)
        simpa using hgen Finset.univ
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (L : ℝ) ^ (k * s * d) = ((L : ℝ) ^ (s * d)) ^ k := by rw [← pow_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hs_ge k
    have hF3 : (L : ℝ) ^ (k * s * d) ≤ ∏ t : Fin s, ∏ _r : Fin k, ∏ a : Fin d, ∏ b : Fin d,
        ‖(α a) ^ (primes t) - α b‖ := by
      rw [Finset.prod_comm]
      have hswap : ∀ t : Fin s,
          (∏ a : Fin d, ∏ b : Fin d, ‖α a - (α b) ^ (primes t)‖) =
          (∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖) := fun t => by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => norm_sub_rev _ _
      simpa [hswap] using hF2
    have hF4 : (1 : ℝ) ≤ ∏ t : Fin s, ∏ u : Fin s, ∏ a : Fin d, ∏ b : Fin d,
        if (α a) ^ (primes t) ≠ (α b) ^ (primes u) then ‖(α a) ^ (primes t) - (α b) ^ (primes u)‖ else 1 := by
      have htu_ge1 : ∀ t u : Fin s, (1 : ℝ) ≤ ∏ a : Fin d, ∏ b : Fin d,
          if (α a) ^ (primes t) ≠ (α b) ^ (primes u) then ‖(α a) ^ (primes t) - (α b) ^ (primes u)‖ else 1 := by
        intro t u
        set Pt := powRootsPoly Q (primes t)
        have hPt_mon : Pt.Monic := powRootsPoly_monic Q hQmon (primes t) (hprimes_prime t).pos
        have hPt_deg : Pt.natDegree = d := powRootsPoly_natDegree Q hQmon (primes t) (hprimes_prime t).pos
        let et : Fin Pt.natDegree ≃ Fin d := finCongr hPt_deg
        let βt : Fin Pt.natDegree → ℂ := fun a => (α (et a)) ^ (primes t)
        have hPt_roots : (Pt.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map βt := by
          rw [powRootsPoly_roots Q hQmon (primes t) (hprimes_prime t).pos, hα_roots, Multiset.map_map]
          have hcast : Finset.univ.val.map et = Finset.univ.val := by
            rw [← Finset.image_val_of_injOn et.injective.injOn]
            congr 1; ext x; simp
          rw [← hcast, Multiset.map_map]; rfl
        have hPt_prod : Pt.map (Int.castRingHom ℂ) = ∏ a : Fin Pt.natDegree, (Polynomial.X - Polynomial.C (βt a)) := by
          rw [monic_map_complex_eq_prod_roots Pt hPt_mon, hPt_roots, Multiset.map_map]; rfl
        by_cases htu : t = u
        · subst htu
          have hβt_inj : Function.Injective βt := fun a b h => et.injective (hpow_inj t h)
          have hdisc := discriminant_norm_ge_one Pt hPt_mon βt hβt_inj hPt_roots hPt_prod
          rw [← Equiv.prod_comp et]
          have hinner : ∀ a : Fin Pt.natDegree,
              (∏ b : Fin d, if (α (et a)) ^ (primes t) ≠ (α b) ^ (primes t) then
                ‖(α (et a)) ^ (primes t) - (α b) ^ (primes t)‖ else 1) =
              ∏ b ∈ Finset.univ.filter (fun b : Fin Pt.natDegree => b ≠ a), ‖βt a - βt b‖ := by
            intro a
            rw [← Equiv.prod_comp et, Finset.prod_filter]
            refine Finset.prod_congr rfl fun b _ => ?_
            by_cases hba : b ≠ a
            · have hne : βt a ≠ βt b := fun h => hba (hβt_inj h).symm
              change (if βt a ≠ βt b then ‖βt a - βt b‖ else 1) = if b ≠ a then ‖βt a - βt b‖ else 1
              split_ifs
              rfl
            · push Not at hba; subst hba; simp
          simp_rw [hinner]
          exact hdisc
        · set Pu := powRootsPoly Q (primes u)
          have hPu_mon : Pu.Monic := powRootsPoly_monic Q hQmon (primes u) (hprimes_prime u).pos
          have hPu_deg : Pu.natDegree = d := powRootsPoly_natDegree Q hQmon (primes u) (hprimes_prime u).pos
          let eu : Fin Pu.natDegree ≃ Fin d := finCongr hPu_deg
          let βu : Fin Pu.natDegree → ℂ := fun b => (α (eu b)) ^ (primes u)
          have hPu_roots : (Pu.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map βu := by
            rw [powRootsPoly_roots Q hQmon (primes u) (hprimes_prime u).pos, hα_roots, Multiset.map_map]
            have hcast : Finset.univ.val.map eu = Finset.univ.val := by
              rw [← Finset.image_val_of_injOn eu.injective.injOn]
              congr 1; ext x; simp
            rw [← hcast, Multiset.map_map]; rfl
          have hPu_prod : Pu.map (Int.castRingHom ℂ) = ∏ b : Fin Pu.natDegree, (Polynomial.X - Polynomial.C (βu b)) := by
            rw [monic_map_complex_eq_prod_roots Pu hPu_mon, hPu_roots, Multiset.map_map]; rfl
          have hcross := cross_resultant_norm_ge_one Pt Pu hPt_mon hPu_mon βt βu hPt_roots hPu_prod
            (fun a b => hdisj_PQ t u htu (et a) (eu b))
          rw [← Equiv.prod_comp et]
          have hinner : ∀ a : Fin Pt.natDegree,
              (∏ b : Fin d, if (α (et a)) ^ (primes t) ≠ (α b) ^ (primes u) then
                ‖(α (et a)) ^ (primes t) - (α b) ^ (primes u)‖ else 1) =
              ∏ b : Fin Pu.natDegree, ‖βt a - βu b‖ := by
            intro a
            rw [← Equiv.prod_comp eu]
            refine Finset.prod_congr rfl fun b _ => ?_
            have hne := hdisj_PQ t u htu (et a) (eu b)
            split_ifs
            rfl
          simp_rw [hinner]
          exact hcross
      have hprod_ge1 : ∀ (f : Fin s → ℝ), (∀ i, 1 ≤ f i) → 1 ≤ ∏ i : Fin s, f i := by
        intro f hf
        have hgen : ∀ S : Finset (Fin s), 1 ≤ ∏ i ∈ S, f i := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert x S hx ihS =>
            rw [Finset.prod_insert hx]
            have := hf x; nlinarith
        exact hgen Finset.univ
      exact hprod_ge1 _ fun t => hprod_ge1 _ fun u => htu_ge1 t u
    rw [hsplit]
    have hpow2 : (L : ℝ) ^ (2 * k * s * d) = (1 * (L : ℝ) ^ (k * s * d)) * ((L : ℝ) ^ (k * s * d) * 1) := by
      rw [one_mul, mul_one, ← pow_add]; congr 1; ring
    rw [hpow2]
    exact mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (by linarith))
      (mul_le_mul hF3 hF4 (by norm_num) (by positivity))
      (by positivity) (by positivity)
  have hhad := hadamard_det_bound N W
  have hM_prod : (∏ a : Fin d, max (1 : ℝ) ‖α a‖) = mahler Q := by
    unfold mahler
    rw [hQmon.leadingCoeff, Int.cast_one, norm_one, one_mul, hα_roots, Multiset.map_map]
    rfl
  have hk_le_N : k ≤ N := by dsimp only [N]; nlinarith
  have hrow_lt : ∀ (a : Fin d) (r : Fin k),
      ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2 ≤
        (N : ℝ) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (max (1 : ℝ) ‖α a‖) ^ (2 * N) := by
    intro a r
    have hterm : ∀ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2 ≤
        (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (max (1 : ℝ) ‖α a‖) ^ (2 * N) := by
      intro j
      have hW_eq : ‖W (eN (a, Fin.castAdd s r)) j‖ = (Nat.choose j.1 r.1 : ℝ) * ‖α a‖ ^ (j.1 - r.1) := by
        dsimp only [W, Matrix.of_apply, pts, ord]
        rw [Equiv.symm_apply_apply]
        simp [r.2]
      rw [hW_eq, mul_pow]
      have hch := choose_le_exp_div_pow N k r.1 j.1 hk_pos hk_le_N r.2 j.2
      have hch_sq : (Nat.choose j.1 r.1 : ℝ) ^ 2 ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) := by
        calc (Nat.choose j.1 r.1 : ℝ) ^ 2 ≤ ((Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
          _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
      have hα_sq : (‖α a‖ ^ (j.1 - r.1)) ^ 2 ≤ (max (1 : ℝ) ‖α a‖) ^ (2 * N) := by
        calc (‖α a‖ ^ (j.1 - r.1)) ^ 2 ≤ ((max (1 : ℝ) ‖α a‖) ^ (j.1 - r.1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) 2
          _ = (max (1 : ℝ) ‖α a‖) ^ (2 * (j.1 - r.1)) := by rw [← pow_mul, mul_comm _ 2]
          _ ≤ (max (1 : ℝ) ‖α a‖) ^ (2 * N) := pow_le_pow_right₀ (le_max_left 1 _) (by omega)
      exact mul_le_mul hch_sq hα_sq (by positivity) (by positivity)
    calc ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2
        ≤ ∑ _j : Fin N, ((Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (max (1 : ℝ) ‖α a‖) ^ (2 * N)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (N : ℝ) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (max (1 : ℝ) ‖α a‖) ^ (2 * N) := by
          simp [mul_assoc]
  have hrow_ge : ∀ (a : Fin d) (t : Fin s),
      ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2 ≤
        (N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N) := by
    intro a t
    have hterm : ∀ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2 ≤
        (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N) := by
      intro j
      have hW_eq : ‖W (eN (a, Fin.natAdd k t)) j‖ = ‖α a‖ ^ (primes t * j.1) := by
        dsimp only [W, Matrix.of_apply, pts, ord]
        rw [Equiv.symm_apply_apply]
        have hnot : ¬ k + t.1 < k := by omega
        have hsub : k + t.1 - k = t.1 := Nat.add_sub_cancel_left k t.1
        simp only [Fin.val_natAdd, hnot, ↓reduceIte, hsub, primesNat, t.2, ↓reduceDIte, Fin.eta,
          Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, norm_pow, ← pow_mul]
      rw [hW_eq, ← pow_mul]
      calc ‖α a‖ ^ (primes t * j.1 * 2)
          ≤ (max (1 : ℝ) ‖α a‖) ^ (primes t * j.1 * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        _ ≤ (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N) := by
            refine pow_le_pow_right₀ (le_max_left 1 _) ?_
            have h1 : primes t ≤ 10 * L := hprimes_le t
            have h2 : j.1 ≤ N := le_of_lt j.2
            nlinarith
    calc ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2
        ≤ ∑ _j : Fin N, (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N) := by simp
  have hprod_le_fin : ∀ (m : ℕ) (f g : Fin m → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → ∏ i : Fin m, f i ≤ ∏ i : Fin m, g i := by
    intro m f g hf hfg
    have hgen : ∀ S : Finset (Fin m), ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ihS =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hfg x) ihS (Finset.prod_nonneg fun i _ => hf i)
          ((hf x).trans (hfg x))
    exact hgen Finset.univ
  have hupper : ‖W.det‖ ^ 2 ≤
      (N : ℝ) ^ N * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) *
        (mahler Q) ^ (2 * N * (k + 10 * L * s)) := by
    have h1 : (∏ i : Fin N, ∑ j : Fin N, ‖W i j‖ ^ 2) =
        (∏ r : Fin k, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2) *
        (∏ t : Fin s, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2) := by
      rw [← Equiv.prod_comp eN, Fintype.prod_prod_type, Finset.prod_comm, Fin.prod_univ_add]
    have hpart1 : (∏ r : Fin k, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2) ≤
        (N : ℝ) ^ (k * d) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) * (mahler Q) ^ (2 * N * k) := by
      calc (∏ r : Fin k, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2)
          ≤ ∏ _r : Fin k, ∏ a : Fin d,
              ((N : ℝ) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (max (1 : ℝ) ‖α a‖) ^ (2 * N)) :=
            hprod_le_fin k _ _ (fun _ => Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              fun r => hprod_le_fin d _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun a => hrow_lt a r
        _ = (N : ℝ) ^ (k * d) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) * (mahler Q) ^ (2 * N * k) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hMpow : (∏ a : Fin d, (max (1 : ℝ) ‖α a‖) ^ (2 * N)) = (mahler Q) ^ (2 * N) := by
              rw [Finset.prod_pow, hM_prod]
            rw [hMpow]
            simp only [← pow_mul]
            congr 1
            · congr 1
              · congr 1; ring
              · congr 1; ring
    have hpart2 : (∏ t : Fin s, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2) ≤
        (N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * (10 * L * s)) := by
      calc (∏ t : Fin s, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2)
          ≤ ∏ _t : Fin s, ∏ a : Fin d, ((N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N)) :=
            hprod_le_fin s _ _ (fun _ => Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              fun t => hprod_le_fin d _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun a => hrow_ge a t
        _ = (N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * (10 * L * s)) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hMpow : (∏ a : Fin d, (max (1 : ℝ) ‖α a‖) ^ (2 * (10 * L) * N)) =
                (mahler Q) ^ (2 * (10 * L) * N) := by
              rw [Finset.prod_pow, hM_prod]
            rw [hMpow]
            simp only [← pow_mul]
            congr 1
            · congr 1; ring
            · congr 1; ring
    have hcomb := mul_le_mul hpart1 hpart2
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)
    rw [← h1] at hcomb
    have hmain := hhad.trans hcomb
    have heq_rhs : ((N : ℝ) ^ (k * d) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) * (mahler Q) ^ (2 * N * k)) *
        ((N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * (10 * L * s))) =
        (N : ℝ) ^ N * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) *
        (mahler Q) ^ (2 * N * (k + 10 * L * s)) := by
      have hN_add : k * d + s * d = N := by dsimp only [N]; ring
      have hM_add : 2 * N * k + 2 * N * (10 * L * s) = 2 * N * (k + 10 * L * s) := by ring
      calc ((N : ℝ) ^ (k * d) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) * (mahler Q) ^ (2 * N * k)) *
            ((N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * (10 * L * s)))
          = ((N : ℝ) ^ (k * d) * (N : ℝ) ^ (s * d)) *
            (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) *
            ((mahler Q) ^ (2 * N * k) * (mahler Q) ^ (2 * N * (10 * L * s))) := by ring
        _ = (N : ℝ) ^ (k * d + s * d) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k * k * d) *
            (mahler Q) ^ (2 * N * k + 2 * N * (10 * L * s)) := by rw [← pow_add, ← pow_add]
        _ = _ := by rw [hN_add, hM_add]
    rwa [heq_rhs] at hmain
  exact hblock_ge1.trans hupper

lemma cantor_straus_algebra (d L k s : ℕ) (M : ℝ)
    (hd_pos : 0 < d) (hM : 1 < M)
    (hld_ge : 10000 ≤ Real.log (d : ℝ))
    (hL_ge_1e6 : 1000000 ≤ L) (hk_ge_1000 : 1000 ≤ k)
    (hL_ub : (L : ℝ) ≤ 200 * (Real.log (d : ℝ)) ^ 2 / Real.log (Real.log (d : ℝ)))
    (hk_ub : (k : ℝ) ≤ 10 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
    (hk_lb : 9 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ (k : ℝ))
    (hs_ub : (s : ℝ) ≤ 200 * (Real.log (d : ℝ)) ^ 2 / (Real.log (Real.log (d : ℝ))) ^ 2)
    (hs_lb : 30 * (Real.log (d : ℝ)) ^ 2 / (Real.log (Real.log (d : ℝ))) ^ 2 ≤ (s : ℝ))
    (hlogL_ge : Real.log (Real.log (d : ℝ)) ≤ Real.log (L : ℝ))
    (hk_le_s : (k : ℝ) ≤ (s : ℝ))
    (hlld_pos : 0 < Real.log (Real.log (d : ℝ)))
    (hlld_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) / 100)
    (hineq : (L : ℝ) ^ (2 * k * s * d) ≤
      ((d * (k + s) : ℕ) : ℝ) ^ (d * (k + s)) *
      (Real.exp 1 * ((d * (k + s) : ℕ) : ℝ) / (k : ℝ)) ^ (2 * k * k * d) *
      M ^ (2 * (d * (k + s)) * (k + 10 * L * s))) :
    (1 / 4000000 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤ Real.log M := by
  set ld := Real.log (d : ℝ)
  set lld := Real.log ld
  set N := d * (k + s)
  set logN := Real.log (N : ℝ)
  have hd_R_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hld_pos : 0 < ld := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos_nat : 0 < N := by dsimp only [N]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hlog_ineq : (2 * (k : ℝ) * (s : ℝ) * (d : ℝ)) * Real.log (L : ℝ) ≤
      (N : ℝ) * logN +
      (2 * (k : ℝ) * (k : ℝ) * (d : ℝ)) * (1 + logN) +
      (2 * (N : ℝ) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ))) * Real.log M := by
    have hlog := Real.log_le_log (by positivity) hineq
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hlog_eNk : Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) ≤ 1 + logN := by
      rw [Real.log_div (by positivity) hk_pos.ne', Real.log_mul (Real.exp_pos 1).ne' hN_pos.ne',
        Real.log_exp]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [Real.log_nonneg hk1]
    have h2kkd : (0 : ℝ) ≤ ((2 * k * k * d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul_le := mul_le_mul_of_nonneg_left hlog_eNk h2kkd
    push_cast at hlog hmul_le ⊢
    linarith
  have hN_eq_R : (N : ℝ) = (d : ℝ) * ((k : ℝ) + (s : ℝ)) := by dsimp only [N]; push_cast; ring
  have hdiv_d : 2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ) ≤
      ((k : ℝ) + (s : ℝ)) * logN +
      2 * (k : ℝ) ^ 2 * (1 + logN) +
      2 * ((k : ℝ) + (s : ℝ)) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ)) * Real.log M := by
    have h1 : (d : ℝ) * (2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ)) ≤
        (d : ℝ) * (((k : ℝ) + (s : ℝ)) * logN +
          2 * (k : ℝ) ^ 2 * (1 + logN) +
          2 * ((k : ℝ) + (s : ℝ)) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ)) * Real.log M) := by
      have hL_eq : (d : ℝ) * (2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ)) =
          (2 * (k : ℝ) * (s : ℝ) * (d : ℝ)) * Real.log (L : ℝ) := by ring
      have hR_eq : (N : ℝ) * logN +
          (2 * (k : ℝ) * (k : ℝ) * (d : ℝ)) * (1 + logN) +
          (2 * (N : ℝ) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ))) * Real.log M =
          (d : ℝ) * (((k : ℝ) + (s : ℝ)) * logN +
            2 * (k : ℝ) ^ 2 * (1 + logN) +
            2 * ((k : ℝ) + (s : ℝ)) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ)) * Real.log M) := by
        rw [hN_eq_R]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hd_R_pos
  have hlogN_le : logN ≤ 1.05 * ld := by
    dsimp only [logN]
    rw [hN_eq_R, Real.log_mul hd_R_pos.ne' (by positivity)]
    have h1 : (s : ℝ) ≤ 200 * ld ^ 2 := by
      have hge1 : 1 ≤ lld ^ 2 := by
        have : 1 < lld := by
          have he1 : Real.exp 1 < ld := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hld_ge
          have h := Real.log_lt_log (Real.exp_pos 1) he1
          rwa [Real.log_exp] at h
        nlinarith
      exact hs_ub.trans (div_le_self (by positivity) hge1)
    have hks_le : (k : ℝ) + (s : ℝ) ≤ ld ^ (3 : ℕ) := by nlinarith
    have hlog_ks : Real.log ((k : ℝ) + (s : ℝ)) ≤ 0.05 * ld := by
      have h2 := Real.log_le_log (by positivity) hks_le
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    linarith
  have h1_logN_le : 1 + logN ≤ 1.1 * ld := by linarith
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (by exact_mod_cast hN_pos_nat)
  set A := ld ^ 3 / lld ^ 2
  have hlhs_ge_s : 18 * ((s : ℝ) * ld) ≤ 2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ) := by
    have h1 : 9 * ld ≤ (k : ℝ) * Real.log (L : ℝ) := by
      have h2 : (9 * ld / lld) * lld ≤ (k : ℝ) * Real.log (L : ℝ) :=
        mul_le_mul hk_lb hlogL_ge hlld_pos.le (by positivity)
      have h3 : (9 * ld / lld) * lld = 9 * ld := by field_simp [hlld_pos.ne']
      linarith
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
  have hlhs_ge_ld : 540 * A ≤ 2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs_lb (show (0 : ℝ) ≤ 18 * ld by positivity)
    have h2 : 18 * ld * (30 * ld ^ 2 / lld ^ 2) = 540 * A := by dsimp only [A]; ring
    have h3 : 18 * ld * (s : ℝ) = 18 * ((s : ℝ) * ld) := by ring
    linarith
  have hterm1_le : ((k : ℝ) + (s : ℝ)) * logN ≤ (1 / 4 : ℝ) * (2 * (k : ℝ) * (s : ℝ) * Real.log (L : ℝ)) := by
    have h1 : ((k : ℝ) + (s : ℝ)) * logN ≤ (2 * (s : ℝ)) * (1.05 * ld) :=
      mul_le_mul (by linarith) hlogN_le hlogN_nn (by positivity)
    have h2 : 2 * (s : ℝ) * (1.05 * ld) = 2.1 * ((s : ℝ) * ld) := by ring
    have h3 : 0 ≤ (s : ℝ) * ld := by positivity
    linarith
  have hterm2_le : 2 * (k : ℝ) ^ 2 * (1 + logN) ≤ 220 * A := by
    have hk2 : (k : ℝ) ^ 2 ≤ (10 * ld / lld) ^ 2 := pow_le_pow_left₀ (by positivity) hk_ub 2
    have h1 : 2 * (k : ℝ) ^ 2 * (1 + logN) ≤ 2 * (10 * ld / lld) ^ 2 * (1.1 * ld) :=
      mul_le_mul (by linarith) h1_logN_le (by linarith) (by positivity)
    have h2 : 2 * (10 * ld / lld) ^ 2 * (1.1 * ld) = 220 * A := by dsimp only [A]; ring
    linarith
  have hnet_lb : 185 * A ≤
      2 * ((k : ℝ) + (s : ℝ)) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ)) * Real.log M := by
    linarith
  set B := ld ^ 4 / lld ^ 3
  set C := ld ^ 6 / lld ^ 5
  have hcoeff_ub : 2 * ((k : ℝ) + (s : ℝ)) * ((k : ℝ) + 10 * (L : ℝ) * (s : ℝ)) ≤ 640000000 * C := by
    have hks : (k : ℝ) + (s : ℝ) ≤ 400 * (ld ^ 2 / lld ^ 2) := by
      have h1 : 200 * ld ^ 2 / lld ^ 2 = 200 * (ld ^ 2 / lld ^ 2) := by ring
      linarith
    have h10Ls : 10 * (L : ℝ) * (s : ℝ) ≤ 400000 * B := by
      have h1 := mul_le_mul hL_ub hs_ub (by positivity) (by positivity)
      have h2 : (200 * ld ^ 2 / lld) * (200 * ld ^ 2 / lld ^ 2) = 40000 * B := by dsimp only [B]; ring
      linarith
    have hk_le_10Ls : (k : ℝ) ≤ 10 * (L : ℝ) * (s : ℝ) := by
      have hL1 : (1 : ℝ) ≤ 10 * (L : ℝ) := by
        have : (1000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_1e6
        linarith
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
      nlinarith only [hk_le_s, hL1, hs_nn]
    have h2nd : (k : ℝ) + 10 * (L : ℝ) * (s : ℝ) ≤ 800000 * B := by linarith
    have hmul := mul_le_mul hks h2nd (by positivity) (by positivity)
    have hsimp : 2 * (400 * (ld ^ 2 / lld ^ 2) * (800000 * B)) = 640000000 * C := by
      dsimp only [B, C]; ring
    linarith
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have hfinal_mul : 185 * A ≤ (640000000 * C) * Real.log M :=
    hnet_lb.trans (mul_le_mul_of_nonneg_right hcoeff_ub hlogM_nonneg)
  have hden_pos : 0 < 640000000 * C := by dsimp only [C]; positivity
  have hdiv := (div_le_iff₀ hden_pos).mpr (by linarith : 185 * A ≤ Real.log M * (640000000 * C))
  have hfrac : (185 * A) / (640000000 * C) = (185 / 640000000 : ℝ) * (lld / ld) ^ 3 := by
    dsimp only [A, C]; field_simp [hld_pos.ne', hlld_pos.ne']
  rw [hfrac] at hdiv
  have hconst : (1 / 4000000 : ℝ) ≤ 185 / 640000000 := by norm_num
  exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans hdiv

lemma cantor_straus_large_deg (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (hld_ge : 10000 ≤ Real.log (Q.natDegree : ℝ))
    (hnodup_all : ∀ p ∈ (Finset.Ioc
        (Nat.floor (200 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ))))
        (10 * Nat.floor (200 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ))))).filter Nat.Prime,
      ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup) :
    (1 / 4000000 : ℝ) * (Real.log (Real.log (Q.natDegree : ℝ)) / Real.log (Q.natDegree : ℝ)) ^ 3 ≤
      Real.log (mahler Q) := by
  set d := Q.natDegree
  set ld := Real.log (d : ℝ)
  set lld := Real.log ld
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have : ld = 0 := by simp [ld, hd0]
    linarith
  have hld_pos : 0 < ld := by linarith
  have hlld_gt8 : 8 < lld := by
    have he8 : Real.exp 8 < ld := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hpow : (Real.exp 1) ^ (8 : ℕ) < (3 : ℝ) ^ (8 : ℕ) := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      norm_num at hpow
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 8) he8
    rwa [Real.log_exp] at hlog
  have hlld_pos : 0 < lld := by linarith
  have hlld_le : lld ≤ ld / 100 := by
    have h1 : Real.log (ld / 1000) ≤ ld / 1000 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h2 : Real.log 1000 ≤ 10 := by
      have hlt : (1000 : ℝ) ≤ Real.exp 10 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have hlog := Real.log_le_log (by norm_num) hlt
      rwa [Real.log_exp] at hlog
    have hsplit : lld = Real.log (ld / 1000) + Real.log 1000 := by
      dsimp only [lld]
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    linarith
  set L := Nat.floor (200 * ld ^ 2 / lld)
  set k := Nat.floor (10 * ld / lld)
  have hL_real_ge : 200 * ld ^ 2 / lld ≥ 20000 * ld := by
    rw [ge_iff_le, le_div_iff₀ hlld_pos]; nlinarith
  have hL_ge_1e6 : 1000000 ≤ L := Nat.le_floor (by push_cast; linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ub : (L : ℝ) ≤ 200 * ld ^ 2 / lld := Nat.floor_le (by positivity)
  have hL_lb : 100 * ld ^ 2 / lld ≤ (L : ℝ) := by
    have hlt : 200 * ld ^ 2 / lld < (L : ℝ) + 1 := Nat.lt_floor_add_one (200 * ld ^ 2 / lld)
    have h1 : (1 : ℝ) ≤ 100 * ld ^ 2 / lld := by rw [le_div_iff₀ hlld_pos]; nlinarith
    have h2 : 200 * ld ^ 2 / lld = 2 * (100 * ld ^ 2 / lld) := by ring
    linarith
  have hk_lb_real : 10 * ld / lld ≥ 1000 := by rw [ge_iff_le, le_div_iff₀ hlld_pos]; nlinarith
  have hk_ge_1000 : 1000 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk_ub : (k : ℝ) ≤ 10 * ld / lld := Nat.floor_le (by positivity)
  have hk_lb : 9 * ld / lld ≤ (k : ℝ) := by
    have hlt : 10 * ld / lld < (k : ℝ) + 1 := Nat.lt_floor_add_one (10 * ld / lld)
    have h1 : (1 : ℝ) ≤ ld / lld := by rw [le_div_iff₀ hlld_pos]; nlinarith
    have h2 : 10 * ld / lld = 9 * ld / lld + ld / lld := by ring
    linarith
  have hlogL_ge : lld ≤ Real.log (L : ℝ) := by
    refine Real.log_le_log hld_pos ?_
    have : ld ≤ 100 * ld ^ 2 / lld := by rw [le_div_iff₀ hlld_pos]; nlinarith
    linarith
  have hlog10L_pos : 0 < Real.log (10 * (L : ℝ)) := by
    refine Real.log_pos ?_
    have : (1000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_1e6
    linarith
  have hlog10L_le : Real.log (10 * (L : ℝ)) ≤ 3 * lld := by
    have h1 : 10 * (L : ℝ) ≤ ld ^ (3 : ℕ) := by
      have h4 : 200 * ld ^ 2 / lld ≤ 200 * ld ^ 2 := div_le_self (by positivity) (by linarith)
      have h5 : 2000 * ld ^ 2 ≤ ld ^ 3 := by nlinarith
      linarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have hlog10L_ge : lld ≤ Real.log (10 * (L : ℝ)) :=
    hlogL_ge.trans (Real.log_le_log hL_pos (by linarith))
  set s := Nat.floor ((L : ℝ) / Real.log (10 * (L : ℝ)))
  have hs_le_card : s ≤ ((Finset.Ioc L (10 * L)).filter Nat.Prime).card := by
    have hcheb := exists_many_primes_in_Ioc L hL_ge_1e6
    have hfl : (s : ℝ) ≤ (L : ℝ) / Real.log (10 * (L : ℝ)) := Nat.floor_le (by positivity)
    exact_mod_cast hfl.trans hcheb
  have hs_ub : (s : ℝ) ≤ 200 * ld ^ 2 / lld ^ 2 := by
    have hfl : (s : ℝ) ≤ (L : ℝ) / Real.log (10 * (L : ℝ)) := Nat.floor_le (by positivity)
    calc (s : ℝ) ≤ (L : ℝ) / Real.log (10 * (L : ℝ)) := hfl
      _ ≤ (200 * ld ^ 2 / lld) / lld := div_le_div₀ (by positivity) hL_ub hlld_pos hlog10L_ge
      _ = 200 * ld ^ 2 / lld ^ 2 := by ring
  have hs_lb : 30 * ld ^ 2 / lld ^ 2 ≤ (s : ℝ) := by
    have hlt : (L : ℝ) / Real.log (10 * (L : ℝ)) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : (100 * ld ^ 2 / lld) / (3 * lld) ≤ (L : ℝ) / Real.log (10 * (L : ℝ)) :=
      div_le_div₀ (by positivity) hL_lb hlog10L_pos hlog10L_le
    have hsimp : (100 * ld ^ 2 / lld) / (3 * lld) = (100 / 3 : ℝ) * (ld ^ 2 / lld ^ 2) := by ring
    have hratio : (10000 : ℝ) ≤ ld ^ 2 / lld ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h30 : 30 * ld ^ 2 / lld ^ 2 = 30 * (ld ^ 2 / lld ^ 2) := by ring
    linarith
  have hk_le_s : (k : ℝ) ≤ (s : ℝ) := by
    have h1 : 10 * ld / lld ≤ 30 * ld ^ 2 / lld ^ 2 := by
      rw [div_le_div_iff₀ hlld_pos (by positivity)]
      have hpos := mul_pos hld_pos hlld_pos
      nlinarith [hlld_le]
    linarith
  set Pset := (Finset.Ioc L (10 * L)).filter Nat.Prime
  obtain ⟨Psub, hPsub_sub, hPsub_card⟩ := Finset.exists_subset_card_eq hs_le_card
  let eP : Fin s ≃ Psub := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPsub_card])).symm
  let primes : Fin s → ℕ := fun t => (eP t).1
  have hprimes_inj : Function.Injective primes := fun t₁ t₂ h => eP.injective (Subtype.ext h)
  have hprimes_mem : ∀ t : Fin s, primes t ∈ Pset := fun t => hPsub_sub (eP t).2
  have hmat := cantor_straus_matrix_ineq Q hQmon hQirr hM L k s hd_pos (by omega) primes hprimes_inj
    (fun t => (Finset.mem_filter.mp (hprimes_mem t)).2)
    (fun t => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hprimes_mem t)).1).1)
    (fun t => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hprimes_mem t)).1).2)
    (fun t => hnodup_all (primes t) (hprimes_mem t))
  exact cantor_straus_algebra d L k s (mahler Q) hd_pos hM hld_ge hL_ge_1e6 hk_ge_1000
    hL_ub hk_ub hk_lb hs_ub hs_lb hlogL_ge hk_le_s hlld_pos hlld_le hmat

/-! #### Northcott Finiteness and `dobFun` Monotonicity -/

lemma multiset_prod_X_sub_C_coeff_bound (m : Multiset ℂ) (hm : ∀ z ∈ m, ‖z‖ ≤ 2) :
    ∀ k : ℕ, ‖((m.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod).coeff k‖ ≤ 3 ^ m.card := by
  induction m using Multiset.induction_on with
  | empty =>
    intro k
    by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk]
  | cons a m ih =>
    intro k
    have ha : ‖a‖ ≤ 2 := hm a (Multiset.mem_cons_self a m)
    have ihm : ∀ j : ℕ, ‖((m.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod).coeff j‖ ≤ 3 ^ m.card :=
      ih fun z hz => hm z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    set Q := (m.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc ‖a‖ * ‖Q.coeff 0‖ ≤ 2 * 3 ^ m.card := mul_le_mul ha (ihm 0) (norm_nonneg _) (by norm_num)
        _ ≤ 3 * 3 ^ m.card := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m.card]
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      calc ‖Q.coeff k - a * Q.coeff (k + 1)‖
          ≤ ‖Q.coeff k‖ + ‖a * Q.coeff (k + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff k‖ + ‖a‖ * ‖Q.coeff (k + 1)‖ := by rw [norm_mul]
        _ ≤ 3 ^ m.card + 2 * 3 ^ m.card := add_le_add (ihm k) (mul_le_mul ha (ihm (k + 1)) (norm_nonneg _) (by norm_num))
        _ = 3 * 3 ^ m.card := by ring

lemma northcott_uniform_gap (D₀ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ P : Polynomial ℤ, P.natDegree ≤ D₀ → 1 < mahler P → 1 + δ ≤ mahler P := by
  set B : ℤ := 3 ^ D₀
  let coeffBox : Finset (Fin (D₀ + 1) → ℤ) := Fintype.piFinset (fun _ : Fin (D₀ + 1) => Finset.Icc (-B) B)
  let polyBox : Finset (Polynomial ℤ) :=
    coeffBox.image (fun f => ∑ k : Fin (D₀ + 1), Polynomial.C (f k) * Polynomial.X ^ k.1)
  have hmem_box : ∀ P : Polynomial ℤ, P.natDegree ≤ D₀ → 1 < mahler P → mahler P < 2 → P ∈ polyBox := by
    intro P hdeg hgt1 hlt2
    have hP0 : P ≠ 0 := by intro h0; rw [h0] at hgt1; simp [mahler] at hgt1; linarith
    have hlc_abs : |P.leadingCoeff| = 1 := by
      have hprod_ge1 : (1 : ℝ) ≤ ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod := by
        have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h; rw [Multiset.prod_cons]
            have ha := h a (Multiset.mem_cons_self a s)
            have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
            nlinarith
        exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
      have hlc_lt2 : ‖(P.leadingCoeff : ℂ)‖ < 2 := by
        unfold mahler at hlt2
        nlinarith [norm_nonneg (P.leadingCoeff : ℂ)]
      rw [Complex.norm_intCast] at hlc_lt2
      have hlt2Z : |P.leadingCoeff| < 2 := by exact_mod_cast hlc_lt2
      have hge1Z : 1 ≤ |P.leadingCoeff| := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP0)
      omega
    have hroots_le2 : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 2 := by
      intro z hz
      have hlc1 : ‖(P.leadingCoeff : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hlc_abs
      have hM_eq : mahler P = ((P.map (Int.castRingHom ℂ)).roots.map (fun w : ℂ => max (1 : ℝ) ‖w‖)).prod := by
        unfold mahler; rw [hlc1, one_mul]
      have hsplit : (P.map (Int.castRingHom ℂ)).roots = z ::ₘ (P.map (Int.castRingHom ℂ)).roots.erase z :=
        (Multiset.cons_erase hz).symm
      rw [hsplit, Multiset.map_cons, Multiset.prod_cons] at hM_eq
      have hrest : (1 : ℝ) ≤ (((P.map (Int.castRingHom ℂ)).roots.erase z).map (fun w : ℂ => max (1 : ℝ) ‖w‖)).prod := by
        have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h; rw [Multiset.prod_cons]
            have ha := h a (Multiset.mem_cons_self a s)
            have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
            nlinarith
        exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; exact le_max_left 1 ‖w‖
      have hmax_lt2 : max (1 : ℝ) ‖z‖ < 2 := by nlinarith [le_max_left (1 : ℝ) ‖z‖]
      exact (le_max_right 1 ‖z‖).trans hmax_lt2.le
    have hcoeff_le : ∀ k : ℕ, |P.coeff k| ≤ B := by
      intro k
      have hsplit := IsAlgClosed.splits (P.map (Int.castRingHom ℂ))
      have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
      have hlc_C : ‖(P.map (Int.castRingHom ℂ)).leadingCoeff‖ = 1 := by
        rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
        change ‖(P.leadingCoeff : ℂ)‖ = 1
        rw [Complex.norm_intCast]
        exact_mod_cast hlc_abs
      have hnorm : ‖(P.coeff k : ℂ)‖ ≤ (3 : ℝ) ^ D₀ := by
        have h1 : (P.coeff k : ℂ) = (P.map (Int.castRingHom ℂ)).coeff k := by simp
        rw [h1, ← hfac, Polynomial.coeff_C_mul, norm_mul, hlc_C, one_mul]
        have hbd := multiset_prod_X_sub_C_coeff_bound (P.map (Int.castRingHom ℂ)).roots hroots_le2 k
        have hcard_le : (P.map (Int.castRingHom ℂ)).roots.card ≤ D₀ := by
          rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit]
          exact Polynomial.natDegree_map_le.trans hdeg
        exact hbd.trans (pow_le_pow_right₀ (by norm_num) hcard_le)
      rw [Complex.norm_intCast] at hnorm
      exact_mod_cast hnorm
    refine Finset.mem_image.mpr ⟨fun k : Fin (D₀ + 1) => P.coeff k.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro k
      rw [Finset.mem_Icc]
      exact abs_le.mp (hcoeff_le k.1)
    · ext n
      change (Polynomial.lcoeff ℤ n) _ = P.coeff n
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hn : n < D₀ + 1
      · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (D₀ + 1))]
        · simp
        · intro k _ hkn
          simp [show n ≠ k.1 from fun h => hkn (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [show n ≠ k.1 from by omega]
  classical
  let T : Finset (Polynomial ℤ) := polyBox.filter (fun P => 1 < mahler P)
  by_cases hT : T.Nonempty
  · obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := Finset.exists_min_image T mahler hT
    have hP₀_gt1 : 1 < mahler P₀ := (Finset.mem_filter.mp hP₀_mem).2
    refine ⟨min 1 (mahler P₀ - 1), lt_min zero_lt_one (by linarith), ?_⟩
    intro P hdeg hgt1
    by_cases hlt2 : mahler P < 2
    · have hmem : P ∈ T := Finset.mem_filter.mpr ⟨hmem_box P hdeg hgt1 hlt2, hgt1⟩
      have hle := hP₀_min P hmem
      have : min 1 (mahler P₀ - 1) ≤ mahler P₀ - 1 := min_le_right _ _
      linarith
    · have : min 1 (mahler P₀ - 1) ≤ 1 := min_le_left _ _
      linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro P hdeg hgt1
    by_contra hlt2
    have hmem : P ∈ T := Finset.mem_filter.mpr ⟨hmem_box P hdeg hgt1 (by linarith), hgt1⟩
    exact hT ⟨P, hmem⟩

noncomputable def dobFun (x : ℝ) : ℝ :=
  Real.log (Real.log x) / Real.log x

lemma dobFun_le_one (x : ℝ) (hx : 3 ≤ x) : dobFun x ≤ 1 := by
  unfold dobFun
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [div_le_one hlogx_pos]
  exact (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)

lemma dobFun_nonneg (x : ℝ) (hx : 3 ≤ x) : 0 ≤ dobFun x := by
  unfold dobFun
  have he1 : Real.exp 1 ≤ x := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans hx
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  exact div_nonneg (Real.log_nonneg hlogx_ge1) (by linarith)

lemma dobFun_anti (x y : ℝ) (hx : 16 ≤ x) (hxy : x ≤ y) : dobFun y ≤ dobFun x := by
  unfold dobFun
  set u := Real.log x
  set v := Real.log y
  have hu_gt_e : Real.exp 1 < u := by
    have h16 : Real.log 16 ≤ u := Real.log_le_log (by norm_num) hx
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; rfl
    have he1 := Real.exp_one_lt_d9
    have hlog2 := Real.log_two_gt_d9
    linarith
  have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu_gt_e
  have huv : u ≤ v := Real.log_le_log (by linarith) hxy
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hlogu_gt1 : 1 < Real.log u := by
    have := Real.log_lt_log (Real.exp_pos 1) hu_gt_e
    rwa [Real.log_exp] at this
  rw [div_le_div_iff₀ hv_pos hu_pos]
  have hvu_pos : 0 < v / u := div_pos hv_pos hu_pos
  have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos hvu_pos
  have h2 : 0 ≤ v / u - 1 := by
    have : 1 ≤ v / u := (one_le_div hu_pos).mpr huv
    linarith
  have h3 : Real.log (v / u) ≤ (v / u - 1) * Real.log u := by nlinarith
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 hu_pos.le
  have h5 : (v / u - 1) * Real.log u * u = (v - u) * Real.log u := by field_simp [hu_pos.ne']
  linarith

lemma extract_monic_irred_factor (P : Polynomial ℤ) (hPmon : P.Monic) (hM : 1 < mahler P) :
    ∃ Q : Polynomial ℤ, Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ P.natDegree ∧
      1 < mahler Q ∧ mahler Q ≤ mahler P := by
  have hhas_big : ∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ := by
    by_contra hno
    push Not at hno
    have hM1 : mahler P = 1 := by
      unfold mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul]
      have hgen : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ ≤ 1) →
          (s.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod = 1 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h
          rw [Multiset.map_cons, Multiset.prod_cons, max_eq_left (h a (Multiset.mem_cons_self a s)),
            one_mul, ih fun z hz => h z (Multiset.mem_cons_of_mem hz)]
      exact hgen _ hno
    linarith
  obtain ⟨z, hz, hz_gt1⟩ := hhas_big
  have hz0 : (P.map (Int.castRingHom ℂ)).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
  have hz_int : IsIntegral ℤ z :=
    ⟨P, hPmon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz0⟩
  set Q := minpoly ℤ z
  have hQmon : Q.Monic := minpoly.monic hz_int
  have hQirr : Irreducible Q := minpoly.irreducible hz_int
  have hQ_dvd : Q ∣ P :=
    minpoly.isIntegrallyClosed_dvd hz_int (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz0)
  have hQ_deg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd hPmon.ne_zero
  have hz_Qroot : z ∈ (Q.map (Int.castRingHom ℂ)).roots := by
    rw [Polynomial.mem_roots (hQmon.map _).ne_zero, Polynomial.IsRoot.def]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using minpoly.aeval ℤ z
  have hMQ_gt1 : 1 < mahler Q := by
    unfold mahler
    rw [hQmon.leadingCoeff, Int.cast_one, norm_one, one_mul]
    have hsplit : (Q.map (Int.castRingHom ℂ)).roots = z ::ₘ (Q.map (Int.castRingHom ℂ)).roots.erase z :=
      (Multiset.cons_erase hz_Qroot).symm
    rw [hsplit, Multiset.map_cons, Multiset.prod_cons, max_eq_right hz_gt1.le]
    have hrest : (1 : ℝ) ≤ (((Q.map (Int.castRingHom ℂ)).roots.erase z).map (fun w : ℂ => max (1 : ℝ) ‖w‖)).prod := by
      have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h; rw [Multiset.prod_cons]
          have ha := h a (Multiset.mem_cons_self a s)
          have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
          nlinarith
      exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; exact le_max_left 1 ‖w‖
    nlinarith
  have hMQ_le : mahler Q ≤ mahler P := by
    rcases hQ_dvd with ⟨U, hU⟩
    have hU0 : U ≠ 0 := fun h0 => hPmon.ne_zero (by rw [hU, h0, mul_zero])
    rw [hU, mahler_mul Q U hQmon.ne_zero hU0]
    have hMU := mahler_ge_one U hU0
    nlinarith [mahler_pos Q hQmon.ne_zero]
  exact ⟨Q, hQmon, hQirr, hQ_deg, hMQ_gt1, hMQ_le⟩

lemma dobrowolski_mahler :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → 1 < mahler P →
        1 + c * (Real.log (Real.log (P.natDegree : ℝ)) / Real.log (P.natDegree : ℝ)) ^ 3 ≤ mahler P := by
  set D₀ : ℕ := Nat.ceil (Real.exp 10000)
  obtain ⟨δ₀, hδ₀_pos, hnorthcott⟩ := northcott_uniform_gap D₀
  set c : ℝ := min (min δ₀ (1 / 4000000 : ℝ)) 1
  have hc_pos : 0 < c := lt_min (lt_min hδ₀_pos (by norm_num)) zero_lt_one
  have hc_le_δ : c ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_asymp : c ≤ 1 / 4000000 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_1 : c ≤ 1 := min_le_right _ _
  have hD₀_ge16 : 16 ≤ D₀ := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (10000 : ℕ) ≤ Real.exp 10000 := by
      calc (2 : ℝ) ^ (10000 : ℕ) ≤ (Real.exp 1) ^ (10000 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 _
        _ = Real.exp 10000 := by rw [← Real.exp_nat_mul]; norm_num
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (10000 : ℕ) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (10000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hR : (16 : ℝ) ≤ (D₀ : ℝ) := (h16.trans hpow).trans (Nat.le_ceil (Real.exp 10000))
    exact_mod_cast hR
  have hirred : ∀ (d : ℕ) (Q : Polynomial ℤ), Q.natDegree = d → Q.Monic → Irreducible Q →
      1 < mahler Q →
      (d ≤ D₀ → 1 + δ₀ ≤ mahler Q) ∧
      (D₀ < d → 1 + c * (dobFun (d : ℝ)) ^ 3 ≤ mahler Q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hQdeg hQmon hQirr hMQ
      refine ⟨fun hle => hnorthcott Q (hQdeg.le.trans hle) hMQ, fun hgt => ?_⟩
      have hld_ge : 10000 ≤ Real.log (Q.natDegree : ℝ) := by
        rw [hQdeg]
        have h1 : Real.exp 10000 ≤ (d : ℝ) := by
          have h2 : (D₀ : ℝ) < (d : ℝ) := by exact_mod_cast hgt
          exact (Nat.le_ceil (Real.exp 10000)).trans h2.le
        have hlog := Real.log_le_log (Real.exp_pos 10000) h1
        rwa [Real.log_exp] at hlog
      set L := Nat.floor (200 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ)))
      by_cases hnodup : ∀ p ∈ (Finset.Ioc L (10 * L)).filter Nat.Prime,
          ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup
      · have hcs := cantor_straus_large_deg Q hQmon hQirr hMQ hld_ge hnodup
        rw [hQdeg] at hcs
        have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        have hdob_nn : 0 ≤ dobFun (d : ℝ) := dobFun_nonneg (d : ℝ) hd_ge3
        have hlog_ge : c * (dobFun (d : ℝ)) ^ 3 ≤ Real.log (mahler Q) := by
          calc c * (dobFun (d : ℝ)) ^ 3 ≤ (1 / 4000000 : ℝ) * (dobFun (d : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_right hc_le_asymp (pow_nonneg hdob_nn 3)
            _ ≤ Real.log (mahler Q) := hcs
        calc 1 + c * (dobFun (d : ℝ)) ^ 3
            ≤ 1 + Real.log (mahler Q) := by linarith
          _ ≤ Real.exp (Real.log (mahler Q)) := by linarith [Real.add_one_le_exp (Real.log (mahler Q))]
          _ = mahler Q := Real.exp_log (mahler_pos Q hQmon.ne_zero)
      · push Not at hnodup
        rcases hnodup with ⟨p, hp_mem, hp_not_nodup⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
        obtain ⟨S, hSmon, hSdeg_lt, hMS_gt1, hMS_le⟩ :=
          capelli_degree_drop Q hQmon hQirr hMQ p hp_prime hp_not_nodup
        obtain ⟨S₀, hS₀mon, hS₀irr, hS₀deg_le, hMS₀_gt1, hMS₀_le⟩ :=
          extract_monic_irred_factor S hSmon hMS_gt1
        have hS₀deg_lt : S₀.natDegree < d := by omega
        have hih := ih S₀.natDegree hS₀deg_lt S₀ rfl hS₀mon hS₀irr hMS₀_gt1
        by_cases hsmall : S₀.natDegree ≤ D₀
        · have h1 : 1 + δ₀ ≤ mahler S₀ := hih.1 hsmall
          have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
          have hdob_le1 : dobFun (d : ℝ) ≤ 1 := dobFun_le_one (d : ℝ) hd_ge3
          have hdob_nn : 0 ≤ dobFun (d : ℝ) := dobFun_nonneg (d : ℝ) hd_ge3
          have hcube : (dobFun (d : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ hdob_nn hdob_le1
          nlinarith
        · have hbig : D₀ < S₀.natDegree := not_le.mp hsmall
          have h1 : 1 + c * (dobFun (S₀.natDegree : ℝ)) ^ 3 ≤ mahler S₀ := hih.2 hbig
          have h16 : (16 : ℝ) ≤ (S₀.natDegree : ℝ) := by exact_mod_cast (show 16 ≤ S₀.natDegree by omega)
          have hle_d : (S₀.natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS₀deg_lt.le
          have hanti : dobFun (d : ℝ) ≤ dobFun (S₀.natDegree : ℝ) := dobFun_anti _ _ h16 hle_d
          have hdob_nn : 0 ≤ dobFun (d : ℝ) := dobFun_nonneg (d : ℝ) (by linarith)
          have hcube : (dobFun (d : ℝ)) ^ 3 ≤ (dobFun (S₀.natDegree : ℝ)) ^ 3 :=
            pow_le_pow_left₀ hdob_nn hanti 3
          nlinarith
  refine ⟨c, hc_pos, ?_⟩
  intro P hPdeg hMP
  have hP_ge3 : (3 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hPdeg
  have hdob_le1 : dobFun (P.natDegree : ℝ) ≤ 1 := dobFun_le_one _ hP_ge3
  have hdob_nn : 0 ≤ dobFun (P.natDegree : ℝ) := dobFun_nonneg _ hP_ge3
  have hcube_le1 : (dobFun (P.natDegree : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ hdob_nn hdob_le1
  change 1 + c * (dobFun (P.natDegree : ℝ)) ^ 3 ≤ mahler P
  by_cases hM2 : 2 ≤ mahler P
  · nlinarith
  · push Not at hM2
    have hP0 : P ≠ 0 := by intro h0; rw [h0] at hMP; simp [mahler] at hMP; linarith
    have hlc_abs : |P.leadingCoeff| = 1 := by
      have hprod_ge1 : (1 : ℝ) ≤ ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod := by
        have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h; rw [Multiset.prod_cons]
            have ha := h a (Multiset.mem_cons_self a s)
            have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
            nlinarith
        exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
      have hlc_lt2 : ‖(P.leadingCoeff : ℂ)‖ < 2 := by
        unfold mahler at hM2
        nlinarith [norm_nonneg (P.leadingCoeff : ℂ)]
      rw [Complex.norm_intCast] at hlc_lt2
      have hlt2Z : |P.leadingCoeff| < 2 := by exact_mod_cast hlc_lt2
      have hge1Z : 1 ≤ |P.leadingCoeff| := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP0)
      omega
    let P₁ : Polynomial ℤ := if P.leadingCoeff = 1 then P else -P
    have hP₁_mon : P₁.Monic := by
      rcases eq_or_eq_neg_of_abs_eq hlc_abs with h1 | hm1
      · simp [P₁, h1, Polynomial.Monic]
      · have hne1 : P.leadingCoeff ≠ 1 := by omega
        dsimp only [P₁]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne1), Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1, neg_neg]
    have hP₁_deg : P₁.natDegree = P.natDegree := by
      dsimp only [P₁]; split_ifs <;> simp
    have hP₁_mahler : mahler P₁ = mahler P := by
      dsimp only [P₁]
      split_ifs
      · rfl
      · unfold mahler
        rw [Polynomial.leadingCoeff_neg, Int.cast_neg, norm_neg, Polynomial.map_neg, Polynomial.roots_neg]
    obtain ⟨Q, hQmon, hQirr, hQdeg_le, hMQ_gt1, hMQ_le⟩ :=
      extract_monic_irred_factor P₁ hP₁_mon (hP₁_mahler.symm ▸ hMP)
    rw [hP₁_deg] at hQdeg_le
    rw [hP₁_mahler] at hMQ_le
    have hres := hirred Q.natDegree Q rfl hQmon hQirr hMQ_gt1
    by_cases hsmall : Q.natDegree ≤ D₀
    · have h1 := hres.1 hsmall
      nlinarith
    · have hbig : D₀ < Q.natDegree := not_le.mp hsmall
      have h1 := hres.2 hbig
      have h16 : (16 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast (show 16 ≤ Q.natDegree by omega)
      have hle_P : (Q.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hQdeg_le
      have hanti : dobFun (P.natDegree : ℝ) ≤ dobFun (Q.natDegree : ℝ) := dobFun_anti _ _ h16 hle_P
      have hcube : (dobFun (P.natDegree : ℝ)) ^ 3 ≤ (dobFun (Q.natDegree : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hdob_nn hanti 3
      nlinarith


end LehmerDobrowolski
