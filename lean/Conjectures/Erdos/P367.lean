import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

open Filter Finset
open scoped Classical

namespace PowersABC

noncomputable def R (m : ℕ) := m.primeFactors.prod id

noncomputable def B (m : ℕ) := ∏ p ∈ m.primeFactors.filter (fun p => 2 ≤ m.factorization p), p ^ m.factorization p

noncomputable def P (l n : ℕ) := ∏ m ∈ Finset.Icc n (n + l), m

def StrongABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (R (a*b*c) : ℝ) ^ (1 + ε)

end PowersABC
namespace PowersABC

open Polynomial

private lemma shiftedProductDegree (A D : ℤ[X]) (d : ℕ) (hd : 0 < d)
    (ha : A.natDegree = d) (hb : D.natDegree = d) :
    (A * D.comp (X + C 1)).natDegree = d + d := by
  have hb' : (D.comp (X + C 1)).natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hb]
  have hA : A ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hD : D.comp (X + C 1) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [natDegree_mul hA hD, ha, hb']

private lemma shiftedDifferenceDegree (E D : ℤ[X]) (he : E ≠ 0) (hd : 0 < D.natDegree)
    (hne : E * D.comp (X + C 1) - D * E.comp (X + C 1) ≠ 0) :
    (E * D.comp (X + C 1) - D * E.comp (X + C 1)).natDegree < E.natDegree + D.natDegree := by
  have hD : D ≠ 0 := ne_zero_of_natDegree_gt hd
  have hDc : D.comp (X + C 1) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hD
  have hEc : E.comp (X + C 1) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr he
  have hl := mul_ne_zero he hDc
  have hr := mul_ne_zero hD hEc
  have hdeg : (E * D.comp (X + C 1)).natDegree = E.natDegree + D.natDegree := by
    rw [natDegree_mul he hDc, natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← hdeg]
  apply natDegree_lt_natDegree hne
  apply degree_sub_lt_left _ hl
  · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
        leadingCoeff_comp (by rw [natDegree_X_add_C]; decide), leadingCoeff_X_add_C,
        one_pow, one_pow, mul_one, mul_one, mul_comm]
  · rw [degree_eq_natDegree hl, degree_eq_natDegree hr, hdeg, natDegree_mul hD hEc,
        natDegree_comp, natDegree_X_add_C, mul_one, add_comm]

private def factorBounds (l d n a : ℕ) : Prop :=
  n ^ d ≤ a ∧ a ≤ (n + l) ^ d ∧
    ∀ p : ℕ, p.Prime → p ∣ a → ∃ m ∈ Icc n (n + l), p ∣ m

private lemma factorBounds_mul {l d n a b : ℕ}
    (ha : factorBounds l d n a) (hb : factorBounds l d (n + 1) b) :
    factorBounds (l + 1) (d + d) n (a * b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul ha.1 ((Nat.pow_le_pow_left (by omega : n ≤ n + 1) d).trans hb.1)
  · rw [pow_add]
    exact Nat.mul_le_mul (ha.2.1.trans (Nat.pow_le_pow_left (by omega) d))
      (hb.2.1.trans (Nat.pow_le_pow_left (by omega) d))
  · intro p hp hab
    rcases hp.dvd_mul.mp hab with h | h
    · obtain ⟨m, hm, hpm⟩ := ha.2.2 p hp h
      exact ⟨m, mem_Icc.mpr (by simp only [mem_Icc] at hm; omega), hpm⟩
    · obtain ⟨m, hm, hpm⟩ := hb.2.2 p hp h
      exact ⟨m, mem_Icc.mpr (by simp only [mem_Icc] at hm; omega), hpm⟩

private lemma polynomialPair (l : ℕ) (hl : 1 ≤ l) :
    ∃ (d : ℕ) (A D : ℤ[X]), l ≤ d ∧ A.natDegree = d ∧ D.natDegree = d ∧
      A.eval 0 ≠ 0 ∧ D.eval 0 = 0 ∧ (A - D).natDegree ≤ d - l ∧
      ∀ n : ℕ, ∃ a b : ℕ, A.eval (n : ℤ) = a ∧ D.eval (n : ℤ) = b ∧
        factorBounds l d n a ∧ factorBounds l d n b := by
  induction l, hl using Nat.le_induction with
  | base =>
    refine ⟨1, X + C 1, X, le_rfl, natDegree_X_add_C _, natDegree_X, by simp, by simp,
      by simp, ?_⟩
    intro n
    refine ⟨n + 1, n, by simp, by simp, ?_, ?_⟩
    · exact ⟨by simp, by simp, fun _ _ h => ⟨n + 1, by simp, h⟩⟩
    · exact ⟨by simp, by simp, fun _ _ h => ⟨n, by simp, h⟩⟩
  | succ l hl ih =>
    obtain ⟨d, A, D, hld, ha, hb, ha0, hb0, hedeg, hv⟩ := ih
    let A' := A * D.comp (X + C 1)
    let D' := D * A.comp (X + C 1)
    have ha0' : A'.eval 0 ≠ 0 := by
      obtain ⟨a, b, _, hb1, _, hbound⟩ := hv 1
      have hpos := hbound.1
      rw [one_pow] at hpos
      simp only [Nat.cast_one] at hb1
      simp only [A', eval_mul, eval_comp, eval_add, eval_X, eval_C, zero_add, hb1]
      exact mul_ne_zero ha0 (by omega)
    have hb0' : D'.eval 0 = 0 := by simp [D', hb0]
    refine ⟨d + d, A', D', by omega, shiftedProductDegree A D d (by omega) ha hb,
      shiftedProductDegree D A d (by omega) hb ha, ha0', hb0', ?_, ?_⟩
    · have he : A - D ≠ 0 := sub_ne_zero.mpr (by
        intro h
        exact ha0 (h ▸ hb0))
      have he' : A' - D' ≠ 0 := sub_ne_zero.mpr (by
        intro h
        exact ha0' (h ▸ hb0'))
      have hid : A' - D' =
          (A - D) * D.comp (X + C 1) - D * (A - D).comp (X + C 1) := by
        dsimp [A', D']
        rw [sub_comp]
        ring
      rw [hid] at he' ⊢
      have hlt := shiftedDifferenceDegree (A - D) D he (by omega) he'
      omega
    · intro n
      obtain ⟨a, b, han, hbn, haB, hbB⟩ := hv n
      obtain ⟨c, e, hc, he, hcB, heB⟩ := hv (n + 1)
      push_cast at hc he
      refine ⟨a * e, b * c, ?_, ?_, factorBounds_mul haB heB, factorBounds_mul hbB hcB⟩
      · simp only [A', eval_mul, eval_comp, eval_add, eval_X, eval_C, han, he, Nat.cast_mul]
      · simp only [D', eval_mul, eval_comp, eval_add, eval_X, eval_C, hbn, hc, Nat.cast_mul]


private lemma polynomialBound (E : ℤ[X]) (k : ℕ) (hk : E.natDegree ≤ k) :
    ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → |E.eval (n : ℤ)| ≤ (M : ℤ) * (n : ℤ) ^ k := by
  refine ⟨∑ i ∈ range (k + 1), (E.coeff i).natAbs, ?_⟩
  intro n hn
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hk), Nat.cast_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [abs_mul, abs_pow, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

private lemma radicalProductBound {l d n a b : ℕ} (hn : 1 ≤ n)
    (ha : factorBounds l d n a) (hb : factorBounds l d n b) :
    R (a * b) ≤ R (P l n) := by
  have hpos : P l n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro m hm
    exact ne_of_gt (hn.trans (mem_Icc.mp hm).1)
  have hsub : (a * b).primeFactors ⊆ (P l n).primeFactors := by
    intro p hp
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hpos⟩
    have h : ∃ m ∈ Icc n (n + l), p ∣ m := by
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ha.2.2 p hp h
      · exact hb.2.2 p hp h
    obtain ⟨m, hm, hpm⟩ := h
    exact hpm.trans (Finset.dvd_prod_of_mem (fun i => i) hm)
  exact Finset.prod_le_prod_of_subset_of_one_le' hsub
    (fun _ hp _ => (Nat.mem_primeFactors.mp hp).1.pos)

theorem poly (l : ℕ) (hl : 1 ≤ l) :
    ∃ d M : ℕ, l ≤ d ∧ ∀ᶠ n : ℕ in atTop, ∃ u v : ℕ,
      0 < v ∧ v < u ∧ n ^ d ≤ u ∧ u ≤ (2 * n) ^ d ∧
      u - v ≤ M * n ^ (d - l) ∧ R (u * v) ≤ R (P l n) := by
  obtain ⟨d, A, D, hld, _, _, ha0, hb0, hedeg, hv⟩ := polynomialPair l hl
  have he : A - D ≠ 0 := sub_ne_zero.mpr (by
    intro h
    apply ha0
    rw [h, hb0])
  obtain ⟨M, hM⟩ := polynomialBound (A - D) (d - l) hedeg
  refine ⟨d, M, hld, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite
  filter_upwards [eventually_ge_atTop l, ht.eventually (eventually_eval_ne_zero_cofinite he)]
    with n hn hne
  obtain ⟨a, b, han, hbn, ha, hb⟩ := hv n
  have hn1 := hl.trans hn
  have hdiff := hM n hn1
  change (A - D).eval (n : ℤ) ≠ 0 at hne
  rw [eval_sub, han, hbn] at hne hdiff
  have hupp : (n + l) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
  have hlow : 0 < n ^ d := pow_pos hn1 d
  have hab : a ≠ b := by omega
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨b, a, hlow.trans_le ha.1, h, hb.1, hb.2.1.trans hupp, ?_,
      radicalProductBound hn1 hb ha⟩
    rw [abs_sub_comm, abs_of_nonneg (by omega : (0 : ℤ) ≤ b - (a : ℤ)),
      ← Nat.cast_sub h.le] at hdiff
    exact_mod_cast hdiff
  · refine ⟨a, b, hlow.trans_le hb.1, h, ha.1, ha.2.1.trans hupp, ?_,
      radicalProductBound hn1 ha hb⟩
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ a - (b : ℤ)), ← Nat.cast_sub h.le] at hdiff
    exact_mod_cast hdiff

end PowersABC

namespace PowersABC

private theorem rad_mul_bound {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (h : x ∣ y) : R (x * b) ≤ R y * b := by
  have hr : 0 < R y := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  apply Nat.le_of_dvd (Nat.mul_pos hr hb)
  apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_pos hr hb).ne').mpr
  rw [Nat.primeFactors_mul hx.ne' hb.ne', Nat.primeFactors_mul hr.ne' hb.ne']
  have he : (R y).primeFactors = y.primeFactors := Nat.primeFactors_prod_primeFactors y
  rw [he]
  exact Finset.union_subset_union (Nat.primeFactors_mono h hy.ne') (Finset.Subset.refl _)

private theorem rad_reduce {u v : ℕ} (hv : 0 < v) (hu : v < u) :
    ∃ g a b c : ℕ, 0 < g ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ g * c = u ∧
      g * R (a * b * c) ≤ R (u * v) * (u - v) ∧ R (a * b * c) ≤ u ^ 3 := by
  let g := Nat.gcd v (u - v)
  let a := v / g
  let b := (u - v) / g
  let c := a + b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hga : g * a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = u - v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = u := by
    rw [show c = a + b from rfl, mul_add, hga, hgb, Nat.add_sub_of_le hu.le]
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hga
    exact hv.ne hga
  have hb : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hgb
    exact (Nat.sub_pos_of_lt hu).ne hgb
  have hc : 0 < c := ha.trans_le (Nat.le_add_right _ _)
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hac : Nat.Coprime a c := Nat.coprime_self_add_right.mpr hab
  have hbc : Nat.Coprime b c := Nat.coprime_add_self_right.mpr hab.symm
  refine ⟨g, a, b, c, hg, ha, hb, hc, ?_, rfl, hgc, ?_, ?_⟩
  · intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  · have hd : c * a ∣ u * v :=
      mul_dvd_mul (dvd_of_mul_left_eq _ hgc) (dvd_of_mul_left_eq _ hga)
    calc
      g * R (a * b * c) = g * R (c * a * b) := by rw [mul_comm (a * b), ← mul_assoc c]
      _ ≤ g * (R (u * v) * b) :=
        Nat.mul_le_mul_left _ (rad_mul_bound (Nat.mul_pos hc ha)
          (Nat.mul_pos (hv.trans hu) hv) hb hd)
      _ = R (u * v) * (u - v) := by rw [mul_left_comm, hgb]
  · have hcu : c ≤ u := Nat.le_of_dvd (hv.trans hu) (dvd_of_mul_left_eq _ hgc)
    calc
      R (a * b * c) ≤ a * b * c :=
        Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
      _ ≤ u * u * u := Nat.mul_le_mul (Nat.mul_le_mul
        ((Nat.le_add_right a b).trans hcu) ((Nat.le_add_left b a).trans hcu)) hcu
      _ = u ^ 3 := by ring

private theorem rad_abc (abc : StrongABC) (δ : ℝ) (hδ : 0 < δ) (d : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n u v : ℕ, 2 ≤ n → 0 < v → v < u → u ≤ (2 * n) ^ d →
      (u : ℝ) < K * ((R (u * v) : ℝ) * (↑(u - v : ℕ) : ℝ)) * (n : ℝ) ^ δ := by
  let m := 2 * d * 3
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  let η := δ / (m : ℝ)
  have hη : 0 < η := div_pos hδ hm
  obtain ⟨K, hK⟩ := abc η hη
  refine ⟨|K|, abs_nonneg K, ?_⟩
  intro n u v hn hv hu hub
  obtain ⟨g, a, b, c, hg, ha, hb, hc, hp, he, hgc, hr, hr'⟩ := rad_reduce hv hu
  let r := R (a * b * c)
  have hrpos : 0 < r := Finset.prod_pos fun _ hp' => Nat.pos_of_mem_primeFactors hp'
  have hrpos' : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hpow : (r : ℝ) ^ η ≤ (n : ℝ) ^ δ := by
    have h2 : 2 * n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right n hn
    have hru : r ≤ n ^ m := by
      unfold m
      rw [pow_mul, pow_mul]
      exact hr'.trans (Nat.pow_le_pow_left (hub.trans (Nat.pow_le_pow_left h2 d)) 3)
    have heq : (m : ℝ) * η = δ := mul_div_cancel₀ _ hm.ne'
    calc
      (r : ℝ) ^ η ≤ ((n : ℝ) ^ m) ^ η :=
        Real.rpow_le_rpow hrpos'.le (by exact_mod_cast hru) hη.le
      _ = (n : ℝ) ^ δ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), heq]
  have hgr : (g : ℝ) * (r : ℝ) ≤ (R (u * v) : ℝ) * (↑(u - v : ℕ) : ℝ) := by
    exact_mod_cast hr
  calc
    (u : ℝ) = (g : ℝ) * (c : ℝ) := by exact_mod_cast hgc.symm
    _ < (g : ℝ) * (K * (r : ℝ) ^ (1 + η)) :=
      mul_lt_mul_of_pos_left (hK a b c ha hb hc hp he) (by positivity)
    _ ≤ (g : ℝ) * (|K| * (r : ℝ) ^ (1 + η)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)
    _ = |K| * ((g : ℝ) * (r : ℝ)) * (r : ℝ) ^ η := by
      rw [Real.rpow_add hrpos', Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hgr (abs_nonneg K)) hpow
      (by positivity) (by positivity)

section

variable (prev : ∀ (l : ℕ), 1 ≤ l →
    ∃ d M : ℕ, l ≤ d ∧ ∀ᶠ n : ℕ in atTop, ∃ u v : ℕ,
      0 < v ∧ v < u ∧ n ^ d ≤ u ∧ u ≤ (2 * n) ^ d ∧
      u - v ≤ M * n ^ (d - l) ∧ R (u * v) ≤ R (P l n))

include prev in
theorem rad (abc : StrongABC) (l : ℕ) (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ l < (R (P l n) : ℝ) * (n : ℝ) ^ ε := by
  obtain ⟨d, M, hd, hpoly⟩ := prev l hl
  have hδ := half_pos hε
  obtain ⟨K, hK, hbound⟩ := rad_abc abc (ε / 2) hδ d (hl.trans hd)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpoly, eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (K * M))]
    with n h hn hconst
  obtain ⟨u, v, hv, hu, hlu, hub, hdiff, hrad⟩ := h
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiff' : (↑(u - v : ℕ) : ℝ) ≤ (M : ℝ) * (n : ℝ) ^ (d - l) := by
    exact_mod_cast hdiff
  have hrad' : (R (u * v) : ℝ) ≤ (R (P l n) : ℝ) := by exact_mod_cast hrad
  change K * (M : ℝ) ≤ (n : ℝ) ^ (ε / 2) at hconst
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n : ℝ) ^ (d - l) by positivity)
  calc
    (n : ℝ) ^ l * (n : ℝ) ^ (d - l) = (n : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    _ ≤ (u : ℝ) := by exact_mod_cast hlu
    _ < K * ((R (u * v) : ℝ) * (↑(u - v : ℕ) : ℝ)) * (n : ℝ) ^ (ε / 2) :=
      hbound n u v hn hv hu hub
    _ ≤ K * ((R (P l n) : ℝ) * ((M : ℝ) * (n : ℝ) ^ (d - l))) * (n : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hrad' hdiff' (by positivity) (by positivity)) hK) (by positivity)
    _ = (K * (M : ℝ)) * ((R (P l n) : ℝ) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (d - l)) := by
      ring
    _ ≤ (n : ℝ) ^ (ε / 2) * ((R (P l n) : ℝ) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (d - l)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (R (P l n) : ℝ) * (n : ℝ) ^ ε * (n : ℝ) ^ (d - l) := by
      have he : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hnpos, add_halves]
      rw [he]
      ring

end

end PowersABC

namespace PowersABC

private theorem B_mul_R_sq_le (m : ℕ) (hm : 0 < m) : B m * R m ^ 2 ≤ m ^ 2 := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc
    B m * R m ^ 2 =
        ∏ p ∈ m.primeFactors, (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
      rw [B, R, prod_filter, ← prod_pow, ← prod_mul_distrib]
      rfl
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
      apply Finset.prod_le_prod
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he := hp'.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
      split_ifs with h
      · rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ hp'.one_le (by omega)
      · have he1 : m.factorization p = 1 := by omega
        rw [he1, pow_one, one_mul]
    _ = m ^ 2 := by rw [prod_pow, hprod]

private theorem P_le_pow (l n : ℕ) (hn : l ≤ n) : P l n ≤ (2 * n) ^ (l + 1) := by
  calc
    P l n ≤ ∏ _m ∈ Icc n (n + l), 2 * n := by
      apply Finset.prod_le_prod
      intro m hm
      have := (mem_Icc.mp hm).2
      omega
    _ = (2 * n) ^ (l + 1) := by
      rw [prod_const, Nat.card_Icc, show n + l + 1 - n = l + 1 by omega]

section

variable (prev : StrongABC → ∀ (l : ℕ), 1 ≤ l → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ l < (R (P l n) : ℝ) * (n : ℝ) ^ ε)
include prev

theorem upper (abc : StrongABC) (ε : ℝ) (hε : 0 < ε) (l : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ n : ℕ in atTop, (B (P l n) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  have hδ : 0 < ε / 4 := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 4)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop l, prev abc l hl (ε / 4) hδ,
    ht.eventually (eventually_gt_atTop ((2 : ℝ) ^ (l + 1)))] with n hn hr hc
  have hn0 : 0 < n := hl.trans hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hp : 0 < P l n := by
    exact prod_pos fun m hm => hn0.trans_le (mem_Icc.mp hm).1
  have hb : (B (P l n) : ℝ) * (R (P l n) : ℝ) ^ 2 ≤ (P l n : ℝ) ^ 2 := by
    exact_mod_cast B_mul_R_sq_le _ hp
  have hbound : (P l n : ℝ) < (R (P l n) : ℝ) * (n : ℝ) ^ (1 + ε / 2) := by
    calc
      (P l n : ℝ) ≤ (2 * (n : ℝ)) ^ (l + 1) := by exact_mod_cast P_le_pow l n hn
      _ = (2 : ℝ) ^ (l + 1) * (n : ℝ) ^ l * n := by rw [mul_pow, pow_succ (n : ℝ), mul_assoc]
      _ < (n : ℝ) ^ (ε / 4) * ((R (P l n) : ℝ) * (n : ℝ) ^ (ε / 4)) * n := by
        gcongr
      _ = (R (P l n) : ℝ) * (n : ℝ) ^ (1 + ε / 2) := by
        rw [show (1 : ℝ) + ε / 2 = 1 + (ε / 4 + ε / 4) by ring,
          Real.rpow_add hn', Real.rpow_one, Real.rpow_add hn']
        ring
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (R (P l n) : ℝ))
  calc
    _ ≤ (P l n : ℝ) ^ 2 := hb
    _ < ((R (P l n) : ℝ) * (n : ℝ) ^ (1 + ε / 2)) ^ 2 :=
      pow_lt_pow_left₀ hbound (by positivity) (by decide)
    _ = (n : ℝ) ^ (2 + ε) * (R (P l n) : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn'.le, mul_comm]
      congr 2
      push_cast
      ring

theorem limit935 (abc : StrongABC) (l : ℕ) (hl : 2 ≤ l) :
    Tendsto (fun n : ℕ => (B (P l n) : ℝ) / (n : ℝ) ^ (l + 1)) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [upper prev abc (1 / 2) (by norm_num) l (by omega),
    eventually_ge_atTop 1] with n hb hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ (l + 1))).mpr
  refine hb.le.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hn']
  apply Real.rpow_le_rpow_of_exponent_le hn1
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  linarith

end

end PowersABC

namespace PowersABC

private theorem b367_pos (m : ℕ) : 0 < B m := by
  unfold B
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

private theorem b367_dvd (m : ℕ) : B m ∣ m := by
  by_cases hm : m = 0
  · rw [hm]
    exact dvd_zero _
  unfold B
  apply dvd_trans _ (Nat.prod_primeFactors_pow_factorization hm).symm.dvd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

private theorem dvd_b367 {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ m) : d ∣ B m := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hpd := (dvd_pow_self p hk0).trans hk
  have hmem : p ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, hm⟩,
      (hp.pow_dvd_iff_le_factorization hm).mp (hs p hp hpd)⟩
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm).mp (hk.trans hd))).trans
    (Finset.dvd_prod_of_mem (fun q => q ^ m.factorization q) hmem)

private theorem prod_b367_le (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) :
    (∏ m ∈ s, B m) ≤ B (∏ m ∈ s, m) := by
  apply Nat.le_of_dvd (b367_pos _)
  refine dvd_b367 (Finset.prod_pos hs).ne' (prod_dvd_prod_of_dvd B (fun i => i)
    (fun i _ => b367_dvd i)) ?_
  intro p hp h
  obtain ⟨m, hm, hpm⟩ := (hp.prime.dvd_finsetProd_iff B).mp h
  unfold B at hpm
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpm
  obtain ⟨hq, he⟩ := mem_filter.mp hq
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors hq)).mp (hp.dvd_of_dvd_pow hpq)
  subst q
  exact ((hp.pow_dvd_iff_le_factorization (hs m hm).ne').mpr he).trans
    (dvd_prod_of_mem (fun i => i) hm)

private theorem sq367 {z m : ℕ} (hm : 0 < m) (h : z ^ 2 ∣ m) : z ^ 2 ≤ B m := by
  apply Nat.le_of_dvd (b367_pos _)
  exact dvd_b367 hm.ne' h fun p hp hpz =>
    (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpz) 2).trans h

private theorem pell367 (t : ℕ) : ∃ u v : ℕ, 0 < v ∧ 2 ^ t ∣ v ∧
    u ^ 2 = 1 + 3 * v ^ 2 := by
  induction t with
  | zero => exact ⟨2, 1, by decide, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨u, v, hv, hd, he⟩ := ih
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; subst u; omega)
    refine ⟨u ^ 2 + 3 * v ^ 2, 2 * (u * v), by positivity, ?_, ?_⟩
    · rw [pow_succ']
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
    · calc
        _ = (u ^ 2) ^ 2 + 6 * u ^ 2 * v ^ 2 + 9 * v ^ 4 := by ring
        _ = 1 + 3 * (4 * u ^ 2 * v ^ 2) := by rw [he]; ring
        _ = _ := by ring

private theorem ex367 (t : ℕ) : ∃ n : ℕ, (2 ^ t) ^ 2 ≤ n ∧
    (2 ^ t) ^ 2 * n ^ 2 ≤ 3 * (∏ m ∈ Ico n (n + 5), B m) := by
  obtain ⟨u, v, hv, hd, he⟩ := pell367 (t * 2)
  rw [pow_mul] at hd
  let n := v * (21 * v + 12 * u)
  let x := 2 * u + 3 * v
  let y := u + 2 * v
  have hn : 0 < n := by unfold n; positivity
  have hdn : (2 ^ t) ^ 2 ∣ n := dvd_mul_of_dvd_left hd _
  have hx : n + 4 = x ^ 2 := by
    unfold n x
    calc
      _ = 4 * (1 + 3 * v ^ 2) + 12 * u * v + 9 * v ^ 2 := by ring
      _ = _ := by rw [← he]; ring
  have hy : n + 3 = 3 * y ^ 2 := by
    unfold n y
    calc
      _ = 3 * ((1 + 3 * v ^ 2) + 4 * u * v + 4 * v ^ 2) := by ring
      _ = _ := by rw [← he]; ring
  have h₀ := sq367 hn hdn
  have h₃ : n ≤ 3 * B (n + 3) := by
    calc
      n ≤ n + 3 := by omega
      _ = 3 * y ^ 2 := hy
      _ ≤ _ := Nat.mul_le_mul_left _ (sq367 (by omega) (by rw [hy]; exact dvd_mul_left _ _))
  have h₄ : n ≤ B (n + 4) := by
    calc
      n ≤ n + 4 := by omega
      _ = x ^ 2 := hx
      _ ≤ _ := sq367 (by omega) hx.symm.dvd
  refine ⟨n, Nat.le_of_dvd hn hdn, ?_⟩
  have hprod : (∏ m ∈ Ico n (n + 5), B m) =
      B n * B (n + 1) * B (n + 2) * B (n + 3) * B (n + 4) := by
    rw [show n + 5 = n + 1 + 1 + 1 + 1 + 1 by omega,
      prod_Ico_succ_top (a := n) (b := n + 1 + 1 + 1 + 1) (by omega),
      prod_Ico_succ_top (a := n) (b := n + 1 + 1 + 1) (by omega),
      prod_Ico_succ_top (a := n) (b := n + 1 + 1) (by omega),
      prod_Ico_succ_top (a := n) (b := n + 1) (by omega),
      prod_Ico_succ_top (a := n) le_rfl]
    simp only [Ico_self, prod_empty, one_mul]
  rw [hprod]
  calc
    _ = (2 ^ t) ^ 2 * 1 * 1 * n * n := by ring
    _ ≤ B n * B (n + 1) * B (n + 2) * (3 * B (n + 3)) * B (n + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₀
        (b367_pos _)) (b367_pos _)) h₃) h₄
    _ = _ := by ring

private theorem low367 :
    ¬ ∀ k : ℕ, 1 ≤ k →
      (fun n ↦ ((∏ m ∈ Ico n (n + k), B m : ℕ) : ℝ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro h
  obtain ⟨C, hC⟩ := (h 5 (by decide)).bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨t, ht⟩ := exists_nat_gt (max (3 * C) (N : ℝ))
  have ht' : t < (2 ^ t) ^ 2 := t.lt_two_pow_self.trans_le
    (Nat.le_self_pow two_ne_zero _)
  obtain ⟨n, hn, hprod⟩ := ex367 t
  have hNt : N < t := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) ht)
  have hcn : 3 * C < ((2 ^ t) ^ 2 : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) ht).trans (by exact_mod_cast ht')
  have hnn : 0 < n := by omega
  specialize hN n (by omega)
  simp only [Real.norm_eq_abs, Nat.abs_cast, Real.rpow_two, abs_of_nonneg (sq_nonneg (n : ℝ))] at hN
  have hp : ((2 ^ t) ^ 2 : ℝ) * (n : ℝ) ^ 2 ≤
      3 * ((∏ m ∈ Ico n (n + 5), B m : ℕ) : ℝ) := by exact_mod_cast hprod
  have hc := mul_lt_mul_of_pos_right hcn (show 0 < (n : ℝ) ^ 2 by positivity)
  linarith

private theorem err367 (A : ℕ → ℕ) (hA : ∀ n, 0 < A n)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (A n : ℝ) ≤ (n : ℝ) ^ (2 + ε)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (A n : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  let e (n : ℕ) := max 0 (Real.log (A n) / Real.log n - 2)
  have key (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
      (A n : ℝ) ≤ (n : ℝ) ^ (2 + r) ↔ Real.log (A n) / Real.log n - 2 ≤ r := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have ha : (0 : ℝ) < A n := by exact_mod_cast hA n
    rw [Real.le_rpow_iff_log_le ha (by linarith : (0 : ℝ) < n), sub_le_iff_le_add,
      div_le_iff₀ (Real.log_pos h1), add_comm r]
  refine ⟨e, Asymptotics.isLittleO_iff.mpr ?_, ?_⟩
  · intro c hc
    filter_upwards [eventually_ge_atTop 2, hb c hc] with n hn hb'
    have he : 0 ≤ e n := le_max_left _ _
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg he]
    exact max_le hc.le ((key n hn c).mp hb')
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (key n hn (e n)).mpr (le_max_right _ _)

section
variable (prev : ∀ (_ : StrongABC) (ε : ℝ), 0 < ε → ∀ l : ℕ, 1 ≤ l →
    ∀ᶠ n : ℕ in atTop, (B (P l n) : ℝ) < (n : ℝ) ^ (2 + ε))
variable (abc : StrongABC)
include prev abc

private theorem up367 (k : ℕ) (hk : 1 ≤ k) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        ((∏ m ∈ Ico n (n + k), B m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  by_cases hl : l = 0
  · subst l
    refine ⟨0, Asymptotics.isLittleO_zero _ _, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [prod_Ico_succ_top (a := n) le_rfl, Ico_self, prod_empty,
      one_mul, Pi.zero_apply, add_zero, Real.rpow_two]
    exact_mod_cast (Nat.le_of_dvd hn (b367_dvd n)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  apply err367 (fun n => ∏ m ∈ Ico n (n + l.succ), B m)
    (fun _ => prod_pos fun m _ => b367_pos m)
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, prev abc ε hε l (by omega)] with n hn h
  apply le_trans _ h.le
  have hi : Ico n (n + l.succ) = Icc n (n + l) := by
    ext m
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hi]
  unfold P
  exact_mod_cast prod_b367_le (Icc n (n + l)) (fun m hm =>
    lt_of_lt_of_le (show 0 < n from hn) (mem_Icc.mp hm).1)

theorem conclusion367 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let B (r n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => r ≤ n.factorization p), p ^ n.factorization p;
(∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)) ∧
(¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ))
)) := by
  intro b
  have hb (m : ℕ) : b 2 m = PowersABC.B m := by
    unfold b PowersABC.B
    apply Finset.prod_congr
    · ext p
      simp only [Finset.mem_filter]
    · intro p _
      rfl
  simp only [hb]
  exact ⟨up367 prev abc, low367⟩

end
end PowersABC

open PowersABC


theorem Conjectures.Erdos.P367 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let B (r n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => r ≤ n.factorization p), p ^ n.factorization p;
(∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)) ∧
(¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ))
)) := by
  have abc : PowersABC.StrongABC := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  exact conclusion367 (upper (rad poly)) abc
