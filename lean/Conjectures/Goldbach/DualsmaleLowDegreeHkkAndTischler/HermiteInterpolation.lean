import Mathlib

/-
Adapted from ivan-fr/dual-smale-global, revision 8765ad9cf76ab041f49c287889096568f51df5d9.

MIT License

Copyright (c) 2026 Ivan Besevic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open scoped BigOperators
open Polynomial Complex

namespace GoldbachTangOddReduction

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hfs (le_trans hfa hfga)

lemma eval_finset_prod' {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (x : K) :
    (∏ k ∈ s, f k).eval x = ∏ k ∈ s, (f k).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

lemma natDegree_C_sub_C_mul_X {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) :
    (C b - C a * X).natDegree = 1 := by
  have h1 : (C b - C a * X) = C (-a) * X + C b := by simp [map_neg]; ring
  have hd : (C (-a) * X).natDegree = 1 := Polynomial.natDegree_C_mul_X (-a) (neg_ne_zero.mpr ha)
  have hlt : (C b).natDegree < (C (-a) * X).natDegree := by
    rw [Polynomial.natDegree_C, hd]; norm_num
  rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hd]

noncomputable def hermiteBasis {K : Type*} [Field K] {m : ℕ} (z : Fin (m + 1) → K)
    (j : Fin (m + 1)) : K[X] :=
  let zm := z (Fin.last m)
  if j = Fin.last m then
    let cm : K := ∑ k : Fin m, (zm - z k.castSucc)⁻¹
    (1 - C cm * (X - C zm)) * ∏ k : Fin m, C ((zm - z k.castSucc)⁻¹) * (X - C (z k.castSucc))
  else
    C ((z j - zm)⁻¹ ^ 2) * (X - C zm) ^ 2 *
      ∏ k ∈ (Finset.univ.erase (Fin.last m)).erase j, C ((z j - z k)⁻¹) * (X - C (z k))

lemma natDegree_hermiteBasis_le {K : Type*} [Field K] {m : ℕ} (z : Fin (m + 1) → K)
    (j : Fin (m + 1)) :
    (hermiteBasis z j).natDegree ≤ m + 1 := by
  unfold hermiteBasis
  dsimp only
  split_ifs with hj
  · refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (1 - C (∑ k : Fin m, (z (Fin.last m) - z k.castSucc)⁻¹) * (X - C (z (Fin.last m)))).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    have h2 : (∏ k : Fin m, C ((z (Fin.last m) - z k.castSucc)⁻¹) * (X - C (z k.castSucc))).natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          (C ((z (Fin.last m) - z k.castSucc)⁻¹) * (X - C (z k.castSucc))).natDegree ≤ 1 := by
        intro k _
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      exact le_trans (Finset.sum_le_card_nsmul _ _ 1 hterm) (by simp)
    omega
  · refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (C ((z j - z (Fin.last m))⁻¹ ^ 2) * (X - C (z (Fin.last m))) ^ 2).natDegree ≤ 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hx : (X - C (z (Fin.last m))).natDegree ≤ 1 := le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      omega
    have h2 : (∏ k ∈ (Finset.univ.erase (Fin.last m)).erase j, C ((z j - z k)⁻¹) * (X - C (z k))).natDegree ≤ m - 1 := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hterm : ∀ k ∈ (Finset.univ.erase (Fin.last m)).erase j,
          (C ((z j - z k)⁻¹) * (X - C (z k))).natDegree ≤ 1 := by
        intro k _
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      have hj_mem : j ∈ Finset.univ.erase (Fin.last m) := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      exact le_trans (Finset.sum_le_card_nsmul _ _ 1 hterm)
        (by rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem hj_mem,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      subst hm0; exact hj (Fin.ext (by omega))
    omega

/-- Helper: product over `Fin m` of `f k.castSucc` equals product over `Finset.univ.erase (Fin.last m)`. -/
lemma prod_castSucc_eq_prod_erase_last {α : Type*} [CommMonoid α] {m : ℕ} (f : Fin (m + 1) → α) :
    ∏ k : Fin m, f k.castSucc = ∏ k ∈ Finset.univ.erase (Fin.last m), f k := by
  symm
  apply Finset.prod_bij (fun k hk => (⟨k.val, by
    have hne : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
    have hlt := k.isLt
    have hne_val : k.val ≠ m := fun h => hne (Fin.ext h)
    omega⟩ : Fin m))
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab; exact Fin.ext (congrArg (fun x : Fin m => x.val) hab)
  · intro k _
    refine ⟨k.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_univ _⟩, Fin.ext rfl⟩
  · intro k _; rfl

lemma eval_hermiteBasis {K : Type*} [Field K] {m : ℕ} {z : Fin (m + 1) → K}
    (hinj : Function.Injective z) (j i : Fin (m + 1)) :
    (hermiteBasis z j).eval (z i) = if i = j then 1 else 0 := by
  unfold hermiteBasis
  dsimp only
  by_cases hj : j = Fin.last m
  · subst hj
    simp only [ite_true]
    rw [eval_mul, eval_finset_prod']
    by_cases hi : i = Fin.last m
    · subst hi
      simp only [ite_true]
      have h1 : (1 - C (∑ k : Fin m, (z (Fin.last m) - z k.castSucc)⁻¹) *
          (X - C (z (Fin.last m)))).eval (z (Fin.last m)) = 1 := by simp
      rw [h1, one_mul]
      apply Finset.prod_eq_one; intro k _
      have hne : z (Fin.last m) - z k.castSucc ≠ 0 :=
        sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last k (hinj h).symm)
      simp [inv_mul_cancel₀ hne]
    · simp only [hi, ite_false]
      have hlt : i.val < m := by
        have := i.isLt; have hne : i.val ≠ m := fun h => hi (Fin.ext h); omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hi'_eq : i'.castSucc = i := Fin.ext rfl
      have hprod0 : ∏ k : Fin m, (C ((z (Fin.last m) - z k.castSucc)⁻¹) * (X - C (z k.castSucc))).eval (z i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i')
        simp [hi'_eq]
      rw [hprod0, mul_zero]
  · simp only [hj, ite_false]
    rw [eval_mul, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, eval_finset_prod']
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hne_m : z i - z (Fin.last m) ≠ 0 := sub_ne_zero.mpr (fun h => hj (hinj h))
      have h1 : (z i - z (Fin.last m))⁻¹ ^ 2 * (z i - z (Fin.last m)) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hne_m, one_pow]
      rw [h1, one_mul]
      apply Finset.prod_eq_one; intro k hk
      have hne : z i - z k ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm)
      simp [inv_mul_cancel₀ hne]
    · simp only [hij, ite_false]
      by_cases him : i = Fin.last m
      · subst him; simp
      · have hmem : i ∈ (Finset.univ.erase (Fin.last m)).erase j :=
          Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩⟩
        have hprod0 : ∏ k ∈ (Finset.univ.erase (Fin.last m)).erase j,
            (C ((z j - z k)⁻¹) * (X - C (z k))).eval (z i) = 0 := by
          apply Finset.prod_eq_zero hmem; simp
        rw [hprod0, mul_zero]

/-- Derivative of a finite product evaluated at `x`. -/
lemma derivative_finset_prod_eval {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K[X]) (x : K) :
    (derivative (∏ k ∈ s, f k)).eval x =
      ∑ k ∈ s, (derivative (f k)).eval x * ∏ l ∈ s.erase k, (f l).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul, ih,
      eval_finset_prod', Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k hk
    have hne : a ≠ k := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]
    ring

lemma deriv_hermiteBasis_at_last {K : Type*} [Field K] {m : ℕ} {z : Fin (m + 1) → K}
    (hinj : Function.Injective z) (j : Fin (m + 1)) :
    (derivative (hermiteBasis z j)).eval (z (Fin.last m)) = 0 := by
  unfold hermiteBasis
  dsimp only
  set zm := z (Fin.last m)
  split_ifs with hj
  · set P := ∏ k : Fin m, C ((zm - z k.castSucc)⁻¹) * (X - C (z k.castSucc))
    set cm : K := ∑ k : Fin m, (zm - z k.castSucc)⁻¹
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    have hP_eval : P.eval zm = 1 := by
      dsimp [P]; rw [eval_finset_prod']
      apply Finset.prod_eq_one; intro k _
      have hne : zm - z k.castSucc ≠ 0 := sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last k (hinj h).symm)
      simp [inv_mul_cancel₀ hne]
    have hP_deriv : (derivative P).eval zm = cm := by
      dsimp [P, cm]
      rw [derivative_finset_prod_eval]
      apply Finset.sum_congr rfl; intro k _
      have hd : (derivative (C ((zm - z k.castSucc)⁻¹) * (X - C (z k.castSucc)))).eval zm =
          (zm - z k.castSucc)⁻¹ := by simp
      have hpr : ∏ l ∈ Finset.univ.erase k,
          (C ((zm - z l.castSucc)⁻¹) * (X - C (z l.castSucc))).eval zm = 1 := by
        apply Finset.prod_eq_one; intro l _
        have hne : zm - z l.castSucc ≠ 0 := sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last l (hinj h).symm)
        simp [inv_mul_cancel₀ hne]
      rw [hd, hpr, mul_one]
    have hlin_eval : (1 - C cm * (X - C zm)).eval zm = 1 := by simp
    have hlin_deriv : (derivative (1 - C cm * (X - C zm))).eval zm = -cm := by simp
    rw [hP_eval, hP_deriv, hlin_eval, hlin_deriv]; ring
  · rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_pow, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    simp

/-- Uniqueness for double-node Hermite interpolation: a polynomial of `natDegree ≤ m + 1`
    vanishing at all `z_0, ..., z_m` with `D'(z_m) = 0` must be identically `0`. -/
lemma eq_zero_of_hermite_vanish {K : Type*} [Field K] {m : ℕ} {z : Fin (m + 1) → K}
    (hinj : Function.Injective z) {D : K[X]} (hdeg : D.natDegree ≤ m + 1)
    (heval : ∀ i : Fin (m + 1), D.eval (z i) = 0)
    (hderiv : (derivative D).eval (z (Fin.last m)) = 0) :
    D = 0 := by
  -- Factor out (X - C z_m)^2 first, then Q has natDegree ≤ m - 1 and vanishes at m distinct points!
  have hdvd1 : (X - C (z (Fin.last m))) ∣ D := Polynomial.dvd_iff_isRoot.mpr (heval (Fin.last m))
  rcases hdvd1 with ⟨D1, hD1⟩
  have hD1_root : D1.eval (z (Fin.last m)) = 0 := by
    have hd := congrArg (fun p : K[X] => (derivative p).eval (z (Fin.last m))) hD1
    rw [hderiv, derivative_mul, eval_add, eval_mul, eval_mul] at hd
    simpa using hd.symm
  have hdvd2 : (X - C (z (Fin.last m))) ∣ D1 := Polynomial.dvd_iff_isRoot.mpr hD1_root
  rcases hdvd2 with ⟨D2, hD2⟩
  have hD_eq : D = (X - C (z (Fin.last m))) ^ 2 * D2 := by rw [hD1, hD2]; ring
  suffices hD2_zero : D2 = 0 by rw [hD_eq, hD2_zero, mul_zero]
  by_contra hD2_ne
  have hsq_deg : ((X - C (z (Fin.last m))) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsq_ne : (X - C (z (Fin.last m))) ^ 2 ≠ 0 := pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hD2_deg : D2.natDegree + 2 ≤ m + 1 := by
    have := congrArg Polynomial.natDegree hD_eq
    rw [Polynomial.natDegree_mul hsq_ne hD2_ne, hsq_deg] at this
    omega
  classical
  have hsub : (Finset.univ.image (fun k : Fin m => z k.castSucc)) ⊆ D2.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD2_ne]
    have h0 := heval k.castSucc
    rw [hD_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
    have hne : (z k.castSucc - z (Fin.last m)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last k (hinj h)))
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hcard1 : (Finset.univ.image (fun k : Fin m => z k.castSucc)).card = m := by
    have hinj' : Function.Injective (fun k : Fin m => z k.castSucc) :=
      fun a b hab => Fin.castSucc_injective m (hinj hab)
    rw [Finset.card_image_of_injective _ hinj', Finset.card_fin]
  have hcard2 : D2.roots.toFinset.card ≤ D2.natDegree :=
    le_trans (Multiset.toFinset_card_le D2.roots) (Polynomial.card_roots' D2)
  have hle := Finset.card_le_card hsub
  omega

/-- **Exact Double-Node Hermite Interpolation Identity**:
    For any `Q : K[X]` with `Q.natDegree ≤ m + 1` and `(derivative Q).eval (z (Fin.last m)) = 0`,
    `Q = ∑ j, C (Q.eval (z j)) * hermiteBasis z j`! -/
theorem hermite_interp_eq {K : Type*} [Field K] {m : ℕ} {z : Fin (m + 1) → K}
    (hinj : Function.Injective z) {Q : K[X]} (hdeg : Q.natDegree ≤ m + 1)
    (hcrit : (derivative Q).eval (z (Fin.last m)) = 0) :
    Q = ∑ j : Fin (m + 1), C (Q.eval (z j)) * hermiteBasis z j := by
  have hD0 : Q - ∑ j : Fin (m + 1), C (Q.eval (z j)) * hermiteBasis z j = 0 := by
    apply eq_zero_of_hermite_vanish hinj
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => ?_⟩
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact natDegree_hermiteBasis_le z j
    · intro i
      rw [Polynomial.eval_sub]
      have hsum : (∑ j : Fin (m + 1), C (Q.eval (z j)) * hermiteBasis z j).eval (z i) = Q.eval (z i) := by
        change (Polynomial.evalRingHom (z i)) _ = _
        rw [map_sum]
        have hterm : ∀ j : Fin (m + 1),
            (Polynomial.evalRingHom (z i)) (C (Q.eval (z j)) * hermiteBasis z j) =
              if j = i then Q.eval (z i) else 0 := by
          intro j
          simp only [map_mul, Polynomial.coe_evalRingHom, eval_C, eval_hermiteBasis hinj j i]
          by_cases h : j = i
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
      rw [hsum, sub_self]
    · rw [derivative_sub, eval_sub, hcrit, map_sum]
      have hsum0 : (∑ j : Fin (m + 1), derivative (C (Q.eval (z j)) * hermiteBasis z j)).eval (z (Fin.last m)) = 0 := by
        change (Polynomial.evalRingHom (z (Fin.last m))) _ = 0
        rw [map_sum]
        apply Finset.sum_eq_zero; intro j _
        rw [derivative_mul, derivative_C, zero_mul, zero_add]
        simp [deriv_hermiteBasis_at_last hinj j]
      rw [hsum0, sub_zero]
  exact sub_eq_zero.mp hD0

/-- Exact derivative at `0` of every Hermite basis polynomial (when `z 0 = 0` and `m ≥ 1`). -/
lemma deriv_hermiteBasis_at_zero {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {z : Fin (m + 1) → K} (hinj : Function.Injective z) (hz0 : z 0 = 0) :
    let zm := z (Fin.last m)
    let interior : Finset (Fin (m + 1)) := (Finset.univ.erase (Fin.last m)).erase 0
    ((derivative (hermiteBasis z 0)).eval 0 = -(2 * zm⁻¹ + ∑ k ∈ interior, (z k)⁻¹)) ∧
    (∀ j ∈ interior,
      (derivative (hermiteBasis z j)).eval 0 =
        (zm / (z j - zm)) ^ 2 * (z j)⁻¹ * ∏ k ∈ interior.erase j, (-z k) / (z j - z k)) ∧
    ((derivative (hermiteBasis z (Fin.last m))).eval 0 =
      (2 + ∑ k ∈ interior, zm / (zm - z k)) * zm⁻¹ * ∏ k ∈ interior, (-z k) / (zm - z k)) := by
  intro zm interior
  have h0_ne_last : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h0_mem_erase : (0 : Fin (m + 1)) ∈ Finset.univ.erase (Fin.last m) :=
    Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ 0⟩
  have hzm_ne : zm ≠ 0 := by
    intro h; exact h0_ne_last (hinj (by rw [hz0]; exact h.symm))
  have hint_ne0 : ∀ k ∈ interior, z k ≠ 0 := by
    intro k hk h0
    exact (Finset.mem_erase.mp hk).1 (hinj (by rw [hz0, h0]))
  refine ⟨?_, ?_, ?_⟩
  · -- Case j = 0
    unfold hermiteBasis
    rw [ite_eq_right h0_ne_last]
    set A : K[X] := C ((z 0 - zm)⁻¹ ^ 2) * (X - C zm) ^ 2
    set B : K[X] := ∏ k ∈ interior, C ((z 0 - z k)⁻¹) * (X - C (z k))
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    have hA0 : A.eval 0 = 1 := by
      dsimp [A]; rw [hz0, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, zero_sub, ← mul_pow,
        inv_mul_cancel₀ (neg_ne_zero.mpr hzm_ne), one_pow]
    have hA'0 : (derivative A).eval 0 = -(2 * zm⁻¹) := by
      dsimp [A]; rw [hz0, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, derivative_sub, derivative_X,
        derivative_C, sub_zero, zero_sub, Nat.cast_ofNat, mul_one]
      field_simp [hzm_ne]; ring
    have hB0 : B.eval 0 = 1 := by
      dsimp [B]; rw [eval_finset_prod']
      apply Finset.prod_eq_one; intro k hk
      rw [hz0]; simp [inv_mul_cancel₀ (hint_ne0 k hk)]
    have hB'0 : (derivative B).eval 0 = -∑ k ∈ interior, (z k)⁻¹ := by
      dsimp [B]; rw [derivative_finset_prod_eval, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hd : (derivative (C ((z 0 - z k)⁻¹) * (X - C (z k)))).eval 0 = -(z k)⁻¹ := by
        rw [hz0]; simp
      have hpr : ∏ l ∈ interior.erase k, (C ((z 0 - z l)⁻¹) * (X - C (z l))).eval 0 = 1 := by
        apply Finset.prod_eq_one; intro l hl
        have hne : z l ≠ 0 := hint_ne0 l (Finset.mem_erase.mp hl).2
        rw [hz0]; simp [inv_mul_cancel₀ hne]
      rw [hd, hpr, mul_one]
    rw [hA0, hA'0, hB0, hB'0]; ring
  · -- Case j ∈ interior
    intro j hj
    have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_nem : j ≠ Fin.last m := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    unfold hermiteBasis
    rw [ite_eq_right hj_nem]
    have h0_in : (0 : Fin (m + 1)) ∈ (Finset.univ.erase (Fin.last m)).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hj_ne0, h0_mem_erase⟩
    have herase_eq : ((Finset.univ.erase (Fin.last m)).erase j).erase 0 = interior.erase j := by
      ext k; simp only [interior, Finset.mem_erase]; tauto
    have hsplit : ∏ k ∈ (Finset.univ.erase (Fin.last m)).erase j, C ((z j - z k)⁻¹) * (X - C (z k)) =
        (C ((z j)⁻¹) * X) * ∏ k ∈ interior.erase j, C ((z j - z k)⁻¹) * (X - C (z k)) := by
      rw [← Finset.mul_prod_erase _ _ h0_in, herase_eq, hz0, sub_zero, map_zero, sub_zero]
    rw [hsplit]
    set F : K[X] := C ((z j - zm)⁻¹ ^ 2) * (X - C zm) ^ 2
    set G : K[X] := ∏ k ∈ interior.erase j, C ((z j - z k)⁻¹) * (X - C (z k))
    have hassoc : F * ((C ((z j)⁻¹) * X) * G) = X * (C ((z j)⁻¹) * F * G) := by ring
    rw [hassoc, derivative_mul, derivative_X, one_mul, eval_add]
    have hX0 : (X * derivative (C ((z j)⁻¹) * F * G)).eval 0 = 0 := by simp
    rw [hX0, add_zero, eval_mul, eval_mul, eval_C]
    have hF0 : F.eval 0 = (zm / (z j - zm)) ^ 2 := by
      dsimp [F]
      rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, zero_sub, neg_sq, div_pow, inv_pow]
      ring
    have hG0 : G.eval 0 = ∏ k ∈ interior.erase j, (-z k) / (z j - z k) := by
      dsimp [G]; rw [eval_finset_prod']
      apply Finset.prod_congr rfl; intro k _; simp [div_eq_mul_inv]; ring
    rw [hF0, hG0]; ring
  · -- Case j = Fin.last m
    unfold hermiteBasis
    rw [ite_eq_left rfl]
    set cm : K := ∑ k : Fin m, (zm - z k.castSucc)⁻¹
    have hcm_eq : cm = zm⁻¹ + ∑ k ∈ interior, (zm - z k)⁻¹ := by
      dsimp [cm]
      have hsum_eq : ∑ k : Fin m, (zm - z k.castSucc)⁻¹ =
          ∑ k ∈ Finset.univ.erase (Fin.last m), (zm - z k)⁻¹ := by
        symm
        apply Finset.sum_bij (fun k hk => (⟨k.val, by
          have hne : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
          have := k.isLt; have hne_v : k.val ≠ m := fun h => hne (Fin.ext h); omega⟩ : Fin m))
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (congrArg (fun x : Fin m => x.val) hab)
        · intro k _; exact ⟨k.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_univ _⟩, Fin.ext rfl⟩
        · intro k _; rfl
      rw [hsum_eq, ← Finset.add_sum_erase _ _ h0_mem_erase, hz0, sub_zero]
    have hprod_eq : ∏ k : Fin m, C ((zm - z k.castSucc)⁻¹) * (X - C (z k.castSucc)) =
        (C (zm⁻¹) * X) * ∏ k ∈ interior, C ((zm - z k)⁻¹) * (X - C (z k)) := by
      rw [prod_castSucc_eq_prod_erase_last (f := fun k => C ((zm - z k)⁻¹) * (X - C (z k))),
        ← Finset.mul_prod_erase _ _ h0_mem_erase, hz0, sub_zero, map_zero, sub_zero]
    rw [hprod_eq]
    set L : K[X] := 1 - C cm * (X - C zm)
    set G : K[X] := ∏ k ∈ interior, C ((zm - z k)⁻¹) * (X - C (z k))
    have hassoc : L * ((C (zm⁻¹) * X) * G) = X * (C (zm⁻¹) * L * G) := by ring
    rw [hassoc, derivative_mul, derivative_X, one_mul, eval_add]
    have hX0 : (X * derivative (C (zm⁻¹) * L * G)).eval 0 = 0 := by simp
    rw [hX0, add_zero, eval_mul, eval_mul, eval_C]
    have hL0 : L.eval 0 = 2 + ∑ k ∈ interior, zm / (zm - z k) := by
      dsimp [L]
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, hcm_eq]
      rw [mul_neg, sub_neg_eq_add, add_mul, inv_mul_cancel₀ hzm_ne, Finset.sum_mul]
      have hsum_div : ∑ k ∈ interior, (zm - z k)⁻¹ * zm = ∑ k ∈ interior, zm / (zm - z k) := by
        apply Finset.sum_congr rfl; intro k _; rw [div_eq_mul_inv, mul_comm]
      rw [hsum_div]; ring
    have hG0 : G.eval 0 = ∏ k ∈ interior, (-z k) / (zm - z k) := by
      dsimp [G]; rw [eval_finset_prod']
      apply Finset.prod_congr rfl; intro k _; simp [div_eq_mul_inv]; ring
    rw [hL0, hG0]; ring

/-! ### Section 4: Shifted Chebyshev Extremal & Exact `2 n^2 cos^2(π/(2n))` Identity -/

/-- Shifted Chebyshev nodes on `[0, 1]` for double-node Hermite interpolation:
    `r_j = sin^2(j * π / (2n)) / cos^2(π / (2n))` for `j = 0, ..., n - 1` (`r_0 = 0`, `r_{n-1} = 1`). -/
noncomputable def hermiteNode01 (n : ℕ) (j : Fin n) : ℝ :=
  (Real.sin ((j.val : ℝ) * Real.pi / (2 * (n : ℝ)))) ^ 2 /
    (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2

lemma cos_pi_div_two_n_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
  apply Real.cos_pos_of_mem_Ioo
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · have : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]

lemma hermiteNode01_zero {n : ℕ} (hn : 2 ≤ n) :
    hermiteNode01 n ⟨0, by omega⟩ = 0 := by
  unfold hermiteNode01; simp

lemma hermiteNode01_last {m : ℕ} (hm : 1 ≤ m) :
    hermiteNode01 (m + 1) (Fin.last m) = 1 := by
  unfold hermiteNode01
  have hcos_ne : Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) ≠ 0 :=
    ne_of_gt (cos_pi_div_two_n_pos (by omega))
  have hangle : ((Fin.last m).val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.pi / 2 - Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) := by
    simp only [Fin.val_last]
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hpos]; ring
  rw [hangle, Real.sin_pi_div_two_sub, div_self (pow_ne_zero 2 hcos_ne)]

lemma hermiteNode01_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (hermiteNode01 n) := by
  intro i j hij
  unfold hermiteNode01
  have hc_pos : 0 < (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2 := pow_pos (cos_pi_div_two_n_pos hn) 2
  apply div_lt_div_of_pos_right _ hc_pos
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hi0 : 0 ≤ (i.val : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
  have hj_le : (j.val : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
    have hj_n : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt j.isLt
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith [Real.pi_pos]
  have hlt : (i.val : ℝ) * Real.pi / (2 * (n : ℝ)) < (j.val : ℝ) * Real.pi / (2 * (n : ℝ)) := by
    have hij_r : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij_r Real.pi_pos) hn_pos
  have hsin_lt : Real.sin ((i.val : ℝ) * Real.pi / (2 * (n : ℝ))) <
      Real.sin ((j.val : ℝ) * Real.pi / (2 * (n : ℝ))) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], le_trans (le_of_lt hlt) hj_le⟩
      ⟨by linarith [Real.pi_pos], hj_le⟩ hlt
  have hsin_nn : 0 ≤ Real.sin ((i.val : ℝ) * Real.pi / (2 * (n : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hi0 (by linarith [Real.pi_pos])
  nlinarith

/-- Exact Hermite-Chebyshev norm sum:
    for `n = m + 1 ≥ 2`, `∑ j : Fin (m + 1), |(derivative (hermiteBasis (hermiteNode01 (m + 1)) j)).eval 0| = 2 * n^2 * cos^2(π/(2n))`! -/
theorem hermiteNode01_deriv_abs_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin (m + 1), |(derivative (hermiteBasis (hermiteNode01 (m + 1)) j)).eval 0| =
      2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2 := by
  set r : Fin (m + 1) → ℝ := hermiteNode01 (m + 1)
  have hn2 : 2 ≤ m + 1 := by omega
  set c : ℝ := (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2
  have hc_pos : 0 < c := pow_pos (cos_pi_div_two_n_pos hn2) 2
  set G : ℝ[X] := (Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))).comp (C 1 - C (2 * c) * X)
  have hlin_deg : (C (1 : ℝ) - C (2 * c) * X).natDegree = 1 :=
    natDegree_C_sub_C_mul_X (by positivity)
  have hG_deg : G.natDegree = m + 1 := by
    dsimp [G]
    rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T, hlin_deg, mul_one]
    exact Int.natAbs_natCast (m + 1)
  -- Evaluate G(r j) = (-1)^j
  have hG_eval : ∀ j : Fin (m + 1), G.eval (r j) = (-1 : ℝ) ^ j.val := by
    intro j
    dsimp [G, r, hermiteNode01]
    rw [Polynomial.eval_comp, eval_sub, eval_C, eval_mul, eval_C, eval_X]
    have harg : 1 - 2 * c * ((Real.sin ((j.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2 / c) =
        Real.cos ((j.val : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc_pos)]
      have h2 := Real.cos_two_mul ((j.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
      have hsin2 := Real.sin_sq_add_cos_sq ((j.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
      have ha : 2 * ((j.val : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) =
          (j.val : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by ring
      rw [ha] at h2; linarith
    rw [harg, Polynomial.Chebyshev.T_real_cos]
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert Real.cos_nat_mul_pi j.val using 2
    push_cast; field_simp [hn_ne]
  -- Evaluate G'(r (Fin.last m)) = 0!
  have hG_crit : (derivative G).eval (r (Fin.last m)) = 0 := by
    dsimp [G]
    rw [Polynomial.derivative_comp, eval_mul, Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_comp]
    have harg : (C (1 : ℝ) - C (2 * c) * X).eval (r (Fin.last m)) =
        Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      dsimp [r]; rw [hermiteNode01_last hm]
      simp only [eval_sub, eval_C, eval_mul, eval_X, mul_one]
      dsimp [c]
      have h2 := Real.cos_two_mul (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
      have ha : 2 * (Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) = Real.pi / ((m + 1 : ℕ) : ℝ) := by ring
      rw [ha] at h2
      have hpi : (m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) = Real.pi - Real.pi / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hpi, Real.cos_pi_sub]; linarith
    rw [harg, eval_mul, eval_intCast]
    have hU0 : (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1 - 1)).eval
        (Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) = 0 := by
      have hsin_pos : 0 < Real.sin ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          positivity
        · have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show m < m + 1 by omega)
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
          nlinarith [Real.pi_pos]
      have hU := Polynomial.Chebyshev.U_real_cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))
        ((m : ℤ) + 1 - 1)
      have hsin0 : Real.sin ((((m : ℤ) + 1 - 1 : ℤ) + 1 : ℝ) *
          ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) = 0 := by
        convert Real.sin_nat_mul_pi m using 2
        have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hn_ne]; ring
      rw [hsin0] at hU
      exact (mul_eq_zero.mp hU).resolve_right (ne_of_gt hsin_pos)
    rw [hU0, mul_zero, mul_zero]
  -- Evaluate G'(0) = -2 * (m + 1)^2 * c!
  have hG'0 : (derivative G).eval 0 = -(2 * ((m + 1 : ℕ) : ℝ) ^ 2 * c) := by
    dsimp [G]
    rw [Polynomial.derivative_comp, eval_mul, Polynomial.eval_comp]
    have harg0 : (C (1 : ℝ) - C (2 * c) * X).eval 0 = 1 := by simp
    have hd0 : (derivative (C (1 : ℝ) - C (2 * c) * X)).eval 0 = -(2 * c) := by simp
    rw [harg0, hd0, Polynomial.Chebyshev.derivative_T_eval_one]
    push_cast; ring
  -- Apply hermite_interp_eq to G and differentiate at 0!
  have hstrict := hermiteNode01_strictMono hn2
  have hr0 : r 0 = 0 := hermiteNode01_zero hn2
  have hinterp := hermite_interp_eq hstrict.injective (le_of_eq hG_deg) hG_crit
  have hderiv0 : (derivative G).eval 0 =
      ∑ j : Fin (m + 1), G.eval (r j) * (derivative (hermiteBasis r j)).eval 0 := by
    conv_lhs => rw [hinterp]
    rw [map_sum]
    change (Polynomial.evalRingHom (0 : ℝ)) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
    simp; rfl
  -- Show EVERY term `G(r j) * H_j'(0) ≤ 0`, i.e. `G(r j) * H_j'(0) = -|H_j'(0)|`!
  rcases deriv_hermiteBasis_at_zero hm hstrict.injective hr0 with ⟨hd0, hd_int, hd_last⟩
  set interior : Finset (Fin (m + 1)) := (Finset.univ.erase (Fin.last m)).erase 0
  have hrm : r (Fin.last m) = 1 := hermiteNode01_last hm
  have hint_pos : ∀ k ∈ interior, 0 < r k := by
    intro k hk
    have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hgt : (0 : Fin (m + 1)) < k := lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hne)
    rw [← hr0]; exact hstrict hgt
  have hint_lt1 : ∀ k ∈ interior, r k < 1 := by
    intro k hk
    have hne : k ≠ Fin.last m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hlt : k < Fin.last m := lt_of_le_of_ne (Fin.le_last k) hne
    rw [← hrm]; exact hstrict hlt
  have hterm_neg : ∀ j : Fin (m + 1),
      G.eval (r j) * (derivative (hermiteBasis r j)).eval 0 =
        -|(derivative (hermiteBasis r j)).eval 0| := by
    intro j
    rw [hG_eval j]
    by_cases hj0 : j = 0
    · subst hj0
      rw [hd0, Fin.val_zero, pow_zero, one_mul]
      have hpos : 0 < 2 * (r (Fin.last m))⁻¹ + ∑ k ∈ interior, (r k)⁻¹ := by
        have h1 : 0 < 2 * (r (Fin.last m))⁻¹ := by rw [hrm]; norm_num
        have h2 : 0 ≤ ∑ k ∈ interior, (r k)⁻¹ := Finset.sum_nonneg (fun k hk => le_of_lt (inv_pos.mpr (hint_pos k hk)))
        linarith
      rw [abs_neg, abs_of_pos hpos]
    · by_cases hjm : j = Fin.last m
      · subst hjm
        rw [hd_last, Fin.val_last]
        have hfac_neg : ∏ k ∈ interior, (-r k) / (r (Fin.last m) - r k) =
            (-1 : ℝ) ^ (m - 1) * ∏ k ∈ interior, r k / (r (Fin.last m) - r k) := by
          have hcard : interior.card = m - 1 := by
            have h0m : (0 : Fin (m + 1)) ∈ Finset.univ.erase (Fin.last m) :=
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
            dsimp [interior]
            rw [Finset.card_erase_of_mem h0m, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
          calc ∏ k ∈ interior, (-r k) / (r (Fin.last m) - r k)
              = ∏ k ∈ interior, ((-1 : ℝ) * (r k / (r (Fin.last m) - r k))) := by
                  apply Finset.prod_congr rfl; intro k _; ring
            _ = (-1 : ℝ) ^ (m - 1) * ∏ k ∈ interior, r k / (r (Fin.last m) - r k) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        rw [hfac_neg]
        have hpos_A : 0 < (2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)) * (r (Fin.last m))⁻¹ *
            ∏ k ∈ interior, r k / (r (Fin.last m) - r k) := by
          have h1 : 0 < 2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k) := by
            have hs : 0 ≤ ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k) :=
              Finset.sum_nonneg (fun k hk => div_nonneg (by rw [hrm]; norm_num) (by linarith [hrm, hint_lt1 k hk]))
            linarith
          have h2 : 0 < (r (Fin.last m))⁻¹ := by rw [hrm]; norm_num
          have h3 : 0 < ∏ k ∈ interior, r k / (r (Fin.last m) - r k) :=
            Finset.prod_pos (fun k hk => div_pos (hint_pos k hk) (by linarith [hrm, hint_lt1 k hk]))
          positivity
        have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - 1) = -1 := by
          rw [← pow_add, show m + (m - 1) = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        have hEq1 : (2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)) * (r (Fin.last m))⁻¹ *
            ((-1 : ℝ) ^ (m - 1) * ∏ k ∈ interior, r k / (r (Fin.last m) - r k)) =
            (-1 : ℝ) ^ (m - 1) * ((2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)) *
              (r (Fin.last m))⁻¹ * ∏ k ∈ interior, r k / (r (Fin.last m) - r k)) := by ring
        rw [hEq1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos_A,
          ← mul_assoc, hsign, neg_one_mul]
      · have hj_in : j ∈ interior :=
          Finset.mem_erase.mpr ⟨hj0, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩⟩
        rw [hd_int j hj_in]
        -- Sign of ∏_{k ∈ interior.erase j} (-r k) / (r j - r k):
        -- There are (m - 2) factors of (-1) from numerator, and (m - 1 - j.val) negative factors (k > j) in denom!
        -- Total sign = (-1)^((m - 2) + (m - 1 - j.val)) = (-1)^(2m - 3 - j.val) = -(-1)^j.val!
        have hprod_sign : ∏ k ∈ interior.erase j, (-r k) / (r j - r k) =
            (-1 : ℝ) ^ (j.val + 1) * ∏ k ∈ interior.erase j, r k / |r j - r k| := by
          have hfac : ∀ k ∈ interior.erase j,
              (-r k) / (r j - r k) = (if k < j then (-1 : ℝ) else 1) * (r k / |r j - r k|) := by
            intro k hk
            have hne : k ≠ j := (Finset.mem_erase.mp hk).1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [ite_eq_left hlt, abs_of_pos (sub_pos.mpr (hstrict hlt))]; ring
            · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), one_mul, abs_of_neg (sub_neg.mpr (hstrict hgt))]
              rw [div_neg, neg_div]
          rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hcard : ((interior.erase j).filter (fun k => k < j)).card = j.val - 1 := by
            have hbij : ((interior.erase j).filter (fun k => k < j)).card =
                (Finset.Ioo 0 j.val).card := by
              apply Finset.card_bij (fun k _ => k.val)
              · intro k hk
                rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase] at hk
                have hk0 : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk.1.2.1 (Fin.ext h))
                exact Finset.mem_Ioo.mpr ⟨hk0, hk.2⟩
              · intro a _ b _ hab; exact Fin.ext hab
              · intro b hb
                rw [Finset.mem_Ioo] at hb
                have hblt : b < m + 1 := lt_trans hb.2 j.isLt
                refine ⟨⟨b, hblt⟩, ?_, rfl⟩
                rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                refine ⟨⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                  ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                   ⟨fun h => by have := congrArg Fin.val h; simp at this; have := j.isLt; omega,
                    Finset.mem_univ _⟩⟩⟩, hb.2⟩
            rw [hbij, Nat.card_Ioo]; omega
          rw [hcard]
          have hj_pos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          rw [show j.val + 1 = (j.val - 1) + 2 by omega, pow_add]; norm_num
        rw [hprod_sign]
        have hpos_B : 0 < (r (Fin.last m) / (r j - r (Fin.last m))) ^ 2 * (r j)⁻¹ *
            ∏ k ∈ interior.erase j, r k / |r j - r k| := by
          have h1 : 0 < (r (Fin.last m) / (r j - r (Fin.last m))) ^ 2 := by
            apply sq_pos_of_ne_zero
            exact div_ne_zero (by rw [hrm]; norm_num) (sub_ne_zero.mpr (ne_of_lt (by rw [hrm]; exact hint_lt1 j hj_in)))
          have h2 : 0 < (r j)⁻¹ := inv_pos.mpr (hint_pos j hj_in)
          have h3 : 0 < ∏ k ∈ interior.erase j, r k / |r j - r k| :=
            Finset.prod_pos (fun k hk => div_pos (hint_pos k (Finset.mem_erase.mp hk).2)
              (abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hstrict.injective h).symm))))
          positivity
        have hEq2 : (r (Fin.last m) / (r j - r (Fin.last m))) ^ 2 * (r j)⁻¹ *
            ((-1 : ℝ) ^ (j.val + 1) * ∏ k ∈ interior.erase j, r k / |r j - r k|) =
            (-1 : ℝ) ^ (j.val + 1) * ((r (Fin.last m) / (r j - r (Fin.last m))) ^ 2 * (r j)⁻¹ *
              ∏ k ∈ interior.erase j, r k / |r j - r k|) := by ring
        rw [hEq2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos_B,
          ← mul_assoc, ← pow_add, show j.val + (j.val + 1) = 2 * j.val + 1 by omega, pow_succ, pow_mul]
        norm_num
  rw [Finset.sum_congr rfl (fun j _ => hterm_neg j), Finset.sum_neg_distrib, hG'0] at hderiv0
  linarith

/-- **THEOREM (Double-Node Hermite Radial-Projection Bound — All `n ≥ 2`)**:
    For every `n = m + 1 ≥ 2`, every polynomial `Q : ℂ[X]` of `natDegree ≤ n` with
    `Q'(0) = 1` and `Q'(z_m) = 0`, every `R > 0`, and any `n` points `z : Fin n → ℂ` with
    `z 0 = 0`, `‖z j‖ = hermiteNode01 n j * R` (in particular `‖z_m‖ = R`), and
    `∀ j, ‖Q.eval (z j)‖ ≤ M`:
      `R / (2 * n^2 * cos^2(π / (2n))) ≤ M`! -/
theorem hermite_radial_projection_bound {m : ℕ} (hm : 1 ≤ m) {Q : ℂ[X]}
    (hdeg : Q.natDegree ≤ m + 1) (hQ'0 : (derivative Q).eval 0 = 1)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {z : Fin (m + 1) → ℂ} (hz0 : z 0 = 0)
    (hnorm : ∀ j : Fin (m + 1), ‖z j‖ = hermiteNode01 (m + 1) j * R)
    (hcrit : (derivative Q).eval (z (Fin.last m)) = 0)
    (hbound : ∀ j : Fin (m + 1), ‖Q.eval (z j)‖ ≤ M) :
    R / (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2) ≤ M := by
  set r := hermiteNode01 (m + 1)
  have hstrict : StrictMono r := hermiteNode01_strictMono (by omega)
  have hr0 : r 0 = 0 := hermiteNode01_zero (by omega)
  have hrm : r (Fin.last m) = 1 := hermiteNode01_last hm
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 := congrArg norm hij
    rw [hnorm i, hnorm j] at h1
    exact hstrict.injective (mul_right_cancel₀ (ne_of_gt hR) h1)
  -- Apply hermite_interp_eq to Q and differentiate at 0!
  have hinterp := hermite_interp_eq hinj hdeg hcrit
  have hderiv0 : (1 : ℂ) = ∑ j : Fin (m + 1), Q.eval (z j) * (derivative (hermiteBasis z j)).eval 0 := by
    rw [← hQ'0]
    conv_lhs => rw [hinterp]
    rw [map_sum]
    change (Polynomial.evalRingHom (0 : ℂ)) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
    simp
  -- Pointwise reverse-triangle-inequality dominance:
  -- ‖(derivative (hermiteBasis z j)).eval 0‖ ≤ |(derivative (hermiteBasis r j)).eval 0| / R!
  rcases deriv_hermiteBasis_at_zero hm hinj hz0 with ⟨hzc0, hzc_int, hzc_last⟩
  rcases deriv_hermiteBasis_at_zero hm hstrict.injective hr0 with ⟨hrc0, hrc_int, hrc_last⟩
  set interior : Finset (Fin (m + 1)) := (Finset.univ.erase (Fin.last m)).erase 0
  have hint_pos : ∀ k ∈ interior, 0 < r k := fun k hk => by
    have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [← hr0]; exact hstrict (lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hne))
  have hint_lt1 : ∀ k ∈ interior, r k < 1 := fun k hk => by
    have hne : k ≠ Fin.last m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [← hrm]; exact hstrict (lt_of_le_of_ne (Fin.le_last k) hne)
  have hsep : ∀ j k : Fin (m + 1), |r j - r k| * R ≤ ‖z j - z k‖ := by
    intro j k
    have h1 := abs_norm_sub_norm_le (z j) (z k)
    rw [hnorm j, hnorm k, ← sub_mul, abs_mul, abs_of_pos hR] at h1
    exact h1
  have hdom : ∀ j : Fin (m + 1),
      ‖(derivative (hermiteBasis z j)).eval 0‖ ≤ |(derivative (hermiteBasis r j)).eval 0| / R := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [hzc0, hrc0, norm_neg, abs_neg]
      have hpos : 0 < 2 * (r (Fin.last m))⁻¹ + ∑ k ∈ interior, (r k)⁻¹ := by
        have h1 : 0 < 2 * (r (Fin.last m))⁻¹ := by rw [hrm]; norm_num
        have h2 : 0 ≤ ∑ k ∈ interior, (r k)⁻¹ := Finset.sum_nonneg (fun k hk => le_of_lt (inv_pos.mpr (hint_pos k hk)))
        linarith
      rw [abs_of_pos hpos]
      calc ‖2 * (z (Fin.last m))⁻¹ + ∑ k ∈ interior, (z k)⁻¹‖
          ≤ ‖2 * (z (Fin.last m))⁻¹‖ + ‖∑ k ∈ interior, (z k)⁻¹‖ := norm_add_le _ _
        _ ≤ 2 * (r (Fin.last m) * R)⁻¹ + ∑ k ∈ interior, (r k * R)⁻¹ := by
            have h1 : ‖2 * (z (Fin.last m))⁻¹‖ = 2 * (r (Fin.last m) * R)⁻¹ := by
              rw [norm_mul, norm_inv, hnorm (Fin.last m)]; norm_num
            have h2 : ‖∑ k ∈ interior, (z k)⁻¹‖ ≤ ∑ k ∈ interior, (r k * R)⁻¹ := by
              calc ‖∑ k ∈ interior, (z k)⁻¹‖ ≤ ∑ k ∈ interior, ‖(z k)⁻¹‖ := norm_sum_le _ _
                _ = ∑ k ∈ interior, (r k * R)⁻¹ := Finset.sum_congr rfl (fun k _ => by rw [norm_inv, hnorm k])
            linarith
        _ = (2 * (r (Fin.last m))⁻¹ + ∑ k ∈ interior, (r k)⁻¹) / R := by
            rw [mul_inv, add_div, Finset.sum_div]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro k _; rw [mul_inv, div_eq_mul_inv]
    · by_cases hjm : j = Fin.last m
      · subst hjm
        rw [hzc_last, hrc_last, norm_mul, norm_mul, norm_inv, norm_prod,
          abs_mul, abs_mul, abs_inv, Finset.abs_prod]
        have h1 : ‖2 + ∑ k ∈ interior, z (Fin.last m) / (z (Fin.last m) - z k)‖ ≤
            |2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)| := by
          have hpos : 0 < 2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k) := by
            have hs : 0 ≤ ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k) :=
              Finset.sum_nonneg (fun k hk => div_nonneg (by rw [hrm]; norm_num) (by linarith [hrm, hint_lt1 k hk]))
            linarith
          rw [abs_of_pos hpos]
          calc ‖2 + ∑ k ∈ interior, z (Fin.last m) / (z (Fin.last m) - z k)‖
              ≤ ‖(2 : ℂ)‖ + ‖∑ k ∈ interior, z (Fin.last m) / (z (Fin.last m) - z k)‖ := norm_add_le _ _
            _ ≤ 2 + ∑ k ∈ interior, ‖z (Fin.last m) / (z (Fin.last m) - z k)‖ := by
                have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
                linarith [norm_sum_le interior (fun k => z (Fin.last m) / (z (Fin.last m) - z k))]
            _ ≤ 2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k) := by
                gcongr with k hk
                rw [norm_div, hnorm (Fin.last m)]
                have hsub_pos : 0 < r (Fin.last m) - r k := by linarith [hrm, hint_lt1 k hk]
                have hs := hsep (Fin.last m) k
                rw [abs_of_pos hsub_pos] at hs
                calc r (Fin.last m) * R / ‖z (Fin.last m) - z k‖
                    ≤ r (Fin.last m) * R / ((r (Fin.last m) - r k) * R) :=
                      div_le_div_of_nonneg_left (by rw [hrm]; positivity) (mul_pos hsub_pos hR) hs
                  _ = r (Fin.last m) / (r (Fin.last m) - r k) := by field_simp [ne_of_gt hR, ne_of_gt hsub_pos]
        have h2 : ‖z (Fin.last m)‖⁻¹ = |r (Fin.last m)|⁻¹ / R := by
          rw [hnorm (Fin.last m), hrm, abs_one, one_mul, inv_one, one_div]
        have h3 : ∏ k ∈ interior, ‖(-z k) / (z (Fin.last m) - z k)‖ ≤
            ∏ k ∈ interior, |(-r k) / (r (Fin.last m) - r k)| := by
          apply finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _)
          intro k hk
          rw [norm_div, norm_neg, hnorm k, abs_div, abs_neg, abs_of_pos (hint_pos k hk)]
          have hsub_pos : 0 < r (Fin.last m) - r k := by linarith [hrm, hint_lt1 k hk]
          have hs := hsep (Fin.last m) k
          rw [abs_of_pos hsub_pos] at hs ⊢
          calc r k * R / ‖z (Fin.last m) - z k‖
              ≤ r k * R / ((r (Fin.last m) - r k) * R) :=
                div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (hint_pos k hk)) (le_of_lt hR))
                  (mul_pos hsub_pos hR) hs
            _ = r k / (r (Fin.last m) - r k) := by field_simp [ne_of_gt hR, ne_of_gt hsub_pos]
        rw [h2]
        have hmul1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |r (Fin.last m)|⁻¹ / R)
        have hmul2 := mul_le_mul hmul1 h3 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        calc ‖2 + ∑ k ∈ interior, z (Fin.last m) / (z (Fin.last m) - z k)‖ * (|r (Fin.last m)|⁻¹ / R) *
              ∏ k ∈ interior, ‖(-z k) / (z (Fin.last m) - z k)‖
            ≤ |2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)| * (|r (Fin.last m)|⁻¹ / R) *
              ∏ k ∈ interior, |(-r k) / (r (Fin.last m) - r k)| := hmul2
          _ = |2 + ∑ k ∈ interior, r (Fin.last m) / (r (Fin.last m) - r k)| * |r (Fin.last m)|⁻¹ *
              (∏ k ∈ interior, |(-r k) / (r (Fin.last m) - r k)|) / R := by ring
      · have hj_in : j ∈ interior :=
          Finset.mem_erase.mpr ⟨hj0, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩⟩
        rw [hzc_int j hj_in, hrc_int j hj_in, norm_mul, norm_mul, norm_pow, norm_div, norm_inv,
          norm_prod, abs_mul, abs_mul, abs_pow, abs_div, abs_inv, Finset.abs_prod]
        have h1 : (‖z (Fin.last m)‖ / ‖z j - z (Fin.last m)‖) ^ 2 ≤
            (|r (Fin.last m)| / |r j - r (Fin.last m)|) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          rw [hnorm (Fin.last m), abs_of_pos (by rw [hrm]; norm_num)]
          have hne_sub : 0 < |r j - r (Fin.last m)| :=
            abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (by rw [hrm]; exact hint_lt1 j hj_in)))
          calc r (Fin.last m) * R / ‖z j - z (Fin.last m)‖
              ≤ r (Fin.last m) * R / (|r j - r (Fin.last m)| * R) :=
                div_le_div_of_nonneg_left (by rw [hrm]; positivity) (mul_pos hne_sub hR) (hsep j (Fin.last m))
            _ = r (Fin.last m) / |r j - r (Fin.last m)| := by field_simp [ne_of_gt hR, ne_of_gt hne_sub]
        have h2 : ‖z j‖⁻¹ = |r j|⁻¹ / R := by
          rw [hnorm j, abs_of_pos (hint_pos j hj_in), mul_inv, div_eq_mul_inv]
        have h3 : ∏ k ∈ interior.erase j, ‖(-z k) / (z j - z k)‖ ≤
            ∏ k ∈ interior.erase j, |(-r k) / (r j - r k)| := by
          apply finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _)
          intro k hk
          rw [norm_div, norm_neg, hnorm k, abs_div, abs_neg,
            abs_of_pos (hint_pos k (Finset.mem_erase.mp hk).2)]
          have hne_sub : 0 < |r j - r k| :=
            abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hstrict.injective h).symm))
          calc r k * R / ‖z j - z k‖
              ≤ r k * R / (|r j - r k| * R) :=
                div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (hint_pos k (Finset.mem_erase.mp hk).2))
                  (le_of_lt hR)) (mul_pos hne_sub hR) (hsep j k)
            _ = r k / |r j - r k| := by field_simp [ne_of_gt hR, ne_of_gt hne_sub]
        rw [h2]
        have hmul1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |r j|⁻¹ / R)
        have hmul2 := mul_le_mul hmul1 h3 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        calc (‖z (Fin.last m)‖ / ‖z j - z (Fin.last m)‖) ^ 2 * (|r j|⁻¹ / R) *
              ∏ k ∈ interior.erase j, ‖(-z k) / (z j - z k)‖
            ≤ (|r (Fin.last m)| / |r j - r (Fin.last m)|) ^ 2 * (|r j|⁻¹ / R) *
              ∏ k ∈ interior.erase j, |(-r k) / (r j - r k)| := hmul2
          _ = (|r (Fin.last m)| / |r j - r (Fin.last m)|) ^ 2 * |r j|⁻¹ *
              (∏ k ∈ interior.erase j, |(-r k) / (r j - r k)|) / R := by ring
  -- Combine into 1 ≤ (M / R) * 2 * (m + 1)^2 * cos^2(π / (2(m+1)))!
  have h1_le : (1 : ℝ) ≤
      (M / R) * (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2) := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ j : Fin (m + 1), Q.eval (z j) * (derivative (hermiteBasis z j)).eval 0‖ := by rw [← hderiv0]
      _ ≤ ∑ j : Fin (m + 1), ‖Q.eval (z j) * (derivative (hermiteBasis z j)).eval 0‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (m + 1), M * (|(derivative (hermiteBasis r j)).eval 0| / R) := by
          apply Finset.sum_le_sum; intro j _
          rw [norm_mul]
          exact mul_le_mul (hbound j) (hdom j) (norm_nonneg _) hM
      _ = (M / R) * ∑ j : Fin (m + 1), |(derivative (hermiteBasis r j)).eval 0| := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = (M / R) * (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2) := by
          rw [hermiteNode01_deriv_abs_sum hm]
  have hden_pos : 0 < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2 := by
    have hcos := cos_pi_div_two_n_pos (by omega : 2 ≤ m + 1)
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right h1_le (le_of_lt hR)
  rw [one_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hR)] at hmul
  linarith


end GoldbachTangOddReduction
