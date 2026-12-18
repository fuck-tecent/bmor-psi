import Mathlib
import Conjectures.ArxivProblems.MagicStateRank.EuclideanPrice
import Conjectures.ArxivProblems.MagicStateRank.StabilizerCore
import Conjectures.ArxivProblems.MagicStateRank.TripartiteBound
import Conjectures.ArxivProblems.MagicStateRank.WitnessLowerBound

/-!
# Super-Polynomial Lower Bound on Exact Stabilizer Rank of Magic States

Proves `Conjectures.ArxivProblems.MagicStateRank` by combining:
1. `StabilizerCore`: explicit linear reduction `liftTtoPsi 32 m` mapping `T^{⊗ 128 m}`
   to `2^{32 m} • Ψ_{32}^{⊗ m}` while preserving stabilizer states.
2. `EuclideanPrice`: unconditional planar Euclidean spectral log-price `q` with
   `q.d = dist` and triangle width bound `q.width ![A, B, C] ≤ 3 / 2`.
3. `TripartiteBound`: tripartite stabilizer upper bound `q(f) ≤ (a + b + c) / 2` on a
   unit equilateral triangle.
4. `WitnessLowerBound`: witness lower bound `q(Ψ_{32}) ≥ 259 / 4` on at least one of
   the two reflected unit equilateral triangles.

Together these yield `2 ^ ((n / 128) / 6) ≤ r`, which beats `C * n ^ d` for all
sufficiently large `n`.
-/

noncomputable section

namespace MagicStateRank

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped BigOperators

/-- Equivalence `(Unit ⊕ Fin 32) ≃ Fin 33`. -/
private def unitSumFin32Equiv : (Unit ⊕ Fin 32) ≃ Fin 33 where
  toFun
    | Sum.inl () => 0
    | Sum.inr j => j.succ
  invFun i := Fin.cases (Sum.inl ()) Sum.inr i
  left_inv x := by rcases x with ⟨⟩ | j <;> simp
  right_inv i := by refine Fin.cases (by simp) (fun j => by simp) i

/-- Equivalence `(Fin 32 ⊕ Fin 32) ≃ Fin 64`. -/
private def fin32SumFin32Equiv : (Fin 32 ⊕ Fin 32) ≃ Fin 64 := finSumFinEquiv

/-- Reindexing `m` copies of `PsiIdx 32` into `TriIdx (m * 33) (m * 32) (m * 64)`. -/
private def psiPowTriEquiv (m : ℕ) :
    (Fin m × PsiIdx 32) ≃ TriIdx (m * 33) (m * 32) (m * 64) where
  toFun p :=
    match p.2 with
    | Sum.inl a => Sum.inl (finProdFinEquiv (p.1, unitSumFin32Equiv a))
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl (finProdFinEquiv (p.1, b)))
    | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr (finProdFinEquiv (p.1, fin32SumFin32Equiv c)))
  invFun x :=
    match x with
    | Sum.inl i =>
      let q := finProdFinEquiv.symm i
      (q.1, Sum.inl (unitSumFin32Equiv.symm q.2))
    | Sum.inr (Sum.inl j) =>
      let q := finProdFinEquiv.symm j
      (q.1, Sum.inr (Sum.inl q.2))
    | Sum.inr (Sum.inr k) =>
      let q := finProdFinEquiv.symm k
      (q.1, Sum.inr (Sum.inr (fin32SumFin32Equiv.symm q.2)))
  left_inv p := by
    rcases p with ⟨r, a | (b | c)⟩ <;> simp
  right_inv x := by
    rcases x with i | (j | k) <;>
      simp only [Equiv.apply_symm_apply, Prod.mk.eta]

private lemma psiPowTriEquiv_site (A B C : Plane) (m : ℕ) (p : Fin m × PsiIdx 32) :
    psiSite A B C p.2 = triSite A B C (psiPowTriEquiv m p) := by
  rcases p with ⟨r, a | (b | c)⟩ <;> rfl

/-- Layout on `Fin m × PsiIdx 32 → ZMod 2` placing each copy's `(A, B, C)` registers at `(A, B, C)`. -/
private def psiPowLayout (A B C : Plane) (m : ℕ) : Layout Plane (Fin m × PsiIdx 32 → ZMod 2) :=
  Layout.pi (fun p => Layout.atom (psiSite A B C p.2) (ZMod 2))

private lemma psiPowLayout_supp (A B C : Plane) (m : ℕ) :
    (psiPowLayout A B C m).supp ⊆ Set.range ![A, B, C] := by
  refine (Layout.supp_pi _).trans (Set.iUnion_subset fun p => ?_)
  refine (Layout.supp_atom (psiSite A B C p.2) (ZMod 2)).trans (Set.singleton_subset_iff.mpr ?_)
  rcases p.2 with a | (b | c)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Elementary bound `q ^ 2 < 2 ^ q` for `q ≥ 5`. -/
private lemma sq_lt_two_pow {q : ℕ} (hq : 5 ≤ q) : q ^ 2 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    nlinarith

/-- Exponential beats polynomial: `C * n ^ d < 2 ^ ((n / 128) / 6)` for all large `n`. -/
private lemma poly_lt_exp_div (d C : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * n ^ d < 2 ^ ((n / 128) / 6) := by
  let Q : ℕ := max 5 (2 * (768 * (d + 2)) + C + 1)
  refine ⟨768 * (d + 1) * Q, fun n hn => ?_⟩
  have hdiv : (n / 128) / 6 = n / 768 := by
    rw [Nat.div_div_eq_div_mul]
  rw [hdiv]
  set k := n / 768
  set q := k / (d + 1)
  have hk_ge : (d + 1) * Q ≤ k := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 768)]
    linarith
  have hq_ge : Q ≤ q := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos d)]
    linarith
  have hq5 : 5 ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq_big : 2 * (768 * (d + 2)) + C + 1 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hsq : q ^ 2 < 2 ^ q := sq_lt_two_pow hq5
  have hn_lt : n < 2 ^ q := by
    have h1 : n < 768 * (k + 1) := by
      simpa [k] using Nat.lt_mul_div_succ n (by norm_num : 0 < 768)
    have h2 : k < (d + 1) * (q + 1) := by
      simpa [q] using Nat.lt_mul_div_succ k (Nat.succ_pos d)
    have h3 : n < 768 * ((d + 1) * (q + 1)) := by
      have : k + 1 ≤ (d + 1) * (q + 1) := h2
      nlinarith
    have h4 : 768 * ((d + 1) * (q + 1)) ≤ q ^ 2 := by
      have hq1 : q + 1 ≤ 2 * q := by linarith
      have h768 : 768 * ((d + 1) * (q + 1)) ≤ (768 * (d + 2)) * (2 * q) := by nlinarith
      have hmul : (2 * (768 * (d + 2))) * q ≤ q * q := Nat.mul_le_mul_right q (by linarith)
      nlinarith
    linarith
  have hC_lt : C < 2 ^ q := by
    have : C < q := by omega
    have : q ≤ q ^ 2 := by nlinarith
    omega
  have hprod : C * n ^ d < (2 ^ q) ^ (d + 1) := by
    rw [pow_succ']
    have hnd : n ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hn_lt.le d
    have hpos : 0 < (2 ^ q) ^ d := pow_pos (pow_pos (by norm_num) q) d
    calc
      C * n ^ d ≤ C * (2 ^ q) ^ d := Nat.mul_le_mul_left C hnd
      _ < 2 ^ q * (2 ^ q) ^ d := Nat.mul_lt_mul_of_pos_right hC_lt hpos
  have hexp : q * (d + 1) ≤ k := by
    simpa [mul_comm] using Nat.mul_div_le k (d + 1)
  have hpow_le : (2 ^ q) ^ (d + 1) ≤ 2 ^ k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact lt_of_lt_of_le hprod hpow_le

open Classical in
/-- Core exponential stabilizer-rank lower bound: any `r`-term stabilizer decomposition of
`Tstate (Fin n)` satisfies `2 ^ ((n / 128) / 6) ≤ r`. -/
private theorem magic_state_rank_exp_bound (n r : ℕ)
    (c : Fin r → ℂ) (U : Fin r → Submodule (ZMod 2) (Fin n → ZMod 2))
    (t l : Fin r → (Fin n → ZMod 2)) (qm : Fin r → Matrix (Fin n) (Fin n) (ZMod 2))
    (hdecomp : ∀ x : Fin n → ZMod 2,
      Complex.exp (Real.pi * Complex.I / 4) ^ (∑ i, (x i).val) =
      ∑ j : Fin r, c j * (if x - t j ∈ U j then
        Complex.I ^ (∑ i, l j i * x i).val *
        (-1 : ℂ) ^ (∑ i, ∑ k, qm j i k * x i * x k).val else 0)) :
    2 ^ ((n / 128) / 6) ≤ r := by
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have h0 := hdecomp 0
    simp at h0
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  set m : ℕ := n / 128
  have hm_le : 4 * 32 * m ≤ n := by
    have := Nat.mul_div_le n 128
    omega
  obtain ⟨ι, hιT, hιStab⟩ := restrict_T_to_block hm_le
  let f : Fin r → (Fin n → ZMod 2) → ℂ := fun j x => c j * stabEvalOn (U j) (t j) (l j) (qm j) x
  have hf_stab : ∀ j, IsStabOn (f j) := fun j => ⟨c j, U j, t j, l j, qm j, rfl⟩
  have hT_eq : Tstate (Fin m × Fin 32 × Fin 4) = ∑ j : Fin r, fun u => f j (ι u) := by
    funext u
    rw [← hιT u]
    simpa [Tstate, f, stabEvalOn, Finset.sum_apply] using hdecomp (ι u)
  let h : Fin r → (Fin m × PsiIdx 32 → ZMod 2) → ℂ :=
    fun j => liftTtoPsi 32 m (fun u => f j (ι u))
  have hh_stab : ∀ j, IsStabOn (h j) := fun j => liftTtoPsi_isStab 32 m (hιStab (f j) (hf_stab j))
  have hh_sum : (∑ j : Fin r, h j) =
      fun z => (2 : ℂ) ^ (m * 32) * ∏ s : Fin m, PsiTensor 32 (fun idx => z (s, idx)) := by
    funext z
    have h1 := liftTtoPsi_sum 32 m (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℂ))
      (fun j u => f j (ι u)) z
    simp only [one_mul] at h1
    have hsum_fn : (fun u => ∑ j : Fin r, f j (ι u)) = Tstate (Fin m × Fin 32 × Fin 4) := by
      funext u
      have := congrFun hT_eq u
      simpa [Finset.sum_apply] using this.symm
    rw [hsum_fn, liftTtoPsi_Tstate 32 m] at h1
    simpa [h, Finset.sum_apply] using h1.symm
  -- Instantiate planar Euclidean spectral log-price `q` and winning equilateral triangle `(A, B, C)`.
  obtain ⟨q, hq⟩ := exists_plane_price
  obtain ⟨A, B, C, hAB, hBC, hCA, hpsi_ge⟩ := exists_triangle_psi32_price_ge q hq
  -- Summation bound on `∑ j, h j`:
  obtain ⟨j₀, hj₀⟩ := q.summation (psiPowLayout A B C m) h ![A, B, C] (psiPowLayout_supp A B C m)
  -- Lower bound on LHS = `q(2^(32m) • Ψ_{32}^{⊗ m}) = m * q(Ψ_{32}) ≥ m * 259/4`:
  have hlhs : (m : ℝ) * (259 / 4 : ℝ) ≤ q (Raw.of (psiPowLayout A B C m) (∑ j, h j)).obj := by
    rw [hh_sum]
    have h2ne : (2 : ℂ) ^ (m * 32) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [price_smul_eq q (psiPowLayout A B C m) h2ne]
    let ePow : (Fin m × PsiIdx 32 → ZMod 2) ≃ (Fin m → (PsiIdx 32 → ZMod 2)) :=
      { toFun := fun z s idx => z (s, idx)
        invFun := fun y p => y p.1 p.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hobj_pow : (Raw.of (psiPowLayout A B C m)
          (fun z => ∏ s : Fin m, PsiTensor 32 (fun idx => z (s, idx)))).obj =
        (Raw.of ((psiLayout A B C 32).pow m) (tpow (PsiTensor 32) m)).obj := by
      refine raw_obj_equiv ePow ?_ (fun _ => rfl)
      intro s x y
      simp only [psiPowLayout, psiLayout, Layout.pow, Layout.rel_pi, Layout.rel_atom, ePow,
        Equiv.coe_fn_mk]
      exact ⟨fun h r idx hs => h (r, idx) hs, fun h p hs => h p.1 p.2 hs⟩
    rw [hobj_pow, price_tpow]
    exact mul_le_mul_of_nonneg_left hpsi_ge (Nat.cast_nonneg m)
  -- Upper bound on RHS term 1 = `q(h j₀) ≤ m * 129/2 = m * 258/4`:
  have hrhs1 : q (Raw.of (psiPowLayout A B C m) (h j₀)).obj ≤ (m : ℝ) * (258 / 4 : ℝ) := by
    let eIdx := psiPowTriEquiv m
    let g : (TriIdx (m * 33) (m * 32) (m * 64) → ZMod 2) → ℂ := fun u => h j₀ (u ∘ eIdx)
    let eState : (Fin m × PsiIdx 32 → ZMod 2) ≃ (TriIdx (m * 33) (m * 32) (m * 64) → ZMod 2) :=
      { toFun := fun z u => z (eIdx.symm u)
        invFun := fun u p => u (eIdx p)
        left_inv := fun z => by funext p; simp
        right_inv := fun u => by funext i; simp }
    have hobj_tri : (Raw.of (psiPowLayout A B C m) (h j₀)).obj =
        (Raw.of (triLayout A B C (m * 33) (m * 32) (m * 64)) g).obj := by
      refine raw_obj_equiv eState ?_ ?_
      · intro s x y
        simp only [psiPowLayout, triLayout, Layout.rel_pi, Layout.rel_atom, eState, Equiv.coe_fn_mk]
        constructor
        · intro hrel i hs
          exact hrel (eIdx.symm i) (by rw [psiPowTriEquiv_site A B C m, Equiv.apply_symm_apply]; exact hs)
        · intro hrel p hs
          simpa using hrel (eIdx p) (by rw [← psiPowTriEquiv_site A B C m]; exact hs)
      · intro z
        simp only [g, eState, Equiv.coe_fn_mk]
        congr 1
        funext p
        simp
    have hg_stab : IsStabOn g := by
      let Lmap : (TriIdx (m * 33) (m * 32) (m * 64) → ZMod 2) →ₗ[ZMod 2] (Fin m × PsiIdx 32 → ZMod 2) :=
        { toFun := fun u => u ∘ eIdx
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      simpa [g, Lmap] using (hh_stab j₀).comp_affine Lmap 0
    have htri := tripartite_stab_price_le q hq A B C hAB hBC hCA hg_stab
    rw [hobj_tri]
    have hcast : ((m * 33 + m * 32 + m * 64 : ℕ) : ℝ) / 2 = (m : ℝ) * (258 / 4 : ℝ) := by
      push_cast; ring
    rwa [hcast] at htri
  -- Upper bound on RHS term 2 = `q.width ![A, B, C] * bits (Fin r) ≤ (3 / 2) * logb 2 r`:
  have hw : q.width ![A, B, C] ≤ 3 / 2 := by
    have htw := triangle_width_le q hq A B C
    rw [hAB, hBC, hCA] at htw
    linarith
  have hbits_r : bits (Fin r) = Real.logb 2 (r : ℝ) := by
    simp [bits, Nat.card_eq_fintype_card]
  have hlog_nonneg : 0 ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr_pos)
  have hgap : (m : ℝ) / 6 ≤ Real.logb 2 (r : ℝ) := by
    have hmul : q.width ![A, B, C] * bits (Fin r) ≤ (3 / 2 : ℝ) * Real.logb 2 (r : ℝ) := by
      rw [hbits_r]
      exact mul_le_mul_of_nonneg_right hw hlog_nonneg
    linarith
  have hnat_le : ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) / 6 := by
    have h6 : 6 * (m / 6) ≤ m := Nat.mul_div_le m 6
    have h6r : (6 : ℝ) * ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h6
    linarith
  have hpow_real : ((2 ^ (m / 6) : ℕ) : ℝ) ≤ (r : ℝ) := by
    have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    calc
      ((2 ^ (m / 6) : ℕ) : ℝ) = (2 : ℝ) ^ ((m / 6 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hnat_le.trans hgap)
      _ = (r : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hr_pos_real
  exact_mod_cast hpow_real

end MagicStateRank

theorem Conjectures.ArxivProblems.MagicStateRank : (by
  classical
  exact
    ∀ d C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, let V := Fin n → ZMod 2
    ∀ (c : Fin r → ℂ) (U : Fin r → Submodule (ZMod 2) V) (t l : Fin r → V) (q : Fin r → Matrix (Fin n) (Fin n) (ZMod 2)), (∀ x : V, Complex.exp (Real.pi * Complex.I / 4) ^ (∑ i, (x i).val) = ∑ j, c j * (if x-t j ∈ U j then Complex.I ^ (∑ i, l j i * x i).val * (-1 : ℂ) ^ (∑ i, ∑ k, q j i k*x i*x k).val else 0)) → C*n^d < r) := by
  intro d C
  obtain ⟨N, hN⟩ := MagicStateRank.poly_lt_exp_div d C
  refine ⟨N, fun n hn r c U t l q hdecomp => ?_⟩
  exact lt_of_lt_of_le (hN n hn) (MagicStateRank.magic_state_rank_exp_bound n r c U t l q hdecomp)
