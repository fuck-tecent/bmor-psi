import Mathlib
import Conjectures.BenGreen.U4Reflection
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.U4Transfer
import Conjectures.BenGreen.U4Transfer.U4ParamBounds
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
import Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

/-!
# Steps 1 to 3 Bridge Discharging `U4Steps1to4Bridge.Steps1to3Hyp`

Implements Blueprint Sections 5.2 and 5.4 (D01-D02, C01-C03) on top of `Steps1to3Reflect`:
- Section 1 (D01-D02): exact U4-to-U3 centered-derivative average identity, Markov extraction
  of `H1`, and polarization of degree-2 polynomials from `HQuadHyp` into symmetric `M h` and `b_vec h`.
- Section 2 (C01-C03): `J`-step greedy affine covering for each midpoint `m`, Markov bad-pair
  filtering for `H'`, 4th-power Jensen + kernel rank-nullity extraction of `low_rank_quads`,
  and final theorem `steps1to3_bridge : Steps1to3Hyp p`.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace Conjectures.BenGreen.U4Transfer.Steps1to3Bridge

noncomputable section

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.MatrixExact (MatSpace)
open Conjectures.BenGreen.U4Transfer.U4ParamBounds
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

/-! ## Section 1: Step 1 — Centered-Derivative U4-to-U3 Average & Quadratic Extraction (D01-D02) -/

/-- Multiplicative 4th derivative matching `Steps1to3Hyp`. -/
def deriv4 {p n : ℕ} (f : VSpace p n → ℂ) (h : Fin 4 → VSpace p n) (x : VSpace p n) : ℂ :=
  (List.ofFn h).foldr (fun u g y => g y * star (g (y + u))) f x

/-- Real part of the normalized U3 average of `g`. -/
noncomputable def u3Avg {p n : ℕ} [Fact p.Prime] (g : VSpace p n → ℂ) : ℝ :=
  ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ *
    ∑ x : VSpace p n, ∑ h : Fin (2 + 1) → VSpace p n, deriv3 g h x).re

lemma deriv3_norm_le_one {p n : ℕ} {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : Fin 3 → VSpace p n) (x : VSpace p n) :
    ‖deriv3 g h x‖ ≤ 1 := by
  rw [deriv3_expand]
  have h1 : ∀ y, ‖star (g y)‖ ≤ 1 := fun y => by rw [norm_star]; exact hg y
  simp only [norm_mul, norm_star]
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b _ ha hb0 hb =>
    mul_le_one₀ ha hb0 hb
  repeat' first | exact hg _ | positivity | apply hle

lemma u3Avg_le_one {p n : ℕ} [Fact p.Prime] {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    u3Avg g ≤ 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have hN4pos : (0 : ℝ) < ((p : ℝ) ^ n) ^ 4 := pow_pos hNpos 4
  unfold u3Avg
  refine le_trans (Complex.re_le_norm _) ?_
  rw [norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_natCast]
  have hsum :
      ‖∑ x : VSpace p n, ∑ h : Fin 3 → VSpace p n, deriv3 g h x‖ ≤ ((p : ℝ) ^ n) ^ 4 := by
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ x : VSpace p n, ‖∑ h : Fin 3 → VSpace p n, deriv3 g h x‖
          ≤ ∑ x : VSpace p n, ∑ h : Fin 3 → VSpace p n, ‖deriv3 g h x‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _x : VSpace p n, ∑ _h : Fin 3 → VSpace p n, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => deriv3_norm_le_one hg h x
      _ = ((p : ℝ) ^ n) ^ 4 := by
            simp [VSpace, ZMod.card]
            ring
  have hinv : (((p : ℝ) ^ n) ^ 4)⁻¹ * ((p : ℝ) ^ n) ^ 4 = 1 := inv_mul_cancel₀ (ne_of_gt hN4pos)
  calc
    (((p : ℝ) ^ n) ^ (2 + 2 : ℕ))⁻¹ * ‖∑ x : VSpace p n, ∑ h : Fin 3 → VSpace p n, deriv3 g h x‖
        ≤ (((p : ℝ) ^ n) ^ 4)⁻¹ * ((p : ℝ) ^ n) ^ 4 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := hinv

lemma deriv4_eq_deriv3_inner {p n : ℕ} (f : VSpace p n → ℂ)
    (h : Fin 3 → VSpace p n) (u x : VSpace p n) :
    deriv4 f (Fin.snoc h u) x = deriv3 (fun y => f y * star (f (y + u))) h x := by
  unfold deriv4 deriv3
  have hlist : List.ofFn (Fin.snoc h u) = List.ofFn h ++ [u] := by
    rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
    simp only [Fin.snoc_castSucc]
  rw [hlist, List.foldr_append]
  rfl

lemma deriv3_star_shift {p n : ℕ} (g : VSpace p n → ℂ) (s : VSpace p n)
    (h : Fin 3 → VSpace p n) (x : VSpace p n) :
    deriv3 (fun y => star (g (y + s))) h x = star (deriv3 g h (x + s)) := by
  rw [deriv3_expand, deriv3_expand]
  simp only [star_mul', star_star]
  have h1 : x + h 2 + s = x + s + h 2 := by abel
  have h2 : x + h 1 + s = x + s + h 1 := by abel
  have h3 : x + h 1 + h 2 + s = x + s + h 1 + h 2 := by abel
  have h4 : x + h 0 + s = x + s + h 0 := by abel
  have h5 : x + h 0 + h 2 + s = x + s + h 0 + h 2 := by abel
  have h6 : x + h 0 + h 1 + s = x + s + h 0 + h 1 := by abel
  have h7 : x + h 0 + h 1 + h 2 + s = x + s + h 0 + h 1 + h 2 := by abel
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- D01: Exact U4-to-U3 identity via centered derivatives `centeredDeriv f h`. -/
theorem avg_u3Avg_centeredDeriv_eq_u4 {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (f : VSpace p n → ℂ) :
    ((p : ℝ) ^ n)⁻¹ * ∑ h : VSpace p n, u3Avg (centeredDeriv f h) =
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : VSpace p n, ∑ h : Fin (3 + 1) → VSpace p n, deriv4 f h x).re := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  let e2 : VSpace p n ≃ VSpace p n :=
    { toFun := fun h => (2 : ZMod p) • h
      invFun := fun h => (2 : ZMod p)⁻¹ • h
      left_inv := fun h => by ext i; simp [smul_eq_mul, inv_mul_cancel_left₀ h2ne]
      right_inv := fun h => by ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ h2ne] }
  let eSnoc : (Fin 3 → VSpace p n) × VSpace p n ≃ (Fin 4 → VSpace p n) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun h => (Fin.init h, h (Fin.last 3))
      left_inv := fun ⟨h, u⟩ => by
        apply Prod.ext
        · exact Fin.init_snoc (α := fun _ : Fin 4 => VSpace p n) u h
        · exact Fin.snoc_last (α := fun _ : Fin 4 => VSpace p n) u h
      right_inv := fun h => Fin.snoc_init_self h }
  have hsum_eq :
      (∑ x : VSpace p n, ∑ h : Fin 4 → VSpace p n, deriv4 f h x) =
        ∑ h : VSpace p n, star (∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
          deriv3 (centeredDeriv f h) h' x) := by
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp eSnoc]
    rw [Fintype.sum_prod_type_right]
    rw [← Equiv.sum_comp e2]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hfn : (fun y : VSpace p n => f y * star (f (y + e2 h))) =
        (fun y : VSpace p n => star (centeredDeriv f h (y + h))) := by
      funext y
      unfold centeredDeriv
      rw [star_mul', star_star]
      have h1 : y + h + h = y + e2 h := by
        ext i; simp [e2, two_mul]; ring
      have h2 : y + h - h = y := by abel
      rw [h1, h2, mul_comm]
    simp only [eSnoc, Equiv.coe_fn_mk, deriv4_eq_deriv3_inner, hfn, deriv3_star_shift]
    rw [Finset.sum_comm, star_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_sum]
    rfl
  rw [hsum_eq]
  unfold u3Avg
  have hNreal : ∀ z : ℂ, (((p : ℂ) ^ n) ^ 5)⁻¹ * z =
      (((p : ℝ) ^ n : ℂ)⁻¹) * ((((p : ℂ) ^ n) ^ 4)⁻¹ * z) := by
    intro z; push_cast; ring
  have hre : ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
      ∑ h : VSpace p n, star (∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
        deriv3 (centeredDeriv f h) h' x)).re =
      ((p : ℝ) ^ n)⁻¹ * ∑ h : VSpace p n,
        ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ *
          ∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n, deriv3 (centeredDeriv f h) h' x).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hstar :
        ((((p : ℂ) ^ n) ^ 4)⁻¹ * star (∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
          deriv3 (centeredDeriv f h) h' x)).re =
        ((((p : ℂ) ^ n) ^ 4)⁻¹ * ∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
          deriv3 (centeredDeriv f h) h' x).re := by
      have h1 : (((p : ℂ) ^ n) ^ 4)⁻¹ * star (∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
          deriv3 (centeredDeriv f h) h' x) =
          star ((((p : ℂ) ^ n) ^ 4)⁻¹ * ∑ x : VSpace p n, ∑ h' : Fin 3 → VSpace p n,
            deriv3 (centeredDeriv f h) h' x) := by
        rw [star_mul', star_inv₀, star_pow, star_pow, Complex.star_def, Complex.conj_natCast]
      rw [h1, Complex.star_def, Complex.conj_re]
    change ((((p : ℂ) ^ n) ^ 5)⁻¹ * star _).re = _
    rw [hNreal, Complex.mul_re]
    have hcast : (((p : ℝ) ^ n : ℂ)⁻¹) = ((((p : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hstar]
  exact hre.symm

/-- Polarization of any degree `<= 2` polynomial `ψ : MvPolynomial (Fin n) (ZMod p)` into
    `dotV (M x) x / 2 + dotV b x + c0` with `M` symmetric. -/
lemma quad_poly_to_symm_mat_vec {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ψ : MvPolynomial (Fin n) (ZMod p)) (hdeg : ψ.totalDegree ≤ 2) :
    ∃ (M : MatSpace p n) (b : VSpace p n) (c0 : ZMod p),
      (∀ x y, dotV (M x) y = dotV (M y) x) ∧
      (∀ x, MvPolynomial.eval x ψ = dotV (M x) x / 2 + dotV b x + c0) := by
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  let Good := fun f : VSpace p n → ZMod p =>
    ∃ (M : MatSpace p n) (b : VSpace p n) (c : ZMod p),
      (∀ x y, dotV (M x) y = dotV (M y) x) ∧
      ∀ x, f x = dotV (M x) x / 2 + dotV b x + c
  have mono (s : Fin n →₀ ℕ) (hs : s ∈ ψ.support) :
      Good (fun x => MvPolynomial.eval x (MvPolynomial.monomial s (ψ.coeff s))) := by
    have hd : s.toMultiset.card ≤ 2 := by
      rw [Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree hs).trans hdeg
    let a := ψ.coeff s
    change Good (fun x => MvPolynomial.eval x (MvPolynomial.monomial s a))
    have he := Finsupp.toMultiset_toFinsupp s
    interval_cases h : s.toMultiset.card
    · rw [Multiset.card_eq_zero.mp h, Multiset.toFinsupp_zero] at he
      rw [← he]
      exact ⟨0, 0, a, by simp [dotV], by simp [dotV, MvPolynomial.monomial_zero']⟩
    · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp h
      rw [hi, Multiset.toFinsupp_singleton] at he
      rw [← he]
      exact ⟨0, Pi.single i a, 0, by simp [dotV], by
        simp [← MvPolynomial.C_mul_X_eq_monomial, dotV, Pi.single_apply, ite_mul]⟩
    · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp h
      have hsum : s.toMultiset = {i} + {j} := by rw [hij]; simp
      rw [hsum, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at he
      rw [← he]
      let T : MatSpace p n :=
        { toFun := fun x => Pi.single j (a * x i)
          map_add' := by
            intro x y
            ext k
            by_cases h : k = j <;> simp [h, mul_add]
          map_smul' := by
            intro r x
            ext k
            by_cases h : k = j <;> simp [h, mul_left_comm] }
      have ht (x : VSpace p n) : dotV (T x) x = a * x i * x j := by
        simp [dotV, T, Pi.single_apply, ite_mul]
      refine ⟨T + transposeLinear T, 0, 0, ?_, ?_⟩
      · intro x y
        simp only [LinearMap.add_apply, dotV_add_left, dotV_transposeLinear]
        ring
      · intro x
        simp only [MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_eq_monomial,
          pow_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, LinearMap.add_apply,
          dotV_add_left, dotV_transposeLinear, ht, show dotV 0 x = 0 by simp [dotV]]
        field_simp [h2ne]
        <;> ring
  have sums (S : Finset (Fin n →₀ ℕ)) (hS : S ⊆ ψ.support) :
      Good (fun x => ∑ s ∈ S, MvPolynomial.eval x (MvPolynomial.monomial s (ψ.coeff s))) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, by simp [dotV], by simp [dotV]⟩
    | @insert s S h ih =>
      obtain ⟨M,b,c,hm,ht⟩ := mono s (hS (Finset.mem_insert_self _ _))
      obtain ⟨P,d,e,hp',hu⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      refine ⟨M+P,b+d,c+e,?_,?_⟩
      · intro x y
        simp only [LinearMap.add_apply, dotV_add_left, hm x y, hp' x y]
      · intro x
        dsimp only at ht hu ⊢
        rw [Finset.sum_insert h, ht, hu, LinearMap.add_apply, dotV_add_left, dotV_add_left]
        ring
  have h := sums ψ.support (Finset.Subset.refl _)
  simp_rw [← map_sum, ← MvPolynomial.as_sum] at h
  exact h

/-- D02: Extract dense `H1` (`|H1| >= q1 * N`) and symmetric quadratic phases `(M h, b_vec h)`
    achieving correlation `>= t1_param A c δ` on `H1`. -/
lemma step1_extract_H1 {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQuad : HQuadHyp p A c)
    (f : VSpace p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hU4 : δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : VSpace p n, ∑ h : Fin (3 + 1) → VSpace p n, deriv4 f h x).re) :
    ∃ (H1 : Finset (VSpace p n))
      (M : VSpace p n → MatSpace p n)
      (b_vec : VSpace p n → VSpace p n),
      (∀ h x y, dotV (M h x) y = dotV (M h y) x) ∧
      q1_param δ * (p : ℝ) ^ n ≤ (H1.card : ℝ) ∧
      (∀ h ∈ H1,
        t1_param A c δ ≤
          ‖((p : ℂ) ^ n)⁻¹ *
            ∑ x : VSpace p n,
              centeredDeriv f h x *
                eChar p (-(dotV (M h x) x / 2 + dotV (b_vec h) x))‖) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  let H1 : Finset (VSpace p n) := Finset.univ.filter (fun h => q1_param δ ≤ u3Avg (centeredDeriv f h))
  have hH1_card : q1_param δ * (p : ℝ) ^ n ≤ (H1.card : ℝ) := by
    have havg : δ ^ (16 : ℕ) ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h : VSpace p n, u3Avg (centeredDeriv f h) := by
      rw [avg_u3Avg_centeredDeriv_eq_u4 hp f]
      simpa using hU4
    have hsum_le :
        ∑ h : VSpace p n, u3Avg (centeredDeriv f h) ≤
          (H1.card : ℝ) + ((p : ℝ) ^ n) * q1_param δ := by
      have hsplit :
          ∑ h : VSpace p n, u3Avg (centeredDeriv f h) =
            (∑ h ∈ H1, u3Avg (centeredDeriv f h)) +
            (∑ h ∈ Finset.univ \ H1, u3Avg (centeredDeriv f h)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit]
      have h1 : ∑ h ∈ H1, u3Avg (centeredDeriv f h) ≤ (H1.card : ℝ) := by
        calc
          ∑ h ∈ H1, u3Avg (centeredDeriv f h) ≤ ∑ _h ∈ H1, (1 : ℝ) :=
            Finset.sum_le_sum fun h _ => u3Avg_le_one (centeredDeriv_norm_le hf h)
          _ = (H1.card : ℝ) := by simp
      have h2 : ∑ h ∈ Finset.univ \ H1, u3Avg (centeredDeriv f h) ≤ ((p : ℝ) ^ n) * q1_param δ := by
        calc
          ∑ h ∈ Finset.univ \ H1, u3Avg (centeredDeriv f h)
              ≤ ∑ _h ∈ Finset.univ \ H1, q1_param δ := by
                refine Finset.sum_le_sum fun h hh => ?_
                have hnot : h ∉ H1 := (Finset.mem_sdiff.mp hh).2
                simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                exact le_of_lt hnot
          _ = ((Finset.univ \ H1).card : ℝ) * q1_param δ := by simp
          _ ≤ ((p : ℝ) ^ n) * q1_param δ := by
                apply mul_le_mul_of_nonneg_right _ (le_of_lt (q1_pos hδ0))
                have hle : (Finset.univ \ H1).card ≤ (Finset.univ : Finset (VSpace p n)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
                have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
                  simp [VSpace, ZMod.card]
                rw [← hcard]
                exact_mod_cast hle
      linarith
    have hmul : δ ^ (16 : ℕ) * (p : ℝ) ^ n ≤ ∑ h : VSpace p n, u3Avg (centeredDeriv f h) := by
      have := mul_le_mul_of_nonneg_right havg (le_of_lt hNpos)
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hNpos)] at this
    unfold q1_param at hsum_le ⊢
    linarith
  -- For each `h ∈ H1`, apply `hQuad` and polarize `ψ` into `(M h, b_vec h)`.
  have hex : ∀ h : VSpace p n,
      ∃ (Mh : MatSpace p n) (bh : VSpace p n),
        (∀ x y, dotV (Mh x) y = dotV (Mh y) x) ∧
        (h ∈ H1 →
          t1_param A c δ ≤
            ‖((p : ℂ) ^ n)⁻¹ *
              ∑ x : VSpace p n,
                centeredDeriv f h x *
                  eChar p (-(dotV (Mh x) x / 2 + dotV bh x))‖) := by
    intro h
    by_cases hh : h ∈ H1
    · have hq1_pos : 0 < q1_param δ := q1_pos hδ0
      have hq1_le1 : q1_param δ ≤ 1 := q1_le_one hδ0 hδ1
      let δh : ℝ := (q1_param δ) ^ ((1 : ℝ) / 8)
      have hδh0 : 0 < δh := Real.rpow_pos_of_pos hq1_pos _
      have hδh1 : δh ≤ 1 := Real.rpow_le_one (le_of_lt hq1_pos) hq1_le1 (by norm_num)
      have hδh8 : δh ^ (2 ^ (2 + 1) : ℕ) = q1_param δ := by
        simp only [δh]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq1_pos)]
        norm_num
      have hu3 : δh ^ (2 ^ (2 + 1) : ℕ) ≤ u3Avg (centeredDeriv f h) := by
        rw [hδh8]; exact (Finset.mem_filter.mp hh).2
      obtain ⟨ψ, hdeg, hcorr⟩ :=
        hQuad n (centeredDeriv f h) (centeredDeriv_norm_le hf h) δh hδh0 hδh1 hu3
      obtain ⟨Mh, bh, c0, hMsymm, hψeq⟩ := quad_poly_to_symm_mat_vec hp ψ hdeg
      refine ⟨Mh, bh, hMsymm, fun _ => ?_⟩
      have ht1_eq : c * δh ^ A = t1_param A c δ := by
        unfold t1_param; simp only [δh]
        rw [← Real.rpow_mul (le_of_lt hq1_pos)]
        congr 2; ring
      rw [← ht1_eq]
      refine le_trans hcorr ?_
      have hsum_eq :
          (((p : ℂ) ^ n)⁻¹ *
            ∑ x : VSpace p n, centeredDeriv f h x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))) =
          eChar p (-c0) *
            (((p : ℂ) ^ n)⁻¹ *
              ∑ x : VSpace p n, centeredDeriv f h x *
                eChar p (-(dotV (Mh x) x / 2 + dotV bh x))) := by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hψeq x, ← eChar_std]
        change centeredDeriv f h x * eChar p (-(dotV (Mh x) x / 2 + dotV bh x + c0)) =
          eChar p (-c0) * (centeredDeriv f h x * eChar p (-(dotV (Mh x) x / 2 + dotV bh x)))
        rw [neg_add, eChar_add]; ring
      rw [hsum_eq, norm_mul, eChar_norm, one_mul]
    · exact ⟨0, 0, fun _ _ => by simp [dotV], fun hmem => absurd hmem hh⟩
  choose M b_vec hMsymm hMcorr using hex
  exact ⟨H1, M, b_vec, hMsymm, hH1_card, hMcorr⟩

/-! ## Section 3: Step 2 Greedy Cover (C01) & Step 3 Markov + Low-Rank Quadruples (C02-C03) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- C01: Greedy `J`-step covering of the heavy Wigner set `Λ = {(h, ξ) | u <= ‖wigner g h ξ‖}`
    by symmetric affine graphs `(Q j, a j)` leaving `<= γ * N` uncovered points. -/
lemma greedy_affine_cover {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hQuad : HQuadHyp p A c)
    {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    let J := J_param A c δ
    ∃ (Q : Fin J → MatSpace p n) (a : Fin J → VSpace p n)
      (rem : Finset (Reflection.P p n)),
      (∀ j x y, dotV (Q j x) y = dotV (Q j y) x) ∧
      (rem.card : ℝ) ≤ gamma_param A c δ * (p : ℝ) ^ n ∧
      (∀ h ξ, u_param A c δ ≤ ‖wigner g h ξ‖ →
        (h, ξ) ∉ rem → ∃ j : Fin J, ξ = Q j h + a j) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  let u := u_param A c δ
  let γ := gamma_param A c δ
  let α := alpha_param A c δ
  let J := J_param A c δ
  have hu0 : 0 < u := u_pos hc0 hδ0
  have hu1 : u ≤ 1 := u_le_one hA hc0 hc1 hδ0 hδ1
  have hγ0 : 0 < γ := gamma_pos hc0 hδ0
  have hα0 : 0 < α := alpha_pos hc0 hδ0
  let Λ : Finset (Reflection.P p n) :=
    Finset.univ.filter (fun z => u ≤ ‖wigner g z.1 z.2‖)
  -- Per-row bound `|(Λ_h)| * u^2 <= 1` and global bound `|Λ| * u^2 <= N`.
  have hrow_card : ∀ h : VSpace p n,
      ((Λ.filter (fun z => z.1 = h)).card : ℝ) * u ^ 2 ≤ 1 := by
    intro h
    let S_h : Finset (VSpace p n) := Finset.univ.filter (fun ξ => u ≤ ‖wigner g h ξ‖)
    have hcard_eq : (Λ.filter (fun z => z.1 = h)).card = S_h.card := by
      refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
      · intro z hz
        simp only [Λ, S_h, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [← hz.2]; exact hz.1
      · intro z1 hz1 z2 hz2 hEq
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        exact Prod.ext (h1.trans h2.symm) hEq
      · intro ξ hξ
        refine ⟨(h, ξ), ?_, rfl⟩
        simp only [Λ, S_h, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
        exact ⟨hξ, trivial⟩
    rw [hcard_eq]
    calc
      (S_h.card : ℝ) * u ^ 2 = ∑ _ξ ∈ S_h, u ^ 2 := by simp
      _ ≤ ∑ ξ ∈ S_h, ‖wigner g h ξ‖ ^ 2 :=
            Finset.sum_le_sum fun ξ hξ =>
              pow_le_pow_left₀ (le_of_lt hu0) (Finset.mem_filter.mp hξ).2 2
      _ ≤ ∑ ξ : VSpace p n, ‖wigner g h ξ‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ 1 := wigner_parseval_le_one hp hg h
  have hΛ_card : (Λ.card : ℝ) * u ^ 2 ≤ (p : ℝ) ^ n := by
    have hsum : (Λ.card : ℝ) = ∑ h : VSpace p n, ((Λ.filter (fun z => z.1 = h)).card : ℝ) := by
      have hnat : Λ.card = ∑ h : VSpace p n, (Λ.filter (fun z => z.1 = h)).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Λ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
      exact_mod_cast hnat
    rw [hsum, Finset.sum_mul]
    calc
      ∑ h : VSpace p n, ((Λ.filter (fun z => z.1 = h)).card : ℝ) * u ^ 2
          ≤ ∑ _h : VSpace p n, (1 : ℝ) := Finset.sum_le_sum fun h _ => hrow_card h
      _ = (p : ℝ) ^ n := by simp [VSpace, ZMod.card]
  -- Single greedy step: if `|rem| > γ * N`, extract symmetric `(Q, a)` covering `>= u^8 * α^9 * N` points of `rem`.
  have hstep : ∀ (rem : Finset (Reflection.P p n)), rem ⊆ Λ →
      γ * (p : ℝ) ^ n < (rem.card : ℝ) →
      ∃ (Q : MatSpace p n) (a : VSpace p n) (rem' : Finset (Reflection.P p n)),
        (∀ x y, dotV (Q x) y = dotV (Q y) x) ∧
        rem' ⊆ rem ∧
        (∀ z ∈ rem, z ∉ rem' → z.2 = Q z.1 + a) ∧
        (rem'.card : ℝ) + u ^ 8 * α ^ 9 * (p : ℝ) ^ n ≤ (rem.card : ℝ) := by
    intro rem hrem_sub hrem_big
    let D0 : Finset (VSpace p n) := rem.image Prod.fst
    have hD0_card : γ * u ^ 2 * (p : ℝ) ^ n ≤ (D0.card : ℝ) := by
      have hsum_rem : (rem.card : ℝ) * u ^ 2 ≤ (D0.card : ℝ) := by
        have hnat : rem.card = ∑ h ∈ D0, (rem.filter (fun z => z.1 = h)).card :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := rem) (t := D0)
            (fun z hz => Finset.mem_image_of_mem _ hz)
        have hreal : (rem.card : ℝ) = ∑ h ∈ D0, ((rem.filter (fun z => z.1 = h)).card : ℝ) := by
          exact_mod_cast hnat
        rw [hreal, Finset.sum_mul]
        calc
          ∑ h ∈ D0, ((rem.filter (fun z => z.1 = h)).card : ℝ) * u ^ 2
              ≤ ∑ h ∈ D0, ((Λ.filter (fun z => z.1 = h)).card : ℝ) * u ^ 2 := by
                refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
                exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hrem_sub)
          _ ≤ ∑ _h ∈ D0, (1 : ℝ) := Finset.sum_le_sum fun h _ => hrow_card h
          _ = (D0.card : ℝ) := by simp
      have h1 : γ * (p : ℝ) ^ n * u ^ 2 ≤ (rem.card : ℝ) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hrem_big) (sq_nonneg u)
      linarith
    -- Pick one `Φ h` per `h ∈ D0` with `(h, Φ h) ∈ rem`.
    let Φ : VSpace p n → VSpace p n := fun h =>
      if hh : h ∈ D0 then (Finset.mem_image.mp hh).choose.2 else 0
    have hΦ_mem : ∀ h ∈ D0, (h, Φ h) ∈ rem := by
      intro h hh
      simp only [Φ, dif_pos hh]
      have hspec := (Finset.mem_image.mp hh).choose_spec
      have : (h, (Finset.mem_image.mp hh).choose.2) = (Finset.mem_image.mp hh).choose := by
        apply Prod.ext
        · exact hspec.2.symm
        · rfl
      rw [this]; exact hspec.1
    have hΦ_wig : ∀ h ∈ D0, u ≤ ‖wigner g h (Φ h)‖ := fun h hh =>
      (Finset.mem_filter.mp (hrem_sub (hΦ_mem h hh))).2
    -- R03: `exactQuadDensity D0 Φ >= (γ * u^3)^4`.
    have hquad : (γ * u ^ 3) ^ 4 ≤ exactQuadDensity D0 Φ := by
      refine le_trans ?_ (reflection_quad_density_of_graph hp hg D0 Φ (le_of_lt hu0) hΦ_wig)
      apply pow_le_pow_left₀ (by positivity)
      have hdiv : γ * u ^ 2 ≤ (D0.card : ℝ) / (p : ℝ) ^ n := (le_div_iff₀ hNpos).mpr hD0_card
      calc
        γ * u ^ 3 = u * (γ * u ^ 2) := by ring
        _ ≤ u * ((D0.card : ℝ) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_left hdiv (le_of_lt hu0)
    -- L01 (`QuadLift.quad_lift_linearize`): linearize `Φ` on `D1 ⊆ D0` with `|D1| >= α * N`.
    have hζ0 : 0 < (γ * u ^ 3) ^ 4 := by positivity
    have hζ1 : (γ * u ^ 3) ^ 4 ≤ 1 := by
      have hγ1 : γ ≤ 1 := gamma_le_one hA hc0 hc1 hδ0 hδ1
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hu0) hu1
      exact pow_le_one₀ (by positivity) (mul_le_one₀ hγ1 (by positivity) hu3)
    obtain ⟨L', a', hD1_card⟩ := quad_lift_linearize hA hc0 hc1 hQuad D0 Φ hζ0 hζ1 hquad
    let D1 : Finset (VSpace p n) := D0.filter (fun h => Φ h = a' + L' h)
    have hD1_ge : α * (p : ℝ) ^ n ≤ (D1.card : ℝ) := by
      have hα_eq : c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * ((γ * u ^ 3) ^ 4) ^ A = α := by
        rw [← Real.rpow_natCast (γ * u ^ 3) 4, ← Real.rpow_mul (by positivity)]
        norm_num [α, alpha_param, γ, u]
      rw [← hα_eq]; exact hD1_card
    have hD1_wig : ∀ h ∈ D1, u ≤ ‖wigner g h (L' h + a')‖ := by
      intro h hh
      have hmem := Finset.mem_filter.mp hh
      have heq : L' h + a' = Φ h := by rw [add_comm, hmem.2]
      rw [heq]; exact hΦ_wig h hmem.1
    -- R04 (`symmetrize_affine_graph`): pass to symmetric `(Q, a)` on `D2 ⊆ D1` with `|D2| >= u^8 * α^9 * N`.
    obtain ⟨Q, a, D2, hQ_symm, hD2_sub, hD2_eq, hD2_card⟩ :=
      symmetrize_affine_graph hp hg D1 L' a' hu0 hα0 hD1_ge hD1_wig
    let S2 : Finset (Reflection.P p n) := D2.image (fun h => (h, Φ h))
    have hS2_sub : S2 ⊆ rem := by
      intro z hz
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
      exact hΦ_mem h (Finset.filter_subset _ _ (hD2_sub hh))
    have hS2_card : S2.card = D2.card := by
      apply Finset.card_image_of_injOn
      intro x _ y _ hEq; exact congrArg Prod.fst hEq
    refine ⟨Q, a, rem \ S2, hQ_symm, Finset.sdiff_subset, ?_, ?_⟩
    · intro z hz hnot
      have hzS2 : z ∈ S2 := by
        by_contra h
        exact hnot (Finset.mem_sdiff.mpr ⟨hz, h⟩)
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hzS2
      have h1 : Φ h = L' h + a' := by rw [add_comm]; exact (Finset.mem_filter.mp (hD2_sub hh)).2
      exact h1.trans (hD2_eq h hh)
    · have hcard_sdiff : (rem \ S2).card + S2.card = rem.card :=
        Finset.card_sdiff_add_card_eq_card hS2_sub
      have hreal : ((rem \ S2).card : ℝ) + (D2.card : ℝ) = (rem.card : ℝ) := by
        rw [← hS2_card]; exact_mod_cast hcard_sdiff
      linarith
  -- Induct `k` steps up to `J`.
  have hrec : ∀ k : ℕ,
      ∃ (Q : Fin k → MatSpace p n) (a : Fin k → VSpace p n)
        (rem : Finset (Reflection.P p n)),
        (∀ j x y, dotV (Q j x) y = dotV (Q j y) x) ∧
        rem ⊆ Λ ∧
        (∀ z ∈ Λ, z ∉ rem → ∃ j : Fin k, z.2 = Q j z.1 + a j) ∧
        ((rem.card : ℝ) ≤ γ * (p : ℝ) ^ n ∨
          (rem.card : ℝ) + (k : ℝ) * (u ^ 8 * α ^ 9 * (p : ℝ) ^ n) ≤ (Λ.card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Λ, fun j => j.elim0, Finset.Subset.rfl,
        fun _ h1 h2 => absurd h1 h2, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨Qk, ak, remk, hQsym, hsub, hcov, hbd⟩ := ih
      by_cases hdone : (remk.card : ℝ) ≤ γ * (p : ℝ) ^ n
      · refine ⟨Fin.snoc Qk 0, Fin.snoc ak 0, remk, ?_, hsub, ?_, Or.inl hdone⟩
        · intro j x y
          refine Fin.lastCases ?_ ?_ j
          · simp [dotV]
          · intro j0; simp [Fin.snoc_castSucc, hQsym]
        · intro z hz hnot
          obtain ⟨j0, hj0⟩ := hcov z hz hnot
          exact ⟨j0.castSucc, by simpa [Fin.snoc_castSucc] using hj0⟩
      · have hbig : γ * (p : ℝ) ^ n < (remk.card : ℝ) := lt_of_not_ge hdone
        have hbd_dec : (remk.card : ℝ) + (k : ℝ) * (u ^ 8 * α ^ 9 * (p : ℝ) ^ n) ≤ (Λ.card : ℝ) :=
          hbd.resolve_left hdone
        obtain ⟨Qnew, anew, rem', hQnew_sym, hrem'_sub, hrem'_cov, hrem'_card⟩ :=
          hstep remk hsub hbig
        refine ⟨Fin.snoc Qk Qnew, Fin.snoc ak anew, rem', ?_, hrem'_sub.trans hsub, ?_, Or.inr ?_⟩
        · intro j x y
          refine Fin.lastCases ?_ ?_ j
          · simpa [Fin.snoc_last] using hQnew_sym x y
          · intro j0; simp [Fin.snoc_castSucc, hQsym]
        · intro z hz hnot
          by_cases hzm : z ∈ remk
          · exact ⟨Fin.last k, by simpa [Fin.snoc_last] using hrem'_cov z hzm hnot⟩
          · obtain ⟨j0, hj0⟩ := hcov z hz hzm
            exact ⟨j0.castSucc, by simpa [Fin.snoc_castSucc] using hj0⟩
        · push_cast; linarith
  obtain ⟨Q, a, rem, hQsym, _, hcov, hbd⟩ := hrec J
  have hrem_le : (rem.card : ℝ) ≤ γ * (p : ℝ) ^ n := by
    rcases hbd with h1 | h2
    · exact h1
    · by_contra hbig
      have hgt : γ * (p : ℝ) ^ n < (rem.card : ℝ) := lt_of_not_ge hbig
      have hJ_ge : u ^ (-10 : ℤ) * α ^ (-9 : ℤ) ≤ (J : ℝ) := Nat.le_ceil _
      have hprod : (p : ℝ) ^ n * u ^ (-2 : ℤ) ≤ (J : ℝ) * (u ^ 8 * α ^ 9 * (p : ℝ) ^ n) := by
        have hmul := mul_le_mul_of_nonneg_right hJ_ge (show 0 ≤ u ^ 8 * α ^ 9 * (p : ℝ) ^ n by positivity)
        have hsimp : (u ^ (-10 : ℤ) * α ^ (-9 : ℤ)) * (u ^ 8 * α ^ 9 * (p : ℝ) ^ n) =
            (p : ℝ) ^ n * u ^ (-2 : ℤ) := by
          have hu_ne : u ≠ 0 := ne_of_gt hu0
          have hα_ne : α ≠ 0 := ne_of_gt hα0
          rw [zpow_neg, zpow_neg, zpow_neg]
          norm_cast
          field_simp [hu_ne, hα_ne]
        linarith
      have hΛ_le : (Λ.card : ℝ) ≤ (p : ℝ) ^ n * u ^ (-2 : ℤ) := by
        rw [zpow_neg]
        rw [zpow_ofNat]
        rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hu0)]
        exact hΛ_card
      have hγN_pos : 0 < γ * (p : ℝ) ^ n := by positivity
      linarith
  refine ⟨Q, a, rem, hQsym, hrem_le, fun h ξ hu hnot => ?_⟩
  have hmem : (h, ξ) ∈ Λ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  exact hcov (h, ξ) hmem hnot

/-- Helper: number of solutions `m ∈ VSpace p n` to `D m = v` is at most `N * p ^ (-finrank (range D))`. -/
lemma card_linear_fiber_le {p n : ℕ} [Fact p.Prime] (D : MatSpace p n) (v : VSpace p n) :
    ((Finset.univ.filter (fun m : VSpace p n => D m = v)).card : ℝ) ≤
      (p : ℝ) ^ n * (p : ℝ) ^ (-(Module.finrank (ZMod p) (LinearMap.range D) : ℝ)) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  let S : Finset (VSpace p n) := Finset.univ.filter (fun m => D m = v)
  change (S.card : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · obtain ⟨m0, hm0⟩ := hne
    have hm0eq : D m0 = v := (Finset.mem_filter.mp hm0).2
    have hcard : S.card = Fintype.card (LinearMap.ker D) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun m _ => m - m0) ?_ ?_ ?_
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, map_sub] at hm ⊢
        rw [hm, hm0eq, sub_self]
      · intro m1 _ m2 _ hEq; exact sub_left_inj.mp hEq
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hd
        refine ⟨d + m0, ?_, add_sub_cancel_right d m0⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, map_add, hd, zero_add, hm0eq]
    have hker : Fintype.card (LinearMap.ker D) = p ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker D)
      simpa [ZMod.card] using this
    have hrn : Module.finrank (ZMod p) (LinearMap.ker D) +
        Module.finrank (ZMod p) (LinearMap.range D) = n := by
      have := LinearMap.finrank_range_add_finrank_ker D
      have hdim : Module.finrank (ZMod p) (VSpace p n) = n := by simp [VSpace, Module.finrank_fin_fun]
      omega
    rw [hcard, hker]
    have hpow : ((p ^ Module.finrank (ZMod p) (LinearMap.ker D) : ℕ) : ℝ) =
        (p : ℝ) ^ n * (p : ℝ) ^ (-(Module.finrank (ZMod p) (LinearMap.range D) : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hp0]
      congr 1
      have : (Module.finrank (ZMod p) (LinearMap.ker D) : ℝ) +
          (Module.finrank (ZMod p) (LinearMap.range D) : ℝ) = (n : ℝ) := by exact_mod_cast hrn
      linarith
    exact le_of_eq hpow
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (le_of_lt hp0) n) (Real.rpow_nonneg (le_of_lt hp0) _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Master theorem discharging `U4Steps1to4Bridge.Steps1to3Hyp p` completely (D01-D02, R01-R04, C01-C03). -/
theorem steps1to3_bridge (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : Steps1to3Hyp p := by
  classical
  intro A c hA hc0 hc1 hQuad n f hf δ hδ0 hδ1 _ hU4
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := by omega
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have hN3pos : (0 : ℝ) < ((p : ℝ) ^ n) ^ 3 := pow_pos hNpos 3
  -- Step 1 (D01-D02): extract `H1`, symmetric `M`, and `b_vec`.
  obtain ⟨H1, M, b_vec, hMsymm, hH1_card, hH1_corr⟩ :=
    step1_extract_H1 hp hA hc0 hc1 hδ0 hδ1 hQuad f hf hU4
  -- Step 2 (C01): apply `greedy_affine_cover` to `midProd f m` for every midpoint `m`.
  let J := J_param A c δ
  have hcov_all : ∀ m : VSpace p n,
      ∃ (Qm : Fin J → MatSpace p n) (am : Fin J → VSpace p n)
        (rem_m : Finset (Reflection.P p n)),
        (∀ j x y, dotV (Qm j x) y = dotV (Qm j y) x) ∧
        (rem_m.card : ℝ) ≤ gamma_param A c δ * (p : ℝ) ^ n ∧
        (∀ h ξ, u_param A c δ ≤ ‖wigner (midProd f m) h ξ‖ →
          (h, ξ) ∉ rem_m → ∃ j : Fin J, ξ = Qm j h + am j) :=
    fun m => greedy_affine_cover hp hA hc0 hc1 hδ0 hδ1 hQuad (midProd_norm_le hf m)
  choose Q a rem hQsym hrem_card hrem_cov using hcov_all
  -- Define `bad h m` as: `h` appears in `rem m` (so every non-bad `(h, m)` is covered!).
  let bad : VSpace p n → VSpace p n → Prop := fun h m => ∃ ξ, (h, ξ) ∈ rem m
  let bad_dec : ∀ h m, Decidable (bad h m) := fun h m => Classical.propDecidable _
  have hgood_cover : ∀ h m ξ, ¬bad h m →
      u_param A c δ ≤ ‖wigner (midProd f m) h ξ‖ →
      ∃ j : Fin J, ξ = Q m j h + a m j := by
    intro h m ξ hnot hu
    have hnotin : (h, ξ) ∉ rem m := fun hmem => hnot ⟨ξ, hmem⟩
    exact hrem_cov m h ξ hu hnotin
  -- Total bad pairs `<= γ * N^2`.
  have hbad_total :
      (∑ h : VSpace p n, ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ)) ≤
        gamma_param A c δ * ((p : ℝ) ^ n) ^ 2 := by
    have hswap :
        (∑ h : VSpace p n, (Finset.univ.filter (fun m : VSpace p n => bad h m)).card) =
          ∑ m : VSpace p n, (Finset.univ.filter (fun h : VSpace p n => bad h m)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hreal :
        (∑ h : VSpace p n, ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ)) =
          ∑ m : VSpace p n, ((Finset.univ.filter (fun h : VSpace p n => bad h m)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hreal]
    have hper_m : ∀ m : VSpace p n,
        ((Finset.univ.filter (fun h : VSpace p n => bad h m)).card : ℝ) ≤
          gamma_param A c δ * (p : ℝ) ^ n := by
      intro m
      have hsub : Finset.univ.filter (fun h : VSpace p n => bad h m) ⊆ (rem m).image Prod.fst := by
        intro h hh
        obtain ⟨ξ, hξ⟩ := (Finset.mem_filter.mp hh).2
        exact Finset.mem_image.mpr ⟨(h, ξ), hξ, rfl⟩
      have hle : (Finset.univ.filter (fun h : VSpace p n => bad h m)).card ≤ (rem m).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_image_le
      exact le_trans (by exact_mod_cast hle) (hrem_card m)
    calc
      ∑ m : VSpace p n, ((Finset.univ.filter (fun h : VSpace p n => bad h m)).card : ℝ)
          ≤ ∑ _m : VSpace p n, gamma_param A c δ * (p : ℝ) ^ n :=
            Finset.sum_le_sum fun m _ => hper_m m
      _ = gamma_param A c δ * ((p : ℝ) ^ n) ^ 2 := by simp [VSpace, ZMod.card]; ring
  -- Step 3 (C02): Markov filter `H' ⊆ H1` with `|H'| >= (2/5) * δ^16 * N`.
  let H' : Finset (VSpace p n) :=
    H1.filter (fun h =>
      ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) ≤
        (beta_param A c δ / 6) * (p : ℝ) ^ n)
  have hβ_pos : 0 < beta_param A c δ := beta_pos hc0 hδ0
  have hH'_card : (2 / 5 : ℝ) * δ ^ (16 : ℕ) * (p : ℝ) ^ n ≤ (H'.card : ℝ) := by
    have hmarkov :
        ((H1 \ H').card : ℝ) * ((beta_param A c δ / 6) * (p : ℝ) ^ n) ≤
          gamma_param A c δ * ((p : ℝ) ^ n) ^ 2 := by
      calc
        ((H1 \ H').card : ℝ) * ((beta_param A c δ / 6) * (p : ℝ) ^ n)
            = ∑ _h ∈ H1 \ H', (beta_param A c δ / 6) * (p : ℝ) ^ n := by simp
        _ ≤ ∑ h ∈ H1 \ H', ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hmem := Finset.mem_sdiff.mp hh
              have hnot : h ∉ H' := hmem.2
              simp only [H', Finset.mem_filter, hmem.1, true_and, not_le] at hnot
              exact le_of_lt hnot
        _ ≤ ∑ h : VSpace p n, ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ ≤ gamma_param A c δ * ((p : ℝ) ^ n) ^ 2 := hbad_total
    have hdiff_le : ((H1 \ H').card : ℝ) ≤ (6 / 100 : ℝ) * δ ^ (16 : ℕ) * (p : ℝ) ^ n := by
      have hpos : 0 < (beta_param A c δ / 6) * (p : ℝ) ^ n := by positivity
      have hγ : gamma_param A c δ * ((p : ℝ) ^ n) ^ 2 =
          ((6 / 100 : ℝ) * δ ^ (16 : ℕ) * (p : ℝ) ^ n) * ((beta_param A c δ / 6) * (p : ℝ) ^ n) := by
        unfold gamma_param; ring
      rw [hγ] at hmarkov
      exact le_of_mul_le_mul_right hmarkov hpos
    have hcard_eq : (H'.card : ℝ) + ((H1 \ H').card : ℝ) = (H1.card : ℝ) := by
      have hs : H' ⊆ H1 := Finset.filter_subset _ _
      have hnat : H'.card + (H1 \ H').card = H1.card :=
        (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hs)
      exact_mod_cast hnat
    unfold q1_param at hH1_card
    have hδ16_nn : 0 ≤ δ ^ (16 : ℕ) := pow_nonneg (le_of_lt hδ0) 16
    linarith only [hcard_eq, hdiff_le, hH1_card, mul_nonneg hδ16_nn hNpos.le]
  -- Step 3 (C02): count good true-frequency pairs `(h, m)` with `h ∈ H'`, `¬bad h m`, and `|W| >= t1^2/2`.
  have ht1_pos : 0 < t1_param A c δ := t1_pos hc0 hδ0
  have ht1_le1 : t1_param A c δ ≤ 1 := t1_le_one hA hc0 hc1 hδ0 hδ1
  let goodPair : VSpace p n → VSpace p n → Prop := fun h m =>
    ¬bad h m ∧ (t1_param A c δ) ^ 2 / 2 ≤ ‖wigner (midProd f m) h (M h m + b_vec h)‖
  have hper_h_good : ∀ h ∈ H',
      ((t1_param A c δ) ^ 2 / 4) * (p : ℝ) ^ n ≤
        ((Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card : ℝ) := by
    intro h hh
    have hh1 : h ∈ H1 := (Finset.mem_filter.mp hh).1
    have hbad_h : ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) ≤
        (beta_param A c δ / 6) * (p : ℝ) ^ n := (Finset.mem_filter.mp hh).2
    let Big_h : Finset (VSpace p n) :=
      Finset.univ.filter (fun m => (t1_param A c δ) ^ 2 / 2 ≤ ‖wigner (midProd f m) h (M h m + b_vec h)‖)
    have hBig_ge : ((t1_param A c δ) ^ 2 / 2) * (p : ℝ) ^ n ≤ (Big_h.card : ℝ) := by
      have havg : (t1_param A c δ) ^ 2 ≤
          ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (wigner (centeredDeriv f h) m (M h m + b_vec h)).re := by
        rw [avg_wigner_eq_corr_sq hp (centeredDeriv f h) (M h) (hMsymm h) (b_vec h)]
        exact pow_le_pow_left₀ (le_of_lt ht1_pos) (hH1_corr h hh1) 2
      have hmul : (t1_param A c δ) ^ 2 * (p : ℝ) ^ n ≤
          ∑ m : VSpace p n, ‖wigner (midProd f m) h (M h m + b_vec h)‖ := by
        have h1 : (t1_param A c δ) ^ 2 * (p : ℝ) ^ n ≤
            ∑ m : VSpace p n, (wigner (centeredDeriv f h) m (M h m + b_vec h)).re := by
          have := mul_le_mul_of_nonneg_right havg (le_of_lt hNpos)
          rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hNpos)] at this
        refine le_trans h1 (Finset.sum_le_sum fun m _ => ?_)
        rw [wigner_centeredDeriv_eq_wigner_midProd]
        exact Complex.re_le_norm _
      have hsum_le :
          ∑ m : VSpace p n, ‖wigner (midProd f m) h (M h m + b_vec h)‖ ≤
            (Big_h.card : ℝ) + ((t1_param A c δ) ^ 2 / 2) * (p : ℝ) ^ n := by
        have hsplit :
            ∑ m : VSpace p n, ‖wigner (midProd f m) h (M h m + b_vec h)‖ =
              (∑ m ∈ Big_h, ‖wigner (midProd f m) h (M h m + b_vec h)‖) +
              (∑ m ∈ Finset.univ \ Big_h, ‖wigner (midProd f m) h (M h m + b_vec h)‖) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have h1 : ∑ m ∈ Big_h, ‖wigner (midProd f m) h (M h m + b_vec h)‖ ≤ (Big_h.card : ℝ) := by
          calc
            _ ≤ ∑ _m ∈ Big_h, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ => wigner_norm_le_one (midProd_norm_le hf m) h _
            _ = (Big_h.card : ℝ) := by simp
        have h2 : ∑ m ∈ Finset.univ \ Big_h, ‖wigner (midProd f m) h (M h m + b_vec h)‖ ≤
            ((t1_param A c δ) ^ 2 / 2) * (p : ℝ) ^ n := by
          calc
            _ ≤ ∑ _m ∈ Finset.univ \ Big_h, (t1_param A c δ) ^ 2 / 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hnot : m ∉ Big_h := (Finset.mem_sdiff.mp hm).2
              simp only [Big_h, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact le_of_lt hnot
            _ = ((Finset.univ \ Big_h).card : ℝ) * ((t1_param A c δ) ^ 2 / 2) := by simp
            _ ≤ (p : ℝ) ^ n * ((t1_param A c δ) ^ 2 / 2) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hle : (Finset.univ \ Big_h).card ≤ (Finset.univ : Finset (VSpace p n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
              have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
                simp [VSpace, ZMod.card]
              rw [← hcard]; exact_mod_cast hle
            _ = ((t1_param A c δ) ^ 2 / 2) * (p : ℝ) ^ n := mul_comm _ _
        exact add_le_add h1 h2
      linarith only [hmul.trans hsum_le]
    -- `beta / 6 <= t1^2 / 4`.
    have hβ_le : beta_param A c δ / 6 ≤ (t1_param A c δ) ^ 2 / 4 := by
      unfold beta_param rho_param
      have hu1 : (u_param A c δ) ^ (9 : ℕ) ≤ 1 :=
        pow_le_one₀ (le_of_lt (u_pos hc0 hδ0)) (u_le_one hA hc0 hc1 hδ0 hδ1)
      have ht14 : (t1_param A c δ) ^ (14 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht1_pos) ht1_le1
      have ht16_le : (t1_param A c δ) ^ (16 : ℕ) ≤ (t1_param A c δ) ^ (2 : ℕ) := by
        calc
          (t1_param A c δ) ^ (16 : ℕ) = (t1_param A c δ) ^ (2 : ℕ) * (t1_param A c δ) ^ (14 : ℕ) := by ring
          _ ≤ (t1_param A c δ) ^ (2 : ℕ) * 1 := mul_le_mul_of_nonneg_left ht14 (sq_nonneg _)
          _ = (t1_param A c δ) ^ (2 : ℕ) := mul_one _
      linarith only [ht16_le, mul_le_mul_of_nonneg_left hu1 (pow_nonneg ht1_pos.le 16), sq_nonneg (t1_param A c δ)]
    -- Subtract bad `m` from `Big_h`.
    have hsub_card :
        (Big_h.card : ℝ) - ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) ≤
          ((Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card : ℝ) := by
      have hsub : Big_h \ (Finset.univ.filter (fun m : VSpace p n => bad h m)) ⊆
          Finset.univ.filter (fun m : VSpace p n => goodPair h m) := by
        intro m hm
        rcases Finset.mem_sdiff.mp hm with ⟨hm1, hm2⟩
        simp only [Big_h, goodPair, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2 ⊢
        exact ⟨hm2, hm1⟩
      have hle1 : Big_h.card ≤
          (Big_h \ Finset.univ.filter (fun m : VSpace p n => bad h m)).card +
            (Finset.univ.filter (fun m : VSpace p n => bad h m)).card := by
        have := Finset.card_le_card_sdiff_add_card (s := Big_h)
          (t := Finset.univ.filter (fun m : VSpace p n => bad h m))
        exact this
      have hle2 := Finset.card_le_card hsub
      have hnat : Big_h.card ≤
          (Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card +
            (Finset.univ.filter (fun m : VSpace p n => bad h m)).card := le_trans hle1 (by omega)
      have hreal : (Big_h.card : ℝ) ≤
          ((Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card : ℝ) +
            ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) := by exact_mod_cast hnat
      exact sub_le_iff_le_add.mpr hreal
    linarith only [hBig_ge, hbad_h, mul_le_mul_of_nonneg_right hβ_le hNpos.le, hsub_card]
  -- Step 3 (C03): apply R03 per `m`, 4th-power Jensen, and rank-nullity to extract `low_rank_quads`.
  let Hm : VSpace p n → Finset (VSpace p n) := fun m => H'.filter (fun h => goodPair h m)
  have hsum_Hm : kappa_param A c δ * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ m : VSpace p n, ((Hm m).card : ℝ) := by
    have hswap :
        (∑ m : VSpace p n, (Hm m).card) =
          ∑ h ∈ H', (Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card := by
      simp only [Hm, Finset.card_filter]
      rw [Finset.sum_comm]
    have hreal :
        (∑ m : VSpace p n, ((Hm m).card : ℝ)) =
          ∑ h ∈ H', ((Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hreal]
    calc
      kappa_param A c δ * ((p : ℝ) ^ n) ^ 2
          = ((2 / 5 : ℝ) * δ ^ (16 : ℕ) * (p : ℝ) ^ n) * (((t1_param A c δ) ^ 2 / 4) * (p : ℝ) ^ n) := by
            unfold kappa_param; ring
      _ ≤ (H'.card : ℝ) * (((t1_param A c δ) ^ 2 / 4) * (p : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hH'_card (by positivity)
      _ = ∑ _h ∈ H', ((t1_param A c δ) ^ 2 / 4) * (p : ℝ) ^ n := by simp
      _ ≤ ∑ h ∈ H', ((Finset.univ.filter (fun m : VSpace p n => goodPair h m)).card : ℝ) :=
            Finset.sum_le_sum fun h hh => hper_h_good h hh
  -- 4th-power Jensen: `N⁻¹ * ∑ m, (|Hm m| / N)^4 >= kappa^4`.
  have hjensen : (kappa_param A c δ) ^ 4 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4 := by
    have h1 : kappa_param A c δ * (p : ℝ) ^ n ≤ ∑ m : VSpace p n, ((Hm m).card : ℝ) / (p : ℝ) ^ n := by
      rw [← Finset.sum_div, le_div_iff₀ hNpos]
      simpa only [sq, mul_assoc] using hsum_Hm
    have hcs1 : (∑ m : VSpace p n, ((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2 ≤
        (p : ℝ) ^ n * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
        (f := fun m => ((Hm m).card : ℝ) / (p : ℝ) ^ n)
      have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
        simp [VSpace, ZMod.card]
      rwa [hcard] at this
    have hcs2 : (∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2) ^ 2 ≤
        (p : ℝ) ^ n * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
        (f := fun m => (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2)
      have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
        simp [VSpace, ZMod.card]
      rw [hcard] at this
      simpa only [← pow_mul, Nat.mul_assoc, Nat.reduceMul] using this
    have hk_nn : 0 ≤ kappa_param A c δ := by unfold kappa_param; positivity
    have hsq1 : (kappa_param A c δ * (p : ℝ) ^ n) ^ 2 ≤
        (p : ℝ) ^ n * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2 :=
      le_trans (pow_le_pow_left₀ (by positivity) h1 2) hcs1
    have hsq2 : (kappa_param A c δ * (p : ℝ) ^ n) ^ 4 ≤
        ((p : ℝ) ^ n) ^ 3 * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4 := by
      have ha := pow_le_pow_left₀ (by positivity) hsq1 2
      have hb : (kappa_param A c δ * (p : ℝ) ^ n) ^ 4 ≤
          ((p : ℝ) ^ n) ^ 2 * (∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 2) ^ 2 := by
        simpa only [← pow_mul, Nat.mul_assoc, Nat.reduceMul, mul_pow] using ha
      calc
        _ ≤ ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4) :=
              le_trans hb (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
        _ = ((p : ℝ) ^ n) ^ 3 * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4 := by ring
    have hN4pos : 0 < ((p : ℝ) ^ n) ^ 4 := pow_pos hNpos 4
    have hmul : ((p : ℝ) ^ n) ^ 4 * (kappa_param A c δ) ^ 4 ≤
        ((p : ℝ) ^ n) ^ 4 * (((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4) := by
      have hlhs : ((p : ℝ) ^ n) ^ 4 * (kappa_param A c δ) ^ 4 = (kappa_param A c δ * (p : ℝ) ^ n) ^ 4 := by ring
      have hrhs : ((p : ℝ) ^ n) ^ 4 * (((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4) =
          ((p : ℝ) ^ n) ^ 3 * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4 := by
        rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_assoc, mul_inv_cancel_left₀ hNpos.ne']
      rw [hlhs, hrhs]; exact hsq2
    exact le_of_mul_le_mul_left hmul hN4pos
  -- `u <= t1^2 / 2`, so R03 applies to `Hm m` for every `m`.
  have hu_le_t1 : u_param A c δ ≤ (t1_param A c δ) ^ 2 / 2 := by
    unfold u_param b_param
    have ht6 : (t1_param A c δ) ^ (6 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht1_pos) ht1_le1
    have ht8 : (t1_param A c δ) ^ (8 : ℕ) ≤ (t1_param A c δ) ^ (2 : ℕ) := by
      calc
        (t1_param A c δ) ^ (8 : ℕ) = (t1_param A c δ) ^ (2 : ℕ) * (t1_param A c δ) ^ (6 : ℕ) := by ring
        _ ≤ (t1_param A c δ) ^ (2 : ℕ) * 1 := mul_le_mul_of_nonneg_left ht6 (sq_nonneg _)
        _ = (t1_param A c δ) ^ (2 : ℕ) := mul_one _
    linarith only [ht8, sq_nonneg (t1_param A c δ)]
  have havg_quad : eps0_param A c δ ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, exactQuadDensity (Hm m) (fun h => M h m + b_vec h) := by
    unfold eps0_param
    rw [mul_pow]
    calc
      (u_param A c δ) ^ 4 * (kappa_param A c δ) ^ 4
          ≤ (u_param A c δ) ^ 4 *
              (((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (((Hm m).card : ℝ) / (p : ℝ) ^ n) ^ 4) :=
            mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ *
            ∑ m : VSpace p n, (u_param A c δ * (((Hm m).card : ℝ) / (p : ℝ) ^ n)) ^ 4 := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, exactQuadDensity (Hm m) (fun h => M h m + b_vec h) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun m _ => ?_
            exact reflection_quad_density_of_graph hp (midProd_norm_le hf m) (Hm m)
              (fun h => M h m + b_vec h) (le_of_lt (u_pos hc0 hδ0))
              (fun h hh => le_trans hu_le_t1 (Finset.mem_filter.mp hh).2.2)
  -- Swap sum over `m` and quadruples `q = (h1, h2, h3)` in `H'`, then split by `finrank <= r0`.
  let Q_all : Finset (VSpace p n × VSpace p n × VSpace p n) :=
    Finset.univ.filter (fun q => q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H')
  let D_of : VSpace p n × VSpace p n × VSpace p n → MatSpace p n :=
    fun q => M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2)
  let v_of : VSpace p n × VSpace p n × VSpace p n → VSpace p n :=
    fun q => b_vec q.2.2 + b_vec (q.1 + q.2.1 - q.2.2) - b_vec q.1 - b_vec q.2.1
  let Q_low : Finset (VSpace p n × VSpace p n × VSpace p n) :=
    Finset.univ.filter (fun q : VSpace p n × VSpace p n × VSpace p n =>
      q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
      Module.finrank (ZMod p) (LinearMap.range (D_of q)) ≤ r0_param p A c δ)
  have hsum_quad_le :
      (∑ m : VSpace p n, (exactQuadCount (Hm m) (fun h => M h m + b_vec h) : ℝ)) ≤
        ∑ q ∈ Q_all, ((Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card : ℝ) := by
    have hper_m : ∀ m : VSpace p n,
        exactQuadCount (Hm m) (fun h => M h m + b_vec h) ≤
          (Q_all.filter (fun q => D_of q m = v_of q)).card := by
      intro m
      simp only [exactQuadCount, dif_pos (inferInstance : NeZero p)]
      refine Finset.card_le_card_of_injOn
        (fun xab : VSpace p n × VSpace p n × VSpace p n => (xab.1 + xab.2.1, xab.1 + xab.2.2, xab.1)) ?_ ?_
      · intro xab hxab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxab
        rcases hxab with ⟨hx, hxa, hxb, hxabm, hfeq⟩
        have hx' : xab.1 ∈ H' := (Finset.mem_filter.mp hx).1
        have hxa' : xab.1 + xab.2.1 ∈ H' := (Finset.mem_filter.mp hxa).1
        have hxb' : xab.1 + xab.2.2 ∈ H' := (Finset.mem_filter.mp hxb).1
        have hxab' : xab.1 + xab.2.1 + xab.2.2 ∈ H' := (Finset.mem_filter.mp hxabm).1
        have h4 : (xab.1 + xab.2.1) + (xab.1 + xab.2.2) - xab.1 = xab.1 + xab.2.1 + xab.2.2 := by abel
        simp only [Q_all, D_of, v_of, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, h4]
        refine ⟨⟨hxa', hxb', hx', hxab'⟩, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.add_apply]
        abel_nf at hfeq ⊢
        linear_combination -hfeq
      · intro x1 _ x2 _ hEq
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨h1, h2, h3⟩
        have ha : x1.2.1 = x2.2.1 := by rw [h3] at h1; exact add_left_cancel h1
        have hb : x1.2.2 = x2.2.2 := by rw [h3] at h2; exact add_left_cancel h2
        exact Prod.ext h3 (Prod.ext ha hb)
    have hnat_swap :
        (∑ m : VSpace p n, (Q_all.filter (fun q => D_of q m = v_of q)).card) =
          ∑ q ∈ Q_all, (Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hle_nat :
        (∑ m : VSpace p n, exactQuadCount (Hm m) (fun h => M h m + b_vec h)) ≤
          ∑ q ∈ Q_all, (Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card := by
      rw [← hnat_swap]
      exact Finset.sum_le_sum fun m _ => hper_m m
    exact_mod_cast hle_nat
  -- Split `Q_all` into `Q_low` and `Q_all \ Q_low`.
  have hQlow_sub : Q_low ⊆ Q_all := by
    intro q hq
    simp only [Q_low, Q_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
  have hhigh_bound : ∀ q ∈ Q_all \ Q_low,
      ((Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card : ℝ) ≤
        (p : ℝ) ^ n * eta0_param A c δ := by
    intro q hq
    have hnot : q ∉ Q_low := (Finset.mem_sdiff.mp hq).2
    have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
    have hgt : r0_param p A c δ < Module.finrank (ZMod p) (LinearMap.range (D_of q)) := by
      by_contra hle
      push_neg at hle
      apply hnot
      simp only [Q_low, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hle⟩
    have hr0_ge : ellp p (eta0_param A c δ) ≤ (Module.finrank (ZMod p) (LinearMap.range (D_of q)) : ℝ) := by
      have h1 : ellp p (eta0_param A c δ) ≤ (r0_param p A c δ : ℝ) := Nat.le_ceil _
      have h2 : (r0_param p A c δ : ℝ) ≤ (Module.finrank (ZMod p) (LinearMap.range (D_of q)) : ℝ) := by
        exact_mod_cast (le_of_lt hgt)
      exact h1.trans h2
    have hpow_le : (p : ℝ) ^ (-(Module.finrank (ZMod p) (LinearMap.range (D_of q)) : ℝ)) ≤
        eta0_param A c δ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      rw [← rpow_neg_ellp hp2 (eta0_pos hc0 hδ0)]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    exact le_trans (card_linear_fiber_le (D_of q) (v_of q))
      (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hNpos))
  have hQlow_card : eta0_param A c δ * ((p : ℝ) ^ n) ^ 3 ≤ (Q_low.card : ℝ) := by
    have hsum_eps : eps0_param A c δ * (((p : ℝ) ^ n) ^ 4) ≤
        ∑ m : VSpace p n, (exactQuadCount (Hm m) (fun h => M h m + b_vec h) : ℝ) := by
      have hrew : ((p : ℝ) ^ n)⁻¹ *
          ∑ m : VSpace p n, exactQuadDensity (Hm m) (fun h => M h m + b_vec h) =
          (∑ m : VSpace p n, (exactQuadCount (Hm m) (fun h => M h m + b_vec h) : ℝ)) / (((p : ℝ) ^ n) ^ 4) := by
        unfold exactQuadDensity
        rw [← Finset.sum_div]
        rw [inv_mul_eq_div, div_div, ← pow_succ]
      rw [hrew, le_div_iff₀ (pow_pos hNpos 4)] at havg_quad
      exact havg_quad
    have hsplit :
        ∑ q ∈ Q_all, ((Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card : ℝ) ≤
          (Q_low.card : ℝ) * (p : ℝ) ^ n + ((p : ℝ) ^ n) ^ 3 * ((p : ℝ) ^ n * eta0_param A c δ) := by
      rw [← Finset.union_sdiff_of_subset hQlow_sub, Finset.sum_union Finset.disjoint_sdiff]
      have h1 : ∑ q ∈ Q_low, ((Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card : ℝ) ≤
          (Q_low.card : ℝ) * (p : ℝ) ^ n := by
        calc
          _ ≤ ∑ _q ∈ Q_low, (p : ℝ) ^ n := by
            refine Finset.sum_le_sum fun q _ => ?_
            have hle : (Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card ≤
                (Finset.univ : Finset (VSpace p n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
              simp [VSpace, ZMod.card]
            rw [← hcard]; exact_mod_cast hle
          _ = (Q_low.card : ℝ) * (p : ℝ) ^ n := by simp
      have h2 : ∑ q ∈ Q_all \ Q_low, ((Finset.univ.filter (fun m : VSpace p n => D_of q m = v_of q)).card : ℝ) ≤
          ((p : ℝ) ^ n) ^ 3 * ((p : ℝ) ^ n * eta0_param A c δ) := by
        calc
          _ ≤ ∑ _q ∈ Q_all \ Q_low, ((p : ℝ) ^ n * eta0_param A c δ) :=
            Finset.sum_le_sum fun q hq => hhigh_bound q hq
          _ = ((Q_all \ Q_low).card : ℝ) * ((p : ℝ) ^ n * eta0_param A c δ) := by simp
          _ ≤ ((p : ℝ) ^ n) ^ 3 * ((p : ℝ) ^ n * eta0_param A c δ) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hNpos) (le_of_lt (eta0_pos hc0 hδ0)))
            have hle : (Q_all \ Q_low).card ≤
                (Finset.univ : Finset (VSpace p n × VSpace p n × VSpace p n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            have hcard : ((Finset.univ : Finset (VSpace p n × VSpace p n × VSpace p n)).card : ℝ) =
                ((p : ℝ) ^ n) ^ 3 := by
              simp [VSpace, ZMod.card]; ring
            rw [← hcard]; exact_mod_cast hle
      exact add_le_add h1 h2
    have hcomb := le_trans hsum_eps (le_trans hsum_quad_le hsplit)
    have hηeq : eps0_param A c δ = 2 * eta0_param A c δ := by unfold eta0_param; ring
    rw [hηeq] at hcomb
    have hlin : (eta0_param A c δ * ((p : ℝ) ^ n) ^ 3) * (p : ℝ) ^ n ≤ (Q_low.card : ℝ) * (p : ℝ) ^ n := by
      have : (2 * eta0_param A c δ) * ((p : ℝ) ^ n) ^ 4 -
          ((p : ℝ) ^ n) ^ 3 * ((p : ℝ) ^ n * eta0_param A c δ) =
          (eta0_param A c δ * ((p : ℝ) ^ n) ^ 3) * (p : ℝ) ^ n := by ring
      linarith only [hcomb, this]
    exact le_of_mul_le_mul_right hlin hNpos
  exact ⟨{
    J := J
    hJ := rfl
    Q := Q
    a := a
    M := M
    b_vec := b_vec
    M_symm := hMsymm
    H' := H'
    H'_corr := fun h hh => hH1_corr h (Finset.mem_filter.mp hh).1
    bad := bad
    bad_dec := bad_dec
    H'_bad := fun h hh => (Finset.mem_filter.mp hh).2
    good_cover := hgood_cover
    low_rank_quads := hQlow_card
  }⟩

end

end Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
