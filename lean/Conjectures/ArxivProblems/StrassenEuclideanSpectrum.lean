import Mathlib
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry
import Conjectures.ArxivProblems.CrossingPower.CharPPlanePrice

/-!
# 2D Euclidean Non-Tree Universal Spectral Points in Strassen's Asymptotic Spectrum (`StrassenEuclideanSpectrum`)

Downstream single-file proof for `L-arxiv-problems-strassen-euclidean-spectrum`,
reusing the cached `Conjectures.ArxivProblems.CrossingPower.*` all-fields planar
tensor log-price engine (`CharPTensorPrice.plane_all_fields`).
-/

noncomputable section
open scoped BigOperators Classical
open Filter Polynomial
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace StrassenSpectrumTask.Helper
open CharPTensorPrice

/-! ## 1. Infinite Field Extension and Elementary Log Growth Bound -/

/-- `RatFunc F` is infinite for every field `F` (including finite fields `GF(p)`). -/
lemma infinite_ratFunc (F : Type) [Field F] : Infinite (RatFunc F) := by
  have hpoly : Infinite (Polynomial F) := by
    refine Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial F) ^ n) ?_
    intro a b hab
    have hdeg := congrArg Polynomial.natDegree hab
    simpa [Polynomial.natDegree_X_pow] using hdeg
  exact Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
    (IsFractionRing.injective (Polynomial F) (RatFunc F))

/-- Elementary bound `log(m * D + 1) ≤ 2 * √(D + 1) * √m` for `m ≥ 1`. -/
lemma log_linear_le_sqrt (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m * D + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((m * D + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m * D + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
  have hlog_sqrt : Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((m * D + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hhalf : Real.log ((m * D + 1 : ℕ) : ℝ) =
      2 * Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) := by
    rw [Real.log_sqrt hpos.le]
    ring
  have hle : ((m * D + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * (m : ℝ) := by
    push_cast
    nlinarith
  have hsq : Real.sqrt ((m * D + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle
  linarith

/-- If `a ≤ b + c * logb 2 (m * D + 1) / m` for all `m ≥ 1` with `c ≥ 0`, then `a ≤ b`. -/
lemma le_of_forall_logb_div_nat {a b c : ℝ} (hc : 0 ≤ c) (D : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → a ≤ b + c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ)) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := a - b
  have hε : 0 < ε := sub_pos.mpr hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 2 * c * Real.sqrt ((D : ℝ) + 1) / Real.log 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let m : ℕ := max 1 (Nat.ceil ((K / ε + 1) ^ 2))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hstep := h m hm1
  have hlog := log_linear_le_sqrt D hm1
  have hlogb : Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
      (2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  have hbound : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
    have h1 : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
        c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogb hc
    have h2 : c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) / (m : ℝ) =
        K / Real.sqrt (m : ℝ) := by
      dsimp [K]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hlog2.ne', hm_pos.ne', hsqrtm_pos.ne']
      nlinarith [hsq]
    exact (div_le_div_of_nonneg_right h1 hm_pos.le).trans_eq h2
  have hm_ge : (K / ε + 1) ^ 2 ≤ (m : ℝ) := by
    have hceil : (Nat.ceil ((K / ε + 1) ^ 2) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((K / ε + 1) ^ 2)))
    exact (Nat.le_ceil _).trans hceil
  have hsqrtm_gt : K / ε < Real.sqrt (m : ℝ) := by
    have hnn : 0 ≤ K / ε + 1 := by positivity
    have hge : K / ε + 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hm_ge
    linarith
  have hsmall : K / Real.sqrt (m : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrtm_pos]
    have := (div_lt_iff₀ hε).mp hsqrtm_gt
    linarith
  linarith

/-! ## 2. Strassen–Lagrange Degeneration Elimination for `Price` -/

/-- For a product of `m` polynomials `X^d * C(t_i) + X^(d+1) * e_i`, the coefficient of
`X^(m * d)` equals `∏ i, t_i`. -/
lemma coeff_prod_degeneration {K : Type*} [CommRing K] {m d : ℕ}
    (t : Fin m → K) (e : Fin m → Polynomial K) :
    (∏ i : Fin m, (Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i)).coeff
        (m * d) = ∏ i : Fin m, t i := by
  have hfac : ∀ i : Fin m,
      Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i =
        Polynomial.X ^ d * (Polynomial.C (t i) + Polynomial.X * e i) := by
    intro i
    rw [pow_succ, mul_assoc, mul_add]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d m]
  have hcoeff := Polynomial.coeff_X_pow_mul
    (∏ i : Fin m, (Polynomial.C (t i) + Polynomial.X * e i)) (m * d) 0
  rw [zero_add] at hcoeff
  rw [hcoeff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **Strassen–Lagrange Degeneration Elimination Theorem**:
If `P(X) = X^d · T + X^(d+1) · E(X)` over `Polynomial F`, and over an infinite extension
`K` (with `ι : F →+* K`) every specialized tensor `U(c) = P(c)` has `Price` at most `B`,
then `T` itself (base-changed to `K`) has `Price` at most `B` — with **zero** extra loss. -/
theorem price_le_of_poly_degeneration
    {F K S X I : Type} [Field F] [Field K] [Infinite K]
    [Fintype X] [Finite I]
    (ι : F →+* K) (q : Price K S)
    (L : Layout S X) (g : I → S) (hg : L.supp ⊆ Set.range g)
    (T : X → F) (E P : X → Polynomial F) (d : ℕ)
    (hdeg : ∀ x, Polynomial.X ^ d * Polynomial.C (T x) + Polynomial.X ^ (d + 1) * E x = P x)
    (B : ℝ)
    (hB : ∀ c : K, q (Raw.of L (fun x => (P x).eval₂ ι c)).obj ≤ B) :
    q (Raw.of L (fun x => ι (T x))).obj ≤ B := by
  let D : ℕ := Finset.univ.sup (fun x : X => (P x).natDegree)
  refine le_of_forall_logb_div_nat (q.width_nonneg g) D ?_
  intro m hm
  let M : ℕ := m * D + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  -- Choose `M` distinct evaluation points in the infinite field `K`
  let c : Fin M ↪ K :=
    (⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ).trans (Infinite.natEmbedding K)
  let T_K : X → K := fun x => ι (T x)
  let U_K : K → X → K := fun a x => (P x).eval₂ ι a
  let coeffLag : Fin M → K := fun α =>
    (Lagrange.basis (Finset.univ : Finset (Fin M)) c α).coeff (m * d)
  let term : Fin M → (Fin m → X) → K := fun α y =>
    coeffLag α * tpi (fun _ : Fin m => U_K (c α)) y
  -- Pointwise identity: `T_K^(⊗ m) = ∑ α, coeffLag α • (U_K (c α))^(⊗ m)`
  have hsum : (∑ α : Fin M, term α) = tpi (fun _ : Fin m => T_K) := by
    funext y
    let f : Polynomial K := ∏ i : Fin m, (P (y i)).map ι
    have hf_deg_nat : f.natDegree ≤ m * D := by
      refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
      have hle : ∑ i : Fin m, ((P (y i)).map ι).natDegree ≤ ∑ _i : Fin m, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Polynomial.natDegree_map_le.trans
          (Finset.le_sup (f := fun x : X => (P x).natDegree) (Finset.mem_univ (y i)))
      simpa using hle
    have hf_deg : f.degree < ((Finset.univ : Finset (Fin M)).card : WithBot ℕ) := by
      have hcard : (Finset.univ : Finset (Fin M)).card = M := Fintype.card_fin M
      rw [hcard]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf_deg_nat)
    have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin M)))
      (v := c) (f := f) (c.injective.injOn) hf_deg
    have hcoeff_eq := congrArg (fun p : Polynomial K => p.coeff (m * d)) hinterp
    rw [Lagrange.interpolate_apply] at hcoeff_eq
    have hsum_coeff :
        (∑ i : Fin M, Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) =
          ∑ i : Fin M, (Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) := by
      simpa only [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff K (m * d))
          (fun i : Fin M => Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i) Finset.univ)
    rw [hsum_coeff] at hcoeff_eq
    have hcoeff_lhs : f.coeff (m * d) = tpi (fun _ : Fin m => T_K) y := by
      have hmap : ∀ i : Fin m,
          (P (y i)).map ι =
            Polynomial.X ^ d * Polynomial.C (T_K (y i)) +
              Polynomial.X ^ (d + 1) * (E (y i)).map ι := by
        intro i
        rw [← hdeg (y i)]
        simp [T_K, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
      change (∏ i : Fin m, (P (y i)).map ι).coeff (m * d) = ∏ i : Fin m, T_K (y i)
      simp_rw [hmap]
      exact coeff_prod_degeneration (fun i => T_K (y i)) (fun i => (E (y i)).map ι)
    rw [hcoeff_lhs] at hcoeff_eq
    rw [Finset.sum_apply, hcoeff_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.coeff_C_mul]
    have heval : Polynomial.eval (c α) f = tpi (fun _ : Fin m => U_K (c α)) y := by
      change Polynomial.eval (c α) (∏ i : Fin m, (P (y i)).map ι) =
        ∏ i : Fin m, (P (y i)).eval₂ ι (c α)
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_map]
    rw [heval, mul_comm]
  -- Apply `q.summation` on `L.pow m`
  have hsupp_pow : (L.pow m).supp ⊆ Set.range g := (L.supp_pow m).trans hg
  obtain ⟨α, hα⟩ := q.summation (L.pow m) term g hsupp_pow
  rw [hsum] at hα
  -- Relate LHS to `m * q(T_K)`
  have hlhs_pow : q (Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K))).obj =
      (m : ℝ) * q (Raw.of L T_K).obj := by
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K)) = (Raw.of L T_K).power m := rfl
    rw [hraw, Raw.power_obj, q.pow]
  -- Drop scalar `coeffLag α` via `res_scalar` and relate RHS to `m * q(U_K (c α))`
  have hterm_le : q (Raw.of (L.pow m) (term α)).obj ≤ (m : ℝ) * B := by
    have hres : (Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α)))).obj.Res
        (Raw.of (L.pow m) (term α)).obj :=
      res_scalar (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) (coeffLag α)
    have h1 := q.res hres
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) =
        (Raw.of L (U_K (c α))).power m := rfl
    rw [hraw, Raw.power_obj, q.pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hB (c α)) (Nat.cast_nonneg m))
  rw [hlhs_pow] at hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbitsM : bits (Fin M) = Real.logb 2 ((m * D + 1 : ℕ) : ℝ) := by
    simp [bits, M]
  rw [hbitsM] at hα
  have hcomb : (m : ℝ) * q (Raw.of L T_K).obj ≤
      (m : ℝ) * B + q.width g * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) :=
    hα.trans (add_le_add hterm_le le_rfl)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  exact hdiv

/-! ## 2. Universal `m`-gon Half-Perimeter Width Bound -/

/-- Prefix set `{0, 1, ..., t}` inside `Fin m`. -/
private def prefixFinset {m : ℕ} (t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => j.1 ≤ t)

/-- Width of `{0, 1, ..., t}` is at most half the perimeter of the `(t + 1)`-gon
`(P 0, P 1, ..., P t)`. -/
private lemma prefix_width_le_half_perim {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {m : ℕ} (P : Fin m → Tensor.Plane) :
    ∀ t : ℕ, 2 ≤ t → (ht : t < m) →
      let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
      r.wid P (prefixFinset t) ≤
        (1 / 2) * ((∑ j ∈ Finset.range t,
            if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) +
          dist (P ⟨t, ht⟩) (P ⟨0, by omega⟩)) := by
  intro t ht2 ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t = 1
    · subst hbase
      intro r
      have hset : Set.range (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩] : Fin 3 → Fin m) =
          ↑(prefixFinset (m := m) 2) := by
        ext j
        simp only [Set.mem_range, Finset.mem_coe, prefixFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          fin_cases a <;> simp
        · intro hj
          rcases Nat.le_succ_iff.mp hj with h1 | h2
          · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
            · exact ⟨0, Fin.ext (by simp; omega)⟩
            · exact ⟨1, Fin.ext (by simp; omega)⟩
          · exact ⟨2, Fin.ext (by simp; omega)⟩
      rw [r.wid_eq P ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩] hset]
      have htri := Triple.tri q (P ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩])
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
      have hsum2 : (∑ j ∈ Finset.range 2,
          if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) =
          dist (P ⟨0, by omega⟩) (P ⟨1, by omega⟩) + dist (P ⟨1, by omega⟩) (P ⟨2, ht⟩) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : (0 : ℕ) + 1 < m := by omega
        have h1 : (1 : ℕ) + 1 < m := by omega
        simp [h0, h1]
      rw [hsum2]
      change q.width (P ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩]) ≤ _
      linarith
    · have ht_ge2 : 2 ≤ t := by omega
      have ht_lt : t < m := by omega
      intro r
      have hih := ih ht_ge2 ht_lt
      let A : Finset (Fin m) := prefixFinset t
      let B : Finset (Fin m) := {⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩}
      have hsub := @Rates.wid_submodular _ _ _ _ labelCopyBound r P A B
        ⟨⟨0, by omega⟩, (@Finset.mem_inter (Fin m) (fun a b => Classical.propDecidable (a = b))
          ⟨0, by omega⟩ A B).mpr ⟨by simp [A, prefixFinset], by simp [B]⟩⟩
      have hunion_eq : (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∪ B) =
          prefixFinset (t + 1) := by
        ext j
        simp only [Finset.mem_union, A, B, prefixFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hj | rfl | rfl | rfl)
          · omega
          · simp
          · simp
          · simp
        · intro hj
          by_cases hle : j.1 ≤ t
          · exact Or.inl hle
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (show j.1 = t + 1 by omega))))
      have hinter_eq : ∀ j : Fin m,
          (j ∈ (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B)) ↔
            j = ⟨0, by omega⟩ ∨ j = ⟨t, ht_lt⟩ := by
        intro j
        simp only [Finset.mem_inter, A, B, prefixFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; dsimp at hj; omega
        · rintro (rfl | rfl)
          · exact ⟨by simp, Or.inl rfl⟩
          · exact ⟨le_rfl, Or.inr (Or.inl rfl)⟩
      have hwid_inter : r.wid P (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B) =
          dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) := by
        have hrange : Set.range (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) =
            ↑(letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B) := by
          ext j
          simp only [Set.mem_range, Finset.mem_coe, hinter_eq]
          constructor
          · rintro ⟨b, rfl⟩; cases b <;> simp
          · rintro (rfl | rfl)
            · exact ⟨true, rfl⟩
            · exact ⟨false, rfl⟩
        rw [r.wid_eq P (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) hrange]
        have hcomp : P ∘ (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) =
            fun b : Bool => cond b (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) := by
          funext b; cases b <;> rfl
        change q.width (P ∘ (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩)) = _
        rw [hcomp, PlacementMetric.pair, hq]
      have hwid_B : r.wid P B ≤
          (1 / 2) * (dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) +
            dist (P ⟨t, ht_lt⟩) (P ⟨t + 1, ht⟩) +
            dist (P ⟨t + 1, ht⟩) (P ⟨0, by omega⟩)) := by
        have hB : Set.range (![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩] : Fin 3 → Fin m) = ↑B := by
          ext j
          simp only [Set.mem_range, Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩; fin_cases a <;> simp
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        rw [r.wid_eq P ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩] hB]
        have htri := Triple.tri q (P ∘ ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩])
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
        change q.width (P ∘ ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩]) ≤ _
        linarith
      rw [hunion_eq, hwid_inter] at hsub
      rw [Finset.sum_range_succ]
      simp only [ht, ↓reduceDIte]
      have hcomm : dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) = dist (P ⟨t, ht_lt⟩) (P ⟨0, by omega⟩) :=
        dist_comm _ _
      dsimp only at hih
      linarith

/-- **Universal `m`-gon half-perimeter width bound**:
For every `m ≥ 3`, every `P : Fin m → Tensor.Plane`, and every `q : Price F Tensor.Plane`
with `q.d = dist`, `q.width P` is at most half the cyclic perimeter of `P`. -/
theorem polygon_width_le_half_perimeter {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {m : ℕ} (hm : 3 ≤ m) (P : Fin m → Tensor.Plane) :
    q.width P ≤ (1 / 2) * ∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
  have hpre := prefix_width_le_half_perim q hq P (m - 1) (by omega) (by omega)
  dsimp only at hpre
  have hfull : prefixFinset (m := m) (m - 1) = Finset.univ := by
    ext j
    simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := j.2
    omega
  have hwid_eq : r.wid P (prefixFinset (m - 1)) = q.width P := by
    rw [hfull, r.wid_eq P id (by ext j; simp)]
    rfl
  rw [hwid_eq] at hpre
  have hsum_eq :
      (∑ j ∈ Finset.range (m - 1),
          if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) +
        dist (P ⟨m - 1, by omega⟩) (P ⟨0, by omega⟩) =
      ∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    have hrhs : (∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) =
        ∑ i ∈ Finset.range m,
          if hi : i < m then dist (P ⟨i, hi⟩) (P ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hrhs]
    have hstep_sum := Finset.sum_range_succ
      (fun i => if hi : i < m then dist (P ⟨i, hi⟩) (P ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) else 0)
      (m - 1)
    rw [show m - 1 + 1 = m by omega] at hstep_sum
    rw [hstep_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hj1 : j + 1 < m := by omega
      have hj0 : j < m := by omega
      simp only [hj1, hj0, ↓reduceDIte]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hj1).symm
    · have hlt : m - 1 < m := by omega
      simp only [hlt, ↓reduceDIte]
      congr 2
      exact Fin.ext (Nat.mod_self m).symm
  rwa [hsum_eq] at hpre

end StrassenSpectrumTask.Helper

namespace StrassenSpectrumTask

/-! ## 1. Pure-Mathlib Order-4 Tensor Algebra & Strassen Spectrum Definitions -/

/-- A finite-dimensional order-4 tensor over a field `F`. -/
structure Tensor4 (F : Type) where
  dims : Fin 4 → ℕ
  val : (∀ i : Fin 4, Fin (dims i)) → F

namespace Tensor4

variable {F : Type} [Field F]

/-- Pointwise vanishing of a 4-tensor. -/
def IsZero (T : Tensor4 F) : Prop :=
  ∀ x, T.val x = 0

/-- The order-4 unit (diagonal) tensor `⟨r⟩₄ = ∑_{a < r} e_a ⊗ e_a ⊗ e_a ⊗ e_a`. -/
def unit (r : ℕ) : Tensor4 F where
  dims := fun _ => r
  val := fun x => if ∀ i j : Fin 4, x i = x j then 1 else 0

/-- The order-4 pairwise EPR / identity wire tensor of rank `r` between sites `i` and `j`. -/
def wire (i j : Fin 4) (r : ℕ) : Tensor4 F where
  dims := fun m => if m = i ∨ m = j then r else 1
  val := fun x => if (x i : ℕ) = (x j : ℕ) then 1 else 0

/-- Direct sum `T ⊕ S` of two order-4 tensors. -/
def dsum (T S : Tensor4 F) : Tensor4 F where
  dims := fun i => T.dims i + S.dims i
  val := fun x =>
    if hT : ∀ i, (x i).val < T.dims i then
      T.val (fun i => ⟨(x i).val, hT i⟩)
    else if hS : ∀ i, T.dims i ≤ (x i).val then
      S.val (fun i => ⟨(x i).val - T.dims i, by have := (x i).isLt; have := hS i; omega⟩)
    else
      0

/-- Kronecker (tensor) product `T ⊗ S` of two order-4 tensors. -/
def kron (T S : Tensor4 F) : Tensor4 F where
  dims := fun i => T.dims i * S.dims i
  val := fun x =>
    T.val (fun i => (finProdFinEquiv.symm (x i)).1) *
    S.val (fun i => (finProdFinEquiv.symm (x i)).2)

/-- Strassen restriction `T ≤ S`: `T = (M₀ ⊗ M₁ ⊗ M₂ ⊗ M₃) · S`. -/
def Restricts (S T : Tensor4 F) : Prop :=
  ∃ M : ∀ i : Fin 4, Fin (T.dims i) → Fin (S.dims i) → F,
    ∀ x, T.val x = ∑ y, (∏ i : Fin 4, M i (x i) (y i)) * S.val y

/-- Strassen polynomial degeneration (border restriction) `T ⊴ S` over `Polynomial F`. -/
def Degenerates (S T : Tensor4 F) : Prop :=
  ∃ (e : ℕ)
    (M : ∀ i : Fin 4, Fin (T.dims i) → Fin (S.dims i) → Polynomial F)
    (E : (∀ i : Fin 4, Fin (T.dims i)) → Polynomial F),
    ∀ x, Polynomial.X ^ e * Polynomial.C (T.val x) + Polynomial.X ^ (e + 1) * E x =
      ∑ y, (∏ i : Fin 4, M i (x i) (y i)) * Polynomial.C (S.val y)

/-- Every exact restriction is a degree-0 polynomial degeneration. -/
lemma Restricts.toDegenerates {S T : Tensor4 F} (h : Restricts S T) : Degenerates S T := by
  obtain ⟨M, hM⟩ := h
  refine ⟨0, fun i a b => Polynomial.C (M i a b), fun _ => 0, fun x => ?_⟩
  simp only [pow_zero, one_mul, mul_zero, add_zero, hM x, map_sum, map_mul, map_prod]

end Tensor4

/-- A border-monotone universal spectral point in Strassen's asymptotic spectrum `Δ(𝒯₄(F))`. -/
structure BorderSpectralPoint (F : Type) [Field F] where
  toFun : Tensor4 F → ℝ
  nonneg : ∀ T, 0 ≤ toFun T
  zero_of_isZero : ∀ T, T.IsZero → toFun T = 0
  unit_eq : ∀ r : ℕ, toFun (Tensor4.unit r) = (r : ℝ)
  dsum_add : ∀ T S, toFun (Tensor4.dsum T S) = toFun T + toFun S
  kron_mul : ∀ T S, toFun (Tensor4.kron T S) = toFun T * toFun S
  mono_restrict : ∀ T S, Tensor4.Restricts S T → toFun T ≤ toFun S
  mono_degenerate : ∀ T S, Tensor4.Degenerates S T → toFun T ≤ toFun S

/-! ## 2. Planar Unit Square Geometry -/

private def squareSites : Fin 4 → Tensor.Plane :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

private lemma dist_plane_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : Tensor.Plane) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma squareSites_dist_01 : dist (squareSites 0) (squareSites 1) = 1 := by
  simp [squareSites, dist_plane_eq]

private lemma squareSites_dist_12 : dist (squareSites 1) (squareSites 2) = 1 := by
  simp [squareSites, dist_plane_eq]

private lemma squareSites_dist_23 : dist (squareSites 2) (squareSites 3) = 1 := by
  simp [squareSites, dist_plane_eq]

private lemma squareSites_dist_30 : dist (squareSites 3) (squareSites 0) = 1 := by
  simp [squareSites, dist_plane_eq]

private lemma squareSites_dist_02 : dist (squareSites 0) (squareSites 2) = Real.sqrt 2 := by
  simp [squareSites, dist_plane_eq]
  norm_num

private lemma squareSites_dist_13 : dist (squareSites 1) (squareSites 3) = Real.sqrt 2 := by
  simp [squareSites, dist_plane_eq]
  norm_num

/-! ## 3. Embedding `Tensor4 F` into `TensorPriceEngine` -/

private def layout4 (P : Fin 4 → Tensor.Plane) (d : Fin 4 → ℕ) :
    Layout Tensor.Plane (∀ i : Fin 4, Fin (d i)) :=
  Layout.pi (fun i : Fin 4 => Layout.atom (P i) (Fin (d i)))

private def toRaw {F : Type} [Field F] (P : Fin 4 → Tensor.Plane) (T : Tensor4 F) :
    Raw F Tensor.Plane :=
  Raw.of (layout4 P T.dims) T.val

private def toObj {F : Type} [Field F] (P : Fin 4 → Tensor.Plane) (T : Tensor4 F) :
    Obj F Tensor.Plane :=
  (toRaw P T).obj

private lemma layout4_supp_subset (P : Fin 4 → Tensor.Plane) (d : Fin 4 → ℕ) :
    (layout4 P d).supp ⊆ Set.range P := by
  intro s hs
  have hpi := Layout.supp_pi (fun i : Fin 4 => Layout.atom (P i) (Fin (d i))) hs
  rcases Set.mem_iUnion.mp hpi with ⟨i, hi⟩
  have ha := Layout.supp_atom (P i) (Fin (d i)) hi
  exact ⟨i, ha.symm⟩

private lemma toObj_eq_zero_iff {F : Type} [Field F] (P : Fin 4 → Tensor.Plane) (T : Tensor4 F) :
    toObj P T = 0 ↔ T.IsZero := by
  unfold toObj toRaw Tensor4.IsZero
  rw [Raw.obj_zero]
  exact funext_iff

private lemma pure_prod_factors {F S : Type} [Field F]
    {A B : Fin 4 → Type} (P : Fin 4 → S)
    (M : ∀ i : Fin 4, A i → B i → F) :
    ((Layout.pi (fun i => Layout.atom (P i) (B i))).prod
      (Layout.pi (fun i => Layout.atom (P i) (A i)))).Pure
      (fun p : (∀ i, B i) × (∀ i, A i) => ∏ i : Fin 4, M i (p.2 i) (p.1 i)) := by
  refine Layout.pure_prod (s := Finset.univ)
    (T := fun i (p : (∀ j, B j) × (∀ j, A j)) => M i (p.2 i) (p.1 i)) (fun i _ => ?_)
  refine ⟨{P i}, 1, fun s p => if s = P i then M i (p.2 i) (p.1 i) else 1, fun s => ?_, fun p => ?_⟩
  · intro p q hpq
    by_cases hs : s = P i
    · subst hs
      have h1 : p.1 i = q.1 i := hpq.1 i rfl
      have h2 : p.2 i = q.2 i := hpq.2 i rfl
      simp [h1, h2]
    · simp [hs]
  · simp

private lemma restricts_to_res {F : Type} [Field F] (P : Fin 4 → Tensor.Plane)
    {S T : Tensor4 F} (h : Tensor4.Restricts S T) :
    (toObj P S).Res (toObj P T) := by
  obtain ⟨M, hM⟩ := h
  change (layout4 P S.dims).Res S.val (layout4 P T.dims) T.val
  have hker := Layout.res_kernel (L := layout4 P S.dims) (M := layout4 P T.dims) S.val
    (pure_prod_factors P M)
  have heq : (fun x => ∑ y, S.val y * ∏ i : Fin 4, M i (x i) (y i)) = T.val := by
    funext x
    rw [hM x]
    refine Finset.sum_congr rfl fun y _ => mul_comm _ _
  rwa [heq] at hker

/-! ## 4. Exact Price Formulas for `unit`, `wire`, `kron`, and `Degenerates` -/

private lemma unit_res_label {F : Type} [Field F] (P : Fin 4 → Tensor.Plane) (r : ℕ) :
    (toObj P (Tensor4.unit (F := F) r)).Res (Raw.label F P (Fin r)).obj ∧
    (Raw.label F P (Fin r)).obj.Res (toObj P (Tensor4.unit (F := F) r)) := by
  have heq_lay : layout4 P (Tensor4.unit (F := F) r).dims = Layout.shared P (Fin r) := rfl
  have heq_val : (Tensor4.unit (F := F) r).val = shared (Fin 4) (Fin r) F := by
    funext x
    simp [Tensor4.unit, shared]
  constructor
  · change (layout4 P (Tensor4.unit (F := F) r).dims).Res (Tensor4.unit (F := F) r).val
      (Layout.shared P (Fin r)) (shared (Fin 4) (Fin r) F)
    rw [heq_lay, heq_val]
    exact Layout.res_refl _ _
  · change (Layout.shared P (Fin r)).Res (shared (Fin 4) (Fin r) F)
      (layout4 P (Tensor4.unit (F := F) r).dims) (Tensor4.unit (F := F) r).val
    rw [heq_lay, heq_val]
    exact Layout.res_refl _ _

private lemma unit_price {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) {r : ℕ} (hr : 1 ≤ r) :
    q (toObj P (Tensor4.unit (F := F) r)) = q.width P * Real.logb 2 (r : ℝ) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h1, h2⟩ := unit_res_label (F := F) P r
  have heq : q (toObj P (Tensor4.unit (F := F) r)) = q (Raw.label F P (Fin r)).obj :=
    le_antisymm (q.res h2) (q.res h1)
  rw [heq, q.label P, bits_eq, Fintype.card_fin]

private lemma wire_res_edge {F : Type} [Field F] (P : Fin 4 → Tensor.Plane)
    {i j : Fin 4} (hij : i ≠ j) (r : ℕ) :
    (toObj P (Tensor4.wire (F := F) i j r)).Res (Raw.edge F (P i) (P j) (Fin r)).obj ∧
    (Raw.edge F (P i) (P j) (Fin r)).obj.Res (toObj P (Tensor4.wire (F := F) i j r)) := by
  constructor
  · let f : (Fin r × Fin r) → (∀ m : Fin 4, Fin ((Tensor4.wire (F := F) i j r).dims m)) :=
      fun p m =>
        if hmi : m = i then
          cast (by simp [Tensor4.wire, hmi]) p.1
        else if hmj : m = j then
          cast (by simp [Tensor4.wire, hmj]) p.2
        else
          cast (by simp [Tensor4.wire, hmi, hmj]) (0 : Fin 1)
    have hloc : (Layout.wire (P i) (P j) (Fin r)).Local
        (layout4 P (Tensor4.wire (F := F) i j r).dims) f := by
      intro s x y hxy m hm
      dsimp only [f]
      by_cases hmi : m = i
      · subst hmi
        have h1 : x.1 = y.1 := hxy.1 hm
        simp [h1]
      · by_cases hmj : m = j
        · subst hmj
          have h2 : x.2 = y.2 := hxy.2 hm
          simp [hmi, h2]
        · simp [hmi, hmj]
    have hpull := Layout.res_pull (L := layout4 P (Tensor4.wire (F := F) i j r).dims)
      (M := Layout.wire (P i) (P j) (Fin r)) (Tensor4.wire (F := F) i j r).val hloc
    have hval : (fun p => (Tensor4.wire (F := F) i j r).val (f p)) = wire (Fin r) F := by
      funext ⟨a, b⟩
      have hcast : ∀ (n : ℕ) (h : n = r) (z : Fin r),
          ((cast (congrArg Fin h.symm) z : Fin n) : ℕ) = z.val := by
        rintro _ rfl z; rfl
      have hfi : ((f (a, b) i) : ℕ) = a.val := by
        simp only [f, ↓reduceDIte]
        exact hcast _ (by simp [Tensor4.wire]) a
      have hfj : ((f (a, b) j) : ℕ) = b.val := by
        simp only [f, hij.symm, ↓reduceDIte]
        exact hcast _ (by simp [Tensor4.wire]) b
      simp [Tensor4.wire, wire, hfi, hfj, Fin.ext_iff]
    change (layout4 P (Tensor4.wire (F := F) i j r).dims).Res (Tensor4.wire (F := F) i j r).val
      (Layout.wire (P i) (P j) (Fin r)) (wire (Fin r) F)
    rwa [hval] at hpull
  · let g : (∀ m : Fin 4, Fin ((Tensor4.wire (F := F) i j r).dims m)) → (Fin r × Fin r) :=
      fun x => (cast (by simp [Tensor4.wire]) (x i), cast (by simp [Tensor4.wire]) (x j))
    have hloc : (layout4 P (Tensor4.wire (F := F) i j r).dims).Local
        (Layout.wire (P i) (P j) (Fin r)) g := by
      intro s x y hxy
      constructor
      · intro hs
        have hi : x i = y i := hxy i hs
        simp [g, hi]
      · intro hs
        have hj : x j = y j := hxy j hs
        simp [g, hj]
    have hpull := Layout.res_pull (L := Layout.wire (P i) (P j) (Fin r))
      (M := layout4 P (Tensor4.wire (F := F) i j r).dims) (wire (Fin r) F) hloc
    have hval : (fun x => wire (Fin r) F (g x)) = (Tensor4.wire (F := F) i j r).val := by
      funext x
      have hcast : ∀ (n : ℕ) (h : n = r) (z : Fin n),
          ((cast (congrArg Fin h) z : Fin r) : ℕ) = z.val := by
        rintro _ rfl z; rfl
      have h1 : ((g x).1 : ℕ) = (x i : ℕ) := hcast _ (by simp [Tensor4.wire]) (x i)
      have h2 : ((g x).2 : ℕ) = (x j : ℕ) := hcast _ (by simp [Tensor4.wire]) (x j)
      simp [Tensor4.wire, wire, Fin.ext_iff, h1, h2]
    change (Layout.wire (P i) (P j) (Fin r)).Res (wire (Fin r) F)
      (layout4 P (Tensor4.wire (F := F) i j r).dims) (Tensor4.wire (F := F) i j r).val
    rwa [hval] at hpull

private lemma wire_price {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) {i j : Fin 4} (hij : i ≠ j) {r : ℕ} (hr : 1 ≤ r) :
    q (toObj P (Tensor4.wire (F := F) i j r)) = q.d (P i) (P j) * Real.logb 2 (r : ℝ) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h1, h2⟩ := wire_res_edge (F := F) P hij r
  have heq : q (toObj P (Tensor4.wire (F := F) i j r)) = q (Raw.edge F (P i) (P j) (Fin r)).obj :=
    le_antisymm (q.res h2) (q.res h1)
  rw [heq, q.edge (P i) (P j), bits_eq, Fintype.card_fin]

private lemma unit_restricts_wire01 {F : Type} [Field F] :
    Tensor4.Restricts (Tensor4.unit (F := F) 2) (Tensor4.wire (F := F) 0 1 2) := by
  refine ⟨fun i a b => if i = 0 ∨ i = 1 then (if a.val = b.val then 1 else 0) else 1, fun x => ?_⟩
  by_cases h01 : (x 0 : ℕ) = (x 1 : ℕ)
  · have hx0 : (x 0).val < 2 := by have := (x 0).isLt; simpa [Tensor4.wire] using this
    let y0 : ∀ i : Fin 4, Fin ((Tensor4.unit (F := F) 2).dims i) := fun _ => ⟨(x 0).val, hx0⟩
    symm
    rw [Finset.sum_eq_single y0]
    · have hu : (Tensor4.unit (F := F) 2).val y0 = 1 := by simp [Tensor4.unit, y0]
      have hw : (Tensor4.wire (F := F) 0 1 2).val x = 1 := by simp [Tensor4.wire, h01]
      rw [hu, mul_one, hw]
      refine Finset.prod_eq_one fun i _ => ?_
      fin_cases i <;> simp [y0, h01]
    · intro y _ hne
      by_cases hdiag : ∀ i j : Fin 4, y i = y j
      · have hy0 : (y 0).val ≠ (x 0).val := by
          intro heq
          apply hne
          funext i
          rw [hdiag i 0]
          exact Fin.ext heq
        have hprod : (∏ i : Fin 4,
            (if i = 0 ∨ i = 1 then (if (x i).val = (y i).val then (1 : F) else 0) else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (by simp [hy0.symm])
        simp [hprod]
      · have hu : (Tensor4.unit (F := F) 2).val y = 0 := by
          dsimp [Tensor4.unit]; split_ifs with h
          · exact absurd h hdiag
          · rfl
        simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Tensor4.wire, h01, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hdiag : ∀ i j : Fin 4, y i = y j
    · have hy01 : y 0 = y 1 := hdiag 0 1
      by_cases h0 : (x 0).val = (y 0).val
      · have h1 : (x 1).val ≠ (y 1).val := by rw [← hy01]; omega
        have hprod : (∏ i : Fin 4,
            (if i = 0 ∨ i = 1 then (if (x i).val = (y i).val then (1 : F) else 0) else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) (by simp [h1])
        simp [hprod]
      · have hprod : (∏ i : Fin 4,
            (if i = 0 ∨ i = 1 then (if (x i).val = (y i).val then (1 : F) else 0) else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (by simp [h0])
        simp [hprod]
    · have hu : (Tensor4.unit (F := F) 2).val y = 0 := by
        dsimp [Tensor4.unit]; split_ifs with h
        · exact absurd h hdiag
        · rfl
      simp [hu]

private lemma squareSites_width_ge_one {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) :
    1 ≤ q.width squareSites := by
  have hle : q (toObj squareSites (Tensor4.wire (F := F) 0 1 2)) ≤
      q (toObj squareSites (Tensor4.unit (F := F) 2)) :=
    q.res (restricts_to_res squareSites unit_restricts_wire01)
  rw [wire_price q squareSites (by decide) (by omega),
      unit_price q squareSites (by omega)] at hle
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; exact Real.logb_self_eq_one (by norm_num)
  have hd : q.d (squareSites 0) (squareSites 1) = 1 := by
    rw [hq]; exact squareSites_dist_01
  rw [hlog2, mul_one, mul_one, hd] at hle
  exact hle

private lemma kron_res_mul {F : Type} [Field F] (P : Fin 4 → Tensor.Plane) (T S : Tensor4 F) :
    (toObj P (Tensor4.kron T S)).Res (toObj P T * toObj P S) ∧
    (toObj P T * toObj P S).Res (toObj P (Tensor4.kron T S)) := by
  have hmul : toObj P T * toObj P S = ((toRaw P T).prod (toRaw P S)).obj := rfl
  rw [hmul]
  constructor
  · let f : ((∀ i, Fin (T.dims i)) × (∀ i, Fin (S.dims i))) →
        (∀ i, Fin ((Tensor4.kron T S).dims i)) :=
      fun p i => finProdFinEquiv (p.1 i, p.2 i)
    have hloc : ((layout4 P T.dims).prod (layout4 P S.dims)).Local
        (layout4 P (Tensor4.kron T S).dims) f := by
      intro s x y hxy i hi
      dsimp only [f]
      rw [hxy.1 i hi, hxy.2 i hi]
    have hpull := Layout.res_pull (L := layout4 P (Tensor4.kron T S).dims)
      (M := (layout4 P T.dims).prod (layout4 P S.dims)) (Tensor4.kron T S).val hloc
    have hval : (fun p => (Tensor4.kron T S).val (f p)) = tmul T.val S.val := by
      funext p
      simp [Tensor4.kron, f, tmul]
    change (layout4 P (Tensor4.kron T S).dims).Res (Tensor4.kron T S).val
      ((layout4 P T.dims).prod (layout4 P S.dims)) (tmul T.val S.val)
    rwa [hval] at hpull
  · let g : (∀ i, Fin ((Tensor4.kron T S).dims i)) →
        ((∀ i, Fin (T.dims i)) × (∀ i, Fin (S.dims i))) :=
      fun x => (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
    have hloc : (layout4 P (Tensor4.kron T S).dims).Local
        ((layout4 P T.dims).prod (layout4 P S.dims)) g := by
      intro s x y hxy
      exact ⟨fun i hi => by dsimp only [g]; rw [hxy i hi],
             fun i hi => by dsimp only [g]; rw [hxy i hi]⟩
    exact Layout.res_pull (L := (layout4 P T.dims).prod (layout4 P S.dims))
      (M := layout4 P (Tensor4.kron T S).dims) (tmul T.val S.val) hloc

private lemma kron_isZero_iff {F : Type} [Field F] (T S : Tensor4 F) :
    (Tensor4.kron T S).IsZero ↔ T.IsZero ∨ S.IsZero := by
  constructor
  · intro h
    by_contra hns
    push Not at hns
    rcases hns with ⟨hT, hS⟩
    unfold Tensor4.IsZero at hT hS
    push Not at hT hS
    obtain ⟨a, ha⟩ := hT
    obtain ⟨b, hb⟩ := hS
    have hzero := h (fun i => finProdFinEquiv (a i, b i))
    simp only [Tensor4.kron, Equiv.symm_apply_apply] at hzero
    exact mul_ne_zero ha hb hzero
  · rintro (hT | hS) x
    · change T.val _ * S.val _ = 0; rw [hT]; ring
    · change T.val _ * S.val _ = 0; rw [hS]; ring

private lemma degenerates_price_le {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) {S T : Tensor4 F} (h : Tensor4.Degenerates S T) :
    q (toObj P T) ≤ q (toObj P S) := by
  obtain ⟨e, M, E, hdeg⟩ := h
  let K := RatFunc F
  have : Infinite K := StrassenSpectrumTask.Helper.infinite_ratFunc F
  let ι : F →+* K := algebraMap F (RatFunc F)
  obtain ⟨q', hq'⟩ := extend_field ι q
  let Ppoly : (∀ i : Fin 4, Fin (T.dims i)) → Polynomial F :=
    fun x => ∑ y, (∏ i : Fin 4, M i (x i) (y i)) * Polynomial.C (S.val y)
  have hB : ∀ c : K,
      q' (Raw.of (layout4 P T.dims) (fun x => (Ppoly x).eval₂ ι c)).obj ≤ q (toObj P S) := by
    intro c
    let Tc : Tensor4 K := ⟨T.dims, fun x => (Ppoly x).eval₂ ι c⟩
    let SK : Tensor4 K := ⟨S.dims, fun y => ι (S.val y)⟩
    have hres_c : Tensor4.Restricts SK Tc := by
      refine ⟨fun i a b => (M i a b).eval₂ ι c, fun x => ?_⟩
      change Polynomial.eval₂RingHom ι c (Ppoly x) = _
      dsimp only [Ppoly, SK]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, map_prod]
      simp [Polynomial.eval₂RingHom]
    have h1 : q' (toObj P Tc) ≤ q' (toObj P SK) := q'.res (restricts_to_res P hres_c)
    have hbase : toObj P SK = Obj.base ι (toObj P S) := rfl
    rw [hbase, hq' (toObj P S)] at h1
    exact h1
  have hmain := StrassenSpectrumTask.Helper.price_le_of_poly_degeneration ι q'
    (layout4 P T.dims) P (layout4_supp_subset P T.dims) T.val E Ppoly e hdeg (q (toObj P S)) hB
  have hbaseT : (Raw.of (layout4 P T.dims) (fun x => ι (T.val x))).obj = Obj.base ι (toObj P T) := rfl
  rw [hbaseT, hq' (toObj P T)] at hmain
  exact hmain

private lemma degenerates_isZero_of_src {F : Type} [Field F] {S T : Tensor4 F}
    (h : Tensor4.Degenerates S T) (hS : S.IsZero) : T.IsZero := by
  obtain ⟨e, M, E, hdeg⟩ := h
  intro x
  have hx := hdeg x
  have hrhs : (∑ y, (∏ i : Fin 4, M i (x i) (y i)) * Polynomial.C (S.val y)) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hS y, map_zero, mul_zero]
  rw [hrhs] at hx
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff e) hx
  rw [Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
  have h1 : (Polynomial.X ^ e * Polynomial.C (T.val x)).coeff e = T.val x := by
    simp
  have h2 : (Polynomial.X ^ (e + 1) * E x).coeff e = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [h1, h2, add_zero] at hcoeff
  exact hcoeff

/-! ## 5. Exact Direct-Sum Additivity via Binomial Hamming-Weight Slices -/

/-- The subset of `Fin m → Bool` of Hamming weight `j`. -/
private abbrev Pattern (m j : ℕ) : Type :=
  {σ : Fin m → Bool // (Finset.univ.filter (fun t => σ t = true)).card = j}

private lemma card_pattern (m j : ℕ) : Fintype.card (Pattern m j) = Nat.choose m j := by
  let e : Pattern m j ≃ (Finset.powersetCard j (Finset.univ : Finset (Fin m))) :=
    { toFun := fun σ => ⟨Finset.univ.filter (fun t => σ.1 t = true),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2⟩⟩
      invFun := fun s => ⟨fun t => decide (t ∈ s.1), by
        have hs : s.1.card = j := (Finset.mem_powersetCard.mp s.2).2
        convert hs using 2
        ext t
        simp⟩
      left_inv := fun σ => by ext t; simp
      right_inv := fun s => by ext t; simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_pattern_false {m j : ℕ} (σ : Pattern m j) :
    Fintype.card {t : Fin m // σ.1 t = false} = m - j := by
  rw [Fintype.card_subtype]
  have hpart : (Finset.univ.filter (fun t : Fin m => σ.1 t = false)).card +
      (Finset.univ.filter (fun t : Fin m => σ.1 t = true)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun t : Fin m => σ.1 t = false))
        (Finset.univ.filter (fun t : Fin m => σ.1 t = true)) := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2; rw [h1] at h2; cases h2
    have hunion : Finset.univ.filter (fun t : Fin m => σ.1 t = false) ∪
        Finset.univ.filter (fun t : Fin m => σ.1 t = true) = Finset.univ := by
      ext t; cases σ.1 t <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [σ.2] at hpart
  omega

private lemma card_pattern_true {m j : ℕ} (σ : Pattern m j) :
    Fintype.card {t : Fin m // σ.1 t = true} = j := by
  rw [Fintype.card_subtype, σ.2]

private lemma dsum_res_left {F : Type} [Field F] (T S : Tensor4 F) :
    Tensor4.Restricts (Tensor4.dsum T S) T := by
  refine ⟨fun i a b => if b.val = a.val then 1 else 0, fun x => ?_⟩
  let y0 : ∀ i : Fin 4, Fin ((Tensor4.dsum T S).dims i) :=
    fun i => ⟨(x i).val, Nat.lt_of_lt_of_le (x i).isLt (Nat.le_add_right _ _)⟩
  symm
  rw [Finset.sum_eq_single y0]
  · have hlt : ∀ i, (y0 i).val < T.dims i := fun i => (x i).isLt
    simp [Tensor4.dsum, y0, hlt]
  · intro y _ hne
    have : ∃ i, (y i).val ≠ (x i).val := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact Fin.ext (hall i)
    obtain ⟨i, hi⟩ := this
    have hprod : (∏ k : Fin 4, (if (y k).val = (x k).val then (1 : F) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hprod]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dsum_res_right {F : Type} [Field F] (T S : Tensor4 F) :
    Tensor4.Restricts (Tensor4.dsum T S) S := by
  refine ⟨fun i a b => if b.val = T.dims i + a.val then 1 else 0, fun x => ?_⟩
  let y0 : ∀ i : Fin 4, Fin ((Tensor4.dsum T S).dims i) :=
    fun i => ⟨T.dims i + (x i).val, Nat.add_lt_add_left (x i).isLt _⟩
  symm
  rw [Finset.sum_eq_single y0]
  · simp [y0, Tensor4.dsum]
  · intro y _ hne
    have : ∃ i, (y i).val ≠ T.dims i + (x i).val := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact Fin.ext (hall i)
    obtain ⟨i, hi⟩ := this
    have hprod : (∏ k : Fin 4, (if (y k).val = T.dims k + (x k).val then (1 : F) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hprod]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dsum_of_right_isZero {F : Type} [Field F] {T S : Tensor4 F} (hS : S.IsZero) :
    Tensor4.Restricts T (Tensor4.dsum T S) := by
  refine ⟨fun i a b => if a.val = b.val then 1 else 0, fun x => ?_⟩
  by_cases hT : ∀ i, (x i).val < T.dims i
  · symm
    rw [Finset.sum_eq_single (fun i => ⟨(x i).val, hT i⟩)]
    · simp [Tensor4.dsum, hT]
    · intro y _ hne
      have : ∃ i, (x i).val ≠ (y i).val := by
        by_contra hall; push Not at hall; apply hne; funext i; exact Fin.ext (hall i).symm
      obtain ⟨i, hi⟩ := this
      have hprod : (∏ k : Fin 4, (if (x k).val = (y k).val then (1 : F) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hprod]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlhs : (Tensor4.dsum T S).val x = 0 := by
      simp only [Tensor4.dsum, hT, ↓reduceDIte]
      split_ifs with hS'
      · exact hS _
      · rfl
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    push Not at hT
    obtain ⟨i, hi⟩ := hT
    have hne : (x i).val ≠ (y i).val := by have := (y i).isLt; omega
    have hprod : (∏ k : Fin 4, (if (x k).val = (y k).val then (1 : F) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])
    simp [hprod]

private lemma dsum_of_left_isZero {F : Type} [Field F] {T S : Tensor4 F} (hT : T.IsZero) :
    Tensor4.Restricts S (Tensor4.dsum T S) := by
  refine ⟨fun i a b => if a.val = T.dims i + b.val then 1 else 0, fun x => ?_⟩
  by_cases hS : ∀ i, T.dims i ≤ (x i).val
  · have hnotlt : ¬ ∀ i, (x i).val < T.dims i := by
      intro h; have := h 0; have := hS 0; omega
    let y0 : ∀ i : Fin 4, Fin (S.dims i) :=
      fun i => ⟨(x i).val - T.dims i, by
        have hlt : (x i).val < T.dims i + S.dims i := (x i).isLt
        have := hS i; omega⟩
    symm
    rw [Finset.sum_eq_single y0]
    · have heq : ∀ i, (x i).val = T.dims i + (y0 i).val := fun i => by
        dsimp only [y0]; have := hS i; omega
      have hprod1 : (∏ i : Fin 4, (if (x i).val = T.dims i + (y0 i).val then (1 : F) else 0)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [heq i]
      rw [hprod1, one_mul]
      simp [Tensor4.dsum, hnotlt, hS, y0]
    · intro y _ hne
      have : ∃ i, (x i).val ≠ T.dims i + (y i).val := by
        by_contra hall; push Not at hall; apply hne; funext i
        apply Fin.ext; dsimp only [y0]; have := hall i; omega
      obtain ⟨i, hi⟩ := this
      have hprod : (∏ k : Fin 4, (if (x k).val = T.dims k + (y k).val then (1 : F) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hprod]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlhs : (Tensor4.dsum T S).val x = 0 := by
      simp only [Tensor4.dsum, hS, ↓reduceDIte]
      split_ifs with hT'
      · exact hT _
      · rfl
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hne : (x i).val ≠ T.dims i + (y i).val := by omega
    have hprod : (∏ k : Fin 4, (if (x k).val = T.dims k + (y k).val then (1 : F) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])
    simp [hprod]

/-- The Hamming-weight-`j` slice of `(T ⊕ S)^(⊗ m)` and its exact mutual restriction with
`⟨C(m, j)⟩₄ ⊗ T^(⊗ (m - j)) ⊗ S^(⊗ j)`. -/
private lemma dsum_pow_slice_bounds {F : Type} [Field F]
    (q : Price F Tensor.Plane) (P : Fin 4 → Tensor.Plane)
    (T S : Tensor4 F) (hT : ¬ T.IsZero) (hS : ¬ S.IsZero)
    (m : ℕ) (j : Fin (m + 1)) :
    let Lds := layout4 P (Tensor4.dsum T S).dims
    let Uj : (Fin m → ∀ i : Fin 4, Fin ((Tensor4.dsum T S).dims i)) → F :=
      fun x =>
        if (Finset.univ.filter (fun t : Fin m => T.dims 0 ≤ (x t 0).val)).card = j.val then
          tpi (fun _ : Fin m => (Tensor4.dsum T S).val) x
        else 0
    q.width P * Real.logb 2 (Nat.choose m j.val : ℝ) +
      ((m - j.val : ℕ) : ℝ) * q (toObj P T) + (j.val : ℝ) * q (toObj P S) ≤
      (m : ℝ) * q (toObj P (Tensor4.dsum T S)) ∧
    q (Raw.of (Lds.pow m) Uj).obj ≤
      q.width P * Real.logb 2 (Nat.choose m j.val : ℝ) +
        ((m - j.val : ℕ) : ℝ) * q (toObj P T) + (j.val : ℝ) * q (toObj P S) := by
  intro Lds Uj
  have hj_le : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  have hchoose_pos : 0 < Nat.choose m j.val := Nat.choose_pos hj_le
  have hne_pat : Nonempty (Pattern m j.val) := by
    rw [← Fintype.card_pos_iff, card_pattern]; exact hchoose_pos
  let e0 : ∀ σ : Pattern m j.val, Fin (m - j.val) ≃ {t : Fin m // σ.1 t = false} :=
    fun σ => (Fintype.equivFinOfCardEq (card_pattern_false σ)).symm
  let e1 : ∀ σ : Pattern m j.val, Fin j.val ≃ {t : Fin m // σ.1 t = true} :=
    fun σ => (Fintype.equivFinOfCardEq (card_pattern_true σ)).symm
  let Lpat := Layout.shared P (Pattern m j.val)
  let LT := (layout4 P T.dims).pow (m - j.val)
  let LS := (layout4 P S.dims).pow j.val
  let Rval : (((Fin 4 → Pattern m j.val) × (Fin (m - j.val) → ∀ i, Fin (T.dims i))) ×
      (Fin j.val → ∀ i, Fin (S.dims i))) → F :=
    tmul (tmul (shared (Fin 4) (Pattern m j.val) F) (tpi (fun _ => T.val))) (tpi (fun _ => S.val))
  let Rraw : Raw F Tensor.Plane := Raw.of ((Lpat.prod LT).prod LS) Rval
  have hR_obj : Rraw.obj =
      ((Raw.label F P (Pattern m j.val)).obj * (toObj P T) ^ (m - j.val)) *
        (toObj P S) ^ j.val := by
    have h1 : Rraw = ((Raw.label F P (Pattern m j.val)).prod ((toRaw P T).power (m - j.val))).prod
        ((toRaw P S).power j.val) := rfl
    rw [h1, Raw.prod_obj, Raw.prod_obj, Raw.power_obj, Raw.power_obj]
    rfl
  have hR_price : q Rraw.obj =
      q.width P * Real.logb 2 (Nat.choose m j.val : ℝ) +
        ((m - j.val : ℕ) : ℝ) * q (toObj P T) + (j.val : ℝ) * q (toObj P S) := by
    have h1 : (Raw.label F P (Pattern m j.val)).obj ≠ 0 :=
      Raw.label_ne (K := F) P (Pattern m j.val)
    have h2 : (toObj P T) ^ (m - j.val) ≠ 0 :=
      pow_ne_zero _ ((toObj_eq_zero_iff P T).not.mpr hT)
    have h3 : (toObj P S) ^ j.val ≠ 0 :=
      pow_ne_zero _ ((toObj_eq_zero_iff P S).not.mpr hS)
    rw [hR_obj, q.mul (mul_ne_zero h1 h2) h3, q.mul h1 h2,
        q.label P, bits_eq, card_pattern, q.pow, q.pow]
  -- Assemble a site-`i` vector of length `m` from `(σ, a, b)`
  let pack : ∀ i : Fin 4, Pattern m j.val →
      (Fin (m - j.val) → Fin (T.dims i)) → (Fin j.val → Fin (S.dims i)) →
      (Fin m → Fin ((Tensor4.dsum T S).dims i)) :=
    fun i σ a b t =>
      if ht : σ.1 t = false then
        let u := a ((e0 σ).symm ⟨t, ht⟩)
        ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩
      else
        have ht' : σ.1 t = true := by cases h : σ.1 t <;> simp_all
        let v := b ((e1 σ).symm ⟨t, ht'⟩)
        ⟨T.dims i + v.val, Nat.add_lt_add_left v.isLt _⟩
  constructor
  · -- Lower bound: `(dsum T S)^(⊗ m) ≥_Res Rraw` directly via `res_pull`!
    let f : (((Fin 4 → Pattern m j.val) × (Fin (m - j.val) → ∀ i, Fin (T.dims i))) ×
        (Fin j.val → ∀ i, Fin (S.dims i))) →
        (Fin m → ∀ i, Fin ((Tensor4.dsum T S).dims i)) :=
      fun p t i => pack i (p.1.1 i) (fun k => p.1.2 k i) (fun k => p.2 k i) t
    have hloc : ((Lpat.prod LT).prod LS).Local (Lds.pow m) f := by
      intro s x y hxy t i hi
      dsimp only [f]
      have hp : x.1.1 i = y.1.1 i := hxy.1.1 i hi
      have hfa : (fun k => x.1.2 k i) = (fun k => y.1.2 k i) :=
        funext fun k => hxy.1.2 k i hi
      have hfb : (fun k => x.2 k i) = (fun k => y.2 k i) :=
        funext fun k => hxy.2 k i hi
      rw [hp, hfa, hfb]
    have hres_raw : (Lds.pow m).Res (tpi (fun _ : Fin m => (Tensor4.dsum T S).val))
        ((Lpat.prod LT).prod LS)
        (fun p => tpi (fun _ : Fin m => (Tensor4.dsum T S).val) (f p)) :=
      Layout.res_pull _ hloc
    have hval_eq : (fun p => tpi (fun _ : Fin m => (Tensor4.dsum T S).val) (f p)) = Rval := by
      funext ⟨⟨σs, a⟩, b⟩
      by_cases hconst : ∀ i₁ i₂ : Fin 4, σs i₁ = σs i₂
      · let σ := σs 0
        have hσ : ∀ i : Fin 4, σs i = σ := fun i => hconst i 0
        have hsh1 : shared (Fin 4) (Pattern m j.val) F σs = 1 :=
          ite_eq_left hconst
        have hprod : tpi (fun _ : Fin m => (Tensor4.dsum T S).val) (f ((σs, a), b)) =
            tpi (fun _ => T.val) a * tpi (fun _ => S.val) b := by
          simp only [tpi_apply]
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
            (p := fun t : Fin m => σ.1 t = false)]
          congr 1
          · refine Finset.prod_bij'
              (fun t ht => (e0 σ).symm ⟨t, (Finset.mem_filter.mp ht).2⟩)
              (fun k _ => (e0 σ k).val)
              (fun _ _ => Finset.mem_univ _)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 σ k).2⟩)
              (fun t ht => by simp)
              (fun k _ => by simp)
              (fun t ht => ?_)
            have htf : σ.1 t = false := (Finset.mem_filter.mp ht).2
            have hlt : ∀ i : Fin 4, (f ((σs, a), b) t i).val < T.dims i := fun i => by
              dsimp only [f]; rw [hσ i]; simp [pack, htf]
            dsimp only [Tensor4.dsum]
            rw [dite_eq_left hlt]
            congr 1
            funext i
            apply Fin.ext
            dsimp only [f]; rw [hσ i]; simp [pack, htf]
          · refine Finset.prod_bij'
              (fun t ht => (e1 σ).symm ⟨t, by
                have hnf : ¬ σ.1 t = false := (Finset.mem_filter.mp ht).2
                cases h : σ.1 t <;> simp_all⟩)
              (fun k _ => (e1 σ k).val)
              (fun _ _ => Finset.mem_univ _)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(e1 σ k).2]⟩)
              (fun t ht => by simp)
              (fun k _ => by simp)
              (fun t ht => ?_)
            have hnf : ¬ σ.1 t = false := (Finset.mem_filter.mp ht).2
            have hge : ∀ i : Fin 4, T.dims i ≤ (f ((σs, a), b) t i).val := fun i => by
              dsimp only [f]; rw [hσ i]; simp [pack, hnf]
            have hnotlt : ¬ ∀ i : Fin 4, (f ((σs, a), b) t i).val < T.dims i := by
              intro h; have := h 0; have := hge 0; omega
            dsimp only [Tensor4.dsum]
            rw [dite_eq_right hnotlt, dite_eq_left hge]
            congr 1
            funext i
            apply Fin.ext
            dsimp only [f]; rw [hσ i]; simp [pack, hnf]
        simp only [Rval, tmul_apply, hsh1, one_mul, hprod]
      · have hsh0 : shared (Fin 4) (Pattern m j.val) F σs = 0 :=
          ite_eq_right hconst
        simp only [Rval, tmul_apply, hsh0, zero_mul]
        push Not at hconst
        obtain ⟨i₁, i₂, hne⟩ := hconst
        have hne_fn : (σs i₁).1 ≠ (σs i₂).1 := fun heq => hne (Subtype.ext heq)
        obtain ⟨t, ht⟩ : ∃ t : Fin m, (σs i₁).1 t ≠ (σs i₂).1 t := by
          by_contra hall; push Not at hall; exact hne_fn (funext hall)
        have hf0 : (Tensor4.dsum T S).val (f ((σs, a), b) t) = 0 := by
          simp only [Tensor4.dsum]
          split_ifs with h1 h2
          · exfalso
            have hb1 : (σs i₁).1 t = false := by
              by_contra hnf
              have hge1 : T.dims i₁ ≤ (f ((σs, a), b) t i₁).val := by simp [f, pack, hnf]
              have := h1 i₁; omega
            have hb2 : (σs i₂).1 t = false := by
              by_contra hnf
              have hge2 : T.dims i₂ ≤ (f ((σs, a), b) t i₂).val := by simp [f, pack, hnf]
              have := h1 i₂; omega
            exact ht (hb1.trans hb2.symm)
          · exfalso
            have hb1 : (σs i₁).1 t = true := by
              cases h : (σs i₁).1 t
              · have hlt1 : (f ((σs, a), b) t i₁).val < T.dims i₁ := by simp [f, pack, h]
                have := h2 i₁; omega
              · rfl
            have hb2 : (σs i₂).1 t = true := by
              cases h : (σs i₂).1 t
              · have hlt2 : (f ((σs, a), b) t i₂).val < T.dims i₂ := by simp [f, pack, h]
                have := h2 i₂; omega
              · rfl
            exact ht (hb1.trans hb2.symm)
          · rfl
        exact Finset.prod_eq_zero (Finset.mem_univ t) hf0
    rw [hval_eq] at hres_raw
    have hq_res : q Rraw.obj ≤ q ((toRaw P (Tensor4.dsum T S)).power m).obj := q.res hres_raw
    rw [hR_price, Raw.power_obj, q.pow] at hq_res
    exact hq_res
  · -- Upper bound: `Rraw ≥_Res Uj`
    let σOf : ∀ i : Fin 4, (Fin m → Fin ((Tensor4.dsum T S).dims i)) → (Fin m → Bool) :=
      fun i v t => decide (T.dims i ≤ (v t).val)
    let defaultPat : Pattern m j.val := Classical.arbitrary (Pattern m j.val)
    let toPat : ∀ i : Fin 4, (Fin m → Fin ((Tensor4.dsum T S).dims i)) → Pattern m j.val :=
      fun i v =>
        if h : (Finset.univ.filter (fun t => σOf i v t = true)).card = j.val then
          ⟨σOf i v, h⟩
        else defaultPat
    let g0 : ∀ i : Fin 4, (Fin m → Fin ((Tensor4.dsum T S).dims i)) → Fin (m - j.val) →
        Fin (T.dims i) :=
      fun i v k =>
        let t := (e0 (toPat i v) k).val
        if ht : (v t).val < T.dims i then ⟨(v t).val, ht⟩
        else ⟨0, by
          by_contra h0
          have hz : T.dims i = 0 := by omega
          apply hT; intro y; exact Fin.elim0 (hz ▸ y i)⟩
    let g1 : ∀ i : Fin 4, (Fin m → Fin ((Tensor4.dsum T S).dims i)) → Fin j.val →
        Fin (S.dims i) :=
      fun i v k =>
        let t := (e1 (toPat i v) k).val
        if ht : T.dims i ≤ (v t).val then
          ⟨(v t).val - T.dims i, by
            have hlt : (v t).val < T.dims i + S.dims i := (v t).isLt; omega⟩
        else ⟨0, by
          by_contra h0
          have hz : S.dims i = 0 := by omega
          apply hS; intro y; exact Fin.elim0 (hz ▸ y i)⟩
    let g : (Fin m → ∀ i, Fin ((Tensor4.dsum T S).dims i)) →
        (((Fin 4 → Pattern m j.val) × (Fin (m - j.val) → ∀ i, Fin (T.dims i))) ×
        (Fin j.val → ∀ i, Fin (S.dims i))) :=
      fun x =>
        ((fun i => toPat i (fun t => x t i),
          fun k i => g0 i (fun t => x t i) k),
         fun k i => g1 i (fun t => x t i) k)
    have hloc : (Lds.pow m).Local ((Lpat.prod LT).prod LS) g := by
      intro s x y hxy
      have hsite : ∀ i : Fin 4, s = P i → (fun t => x t i) = (fun t => y t i) := fun i hi =>
        funext fun t => hxy t i hi
      refine ⟨⟨fun i hi => ?_, fun k i hi => ?_⟩, fun k i hi => ?_⟩
      · dsimp only [g]; rw [hsite i hi]
      · dsimp only [g]; rw [hsite i hi]
      · dsimp only [g]; rw [hsite i hi]
    let ind : (Fin m → ∀ i, Fin ((Tensor4.dsum T S).dims i)) → F :=
      fun x => ∏ i : Fin 4,
        if (Finset.univ.filter (fun t => σOf i (fun t' => x t' i) t = true)).card = j.val
        then (1 : F) else 0
    have hpure_ind : (Lds.pow m).Pure ind := by
      refine Layout.pure_prod (s := Finset.univ)
        (T := fun i (x : Fin m → ∀ k, Fin ((Tensor4.dsum T S).dims k)) =>
          if (Finset.univ.filter (fun t => σOf i (fun t' => x t' i) t = true)).card = j.val
          then (1 : F) else 0) (fun i _ => ?_)
      refine ⟨{P i}, 1, fun s x => if s = P i then
          (if (Finset.univ.filter (fun t => σOf i (fun t' => x t' i) t = true)).card = j.val
           then (1 : F) else 0) else 1, fun s => ?_, fun x => by simp⟩
      intro x y hxy
      by_cases hs : s = P i
      · subst hs
        have hfun : (fun t => x t i) = (fun t => y t i) := funext fun t => hxy t i rfl
        simp [hfun]
      · simp [hs]
    have hres_raw : ((Lpat.prod LT).prod LS).Res Rval (Lds.pow m)
        (fun x => Rval (g x) * ind x) :=
      Layout.res_pull_mul Rval hloc hpure_ind
    have hval_eq : (fun x => Rval (g x) * ind x) = Uj := by
      funext x
      by_cases hall_w : ∀ i : Fin 4,
          (Finset.univ.filter (fun t => σOf i (fun t' => x t' i) t = true)).card = j.val
      · have hind1 : ind x = 1 :=
          Finset.prod_eq_one fun i _ => by simp [hall_w i]
        have htoPat : ∀ i, (toPat i (fun t => x t i)).1 = σOf i (fun t => x t i) := fun i => by
          simp [toPat, hall_w i]
        by_cases hsame : ∀ i₁ i₂ : Fin 4, toPat i₁ (fun t => x t i₁) = toPat i₂ (fun t => x t i₂)
        · let σ := toPat 0 (fun t => x t 0)
          have hσ_eq : ∀ i, toPat i (fun t => x t i) = σ := fun i => hsame i 0
          have hsh1 : shared (Fin 4) (Pattern m j.val) F (g x).1.1 = 1 :=
            ite_eq_left hsame
          have hw0 : (Finset.univ.filter (fun t : Fin m => T.dims 0 ≤ (x t 0).val)).card = j.val := by
            have := hall_w 0
            simpa only [σOf, decide_eq_true_eq] using this
          have hUj : Uj x = tpi (fun _ : Fin m => (Tensor4.dsum T S).val) x := by simp [Uj, hw0]
          rw [hind1, mul_one, hUj]
          simp only [Rval, tmul_apply, hsh1, one_mul]
          symm
          simp only [tpi_apply]
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
            (p := fun t : Fin m => σ.1 t = false)]
          congr 1
          · refine Finset.prod_bij'
              (fun t ht => (e0 σ).symm ⟨t, (Finset.mem_filter.mp ht).2⟩)
              (fun k _ => (e0 σ k).val)
              (fun _ _ => Finset.mem_univ _)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 σ k).2⟩)
              (fun t ht => by simp)
              (fun k _ => by simp)
              (fun t ht => ?_)
            have htf : σ.1 t = false := (Finset.mem_filter.mp ht).2
            have hlt : ∀ i : Fin 4, (x t i).val < T.dims i := fun i => by
              have hti : σOf i (fun t' => x t' i) t = false := by
                rw [← htoPat i, hσ_eq i]; exact htf
              simp only [σOf, decide_eq_false_iff_not, not_le] at hti
              exact hti
            dsimp only [Tensor4.dsum]
            rw [dite_eq_left hlt]
            congr 1
            funext i
            apply Fin.ext
            dsimp only [g, g0]
            have ht_eq : (e0 (toPat i (fun t' => x t' i)) ((e0 σ).symm ⟨t, htf⟩)).val = t := by
              rw [hσ_eq i]; simp
            split_ifs with h'
            · simp only [ht_eq]
            · exact absurd (ht_eq.symm ▸ hlt i) h'
          · refine Finset.prod_bij'
              (fun t ht => (e1 σ).symm ⟨t, by
                have hnf : ¬ σ.1 t = false := (Finset.mem_filter.mp ht).2
                cases h : σ.1 t <;> simp_all⟩)
              (fun k _ => (e1 σ k).val)
              (fun _ _ => Finset.mem_univ _)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(e1 σ k).2]⟩)
              (fun t ht => by simp)
              (fun k _ => by simp)
              (fun t ht => ?_)
            have hnf : ¬ σ.1 t = false := (Finset.mem_filter.mp ht).2
            have htt : σ.1 t = true := by cases h : σ.1 t <;> simp_all
            have hge : ∀ i : Fin 4, T.dims i ≤ (x t i).val := fun i => by
              have hti : σOf i (fun t' => x t' i) t = true := by
                rw [← htoPat i, hσ_eq i]; exact htt
              simpa [σOf] using hti
            have hnotlt : ¬ ∀ i : Fin 4, (x t i).val < T.dims i := by
              intro h; have := h 0; have := hge 0; omega
            dsimp only [Tensor4.dsum]
            rw [dite_eq_right hnotlt, dite_eq_left hge]
            congr 1
            funext i
            apply Fin.ext
            dsimp only [g, g1]
            have ht_eq : (e1 (toPat i (fun t' => x t' i)) ((e1 σ).symm ⟨t, htt⟩)).val = t := by
              rw [hσ_eq i]; simp
            split_ifs with h'
            · simp only [ht_eq]
            · exact absurd (ht_eq.symm ▸ hge i) h'
        · have hsh0 : shared (Fin 4) (Pattern m j.val) F (g x).1.1 = 0 :=
            ite_eq_right hsame
          simp only [Rval, tmul_apply, hsh0, zero_mul]
          symm
          push Not at hsame
          obtain ⟨i₁, i₂, hne⟩ := hsame
          have hne_val : σOf i₁ (fun t => x t i₁) ≠ σOf i₂ (fun t => x t i₂) := by
            intro heq
            apply hne
            apply Subtype.ext
            rw [htoPat i₁, htoPat i₂, heq]
          obtain ⟨t, ht⟩ : ∃ t, σOf i₁ (fun t' => x t' i₁) t ≠ σOf i₂ (fun t' => x t' i₂) t := by
            by_contra hall; push Not at hall; exact hne_val (funext hall)
          have hfactor0 : (Tensor4.dsum T S).val (x t) = 0 := by
            simp only [Tensor4.dsum]
            split_ifs with h1 h2
            · exfalso; apply ht
              have a1 : ¬ T.dims i₁ ≤ (x t i₁).val := not_le.mpr (h1 i₁)
              have a2 : ¬ T.dims i₂ ≤ (x t i₂).val := not_le.mpr (h1 i₂)
              simp [σOf, a1, a2]
            · exfalso; apply ht
              simp [σOf, h2 i₁, h2 i₂]
            · rfl
          have htpi0 : tpi (fun _ : Fin m => (Tensor4.dsum T S).val) x = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) hfactor0
          dsimp only [Uj]; rw [htpi0]; simp
      · push Not at hall_w
        obtain ⟨i₀, hi₀⟩ := hall_w
        have hind0 : ind x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hind0, mul_zero]
        symm
        by_cases hw0 : (Finset.univ.filter (fun t : Fin m => T.dims 0 ≤ (x t 0).val)).card = j.val
        · have hne_val : σOf 0 (fun t => x t 0) ≠ σOf i₀ (fun t => x t i₀) := by
            intro heq
            apply hi₀
            rw [← heq]
            simpa only [σOf, decide_eq_true_eq] using hw0
          obtain ⟨t, ht⟩ : ∃ t, σOf 0 (fun t' => x t' 0) t ≠ σOf i₀ (fun t' => x t' i₀) t := by
            by_contra hall; push Not at hall; exact hne_val (funext hall)
          have hfactor0 : (Tensor4.dsum T S).val (x t) = 0 := by
            simp only [Tensor4.dsum]
            split_ifs with h1 h2
            · exfalso; apply ht
              have a1 : ¬ T.dims 0 ≤ (x t 0).val := not_le.mpr (h1 0)
              have a2 : ¬ T.dims i₀ ≤ (x t i₀).val := not_le.mpr (h1 i₀)
              simp [σOf, a1, a2]
            · exfalso; apply ht
              simp [σOf, h2 0, h2 i₀]
            · rfl
          have htpi0 : tpi (fun _ : Fin m => (Tensor4.dsum T S).val) x = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) hfactor0
          dsimp only [Uj]; rw [htpi0]; simp
        · dsimp only [Uj]; simp [hw0]
    rw [hval_eq] at hres_raw
    have hq_res : q (Raw.of (Lds.pow m) Uj).obj ≤ q Rraw.obj := q.res hres_raw
    rwa [hR_price] at hq_res

private def phiOfPrice {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) (T : Tensor4 F) : ℝ :=
  if T.IsZero then 0 else (2 : ℝ) ^ (q (toObj P T) / q.width P)

private lemma phiOfPrice_pos {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) {T : Tensor4 F} (hT : ¬ T.IsZero) :
    0 < phiOfPrice q P T := by
  simp only [phiOfPrice, hT, ↓reduceIte]
  positivity

private lemma phiOfPrice_nonneg {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) (T : Tensor4 F) :
    0 ≤ phiOfPrice q P T := by
  by_cases hT : T.IsZero
  · simp [phiOfPrice, hT]
  · exact (phiOfPrice_pos q P hT).le

private lemma logb_phiOfPrice {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) {T : Tensor4 F} (hT : ¬ T.IsZero) :
    Real.logb 2 (phiOfPrice q P T) = q (toObj P T) / q.width P := by
  simp only [phiOfPrice, hT, ↓reduceIte]
  exact Real.logb_rpow (by norm_num) (by norm_num)

private lemma phiOfPrice_dsum_add {F : Type} [Field F] (q : Price F Tensor.Plane)
    (P : Fin 4 → Tensor.Plane) (hw : 0 < q.width P) (T S : Tensor4 F) :
    phiOfPrice q P (Tensor4.dsum T S) = phiOfPrice q P T + phiOfPrice q P S := by
  by_cases hT : T.IsZero
  · have heq : q (toObj P (Tensor4.dsum T S)) = q (toObj P S) :=
      le_antisymm (q.res (restricts_to_res P (dsum_of_left_isZero hT)))
                  (q.res (restricts_to_res P (dsum_res_right T S)))
    have hz : (Tensor4.dsum T S).IsZero ↔ S.IsZero := by
      constructor
      · intro hds; exact degenerates_isZero_of_src (dsum_res_right T S).toDegenerates hds
      · intro hS; exact degenerates_isZero_of_src (dsum_of_left_isZero hT).toDegenerates hS
    simp only [phiOfPrice, hT, ↓reduceIte, zero_add]
    by_cases hS : S.IsZero
    · simp [hz.mpr hS, hS]
    · simp [hz.not.mpr hS, hS, heq]
  · by_cases hS : S.IsZero
    · have heq : q (toObj P (Tensor4.dsum T S)) = q (toObj P T) :=
        le_antisymm (q.res (restricts_to_res P (dsum_of_right_isZero hS)))
                    (q.res (restricts_to_res P (dsum_res_left T S)))
      have hz : (Tensor4.dsum T S).IsZero ↔ T.IsZero := by
        constructor
        · intro hds; exact degenerates_isZero_of_src (dsum_res_left T S).toDegenerates hds
        · intro hT'; exact degenerates_isZero_of_src (dsum_of_right_isZero hS).toDegenerates hT'
      simp only [phiOfPrice, hS, ↓reduceIte, add_zero, hz.not.mpr hT, hT, heq]
    · have hds_ne : ¬ (Tensor4.dsum T S).IsZero := fun hds =>
        hT (degenerates_isZero_of_src (dsum_res_left T S).toDegenerates hds)
      set a : ℝ := phiOfPrice q P T
      set b : ℝ := phiOfPrice q P S
      set c : ℝ := phiOfPrice q P (Tensor4.dsum T S)
      have ha : 0 < a := phiOfPrice_pos q P hT
      have hb : 0 < b := phiOfPrice_pos q P hS
      have hc : 0 < c := phiOfPrice_pos q P hds_ne
      have hab : 0 < a + b := add_pos ha hb
      have hloga : Real.logb 2 a = q (toObj P T) / q.width P := logb_phiOfPrice q P hT
      have hlogb : Real.logb 2 b = q (toObj P S) / q.width P := logb_phiOfPrice q P hS
      have hlogc : Real.logb 2 c = q (toObj P (Tensor4.dsum T S)) / q.width P :=
        logb_phiOfPrice q P hds_ne
      have hlog_eq : Real.logb 2 c = Real.logb 2 (a + b) := by
        apply le_antisymm
        · -- Upper bound: `logb 2 c ≤ logb 2 (a + b)`
          refine StrassenSpectrumTask.Helper.le_of_forall_logb_div_nat (by norm_num : (0 : ℝ) ≤ 1) 1 ?_
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          let Lds := layout4 P (Tensor4.dsum T S).dims
          let U : Fin (m + 1) → (Fin m → ∀ i : Fin 4, Fin ((Tensor4.dsum T S).dims i)) → F :=
            fun j x =>
              if (Finset.univ.filter (fun t : Fin m => T.dims 0 ≤ (x t 0).val)).card = j.val then
                tpi (fun _ : Fin m => (Tensor4.dsum T S).val) x
              else 0
          have hsum_U : (∑ j : Fin (m + 1), U j) =
              tpi (fun _ : Fin m => (Tensor4.dsum T S).val) := by
            funext x
            rw [Finset.sum_apply]
            let k := (Finset.univ.filter (fun t : Fin m => T.dims 0 ≤ (x t 0).val)).card
            have hk : k < m + 1 := Nat.lt_succ_of_le
              ((Finset.card_filter_le _ _).trans (by simp))
            rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (m + 1))]
            · dsimp only [U]; simp [k]
            · intro j _ hne
              have hne' : k ≠ j.val := fun h => hne (Fin.ext h.symm)
              dsimp only [U]; simp [k, hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsupp : (Lds.pow m).supp ⊆ Set.range P :=
            (Lds.supp_pow m).trans (layout4_supp_subset P _)
          obtain ⟨j, hj⟩ := q.summation (Lds.pow m) U P hsupp
          rw [hsum_U] at hj
          have hlhs : q (Raw.of (Lds.pow m) (tpi (fun _ : Fin m => (Tensor4.dsum T S).val))).obj =
              (m : ℝ) * q (toObj P (Tensor4.dsum T S)) := by
            have hraw : Raw.of (Lds.pow m) (tpi (fun _ : Fin m => (Tensor4.dsum T S).val)) =
                (toRaw P (Tensor4.dsum T S)).power m := rfl
            rw [hraw, Raw.power_obj, q.pow]; rfl
          rw [hlhs] at hj
          have hslice := (dsum_pow_slice_bounds q P T S hT hS m j).2
          have hbits : bits (Fin (m + 1)) = Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) := by
            simp [bits_eq]
          rw [hbits] at hj
          have hcomb : (m : ℝ) * q (toObj P (Tensor4.dsum T S)) ≤
              q.width P * Real.logb 2 (Nat.choose m j.val : ℝ) +
                ((m - j.val : ℕ) : ℝ) * q (toObj P T) + (j.val : ℝ) * q (toObj P S) +
                q.width P * Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) :=
            hj.trans (add_le_add hslice le_rfl)
          have hterm_le : (Nat.choose m j.val : ℝ) * a ^ (m - j.val) * b ^ j.val ≤ (a + b) ^ m := by
            rw [add_pow]
            have hle := Finset.single_le_sum
              (f := fun k => a ^ k * b ^ (m - k) * (Nat.choose m k : ℝ))
              (fun k _ => by positivity) (Finset.mem_range.mpr (show m - j.val < m + 1 by omega))
            have hj_le : j.val ≤ m := Nat.le_of_lt_succ j.isLt
            have hsub : m - (m - j.val) = j.val := Nat.sub_sub_self hj_le
            have hch : Nat.choose m (m - j.val) = Nat.choose m j.val := Nat.choose_symm hj_le
            rw [hsub, hch] at hle
            linarith
          have hch_pos : (0 : ℝ) < (Nat.choose m j.val : ℝ) := by
            exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
          have hlog_term : Real.logb 2 (Nat.choose m j.val : ℝ) +
              ((m - j.val : ℕ) : ℝ) * Real.logb 2 a + (j.val : ℝ) * Real.logb 2 b ≤
              (m : ℝ) * Real.logb 2 (a + b) := by
            have h1 : Real.logb 2 ((Nat.choose m j.val : ℝ) * a ^ (m - j.val) * b ^ j.val) ≤
                Real.logb 2 ((a + b) ^ m) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hterm_le
            rw [Real.logb_mul (mul_ne_zero hch_pos.ne' (pow_ne_zero _ ha.ne')) (pow_ne_zero _ hb.ne'),
                Real.logb_mul hch_pos.ne' (pow_ne_zero _ ha.ne'),
                Real.logb_pow, Real.logb_pow, Real.logb_pow] at h1
            exact h1
          have hdivw := div_le_div_of_nonneg_right hcomb hw.le
          have hrewrite : (m : ℝ) * Real.logb 2 c ≤
              (Real.logb 2 (Nat.choose m j.val : ℝ) +
                ((m - j.val : ℕ) : ℝ) * Real.logb 2 a + (j.val : ℝ) * Real.logb 2 b) +
                Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) := by
            rw [hlogc, hloga, hlogb]
            have : (m : ℝ) * (q (toObj P (Tensor4.dsum T S)) / q.width P) =
                ((m : ℝ) * q (toObj P (Tensor4.dsum T S))) / q.width P := by ring
            rw [this]
            refine hdivw.trans_eq ?_
            field_simp [hw.ne']
          have hstep : (m : ℝ) * Real.logb 2 c ≤
              (m : ℝ) * Real.logb 2 (a + b) + Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) :=
            hrewrite.trans (add_le_add hlog_term le_rfl)
          have hfinal := div_le_div_of_nonneg_right hstep hm_pos.le
          rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hfinal
          simpa only [one_mul] using hfinal
        · -- Lower bound: `logb 2 (a + b) ≤ logb 2 c`
          refine StrassenSpectrumTask.Helper.le_of_forall_logb_div_nat (by norm_num : (0 : ℝ) ≤ 1) 1 ?_
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          let termR : Fin (m + 1) → ℝ := fun j =>
            (Nat.choose m j.val : ℝ) * a ^ (m - j.val) * b ^ j.val
          have hsum_eq : (a + b) ^ m = ∑ j : Fin (m + 1), termR j := by
            rw [add_pow, ← Fin.sum_univ_eq_sum_range]
            refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
            have hj_le : j.val ≤ m := Nat.le_of_lt_succ j.isLt
            have hrev : (Fin.revPerm j).val = m - j.val := by
              simp [Fin.revPerm, Fin.val_rev]
            simp only [termR, hrev, Nat.sub_sub_self hj_le, Nat.choose_symm hj_le]
            ring
          have hne_fin : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
            ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
          obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ termR hne_fin
          have hab_le : (a + b) ^ m ≤ ((m * 1 + 1 : ℕ) : ℝ) * termR j := by
            rw [hsum_eq]
            calc ∑ k : Fin (m + 1), termR k
                ≤ ∑ _k : Fin (m + 1), termR j :=
                  Finset.sum_le_sum fun k _ => hj_max k (Finset.mem_univ k)
              _ = ((m * 1 + 1 : ℕ) : ℝ) * termR j := by simp
          have hch_pos : (0 : ℝ) < (Nat.choose m j.val : ℝ) := by
            exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
          have hterm_pos : 0 < termR j := by dsimp [termR]; positivity
          have hlog_ab : (m : ℝ) * Real.logb 2 (a + b) ≤
              Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) +
                (Real.logb 2 (Nat.choose m j.val : ℝ) +
                  ((m - j.val : ℕ) : ℝ) * Real.logb 2 a + (j.val : ℝ) * Real.logb 2 b) := by
            have h1 : Real.logb 2 ((a + b) ^ m) ≤ Real.logb 2 (((m * 1 + 1 : ℕ) : ℝ) * termR j) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hab_le
            rw [Real.logb_pow,
                Real.logb_mul (by positivity) hterm_pos.ne'] at h1
            dsimp [termR] at h1
            rw [Real.logb_mul (mul_ne_zero hch_pos.ne' (pow_ne_zero _ ha.ne')) (pow_ne_zero _ hb.ne'),
                Real.logb_mul hch_pos.ne' (pow_ne_zero _ ha.ne'),
                Real.logb_pow, Real.logb_pow] at h1
            exact h1
          have hslice := (dsum_pow_slice_bounds q P T S hT hS m j).1
          have hdivw := div_le_div_of_nonneg_right hslice hw.le
          have hterm_le_c : Real.logb 2 (Nat.choose m j.val : ℝ) +
              ((m - j.val : ℕ) : ℝ) * Real.logb 2 a + (j.val : ℝ) * Real.logb 2 b ≤
              (m : ℝ) * Real.logb 2 c := by
            rw [hloga, hlogb, hlogc]
            have h1 : Real.logb 2 (Nat.choose m j.val : ℝ) +
                ((m - j.val : ℕ) : ℝ) * (q (toObj P T) / q.width P) +
                (j.val : ℝ) * (q (toObj P S) / q.width P) =
                (q.width P * Real.logb 2 (Nat.choose m j.val : ℝ) +
                  ((m - j.val : ℕ) : ℝ) * q (toObj P T) + (j.val : ℝ) * q (toObj P S)) / q.width P := by
              field_simp [hw.ne']
            rw [h1]
            exact hdivw.trans_eq (by ring)
          have hstep : (m : ℝ) * Real.logb 2 (a + b) ≤
              (m : ℝ) * Real.logb 2 c + Real.logb 2 ((m * 1 + 1 : ℕ) : ℝ) := by
            linarith
          have hfinal := div_le_div_of_nonneg_right hstep hm_pos.le
          rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hfinal
          simpa only [one_mul] using hfinal
      have h2c : (2 : ℝ) ^ Real.logb 2 c = c := Real.rpow_logb (by norm_num) (by norm_num) hc
      have h2ab : (2 : ℝ) ^ Real.logb 2 (a + b) = a + b := Real.rpow_logb (by norm_num) (by norm_num) hab
      rw [← h2c, hlog_eq, h2ab]

/-! ## 6. Main Theorem: 2D Euclidean Non-Tree Border Spectral Point Over Every Field -/

/-- For any field `F` and planar price `q : Price F Plane` with `q.d = dist`, the unit square
placement induces a border-monotone Strassen universal spectral point in `Δ(𝒯₄(F))`. -/
private def buildSquareSpectralPoint {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) : BorderSpectralPoint F where
  toFun := phiOfPrice q squareSites
  nonneg := phiOfPrice_nonneg q squareSites
  zero_of_isZero := fun T hT => by simp [phiOfPrice, hT]
  unit_eq := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hz : (Tensor4.unit (F := F) 0).IsZero := fun x => Fin.elim0 (x 0)
      simp [phiOfPrice, hz]
    · have hne : ¬ (Tensor4.unit (F := F) r).IsZero := fun h => by
        have h0 := h (fun _ => ⟨0, hr⟩)
        simp [Tensor4.unit] at h0
      have hw : 0 < q.width squareSites := lt_of_lt_of_le zero_lt_one (squareSites_width_ge_one q hq)
      simp only [phiOfPrice, hne, ↓reduceIte]
      rw [unit_price q squareSites hr, mul_div_cancel_left₀ _ hw.ne']
      exact Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hr)
  dsum_add := fun T S =>
    phiOfPrice_dsum_add q squareSites (lt_of_lt_of_le zero_lt_one (squareSites_width_ge_one q hq)) T S
  kron_mul := fun T S => by
    by_cases hT : T.IsZero
    · have hk : (Tensor4.kron T S).IsZero := (kron_isZero_iff T S).mpr (Or.inl hT)
      simp [phiOfPrice, hT, hk]
    · by_cases hS : S.IsZero
      · have hk : (Tensor4.kron T S).IsZero := (kron_isZero_iff T S).mpr (Or.inr hS)
        simp [phiOfPrice, hS, hk]
      · have hk : ¬ (Tensor4.kron T S).IsZero := by
          rw [kron_isZero_iff]; push Not; exact ⟨hT, hS⟩
        obtain ⟨h1, h2⟩ := kron_res_mul squareSites T S
        have hq_eq : q (toObj squareSites (Tensor4.kron T S)) =
            q (toObj squareSites T) + q (toObj squareSites S) := by
          have h12 : q (toObj squareSites (Tensor4.kron T S)) =
              q (toObj squareSites T * toObj squareSites S) :=
            le_antisymm (q.res h2) (q.res h1)
          rw [h12, q.mul ((toObj_eq_zero_iff squareSites T).not.mpr hT)
                         ((toObj_eq_zero_iff squareSites S).not.mpr hS)]
        simp only [phiOfPrice, hT, hS, hk, ↓reduceIte, hq_eq, add_div]
        exact Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
  mono_restrict := fun T S h => by
    by_cases hT : T.IsZero
    · rw [show phiOfPrice q squareSites T = 0 by simp [phiOfPrice, hT]]
      exact phiOfPrice_nonneg q squareSites S
    · have hS : ¬ S.IsZero := fun hS0 => hT (degenerates_isZero_of_src h.toDegenerates hS0)
      have hw : 0 < q.width squareSites := lt_of_lt_of_le zero_lt_one (squareSites_width_ge_one q hq)
      simp only [phiOfPrice, hT, hS, ↓reduceIte]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (q.res (restricts_to_res squareSites h)) hw.le)
  mono_degenerate := fun T S h => by
    by_cases hT : T.IsZero
    · rw [show phiOfPrice q squareSites T = 0 by simp [phiOfPrice, hT]]
      exact phiOfPrice_nonneg q squareSites S
    · have hS : ¬ S.IsZero := fun hS0 => hT (degenerates_isZero_of_src h hS0)
      have hw : 0 < q.width squareSites := lt_of_lt_of_le zero_lt_one (squareSites_width_ge_one q hq)
      simp only [phiOfPrice, hT, hS, ↓reduceIte]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (degenerates_price_le q squareSites h) hw.le)

/-- **Main Theorem (Direction 3, Rank #1)**:
Over **every field `F`** (in particular every positive-characteristic field `𝔽_p`), there exists
a border-monotone Strassen universal spectral point `φ : BorderSpectralPoint F` on order-4
tensors whose pairwise EPR wire metric `w(i, j) = log₂ φ(EPR_{ij})` realizes the exact
2D Euclidean unit square (`w 0 1 = w 1 2 = w 2 3 = w 3 0 ≥ 1/2`,
`w 0 2 = w 1 3 = √2 · w 0 1`). -/
theorem exists_euclidean_border_spectral_point (F : Type) [Field F] :
    ∃ φ : BorderSpectralPoint F,
      let w : Fin 4 → Fin 4 → ℝ := fun i j => Real.logb 2 (φ.toFun (Tensor4.wire i j 2))
      (1 / 2 : ℝ) ≤ w 0 1 ∧
      w 0 1 = w 1 2 ∧ w 1 2 = w 2 3 ∧ w 2 3 = w 3 0 ∧
      w 0 2 = Real.sqrt 2 * w 0 1 ∧
      w 1 3 = Real.sqrt 2 * w 0 1 := by
  obtain ⟨q, hq⟩ := CharPTensorPrice.plane_all_fields F
  refine ⟨buildSquareSpectralPoint q hq, ?_⟩
  have hw_ge : 1 ≤ q.width squareSites := squareSites_width_ge_one q hq
  have hw_pos : 0 < q.width squareSites := lt_of_lt_of_le zero_lt_one hw_ge
  have hw_le : q.width squareSites ≤ 2 := by
    have hpoly := StrassenSpectrumTask.Helper.polygon_width_le_half_perimeter q hq (by omega : 3 ≤ 4) squareSites
    have hperim : (∑ k : Fin 4, dist (squareSites k) (squareSites ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)) / 2 = 2 := by
      rw [Fin.sum_univ_four]
      have h0 := squareSites_dist_01
      have h1 := squareSites_dist_12
      have h2 := squareSites_dist_23
      have h3 := squareSites_dist_30
      norm_num [h0, h1, h2, h3]
    linarith
  have hwire : ∀ i j : Fin 4, i ≠ j →
      Real.logb 2 ((buildSquareSpectralPoint q hq).toFun (Tensor4.wire i j 2)) =
        dist (squareSites i) (squareSites j) / q.width squareSites := by
    intro i j hij
    have hne : ¬ (Tensor4.wire (F := F) i j 2).IsZero := fun h => by
      have h0 := h (fun m => ⟨0, by dsimp [Tensor4.wire]; split_ifs <;> omega⟩)
      simp [Tensor4.wire] at h0
    change Real.logb 2 (phiOfPrice q squareSites (Tensor4.wire i j 2)) = _
    rw [logb_phiOfPrice q squareSites hne, wire_price q squareSites hij (by omega : 1 ≤ 2)]
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hd : q.d (squareSites i) (squareSites j) = dist (squareSites i) (squareSites j) :=
      congrFun (congrFun hq (squareSites i)) (squareSites j)
    rw [hd, show ((2 : ℕ) : ℝ) = 2 by norm_num, hlog2, mul_one]
  dsimp only
  rw [hwire 0 1 (by decide), hwire 1 2 (by decide), hwire 2 3 (by decide),
      hwire 3 0 (by decide), hwire 0 2 (by decide), hwire 1 3 (by decide),
      squareSites_dist_01, squareSites_dist_12, squareSites_dist_23,
      squareSites_dist_30, squareSites_dist_02, squareSites_dist_13]
  refine ⟨?_, rfl, rfl, rfl, by ring, by ring⟩
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hw_pos]
  linarith

/-- Explicit Buneman 4-point tree-metric violation (`ratio = √2 > 1`) for the constructed
positive-characteristic / arbitrary-field spectral point. -/
theorem exists_buneman_sqrt2_spectral_point (F : Type) [Field F] :
    ∃ φ : BorderSpectralPoint F,
      let w : Fin 4 → Fin 4 → ℝ := fun i j => Real.logb 2 (φ.toFun (Tensor4.wire i j 2))
      0 < w 0 1 + w 2 3 ∧
      w 0 2 + w 1 3 = Real.sqrt 2 * max (w 0 1 + w 2 3) (w 0 3 + w 1 2) := by
  obtain ⟨φ, hge, h01, h12, h23, h02, h13⟩ := exists_euclidean_border_spectral_point F
  dsimp only at hge h01 h12 h23 h02 h13
  refine ⟨φ, ?_, ?_⟩
  · dsimp only
    linarith
  · dsimp only
    have hw03 : Real.logb 2 (φ.toFun (Tensor4.wire 0 3 2)) =
        Real.logb 2 (φ.toFun (Tensor4.wire 3 0 2)) := by
      have h1 : Tensor4.Restricts (Tensor4.wire (F := F) 3 0 2) (Tensor4.wire 0 3 2) := by
        refine ⟨fun i a b => if a.val = b.val then 1 else 0, fun x => ?_⟩
        let y0 : ∀ m : Fin 4, Fin ((Tensor4.wire (F := F) 3 0 2).dims m) :=
          fun m => ⟨(x m).val, by have := (x m).isLt; dsimp [Tensor4.wire] at *; fin_cases m <;> simpa using this⟩
        symm
        rw [Finset.sum_eq_single y0]
        · simp [Tensor4.wire, y0, eq_comm]
        · intro y _ hne
          have : ∃ m, (x m).val ≠ (y m).val := by
            by_contra hall; push Not at hall; apply hne; funext m; exact Fin.ext (hall m).symm
          obtain ⟨m, hm⟩ := this
          have hprod : (∏ k : Fin 4, (if (x k).val = (y k).val then (1 : F) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
          simp [hprod]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : Tensor4.Restricts (Tensor4.wire (F := F) 0 3 2) (Tensor4.wire 3 0 2) := by
        refine ⟨fun i a b => if a.val = b.val then 1 else 0, fun x => ?_⟩
        let y0 : ∀ m : Fin 4, Fin ((Tensor4.wire (F := F) 0 3 2).dims m) :=
          fun m => ⟨(x m).val, by have := (x m).isLt; dsimp [Tensor4.wire] at *; fin_cases m <;> simpa using this⟩
        symm
        rw [Finset.sum_eq_single y0]
        · simp [Tensor4.wire, y0, eq_comm]
        · intro y _ hne
          have : ∃ m, (x m).val ≠ (y m).val := by
            by_contra hall; push Not at hall; apply hne; funext m; exact Fin.ext (hall m).symm
          obtain ⟨m, hm⟩ := this
          have hprod : (∏ k : Fin 4, (if (x k).val = (y k).val then (1 : F) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
          simp [hprod]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact congrArg (Real.logb 2) (le_antisymm (φ.mono_restrict _ _ h1) (φ.mono_restrict _ _ h2))
    rw [hw03, ← h23, ← h12, ← h01, max_self, h02, h13]
    ring

end StrassenSpectrumTask

theorem Conjectures.ArxivProblems.StrassenEuclideanSpectrum : (by
  classical
  exact
    ∀ (F : Type) [Field F],
      ∃ φ : (Σ d : Fin 4 → ℕ, (∀ i : Fin 4, Fin (d i)) → F) → ℝ,
        (∀ T, 0 ≤ φ T) ∧
        (∀ d (v : (∀ i : Fin 4, Fin (d i)) → F), (∀ x, v x = 0) → φ ⟨d, v⟩ = 0) ∧
        (∀ r : ℕ, φ ⟨fun _ => r, fun x => if ∀ i j : Fin 4, x i = x j then 1 else 0⟩ = (r : ℝ)) ∧
        (∀ d₁ d₂ v₁ v₂,
          φ ⟨fun i => d₁ i + d₂ i, fun x =>
              if h1 : ∀ i, (x i).val < d₁ i then v₁ (fun i => ⟨(x i).val, h1 i⟩)
              else if h2 : ∀ i, d₁ i ≤ (x i).val then
                v₂ (fun i => ⟨(x i).val - d₁ i, by have hlt : (x i).val < d₁ i + d₂ i := (x i).isLt; have := h2 i; omega⟩)
              else 0⟩ = φ ⟨d₁, v₁⟩ + φ ⟨d₂, v₂⟩) ∧
        (∀ d₁ d₂ v₁ v₂,
          φ ⟨fun i => d₁ i * d₂ i, fun x =>
              v₁ (fun i => (finProdFinEquiv.symm (x i)).1) *
              v₂ (fun i => (finProdFinEquiv.symm (x i)).2)⟩ = φ ⟨d₁, v₁⟩ * φ ⟨d₂, v₂⟩) ∧
        (∀ d₁ d₂ v₁ v₂,
          (∃ (e : ℕ)
            (M : ∀ i : Fin 4, Fin (d₁ i) → Fin (d₂ i) → Polynomial F)
            (E : (∀ i : Fin 4, Fin (d₁ i)) → Polynomial F),
            ∀ x, Polynomial.X ^ e * Polynomial.C (v₁ x) + Polynomial.X ^ (e + 1) * E x =
              ∑ y, (∏ i : Fin 4, M i (x i) (y i)) * Polynomial.C (v₂ y)) →
          φ ⟨d₁, v₁⟩ ≤ φ ⟨d₂, v₂⟩) ∧
        (let w : Fin 4 → Fin 4 → ℝ := fun i j =>
           Real.logb 2 (φ ⟨fun m => if m = i ∨ m = j then 2 else 1,
                           fun x => if (x i : ℕ) = (x j : ℕ) then 1 else 0⟩)
         (1 / 2 : ℝ) ≤ w 0 1 ∧
         w 0 1 = w 1 2 ∧ w 1 2 = w 2 3 ∧ w 2 3 = w 3 0 ∧
         w 0 2 = Real.sqrt 2 * w 0 1 ∧
         w 1 3 = Real.sqrt 2 * w 0 1)) := by
  intro F _
  obtain ⟨φ, hge, h01, h12, h23, h02, h13⟩ :=
    StrassenSpectrumTask.exists_euclidean_border_spectral_point F
  refine ⟨fun T => φ.toFun ⟨T.1, T.2⟩,
    fun T => φ.nonneg ⟨T.1, T.2⟩,
    fun d v hv => φ.zero_of_isZero ⟨d, v⟩ hv,
    fun r => φ.unit_eq r,
    fun d₁ d₂ v₁ v₂ => φ.dsum_add ⟨d₁, v₁⟩ ⟨d₂, v₂⟩,
    fun d₁ d₂ v₁ v₂ => φ.kron_mul ⟨d₁, v₁⟩ ⟨d₂, v₂⟩,
    fun d₁ d₂ v₁ v₂ hdeg => φ.mono_degenerate ⟨d₁, v₁⟩ ⟨d₂, v₂⟩ hdeg,
    ?_⟩
  exact ⟨hge, h01, h12, h23, h02, h13⟩
