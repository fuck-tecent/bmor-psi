import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.TriangleLogSaving.N01c : (∀ (x0 : ℝ) (n : ℕ) (γ sval m : Fin n → ℝ) (s : ℂ),
  0 < x0 → 1 < s.re →
  let cpow : ℕ → ℂ → ℂ := fun k w =>
    Complex.exp (w * (Real.log (k : ℝ) : ℂ))
  let δ : ℕ → ℝ := fun k =>
    if k = 0 then 0
    else
      (-2 / Real.sqrt (k : ℝ)) *
        (∑ j : Fin n, m j *
          (cpow k (Complex.I * (sval j : ℂ)) - cpow k (Complex.I * (γ j : ℂ))).re) +
      (2 / (k : ℝ)) *
        (∑ j : Fin n, (m j) ^ 2 *
          (1 - Real.cos ((sval j - γ j) * Real.log (k : ℝ))))
  let ΛW : ℕ → ℝ := fun k =>
    ArithmeticFunction.vonMangoldt k *
      (1 + if x0 ≤ (k : ℝ) then δ k else 0)
  let G : ℂ → ℂ := fun w =>
    ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) * cpow (k + 1) (-w)
  let D : ℂ :=
    -(∑ j : Fin n, (m j : ℂ) *
        (G (s + (1 / 2 : ℂ) - Complex.I * (sval j : ℂ)) +
         G (s + (1 / 2 : ℂ) + Complex.I * (sval j : ℂ)) -
         G (s + (1 / 2 : ℂ) - Complex.I * (γ j : ℂ)) -
         G (s + (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)))) +
    (∑ j : Fin n, ((m j : ℂ) ^ 2) *
        (2 * G (s + 1) -
         G (s + 1 - Complex.I * ((sval j - γ j : ℝ) : ℂ)) -
         G (s + 1 + Complex.I * ((sval j - γ j : ℝ) : ℂ))))
  let P : ℂ :=
    ∑ k ∈ (Finset.range (⌈x0⌉₊)).filter (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) < x0),
      (ArithmeticFunction.vonMangoldt k : ℂ) * (δ k : ℂ) * cpow k (-s)
  Summable (fun k : ℕ => ‖(ΛW (k + 1) : ℂ) * cpow (k + 1) (-s)‖) ∧
  (∑' k : ℕ, (ΛW (k + 1) : ℂ) * cpow (k + 1) (-s)) = G s + D - P) := by
  intro x0 n γ t m s hx hs cp δ Λ G D P
  let A := fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)
  let H := fun (w : ℂ) (k : ℕ) => A (k+1) * cp (k+1) (-w)
  have hg (w : ℂ) (hw : 1 < w.re) : HasSum (H w) (G w) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hw
    rw [LSeriesSummable] at h
    have h' := (summable_nat_add_iff 1).mpr h
    have sm : Summable (H w) := by
      refine h'.congr fun k => ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), div_eq_mul_inv,
        ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (by exact_mod_cast Nat.succ_ne_zero k),
        ← Complex.natCast_log, mul_comm _ (-w)]
    exact sm.hasSum
  let I := fun u : ℝ => Complex.I * (u : ℂ)
  let B := fun (j : Fin n) (k : ℕ) => (m j:ℂ) *
    (H (s+1/2-I (t j)) k + H (s+1/2+I (t j)) k -
      H (s+1/2-I (γ j)) k - H (s+1/2+I (γ j)) k)
  let C := fun (j : Fin n) (k : ℕ) => (m j:ℂ)^2 *
    (2*H (s+1) k - H (s+1-I (t j-γ j)) k - H (s+1+I (t j-γ j)) k)
  have hd : HasSum (fun k => -(∑ j, B j k) + ∑ j, C j k) D := by
    have h1 (u : ℝ) := hg (s+1/2-I u) (by simp [I]; linarith)
    have h2 (u : ℝ) := hg (s+1/2+I u) (by simp [I]; linarith)
    have h3 (u : ℝ) := hg (s+1-I u) (by simp [I]; linarith)
    have h4 (u : ℝ) := hg (s+1+I u) (by simp [I]; linarith)
    have h5 := hg (s+1) (by simp; linarith)
    have hb (j : Fin n) := ((((h1 (t j)).add (h2 (t j))).sub (h1 (γ j))).sub
      (h2 (γ j))).mul_left (m j:ℂ)
    have hc (j : Fin n) := (((h5.mul_left 2).sub (h3 (t j-γ j))).sub
      (h4 (t j-γ j))).mul_left ((m j:ℂ)^2)
    exact (hasSum_sum (s:=Finset.univ) (fun j _ => hb j)).neg.add
      (hasSum_sum (s:=Finset.univ) (fun j _ => hc j))
  let Q := fun k : ℕ => if (k:ℝ) < x0 then A k * (δ k:ℂ) * cp k (-s) else 0
  have hq : HasSum (fun k => Q (k+1)) P := by
    have sq : HasSum Q P := by
      let S := (Finset.range (⌈x0⌉₊)).filter (fun k : ℕ => 1 ≤ k ∧ (k:ℝ) < x0)
      have e : P = ∑ k ∈ S, Q k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (if_pos (Finset.mem_filter.mp hk).2.2).symm
      rw [e]
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      by_cases h : (k:ℝ) < x0
      · by_cases h0 : k = 0
        · simp [Q,h0,δ]
        exact False.elim (hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr h),
          by omega,h⟩))
      simp [Q,h]
    have e := sq.summable.tsum_eq_zero_add
    rw [sq.tsum_eq, show Q 0 = 0 by simp [Q,δ], zero_add] at e
    rw [e]
    exact ((summable_nat_add_iff 1).mpr sq.summable).hasSum
  have point (k : ℕ) : -(∑ j, B j k) + ∑ j, C j k =
      A (k+1) * (δ (k+1):ℂ) * cp (k+1) (-s) := by
    let l := Real.log ((k+1:ℕ):ℝ)
    let r := Real.sqrt ((k+1:ℕ):ℝ)
    have kp : 0 < ((k+1:ℕ):ℝ) := by positivity
    have add (z w : ℂ) : cp (k+1) (z+w) = cp (k+1) z * cp (k+1) w := by
      unfold cp
      rw [add_mul,Complex.exp_add]
    have half : cp (k+1) (-(1/2)) = (r:ℂ)⁻¹ := by
      have e : r = Real.exp (l/2) := by rw [Real.exp_half, show Real.exp l = _ from Real.exp_log kp]
      rw [e,Complex.ofReal_exp,← Complex.exp_neg]
      change Complex.exp (-(1/2:ℂ)*(l:ℂ)) = _
      push_cast
      congr 1
      ring
    have one : cp (k+1) (-1) = (((k+1:ℕ):ℝ):ℂ)⁻¹ := by
      have h := congrArg Complex.ofReal (Real.exp_log kp)
      rw [Complex.ofReal_exp] at h
      unfold cp
      rw [neg_one_mul,Complex.exp_neg,h]
    have conj (u : ℝ) : cp (k+1) (-I u) = starRingEnd ℂ (cp (k+1) (I u)) := by
      simp only [cp,I,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
    have re (u : ℝ) : (cp (k+1) (I u)).re = Real.cos (u*l) := by
      unfold cp I
      rw [Complex.exp_re]
      simp [l]
    have pair (b : ℂ) (u : ℝ) :
        H (s+b-I u) k + H (s+b+I u) k =
          H s k * cp (k+1) (-b) * (2 * ((cp (k+1) (I u)).re:ℂ)) := by
      have hz (z : ℂ) : z + starRingEnd ℂ z = 2 * (z.re:ℂ) := by
        apply Complex.ext <;> simp <;> ring
      unfold H
      rw [show -(s+b-I u) = (-s + -b) + I u by ring,
          show -(s+b+I u) = (-s + -b) + -I u by ring,
          add, add (-s + -b) (-I u), add (-s) (-b),conj,← hz]
      ring
    let b := fun j => m j * (cp (k+1) (I (t j)) - cp (k+1) (I (γ j))).re
    let c := fun j => (m j)^2 * (1 - Real.cos ((t j-γ j)*l))
    have eb (j : Fin n) : B j k = H s k * (2/(r:ℂ)) * (b j:ℂ) := by
      unfold B b
      rw [← sub_add_eq_sub_sub, pair, pair, half, Complex.sub_re]
      push_cast
      ring
    have ec (j : Fin n) : C j k = H s k * (2/(((k+1:ℕ):ℝ):ℂ)) * (c j:ℂ) := by
      unfold C c
      rw [← sub_add_eq_sub_sub,pair,re,one]
      have he : H (s+1) k = H s k * (((k+1:ℕ):ℝ):ℂ)⁻¹ := by
        unfold H
        rw [show -(s+1) = -s + -1 by ring,add,one,mul_assoc]
      rw [he]
      push_cast
      ring
    have eq : δ (k+1) = (-2/r)*(∑ j, b j) + 2/((k+1:ℕ):ℝ)*(∑ j, c j) := by
      unfold δ
      rw [if_neg (Nat.succ_ne_zero k)]
    simp_rw [eb,ec]
    rw [← Finset.mul_sum,← Finset.mul_sum,eq]
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_ofNat,Complex.ofReal_sum,H]
    ring
  have res : HasSum (fun k : ℕ => (Λ (k+1):ℂ)*cp (k+1) (-s)) (G s + D - P) := by
    refine (((hg s hs).add hd).sub hq).congr_fun ?_
    intro k
    simp only [Pi.sub_apply,Pi.add_apply,point,Λ,Q,A,H]
    by_cases h : x0 ≤ ((k+1:ℕ):ℝ)
    · rw [if_pos h,if_neg (not_lt.mpr h)]
      push_cast
      ring
    · rw [if_neg h,if_pos (lt_of_not_ge h)]
      push_cast
      ring
  exact ⟨summable_norm_iff.mpr res.summable,res.tsum_eq⟩
