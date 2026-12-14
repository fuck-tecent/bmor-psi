import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.AlgebraicGeometry.PlaneCurves.BinaryForms
noncomputable section
namespace OAI
section
noncomputable section
namespace Nagata.W02
theorem natDegree_eval₂_le_totalDegree {σ K : Type*} [CommSemiring K]
    (P : MvPolynomial σ K) (f : σ → Polynomial K)
    (hf : ∀ i, (f i).natDegree ≤ 1) :
    (P.eval₂ Polynomial.C f).natDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  calc
    (Polynomial.C (P.coeff d) * ∏ i ∈ d.support, f i ^ d i).natDegree ≤
        (Polynomial.C (P.coeff d)).natDegree +
          (∏ i ∈ d.support, f i ^ d i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i ∈ d.support, f i ^ d i).natDegree := by simp
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i hi
      simpa using Polynomial.natDegree_pow_le_of_le (d i) (hf i)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
end Nagata.W02
end
end
end OAI
end

-- OAI.AlgebraicGeometry.PlaneCurves.ChartJets
noncomputable section
namespace OAI
namespace Nagata.W27
open scoped BigOperators
open MvPolynomial
variable {R : Type*} [CommRing R]
def directChartHom (c : Fin 3) : MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (Fin.insertNth (α := fun _ : Fin 3 => MvPolynomial (Fin 2) R) c 1 X)
end Nagata.W27
end OAI
end

-- DistinctDistances.TrackB.Recurrence
noncomputable section
namespace DistinctDistances.TrackB
open scoped BigOperators
theorem finite_affine_maximum_principle {ι : Type*} [DecidableEq ι]
    (indices interior : Finset ι) (R B : ι → ℝ)
    (transitions : ι → Finset ι) (a q : ι → ι → ℝ)
    (hsub : interior ⊆ indices)
    (hB : ∀ i ∈ indices, 0 < B i)
    (hR : ∀ i ∈ indices, 0 ≤ R i)
    (hend : ∀ i ∈ indices, i ∉ interior → R i ≤ B i)
    (htarget : ∀ i ∈ interior, transitions i ⊆ indices)
    (ha : ∀ i ∈ interior, ∀ j ∈ transitions i, 0 ≤ a i j)
    (hq : ∀ i ∈ interior, ∀ j ∈ transitions i, 0 ≤ q i j)
    (hbarrier : ∀ i ∈ interior, ∀ j ∈ transitions i,
      a i j + q i j * B j ≤ B i / 2)
    (hrec : ∀ i ∈ interior, ∃ j ∈ transitions i,
      R i ≤ a i j + q i j * R j) :
    ∀ i ∈ indices, R i ≤ B i := by
  intro i hi
  by_contra hbad
  have hi_gt : B i < R i := lt_of_not_ge hbad
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_max_image indices (fun j => R j / B j) ⟨i, hi⟩
  let T := R m / B m
  have hT : 1 < T :=
    lt_of_lt_of_le ((lt_div_iff₀ (hB i hi)).mpr (by simpa using hi_gt)) (hmax i hi)
  have hm_gt : B m < R m := by
    have := (lt_div_iff₀ (hB m hm)).mp hT
    simpa using this
  have hm_int : m ∈ interior := by
    by_contra hm_out
    exact (not_le_of_gt hm_gt) (hend m hm hm_out)
  obtain ⟨j, hj, hstep⟩ := hrec m hm_int
  have hj_indices := htarget m hm_int hj
  have hj_bound : R j ≤ T * B j :=
    (div_le_iff₀ (hB j hj_indices)).mp (hmax j hj_indices)
  have hTpos : 0 < T := lt_trans (by norm_num) hT
  have hintercept : a m j ≤ T * a m j := by
    nlinarith [ha m hm_int j hj]
  have hlinear : q m j * R j ≤ T * (q m j * B j) := by
    have := mul_le_mul_of_nonneg_left hj_bound (hq m hm_int j hj)
    nlinarith
  have hbar := mul_le_mul_of_nonneg_left (hbarrier m hm_int j hj) hTpos.le
  have hRm : R m = T * B m := by
    exact (div_mul_cancel₀ (R m) (hB m hm).ne').symm
  nlinarith [hB m hm]
theorem uniform_barriers_exist (r : ℕ) (hr : 2 ≤ r)
    (C C0 : ℝ) (hC : 1 ≤ C) (hC0 : 1 ≤ C0) :
    ∃ K B : ℕ → ℝ,
      (∀ h ≤ r, 0 < B h) ∧ 1 ≤ B 0 ∧ C0 ≤ B 0 ∧ B r = B 0 ∧
      (∀ h, 1 ≤ h → h < r → C0 < K h) ∧
      (∀ h i, 1 ≤ h → h < i → i < r → K i < K h) ∧
      (∀ h, 1 ≤ h → h < r → C * (1 + K h * B (h - 1)) ≤ B h / 2) ∧
      (∀ h i, 1 ≤ h → h < r → h < i → i ≤ r →
        C * B i / K h ^ (i - h) ≤ B h / 2) := by
  classical
  let c1 : ℝ := 4 * C + 4
  let κ : ℝ := 4 * C * c1 + 4
  let b0 : ℝ := C0 + 1
  let K : ℕ → ℝ := fun h => b0 * κ ^ (r - h)
  let B : ℕ → ℝ := fun h =>
    if h = r then b0 else b0 * ∏ j ∈ Finset.range h, (c1 * K (j + 1))
  have hb0 : 1 ≤ b0 := by dsimp [b0]; linarith
  have hb0pos : 0 < b0 := lt_of_lt_of_le (by norm_num) hb0
  have hCpos : 0 < C := by linarith
  have hc1 : 4 * C ≤ c1 := by dsimp [c1]; linarith
  have hc1pos : 0 < c1 := by dsimp [c1]; linarith
  have hc1one : 1 ≤ c1 := by dsimp [c1]; linarith
  have hκgt : 1 < κ := by dsimp [κ, c1]; nlinarith [hC]
  have hκpos : 0 < κ := lt_trans (by norm_num) hκgt
  have hκone : 1 ≤ κ := hκgt.le
  have hκtwice : 2 * C * c1 ≤ κ := by
    dsimp [κ]
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ c1 by linarith)]
  have hκc1 : c1 ≤ κ := by
    dsimp [κ]
    nlinarith [hC, hc1pos]
  have hKpos (h : ℕ) : 0 < K h := by
    dsimp [K, b0]
    exact mul_pos (by linarith) (pow_pos hκpos _)
  have hKge1 (h : ℕ) : 1 ≤ K h := by
    have hp : 1 ≤ κ ^ (r - h) := one_le_pow₀ hκone
    have hmul := mul_le_mul_of_nonneg_left hp hb0pos.le
    calc
      1 ≤ b0 := hb0
      _ = b0 * 1 := by simp
      _ ≤ b0 * κ ^ (r - h) := hmul
  have hKbase (h : ℕ) : b0 ≤ K h := by
    have hp : 1 ≤ κ ^ (r - h) := one_le_pow₀ hκone
    change b0 ≤ b0 * κ ^ (r - h)
    calc
      b0 = b0 * 1 := by simp
      _ ≤ b0 * κ ^ (r - h) := mul_le_mul_of_nonneg_left hp hb0pos.le
  have hKstep (h : ℕ) (hh : h < r) : K h = κ * K (h + 1) := by
    have hexp : r - h = (r - (h + 1)) + 1 := by omega
    simp only [K]
    rw [hexp, pow_succ]
    nlinarith
  have hKdec (h : ℕ) (hh : h < r) : K (h + 1) < K h := by
    have hmul := mul_lt_mul_of_pos_right hκgt (hKpos (h + 1))
    calc
      K (h + 1) = 1 * K (h + 1) := by simp
      _ < κ * K (h + 1) := by simpa using hmul
      _ = K h := (hKstep h hh).symm
  have hKmono (h i : ℕ) (hhi : h < i) (hir : i < r) : K i < K h := by
    have hbound : ∀ n, h + 1 ≤ n → n < r → K n ≤ K (h + 1) := by
      intro n hle
      induction n, hle using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ n hle ih =>
          intro hn
          exact (hKdec n (by omega)).le.trans (ih (by omega))
    have hstart : h + 1 ≤ i := by omega
    exact (hbound i hstart hir).trans_lt (hKdec h (by omega))
  have hKratio (h j : ℕ) (hhj : h < j) (hj : j < r) :
      κ * K j ≤ K h := by
    have hstep := hKstep h (by omega)
    have hmono : K j ≤ K (h + 1) := by
      by_cases heq : j = h + 1
      · simpa [heq]
      · have hlt' : h + 1 < j := by omega
        exact (hKmono (h + 1) j hlt' hj).le
    calc
      κ * K j ≤ κ * K (h + 1) := mul_le_mul_of_nonneg_left hmono hκpos.le
      _ = K h := hstep.symm
  have hBend : B r = b0 := by simp [B]
  have hBformula (h : ℕ) (hh : h < r) :
      B h = b0 * ∏ j ∈ Finset.range h, (c1 * K (j + 1)) := by
    simp [B, ne_of_lt hh]
  have hBzero : B 0 = b0 := by
    simp [B, show 0 ≠ r by omega]
  have hBrec (h : ℕ) (hh : 1 ≤ h) (hhr : h < r) :
      B h = c1 * K h * B (h - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    simp [B, show n + 1 ≠ r by omega, show n ≠ r by omega,
      Nat.succ_sub_one, Finset.prod_range_succ, mul_assoc, mul_comm, mul_left_comm]
  have prod_range_pos (n : ℕ) (f : ℕ → ℝ)
      (hf : ∀ j, j < n → 0 < f j) : 0 < ∏ j ∈ Finset.range n, f j := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        exact mul_pos (ih (fun j hj => hf j (by omega))) (hf n (by omega))
  have hfactorpos (j : ℕ) : 0 < c1 * K (j + 1) :=
    mul_pos hc1pos (hKpos (j + 1))
  have hBpos (h : ℕ) (hh : h < r) : 0 < B h := by
    rw [hBformula h hh]
    apply mul_pos hb0pos
    exact prod_range_pos h (fun j => c1 * K (j + 1)) (fun j hj => hfactorpos j)
  have hfactorge (j : ℕ) : 1 ≤ c1 * K j := by
    have hmul := mul_le_mul_of_nonneg_left (hKge1 j) hc1pos.le
    calc
      1 ≤ c1 := hc1one
      _ = c1 * 1 := by simp
      _ ≤ c1 * K j := hmul
  have hBbase : ∀ h, h < r → b0 ≤ B h := by
    intro h
    induction h with
    | zero =>
        intro hh
        rw [hBzero]
    | succ n ih =>
        intro hh
        rw [hBrec (n + 1) (by omega) hh]
        have hprev := ih (by omega)
        have hgrow : B n ≤ c1 * K (n + 1) * B n := by
          calc
            B n = 1 * B n := by simp
            _ ≤ (c1 * K (n + 1)) * B n :=
              mul_le_mul_of_nonneg_right (hfactorge (n + 1)) (hBpos n (by omega)).le
        exact hprev.trans hgrow
  have hBge1 (h : ℕ) (hh : h < r) : 1 ≤ B h :=
    le_trans hb0 (hBbase h hh)
  have hlow (h : ℕ) (hh : 1 ≤ h) (hhr : h < r) :
      C * (1 + K h * B (h - 1)) ≤ B h / 2 := by
    have hrec := hBrec h hh hhr
    have hprev : 1 ≤ B (h - 1) := hBge1 (h - 1) (by omega)
    have hKh : 1 ≤ K h := hKge1 h
    have hX : 1 ≤ K h * B (h - 1) := by
      calc
        1 ≤ K h := hKh
        _ = K h * 1 := by simp
        _ ≤ K h * B (h - 1) := by
          exact mul_le_mul_of_nonneg_left hprev (hKpos h).le
    have hcoeff := mul_le_mul_of_nonneg_right (show 2 * C ≤ c1 by linarith)
      (show 0 ≤ K h * B (h - 1) by positivity)
    have hrec' : B h = c1 * (K h * B (h - 1)) := by rw [hrec]; nlinarith
    nlinarith [hX, hcoeff, hrec']
  have hBhighDiff (h : ℕ) : ∀ d, 1 ≤ d → h + d < r →
      C * B (h + d) ≤ B h / 2 * K h ^ d := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
        intro hsum
        by_cases hd0 : d = 0
        · subst d
          have hrec := hBrec (h + 1) (by omega) hsum
          have hrecNorm : B (h + 1) = c1 * K (h + 1) * B h := by
            simpa using hrec
          have hratio := hKratio h (h + 1) (by omega) hsum
          have hscaled := mul_le_mul_of_nonneg_right hκtwice (hKpos (h + 1)).le
          have hcoeff : C * (c1 * K (h + 1)) ≤ K h / 2 := by
            nlinarith [hscaled, hratio]
          have hbase : C * B (h + 1) ≤ B h / 2 * K h := by
            calc
              C * B (h + 1) = (C * (c1 * K (h + 1))) * B h := by
                rw [hrecNorm]
                nlinarith
              _ ≤ (K h / 2) * B h :=
                mul_le_mul_of_nonneg_right hcoeff (hBpos h (by omega)).le
              _ = B h / 2 * K h := by nlinarith
          have hexp : 0 + 1 = (1 : ℕ) := rfl
          rw [hexp, pow_one]
          exact hbase
        · have hdpos : 1 ≤ d := by omega
          have hprev := ih hdpos (by omega)
          have hrec := hBrec (h + (d + 1)) (by omega) hsum
          have hrecNorm : B (h + (d + 1)) =
              c1 * K (h + (d + 1)) * B (h + d) := by
            have hsub : h + (d + 1) - 1 = h + d := by omega
            simpa [hsub] using hrec
          have hratio := hKratio h (h + (d + 1)) (by omega) hsum
          have hfactor : c1 * K (h + (d + 1)) ≤ K h := by
            calc
              c1 * K (h + (d + 1)) ≤ κ * K (h + (d + 1)) :=
                mul_le_mul_of_nonneg_right hκc1 (hKpos _).le
              _ ≤ K h := hratio
          have hterm : 0 ≤ B h / 2 * K h ^ d :=
            mul_nonneg (div_nonneg (hBpos h (by omega)).le (by norm_num))
              (pow_pos (hKpos h) _).le
          calc
            C * B (h + (d + 1)) =
                (c1 * K (h + (d + 1))) * (C * B (h + d)) := by
              rw [hrecNorm]
              nlinarith
            _ ≤ (c1 * K (h + (d + 1))) * (B h / 2 * K h ^ d) :=
              mul_le_mul_of_nonneg_left hprev (mul_pos hc1pos (hKpos _)).le
            _ ≤ K h * (B h / 2 * K h ^ d) :=
              mul_le_mul_of_nonneg_right hfactor hterm
            _ = B h / 2 * K h ^ (d + 1) := by rw [pow_succ]; nlinarith
  have hBhigh (h i : ℕ) (hhi : h < i) (hir : i < r) :
      C * B i ≤ B h / 2 * K h ^ (i - h) := by
    have hdiff : i = h + (i - h) := by omega
    have hpos : 1 ≤ i - h := by omega
    have hsum : h + (i - h) < r := by omega
    rw [hdiff]
    rw [show (h + (i - h)) - h = i - h by omega]
    exact hBhighDiff h (i - h) hpos hsum
  have hambientHigh (h : ℕ) (hh : 1 ≤ h) (hhr : h < r) :
      C * B r ≤ B h / 2 * K h ^ (r - h) := by
    have hrec := hBrec h hh hhr
    have hprev : b0 ≤ B (h - 1) := hBbase (h - 1) (by omega)
    have hKh : 1 ≤ K h := hKge1 h
    have hc1Kh : 2 * C ≤ c1 * K h := by
      have hc1' : 2 * C ≤ c1 := by dsimp [c1]; linarith
      calc
        2 * C ≤ c1 := hc1'
        _ = c1 * 1 := by simp
        _ ≤ c1 * K h := mul_le_mul_of_nonneg_left hKh hc1pos.le
    have hdouble : 2 * C * b0 ≤ B h := by
      calc
        2 * C * b0 ≤ (c1 * K h) * b0 :=
          mul_le_mul_of_nonneg_right hc1Kh hb0pos.le
        _ ≤ (c1 * K h) * B (h - 1) :=
          mul_le_mul_of_nonneg_left hprev (mul_pos hc1pos (hKpos h)).le
        _ = B h := by rw [hrec]
    have hhalf : C * b0 ≤ B h / 2 := by linarith
    have hpow : 1 ≤ K h ^ (r - h) := one_le_pow₀ hKh
    calc
      C * B r = C * b0 := by rw [hBend]
      _ ≤ B h / 2 := hhalf
      _ = B h / 2 * 1 := by simp
      _ ≤ B h / 2 * K h ^ (r - h) :=
        mul_le_mul_of_nonneg_left hpow
          (div_nonneg (hBpos h hhr).le (by norm_num))
  refine ⟨K, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    by_cases heq : h = r
    · subst h
      rw [hBend]
      exact hb0pos
    · exact hBpos h (by omega)
  · simpa [B, b0, show 0 ≠ r by omega] using hb0
  · have hc0b0 : C0 ≤ b0 := by dsimp [b0]; linarith
    simpa [B, show 0 ≠ r by omega] using hc0b0
  · calc
      B r = b0 := hBend
      _ = B 0 := hBzero.symm
  · intro h hh hhr
    have hC0ltb0 : C0 < b0 := by dsimp [b0]; linarith
    exact hC0ltb0.trans_le (hKbase h)
  · intro h i hh hhi hir
    exact hKmono h i hhi hir
  · exact hlow
  · intro h i hh hhr hhi hir
    have hbound : C * B i ≤ B h / 2 * K h ^ (i - h) := by
      rcases lt_or_eq_of_le hir with hi | hi
      · exact hBhigh h i hhi hi
      · subst i
        exact hambientHigh h hh hhr
    exact (div_le_iff₀ (pow_pos (hKpos h) _)).2 hbound
theorem concentration_recurrence_bound (r : ℕ) (hr : 2 ≤ r)
    (C C0 : ℝ) (hC : 1 ≤ C) (hC0 : 1 ≤ C0) :
    ∃ K B : ℕ → ℝ,
      (∀ h ≤ r, 0 < B h) ∧
      (∀ h, 1 ≤ h → h < r → C0 < K h) ∧
      ∀ (ambient : Bool) (R : ℕ → ℝ),
        (∀ h ≤ r, 0 ≤ R h) → R 0 ≤ 1 →
        (ambient = true → R r ≤ C0) →
        (∀ h, 1 ≤ h → h < r →
          R h ≤ C * (1 + K h * R (h - 1)) ∨
          ∃ i, h < i ∧ (i < r ∨ (ambient = true ∧ i = r)) ∧
            R h ≤ C * R i / K h ^ (i - h)) →
        ∀ h, (h < r ∨ (ambient = true ∧ h = r)) → R h ≤ B h := by
  classical
  obtain ⟨K, B, hB, hB0, hC0B, hBr, hK, _, hlow, hhigh⟩ :=
    uniform_barriers_exist r hr C C0 hC hC0
  refine ⟨K, B, hB, hK, ?_⟩
  intro ambient R hR hR0 hRr hrec
  let indices := Finset.range r ∪ if ambient = true then {r} else ∅
  let interior := (Finset.range r).erase 0
  let transitions : ℕ → Finset ℕ := fun h => indices.filter (fun j => j = h - 1 ∨ h < j)
  let a : ℕ → ℕ → ℝ := fun h j => if j = h - 1 then C else 0
  let q : ℕ → ℕ → ℝ := fun h j =>
    if j = h - 1 then C * K h else C / K h ^ (j - h)
  have hindices (j : ℕ) : j ∈ indices ↔ j < r ∨ (ambient = true ∧ j = r) := by
    by_cases hamb : ambient = true <;> simp [indices, hamb, or_comm]
  have hinterior (j : ℕ) : j ∈ interior ↔ 1 ≤ j ∧ j < r := by
    simp only [interior, Finset.mem_erase, Finset.mem_range]
    omega
  have hKpos (h : ℕ) (hh : h ∈ interior) : 0 < K h := by
    have hi := (hinterior h).mp hh
    linarith [hK h hi.1 hi.2]
  have hCnonneg : 0 ≤ C := by linarith
  have hmax := finite_affine_maximum_principle indices interior R B transitions a q
    (by
      intro h hh
      exact (hindices h).mpr (Or.inl ((hinterior h).mp hh).2))
    (by
      intro h hh
      exact hB h (by have := (hindices h).mp hh; omega))
    (by
      intro h hh
      exact hR h (by have := (hindices h).mp hh; omega))
    (by
      intro h hh hnot
      rcases (hindices h).mp hh with hh | ⟨hamb, rfl⟩
      · have hz : h = 0 := by
          have hn := mt (hinterior h).mpr hnot
          omega
        simpa [hz] using hR0.trans hB0
      · exact (hRr hamb).trans (hBr.symm ▸ hC0B))
    (by intro h hh; exact Finset.filter_subset _ _)
    (by
      intro h hh j hj
      dsimp [a]
      split
      · exact hCnonneg
      · exact le_rfl)
    (by
      intro h hh j hj
      dsimp [q]
      split
      · exact mul_nonneg hCnonneg (hKpos h hh).le
      · exact div_nonneg hCnonneg (pow_pos (hKpos h hh) _).le)
    (by
      intro h hh j hj
      obtain ⟨hjmem, hj⟩ := Finset.mem_filter.mp hj
      have hi := (hinterior h).mp hh
      by_cases hjlow : j = h - 1
      · subst j
        simpa [a, q, mul_add, mul_assoc] using hlow h hi.1 hi.2
      · have hlt : h < j := hj.resolve_left hjlow
        have hjle : j ≤ r := by have := (hindices j).mp hjmem; omega
        simpa [a, q, hjlow, div_mul_eq_mul_div] using hhigh h j hi.1 hi.2 hlt hjle)
    (by
      intro h hh
      have hi := (hinterior h).mp hh
      rcases hrec h hi.1 hi.2 with hstep | ⟨j, hj, hjavail, hstep⟩
      · refine ⟨h - 1, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨(hindices (h - 1)).mpr (Or.inl (by omega)), Or.inl rfl⟩
        · simpa [a, q, mul_add, mul_assoc] using hstep
      · have hjlow : j ≠ h - 1 := by omega
        refine ⟨j, Finset.mem_filter.mpr ⟨(hindices j).mpr hjavail, Or.inr hj⟩, ?_⟩
        simpa [a, q, hjlow, div_mul_eq_mul_div] using hstep)
  intro h hh
  exact hmax h ((hindices h).mpr hh)
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackD.LinesCore
noncomputable section
namespace DistinctDistances
namespace TrackD
namespace LinesCore
open Finset
lemma rpow_step (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (x : ℝ) (hx : 0 ≤ x) :
    x ^ (1 - α) + (1 - α) * (x + 1) ^ (-α) ≤ (x + 1) ^ (1 - α) := by
  have hx1 : 0 < x + 1 := by linarith
  have hs : (-1 : ℝ) ≤ -1 / (x + 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one hx1]; linarith
  have hb := rpow_one_add_le_one_add_mul_self hs (by linarith : (0 : ℝ) ≤ 1 - α)
    (by linarith : 1 - α ≤ 1)
  have e1 : (1 : ℝ) + -1 / (x + 1) = x / (x + 1) := by field_simp; ring
  rw [e1, Real.div_rpow hx hx1.le] at hb
  have hpos : 0 < (x + 1) ^ (1 - α) := Real.rpow_pos_of_pos hx1 _
  rw [div_le_iff₀ hpos] at hb
  have hy : (x + 1) ^ (1 - α) = (x + 1) ^ (-α) * (x + 1) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add hx1, Real.rpow_one]
  rw [hy] at hb ⊢
  have e2 : (1 + (1 - α) * (-1 / (x + 1))) * ((x + 1) ^ (-α) * (x + 1)) =
      (x + 1) ^ (-α) * (x + 1) - (1 - α) * (x + 1) ^ (-α) := by
    field_simp; ring
  rw [e2] at hb
  linarith
lemma sum_rpow_neg_le (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 1) ^ (-α) ≤ (J : ℝ) ^ (1 - α) / (1 - α) := by
  have hα : 0 < 1 - α := by linarith
  induction J with
  | zero => simp [Real.zero_rpow hα.ne']
  | succ J ih =>
    rw [sum_range_succ]
    have hstep := rpow_step α h0 h1 (J : ℝ) (Nat.cast_nonneg J)
    push_cast
    rw [le_div_iff₀ hα] at ih ⊢
    rw [add_mul]
    nlinarith
lemma rpow_pow_eq (x r : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ r) ^ n = x ^ (r * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
lemma holder_layer (J : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ j ∈ range J, a j ^ ((2 : ℝ) / 3)) ^ 3 ≤
      16 * (J : ℝ) ^ ((1 : ℝ) / 2) * ∑ j ∈ range J, ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * a j ^ 2 := by
  have hj : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  set f : ℕ → ℝ := fun j => a j ^ ((2 : ℝ) / 3) * ((j : ℝ) + 1) ^ ((1 : ℝ) / 2)
  set g : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2))
  have hfg : ∀ j, a j ^ ((2 : ℝ) / 3) = f j * g j := by
    intro j
    simp only [f, g, mul_assoc, ← Real.rpow_add (hj j)]
    norm_num
  have hpq : Real.HolderConjugate 3 (3 / 2) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (range J) hpq
    (f := f) (g := g) (fun j _ => mul_nonneg (Real.rpow_nonneg (ha j) _)
      (Real.rpow_nonneg (hj j).le _)) (fun j _ => Real.rpow_nonneg (hj j).le _)
  have hf3 : ∀ j, f j ^ (3 : ℝ) = ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * a j ^ 2 := by
    intro j
    simp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (ha j) _) (Real.rpow_nonneg (hj j).le _),
      ← Real.rpow_mul (ha j),
      ← Real.rpow_mul (hj j).le]
    norm_num
    ring
  have hg3 : ∀ j, g j ^ ((3 : ℝ) / 2) = ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
    intro j
    simp only [g]
    rw [← Real.rpow_mul (hj j).le]
    norm_num
  simp only [hf3, hg3] at hH
  have hS2 := sum_rpow_neg_le (3 / 4) (by norm_num) (by norm_num) J
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hS2
  set S1 := ∑ j ∈ range J, ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * a j ^ 2
  set S2 := ∑ j ∈ range J, ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ))
  have hS1 : 0 ≤ S1 := sum_nonneg fun j _ => by positivity
  have hS2n : 0 ≤ S2 := sum_nonneg fun j _ => by positivity
  have hsum : ∑ j ∈ range J, a j ^ ((2 : ℝ) / 3) = ∑ j ∈ range J, f j * g j :=
    sum_congr rfl fun j _ => hfg j
  have hT0 : 0 ≤ ∑ j ∈ range J, a j ^ ((2 : ℝ) / 3) :=
    sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  rw [hsum] at hT0 ⊢
  have hcube := pow_le_pow_left₀ hT0 hH 3
  rw [mul_pow, rpow_pow_eq _ _ hS1, rpow_pow_eq _ _ hS2n] at hcube
  norm_num at hcube
  have hS2sq : S2 ^ 2 ≤ (4 * (J : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    apply pow_le_pow_left₀ hS2n
    have : (J : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * (J : ℝ) ^ ((1 : ℝ) / 4) := by ring
    linarith
  have hJ : (4 * (J : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (J : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [mul_pow, rpow_pow_eq _ _ (Nat.cast_nonneg J)]
    norm_num
  calc (∑ j ∈ range J, f j * g j) ^ 3 ≤ S1 * S2 ^ 2 := hcube
    _ ≤ S1 * (16 * (J : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [← hJ]; exact mul_le_mul_of_nonneg_left hS2sq hS1
    _ = 16 * (J : ℝ) ^ ((1 : ℝ) / 2) * S1 := by ring
lemma sum_succ_mul_sq_le (J : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hanti : ∀ i j, i ≤ j → a j ≤ a i) :
    ∑ j ∈ range J, ((j : ℝ) + 1) * a j ^ 2 ≤ (∑ j ∈ range J, a j) ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ]
    have hlow : (J : ℝ) * a J ≤ ∑ j ∈ range J, a j := by
      have : ∑ _j ∈ range J, a J ≤ ∑ j ∈ range J, a j :=
        sum_le_sum fun j hj => hanti j J (mem_range.mp hj).le
      simpa using this
    have haJ := ha J
    nlinarith
lemma absorb (X A T N C : ℝ) (hX : 0 ≤ X) (hA : 0 < A) (hT : 0 ≤ T) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (h : X ≤ 2 * C * (X / A) ^ ((2 : ℝ) / 3) * T + 2 * C * N) :
    X ≤ 4 * C * N + 64 * C ^ 3 * T ^ 3 / A ^ 2 := by
  have hT3 : 0 ≤ 64 * C ^ 3 * T ^ 3 / A ^ 2 := by positivity
  by_cases h4 : X ≤ 4 * C * N
  · linarith
  push Not at h4
  set y := (X / A) ^ ((1 : ℝ) / 3) with hy
  have hXA : 0 ≤ X / A := div_nonneg hX hA.le
  have hy0 : 0 ≤ y := Real.rpow_nonneg hXA _
  have hy3 : y ^ 3 = X / A := by
    rw [hy, rpow_pow_eq _ _ hXA]; norm_num
  have hy2 : (X / A) ^ ((2 : ℝ) / 3) = y ^ 2 := by
    rw [hy, rpow_pow_eq _ _ hXA]; norm_num
  rw [hy2] at h
  have hXeq : X = A * y ^ 3 := by rw [hy3]; field_simp
  have hlt : A * y ^ 3 < 4 * C * y ^ 2 * T := by nlinarith
  have hypos : 0 < y := by
    rcases hy0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hlt; simp at hlt
  have hAy : A * y < 4 * C * T := by
    have hy2pos : 0 < y ^ 2 := by positivity
    nlinarith
  have hy_le : y ≤ 4 * C * T / A := by rw [le_div_iff₀ hA]; linarith
  have hcube : y ^ 3 ≤ (4 * C * T / A) ^ 3 := pow_le_pow_left₀ hy0 hy_le 3
  rw [hXeq]
  calc A * y ^ 3 ≤ A * (4 * C * T / A) ^ 3 := mul_le_mul_of_nonneg_left hcube hA.le
    _ = 64 * C ^ 3 * T ^ 3 / A ^ 2 := by field_simp; ring
    _ ≤ 4 * C * N + 64 * C ^ 3 * T ^ 3 / A ^ 2 := by nlinarith
section Abstract
open scoped Classical
variable {ι κ : Type*}
noncomputable def sig (R : ι → κ → Prop) (L : Finset ι) (n : ι → ℕ) (H : κ) : ℝ :=
  ∑ ℓ ∈ L.filter (fun ℓ => R ℓ H), (n ℓ : ℝ)
noncomputable def layer (L : Finset ι) (n : ι → ℕ) (j : ℕ) : ℝ :=
  ((L.filter (fun ℓ => j < n ℓ)).card : ℝ)
lemma layer_nonneg (L : Finset ι) (n : ι → ℕ) (j : ℕ) : 0 ≤ layer L n j := Nat.cast_nonneg _
lemma layer_anti (L : Finset ι) (n : ι → ℕ) (i j : ℕ) (hij : i ≤ j) :
    layer L n j ≤ layer L n i := by
  unfold layer
  exact_mod_cast card_le_card (fun ℓ hℓ => by
    simp only [mem_filter] at hℓ ⊢; exact ⟨hℓ.1, lt_of_le_of_lt hij hℓ.2⟩)
lemma count_lt (m J : ℕ) (h : m ≤ J) :
    ∑ j ∈ range J, (if j < m then 1 else 0 : ℕ) = m := by
  rw [← card_filter]
  have : (range J).filter (fun j => j < m) = range m := by
    ext j; simp only [mem_filter, mem_range]; constructor
    · exact fun h' => h'.2
    · exact fun h' => ⟨lt_of_lt_of_le h' h, h'⟩
  rw [this, card_range]
lemma count_lt_le (m J : ℕ) : ∑ j ∈ range J, (if j < m then 1 else 0 : ℕ) ≤ m := by
  rw [← card_filter]
  calc ((range J).filter (fun j => j < m)).card ≤ (range m).card := by
        apply card_le_card; intro j; simp only [mem_filter, mem_range]; exact fun h' => h'.2
    _ = m := card_range m
lemma sum_layer_le (L : Finset ι) (n : ι → ℕ) (J : ℕ) :
    ∑ j ∈ range J, layer L n j ≤ ∑ ℓ ∈ L, (n ℓ : ℝ) := by
  unfold layer
  have hnat : ∑ j ∈ range J, (L.filter (fun ℓ => j < n ℓ)).card ≤ ∑ ℓ ∈ L, n ℓ := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_le_sum fun ℓ _ => count_lt_le (n ℓ) J
  exact_mod_cast hnat
lemma sum_sig_le_layers (R : ι → κ → Prop) (L : Finset ι) (G : Finset κ) (n : ι → ℕ) (J : ℕ)
    (hJ : ∀ ℓ ∈ L, ∀ H ∈ G, R ℓ H → n ℓ ≤ J) :
    ∑ H ∈ G, sig R L n H ≤
      ∑ j ∈ range J,
        ((((L.filter (fun ℓ => j < n ℓ)) ×ˢ G).filter (fun x => R x.1 x.2)).card : ℝ) := by
  unfold sig
  have hnat : ∑ H ∈ G, ∑ ℓ ∈ L.filter (fun ℓ => R ℓ H), n ℓ ≤
      ∑ j ∈ range J, (((L.filter (fun ℓ => j < n ℓ)) ×ˢ G).filter (fun x => R x.1 x.2)).card := by
    simp only [card_filter, sum_product, sum_filter]
    rw [sum_comm]
    calc ∑ ℓ ∈ L, ∑ H ∈ G, (if R ℓ H then n ℓ else 0)
        ≤ ∑ ℓ ∈ L, ∑ H ∈ G, ∑ j ∈ range J, (if j < n ℓ then (if R ℓ H then 1 else 0) else 0) := by
          apply sum_le_sum; intro ℓ hℓ; apply sum_le_sum; intro H hH
          by_cases hR : R ℓ H
          · simp only [hR, ite_true]
            exact le_of_eq (count_lt (n ℓ) J (hJ ℓ hℓ H hH hR)).symm
          · simp [hR]
      _ = ∑ ℓ ∈ L, ∑ j ∈ range J, ∑ H ∈ G,
            (if j < n ℓ then (if R ℓ H then 1 else 0) else 0) := by
          apply sum_congr rfl; intro ℓ _; exact sum_comm
      _ = ∑ j ∈ range J, ∑ ℓ ∈ L, ∑ H ∈ G,
            (if j < n ℓ then (if R ℓ H then 1 else 0) else 0) := sum_comm
      _ = ∑ j ∈ range J, ∑ ℓ ∈ L, (if j < n ℓ then ∑ H ∈ G, (if R ℓ H then 1 else 0) else 0) := by
          apply sum_congr rfl; intro j _; apply sum_congr rfl; intro ℓ _
          split_ifs <;> simp
  exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using hnat)
lemma group_bound (R : ι → κ → Prop) (L : Finset ι) (G : Finset κ) (n : ι → ℕ)
    (C₁ N A : ℝ) (J : ℕ) (hC₁ : 0 < C₁) (hA : 0 < A) (hN : 0 ≤ N)
    (hinc : ∀ L' ⊆ L, ((((L' ×ˢ G).filter (fun x => R x.1 x.2)).card : ℝ) ≤
      C₁ * (((L'.card : ℝ) * G.card) ^ ((2 : ℝ) / 3) + L'.card + G.card)))
    (hmass : ∑ ℓ ∈ L, (n ℓ : ℝ) ≤ N)
    (hσ : ∀ H ∈ G, A ≤ sig R L n H)
    (hJ : ∀ ℓ ∈ L, ∀ H ∈ G, R ℓ H → n ℓ ≤ J)
    (hCJ : C₁ * J ≤ A / 2) :
    ∑ H ∈ G, sig R L n H ≤
      4 * C₁ * N + 64 * C₁ ^ 3 * (∑ j ∈ range J, layer L n j ^ ((2 : ℝ) / 3)) ^ 3 / A ^ 2 := by
  set X := ∑ H ∈ G, sig R L n H with hXdef
  set T := ∑ j ∈ range J, layer L n j ^ ((2 : ℝ) / 3) with hTdef
  set F : ℝ := (G.card : ℝ) with hFdef
  have hsig0 : ∀ H, 0 ≤ sig R L n H := fun H => sum_nonneg fun ℓ _ => Nat.cast_nonneg _
  have hX0 : 0 ≤ X := sum_nonneg fun H _ => hsig0 H
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => Real.rpow_nonneg (layer_nonneg L n j) _
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have hAF : A * F ≤ X := by
    have h' : ∑ _H ∈ G, A ≤ X := sum_le_sum hσ
    rw [sum_const, nsmul_eq_mul] at h'
    linarith [h']
  have hFX : F ≤ X / A := by rw [le_div_iff₀ hA]; linarith
  have h1 := sum_sig_le_layers R L G n J hJ
  have h2 : ∑ j ∈ range J,
      ((((L.filter (fun ℓ => j < n ℓ)) ×ˢ G).filter (fun x => R x.1 x.2)).card : ℝ) ≤
      ∑ j ∈ range J, C₁ * (layer L n j ^ ((2 : ℝ) / 3) * F ^ ((2 : ℝ) / 3) + layer L n j + F) := by
    apply sum_le_sum; intro j _
    have h' := hinc (L.filter (fun ℓ => j < n ℓ)) (filter_subset _ _)
    rw [Real.mul_rpow (Nat.cast_nonneg _) hF0] at h'
    exact h'
  have h3 : ∑ j ∈ range J, C₁ * (layer L n j ^ ((2 : ℝ) / 3) * F ^ ((2 : ℝ) / 3) + layer L n j + F)
      = C₁ * (F ^ ((2 : ℝ) / 3) * T + ∑ j ∈ range J, layer L n j + J * F) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul, hTdef]
    ring
  have hlay := (sum_layer_le L n J).trans hmass
  have hFr : F ^ ((2 : ℝ) / 3) ≤ (X / A) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hF0 hFX (by norm_num)
  have hJF : C₁ * ((J : ℝ) * F) ≤ X / 2 := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    calc C₁ * ((J : ℝ) * F) = (C₁ * J) * F := by ring
      _ ≤ (A / 2) * (X / A) := mul_le_mul hCJ hFX hF0 (by positivity)
      _ = X / 2 := by field_simp
  have hmain : X ≤ 2 * C₁ * (X / A) ^ ((2 : ℝ) / 3) * T + 2 * C₁ * N := by
    have hle : X ≤ C₁ * (F ^ ((2 : ℝ) / 3) * T + ∑ j ∈ range J, layer L n j + J * F) := by
      rw [← h3]; exact h1.trans h2
    have hstep : C₁ * (F ^ ((2 : ℝ) / 3) * T) ≤ C₁ * ((X / A) ^ ((2 : ℝ) / 3) * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFr hT0) hC₁.le
    nlinarith
  exact absorb X A T N C₁ hX0 hA hT0 hN hC₁.le hmain
lemma sum_range_eq_ite (m J : ℕ) (h : m ≤ J) (c : ℕ → ℝ) :
    ∑ j ∈ range m, c j = ∑ j ∈ range J, (if j < m then c j else 0) := by
  rw [← sum_filter]
  congr 1
  ext j; simp only [mem_filter, mem_range]; constructor
  · exact fun h' => ⟨lt_of_lt_of_le h' h, h'⟩
  · exact fun h' => h'.2
lemma sum_ite_lt_le (U m : ℕ) (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ u ∈ range U, (if u < m then g u else 0) ≤ ∑ u ∈ range m, g u := by
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u; simp only [mem_filter, mem_range]; exact fun h' => h'.2
  · exact fun u _ _ => hg u
lemma layer_u_bound (W : ℝ) (hW : 0 ≤ W) (u j Ju : ℕ) (hJu : (Ju : ℝ) ≤ W / ((u : ℝ) + 1))
    (hj : j < Ju) :
    (Ju : ℝ) ^ ((1 : ℝ) / 2) ≤ W ^ ((1 : ℝ) / 2) * ((u : ℝ) + 1) ^ (-((1 : ℝ) / 2)) ∧
      u < ⌊W / ((j : ℝ) + 1)⌋₊ := by
  have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  constructor
  · calc (Ju : ℝ) ^ ((1 : ℝ) / 2) ≤ (W / ((u : ℝ) + 1)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hJu (by norm_num)
      _ = W ^ ((1 : ℝ) / 2) * ((u : ℝ) + 1) ^ (-((1 : ℝ) / 2)) := by
          rw [Real.div_rpow hW hu1.le, Real.rpow_neg hu1.le, div_eq_mul_inv]
  · have hj' : ((j : ℝ) + 1) ≤ Ju := by exact_mod_cast hj
    have h1 : ((j : ℝ) + 1) * ((u : ℝ) + 1) ≤ W := by
      have := hj'.trans hJu
      rw [le_div_iff₀ hu1] at this; linarith
    have h2 : ((u + 1 : ℕ) : ℝ) ≤ W / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj1]; push_cast; linarith
    have h3 := Nat.le_floor h2
    omega
theorem planes_weighted_sum (R : ι → κ → Prop) (L : Finset ι) (G : Finset κ) (n : ι → ℕ)
    (h : κ → ℕ) (C₀ C₁ M N A : ℝ) (U : ℕ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hA : 0 < A)
    (hN : 0 ≤ N)
    (hinc : ∀ L' ⊆ L, ∀ G' ⊆ G, ((((L' ×ˢ G').filter (fun x => R x.1 x.2)).card : ℝ) ≤
      C₁ * (((L'.card : ℝ) * G'.card) ^ ((2 : ℝ) / 3) + L'.card + G'.card)))
    (hocc : ∀ ℓ ∈ L, ∀ H ∈ G, R ℓ H → (n ℓ : ℝ) * h H ≤ C₀ * M ^ 2)
    (hmass : ∑ ℓ ∈ L, (n ℓ : ℝ) ≤ N)
    (hσ : ∀ H ∈ G, A ≤ sig R L n H)
    (hσh : ∀ H ∈ G, sig R L n H ≤ h H)
    (hU : ∀ H ∈ G, h H ≤ U)
    (habs : 2 * C₁ * C₀ * M ^ 2 ≤ A ^ 2) :
    ∑ H ∈ G, (h H : ℝ) * sig R L n H ≤
      4 * C₁ * N * U + 2048 * C₀ * C₁ ^ 3 * M ^ 2 * N ^ 2 / A ^ 2 := by
  set W := C₀ * M ^ 2 with hWdef
  have hW : 0 ≤ W := by positivity
  set Jstar := ⌊W / A⌋₊ with hJstar
  let Ju : ℕ → ℕ := fun u => min ⌊W / ((u : ℝ) + 1)⌋₊ Jstar
  have hJu_le : ∀ u, Ju u ≤ Jstar := fun u => min_le_right _ _
  have hJu_W : ∀ u : ℕ, (Ju u : ℝ) ≤ W / ((u : ℝ) + 1) := fun u =>
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hJstar_W : (Jstar : ℝ) ≤ W / A := Nat.floor_le (div_nonneg hW hA.le)
  set a : ℕ → ℝ := layer L n with hadef
  set T : ℕ → ℝ := fun u => ∑ j ∈ range (Ju u), a j ^ ((2 : ℝ) / 3) with hTdef
  have hb : ∑ H ∈ G, (h H : ℝ) * sig R L n H =
      ∑ u ∈ range U, ∑ H ∈ G.filter (fun H => u < h H), sig R L n H := by
    have : ∀ H ∈ G, (h H : ℝ) * sig R L n H =
        ∑ u ∈ range U, (if u < h H then sig R L n H else 0) := by
      intro H hH
      have hc := count_lt (h H) U (hU H hH)
      have hc' : (h H : ℝ) = ∑ u ∈ range U, (if u < h H then (1 : ℝ) else 0) := by
        exact_mod_cast hc.symm
      rw [hc', sum_mul]
      apply sum_congr rfl; intro u _; split_ifs <;> simp
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro u _
    rw [sum_filter]
  have hgroup : ∀ u ∈ range U, ∑ H ∈ G.filter (fun H => u < h H), sig R L n H ≤
      4 * C₁ * N + 64 * C₁ ^ 3 * T u ^ 3 / A ^ 2 := by
    intro u _
    apply group_bound R L (G.filter (fun H => u < h H)) n C₁ N A (Ju u) hC₁ hA hN
    · intro L' hL'; exact hinc L' hL' _ (filter_subset _ _)
    · exact hmass
    · intro H hH; exact hσ H (mem_filter.mp hH).1
    · intro ℓ hℓ H hH hR
      obtain ⟨hHG, huH⟩ := mem_filter.mp hH
      have hocc' := hocc ℓ hℓ H hHG hR
      have hn0 : (0 : ℝ) ≤ n ℓ := Nat.cast_nonneg _
      have hhu : ((u : ℝ) + 1) ≤ h H := by exact_mod_cast huH
      have hhA : A ≤ h H := (hσ H hHG).trans (hσh H hHG)
      apply le_min
      · apply Nat.le_floor
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      · apply Nat.le_floor
        rw [le_div_iff₀ hA]
        nlinarith
    · have : (C₁ : ℝ) * Ju u ≤ C₁ * (W / A) :=
        mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hJu_le u)).trans hJstar_W) hC₁.le
      have h2 : C₁ * (W / A) ≤ A / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hA (by norm_num)]
        nlinarith
      linarith
  have ha0 : ∀ j, 0 ≤ a j := fun j => layer_nonneg L n j
  have hasum : ∑ j ∈ range Jstar, a j ≤ N := (sum_layer_le L n Jstar).trans hmass
  have hasum0 : 0 ≤ ∑ j ∈ range Jstar, a j := sum_nonneg fun j _ => ha0 j
  set c : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * a j ^ 2 with hcdef
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hT3 : ∀ u, T u ^ 3 ≤
      16 * ∑ j ∈ range Jstar, c j * (if j < Ju u then (Ju u : ℝ) ^ ((1 : ℝ) / 2) else 0) := by
    intro u
    have hh := holder_layer (Ju u) a ha0
    show (∑ j ∈ range (Ju u), a j ^ ((2 : ℝ) / 3)) ^ 3 ≤ _
    refine hh.trans (le_of_eq ?_)
    rw [sum_range_eq_ite (Ju u) Jstar (hJu_le u), mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl; intro j _
    split_ifs with hj
    · simp only [c]; ring
    · simp
  have hinner : ∀ j, ∑ u ∈ range U, (if j < Ju u then (Ju u : ℝ) ^ ((1 : ℝ) / 2) else 0) ≤
      2 * W * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2)) := by
    intro j
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    set m := ⌊W / ((j : ℝ) + 1)⌋₊
    have hpt : ∀ u ∈ range U, (if j < Ju u then (Ju u : ℝ) ^ ((1 : ℝ) / 2) else 0) ≤
        (if u < m then W ^ ((1 : ℝ) / 2) * ((u : ℝ) + 1) ^ (-((1 : ℝ) / 2)) else 0) := by
      intro u _
      by_cases hj : j < Ju u
      · obtain ⟨h1, h2⟩ := layer_u_bound W hW u j (Ju u) (hJu_W u) hj
        have h2' : u < m := h2
        rw [if_pos hj, if_pos h2']; exact h1
      · rw [if_neg hj]; split_ifs <;> positivity
    refine (sum_le_sum hpt).trans ?_
    refine (sum_ite_lt_le U m _ (fun u => by positivity)).trans ?_
    rw [← mul_sum]
    have hs := sum_rpow_neg_le (1 / 2) (by norm_num) (by norm_num) m
    have hm : (m : ℝ) ≤ W / ((j : ℝ) + 1) := Nat.floor_le (by positivity)
    have hm2 : (m : ℝ) ^ (1 - (1 : ℝ) / 2) ≤ W ^ ((1 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2)) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      calc (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (W / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num)
        _ = _ := by rw [Real.div_rpow hW hj1.le, Real.rpow_neg hj1.le, div_eq_mul_inv]
    have hWW : W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2) = W := by
      rw [← Real.rpow_add' hW (by norm_num)]; norm_num
    calc W ^ ((1 : ℝ) / 2) * ∑ u ∈ range m, ((u : ℝ) + 1) ^ (-((1 : ℝ) / 2))
        ≤ W ^ ((1 : ℝ) / 2) * ((m : ℝ) ^ (1 - (1 : ℝ) / 2) / (1 - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ W ^ ((1 : ℝ) / 2) *
            ((W ^ ((1 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2))) / (1 - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hm2 (by norm_num)
      _ = 2 * (W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2)) * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2)) := by
          ring
      _ = 2 * W * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2)) := by rw [hWW]
  have hsumT : ∑ u ∈ range U, T u ^ 3 ≤ 32 * W * N ^ 2 := by
    calc ∑ u ∈ range U, T u ^ 3
        ≤ ∑ u ∈ range U, 16 * ∑ j ∈ range Jstar,
            c j * (if j < Ju u then (Ju u : ℝ) ^ ((1 : ℝ) / 2) else 0) := sum_le_sum fun u _ => hT3 u
      _ = 16 * ∑ j ∈ range Jstar, c j *
            ∑ u ∈ range U, (if j < Ju u then (Ju u : ℝ) ^ ((1 : ℝ) / 2) else 0) := by
          rw [← mul_sum, sum_comm]
          congr 1; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ ≤ 16 * ∑ j ∈ range Jstar, c j * (2 * W * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hinner j) (hc0 j)
      _ = 32 * W * ∑ j ∈ range Jstar, ((j : ℝ) + 1) * a j ^ 2 := by
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hpow : ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2)) =
              (j : ℝ) + 1 := by
            rw [← Real.rpow_add hj1]; norm_num
          simp only [c]
          calc 16 * (((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * a j ^ 2 *
                (2 * W * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2))))
              = 32 * W * ((((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-((1 : ℝ) / 2))) *
                  a j ^ 2) := by ring
            _ = 32 * W * (((j : ℝ) + 1) * a j ^ 2) := by rw [hpow]
      _ ≤ 32 * W * (∑ j ∈ range Jstar, a j) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_succ_mul_sq_le Jstar a ha0 (fun i j hij => layer_anti L n i j hij)
      _ ≤ 32 * W * N ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ hasum0 hasum 2
  rw [hb]
  calc ∑ u ∈ range U, ∑ H ∈ G.filter (fun H => u < h H), sig R L n H
      ≤ ∑ u ∈ range U, (4 * C₁ * N + 64 * C₁ ^ 3 * T u ^ 3 / A ^ 2) := sum_le_sum hgroup
    _ = 4 * C₁ * N * U + 64 * C₁ ^ 3 / A ^ 2 * ∑ u ∈ range U, T u ^ 3 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
        congr 1
        · ring
        · apply sum_congr rfl; intro u _; ring
    _ ≤ 4 * C₁ * N * U + 64 * C₁ ^ 3 / A ^ 2 * (32 * W * N ^ 2) := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsumT (by positivity))
    _ = 4 * C₁ * N * U + 2048 * C₀ * C₁ ^ 3 * M ^ 2 * N ^ 2 / A ^ 2 := by
        rw [hWdef]; ring
end Abstract
end LinesCore
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.PairSelectionPackages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem pair_selection_profile_grid (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℕ, 0 < K ∧ ∃ label : (Fin (d + 1) → ℝ) → Fin K,
      ∀ v w : Fin (d + 1) → ℝ,
        (∀ i, -1 ≤ v i ∧ v i ≤ 2) → (∀ i, -1 ≤ w i ∧ w i ≤ 2) →
        label v = label w → ∀ i, |v i - w i| ≤ ρ := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ρ)
  have h3ρ : (0 : ℝ) < 3 / ρ := by positivity
  have hnPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Nat.cast_zero] at hn
      linarith
    · exact h
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
  have hnRne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hδpos : (0 : ℝ) < 3 / (n : ℝ) := div_pos (by norm_num) hnR
  have hδne : (3 : ℝ) / (n : ℝ) ≠ 0 := ne_of_gt hδpos
  have h3lt : (3 : ℝ) < (n : ℝ) * ρ := (div_lt_iff₀ hρ).mp hn
  have hδle : 3 / (n : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hnR, mul_comm]
    exact le_of_lt h3lt
  have hnδ : (n : ℝ) * (3 / (n : ℝ)) = 3 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hnRne
  have : Nonempty (Fin (d + 1) → Fin (n + 1)) :=
    ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩
  refine ⟨Fintype.card (Fin (d + 1) → Fin (n + 1)), Fintype.card_pos, ?_⟩
  refine ⟨fun v => Fintype.equivFin _
    (fun i => (⟨(Int.floor ((v i + 1) / (3 / (n : ℝ)))).toNat % (n + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n + 1))), ?_⟩
  intro v w hv hw hlab i
  have hfun : (fun i => (⟨(Int.floor ((v i + 1) / (3 / (n : ℝ)))).toNat % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n + 1)))
      = (fun i => (⟨(Int.floor ((w i + 1) / (3 / (n : ℝ)))).toNat % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n + 1))) :=
    (Fintype.equivFin _).injective hlab
  have hcoord : (⟨(Int.floor ((v i + 1) / (3 / (n : ℝ)))).toNat % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n + 1))
      = (⟨(Int.floor ((w i + 1) / (3 / (n : ℝ)))).toNat % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n + 1)) :=
    congrFun hfun i
  have hval : (Int.floor ((v i + 1) / (3 / (n : ℝ)))).toNat % (n + 1)
      = (Int.floor ((w i + 1) / (3 / (n : ℝ)))).toNat % (n + 1) :=
    Fin.ext_iff.mp hcoord
  have hx1 := (hv i).1
  have hx2 := (hv i).2
  have hy1 := (hw i).1
  have hy2 := (hw i).2
  have ha0 : (0 : ℝ) ≤ (v i + 1) / (3 / (n : ℝ)) :=
    div_nonneg (by linarith) hδpos.le
  have haN : (v i + 1) / (3 / (n : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hδpos]
    have hxi : v i + 1 ≤ 3 := by linarith
    linarith [hnδ]
  have hb0 : (0 : ℝ) ≤ (w i + 1) / (3 / (n : ℝ)) :=
    div_nonneg (by linarith) hδpos.le
  have hbN : (w i + 1) / (3 / (n : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hδpos]
    have hyi : w i + 1 ≤ 3 := by linarith
    linarith [hnδ]
  set fa := Int.floor ((v i + 1) / (3 / (n : ℝ))) with hfad
  set fb := Int.floor ((w i + 1) / (3 / (n : ℝ))) with hfbd
  have hfa0 : 0 ≤ fa := Int.floor_nonneg.mpr ha0
  have hfb0 : 0 ≤ fb := Int.floor_nonneg.mpr hb0
  have hfaN : fa ≤ (n : ℤ) := by
    have h1 : (fa : ℝ) ≤ (n : ℝ) := le_trans (Int.floor_le _) haN
    exact_mod_cast h1
  have hfbN : fb ≤ (n : ℤ) := by
    have h1 : (fb : ℝ) ≤ (n : ℝ) := le_trans (Int.floor_le _) hbN
    exact_mod_cast h1
  have hfa_lt : fa.toNat < n + 1 := by
    have hle : fa.toNat ≤ n := by
      have h1 : ((fa.toNat : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [Int.toNat_of_nonneg hfa0]
        exact hfaN
      exact_mod_cast h1
    omega
  have hfb_lt : fb.toNat < n + 1 := by
    have hle : fb.toNat ≤ n := by
      have h1 : ((fb.toNat : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [Int.toNat_of_nonneg hfb0]
        exact hfbN
      exact_mod_cast h1
    omega
  rw [Nat.mod_eq_of_lt hfa_lt, Nat.mod_eq_of_lt hfb_lt] at hval
  have hfab : fa = fb := by
    have h1 : ((fa.toNat : ℕ) : ℤ) = fa := Int.toNat_of_nonneg hfa0
    have h2 : ((fb.toNat : ℕ) : ℤ) = fb := Int.toNat_of_nonneg hfb0
    have h3 : ((fa.toNat : ℕ) : ℤ) = ((fb.toNat : ℕ) : ℤ) := by
      exact_mod_cast hval
    rw [h1] at h3
    rw [h2] at h3
    exact h3
  have hfa_le : (fa : ℝ) ≤ (v i + 1) / (3 / (n : ℝ)) := Int.floor_le _
  have ha_lt : (v i + 1) / (3 / (n : ℝ)) < (fa : ℝ) + 1 := Int.lt_floor_add_one _
  have hfb_le : (fb : ℝ) ≤ (w i + 1) / (3 / (n : ℝ)) := Int.floor_le _
  have hb_lt : (w i + 1) / (3 / (n : ℝ)) < (fb : ℝ) + 1 := Int.lt_floor_add_one _
  rw [hfab] at hfa_le ha_lt
  have hab1 : |(v i + 1) / (3 / (n : ℝ)) - (w i + 1) / (3 / (n : ℝ))| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have e1 : (3 : ℝ) / (n : ℝ) * ((v i + 1) / (3 / (n : ℝ))) = v i + 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hδne
  have e2 : (3 : ℝ) / (n : ℝ) * ((w i + 1) / (3 / (n : ℝ))) = w i + 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hδne
  have hdiff : v i - w i
      = (3 / (n : ℝ)) * ((v i + 1) / (3 / (n : ℝ)) - (w i + 1) / (3 / (n : ℝ))) := by
    rw [mul_sub, e1, e2]
    ring
  have habs : |v i - w i|
      = (3 / (n : ℝ)) * |(v i + 1) / (3 / (n : ℝ)) - (w i + 1) / (3 / (n : ℝ))| := by
    rw [hdiff, abs_mul, abs_of_pos hδpos]
  have hlt : |v i - w i| < ρ :=
    calc |v i - w i|
          = (3 / (n : ℝ)) * |(v i + 1) / (3 / (n : ℝ)) - (w i + 1) / (3 / (n : ℝ))| :=
            habs
        _ < (3 / (n : ℝ)) * 1 := mul_lt_mul_of_pos_left hab1 hδpos
        _ = 3 / (n : ℝ) := mul_one _
        _ ≤ ρ := hδle
  exact hlt.le
theorem pair_selection_residue_gap (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (b : ℝ), 0 < b → ∀ i j : ℕ,
      i ≠ j → i % M = j % M →
      b / (2 : ℝ) ^ i ≤ ρ * (b / (2 : ℝ) ^ j) ∨
        b / (2 : ℝ) ^ j ≤ ρ * (b / (2 : ℝ) ^ i) := by
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (1 / ρ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨max M₀ 1, by omega, ?_⟩
  have hMle : M₀ ≤ max M₀ 1 := Nat.le_max_left _ _
  have h2mono : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ (max M₀ 1) :=
    pow_le_pow_right₀ (by norm_num) hMle
  have h12 : (1 : ℝ) / ρ < (2 : ℝ) ^ (max M₀ 1) := lt_of_lt_of_le hM₀ h2mono
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (max M₀ 1) := by positivity
  have hkey : (1 : ℝ) / (2 : ℝ) ^ (max M₀ 1) ≤ ρ := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (max M₀ 1) * ρ := (div_lt_iff₀ hρ).mp h12
    rw [div_le_iff₀ h2pos]
    linarith [mul_comm ((2 : ℝ) ^ (max M₀ 1)) ρ]
  have aux : ∀ p q : ℕ, p < q → p % (max M₀ 1) = q % (max M₀ 1) →
      ∀ (b : ℝ), 0 < b → b / (2 : ℝ) ^ q ≤ ρ * (b / (2 : ℝ) ^ p) := by
    intro p q hpq hmod b hb
    have hMeq : p ≡ q [MOD (max M₀ 1)] := hmod
    have hdvd : max M₀ 1 ∣ q - p :=
      (Nat.modEq_iff_dvd' (Nat.le_of_lt hpq)).mp hMeq
    have hqp : 0 < q - p := Nat.sub_pos_of_lt hpq
    have hMle_qp : max M₀ 1 ≤ q - p := Nat.le_of_dvd hqp hdvd
    have h2le : (2 : ℝ) ^ (max M₀ 1) ≤ (2 : ℝ) ^ (q - p) :=
      pow_le_pow_right₀ (by norm_num) hMle_qp
    have h2qp_pos : (0 : ℝ) < (2 : ℝ) ^ (q - p) := by positivity
    have hinv : (1 : ℝ) / (2 : ℝ) ^ (q - p) ≤ ρ :=
      le_trans (one_div_le_one_div_of_le h2pos h2le) hkey
    have hsplit : (2 : ℝ) ^ q = (2 : ℝ) ^ p * (2 : ℝ) ^ (q - p) := by
      conv_lhs => rw [← Nat.add_sub_cancel' (Nat.le_of_lt hpq)]
      rw [pow_add]
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
    have h2qp_ne : (2 : ℝ) ^ (q - p) ≠ 0 := pow_ne_zero (q - p) (by norm_num)
    have heq : b / (2 : ℝ) ^ q = (b / (2 : ℝ) ^ p) * (1 / (2 : ℝ) ^ (q - p)) := by
      rw [hsplit]
      field_simp
    have hbi : (0 : ℝ) ≤ b / (2 : ℝ) ^ p :=
      div_nonneg hb.le (pow_nonneg (by norm_num) p)
    calc b / (2 : ℝ) ^ q = (b / (2 : ℝ) ^ p) * (1 / (2 : ℝ) ^ (q - p)) := heq
      _ ≤ (b / (2 : ℝ) ^ p) * ρ := mul_le_mul_of_nonneg_left hinv hbi
      _ = ρ * (b / (2 : ℝ) ^ p) := mul_comm _ _
  intro b hb i j hne hmod
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (aux i j h hmod b hb)
  · exact Or.inl (aux j i h hmod.symm b hb)
theorem pair_selection_separated_small (b s t ρ : ℝ) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 2)
    (hratio : s ≤ ρ * t) (hclose : |s / b - t / b| ≤ ρ / 2) :
    s ≤ ρ * b ∧ t ≤ ρ * b := by
  have hdiff : t - s ≤ ρ / 2 * b := by
    have h := (abs_le.mp hclose).1
    have hm := mul_le_mul_of_nonneg_right h hb.le
    field_simp [hb.ne'] at hm
    nlinarith
  have htbound : t ≤ ρ * b := by nlinarith
  have hst : s ≤ t := by nlinarith
  exact ⟨hst.trans htbound, htbound⟩
end
end DistinctDistances.TrackD
end
