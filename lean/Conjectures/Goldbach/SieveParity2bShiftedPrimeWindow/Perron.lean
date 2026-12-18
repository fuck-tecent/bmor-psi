import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Polynomial
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/- In the strip starting at 0.76, the Möbius estimate of GoldbachQuasiRh
   after Abel summation costs an arbitrarily small power of the conductor
   and height per factor. Applying its Perron lemma to the product imposes
   the cutoff on the product of the coordinates, with a uniform exponent. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ShiftedPrimeWindow

variable {k q : ℕ}

lemma poly_twist (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 < n) (σ t : ℝ) :
    poly χ S ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∑ n ∈ S, ((n : ℝ) ^ (-σ)) •
        (χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ) *
          (n : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I)) := by
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hpos n hn).ne'
  rw [Complex.real_smul, Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg,
    neg_mul, Complex.cpow_neg, Complex.cpow_add _ _ hn0, div_eq_mul_inv, mul_inv]
  ring

set_option maxHeartbeats 1600000 in
lemma poly_strip (hGRH : GoldbachQuasiRh.q7f (1 / 2))
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1 / 1000) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℕ), segment S → (∀ n ∈ S, 0 < n) →
      ∀ σ ∈ Set.Icc ((76 : ℝ) / 100) 2, ∀ t : ℝ,
        ‖poly χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * ((q : ℝ) * (2 + |t|)) ^ e := by
  obtain ⟨C, hC, htw⟩ := GoldbachQuasiRh.q9r (by norm_num) (by norm_num) hGRH he
  refine ⟨2 * abelConst * C, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) abelConst_ge) hC, ?_⟩
  intro q _ χ S hs hpos σ hσ t
  rw [poly_twist χ S hpos σ t, mul_assoc (2 * abelConst)]
  refine abel_segment _ (by positivity) hσ ?_ S hs hpos
  intro N hN
  have h := htw q 1 N hN χ (-t)
  simp only [Nat.cast_one, mul_one, abs_neg] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [ite_eq_left (show n.Coprime 1 by simp), mul_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by unfold GoldbachQuasiRh.q0a; linarith)

lemma product_strip (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (B : Fin k → Finset ℕ), Positive B → (∀ i, segment (B i)) →
      ∀ σ ∈ Set.Icc ((76 : ℝ) / 100) 2, ∀ t : ℝ,
        ‖∏ i, poly χ (B i) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (q : ℝ) ^ ((1 : ℝ) / 2000) * (2 + |t|) ^ ((1 : ℝ) / 2000) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let e : ℝ := (1 / 2000) / (k : ℝ)
  have hke : e * (k : ℝ) = 1 / 2000 := div_mul_cancel₀ _ (by linarith)
  have he : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1 / 1000 := (div_le_iff₀ (by linarith : 0 < (k : ℝ))).mpr (by linarith)
  obtain ⟨C, hC, hb⟩ := poly_strip hGRH e he he1
  refine ⟨C ^ k, one_le_pow₀ hC, ?_⟩
  intro q _ χ B hB hseg σ hσ t
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hb q χ (B i) (hseg i) (hB i) σ hσ t)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow,
    ← Real.rpow_mul_natCast (by positivity), hke, Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma polyWeight_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {q H : ℕ}, 1 ≤ H → ∀ (χ : DirichletCharacter ℂ q)
      (B : Fin k → Finset ℕ), Positive B → (∀ i, ∀ n ∈ B i, n ≤ H) →
      ∀ u : ℕ, ‖polyWeight χ B u‖ ≤ M * (H : ℝ) ^ ((1 : ℝ) / 1000) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let e : ℝ := (1 / 1000) / (k : ℝ)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨M, hM, ht⟩ := tauK_div_rpow_le k e he
  refine ⟨M, hM, ?_⟩
  intro q H hH χ B hB hsmall u
  by_cases h : (fibre B u).Nonempty
  · obtain ⟨m, hm'⟩ := h
    rcases mem_fibre.mp hm' with ⟨hm, rfl⟩
    have hv : valT m ≤ H ^ k := by
      calc
        valT m ≤ ∏ _ : Fin k, H :=
          prod_le_prod (fun i _ => hsmall i _ (mem_choices.mp hm i))
        _ = _ := by simp
    rw [polyWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * (tauK k (valT m) : ℝ) := mul_le_mul (χ.norm_le_one _) (abs_coeff_le hB _)
        (abs_nonneg _) zero_le_one
      _ ≤ M * (valT m : ℝ) ^ e := by rw [one_mul]; exact ht _ (valT_pos hB hm)
      _ ≤ M * ((H : ℝ) ^ k) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hv) he.le)
          (by linarith)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ hk0.ne']
  · rw [polyWeight, coeff, not_nonempty_iff_eq_empty.mp h, sum_empty, Complex.ofReal_zero,
      mul_zero, norm_zero]
    positivity

set_option maxHeartbeats 1000000 in
lemma char_coeff_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q H X : ℕ) [NeZero q], 1 ≤ H → X ≤ H →
      ∀ (χ : DirichletCharacter ℂ q) (B : Fin k → Finset ℕ),
        Positive B → (∀ i, segment (B i)) → (∀ i, ∀ n ∈ B i, n ≤ H) →
        ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * (coeff B n : ℂ)‖ ≤
          C * (q : ℝ) ^ ((1 : ℝ) / 2000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨M, hM, hmax⟩ := polyWeight_bound k hk
  obtain ⟨C, hC, hstrip⟩ := product_strip hGRH k hk
  obtain ⟨D, hD, hper⟩ := GoldbachQuasiRh.qcz (v1 := 1 / 2) (i := 76 / 100)
    (l := 1 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M + D * C, by nlinarith, ?_⟩
  intro q H X _ hH hX χ B hB hs hsmall
  let a := polyWeight χ B
  let F := fun z : ℂ => ∏ i, poly χ (B i) z
  let R := (q : ℝ) ^ ((1 : ℝ) / 2000)
  let T := ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH2 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) (by norm_num)
  have hT : 1 ≤ T := Real.one_le_rpow hH2 (by norm_num)
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hX1 : (X : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast (by omega : X ≤ H+1)
  have hMle : M * (H : ℝ) ^ ((1 : ℝ) / 1000) ≤ M * R * T := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_left hT0.le hR)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg H) (show (H : ℝ) ≤ H + 1 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)).trans (Real.rpow_le_rpow_of_exponent_le hH2 (by norm_num))
  change ‖∑ n ∈ Icc 1 X, a n‖ ≤ (M + D * C) * R * T
  by_cases hx : 2 ≤ X
  · have ha0 : a 0 = 0 := by
      have hc : coeff B 0 = 0 := coeff_zero_of_no_fibre fun _ hm => (valT_pos hB hm).ne'
      simp [a, polyWeight, hc]
    have hF : AnalyticOnNhd ℂ F {z : ℂ | 1 / 2 < z.re} := by
      intro z _
      exact Finset.analyticAt_fun_prod univ (fun i _ => analytic_poly χ (B i) (hB i) z)
    have hP := hper a F (M * (H : ℝ) ^ ((1 : ℝ) / 1000)) (C * R) X ha0
      (by positivity) (by positivity) hx (hmax hH χ B hB hsmall) hF
      (fun z _ => product_LSeries χ B hB z) (hstrip q χ B hB hs)
    refine hP.trans ?_
    have h1 : (H : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((76 : ℝ) / 100) ≤ T := by
      calc
        _ ≤ ((H : ℝ) + 1) ^ ((1 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((76 : ℝ) / 100) := by gcongr; linarith
        _ ≤ T := by
          rw [← Real.rpow_add (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hH2 (by norm_num)
    have h2 : (X : ℝ) ^ ((76 : ℝ) / 100 + 2 * (1 / 2000)) ≤ T :=
      (Real.rpow_le_rpow (Nat.cast_nonneg X) hX1 (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hH2 (by norm_num))
    calc
      _ ≤ M * (R * T) + D * (C * R) * T := by
        rw [mul_assoc M]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans (le_mul_of_one_le_left hT0.le hR))
          (by linarith)) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  · have hb : ‖∑ n ∈ Icc 1 X, a n‖ ≤ M * R * T := by
      interval_cases X
      · simp; positivity
      · simpa using (hmax hH χ B hB hsmall 1).trans hMle
    exact hb.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))

end ShiftedPrimeWindow
