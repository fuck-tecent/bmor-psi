import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave

open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

/- Adapted from the Goldbach-Proofs contributors (Apache-2.0),
   ChowlaTypicalLiouvilleCancellation, ChowlaMajor.single_dyadic_char_integral.
   We use just the finite character identity at a fixed multiplicative twist. -/

private lemma pick_residue {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (n : ℕ) (v : ℂ) (hs : v ≠ 0 → n.Coprime Q) :
    (∑ r ∈ (range Q).filter (fun r => r.Coprime Q),
      (if n % Q = r then v else 0) * χ (r : ZMod Q)) = v * χ (n : ZMod Q) := by
  by_cases hv : v = 0
  · simp [hv]
  have hcop : (n % Q).Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec Q n, Nat.gcd_comm]
    exact hs hv
  have hmem : n % Q ∈ (range Q).filter (fun r => r.Coprime Q) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (NeZero.pos Q)), hcop⟩
  rw [Finset.sum_eq_single_of_mem (n % Q) hmem]
  · simp [ZMod.natCast_mod]
  · intro r _ hr
    simp [hr.symm]

private lemma cpow_prod (b m n : ℕ) (z : ℂ) :
    ((b : ℂ) * (m : ℂ) * (n : ℂ)) ^ z =
      (b : ℂ) ^ z * (m : ℂ) ^ z * (n : ℂ) ^ z := by
  rw [← Complex.ofReal_natCast b, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg m)) (Nat.cast_nonneg n),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg m)]

theorem parseval {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    {q h Q M N' Z : ℕ} [NeZero Q] (hM : 1 ≤ M) (hN' : 1 ≤ N')
    (j : ℤ) (j_arc : ℤ) (ω t : ℝ) {β' : ℕ → ℂ} {B_β : ℝ} (hB_nn : 0 ≤ B_β)
    (hβ_bd : ∀ n' ∈ Ioc N' (2 * N'), ‖β' n'‖ ≤ B_β)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime Q)
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime Q)
    (hcop_n' : ∀ n' ∈ Ioc N' (2 * N'), β' n' ≠ 0 → n'.Coprime Q) :
    UnitPwr P h Q M N' Z j q j_arc ω t β' =
      ((2 : ℝ) ^ j * (∏ i : Fin k, P.V i) * (M : ℝ) * (N' : ℝ)) ^ 2 *
        BChar P h Q M N' Z j q j_arc ω t β' := by
  -- These bounds are only needed for the analytic version of the identity.
  have _ := hV_eq
  have _ := hB_nn
  have _ := hβ_bd
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
  let S := G P h Q M N' Z j q j_arc ω t β'
  let Gz (x : ZMod Q) := S x.val
  have hre (r : ℕ) (hr : r ∈ (range Q).filter (fun r => r.Coprime Q)) :
      Gz (r : ZMod Q) = S r := by
    dsimp only [Gz]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
  have hsum : UnitPwr P h Q M N' Z j q j_arc ω t β' =
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), ‖Gz (r : ZMod Q)‖ ^ 2 :=
    sum_congr rfl fun r hr => by rw [hre r hr]
  rw [hsum, dirichlet_orthogonality_mod_Q Gz]
  have hchar (χ : DirichletCharacter ℂ Q) :
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), Gz (r : ZMod Q) * χ (r : ZMod Q) =
        ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) *
          (Anorm P V j q j_arc ω Q χ t *
            (GoldbachQuasiRh.q2w M h Z 0 Q χ t * GoldbachQuasiRh.q30 N' β' Q χ t)) := by
    trans ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), S r * χ (r : ZMod Q)
    · exact sum_congr rfl fun r hr => by rw [hre r hr]
    dsimp only [S, G]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (range Q).filter (fun r => r.Coprime Q))]
    trans (∑ b ∈ prodSet P, (GoldbachVaughan.jv j b : ℂ) *
          GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
          χ (b : ZMod Q) * (b : ℂ) ^ ((t : ℂ) * Complex.I)) *
        ((∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
          ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ Ioc N' (2 * N'), β' n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)))
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun b hb => sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      rw [pick_residue χ (b * m * n)]
      · rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, cpow_prod]
        dsimp only [Y]
        ring
      · intro hv
        have hmh : m.Coprime h := by
          by_contra hc
          simp [hc] at hv
        have hmz : GoldbachQuasiRh.q25 Z m ≠ 0 := fun e => hv (by simp [e])
        have hnz : β' n ≠ 0 := fun e => hv (by simp [e])
        exact ((hcop_b b hb).mul_left (hcop_m m hm hmh hmz)).mul_left (hcop_n' n hn hnz)
    unfold Anorm GoldbachQuasiRh.q2w GoldbachQuasiRh.q30
    simp only [add_zero]
    have hYV_ne : ((Y * V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hY_pos hV_pos).ne'
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hN'_ne : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'_pos.ne'
    have hcast : ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) =
        ((Y * V : ℝ) : ℂ) * (M : ℂ) * (N' : ℂ) := by push_cast; ring
    rw [hcast]
    dsimp only [Y] at hYV_ne ⊢
    field_simp [hYV_ne, hM_ne, hN'_ne]
  unfold BChar
  simp_rw [hchar, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Y * V * (M : ℝ) * (N' : ℝ)), ← Finset.mul_sum]
  ring

end CU.MA
