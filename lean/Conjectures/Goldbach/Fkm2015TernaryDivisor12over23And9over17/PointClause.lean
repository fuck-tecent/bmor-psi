import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AvgClauses

/-!
Uniformity in the signed residue is preserved when the cutoff becomes
real. For each pair of integer inputs we work with the maximum of the
weighted discrepancies over the reduced residues before rounding.
-/

open Finset

namespace Dwork.Tau.FKM

def Pointwise : Prop :=
letI := Classical.propDecidable;
(∀ (ε A : ℝ), 0 < ε → 0 < A →
  ∃ C_pt : ℝ, 0 < C_pt ∧
    ∀ (x : ℝ) (q : ℕ) (a : ℤ),
      3 ≤ x → q.Prime → (q : ℝ) ≤ (x ^ (((12 : ℝ) / 23) - ε)) →
      Nat.Coprime (Int.natAbs a) q →
      (let τ₃ : ℕ → ℝ := fun n =>
         ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
       |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
       C_pt * x / ((q : ℝ) * ((Real.log x) ^ A))))

/-- A uniform power saving over prime moduli, before real interpolation. -/
def PrimeSaving (θ σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → q.Prime → a.Coprime q →
    (q : ℝ) ≤ (X : ℝ)^θ →
    |APCount X q a - (1/(q.totient:ℝ)) *
      (∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime q), (tau3 n:ℝ))| ≤
        C * ((X:ℝ)/q) * (X:ℝ)^(-σ)

private noncomputable def weight (X q b : ℕ) : ℝ :=
  (q:ℝ) * |APCount X q b - (1/(q.totient:ℝ)) *
    (∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime q), (tau3 n:ℝ))|

private noncomputable def peak (X q : ℕ) : ℝ :=
  if hq : q.Prime then
    ((range q).filter (fun b => b.Coprime q)).sup'
      ⟨1,mem_filter.mpr ⟨mem_range.mpr hq.one_lt, Nat.coprime_one_left _⟩⟩ (weight X q)
  else 0

private lemma le_peak {a : ℤ} {q : ℕ} (hq : q.Prime) (ha : a.natAbs.Coprime q) (X : ℕ) :
    (q:ℝ) * |Mean.dev a q (APCount X q)| ≤ peak X q := by
  rw [Mean.dev, sum_units_eq hq.pos, peak, dite_eq_left hq]
  have hb : Mean.res a q ∈ (range q).filter (fun b => b.Coprime q) :=
    mem_filter.mpr ⟨mem_range.mpr (Mean.res_lt a hq.pos), Mean.res_coprime hq.pos ha⟩
  exact le_sup' (weight X q) hb

private lemma peak_bound {θ σ ε A : ℝ} (hθ : 12/23 ≤ θ) (hσ : 0 < σ)
    (hε : 0 < ε) (hA : 0 < A) (h : PrimeSaving θ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ), 3 ≤ x → 1 ≤ q →
      (q : ℝ) ≤ x ^ (12/23 - ε) → peak ⌊x⌋₊ q ≤ C * x / (Real.log x)^A := by
  obtain ⟨C,hC,H⟩ := h
  apply lift_floor peak (θ := 12/23) (by norm_num) hε hA
  refine ⟨C * ((σ / A)^A)⁻¹, by positivity, ?_⟩
  intro X q hX _ hq
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0:ℝ) < X := by linarith
  have hxlog := Real.log_pos hx
  rw [peak]
  split
  · rename_i hp
    have hqp : (0:ℝ) < q := by exact_mod_cast hp.pos
    apply sup'_le
    intro b hb
    have hq' := hq.trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (show (12:ℝ)/23 - ε/2 ≤ θ by linarith))
    refine (mul_le_mul_of_nonneg_left (H X q b (by omega) hp (mem_filter.mp hb).2 hq')
      hqp.le).trans ?_
    calc
      _ = C * (X:ℝ)^(1 - σ) := by
        rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
        field_simp
      _ ≤ _ := by
        have ht := mul_le_mul_of_nonneg_left (Mean.power_log hx hσ hA) hC.le
        rwa [Real.rpow_neg hxlog.le, ← mul_assoc, ← mul_assoc, ← div_eq_mul_inv] at ht
  · positivity

theorem pointwise_of_saving {θ σ : ℝ} (hθ : 12/23 ≤ θ) (hσ : 0 < σ)
    (h : PrimeSaving θ σ) : Pointwise := by
  unfold Pointwise
  intro ε A hε hA
  obtain ⟨C,hC,H⟩ := peak_bound hθ hσ hε hA h
  refine ⟨C,hC,?_⟩
  intro x q a hx hq hqx ha
  have H' := (le_peak hq ha ⌊x⌋₊).trans (H x q hx hq.pos hqx)
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.pos
  dsimp only
  rw [filter_congr_decidable (Icc 1 ⌊x⌋₊) (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) _,
    filter_congr_decidable (Icc 1 ⌊x⌋₊) (fun n : ℕ => Nat.Coprime n q) _,
    ← dev_eq_dvd a hq.pos, mul_comm (q:ℝ) ((Real.log x)^A),
    ← div_div, le_div_iff₀ hqp, mul_comm]
  exact H'

theorem pointwise_of (h : PrimeSaving (522/1000) (1/1600000)) : Pointwise :=
  pointwise_of_saving (by norm_num) (by norm_num) h

end Dwork.Tau.FKM
