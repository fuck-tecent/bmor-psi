import Mathlib
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.HuxleyBound

/- The verified Guth-Maynard Huxley bound supplies a logarithmic-square loss.
   Absorb it into the prescribed positive power, uniformly in the remaining parameters. -/
namespace HuxleyTransfer
lemma log_squared (ε x : ℝ) (hε : 0 < ε) (hx : 1 ≤ x) :
    (Real.log x)^2 ≤ (4/ε^2)*x^ε := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_rpow_div hx0.le (show 0 < ε/2 by positivity)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hr : 0 ≤ x^(ε/2)/(ε/2) := by positivity
  have hsq : (Real.log x)^2 ≤ (x^(ε/2)/(ε/2))^2 := by nlinarith
  apply hsq.trans_eq
  rw [div_pow]
  have hp : (x^(ε/2))^2 = x^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  rw [hp]
  field_simp
  <;> ring


noncomputable def dirPoly (N : ℕ) (a : ℕ → ℂ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I))


noncomputable def dirEnergy (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖a n‖ ^ 2)


def InIcc (T : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i : Fin R, t i ∈ Set.Icc 0 T


def IsSep (δ : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i j : Fin R, i ≠ j → δ ≤ |t i - t j|


def SourceType : Prop := (
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (N R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
      2 ≤ N → 2 ≤ T → InIcc T t → IsSep 1 t →
      ∀ V : ℝ, 0 < V → (∀ i : Fin R, V ≤ ‖dirPoly N a (t i)‖) →
      (R : ℝ) ≤ C_H * ((N : ℝ) * dirEnergy N a / V ^ 2 +
        T * (N : ℝ) * (dirEnergy N a) ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6))

theorem transfer (source : SourceType) : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N R : ℕ) (T V : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
      2 ≤ N → 2 ≤ T → 0 < V →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
      (∀ r : Fin R, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2;
      (R : ℝ) ≤
        C * ((T * (N : ℝ)) ^ ε) *
          ((N : ℝ) * G / (V ^ 2) + T * (N : ℝ) * (G ^ 3) / (V ^ 6))) := by
  classical
  intro ε hε
  obtain ⟨D,hD,hbound⟩ := source
  let K : ℝ := 1+4/ε^2
  have hK : 1 ≤ K := by
    dsimp [K]
    have : (0:ℝ) ≤ 4/ε^2 := by positivity
    linarith
  refine ⟨D*K, mul_pos hD (lt_of_lt_of_le zero_lt_one hK), ?_⟩
  intro N R T V t a hN hT hV ht hs hl
  have hinterval : Finset.Icc (N+1) (2*N) = Finset.Ioc N (2*N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hpoly (x : ℝ) : dirPoly N a x = ∑ n ∈ Finset.Ioc N (2*N),
      a n*(n:ℂ)^(-(Complex.I*(x:ℂ))) := by
    unfold dirPoly
    rw [hinterval]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [neg_mul,mul_comm (x:ℂ) Complex.I]
  have h := hbound N R T a t hN hT ht hs V hV (fun r => by rw [hpoly]; exact hl r)
  have henergy : dirEnergy N a = ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2 := by
    unfold dirEnergy
    rw [hinterval]
  rw [henergy] at h
  dsimp only
  let G := ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ T*(N:ℝ) := by nlinarith
  have hp : 1 ≤ (T*(N:ℝ))^ε := Real.one_le_rpow hx hε.le
  have hlog := log_squared ε (T*(N:ℝ)) hε hx
  have hlog' : (Real.log ((N:ℝ)*T))^2 ≤ K*(T*(N:ℝ))^ε := by
    rw [mul_comm (N:ℝ) T]
    apply hlog.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [K]
    linarith
  have hone : 1 ≤ K*(T*(N:ℝ))^ε := one_le_mul_of_one_le_of_one_le hK hp
  have hA : 0 ≤ (N:ℝ)*G/V^2 := by positivity
  have hB : 0 ≤ T*(N:ℝ)*G^3/V^6 := by positivity
  calc
    _ ≤ D*((N:ℝ)*G/V^2+T*(N:ℝ)*G^3*(Real.log ((N:ℝ)*T))^2/V^6) := h
    _ = D*((N:ℝ)*G/V^2+(T*(N:ℝ)*G^3/V^6)*(Real.log ((N:ℝ)*T))^2) := by ring
    _ ≤ D*((N:ℝ)*G/V^2*(K*(T*(N:ℝ))^ε)+(T*(N:ℝ)*G^3/V^6)*(K*(T*(N:ℝ))^ε)) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact add_le_add (le_mul_of_one_le_right hA hone) (mul_le_mul_of_nonneg_left hlog' hB)
    _ = _ := by dsimp [G]; ring
end HuxleyTransfer

theorem Conjectures.Goldbach.Huxley1972LargeValuesSubdivisionSixthPower : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N R : ℕ) (T V : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
      2 ≤ N → 2 ≤ T → 0 < V →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
      (∀ r : Fin R, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2;
      (R : ℝ) ≤
        C * ((T * (N : ℝ)) ^ ε) *
          ((N : ℝ) * G / (V ^ 2) + T * (N : ℝ) * (G ^ 3) / (V ^ 6))) := by
  exact HuxleyTransfer.transfer GMProof.huxley_bound
