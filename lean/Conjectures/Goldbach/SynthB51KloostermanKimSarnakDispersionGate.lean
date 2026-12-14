import Mathlib

namespace Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux

theorem ks18 (X : ℝ) (hX : (2 : ℝ) ^ (64 : ℕ) ≤ X) : (2 : ℝ) ^ (18 : ℕ) ≤ X ^ ((9 : ℝ) / 32) := by
  have e : ((2 : ℝ) ^ (64 : ℕ)) ^ ((9 : ℝ) / 32) = (2 : ℝ) ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc (2 : ℝ) ^ (18 : ℕ) = ((2 : ℝ) ^ (64 : ℕ)) ^ ((9 : ℝ) / 32) := e.symm
    _ ≤ X ^ ((9 : ℝ) / 32) := Real.rpow_le_rpow (by positivity) hX (by norm_num)

theorem disp (theta delta eps X Q : ℝ) (hd2 : delta < 1 / 2) (he : 0 < eps) (hX : 1 < X)
    (hQ : 0 < Q) (hQle : Q ≤ X ^ (((1 / 2 - theta) / (1 / 2 - delta)) - eps)) :
    X ^ (1 / 2 + theta) * Q ^ (1 / 2 - delta) ≤ X ^ (1 - (1 / 2 - delta) * eps) ∧
      X ^ (1 - (1 / 2 - delta) * eps) < X := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < 1 / 2 - delta := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : Q ^ (1 / 2 - delta) ≤ (X ^ ((1 / 2 - theta) / (1 / 2 - delta) - eps)) ^ (1 / 2 - delta) :=
      Real.rpow_le_rpow hQ.le hQle ha.le
    rw [← Real.rpow_mul hX0.le] at h1
    have e : ((1 / 2 - theta) / (1 / 2 - delta) - eps) * (1 / 2 - delta) =
        (1 / 2 - theta) - (1 / 2 - delta) * eps := by
      have hne := ha.ne'
      rw [sub_mul, div_mul_cancel₀ _ hne]
      ring
    rw [e] at h1
    calc X ^ (1 / 2 + theta) * Q ^ (1 / 2 - delta)
        ≤ X ^ (1 / 2 + theta) * X ^ ((1 / 2 - theta) - (1 / 2 - delta) * eps) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX0.le _)
      _ = X ^ (1 - (1 / 2 - delta) * eps) := by
          rw [← Real.rpow_add hX0]
          congr 1
          ring
  · have h2 : X ^ (1 - (1 / 2 - delta) * eps) < X ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hX (by nlinarith [mul_pos ha he])
    rwa [Real.rpow_one] at h2

theorem var (q : ℕ) (hq : 0 < q) (c : Fin q → ℝ) (M1 M2 t : ℝ)
    (hc : ∀ r : Fin q, M1 ≤ c r ∧ c r ≤ M2) :
    Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) =
        Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) - (Finset.univ.sum c) ^ (2 : ℕ) / (q : ℝ) ∧
      Finset.univ.sum (fun r : Fin q => ((c r + t) - (Finset.univ.sum c / (q : ℝ) + t)) ^ (2 : ℕ)) =
        Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) ∧
      Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) ≤
        (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq' := hq0.ne'
  have key : ∀ a : ℝ, Finset.univ.sum (fun r : Fin q => (c r - a) ^ (2 : ℕ)) =
      Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) - 2 * a * Finset.univ.sum c + (q : ℝ) * a ^ 2 := by
    intro a
    have h1 : ∀ r : Fin q, (c r - a) ^ (2 : ℕ) = (c r) ^ (2 : ℕ) - 2 * a * c r + a ^ 2 := fun r => by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : ∀ r : Fin q, (c r - (M1 + M2) / 2) ^ (2 : ℕ) ≤ (M2 - M1) ^ (2 : ℕ) / 4 := by
    intro r
    obtain ⟨h1, h2⟩ := hc r
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hsum : Finset.univ.sum (fun r : Fin q => (c r - (M1 + M2) / 2) ^ (2 : ℕ)) ≤
      (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
    calc Finset.univ.sum (fun r : Fin q => (c r - (M1 + M2) / 2) ^ (2 : ℕ))
        ≤ Finset.univ.sum (fun _r : Fin q => (M2 - M1) ^ (2 : ℕ) / 4) :=
          Finset.sum_le_sum (fun r _ => hb r)
      _ = (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have k1 := key (Finset.univ.sum c / (q : ℝ))
  have k2 := key ((M1 + M2) / 2)
  generalize Finset.univ.sum c = S at k1 k2 ⊢
  generalize Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) = T at k1 k2 ⊢
  have e1 : T - 2 * (S / (q : ℝ)) * S + (q : ℝ) * (S / (q : ℝ)) ^ 2 = T - S ^ (2 : ℕ) / (q : ℝ) := by
    field_simp
    ring
  refine ⟨by rw [k1, e1], ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · rw [k1, e1]
    rw [k2] at hsum
    have e2 : (q : ℝ) * ((M1 + M2) / 2 - S / (q : ℝ)) ^ 2 =
        (q : ℝ) * ((M1 + M2) / 2) ^ 2 - 2 * ((M1 + M2) / 2) * S + S ^ (2 : ℕ) / (q : ℝ) := by
      field_simp
      ring
    have h3 : 0 ≤ (q : ℝ) * ((M1 + M2) / 2 - S / (q : ℝ)) ^ 2 := by positivity
    linarith

theorem dw (C_DI c M N : ℝ) (hC : 0 < C_DI) (hc : 1 ≤ c) (hM : 0 < M) (hN : 0 < N)
    (hcs : c ≤ Real.sqrt (M * N)) (hCc : 2 * C_DI < Real.sqrt c) :
    C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N) < M * N * Real.sqrt c := by
  have hMN : 0 < M * N := mul_pos hM hN
  have hs : 0 < Real.sqrt (M * N) := Real.sqrt_pos.mpr hMN
  have hss : Real.sqrt (M * N) * Real.sqrt (M * N) = M * N := Real.mul_self_sqrt hMN.le
  have h0 := mul_le_mul_of_nonneg_right hcs hs.le
  have h2 : (c + Real.sqrt (M * N)) * Real.sqrt (M * N) ≤ 2 * (M * N) := by
    rw [add_mul]
    linarith
  have h1 := mul_le_mul_of_nonneg_left h2 hC.le
  have h3 : 2 * C_DI * (M * N) < Real.sqrt c * (M * N) := mul_lt_mul_of_pos_right hCc hMN
  have e1 : C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N) =
      C_DI * ((c + Real.sqrt (M * N)) * Real.sqrt (M * N)) := by ring
  have e2 : M * N * Real.sqrt c = Real.sqrt c * (M * N) := by ring
  have e3 : C_DI * (2 * (M * N)) = 2 * C_DI * (M * N) := by ring
  rw [e1, e2]
  linarith

end Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux

theorem Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGate : (letI := Classical.propDecidable;
∀ (X C_DI c M N Q eps M1 M2 : ℝ) (q : ℕ) (c_prof : Fin q → ℝ),
  (2 : ℝ) ^ (64 : ℕ) ≤ X → 0 < C_DI → 1 ≤ c → 0 < M → 0 < N →
  c ≤ Real.sqrt (M * N) → 2 * C_DI < Real.sqrt c →
  0 < eps → eps < 1 / 2 → 0 < Q → Q ≤ X ^ ((15 : ℝ) / 16 - eps) →
  0 < q → (∀ r : Fin q, M1 ≤ c_prof r ∧ c_prof r ≤ M2) →
  let W : ℝ := M * N * Real.sqrt c
  let D : ℝ := C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N)
  let μ : ℝ := (Finset.univ.sum c_prof) / (q : ℝ)
  let V : ℝ := Finset.univ.sum (fun r : Fin q => (c_prof r - μ) ^ (2 : ℕ))
  D < W ∧
  X ^ ((1 : ℝ) / 2 + 7 / 64) * Q ^ ((1 : ℝ) / 2 - 1 / 12) < X ∧
  (2 : ℝ) ^ (18 : ℕ) ≤ X ^ ((9 : ℝ) / 32) ∧
  V ≤ (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4) := by
  intro X C_DI c M N Q eps M1 M2 q c_prof hX hC hc hM hN hcs hCc he he2 hQ hQle hq hprof W D μ V
  have h18 := Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux.ks18 X hX
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num) hX
  clear hX
  refine ⟨Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux.dw C_DI c M N hC hc hM hN hcs hCc, ?_, h18, (Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux.var q hq c_prof M1 M2 0 hprof).2.2⟩
  have e : ((1 : ℝ) / 2 - 7 / 64) / ((1 : ℝ) / 2 - 1 / 12) = 15 / 16 := by norm_num
  have hQ' : Q ≤ X ^ ((((1 : ℝ) / 2 - 7 / 64) / ((1 : ℝ) / 2 - 1 / 12)) - eps) := by
    rw [e]
    exact hQle
  have h := Conjectures.Goldbach.SynthB51KloostermanKimSarnakDispersionGateAux.disp (7 / 64) (1 / 12) eps X Q (by norm_num) he hX1 hQ hQ'
  exact lt_of_le_of_lt h.1 h.2
