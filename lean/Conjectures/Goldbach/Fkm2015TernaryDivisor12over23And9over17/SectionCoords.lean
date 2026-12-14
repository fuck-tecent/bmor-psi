import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Section
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitDefs

/-!
The two quotient sections together with their dual coordinate functionals.
The last cubic column is triangular with last diagonal entry 1 − l.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p n : ℕ} [Fact p.Prime]

/-- A section and its retraction, simultaneously valid for every parameter value. -/
structure Chart (large : Bool) (B : Fin n → W p) (C : Fin n → W p →L[ℂ_[p]] ℂ_[p]) : Prop where
  dual (i j) : C i (B j) = if i = j then 1 else 0
  fixed {P : EndW p} (hP : Proj (S6 large) P) (j) : P (B j) = B j
  decomp {P : EndW p} (hP : Proj (S6 large) P) (v) : P v = ∑ i, C i (P v) • B i

private theorem fix_normal {large : Bool} {D P : EndW p} (hP : Proj (S6 large) P)
    (h : ∀ v, S6 large v → D (mk v) = mk v) (v : W p) : D (P v) = P v := by
  let f := P v
  have hf (w : Idx) : D (monomial w (f.coeff w)) = monomial w (f.coeff w) := by
    by_cases hw : S6 large w
    · have he : monomial w (f.coeff w) = f.coeff w • (mk w : W p) := by
        rw [mk, ← monomial_smul, mul_one]
      rw [he, map_smul, h w hw]
    · simp [f, hP.support v w hw]
  have hsum := (hasSum_monomial f).map D.toLinearMap.toAddMonoidHom D.continuous
  exact hsum.unique ((hasSum_monomial f).congr_fun (fun w => hf w))

private theorem make_chart {large : Bool} (B : Fin n → W p) (C : Fin n → W p →L[ℂ_[p]] ℂ_[p])
    (hd : ∀ i j, C i (B j) = if i = j then 1 else 0)
    (hb : ∀ D : EndW p, (∀ v, S6 large v → D (mk v) = mk v) ↔ ∀ i, D (B i) = B i) :
    Chart large B C := by
  refine ⟨hd, fun hP => (hb _).mp hP.on, ?_⟩
  intro P hP v
  let D : EndW p := ∑ i, (C i).smulRight (B i)
  have D_eq (f : W p) : D f = ∑ i, C i f • B i := by
    simp [D]
  rw [← D_eq]
  apply Eq.symm
  apply fix_normal hP
  apply (hb _).mpr
  intro i
  simp [D_eq, hd, ite_smul]

def rawCoord (p : ℕ) [Fact p.Prime] (i j k : ℕ) : W p →L[ℂ_[p]] ℂ_[p] :=
  (dworkGamma p ^ (i + j + k))⁻¹ • coordCLM (slot i j k)

def coord8 (p : ℕ) [Fact p.Prime] (l : ℂ_[p]) : Fin 8 → W p →L[ℂ_[p]] ℂ_[p] :=
  let c := rawCoord p
  let last := (1 - l)⁻¹ • c 1 1 1
  ![c 0 0 0, c 1 0 0, c 0 1 0, c 0 0 1,
    c 1 1 0 + l • last, c 1 0 1, c 0 1 1, last]

def coord6 (p : ℕ) [Fact p.Prime] : Fin 6 → W p →L[ℂ_[p]] ℂ_[p] :=
  let c := rawCoord p
  ![c 0 0 0, c 0 0 1 - c 0 0 2, c 0 0 2, c 1 0 0, c 1 0 1 - c 1 0 2, c 1 0 2]

private theorem coeff_raw (i j k x y z : ℕ) :
    rawCoord p i j k (U p ^ x * V p ^ y * Z p ^ z) =
      if i = x ∧ j = y ∧ k = z then 1 else 0 := by
  have he : slot i j k = slot x y z ↔ i = x ∧ j = y ∧ k = z := by
    constructor
    · intro h
      exact ⟨congrFun h 3, congrFun h 4, congrFun h 5⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  rw [UVZ_mk, rawCoord, smul_apply, smul_eq_mul, coordCLM_apply, coeff_smul, mk,
    coeff_monomial]
  simp only [he]
  split_ifs with h
  · rcases h with ⟨rfl,rfl,rfl⟩
    rw [mul_one, inv_mul_cancel₀ (pow_ne_zero _ gamma_ne)]
  · simp

private theorem fix_slot (D : EndW p) (i j k : ℕ) :
    D (mk (slot i j k)) = mk (slot i j k) ↔
    D (U p ^ i * V p ^ j * Z p ^ k) = U p ^ i * V p ^ j * Z p ^ k := by
  rw [UVZ_mk, map_smul, smul_right_inj (pow_ne_zero _ gamma_ne)]

private theorem slot_span (large : Bool) (D : EndW p) :
    (∀ v, S6 large v → D (mk v) = mk v) ↔
    ∀ i j k : ℕ, i < 2 → j < (if large then 2 else 1) → k < (if large then 2 else 3) →
      D (U p ^ i * V p ^ j * Z p ^ k) = U p ^ i * V p ^ j * Z p ^ k := by
  constructor
  · intro h i j k hi hj hk
    apply (fix_slot ..).mp
    exact h _ (by simp [S6, S5, S4, S3, S2, S1, S0, slot, hi, hj, hk])
  · intro h v hv
    rcases hv with ⟨⟨⟨⟨⟨⟨_,h₀⟩,h₁⟩,h₂⟩,hi⟩,hj⟩,hk⟩
    have he : slot (v 3) (v 4) (v 5) = v := by
      funext t
      fin_cases t <;> simp [slot, Nat.lt_one_iff.mp h₀, Nat.lt_one_iff.mp h₁, Nat.lt_one_iff.mp h₂]
    exact he ▸ (fix_slot D _ _ _).mpr (h _ _ _ hi hj hk)

-- Begin finite coordinate computations.

private lemma row000 (i j k : ℕ) :
    rawCoord p i j k (1) = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 0 0 0

private lemma row100 (i j k : ℕ) :
    rawCoord p i j k (U p) = if i = 1 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 1 0 0

private lemma row010 (i j k : ℕ) :
    rawCoord p i j k (V p) = if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 0 1 0

private lemma row001 (i j k : ℕ) :
    rawCoord p i j k (Z p) = if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 0 0 1

private lemma row110 (i j k : ℕ) :
    rawCoord p i j k (U p * V p) = if i = 1 ∧ j = 1 ∧ k = 0 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 1 1 0

private lemma row101 (i j k : ℕ) :
    rawCoord p i j k (U p * Z p) = if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 1 0 1

private lemma row011 (i j k : ℕ) :
    rawCoord p i j k (V p * Z p) = if i = 0 ∧ j = 1 ∧ k = 1 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 0 1 1

private lemma row111 (i j k : ℕ) :
    rawCoord p i j k (U p * V p * Z p) = if i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 1 1 1

private lemma row002 (i j k : ℕ) :
    rawCoord p i j k (Z p ^ 2) = if i = 0 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 0 0 2

private lemma row102 (i j k : ℕ) :
    rawCoord p i j k (U p * Z p ^ 2) = if i = 1 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using coeff_raw (p := p) i j k 1 0 2

set_option maxHeartbeats 3000000 in
theorem chart6 : Chart (p := p) false (basis6 p) (coord6 p) := by
  apply make_chart
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [coord6, basis6, Q, mul_add, row000, row001, row002, row100, row101, row102]
  intro D
  rw [slot_span]
  constructor
  · intro h
    have q000 : D (1) = 1 := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 0 0 (by decide) (by decide) (by decide)
    have q001 : D (Z p) = Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 0 1 (by decide) (by decide) (by decide)
    have q002 : D (Z p ^ 2) = Z p ^ 2 := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 0 2 (by decide) (by decide) (by decide)
    have q100 : D (U p) = U p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 0 0 (by decide) (by decide) (by decide)
    have q101 : D (U p * Z p) = U p * Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 0 1 (by decide) (by decide) (by decide)
    have q102 : D (U p * Z p ^ 2) = U p * Z p ^ 2 := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 0 2 (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;>
      simp [basis6, Q, mul_add, q000, q001, q002, q100, q101, q102]
  · intro h
    have q000 : D (1) = 1 := h 0
    have q001 : D (Z p) = Z p := h 1
    have q002 : D (Z p ^ 2) = Z p ^ 2 := by
      have h₂ : D (Z p ^ 2 + Z p) = Z p ^ 2 + Z p := h 2
      rwa [map_add, q001, add_left_inj] at h₂
    have q100 : D (U p) = U p := h 3
    have q101 : D (U p * Z p) = U p * Z p := h 4
    have q102 : D (U p * Z p ^ 2) = U p * Z p ^ 2 := by
      have h₅ : D (U p * (Z p ^ 2 + Z p)) = U p * (Z p ^ 2 + Z p) := h 5
      rwa [mul_add, map_add, q101, add_left_inj] at h₅
    intro i j k hi hj hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hj hk
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      simp only [pow_zero, pow_one, one_mul, mul_one, q000, q001, q002, q100, q101, q102]

set_option maxHeartbeats 3000000 in
theorem chart8 {l : ℂ_[p]} (hl : l ≠ 1) : Chart (p := p) true (basis8 p l) (coord8 p l) := by
  have hl₁ : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  apply make_chart
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [coord8, basis8, R, hl₁, row000, row100, row010, row001, row110, row101, row011, row111]
  intro D
  rw [slot_span]
  constructor
  · intro h
    have q000 : D (1) = 1 := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 0 0 (by decide) (by decide) (by decide)
    have q100 : D (U p) = U p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 0 0 (by decide) (by decide) (by decide)
    have q010 : D (V p) = V p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 1 0 (by decide) (by decide) (by decide)
    have q001 : D (Z p) = Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 0 1 (by decide) (by decide) (by decide)
    have q110 : D (U p * V p) = U p * V p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 1 0 (by decide) (by decide) (by decide)
    have q101 : D (U p * Z p) = U p * Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 0 1 (by decide) (by decide) (by decide)
    have q011 : D (V p * Z p) = V p * Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 0 1 1 (by decide) (by decide) (by decide)
    have q111 : D (U p * V p * Z p) = U p * V p * Z p := by
      simpa only [pow_zero, pow_one, one_mul, mul_one] using h 1 1 1 (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;>
      simp [basis8, R, q000, q100, q010, q001, q110, q101, q011, q111]
  · intro h
    have q000 : D (1) = 1 := h 0
    have q100 : D (U p) = U p := h 1
    have q010 : D (V p) = V p := h 2
    have q001 : D (Z p) = Z p := h 3
    have q110 : D (U p * V p) = U p * V p := h 4
    have q101 : D (U p * Z p) = U p * Z p := h 5
    have q011 : D (V p * Z p) = V p * Z p := h 6
    have q111 : D (U p * V p * Z p) = U p * V p * Z p := by
      have h₇ : D (R p l) = R p l := h 7
      rwa [R, map_sub, map_smul, map_smul, q110, sub_left_inj, smul_right_inj hl₁] at h₇
    intro i j k hi hj hk
    simp only [↓reduceIte] at hj hk
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      simp only [pow_zero, pow_one, one_mul, mul_one, q000, q100, q010, q001, q110, q101, q011, q111]

end Dwork.FKM
